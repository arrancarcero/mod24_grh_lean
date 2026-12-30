param(
    [switch]$CheckOnly,
    [switch]$FullAudit,
    [int]$Workers = 1,
    [string]$ReportPath = (Join-Path $PSScriptRoot "final_audit_report.txt")
)

$ErrorActionPreference = "Stop"

$root = $PSScriptRoot
$compactSrc = Join-Path $root "grh-lean\grh-compact\src"
$compactOlean = Join-Path $root "grh-lean\grh-compact\.lake\build\lib\lean"
$grhSrc = Join-Path $env:USERPROFILE "AllTheorems\.lake\packages\grh-lean\grh\src"
$grhOlean = Join-Path $env:USERPROFILE "AllTheorems\.lake\packages\grh-lean\grh\.lake\build\lib\lean"
$builder = Join-Path $root "build_grh_bounded.py"

$topModules = @(
    "Mod24AnalyticBridge",
    "Mod24ExplicitAndGaps",
    "Mod24PureMath",
    "Mod24AndOddPerfect",
    "EulerOddPerfectAndGoldbach"
)

if (-not $CheckOnly -and -not $FullAudit) {
    $CheckOnly = $true
}

$strayLean = Get-Process lean -ErrorAction SilentlyContinue
if ($strayLean) {
    Write-Output ("Running lean.exe processes: " + $strayLean.Count)
    if ($FullAudit) {
        throw "Refusing to launch -FullAudit while stray lean.exe process(es) are running."
    }
} else {
    Write-Output "Running lean.exe processes: 0"
}

$os = Get-CimInstance Win32_OperatingSystem
Write-Output ("RAM Free: {0:N2}/{1:N2} GB | VirtCommit Free: {2:N2}/{3:N2} GB" -f `
    ($os.FreePhysicalMemory / 1MB), ($os.TotalVisibleMemorySize / 1MB), `
    ($os.FreeVirtualMemory / 1MB), ($os.TotalVirtualMemorySize / 1MB))

$cmpSrcCount = (Get-ChildItem $compactSrc -Recurse -Filter "*.lean").Count
$cmpOlItems = Get-ChildItem $compactOlean -Recurse -Filter "*.olean" -ErrorAction SilentlyContinue | Where-Object { $_.Length -gt 64 }
$cmpOlMB = ($cmpOlItems | Measure-Object -Property Length -Sum).Sum / 1MB

$checkOtherEdition = Test-Path $grhSrc
$grhSrcCount = 0
$grhOlItems = @()
if ($checkOtherEdition) {
    $grhSrcCount = (Get-ChildItem $grhSrc -Recurse -Filter "*.lean").Count
    $grhOlItems = @(Get-ChildItem $grhOlean -Recurse -Filter "*.olean" -ErrorAction SilentlyContinue | Where-Object { $_.Length -gt 64 })
} else {
    Write-Host "Separate grh edition not found in AllTheorems; skipping its artifact count (the full audit builds and checks grh-compact)."
}
$grhOlMB = ($grhOlItems | Measure-Object -Property Length -Sum).Sum / 1MB

$topValid = 0
foreach ($m in $topModules) {
    $p = Join-Path $root "$m.olean"
    if ((Test-Path $p) -and ((Get-Item $p).Length -gt 64)) {
        $topValid++
    }
}

Write-Output ("grh:         {0} / {1} valid .oleans ({2:N1} MB)" -f $grhOlItems.Count, $grhSrcCount, $grhOlMB)
Write-Output ("grh-compact: {0} / {1} valid .oleans ({2:N1} MB)" -f $cmpOlItems.Count, $cmpSrcCount, $cmpOlMB)
Write-Output ("Stage 2 top: {0} / {1} valid .oleans" -f $topValid, $topModules.Count)

if ($FullAudit) {
    Write-Output "Running build_grh_bounded.py..."
    python $builder --workers $Workers --report $ReportPath
    if ($LASTEXITCODE -ne 0) {
        throw "build_grh_bounded.py failed with exit code $LASTEXITCODE"
    }
    # Recount the artifacts produced by this build before the final check.
    $cmpOlItems = @(Get-ChildItem $compactOlean -Recurse -Filter "*.olean" -ErrorAction SilentlyContinue | Where-Object { $_.Length -gt 64 })
    $topValid = 0
    foreach ($m in $topModules) {
        $p = Join-Path $root "$m.olean"
        if ((Test-Path $p) -and ((Get-Item $p).Length -gt 64)) {
            $topValid++
        }
    }
    $cmpOlMB = ($cmpOlItems | Measure-Object -Property Length -Sum).Sum / 1MB
    Write-Output ("After build, grh-compact: {0} / {1} valid .oleans ({2:N1} MB)" -f $cmpOlItems.Count, $cmpSrcCount, $cmpOlMB)
    Write-Output ("After build, Stage 2 top: {0} / {1} valid .oleans" -f $topValid, $topModules.Count)
}

if (Test-Path $ReportPath) {
    Write-Output ("--- Report: $ReportPath ---")
    Get-Content $ReportPath | ForEach-Object { Write-Output $_ }
    $auditOk = (Select-String -Path $ReportPath -Pattern "^\[AUDIT-OK\]").Count
    $passedLine = Select-String -Path $ReportPath -Pattern "^# Stage 3 \(axiom audit\): passed=True" -Quiet
    if (-not $passedLine -or $auditOk -ne 8) {
        Write-Warning "Audit report check incomplete: passedLine=$passedLine, auditOkCount=$auditOk (expected 8)."
        exit 1
    }
} else {
    Write-Warning "Report file not found: $ReportPath"
    exit 1
}

if (($cmpOlItems.Count -ne $cmpSrcCount) -or ($topValid -ne $topModules.Count) -or ($grhOlItems.Count -ne $grhSrcCount)) {
    Write-Warning "One or more .olean counts do not match source module counts."
    exit 1
}

Write-Output "SCAFFOLD CHECK PASSED."
exit 0
