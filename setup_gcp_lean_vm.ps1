<#
.SYNOPSIS
Creates a private Google Cloud Compute Engine CPU VM to run the paused Lean 4
(grh-lean / Mod24*.lean) build.

NOTE: Lean 4 (lake build / lean.exe) is 100% CPU + RAM and does NOT use GPUs
or TPUs. Paying for a GPU or TPU VM gives zero speedup for Lean 4 proof checking.
This script uses a high-vCPU/RAM Spot CPU VM instead (much faster & cheaper).

PREREQUISITES:
  1. Install Google Cloud CLI (gcloud):
       winget install Google.CloudSDK
  2. Authenticate & select your GCP project:
       gcloud auth login
       gcloud config set project YOUR_PROJECT_ID
#>
param(
    [string]$ProjectId = "",
    [string]$Zone = "us-central1-a",
    [string]$VmName = "lean4-grh-builder",
    [string]$MachineType = "n2-standard-16",  # 16 vCPU, 64 GB RAM (good for parallel lake build)
    [int]$DiskGb = 100,
    [string]$LeanVersion = "v4.35.0",         # Matches grh-lean/grh/lean-toolchain (change to v4.37.1 if porting)
    [switch]$UploadAndBuild
)

$ErrorActionPreference = "Stop"

if (-not (Get-Command gcloud -ErrorAction SilentlyContinue)) {
    Write-Host "gcloud CLI is not installed." -ForegroundColor Yellow
    Write-Host "Install it first:  winget install Google.CloudSDK"
    Write-Host "Then restart PowerShell, run 'gcloud auth login', and re-run this script."
    exit 1
}

if ($ProjectId) {
    gcloud config set project $ProjectId | Out-Null
}

Write-Host "Creating Spot CPU VM '$VmName' ($MachineType, ${DiskGb}GB SSD) in $Zone..." -ForegroundColor Cyan
gcloud compute instances create $VmName `
    --zone=$Zone `
    --machine-type=$MachineType `
    --provisioning-model=SPOT `
    --instance-termination-action=STOP `
    --boot-disk-size="${DiskGb}GB" `
    --boot-disk-type=pd-ssd `
    --image-family=ubuntu-2404-lts-amd64 `
    --image-project=ubuntu-os-cloud `
    --scopes=cloud-platform `
    --metadata=startup-script="#!/bin/bash
set -e
apt-get update -y
apt-get install -y curl git build-essential zstd libgmp-dev
"

if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "Waiting for SSH readiness..." -ForegroundColor Cyan
Start-Sleep -Seconds 20

$installCmd = "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain leanprover/lean4:$LeanVersion && echo 'source ~/.profile' >> ~/.bashrc"
gcloud compute ssh $VmName --zone=$Zone --command=$installCmd

if ($UploadAndBuild) {
    $stageZip = "$env:TEMP\mod24_grh_lean_upload.tar.gz"
    if (Test-Path $stageZip) { Remove-Item $stageZip -Force }
    Write-Host "Packing $env:USERPROFILE\mod24_grh_lean (excluding .lake/.build_v435)..." -ForegroundColor Cyan
    Push-Location "$env:USERPROFILE"
    tar --exclude="*/.lake" --exclude="*/.build_v435" --exclude="*/__pycache__" -czf $stageZip mod24_grh_lean
    Pop-Location

    gcloud compute scp $stageZip "${VmName}:~/mod24_grh_lean_upload.tar.gz" --zone=$Zone
    $buildCmd = 'tar -xzf ~/mod24_grh_lean_upload.tar.gz -C ~ && source ~/.profile && cd ~/mod24_grh_lean/grh-lean/grh && lake exe cache get || true && lake build --keep-going 2>&1 | tee ~/lake_build.log'
    gcloud compute ssh $VmName --zone=$Zone --command=$buildCmd
}

Write-Host ""
Write-Host "Done! Useful next commands:" -ForegroundColor Green
Write-Host "  SSH into VM : gcloud compute ssh $VmName --zone=$Zone"
Write-Host "  Fetch log   : gcloud compute scp ${VmName}:~/lake_build.log $env:USERPROFILE\mod24_grh_lean\gcp_lake_build.log --zone=$Zone"
Write-Host "  Stop billing: gcloud compute instances stop $VmName --zone=$Zone"
Write-Host "  Delete VM   : gcloud compute instances delete $VmName --zone=$Zone"
