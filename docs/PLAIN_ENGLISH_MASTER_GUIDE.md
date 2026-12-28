# The Plain-English Master Guide to `mod24_grh_lean` (Lean 4.37.1)

> **Verified Checkpoint (`2026-12-27T23:12:13Z`):**
> - **`grh`:** **`803 / 803`** valid `.olean` modules (`2,273.0 MB`)
> - **`grh-compact` (Stage 1):** **`796 / 796`** valid `.olean` modules (`2,586.5 MB`)
> - **Top-level `mod24_grh_lean` (Stage 2):** **`5 / 5`** valid `.olean` modules (`4.9 MB`)
> - **Axiom Audit (Stage 3):** **`8 / 8` scripts — `86 / 86` declarations verified** using *only* Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and **`0 sorry`** ([final_audit_report.txt](../final_audit_report.txt)).
>
> **Honest Attribution:**
> - **Project Lead & Mod-24 / Digital-Root Perspective:** `R_Umbrella-Skycero` ([RPubs](https://rpubs.com/R_Umbrella-Skycero)) — directed the `mod24_grh_lean` custom formalization layer, the `9×9` digital-root / mod-9 wheel perspective (*"a new way of thinking about math"*), and the `v4.37.1` Windows port and scaffold.
> - **Upstream GRH Core (`grh` and `grh-compact` base):** `lsernau/grh-lean` (header credit in `src/Main.lean`: *"The proof is Levent Alpöge's, with Claude"*). Our swarm ported and re-verified both full repositories on Lean/Mathlib `v4.37.1` on Windows, and verified all custom Mod-24, odd perfect number, Goldbach, and zero-migration theorems in `mod24_grh_lean`.

---

## Quick Analogy: What Did We Build?

Think of a mathematical theorem like a skyscraper:
- **Ordinary paper proofs** are blueprints reviewed by human engineers.
- **Lean 4 kernel verification** is a relentless robot inspector that checks *every single bolt, weld, and girder* all the way down to three tiny pieces of bedrock:
  1. `propext` (two statements that imply each other can be treated as equal),
  2. `Classical.choice` (if something is proven to exist, you may pick one),
  3. `Quot.sound` (two things declared equivalent behave identically in functions).

If even one step is fuzzy, skipped, or smuggled in as a hidden assumption (`sorryAx`), the inspector refuses to stamp the `.olean` file. Today, **`1,604` modules (`4.86 GB` of stamped `.olean` blueprints)** and **`86` audited headline theorems** all carry a clean Lean `v4.37.1` stamp.

---

## Part I — The Core GRH Proof in Plain English (`grh-compact`, 796 modules)

### What Are RH and GRH?

Primes look scattered up close, yet their long-range rhythm is controlled by the **zeros** of the Riemann zeta function $\zeta(s)$ (for all primes) and **Dirichlet $L$-functions** $L(s, \chi)$ (for primes sorted into clock-arithmetic lanes, like "primes ending in 1, 3, 7, or 9").

- **Riemann Hypothesis (RH):** Every nontrivial zero of $\zeta(s)$ sits exactly on the vertical centerline $\operatorname{Re}(s) = \tfrac{1}{2}$.
- **Generalized Riemann Hypothesis (GRH):** Every nontrivial zero of *every* Dirichlet $L$-function $L(s, \chi)$ sits on that exact same line $\operatorname{Re}(s) = \tfrac{1}{2}$.
- **Physical analogy:** Imagine primes as notes played by a giant orchestra, and the zeros of $L(s, \chi)$ as the overtones in a spectrogram. $\operatorname{Re}(s) = \tfrac{1}{2}$ means every overtone rings at the exact same balance point — so the prime counts never wobble wildly off their average by more than about $\sqrt{x}$ (square-root noise).

In [Main.lean](../grh-lean/grh-compact/src/Main.lean), the Lean `v4.37.1` kernel checks five top-level statements (`PrintAxioms`, 5/5 clean):
- `riemannHypothesis : RiemannHypothesis` (Mathlib's own statement),
- `riemannZeta_eq_zero_re`,
- `LFunction_ne_zero_of_half_lt_re` (no zero to the right of $\operatorname{Re}(s) = \tfrac{1}{2}$, except the known pole of the principal character at $s = 1$),
- `LFunction_eq_zero_re` and `LFunction_eq_zero_re_of_isPrimitive`.

### How Does the Spine of `New/Main.lean` Prove GRH?

You do not need to memorize 796 files to understand the engine. As documented at the top of [New/Main.lean](../grh-lean/grh-compact/src/New/Main.lean), the entire proof runs like a **two-sided vise** squeezing one geometric quantity — a **covolume** (the volume of one fundamental tile of a high-dimensional lattice):

$$h_{\text{main}} \;\le\; \frac{V + 2\delta}{\text{rowDim}} \;\le\; h_{\text{main}} - m \cdot \text{remainder}$$

1. **Two armies of waves (Rows & Columns):**
   - **Columns** (`New/Columns`, 7 modules) are algebraic modular forms on a definite unitary group $U(k)$ (a compact symmetry space — think standing waves on a sphere).
   - **Rows** (`New/Rows`, 19 modules) are cusp forms on an indefinite unitary group $U(r)$ (waves on a curved hyperbolic-style space).
   - **Theta lifts / Seesaw** (`New/Seesaw`, 21 modules; `Lib/Weil`, 67 modules; `Lib/SiegelWeil`, 13 modules) act like a calibrated lens transferring waves between the two spaces so their sizes can be compared.
2. **Upper bound (`New/Endgame/ShortAndEnough.lean`):**
   - *Theorem A ("short forms")* and *Theorem B ("enough forms")* build a large enough family of linearly independent forms whose lifted covolume is bounded from above.
3. **Lower bound (`New/Selmer`, 32 modules; `New/Exchange`, 31 modules; `New/Filling`, 31 modules; `New/Rows`):**
   - Using Galois-representation twists, Selmer congruence bounds, and the **product formula** (`HeightLe.nonneg` — the algebraic fact that a nonzero rational number's size over all primes and at infinity always multiplies to $1$, so its total log-height is $\ge 0$), the proof forces the same covolume to be bounded from below.
4. **Cancellation → Inequality $(\star)$:**
   - The giant main term $h_{\text{main}}$ cancels identically on both sides! What survives is a **one-sided square-root bound** on the error in weighted non-split primes congruent to $1 \pmod{N_0}$:
     $$\text{primeError}(x) \;\le\; x^{8\varepsilon - 1/2}.$$
5. **Landau's Lemma → GRH (`New/Endgame/OneSidedCriterion.lean` → `New/Main.lean`):**
   - Think of a one-sided bound on prime errors like a weight scale that never tilts past $x^{8\varepsilon - 1/2}$ on one side. A classical complex-analysis trick (**Landau's lemma**) says a sum of non-negative prime weights cannot hide a singularity (a zero of $L(s, \chi)$) anywhere to the right of $\operatorname{Re}(s) = \tfrac{1}{2}$ without eventually breaking that one-sided cap.
   - Once $L(s, \chi) \neq 0$ for $\operatorname{Re}(s) > \tfrac{1}{2}$, the **functional equation** (left–right mirror symmetry of $L(s, \chi)$ across $\operatorname{Re}(s) = \tfrac{1}{2}$) rules out zeros for $\operatorname{Re}(s) < \tfrac{1}{2}$ too. Every nontrivial zero is trapped on $\operatorname{Re}(s) = \tfrac{1}{2}$.

### Exact `grh-compact/src/` Architecture Map (`796` Modules)

| Layer | Purpose in Plain English | Modules |
| --- | --- | ---: |
| **`Lib/General` (82), `Lib/Adelic` (56), `Lib/ClassField` (55), `Lib/CM` (11), `Lib/Cyclotomic` (5), `Lib/Analytic` (5)** | Foundations: number fields, adeles (tracking a number simultaneously at every prime and at $\infty$), class field theory, CM fields, analytic tools | `214` |
| **`Lib/Weil` (67), `Lib/DiscreteSeries` (50), `Lib/LocalGL` (23), `Lib/GLn` (16), `Lib/SiegelWeil` (13)** | Harmonic analysis & theta lifts: the wave-translation lenses and local prime-by-prime operator algebras | `169` |
| **`Lib/Shimura` (52), `Lib/Cohomology` (45), `Lib/PadicHodge` (37), `Lib/GaloisRep` (32), `Lib/PadicComparison` (24)** | Arithmetic geometry & $p$-adic Galois representations: the bridge linking analytic waves to finite congruences modulo primes | `190` |
| **`New/*` (21 folders + `New/Main.lean`)** | The GRH proof spine: `Selmer` (32), `Exchange` (31), `Filling` (31), `Seesaw` (21), `Rows` (19), `RealPlace` (18), `Curve` (12), `TwistedHecke` (8), `Lift` (8), `Columns` (7), `Data` (7), `DiscreteSeries` (5), `Trace` (4), `Endgame` (4), `SiegelWeil`/`Core`/`Heights`/`Patching` (2 each), `Weil`/`GaloisRep`/`Forms` (1 each), `New/Main.lean` (1) | `219` |
| **Root entrypoints & Mod-24 core** | `Statements.lean`, `Main.lean`, `Mod24GRHCore.lean`, `Mod24GRH.lean` | `4` |
| **Total (`grh-compact` Stage 1)** | **Every single module compiled & kernel-checked** | **`796`** |

---

## Part II — Your Custom Number-Theory Layer in Plain English (`81` Verified Checks)

On top of the GRH core (`5` checks in `PrintAxioms`), `mod24_grh_lean` adds **81 verified theorem checks** across 7 audit scripts covering Mod-24 prime races, odd perfect numbers, Goldbach's Comet, zero-migration physics, and square-free density.

### 1. Why "Gate 1" (`1 mod 24`) Dominates Prime Races
*(Files: `Mod24GRHCore.lean`, `Mod24GRH.lean`, `Mod24ExplicitAndGaps.lean`, `Mod24PureMath.lean` — `41` checks)*

When you divide any prime $p \ge 5$ by $24$, only **8 remainders ("gates")** can occur: $\{1, 5, 7, 11, 13, 17, 19, 23\}$. Together they form an 8-element symmetry group $(\mathbb{Z}/24\mathbb{Z})^\times \cong (\mathbb{Z}/2\mathbb{Z})^3$ generated by $\{5, 7, 13\}$ — literally the corners of a 3D cube!

- **Exhaustive character census:** We explicitly build all 7 nontrivial real Dirichlet characters mod 24 ($\chi_{-3}, \chi_{-4}, \chi_8, \chi_{-8}, \chi_{12}, \chi_{24}, \chi_{-24}$) and prove they are pairwise distinct, square to $1$, and together with the trivial character **exhaust every possible `DirichletCharacter ℂ 24`**.
- **Exact Gate-1 decomposition:** For *any* weight function $f(n)$ (including prime counts and Chebyshev's $\Lambda(n)$), the gap between Gate 1 and the average of the other 7 gates equals an exact weighted sum over the 7 characters:
  $$\frac{1}{7}\sum_{g \neq 1} S_g(f, N) - S_1(f, N) = -\frac{1}{7}\sum_{\chi \neq 1} W_\chi(f, N).$$
  - **Analogy:** Like decomposing a drumhead's wobble into 7 pure vibration modes so you can bound each mode separately with GRH.
- **Why Gate 1 wins the Chebyshev bias (7-to-1):**
  - `mod24_unit_is_square_iff_gate1`: **Gate 1 is the ONLY square lane mod 24.**
  - `prime_sq_mod24_eq_one`: For *every* prime $p \ge 5$, **$p^2 \equiv 1 \pmod{24}$**. Every single prime square ($25, 49, 121, 169, \dots$) dumps its extra weight into Gate 1 and **nowhere else** (`mod24_chebyshev_square_handicap`).
  - `mod24_gate1_iff_all_seven_split` & `mod24_non_gate1_four_inert_three_split`: Gate 1 scores `+1` on all 7 characters; every other lane scores `-1` on **exactly 4** and `+1` on **exactly 3**.
- **Unconditional GRH on all 8 Mod-24 characters & the $18480 \to 24$ bridge:**
  - `mod24_all_characters_zeros_on_line_unconditional`: Every critical-strip zero of *any* character mod 24 (and their 8-character product) lies on $\operatorname{Re}(s) = \tfrac{1}{2}$.
  - `unconditional_concrete_gate1_sqrt_primeError_bound`: Instantiates `New.Main.eventually_primeError_le_rpow` concretely at $N_0 = 18480 = 24 \times 770$ and prime $d = 9239$.
  - `mod24_to_18480_totient_ratio` & `gate1_mod24_iff_exists_sublane_18480`: Proves $\varphi(24) = 8$, $\varphi(18480) = 3840 = 480 \times 8$, and partitions Gate 1 mod 24 cleanly into the $770$ sub-lanes $1 + 24k \pmod{18480}$, dominating `lambdaSum 9239 18480` pointwise by `lambdaSum 9239 24`.

### 2. Odd Perfect Numbers — Euler (~1747), Touchard (1953) & Mod-24 Two-Gate Confinement
*(Files: `Mod24AndOddPerfect.lean`, `EulerOddPerfectAndGoldbach.lean` — `11` odd-perfect checks)*

A number $N$ is *perfect* if the sum of all its divisors equals $2N$ (like $6 = 1+2+3$ and $28 = 1+2+4+7+14$). Nobody knows if any **odd** perfect number exists — yet Lean now proves, **with zero extra hypotheses**, tight structural fences around any hypothetical one:

- **`euler_odd_perfect_form` (~1747):** Any odd perfect number must factor as $N = p^\alpha m^2$, where $p$ is a special prime with $p \equiv \alpha \equiv 1 \pmod 4$ and $\gcd(p, m) = 1$. (Analogy: every odd prime except one must appear an *even* number of times, like paired socks, leaving exactly one odd sock $p^\alpha$.)
- **`touchard_theorem_unconditional` (1953):** Every odd perfect number satisfies **$N \equiv 1 \pmod{12}$ or $N \equiv 9 \pmod{36}$** (proven directly from `IsOddPerfect N`, zero assumed Euler form!).
- **`odd_perfect_coprime3_mod24_unconditional`:** If $3 \nmid N$, then $p \equiv 1 \pmod{12}$, $m^2 \equiv 1 \pmod{24}$, and **$N \equiv 1 \text{ or } 13 \pmod{24}$** — instantly banning **6 of the 8** Mod-24 lanes!

### 3. Goldbach's Comet — Why Multiples of 3 Have Double the Pairs
*(File: `EulerOddPerfectAndGoldbach.lean` — `4` checks)*

When you plot the number of ways to write an even number $S = p + q$ as a sum of two primes, you get **Goldbach's Comet** — bright upper bands (especially multiples of $6$, $30$, $210$, $\dots$) floating dramatically above the main cloud.

- **`goldbach_coprime_pair_count_dvd` & `not_dvd`:** For *every* prime $p$:
  - If $p \mid S$: exactly **$p - 1$** ordered unit pairs $(a, b)$ mod $p$ sum to $S$.
  - If $p \nmid S$: exactly **$p - 2$** ordered unit pairs $(a, b)$ mod $p$ sum to $S$.
- **`goldbach_hardy_littlewood_ratio_exact`:** For every odd prime $p \ge 3$, the exact boost ratio is **$(p-1)/(p-2)$** ($\frac{2}{1}, \frac{4}{3}, \frac{6}{5}, \frac{10}{9}, \dots$) — the exact Hardy–Littlewood Conjecture A singular-series factor!
  - **Analogy:** Forbidden remainders act like blocked lanes on a highway. When $p \mid S$, $a \not\equiv 0$ and $b \not\equiv 0$ forbid the *same* lane, so you only lose 1 lane out of $p$. When $p \nmid S$, they forbid *two different* lanes, costing you 2 out of $p$.
- **`goldbach_mod24_gate_pair_doubling`:** Across the 8 Mod-24 gates, every even target divisible by $3$ has **exactly $8$** ordered gate pairs, while every even target not divisible by $3$ has **exactly $4$** — an **exact $2\times$ doubling**!

### 4. Analytic Zero-Migration Physics, Imprimitive Wheel Zeros & Square-Free Density
*(Files: `Mod24AnalyticBridge.lean`, `Mod24ExplicitAndGaps.lean` — `26` checks combined)*

- **Exact conductors & imprimitive wheel zeros:** Proves $\chi_{24}, \chi_{-24}$ are primitive mod 24 while $\chi_{-3}, \chi_{-4}, \chi_8, \chi_{-8}, \chi_{12}$ factor through conductors $3, 4, 8, 8, 12$. Any extra root of an imprimitive Euler factor $1 \pm p^{-s} = 0$ sits strictly on **$\operatorname{Re}(s) = 0$** (never entering the critical strip), and since every prime dividing $24$ already divides $12$, $L(s, \chi_{12})$ matches its primitive level-12 $L$-function identically — zero extra wheel zeros at all!
- **Zero-migration velocity, conservation & curvature:** For analytic perturbations $F_0(\rho(\lambda)) + \lambda\,\delta F(\rho(\lambda)) = 0$:
  - First-order velocity: $\rho'(0) = -\delta F(\rho_0) / F_0'(\rho_0)$,
  - **8-gate conservation:** if $\sum_g \delta F_g = 0$, then $\sum_g v_g = 0$ (zeros pushing right on some gates must be balanced by zeros pushing left on others),
  - Second-order acceleration $a = -(F_0''(\rho_0)v^2 + 2\,\delta F'(\rho_0)v) / F_0'(\rho_0)$, and **central-difference cancellation** $(\rho(\lambda) - \rho(-\lambda))/(2\lambda)$ cancelling curvature identically.
- **Simple-zero certificate (Hardy $Z_\chi$):** Any continuous real function with $Z(a) < 0 < Z(b)$ and $Z'(t) > 0$ on $(a, b)$ has a **unique, simple** zero in $(a, b)$.
- **Square-free density & CRT wheel bounds:** Proves $1/\zeta(2) = 6/\pi^2 \approx 0.6079$ lies strictly below the $M = 9$ ($8/9$), $M = 36$ ($2/3$), and $M = 900$ ($16/25$) wheel upper bounds.
- **Pythagorean parity & real-analytic variance $O(1/L^2)$:** Exact parity bridge to $\chi_{-4}$, plus $c_2 = -\tfrac{1}{2} + C_3/3 > 0 \iff C_3 > \tfrac{3}{2}$ and the scaled deficit identity $L^2((1 - V) - a_1/L) = -c_2 - L^2 R$.

---

## Part III — How We Achieved This (The Engineering & Swarm Process)

Porting **`1,604` Lean modules** from `v4.35.0` → **`v4.37.1`** on a single Windows PC wasn't just a math exercise — it was a systems-engineering project across **3 coordinated swarm sessions**:

1. **Zero-Duplication `LEAN_PATH` Cache Reuse:**
   - Building Mathlib `v4.37.1` from scratch for each repo would take hours and duplicate gigabytes. Both `wave_sweep.py` and `build_grh_bounded.py` invoke `lean.exe` directly with `LEAN_PATH` pointing read-only at `AllTheorems`' **`8,805` precompiled Mathlib `.olean`s (`1.79 GB`)**.
2. **Solving Windows Virtual-Commit OOMs:**
   - Each Mathlib `v4.37.1` `lean.exe` process commits `~8.2 GB` of virtual memory (`~2–3.5 GB` physical RAM).
   - Session 1 ran on a `40.7 GB` commit limit (`--workers 1` strictly). Expanding the Windows pagefile raised total virtual commit to **`79.16 GB`** (`31.16 GB` physical RAM), enabling graduated dynamic concurrency guards (`5 → 4 → 3 → 2 → 1` workers + automatic sequential solo retry on any allocation/mmap error).
   - On the user's direction (`#85` → `#112` → `#319`), we first dropped `lean.exe` to `BELOW_NORMAL_PRIORITY_CLASS` (`--workers 2` → `--workers 4`) to keep the desktop fluid, then elevated it to **`ABOVE_NORMAL_PRIORITY_CLASS` + `--workers 5`** to sprint to the finish line.
3. **Sole-Compiler Anti-Collision Swarm Architecture:**
   - Exactly **one `@builder`** owned all `lean.exe` and profiler runs (never editing `.lean` files).
   - Up to **6 parallel static fixers** (`fixer-lib`, `fixer-selmer`, `fixer-exchange`, `fixer-seesaw`, `fixer-rows`, `fixer-endgame`) owned strictly disjoint directory prefixes (never running `lean.exe` or `lake`), using `--exclude` guards so `@builder` never compiled an in-flight file.
   - **Fresh-eyes rotation** broke stubborn loops (after 2–3 waves on one file, handing it to another fixer with a crisp summary immediately cleared tunnel vision).
4. **Proactive Cloud Pre-Fix Sweeps & Verified Cross-Repo Diff Transfer:**
   - In Session 3 (`#81–#82`, `#109`), idle cloud fixers pre-scanned **~130 unbuilt downstream files** for guaranteed Mathlib `v4.37.1` breaks (`open scoped Nat` / `open Data (c_ge)` for `HasLogBound` autoParams, `exp_natCast_mul`, `.isClosed_of_finiteDimensional`, `.ofCommutes`, `eNorm` / `nnNorm` renames) *before* `lean.exe` ever ran on them — eliminating dozens of wasted failure compiles.
   - All `7` unbuilt `grh-compact` modules with exact counterparts in the already-completed `803/803` `grh` repo were diffed directly against verified `v4.37.1` fixes.
5. **Profiler-Guided Timeout Elimination (`30k–400k` Heartbeat X-Rays):**
   - Cutting first-pass wave timeout to **`90s`** and re-running slow modules solo with `-DmaxHeartbeats=30000..400000 -Dprofiler=true` turned silent multi-minute hangs into **`8–28s` line-accurate diagnostics** (examples: `GramFibre >300.6s → 6.4s`, `AuxiliaryPrimes >177s → 15.3s`, `SigmaFunction 125.1s → 15.6s`, `TwistTheorem >120.5s → 14.2s`, `FitTwists >90.4s → 13.3s`, `DenominatorBound >90.3s → 9.8s`, `New/Main.lean` hang → `10.9s`).
   - Top recurring fix: replacing slow `calc`/`refine`/`erw`/`fun_prop`/`grind` blocks and `Magnitudes.lean` `autoParam e` calls with explicit typed `have`s, `private lemma`s, `congrArg`, and explicit `e := by ...` proofs.
6. **Transparent Multi-Model Failover & Attribution:**
   - Session 3 tracked exact UTC timestamps and `#seq` boundaries across every model switch (`gemini-helium-xhigh` → `claude-opus-5-5-high` / `claude-sonnet-5-5-high` → `429` rollbacks → Google AI Ultra `gemini-4-neon-xhigh` / `gemini-4-carbon-high` → completion at `#626–#627`).
7. **Zero-`sorry` / Axiom-Purity Enforcement:**
   - Every wave deleted `.olean` outputs immediately on any error, timeout, or `BAD_RE` match (`sorry`, `admit`, `sorryAx`, custom/unknown axiom).
   - Stage 3 ran all `8` `Print*Axioms.lean` scripts programmatically, asserting **`86 / 86` declarations** depend only on `{propext, Classical.choice, Quot.sound}` (`0 sorry`).

---

## Part IV — Scope Boundary: What Lean Proves vs. Does Not Prove

- **What IS formally verified (`v4.37.1` kernel):**
  - `grh` (`803/803`), `grh-compact` (`796/796`), Stage 2 top-level `mod24_grh_lean` (`5/5`), and Stage 3 `#print axioms` (`8/8` scripts, `86/86` declarations, standard axioms only, `0 sorry`).
- **What is NOT proved here:**
  - Whether any odd perfect number exists at all.
  - The full Goldbach Conjecture (that every even $S \ge 4$ is a sum of two primes).
  - Universal simplicity of all zeta / $L$-function zeros, linear independence of zero ordinates $\gamma_n$, Gonek–Hejhal negative moments, or Hardy–Littlewood $k$-tuple asymptotics / the numerical constant $C_3$.
  - Independent human mathematical peer review of the upstream `lsernau/grh-lean` proof definitions/statement design (kernel checking certifies that the proof matches the written Lean statements, which is distinct from human community review).

---

## Key Links & Reproduction

- [README.md](../README.md) — project layout & verification guide
- [final_audit_report.txt](../final_audit_report.txt) — exact Stage 1 / 2 / 3 audit output
- [verify.ps1](../verify.ps1) — run `.\verify.ps1 -CheckOnly` or `.\verify.ps1 -FullAudit`
- [SWARM_PORT_DOCUMENTATION.md](../SWARM_PORT_DOCUMENTATION.md) — full technical wave log & Mathlib `v4.35.0 → v4.37.1` migration catalog
- [PROMPT_ACTION_LOG.md](PROMPT_ACTION_LOG.md) — Session 3 chronological prompt & action ledger
