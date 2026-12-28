import Mod24GRHCore

/-!
# Mod24AnalyticBridge — Cross-Project Formal Bridges in Lean 4 + Mathlib

Unifies and formally extends results across our math repositories (`primes_decay_constant_B_release`,
`PrimeWaveLabRTX`, `PythagoreanPrimeRTX`, `SymbolMathLab`, and `mod24_grh_lean`):

1. **Exact Mod-24 Conductors, Primitivity & Imprimitive Wheel Zeros:**
   - Proves `chi24` and `chiM24` are primitive modulo 24 (`IsPrimitive`), while `chiM3`, `chiM4`,
     `chi8`, `chiM8`, `chi12` factor through proper conductors `3, 4, 8, 8, 12`.
   - Proves that every root `s : ℂ` of an imprimitive Euler factor `1 - (±1) * p^(-s) = 0`
     (for any prime `p ≥ 2`) satisfies `s.re = 0` — never entering the critical strip `0 < Re(s) < 1`.
2. **Pythagorean Sieve ↔ Mod-24 Character Bridge (`PythagoreanPrimeRTX`):**
   - Proves exact parity correspondence between consecutive-sum indices `n` (`2*n + 1`) and `chiM4`.
3. **Analytic Zero-Migration Velocity Law & 8-Gate Conservation (`PrimeWaveLabRTX`):**
   - Proves first-order implicit zero velocity `ρ'(0) = -δF(ρ₀) / F₀'(ρ₀)` for complex analytic
     perturbations `F₀(ρ(λ)) + λ * δF(ρ(λ)) = 0`.
   - Proves exact 8-gate conservation `∑_g v_g = 0` whenever `∑_g δF_g = 0`.
   - Proves vertical-motion control (`Re(ρ'(0)) = 0`) for critical-line-preserving trajectories.
4. **Finite-Height Simple-Zero Certificate Theorem (Hardy `Z_χ(t)` criterion):**
   - Proves that any continuous `Z : ℝ → ℝ` with sign change `Z(a) < 0 < Z(b)` and `Z'(t) > 0`
     on `(a, b)` has a UNIQUE, SIMPLE zero `t₀ ∈ (a, b)` with `Z'(t₀) ≠ 0`.
5. **Analytic Square-Free Density `1/ζ(2) = 6/π²` & CRT Wheel Upper Bounds (`SymbolMathLab`):**
   - Proves `(riemannZeta 2)⁻¹ = 6 / π²` and proves `6 / π²` lies strictly below the
     `M = 9` (`8/9`), `M = 36` (`2/3`), and `M = 900` (`16/25`) CRT square-free wheel ratios.

## Scope Boundary (What Lean Proves vs. Does Not Prove)
- **Proved here:** Every theorem above is kernel-checked with 0 `sorry`s and standard axioms only.
- **Not proved here:** Universal (`∀ ρ`) simplicity of all zeta/L-function zeros, linear
  independence of zero ordinates `γ_n`, Gonek-Hejhal negative moments, or the unproved
  Hardy-Littlewood k-tuple conjecture / Kuperberg's constant `C_3`.
-/

namespace Mod24AnalyticBridge

open Complex Real Filter Topology Set Mod24GRH

/-! ## 1. Mod-24 Character Conductors, Primitivity & Imprimitive Wheel Zeros -/

private lemma zmod24_unit_sq (u : (ZMod 24)ˣ) : (u : ZMod 24) ^ 2 = 1 := by
  decide +revert

/-- Helper: evaluate `(mkMod24Char ... u).re` cleanly on units without unfolding private helpers. -/
private lemma mkMod24Char_unit_eq_one_iff (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24)))
    (u : (ZMod 24)ˣ) :
    (mkMod24Char sgn h1 hmul).toUnitHom u = 1 ↔ sgn (u : ZMod 24) = false := by
  have hre : ((mkMod24Char sgn h1 hmul) (u : ZMod 24)).re =
      if sgn (u : ZMod 24) then (-1 : ℝ) else 1 := by
    simpa [Units.isUnit] using mkMod24Char_apply_re sgn h1 hmul (u : ZMod 24)
  constructor
  · intro h
    have h1c : (mkMod24Char sgn h1 hmul) (u : ZMod 24) = 1 := by
      have hc := congrArg (Units.val : ℂˣ → ℂ) h
      simpa [MulChar.toUnitHom_eq] using hc
    have hre1 : ((mkMod24Char sgn h1 hmul) (u : ZMod 24)).re = 1 := by rw [h1c]; simp
    rw [hre] at hre1
    cases hs : sgn (u : ZMod 24)
    · rfl
    · rw [hs] at hre1; norm_num at hre1
  · intro hf
    have hre1 : ((mkMod24Char sgn h1 hmul) (u : ZMod 24)).re = 1 := by rw [hre, hf]; simp
    have hu2 : (u : ZMod 24) ^ 2 = 1 := zmod24_unit_sq u
    have hpow : ((mkMod24Char sgn h1 hmul) (u : ZMod 24)) ^ 2 = 1 := by
      rw [← map_pow, hu2, map_one]
    rcases sq_eq_one_iff.mp hpow with hpos | hneg
    · apply Units.ext
      simpa [MulChar.toUnitHom_eq] using hpos
    · have hne : ((mkMod24Char sgn h1 hmul) (u : ZMod 24)).re = -1 := by rw [hneg]; simp
      linarith

/-- Characterization of `FactorsThrough` for our `mkMod24Char` characters via `ZMod.unitsMap`. -/
private lemma mkMod24Char_factorsThrough_of_kernel (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24)))
    {d : ℕ} (hd : d ∣ 24)
    (hker : ∀ u : (ZMod 24)ˣ, ZMod.unitsMap hd u = 1 → sgn (u : ZMod 24) = false) :
    (mkMod24Char sgn h1 hmul).FactorsThrough d := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  exact (mkMod24Char_unit_eq_one_iff sgn h1 hmul u).mpr (hker u hu)

private lemma mkMod24Char_not_factorsThrough_of_witness (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24)))
    {d : ℕ} (hd : d ∣ 24) (u : (ZMod 24)ˣ)
    (hmap : ZMod.unitsMap hd u = 1)
    (ht : sgn (u : ZMod 24) = true) :
    ¬ (mkMod24Char sgn h1 hmul).FactorsThrough d := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro hker
  have hu : (mkMod24Char sgn h1 hmul).toUnitHom u = 1 := hker hmap
  have hf : sgn (u : ZMod 24) = false := (mkMod24Char_unit_eq_one_iff sgn h1 hmul u).mp hu
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- `χ_{-3}` factors through conductor 3 (drops Euler factor at `p = 2`). -/
theorem chiM3_factorsThrough_3 : chiM3.FactorsThrough 3 :=
  mkMod24Char_factorsThrough_of_kernel sgnM3 _ _ (by decide) (by decide)

/-- `χ_{-4}` factors through conductor 4 (drops Euler factor at `p = 3`). -/
theorem chiM4_factorsThrough_4 : chiM4.FactorsThrough 4 :=
  mkMod24Char_factorsThrough_of_kernel sgnM4 _ _ (by decide) (by decide)

/-- `χ_{8}` factors through conductor 8 (drops Euler factor at `p = 3`). -/
theorem chi8_factorsThrough_8 : chi8.FactorsThrough 8 :=
  mkMod24Char_factorsThrough_of_kernel sgn8 _ _ (by decide) (by decide)

/-- `χ_{-8}` factors through conductor 8 (drops Euler factor at `p = 3`). -/
theorem chiM8_factorsThrough_8 : chiM8.FactorsThrough 8 :=
  mkMod24Char_factorsThrough_of_kernel sgnM8 _ _ (by decide) (by decide)

/-- `χ_{12}` factors through conductor 12 (divisible by both 2 and 3, so no missing Euler factors). -/
theorem chi12_factorsThrough_12 : chi12.FactorsThrough 12 :=
  mkMod24Char_factorsThrough_of_kernel sgn12 _ _ (by decide) (by decide)

/-- Helper: every proper divisor of 24 divides either 8 or 12. -/
private lemma proper_dvd_24_dvd_8_or_12 {d : ℕ} (hd : d ∣ 24) (hlt : d < 24) :
    d ∣ 8 ∨ d ∣ 12 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  interval_cases d <;> omega

private lemma isPrimitive_mod24_of_not_8_not_12 (χ : DirichletCharacter ℂ 24)
    (h8 : ¬ χ.FactorsThrough 8) (h12 : ¬ χ.FactorsThrough 12) :
    χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : χ.conductor ∣ 24 := χ.conductor_dvd_level
  have hle : χ.conductor ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hlt : χ.conductor < 24 := lt_of_le_of_ne hle hne
  have hfc : χ.FactorsThrough χ.conductor := χ.factorsThrough_conductor
  rcases proper_dvd_24_dvd_8_or_12 hdvd hlt with h8d | h12d
  · exact h8 (DirichletCharacter.FactorsThrough.mono χ hfc h8d (by decide))
  · exact h12 (DirichletCharacter.FactorsThrough.mono χ hfc h12d (by decide))

private def u17 : (ZMod 24)ˣ :=
  ⟨17, 17, by decide, by decide⟩

private def u13 : (ZMod 24)ˣ :=
  ⟨13, 13, by decide, by decide⟩

/-- `χ_{24}` is PRIMITIVE modulo 24 (`conductor = 24`). -/
theorem chi24_isPrimitive : chi24.IsPrimitive := by
  apply isPrimitive_mod24_of_not_8_not_12
  · exact mkMod24Char_not_factorsThrough_of_witness sgn24 _ _ (by decide) u17 (by decide) (by decide)
  · exact mkMod24Char_not_factorsThrough_of_witness sgn24 _ _ (by decide) u13 (by decide) (by decide)

/-- `χ_{-24}` is PRIMITIVE modulo 24 (`conductor = 24`). -/
theorem chiM24_isPrimitive : chiM24.IsPrimitive := by
  apply isPrimitive_mod24_of_not_8_not_12
  · exact mkMod24Char_not_factorsThrough_of_witness sgnM24 _ _ (by decide) u17 (by decide) (by decide)
  · exact mkMod24Char_not_factorsThrough_of_witness sgnM24 _ _ (by decide) u13 (by decide) (by decide)

/-- Exact Imprimitive Euler-Factor Wheel-Zero Theorem:
    For any real base `p > 1` (e.g., prime `p = 2` or `p = 3`) and any sign `σ ∈ {-1, 1}`,
    every complex root `s` of `1 - σ * p^(-s) = 0` lies strictly on the imaginary axis `Re(s) = 0`
    (never inside the critical strip `0 < Re(s) < 1`). -/
theorem imprimitive_euler_wheel_zero_re_eq_zero {p : ℝ} (hp : 1 < p) {σ : ℂ}
    (hσ : ‖σ‖ = 1) {s : ℂ} (hroot : (1 : ℂ) - σ * (p : ℂ) ^ (-s) = 0) :
    s.re = 0 := by
  have hp_pos : (0 : ℝ) < p := by linarith
  have heq : σ * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hroot).symm
  have hnorm : ‖σ * (p : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, hσ, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos] at hnorm
  simp only [Complex.neg_re] at hnorm
  have hlog_pos : 0 < Real.log p := Real.log_pos hp
  have hlog : Real.log (p ^ (-s.re)) = 0 := by rw [hnorm, Real.log_one]
  rw [Real.log_rpow hp_pos] at hlog
  nlinarith

/-- Corollary: no imprimitive Euler factor `1 - σ * p^(-s)` (`p > 1`, `‖σ‖ = 1`) ever vanishes
    inside the critical strip `0 < Re(s) < 1`. -/
theorem imprimitive_euler_wheel_ne_zero_in_strip {p : ℝ} (hp : 1 < p) {σ : ℂ}
    (hσ : ‖σ‖ = 1) {s : ℂ} (hpos : 0 < s.re) :
    (1 : ℂ) - σ * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hroot
  have h0 := imprimitive_euler_wheel_zero_re_eq_zero hp hσ hroot
  linarith

/-! ## 2. Pythagorean Sieve ↔ Mod-24 Character `χ_{-4}` Parity Bridge -/

private lemma chiM4_unit_re (u : (ZMod 24)ˣ) :
    (chiM4 (u : ZMod 24)).re = if sgnM4 (u : ZMod 24) then (-1 : ℝ) else 1 := by
  simpa [chiM4, Units.isUnit] using mkMod24Char_apply_re sgnM4 (by decide) (by decide) (u : ZMod 24)

/-- For every consecutive-sum odd integer `2 * n + 1` not divisible by 3:
    `chiM4 (2 * n + 1)` equals `+1` iff `n` is even (`2n+1 ≡ 1 mod 4`, Pythagorean split)
    and `-1` iff `n` is odd (`2n+1 ≡ 3 mod 4`, inert in `ℤ[i]`). -/
theorem pythagorean_index_parity_iff_chiM4 (n : ℕ) (h3 : ¬ (3 ∣ 2 * n + 1)) :
    ((chiM4 ((2 * n + 1 : ℕ) : ZMod 24)).re = 1 ↔ Even n) ∧
    ((chiM4 ((2 * n + 1 : ℕ) : ZMod 24)).re = -1 ↔ Odd n) := by
  have hcop : Nat.Coprime (2 * n + 1) 24 := by
    have h2 : ¬ (2 ∣ 2 * n + 1) := by omega
    have hc2 : Nat.Coprime (2 * n + 1) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hc3 : Nat.Coprime (2 * n + 1) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    exact (hc2.pow_right 3).mul_right hc3
  have hu : IsUnit ((2 * n + 1 : ℕ) : ZMod 24) := (ZMod.isUnit_iff_coprime (2 * n + 1) 24).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  have hre : (chiM4 ((2 * n + 1 : ℕ) : ZMod 24)).re =
      if sgnM4 ((2 * n + 1 : ℕ) : ZMod 24) then (-1 : ℝ) else 1 := by
    rw [← hu_eq]
    exact chiM4_unit_re u
  have hval : (((2 * n + 1 : ℕ) : ZMod 24).val) % 4 = (2 * n + 1) % 4 := by
    rw [ZMod.val_natCast]
    omega
  have hsgn : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24) = true ↔ Odd n := by
    unfold sgnM4
    rw [hval]
    simp only [beq_iff_eq, Nat.odd_iff]
    omega
  constructor
  · rw [hre]
    by_cases hodd : Odd n
    · have ht : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24) = true := hsgn.mpr hodd
      have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      rw [ht]
      simp only [↓reduceIte, hne, iff_false]
      norm_num
    · have hf : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24) = false := by
        cases h : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24)
        · rfl
        · exact absurd (hsgn.mp h) hodd
      have hev : Even n := Nat.not_odd_iff_even.mp hodd
      rw [hf]
      simp [hev]
  · rw [hre]
    by_cases hodd : Odd n
    · have ht : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24) = true := hsgn.mpr hodd
      rw [ht]
      simp [hodd]
    · have hf : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24) = false := by
        cases h : sgnM4 ((2 * n + 1 : ℕ) : ZMod 24)
        · rfl
        · exact absurd (hsgn.mp h) hodd
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, hodd, iff_false]
      norm_num

/-! ## 3. First-Order Zero-Migration Velocity Law & 8-Gate Conservation (`PrimeWaveLabRTX`) -/

/-- Exact First-Order Zero-Migration Velocity Law (Implicit Differentiation in `ℂ`):
    If `F₀` has derivative `F₀'(ρ₀) ≠ 0`, `ρ : ℝ → ℂ` has derivative `v` at `0` with `ρ(0) = ρ₀`,
    `δF : ℂ → ℂ` is continuous at `ρ₀`, and `F₀(ρ(λ)) + λ * δF(ρ(λ)) = 0` near `λ = 0`, then
    `v = -δF(ρ₀) / F₀'(ρ₀)`. -/
theorem first_order_zero_velocity
    {F₀ δF : ℂ → ℂ} {ρ : ℝ → ℂ} {ρ₀ F₀' v : ℂ}
    (hρ0 : ρ 0 = ρ₀)
    (hρ_deriv : HasDerivAt ρ v 0)
    (hF₀_deriv : HasDerivAt F₀ F₀' ρ₀)
    (hF₀'_ne : F₀' ≠ 0)
    (hδF_cont : ContinuousAt δF ρ₀)
    (hzero : (fun t : ℝ => F₀ (ρ t) + (t : ℂ) * δF (ρ t)) =ᶠ[𝓝 0] 0) :
    v = -δF ρ₀ / F₀' := by
  have hcomp : HasDerivAt (fun t : ℝ => F₀ (ρ t)) (F₀' * v) 0 := by
    have h1 : HasDerivAt F₀ F₀' (ρ 0) := hρ0 ▸ hF₀_deriv
    have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hρ_deriv
    rw [mul_comm]
    exact h2
  have hδ_cont_0 : ContinuousAt (fun t : ℝ => δF (ρ t)) 0 := by
    have h1 : ContinuousAt δF (ρ 0) := hρ0 ▸ hδF_cont
    exact h1.comp hρ_deriv.continuousAt
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * δF (ρ t)) (δF ρ₀) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun t : ℝ => δF (ρ t)) (𝓝[≠] 0) (𝓝 (δF ρ₀)) := by
      simpa [hρ0] using hδ_cont_0.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp [Complex.real_smul, htC]
  have hsum : HasDerivAt (fun t : ℝ => F₀ (ρ t) + (t : ℂ) * δF (ρ t)) (F₀' * v + δF ρ₀) 0 :=
    hcomp.add hlin
  have hzero_deriv : HasDerivAt (fun t : ℝ => F₀ (ρ t) + (t : ℂ) * δF (ρ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hzero
  have heq : F₀' * v + δF ρ₀ = 0 := hsum.unique hzero_deriv
  have hmul : F₀' * v = -δF ρ₀ := eq_neg_of_add_eq_zero_left heq
  exact (eq_div_iff_mul_eq hF₀'_ne).mpr (by rw [mul_comm]; exact hmul)

/-- Exact 8-Gate Mod-24 Zero-Velocity Conservation Law:
    Whenever 8 per-gate perturbations sum to 0 (`∑_g δ_g = 0`), their first-order migration
    velocities `v_g = -δ_g / F₀'(ρ₀)` conserve `∑_g v_g = 0` identically. -/
theorem mod24_zero_velocity_conservation
    (d1 d5 d7 d11 d13 d17 d19 d23 F₀' : ℂ)
    (hsum : d1 + d5 + d7 + d11 + d13 + d17 + d19 + d23 = 0) :
    (-d1 / F₀') + (-d5 / F₀') + (-d7 / F₀') + (-d11 / F₀') +
    (-d13 / F₀') + (-d17 / F₀') + (-d19 / F₀') + (-d23 / F₀') = 0 := by
  have h :
      (-d1 / F₀') + (-d5 / F₀') + (-d7 / F₀') + (-d11 / F₀') +
      (-d13 / F₀') + (-d17 / F₀') + (-d19 / F₀') + (-d23 / F₀') =
      -(d1 + d5 + d7 + d11 + d13 + d17 + d19 + d23) / F₀' := by ring
  rw [h, hsum, neg_zero, zero_div]

/-- Functional-Equation-Preserving Control Theorem (`analytic-zero-audits`):
    Any differentiable zero trajectory `ρ : ℝ → ℂ` constrained to the critical line
    `Re(ρ(λ)) = 1/2` near `λ = 0` has strictly vertical initial velocity `Re(ρ'(0)) = 0`. -/
theorem critical_line_trajectory_vertical_velocity
    {ρ : ℝ → ℂ} {v : ℂ} (hderiv : HasDerivAt ρ v 0)
    (hcrit : (fun t : ℝ => (ρ t).re) =ᶠ[𝓝 0] fun _ => (1 / 2 : ℝ)) :
    v.re = 0 := by
  have hre : HasDerivAt (fun t : ℝ => (ρ t).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv
  have hconst : HasDerivAt (fun t : ℝ => (ρ t).re) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).congr_of_eventuallyEq hcrit
  exact hre.unique hconst

/-! ## 4. Finite-Height Simple-Zero Certificate Criterion (Hardy `Z_χ(t)`) -/

/-- Exact Finite-Height Simple-Zero Certificate Theorem:
    If a real function `Z : ℝ → ℝ` (e.g., Hardy's `Z(t)` or `Z_χ(t)`) is continuous on `[a, b]`,
    changes sign (`Z a < 0 < Z b`), and has strictly positive derivative `Z'(t) > 0` on `(a, b)`,
    then `Z` has a UNIQUE zero `t₀ ∈ (a, b)` and that zero is SIMPLE (`Z'(t₀) ≠ 0`). -/
theorem exists_unique_simple_zero_of_sign_change_deriv_pos
    {Z Z' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn Z (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt Z (Z' t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 < Z' t)
    (ha : Z a < 0) (hb : 0 < Z b) :
    ∃! t₀, t₀ ∈ Ioo a b ∧ Z t₀ = 0 ∧ Z' t₀ ≠ 0 := by
  have hstrict : StrictMonoOn Z (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx => by
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      exact hpos x hx
  have h0mem : (0 : ℝ) ∈ Icc (Z a) (Z b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨t₀, ht₀_icc, ht₀_zero⟩ := intermediate_value_Icc (le_of_lt hab) hcont h0mem
  have ht₀_ne_a : t₀ ≠ a := by
    intro h; subst h; linarith
  have ht₀_ne_b : t₀ ≠ b := by
    intro h; subst h; linarith
  have ht₀_ioo : t₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht₀_icc.1 ht₀_ne_a.symm, lt_of_le_of_ne ht₀_icc.2 ht₀_ne_b⟩
  refine ⟨t₀, ⟨ht₀_ioo, ht₀_zero, ne_of_gt (hpos t₀ ht₀_ioo)⟩, ?_⟩
  rintro t₁ ⟨ht₁_ioo, ht₁_zero, _⟩
  exact hstrict.injOn (Ioo_subset_Icc_self ht₁_ioo) ht₀_icc (ht₁_zero.trans ht₀_zero.symm)

/-! ## 5. Analytic Square-Free Density `1/ζ(2) = 6/π²` & CRT Wheel Ladder Bounds (`SymbolMathLab`) -/

/-- Exact reciprocal of `ζ(2)`: `(riemannZeta 2)⁻¹ = 6 / π²` in `ℂ`. -/
theorem inv_riemannZeta_two_eq_six_div_pi_sq :
    (riemannZeta 2)⁻¹ = (6 : ℂ) / ((Real.pi : ℂ) ^ 2) := by
  rw [riemannZeta_two, inv_div]

/-- Exact analytic upper-bound ladder for `SymbolMathFoundations.lean`:
    `6 / π²` (the asymptotic square-free density `1 / ζ(2) ≈ 0.607927`) lies strictly below
    every finite CRT prime-square wheel survival ratio `M = 900` (`16/25 = 0.64`),
    `M = 36` (`2/3 ≈ 0.6667`), and `M = 9` (`8/9 ≈ 0.8889`). -/
theorem six_div_pi_sq_lt_crt_wheel_bounds :
    6 / Real.pi ^ 2 < 16 / 25 ∧
    6 / Real.pi ^ 2 < 2 / 3 ∧
    6 / Real.pi ^ 2 < 8 / 9 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have h1 : 6 / Real.pi ^ 2 < 16 / 25 := by
    rw [div_lt_div_iff₀ hpi2_pos (by norm_num : (0 : ℝ) < 25)]
    nlinarith
  refine ⟨h1, by linarith, by linarith⟩

/-! ## 6. Quadratic Splitting Bridge: `ℤ[i]` (`chiM4`) × `ℤ[√2]` (`chi8`) ↔ `p ≡ 1 (mod 8)` -/

private lemma chi8_unit_re (u : (ZMod 24)ˣ) :
    (chi8 (u : ZMod 24)).re = if sgn8 (u : ZMod 24) then (-1 : ℝ) else 1 := by
  simpa [chi8, Units.isUnit] using mkMod24Char_apply_re sgn8 (by decide) (by decide) (u : ZMod 24)

/-- Gaussian Time-Lock axis (`ℤ[i]`): for any `p` coprime to `24` (e.g. any prime `p ≥ 5`),
    `chiM4 p = +1` iff `p ≡ 1 (mod 4)`. -/
theorem chiM4_eq_one_iff_mod_four (p : ℕ) (hcop : Nat.Coprime p 24) :
    (chiM4 (p : ZMod 24)).re = 1 ↔ p % 4 = 1 := by
  have hu : IsUnit (p : ZMod 24) := (ZMod.isUnit_iff_coprime p 24).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  have hre : (chiM4 (p : ZMod 24)).re = if sgnM4 (p : ZMod 24) then (-1 : ℝ) else 1 := by
    rw [← hu_eq]; exact chiM4_unit_re u
  have hval : ((p : ZMod 24).val) % 4 = p % 4 := by
    rw [ZMod.val_natCast]; omega
  have hodd : p % 2 = 1 := by
    have h2 : Nat.Coprime p 2 := hcop.coprime_dvd_right (by norm_num : 2 ∣ 24)
    exact Nat.odd_iff.mp (Nat.coprime_two_right.mp h2)
  have hsgn : sgnM4 (p : ZMod 24) = false ↔ p % 4 = 1 := by
    unfold sgnM4
    rw [hval]
    simp only [beq_eq_false_iff_ne]
    omega
  rw [hre]
  cases h : sgnM4 (p : ZMod 24)
  · simp [hsgn.mp h]
  · have hne : p % 4 ≠ 1 := fun h1 => by rw [hsgn.mpr h1] at h; cases h
    simp [hne]; norm_num

/-- Silver-Ratio / Berggren axis (`ℤ[√2]`): for any `p` coprime to `24` (e.g. any prime `p ≥ 5`),
    `chi8 p = +1` iff `p ≡ ±1 (mod 8)` (i.e. `p % 8 = 1 ∨ p % 8 = 7`). -/
theorem chi8_eq_one_iff_mod_eight (p : ℕ) (hcop : Nat.Coprime p 24) :
    (chi8 (p : ZMod 24)).re = 1 ↔ (p % 8 = 1 ∨ p % 8 = 7) := by
  have hu : IsUnit (p : ZMod 24) := (ZMod.isUnit_iff_coprime p 24).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  have hre : (chi8 (p : ZMod 24)).re = if sgn8 (p : ZMod 24) then (-1 : ℝ) else 1 := by
    rw [← hu_eq]; exact chi8_unit_re u
  have hval : ((p : ZMod 24).val) % 8 = p % 8 := by
    rw [ZMod.val_natCast]; omega
  have hodd : p % 2 = 1 := by
    have h2 : Nat.Coprime p 2 := hcop.coprime_dvd_right (by norm_num : 2 ∣ 24)
    exact Nat.odd_iff.mp (Nat.coprime_two_right.mp h2)
  have hsgn : sgn8 (p : ZMod 24) = false ↔ (p % 8 = 1 ∨ p % 8 = 7) := by
    unfold sgn8
    rw [hval]
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  rw [hre]
  cases h : sgn8 (p : ZMod 24)
  · simp [hsgn.mp h]
  · have hne : ¬ (p % 8 = 1 ∨ p % 8 = 7) := fun h17 => by rw [hsgn.mpr h17] at h; cases h
    simp [hne]; norm_num

/-- Simultaneous Splitting Locus (`GaussianPythagoreanTimeLock` ∩ `SilverRatioEllipticBridge`):
    For any `p` coprime to `24`, `chiM4 p = +1` (Gaussian `ℤ[i]` split) AND `chi8 p = +1`
    (Silver-Ratio `ℤ[√2]` split) hold simultaneously iff `p ≡ 1 (mod 8)`. -/
theorem gaussian_and_silver_simultaneous_split_iff (p : ℕ) (hcop : Nat.Coprime p 24) :
    ((chiM4 (p : ZMod 24)).re = 1 ∧ (chi8 (p : ZMod 24)).re = 1) ↔ p % 8 = 1 := by
  rw [chiM4_eq_one_iff_mod_four p hcop, chi8_eq_one_iff_mod_eight p hcop]
  omega

/-- Prime-level specialization: every prime `p ≥ 5` is automatically coprime to `24`,
    so `ℤ[i]` and `ℤ[√2]` split simultaneously at `p` iff `p ≡ 1 (mod 8)`. -/
theorem prime_ge_five_simultaneous_split_iff (p : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    ((chiM4 (p : ZMod 24)).re = 1 ∧ (chi8 (p : ZMod 24)).re = 1) ↔ p % 8 = 1 := by
  have h2 : ¬ (p ∣ 2) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ (p ∣ 3) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have hc2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr h2
  have hc3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr h3
  have hcop : Nat.Coprime p 24 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    exact (hc2.pow_right 3).mul_right hc3
  exact gaussian_and_silver_simultaneous_split_iff p hcop

end Mod24AnalyticBridge
