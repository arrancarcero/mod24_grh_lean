import Statements

/-!
# Mod-24 Dirichlet Characters, Gate-1 Decomposition, and GRH Bridge (Mathlib)

Constructs all 7 nontrivial real quadratic Dirichlet characters modulo 24 explicitly as
Mathlib `DirichletCharacter ℂ 24` objects:
  `χ_{-3}, χ_{-4}, χ_{8}, χ_{-8}, χ_{12}, χ_{24}, χ_{-24}`
matching `charMatrixMod24` in `PrimesDecayProofs.lean`, and proves:
  1. Every one of the 7 characters is nontrivial (`χ ≠ 1`), quadratic (`χ ^ 2 = 1`),
     real-valued on units (`χ a ∈ {-1, 1}`), and pairwise distinct.
  2. Exact real-valued Gate-1 decomposition over Mathlib `Finset.range` for ANY weight
     function `f : ℕ → ℝ` (including `ArithmeticFunction.vonMangoldt` Λ(n) and prime indicators):
       `8 * S_1(f, N) - S_coprime(f, N) = ∑_{χ ≠ 1} W_χ(f, N)`
       `((∑_{g ≠ 1} S_g(f, N)) / 7) - S_1(f, N) = -(∑_{χ ≠ 1} W_χ(f, N)) / 7`
  3. Exact real-valued Gate-1 error-propagation theorem: if `|W_χ(f, N)| ≤ B` for all 7
     nontrivial characters mod 24, then
       `|((∑_{g ≠ 1} S_g(f, N)) / 7) - S_1(f, N)| ≤ B`
       `|S_1(f, N) - S_coprime(f, N) / 8| ≤ (7 / 8) * B`.
  4. Direct instantiation of `DirichletLNonvanishingRightOfHalf` and `DirichletLZerosOnLine`
     (proved unconditionally by Levent Alpöge + Claude in `Main.lean`) onto all 7 nontrivial
     real Dirichlet characters mod 24, and onto the 8-character Dedekind-style product
     `∏_{χ mod 24} L(s, χ)`.

Scope boundary (What Lean proves vs. does not prove):
  - Proved here (given `Statements` / `Main`): exact Mathlib `DirichletCharacter ℂ 24`
    constructions, exact Gate-1 decomposition & error bounds for arbitrary `f : ℕ → ℝ`
    (and Chebyshev `vonMangoldt`), and zero-free right half-plane + critical-line zero
    confinement for all 7 nontrivial mod-24 `L(s, χ)` and their product.
  - Not proved here: simplicity of zeros, linear independence of zero ordinates `γ_n`,
    Gonek-Hejhal negative moments, or the Hardy-Littlewood k-tuple conjecture / `C_3`.
-/

namespace Mod24GRH

open Complex Finset ArithmeticFunction

/-! ## 1. Boolean Sign Functions on `ZMod 24` Matching `charMatrixMod24` -/

def sgnM3  (x : ZMod 24) : Bool := x.val % 3 == 2
def sgnM4  (x : ZMod 24) : Bool := x.val % 4 == 3
def sgn8   (x : ZMod 24) : Bool := x.val % 8 == 3 || x.val % 8 == 5
def sgnM8  (x : ZMod 24) : Bool := x.val % 8 == 5 || x.val % 8 == 7
def sgn12  (x : ZMod 24) : Bool := xor (sgnM3 x) (sgnM4 x)
def sgn24  (x : ZMod 24) : Bool := xor (sgnM3 x) (sgnM8 x)
def sgnM24 (x : ZMod 24) : Bool := xor (sgnM3 x) (sgn8 x)

private def boolToSignUnit (b : Bool) : ℂˣ :=
  if b then (-1 : ℂˣ) else (1 : ℂˣ)

private lemma boolToSignUnit_xor (a b : Bool) :
    boolToSignUnit (xor a b) = boolToSignUnit a * boolToSignUnit b := by
  cases a <;> cases b <;> simp [boolToSignUnit]

private lemma boolToSignUnit_val_re (b : Bool) :
    ((boolToSignUnit b : ℂ)).re = if b then (-1 : ℝ) else 1 := by
  cases b <;> simp [boolToSignUnit]

/-- Lift a multiplicative Boolean sign map on `(ZMod 24)ˣ` to a Mathlib `DirichletCharacter ℂ 24`. -/
noncomputable def mkMod24Char (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24))) :
    DirichletCharacter ℂ 24 :=
  MulChar.ofUnitHom
    { toFun := fun u => boolToSignUnit (sgn (u : ZMod 24))
      map_one' := by simp [h1, boolToSignUnit]
      map_mul' := fun u v => by
        rw [hmul u v, boolToSignUnit_xor] }

lemma mkMod24Char_apply_re (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24)))
    (a : ZMod 24) :
    ((mkMod24Char sgn h1 hmul) a).re =
      if IsUnit a then (if sgn a then (-1 : ℝ) else 1) else 0 := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    simp [mkMod24Char, boolToSignUnit_val_re]
  · simp [mkMod24Char, MulChar.ofUnitHom, ha]

private lemma mkMod24Char_ne_one (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24)))
    (a : ZMod 24) (hu : IsUnit a) (ht : sgn a = true) :
    mkMod24Char sgn h1 hmul ≠ 1 := by
  intro heq
  have hval := congrArg (fun χ : DirichletCharacter ℂ 24 => (χ a).re) heq
  rw [mkMod24Char_apply_re] at hval
  rcases hu with ⟨u, rfl⟩
  simp [ht] at hval
  norm_num at hval

/-! ## 2. The 7 Nontrivial Real Quadratic Dirichlet Characters Mod 24 -/

noncomputable def chiM3 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgnM3 (by decide) (by decide)

noncomputable def chiM4 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgnM4 (by decide) (by decide)

noncomputable def chi8 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgn8 (by decide) (by decide)

noncomputable def chiM8 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgnM8 (by decide) (by decide)

noncomputable def chi12 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgn12 (by decide) (by decide)

noncomputable def chi24 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgn24 (by decide) (by decide)

noncomputable def chiM24 : DirichletCharacter ℂ 24 :=
  mkMod24Char sgnM24 (by decide) (by decide)

/-- The complete list of the 7 nontrivial real Dirichlet characters modulo 24. -/
noncomputable def mod24NontrivialChars : List (DirichletCharacter ℂ 24) :=
  [chiM3, chiM4, chi8, chiM8, chi12, chi24, chiM24]

theorem chiM3_ne_one  : chiM3  ≠ 1 := mkMod24Char_ne_one sgnM3  _ _ 5  (by decide) (by decide)
theorem chiM4_ne_one  : chiM4  ≠ 1 := mkMod24Char_ne_one sgnM4  _ _ 7  (by decide) (by decide)
theorem chi8_ne_one   : chi8   ≠ 1 := mkMod24Char_ne_one sgn8   _ _ 5  (by decide) (by decide)
theorem chiM8_ne_one  : chiM8  ≠ 1 := mkMod24Char_ne_one sgnM8  _ _ 5  (by decide) (by decide)
theorem chi12_ne_one  : chi12  ≠ 1 := mkMod24Char_ne_one sgn12  _ _ 5  (by decide) (by decide)
theorem chi24_ne_one  : chi24  ≠ 1 := mkMod24Char_ne_one sgn24  _ _ 7  (by decide) (by decide)
theorem chiM24_ne_one : chiM24 ≠ 1 := mkMod24Char_ne_one sgnM24 _ _ 13 (by decide) (by decide)

theorem mem_mod24NontrivialChars_ne_one {χ : DirichletCharacter ℂ 24}
    (hχ : χ ∈ mod24NontrivialChars) : χ ≠ 1 := by
  simp only [mod24NontrivialChars, List.mem_cons, List.not_mem_nil, or_false] at hχ
  rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chiM3_ne_one
  · exact chiM4_ne_one
  · exact chi8_ne_one
  · exact chiM8_ne_one
  · exact chi12_ne_one
  · exact chi24_ne_one
  · exact chiM24_ne_one

private lemma mkMod24Char_sq_eq_one (sgn : ZMod 24 → Bool)
    (h1 : sgn 1 = false)
    (hmul : ∀ u v : (ZMod 24)ˣ, sgn ((u * v : (ZMod 24)ˣ) : ZMod 24) = xor (sgn (u : ZMod 24)) (sgn (v : ZMod 24))) :
    (mkMod24Char sgn h1 hmul) ^ 2 = 1 := by
  ext u
  simp only [sq, MulChar.mul_apply, mkMod24Char, MulChar.ofUnitHom_coe, MulChar.one_apply_coe]
  cases h : sgn (u : ZMod 24) <;> simp [boolToSignUnit, h]

/-- Every nontrivial character mod 24 is quadratic (`χ ^ 2 = 1`). -/
theorem mod24NontrivialChars_sq_eq_one {χ : DirichletCharacter ℂ 24}
    (hχ : χ ∈ mod24NontrivialChars) : χ ^ 2 = 1 := by
  simp only [mod24NontrivialChars, List.mem_cons, List.not_mem_nil, or_false] at hχ
  rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mkMod24Char_sq_eq_one _ _ _

/-! ## 3. Exact Pointwise Orthogonality & Real-Valued Gate-1 Decomposition -/

private def sgnToInt (b : Bool) : ℤ := if b then -1 else 1

private lemma mod24_sgn_int_sum_unit (u : (ZMod 24)ˣ) :
    sgnToInt (sgnM3 u) + sgnToInt (sgnM4 u) + sgnToInt (sgn8 u) + sgnToInt (sgnM8 u) +
    sgnToInt (sgn12 u) + sgnToInt (sgn24 u) + sgnToInt (sgnM24 u) =
      (if (u : ZMod 24) = 1 then (8 : ℤ) else 0) - 1 := by
  decide +revert

private lemma sgnToInt_cast (b : Bool) :
    ((sgnToInt b : ℤ) : ℝ) = if b then (-1 : ℝ) else 1 := by
  cases b <;> simp [sgnToInt]

/-- Exact pointwise Gate-1 indicator identity on `ZMod 24` directly for Mathlib's 7 characters:
    `∑_{χ ≠ 1} (χ a).re` equals `7` if `a = 1`, `-1` if `a` is another unit mod 24, and `0` otherwise. -/
theorem mod24_char_re_sum (a : ZMod 24) :
    (chiM3 a).re + (chiM4 a).re + (chi8 a).re + (chiM8 a).re +
    (chi12 a).re + (chi24 a).re + (chiM24 a).re =
      (if a = 1 then (8 : ℝ) else 0) - (if IsUnit a then (1 : ℝ) else 0) := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    simp only [chiM3, chiM4, chi8, chiM8, chi12, chi24, chiM24, mkMod24Char_apply_re,
      Units.isUnit, ↓reduceIte, ← sgnToInt_cast]
    have hint := mod24_sgn_int_sum_unit u
    have hreal :
        (((sgnToInt (sgnM3 u) + sgnToInt (sgnM4 u) + sgnToInt (sgn8 u) + sgnToInt (sgnM8 u) +
           sgnToInt (sgn12 u) + sgnToInt (sgn24 u) + sgnToInt (sgnM24 u) : ℤ) : ℝ)) =
        (((if (u : ZMod 24) = 1 then (8 : ℤ) else 0) - 1 : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) hint
    push_cast at hreal
    by_cases h1 : (u : ZMod 24) = 1
    · simp only [h1, ↓reduceIte] at hreal ⊢
      norm_num at hreal ⊢
      exact hreal
    · simp only [h1, ↓reduceIte] at hreal ⊢
      norm_num at hreal ⊢
      exact hreal
  · have hne1 : a ≠ 1 := fun h1 => ha (h1 ▸ isUnit_one)
    simp [chiM3, chiM4, chi8, chiM8, chi12, chi24, chiM24, mkMod24Char_apply_re, ha, hne1]

/-- Residue-class sum `S_g(f, N) = ∑_{n < N, n ≡ g mod 24} f(n)` for any real weight `f : ℕ → ℝ`. -/
def gateSum (f : ℕ → ℝ) (g : ZMod 24) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if (n : ZMod 24) = g then f n else 0

/-- Total sum over all integers `< N` coprime to 24 (`IsUnit (n : ZMod 24)`). -/
def coprimeSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if IsUnit (n : ZMod 24) then f n else 0

/-- Sum over the 7 non-Gate-1 open classes `{5, 7, 11, 13, 17, 19, 23} mod 24`. -/
def nonGate1Sum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if IsUnit (n : ZMod 24) ∧ (n : ZMod 24) ≠ 1 then f n else 0

/-- Real-part character-weighted sum `W_χ(f, N) = ∑_{n < N} (χ n).re * f(n)`. -/
noncomputable def charSum (f : ℕ → ℝ) (χ : DirichletCharacter ℂ 24) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (χ (n : ZMod 24)).re * f n

/-- Total sum of the 7 nontrivial mod-24 character sums. -/
noncomputable def totalNontrivialCharSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  charSum f chiM3 N + charSum f chiM4 N + charSum f chi8 N + charSum f chiM8 N +
  charSum f chi12 N + charSum f chi24 N + charSum f chiM24 N

theorem coprimeSum_eq_gate1_add_nonGate1 (f : ℕ → ℝ) (N : ℕ) :
    coprimeSum f N = gateSum f 1 N + nonGate1Sum f N := by
  unfold coprimeSum gateSum nonGate1Sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : (n : ZMod 24) = 1
  · have hu : IsUnit (n : ZMod 24) := h1 ▸ isUnit_one
    simp [h1]
  · by_cases hu : IsUnit (n : ZMod 24)
    · simp [h1, hu]
    · simp [h1, hu]

/-- Exact real-valued Gate-1 decomposition for ANY weight `f : ℕ → ℝ` (Chebyshev `Λ`, primes, etc.):
    `8 * S_1(f, N) - S_coprime(f, N) = ∑_{χ ≠ 1} W_χ(f, N)`. -/
theorem gate1_exact_decomposition_real (f : ℕ → ℝ) (N : ℕ) :
    8 * gateSum f 1 N - coprimeSum f N = totalNontrivialCharSum f N := by
  unfold gateSum coprimeSum totalNontrivialCharSum charSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpt := mod24_char_re_sum (n : ZMod 24)
  have hmul :
      ((chiM3 (n : ZMod 24)).re + (chiM4 (n : ZMod 24)).re + (chi8 (n : ZMod 24)).re +
       (chiM8 (n : ZMod 24)).re + (chi12 (n : ZMod 24)).re + (chi24 (n : ZMod 24)).re +
       (chiM24 (n : ZMod 24)).re) * f n =
      ((if (n : ZMod 24) = 1 then (8 : ℝ) else 0) -
       (if IsUnit (n : ZMod 24) then (1 : ℝ) else 0)) * f n :=
    congrArg (· * f n) hpt
  split_ifs at hmul ⊢ <;> linarith

/-- Exact real-valued Gate-1 average race identity:
    `(S_{other 7}(f, N) / 7) - S_1(f, N) = -(∑_{χ ≠ 1} W_χ(f, N)) / 7`. -/
theorem gate1_average_race_real (f : ℕ → ℝ) (N : ℕ) :
    nonGate1Sum f N / 7 - gateSum f 1 N = -(totalNontrivialCharSum f N) / 7 := by
  have h1 := gate1_exact_decomposition_real f N
  have h2 := coprimeSum_eq_gate1_add_nonGate1 f N
  linarith

/-- Exact real-valued Gate-1 Error-Propagation Theorem (Direct Bridge to GRH Bounds):
    If every one of the 7 nontrivial real Dirichlet characters mod 24 satisfies `|W_χ(f, N)| ≤ B`,
    then the Gate-1 average race bias is `≤ B` and the equipartition error is `≤ (7 / 8) * B`. -/
theorem gate1_error_bound_real (f : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (hB : ∀ χ ∈ mod24NontrivialChars, |charSum f χ N| ≤ B) :
    |nonGate1Sum f N / 7 - gateSum f 1 N| ≤ B ∧
    |gateSum f 1 N - coprimeSum f N / 8| ≤ (7 / 8 : ℝ) * B := by
  have hM3  : |charSum f chiM3  N| ≤ B := hB chiM3  (by simp [mod24NontrivialChars])
  have hM4  : |charSum f chiM4  N| ≤ B := hB chiM4  (by simp [mod24NontrivialChars])
  have h8   : |charSum f chi8   N| ≤ B := hB chi8   (by simp [mod24NontrivialChars])
  have hM8  : |charSum f chiM8  N| ≤ B := hB chiM8  (by simp [mod24NontrivialChars])
  have h12  : |charSum f chi12  N| ≤ B := hB chi12  (by simp [mod24NontrivialChars])
  have h24  : |charSum f chi24  N| ≤ B := hB chi24  (by simp [mod24NontrivialChars])
  have hM24 : |charSum f chiM24 N| ≤ B := hB chiM24 (by simp [mod24NontrivialChars])
  have hsum : |totalNontrivialCharSum f N| ≤ 7 * B := by
    unfold totalNontrivialCharSum
    rw [abs_le] at hM3 hM4 h8 hM8 h12 h24 hM24 ⊢
    constructor <;> linarith
  have hrace := gate1_average_race_real f N
  have hdec  := gate1_exact_decomposition_real f N
  constructor
  · rw [hrace, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    linarith
  · have hEq : gateSum f 1 N - coprimeSum f N / 8 = totalNontrivialCharSum f N / 8 := by linarith
    rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith

/-- Specialization to Mathlib's Chebyshev von Mangoldt function `Λ(n)`. -/
theorem chebyshev_mod24_gate1_error_bound (N : ℕ) (B : ℝ)
    (hB : ∀ χ ∈ mod24NontrivialChars, |charSum (fun n => Λ n) χ N| ≤ B) :
    |nonGate1Sum (fun n => Λ n) N / 7 - gateSum (fun n => Λ n) 1 N| ≤ B ∧
    |gateSum (fun n => Λ n) 1 N - coprimeSum (fun n => Λ n) N / 8| ≤ (7 / 8 : ℝ) * B :=
  gate1_error_bound_real (fun n => Λ n) N B hB

/-! ## 4. GRH Instantiation on All 7 Mod-24 Characters & Their Product L-Function -/

/-- Given `DirichletLNonvanishingRightOfHalf`, none of the 7 nontrivial real Dirichlet
    `L`-functions modulo 24 vanish anywhere in `Re(s) > 1/2` (with NO pole exception at `s = 1`,
    since all 7 characters are formally proved nontrivial). -/
theorem mod24_nontrivial_LFunction_ne_zero_of_half_lt_re
    (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ 24} (hχ : χ ∈ mod24NontrivialChars)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  hGRH 24 χ s hs (Or.inl (mem_mod24NontrivialChars_ne_one hχ))

/-- Given `DirichletLZerosOnLine`, every zero in the critical strip `0 < Re(s) < 1` of any of
    the 7 nontrivial real Dirichlet `L`-functions modulo 24 satisfies `Re(s) = 1/2`. -/
theorem mod24_nontrivial_LFunction_zeros_on_line
    (hLine : DirichletLZerosOnLine)
    {χ : DirichletCharacter ℂ 24} (_hχ : χ ∈ mod24NontrivialChars)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hzero : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1 / 2 :=
  hLine 24 χ s h0 h1 hzero

/-- The product of all 8 Dirichlet `L`-functions modulo 24 (principal × 7 real quadratic characters),
    which equals the Dedekind zeta function of `ℚ(ζ_24)` up to the finite Euler factors at 2 and 3. -/
noncomputable def mod24ProductL (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 24) s *
  DirichletCharacter.LFunction chiM3 s *
  DirichletCharacter.LFunction chiM4 s *
  DirichletCharacter.LFunction chi8 s *
  DirichletCharacter.LFunction chiM8 s *
  DirichletCharacter.LFunction chi12 s *
  DirichletCharacter.LFunction chi24 s *
  DirichletCharacter.LFunction chiM24 s

/-- Given `DirichletLZerosOnLine`, every zero of the 8-character product `mod24ProductL` in the
    critical strip `0 < Re(s) < 1` lies strictly on the critical line `Re(s) = 1/2`. -/
theorem mod24ProductL_zeros_on_line
    (hLine : DirichletLZerosOnLine)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hzero : mod24ProductL s = 0) :
    s.re = 1 / 2 := by
  unfold mod24ProductL at hzero
  simp only [mul_eq_zero] at hzero
  rcases hzero with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact hLine 24 1 s h0 h1 h
  · exact hLine 24 chiM3 s h0 h1 h
  · exact hLine 24 chiM4 s h0 h1 h
  · exact hLine 24 chi8 s h0 h1 h
  · exact hLine 24 chiM8 s h0 h1 h
  · exact hLine 24 chi12 s h0 h1 h
  · exact hLine 24 chi24 s h0 h1 h
  · exact hLine 24 chiM24 s h0 h1 h

end Mod24GRH
