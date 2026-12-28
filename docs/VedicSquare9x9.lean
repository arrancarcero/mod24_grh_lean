/-!
# VedicSquare9x9 — Pure Lean 4 Verification of the 0–9 / 9×9 Digital-Root Table

Standalone, zero-dependency Lean 4 (`v4.37.1`) formalization of the exact infinite
symmetries behind the `0–9` / `9×9` digital-root multiplication table explored by
`R_Umbrella-Skycero` (https://rpubs.com/R_Umbrella-Skycero), connecting to the mod-9
wheel in `SymbolMathFoundations.lean` and the `M = 9` (`8/9`) wheel bound in
`Mod24AnalyticBridge.lean`.

## What Lean Proves vs. Does Not Prove
- **What Lean 4 proves (kernel-certified, zero `sorry`, zero `native_decide`):**
  1. `dr_mul_eq_dr_mul_dr` & `dr_add_eq_dr_add_dr`: Digital root respects multiplication
     and addition for ALL natural numbers `a, b : Nat` — so the finite `9×9` table encodes
     the exact mod-9 shadow of multiplication out to infinity.
  2. `dr_zero_absorbs_*` & `dr_nine_absorbs_*`: Exact `0` and `9` absorbing L-frames.
  3. `dr_mul_comm`, `dr_mul_double_complement`, `dr_row_reversal`: Diagonal symmetry and
     exact mirror/row-reversal symmetry `(9 - a)(9 - b) ≡ a·b (mod 9)` in the `1..8` core.
  4. `dr_interior_nine_iff`: Inside `1 ≤ a ≤ 8, 1 ≤ b ≤ 8`, `dr (a * b) = 9` holds IF AND
     ONLY IF `a ∈ {3, 6}` and `b ∈ {3, 6}` (the exact 4 interior `9`s).
  5. `dr_prime_void_lanes`: Any integer `p > 3` with `dr p = 6` or `dr p = 9` is divisible
     by `3` (composite).
  6. `subshell_cap_mod9_step` & `gallium_subshell_dr_values`: Quantum subshell capacities
     `2 * (2 * ℓ + 1) = 4 * ℓ + 2` step by `+4 (mod 9)` (giving `s→2, p→6, d→1, f→5`).
- **What Lean 4 does NOT prove:**
  - Any physical QCD, gluon-exchange, CP-symmetry, or particle-collision conservation law.
  - That empirical k-means clusters on the `(x, y)` digital-root grid reflect physical
    symmetry groups (those are Tier C exploratory visualizations, distinct from Tier A
    modular-ring algebra above).
  - Unproven conjectures (Riemann Hypothesis, Chowla's Conjecture, or odd perfect existence).
-/

namespace VedicSquare9x9

/-- Canonical digital root: `0` maps to `0`; every positive `n` maps to `1..9`. -/
def dr (n : Nat) : Nat :=
  if n = 0 then 0 else ((n - 1) % 9) + 1

theorem dr_mod9 (n : Nat) : dr n % 9 = n % 9 := by
  unfold dr
  by_cases h : n = 0
  · subst h; rfl
  · simp [h]; omega

theorem dr_eq_of_pos_mod9_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hmod : a % 9 = b % 9) :
    dr a = dr b := by
  unfold dr
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp [ha0, hb0]; omega

/-- Exact multiplication law to infinity: `dr (a * b) = dr (dr a * dr b)` for all `a, b : Nat`. -/
theorem dr_mul_eq_dr_mul_dr (a b : Nat) : dr (a * b) = dr (dr a * dr b) := by
  by_cases ha : a = 0
  · subst ha; simp [dr]
  · by_cases hb : b = 0
    · subst hb; simp [dr]
    · have hab : 0 < a * b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      have hda : 0 < dr a := by unfold dr; simp [ha]
      have hdb : 0 < dr b := by unfold dr; simp [hb]
      apply dr_eq_of_pos_mod9_eq hab (Nat.mul_pos hda hdb)
      rw [Nat.mul_mod, Nat.mul_mod (dr a) (dr b), dr_mod9, dr_mod9]

theorem dr_zero : dr 0 = 0 := rfl

/-- Idempotence of digital root: `dr (dr n) = dr n`. -/
theorem dr_idem (n : Nat) : dr (dr n) = dr n := by
  unfold dr
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

/-- Exact addition law to infinity: `dr (a + b) = dr (dr a + dr b)` for all `a, b : Nat`. -/
theorem dr_add_eq_dr_add_dr (a b : Nat) : dr (a + b) = dr (dr a + dr b) := by
  by_cases ha : a = 0
  · subst ha; simp only [dr_zero, Nat.zero_add, dr_idem]
  · by_cases hb : b = 0
    · subst hb; simp only [dr_zero, Nat.add_zero, dr_idem]
    · have hda : 0 < dr a := by unfold dr; simp [ha]
      apply dr_eq_of_pos_mod9_eq (by omega) (by omega)
      rw [Nat.add_mod, Nat.add_mod (dr a) (dr b), dr_mod9, dr_mod9]

/-- Dark-purple absorbing `0` L-frame. -/
theorem dr_zero_absorbs_left (b : Nat) : dr (0 * b) = 0 := by simp [dr]
theorem dr_zero_absorbs_right (a : Nat) : dr (a * 0) = 0 := by simp [dr]

/-- Yellow absorbing `9` L-frame for every positive integer. -/
theorem dr_nine_absorbs_left {b : Nat} (hb : 0 < b) : dr (9 * b) = 9 := by
  unfold dr
  have hne : 9 * b ≠ 0 := by omega
  simp [hne]; omega

theorem dr_nine_absorbs_right {a : Nat} (ha : 0 < a) : dr (a * 9) = 9 := by
  rw [Nat.mul_comm]
  exact dr_nine_absorbs_left ha

/-- Main-diagonal symmetry of the table. -/
theorem dr_mul_comm (a b : Nat) : dr (a * b) = dr (b * a) := by
  rw [Nat.mul_comm]

/-- Exact double-reflection symmetry inside the `1..8 × 1..8` core:
    `(9 - a) * (9 - b)` has the exact same digital root as `a * b`. -/
theorem dr_mul_double_complement {a b : Nat}
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hb1 : 1 ≤ b) (hb8 : b ≤ 8) :
    dr ((9 - a) * (9 - b)) = dr (a * b) := by
  apply dr_eq_of_pos_mod9_eq (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have hcalc : (9 - a) * (9 - b) + 9 * (a + b) = 81 + a * b := by
    have h1 : (9 - a) * (9 - b) + (9 - a) * b = (9 - a) * 9 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (9 - a) * b + a * b = 9 * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : (9 - a) * 9 + a * 9 = 81 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have ha9 : a * 9 = 9 * a := Nat.mul_comm a 9
    omega
  have hmod1 : ((9 - a) * (9 - b) + 9 * (a + b)) % 9 = (9 - a) * (9 - b) % 9 := by omega
  have hmod2 : (81 + a * b) % 9 = (a * b) % 9 := by omega
  rw [← hmod1, hcalc, hmod2]

/-- Exact row/column reversal symmetry inside the `1..8 × 1..8` core:
    row `9 - a` equals column `9 - b` swapped (`dr ((9-a)*b) = dr (a*(9-b))`). -/
theorem dr_row_reversal {a b : Nat}
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hb1 : 1 ≤ b) (hb8 : b ≤ 8) :
    dr ((9 - a) * b) = dr (a * (9 - b)) := by
  apply dr_eq_of_pos_mod9_eq (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h1 : (9 - a) * b + a * b = 9 * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h2 : a * (9 - b) + a * b = 9 * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  omega

/-- The 4 interior yellow `9`s: for `1 ≤ a, b ≤ 8`, `dr (a * b) = 9` iff `a, b ∈ {3, 6}`. -/
theorem dr_interior_nine_iff {a b : Nat}
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hb1 : 1 ≤ b) (hb8 : b ≤ 8) :
    dr (a * b) = 9 ↔ (a = 3 ∨ a = 6) ∧ (b = 3 ∨ b = 6) := by
  unfold dr
  have hne : a * b ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  simp [hne]
  constructor
  · intro h
    have h9 : (a * b) % 9 = 0 := by omega
    -- Exhaustive arithmetic check on the tiny `8×8` box via `omega`
    have hcases : (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8) ∧
                  (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8) := by omega
    rcases hcases with ⟨ha, hb⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> omega

/-- Prime void lanes: every integer `p` with `dr p = 6` or `dr p = 9` is divisible by `3`
    (so every such `p > 3` is composite). -/
theorem dr_prime_void_lanes {p : Nat} (h : dr p = 6 ∨ dr p = 9) :
    3 ∣ p := by
  have hm := dr_mod9 p
  have h3 : p % 3 = 0 := by rcases h with h | h <;> omega
  exact Nat.dvd_of_mod_eq_zero h3

theorem dr_prime_void_lanes_composite {p : Nat} (hp : p > 3) (h : dr p = 6 ∨ dr p = 9) :
    ∃ d : Nat, 1 < d ∧ d < p ∧ d ∣ p :=
  ⟨3, by omega, by omega, dr_prime_void_lanes h⟩

/-- Quantum subshell electron capacity `2 * (2 * ℓ + 1) = 4 * ℓ + 2` steps by `+4 (mod 9)`. -/
def subshellCap (l : Nat) : Nat := 2 * (2 * l + 1)

theorem subshell_cap_mod9_step (l : Nat) :
    subshellCap (l + 1) % 9 = (subshellCap l % 9 + 4) % 9 := by
  unfold subshellCap
  omega

/-- Decimal metric-prefix invariance: scaling any integer by `10^k` leaves `dr` unchanged
    because `10 ≡ 1 (mod 9)` (`eV ↔ keV ↔ MeV ↔ GeV` preserves `dr` identically). -/
theorem dr_decimal_scale_invariant (k n : Nat) : dr (10 ^ k * n) = dr n := by
  by_cases hn : n = 0
  · subst hn; simp [dr]
  · have hpow : 10 ^ k % 9 = 1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hpos : 0 < 10 ^ k * n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_ne_zero hn)
    apply dr_eq_of_pos_mod9_eq hpos (Nat.pos_of_ne_zero hn)
    rw [Nat.mul_mod, hpow, Nat.one_mul, Nat.mod_mod]

/-- Exact digital roots of filled `s, p, d, f` subshells (`2, 6, 10, 14` → `2, 6, 1, 5`). -/
theorem gallium_subshell_dr_values :
    dr (subshellCap 0) = 2 ∧
    dr (subshellCap 1) = 6 ∧
    dr (subshellCap 2) = 1 ∧
    dr (subshellCap 3) = 5 ∧
    dr 1 = 1 := by
  decide

end VedicSquare9x9

#print axioms VedicSquare9x9.dr_mul_eq_dr_mul_dr
#print axioms VedicSquare9x9.dr_add_eq_dr_add_dr
#print axioms VedicSquare9x9.dr_zero_absorbs_left
#print axioms VedicSquare9x9.dr_nine_absorbs_left
#print axioms VedicSquare9x9.dr_mul_double_complement
#print axioms VedicSquare9x9.dr_row_reversal
#print axioms VedicSquare9x9.dr_interior_nine_iff
#print axioms VedicSquare9x9.dr_idem
#print axioms VedicSquare9x9.dr_prime_void_lanes
#print axioms VedicSquare9x9.dr_prime_void_lanes_composite
#print axioms VedicSquare9x9.dr_decimal_scale_invariant
#print axioms VedicSquare9x9.subshell_cap_mod9_step
#print axioms VedicSquare9x9.gallium_subshell_dr_values
