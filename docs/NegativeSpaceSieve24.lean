/-!
# NegativeSpaceSieve24 — Pure Lean 4 Proof of the Mod-24 Negative-Space Sieve

Standalone, zero-dependency Lean 4 (`v4.37.1`) formalization connecting the
**Negative-Space Centroid Sieve Conjecture** (`R_Umbrella-Skycero`,
https://rpubs.com/R_Umbrella-Skycero) directly to the `9×9` digital-root wheel
(`VedicSquare9x9.lean`) and the `mod24_grh_lean` GRH formalization.

## What Lean Proves vs. Does Not Prove (Tier A vs. Tier B/C Scope)
- **Tier A — Proved unconditionally here (kernel-certified, zero `sorry`, zero `native_decide`):**
  1. `mod24_partition_16_plus_8`: Among `0..23`, exactly `8` residues are coprime to `24`
     (`{1,5,7,11,13,17,19,23}`) and exactly `16` are divisible by `2` or `3` (`16 + 8 = 24`).
  2. `tesseract_count_match`: The 4D tesseract f-vector `(V, E, F, C) = (16, 32, 24, 8)`
     satisfies Euler's 4D formula `V - E + F - C = 0` and `V + C = F = 24`.
  3. `prime_ge_five_on_8_spokes` & `prime_sq_mod24_eq_one`: Every prime `p ≥ 5` lies on one
     of the `8` coprime spokes and satisfies `p² % 24 = 1`.
  4. `twenty_four_is_max_unit_square_mod`: **`24` is the UNIQUE LARGEST integer `n ≥ 1`**
     such that every `u` coprime to `n` satisfies `u² ≡ 1 (mod n)` (proves `n ∣ 24`, hence `n ≤ 24`).
  5. `negative_space_prime_iff`: For ALL `n ≥ 5`, `n` is prime **if and only if** `n` lies
     on one of the `8` spokes AND is NOT a product `a * b` of two integers `a, b ≥ 5` on the
     `8` spokes (exact complementary negative-space locus of primes!).
  6. `spoke_avoids_mod9_void_lanes`: Every integer on the `8` mod-24 spokes has digital root
     `dr n ∉ {0, 3, 6, 9}`, connecting the mod-24 sieve directly to the `9×9` Vedic Square.
  7. `units24_cube_left_inv`, `units24_cube_right_inv`, `units24_cube_mul_hom`,
     `units24_cube_order_two`: Exact group isomorphism `(ℤ/24ℤ)× ≅ (ℤ/2ℤ)³` — the `8` open
     mod-24 spokes literally form the `8` vertices of a 3D cube under `(chiM4, chiM3, chi8)`.
  8. `cell24_eq_tesseract_plus_16cell` & `cell24_vertex_degree_8_edges_96`: The regular 4D
     **24-cell** (`24` distinct integer-scaled vertices on the 4-sphere `‖v‖² = 4`) splits
     exactly as a disjoint union of an inscribed **tesseract (`16` vertices `{±1}⁴`)** and its
     dual **16-cell (`8` vertices `±2·eᵢ`)**, with every vertex having exact degree `8` at
     squared distance `4` (`24 × 8 / 2 = 96` edges).
- **Tier B / Not Proved Here:**
  - The tesseract `(16, 24, 8)` matching is a combinatorial **count correspondence**, not a
    group isomorphism between tesseract faces and `C₂₄` (nor does the 3D deltoidal
    icositetrahedron equal the 4D 24-cell).
  - This exact negative-space characterization is equivalent to wheel-mod-24 trial division;
    it does not establish a sub-exponential prime-testing or integer-factoring algorithm.
-/

namespace NegativeSpaceSieve24

/-- Predicate: `n` is prime (pure core Lean 4, zero Mathlib dependency). -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Predicate: `n mod 24` lies on one of the `8` coprime spokes `{1,5,7,11,13,17,19,23}`. -/
def onSpoke (n : Nat) : Prop :=
  let r := n % 24
  r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23

/-- Decidable Boolean test for `onSpoke`. -/
def onSpokeB (n : Nat) : Bool :=
  let r := n % 24
  r == 1 || r == 5 || r == 7 || r == 11 || r == 13 || r == 17 || r == 19 || r == 23

theorem onSpoke_iff_coprime_2_3 (n : Nat) : onSpoke n ↔ ¬(2 ∣ n) ∧ ¬(3 ∣ n) := by
  unfold onSpoke
  omega

/-- Digital root (same canonical definition as `VedicSquare9x9.lean`). -/
def dr (n : Nat) : Nat :=
  if n = 0 then 0 else ((n - 1) % 9) + 1

-- ============================================================================
-- 1. EXACT 24 = 16 + 8 PARTITION & TESSERACT f-VECTOR COUNT MATCH
-- ============================================================================

def residues24 : List Nat := List.range 24

/-- Exactly `8` spokes are coprime to `24` and exactly `16` are excluded (`16 + 8 = 24`). -/
theorem mod24_partition_16_plus_8 :
    (residues24.filter onSpokeB).length = 8 ∧
    (residues24.filter (fun r => !onSpokeB r)).length = 16 ∧
    8 + 16 = 24 := by
  decide

/-- 4D tesseract f-vector `(V=16, E=32, F=24, C=8)`: Euler sum is `0` and `V + C = F`. -/
theorem tesseract_count_match :
    (16 : Int) - 32 + 24 - 8 = 0 ∧ 16 + 8 = 24 := by
  decide

-- ============================================================================
-- 2. PRIMES ≥ 5 ON THE 8 SPOKES & `p² ≡ 1 (mod 24)`
-- ============================================================================

theorem prime_ge_five_on_8_spokes {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    onSpoke p := by
  rw [onSpoke_iff_coprime_2_3]
  constructor
  · intro h2
    rcases hp.2 2 h2 with h | h <;> omega
  · intro h3
    rcases hp.2 3 h3 with h | h <;> omega

theorem prime_sq_mod24_eq_one {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    p * p % 24 = 1 := by
  have hs := prime_ge_five_on_8_spokes hp h5
  unfold onSpoke at hs
  rw [Nat.mul_mod]
  rcases hs with h | h | h | h | h | h | h | h <;> rw [h]

/-- Every integer on the `8` mod-24 spokes avoids the mod-9 void lanes `{0, 3, 6, 9}`. -/
theorem spoke_avoids_mod9_void_lanes {n : Nat} (hs : onSpoke n) :
    dr n ≠ 0 ∧ dr n ≠ 3 ∧ dr n ≠ 6 ∧ dr n ≠ 9 := by
  have ⟨h2, h3⟩ := (onSpoke_iff_coprime_2_3 n).1 hs
  unfold dr
  have hne : n ≠ 0 := by omega
  simp [hne]; omega

-- ============================================================================
-- 3. `24` IS THE UNIQUE LARGEST MODULUS WHERE EVERY COPRIME UNIT SQUARES TO 1
-- ============================================================================

/-- Property: every integer `u` coprime to `n` satisfies `u² ≡ 1 (mod n)`. -/
def AllUnitsSquareOne (n : Nat) : Prop :=
  ∀ u : Nat, Nat.gcd u n = 1 → (u * u) % n = 1 % n

/-- Converse: `24` itself has this property. -/
theorem allUnitsSquareOne_24 : AllUnitsSquareOne 24 := by
  intro u hgcd
  have h2 : ¬(2 ∣ u) := fun hd => by
    have : 2 ∣ Nat.gcd u 24 := Nat.dvd_gcd hd (by decide : 2 ∣ 24)
    rw [hgcd] at this; omega
  have h3 : ¬(3 ∣ u) := fun hd => by
    have : 3 ∣ Nat.gcd u 24 := Nat.dvd_gcd hd (by decide : 3 ∣ 24)
    rw [hgcd] at this; omega
  have hsp : onSpoke u := (onSpoke_iff_coprime_2_3 u).2 ⟨h2, h3⟩
  unfold onSpoke at hsp
  rw [Nat.mul_mod]
  rcases hsp with h | h | h | h | h | h | h | h <;> rw [h]

private theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  by_cases hp : IsPrime n
  · exact ⟨n, hp, Nat.dvd_refl n⟩
  · unfold IsPrime at hp
    have hnot : ¬∀ d : Nat, d ∣ n → d = 1 ∨ d = n := fun hall => hp ⟨hn, hall⟩
    have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      exact Classical.byContradiction fun hne => hnot fun d hd =>
        Classical.byContradiction fun hpair => hne ⟨d, hd, fun h1 => hpair (Or.inl h1), fun hn' => hpair (Or.inr hn')⟩
    rcases hex with ⟨d, hdvd, hd1, hdn⟩
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hd_pos : 0 < d :=
      Classical.byContradiction fun hz => by
        have : d = 0 := by omega
        subst this
        rcases hdvd with ⟨q, hq⟩
        simp at hq
        omega
    have hd2 : 2 ≤ d := by omega
    have hlt : d < n := by omega
    obtain ⟨p, hp', hpd⟩ := exists_prime_dvd hd2
    exact ⟨p, hp', Nat.dvd_trans hpd hdvd⟩
termination_by n

private theorem prime_gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hpp
  · exact h1
  · exfalso
    exact hnd (hpp ▸ Nat.gcd_dvd_right p a)

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hab : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := prime_gcd_eq_one_of_not_dvd hp ha
    exact (Nat.Coprime.dvd_of_dvd_mul_left hgcd hab)

private theorem dvd_add_left_iff {p a b : Nat} (ha : p ∣ a) : p ∣ a + b ↔ p ∣ b := by
  constructor
  · intro hab
    exact (Nat.dvd_add_right ha).1 hab
  · intro hb
    exact Nat.dvd_add ha hb

private theorem gcd_eq_one_of_no_prime_dvd {a b : Nat} (hb : 1 ≤ b)
    (h : ∀ p : Nat, IsPrime p → ¬(p ∣ a ∧ p ∣ b)) : Nat.gcd a b = 1 :=
  Classical.byContradiction fun hne => by
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a (by omega)
    have hg2 : 2 ≤ Nat.gcd a b := by omega
    obtain ⟨p, hp, hpg⟩ := exists_prime_dvd hg2
    exact h p hp ⟨Nat.dvd_trans hpg (Nat.gcd_dvd_left a b), Nat.dvd_trans hpg (Nat.gcd_dvd_right a b)⟩

private theorem gcd_eq_one_prime_dvd {a b p : Nat} (h : Nat.gcd a b = 1) (hp : IsPrime p)
    (hpa : p ∣ a) (hpb : p ∣ b) : False := by
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  rw [h] at hd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd
  have := hp.1
  omega

private theorem gcd_add_self_left (u d : Nat) : Nat.gcd (u + d) d = Nat.gcd u d := by
  rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]

private theorem coprime_lift {m : Nat} (hm : 1 ≤ m) :
    ∀ (d u : Nat), 1 ≤ d → Nat.gcd u d = 1 →
      ∃ u' : Nat, u' % d = u % d ∧ Nat.gcd u' (d * m) = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro d u hd hdu
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨u, rfl, by simpa using hdu⟩
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨q, hq, hqm⟩ := exists_prime_dvd hm2
      rcases hqm with ⟨k, hk⟩
      have hq2 : 2 ≤ q := hq.1
      have hk1 : 1 ≤ k :=
        Classical.byContradiction fun hz => by
          have : k = 0 := by omega
          subst this; simp at hk; omega
      have hkm : k < m := by
        have h1 : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq2
        omega
      have hdq1 : 1 ≤ d * q := Nat.mul_le_mul hd (show 1 ≤ q by omega)
      have hstep : ∃ u' : Nat, u' % d = u % d ∧ Nat.gcd u' (d * q) = 1 := by
        by_cases hqd : q ∣ d
        · refine ⟨u, rfl, gcd_eq_one_of_no_prime_dvd hdq1 ?_⟩
          intro p hp ⟨hpu, hp_dq⟩
          rcases prime_dvd_mul hp hp_dq with hpd | hpq
          · exact gcd_eq_one_prime_dvd hdu hp hpu hpd
          · have hpeq : p = q := by
              rcases hq.2 p hpq with h1 | heq
              · have := hp.1; omega
              · exact heq
            subst hpeq
            exact gcd_eq_one_prime_dvd hdu hp hpu hqd
        · by_cases hqu : q ∣ u
          · refine ⟨u + d, Nat.add_mod_right u d, gcd_eq_one_of_no_prime_dvd hdq1 ?_⟩
            intro p hp ⟨hpu, hp_dq⟩
            rcases prime_dvd_mul hp hp_dq with hpd | hpq
            · have hdu' : Nat.gcd (u + d) d = 1 := by rwa [gcd_add_self_left]
              exact gcd_eq_one_prime_dvd hdu' hp hpu hpd
            · have hpeq : p = q := by
                rcases hq.2 p hpq with h1 | heq
                · have := hp.1; omega
                · exact heq
              subst hpeq
              exact hqd ((dvd_add_left_iff hqu).1 hpu)
          · refine ⟨u, rfl, gcd_eq_one_of_no_prime_dvd hdq1 ?_⟩
            intro p hp ⟨hpu, hp_dq⟩
            rcases prime_dvd_mul hp hp_dq with hpd | hpq
            · exact gcd_eq_one_prime_dvd hdu hp hpu hpd
            · have hpeq : p = q := by
                rcases hq.2 p hpq with h1 | heq
                · have := hp.1; omega
                · exact heq
              subst hpeq
              exact hqu hpu
      rcases hstep with ⟨u', hu'_mod, hu'_gcd⟩
      obtain ⟨u'', hu''_mod, hu''_gcd⟩ := ih k hkm hk1 (d * q) u' hdq1 hu'_gcd
      refine ⟨u'', ?_, ?_⟩
      · have hddq : d ∣ d * q := ⟨q, rfl⟩
        calc u'' % d
            = (u'' % (d * q)) % d := (Nat.mod_mod_of_dvd u'' hddq).symm
          _ = (u' % (d * q)) % d := by rw [hu''_mod]
          _ = u' % d := Nat.mod_mod_of_dvd u' hddq
          _ = u % d := hu'_mod
      · have heq : d * q * k = d * m := by rw [Nat.mul_assoc, ← hk]
        rwa [← heq]

/-- `AllUnitsSquareOne` is inherited by every positive divisor `d ∣ n` of `n ≥ 1`. -/
theorem allUnitsSquareOne_dvd {n d : Nat} (hn : 1 ≤ n) (hd_pos : 1 ≤ d) (hd : d ∣ n)
    (h : AllUnitsSquareOne n) : AllUnitsSquareOne d := by
  rcases hd with ⟨m, hm⟩
  have hm_pos : 1 ≤ m :=
    Classical.byContradiction fun hz => by
      have : m = 0 := by omega
      subst this; simp at hm; omega
  intro u hdu
  obtain ⟨u', hu'_mod, hu'_gcd⟩ := coprime_lift hm_pos d u hd_pos hdu
  have hsq : (u' * u') % n = 1 % n := h u' (by rwa [hm])
  have hdn : d ∣ n := ⟨m, hm⟩
  calc (u * u) % d
      = ((u % d) * (u % d)) % d := Nat.mul_mod u u d
    _ = ((u' % d) * (u' % d)) % d := by rw [hu'_mod]
    _ = (u' * u') % d := (Nat.mul_mod u' u' d).symm
    _ = ((u' * u') % n) % d := (Nat.mod_mod_of_dvd (u' * u') hdn).symm
    _ = (1 % n) % d := by rw [hsq]
    _ = 1 % d := Nat.mod_mod_of_dvd 1 hdn

private theorem pow_two_three_dvd_24 {a b : Nat} (ha : a ≤ 3) (hb : b ≤ 1) :
    2 ^ a * 3 ^ b ∣ 24 := by
  match a, b with
  | 0, 0 => decide
  | 0, 1 => decide
  | 1, 0 => decide
  | 1, 1 => decide
  | 2, 0 => decide
  | 2, 1 => decide
  | 3, 0 => decide
  | 3, 1 => decide

private theorem eq_pow_two_three_of_bounds {n : Nat} (hn : 1 ≤ n)
    (h16 : ¬(16 ∣ n)) (h9 : ¬(9 ∣ n))
    (hp5 : ∀ p : Nat, IsPrime p → 5 ≤ p → ¬(p ∣ n)) :
    ∃ a b : Nat, a ≤ 3 ∧ b ≤ 1 ∧ n = 2 ^ a * 3 ^ b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, 0, by omega, by omega, by simp [h1]⟩
    · have h2 : 2 ≤ n := by omega
      obtain ⟨p, hp, hpn⟩ := exists_prime_dvd h2
      have hp_le4 : p ≤ 4 :=
        Classical.byContradiction fun hgt => hp5 p hp (by omega) hpn
      have hp23 : p = 2 ∨ p = 3 := by
        have hp2 := hp.1
        have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases hcases with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exfalso
          rcases hp.2 2 (by decide : 2 ∣ 4) with h | h <;> omega
      rcases hpn with ⟨k, hk⟩
      have hk1 : 1 ≤ k :=
        Classical.byContradiction fun hz => by
          have : k = 0 := by omega
          subst this; simp at hk; omega
      have hkn : k < n := by
        have hp2 := hp.1
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
        omega
      have hk_dvd : k ∣ n := ⟨p, by rw [Nat.mul_comm]; exact hk⟩
      obtain ⟨a, b, ha, hb, hk_eq⟩ := ih k hkn hk1
        (fun h => h16 (Nat.dvd_trans h hk_dvd))
        (fun h => h9 (Nat.dvd_trans h hk_dvd))
        (fun q hq hq5 hqk => hp5 q hq hq5 (Nat.dvd_trans hqk hk_dvd))
      rcases hp23 with rfl | rfl
      · have ha3 : a < 3 :=
          Classical.byContradiction fun hge => by
            have ha_eq : a = 3 := by omega
            subst ha_eq
            apply h16
            refine ⟨3 ^ b, ?_⟩
            rw [hk, hk_eq]
            change 2 * (8 * 3 ^ b) = 16 * 3 ^ b
            rw [← Nat.mul_assoc]
        refine ⟨a + 1, b, by omega, hb, ?_⟩
        rw [hk, hk_eq, Nat.pow_succ]
        rw [Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      · have hb1 : b < 1 :=
          Classical.byContradiction fun hge => by
            have hb_eq : b = 1 := by omega
            subst hb_eq
            apply h9
            refine ⟨2 ^ a, ?_⟩
            rw [hk, hk_eq]; simp [Nat.pow_succ]
            rw [Nat.mul_comm (2 ^ a) 3, ← Nat.mul_assoc]
        refine ⟨a, b + 1, ha, by omega, ?_⟩
        rw [hk, hk_eq, Nat.pow_succ]
        have : 3 * (2 ^ a * 3 ^ b) = 2 ^ a * (3 ^ b * 3) := by
          rw [Nat.mul_comm (3 ^ b) 3, Nat.mul_comm 3 (2 ^ a * 3 ^ b), Nat.mul_assoc,
              Nat.mul_comm (3 ^ b) 3]
        exact this

/-- **`24` is the unique largest modulus where every coprime unit squares to `1`.** -/
theorem twenty_four_is_max_unit_square_mod {n : Nat} (hn : 1 ≤ n)
    (h : AllUnitsSquareOne n) : n ∣ 24 := by
  have h16 : ¬(16 ∣ n) := by
    intro hd
    have hsq := allUnitsSquareOne_dvd hn (by decide) hd h 3 (by decide)
    omega
  have h9 : ¬(9 ∣ n) := by
    intro hd
    have hsq := allUnitsSquareOne_dvd hn (by decide) hd h 2 (by decide)
    omega
  have hp5 : ∀ p : Nat, IsPrime p → 5 ≤ p → ¬(p ∣ n) := by
    intro p hp h5 hd
    have hnd : ¬(p ∣ 2) := by
      intro h2; have := Nat.le_of_dvd (by decide) h2; omega
    have hgcd : Nat.gcd 2 p = 1 := by
      rw [Nat.gcd_comm]
      exact prime_gcd_eq_one_of_not_dvd hp hnd
    have hsq := allUnitsSquareOne_dvd hn (by omega) hd h 2 hgcd
    have h4 : (2 * 2) % p = 4 := Nat.mod_eq_of_lt (by omega)
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  obtain ⟨a, b, ha, hb, heq⟩ := eq_pow_two_three_of_bounds hn h16 h9 hp5
  rw [heq]
  exact pow_two_three_dvd_24 ha hb

-- ============================================================================
-- 4. EXACT NEGATIVE-SPACE PRIME CHARACTERIZATION (∀ n ≥ 5)
-- ============================================================================

/-- **Negative-Space Centroid Sieve Theorem:**
    For every integer `n ≥ 5`, `n` is prime **if and only if**:
      1. `n` lands on one of the `8` coprime spokes `{1, 5, 7, 11, 13, 17, 19, 23} (mod 24)`, AND
      2. `n` is NOT a product `a * b` of two integers `a, b ≥ 5` lying on those `8` spokes. -/
theorem negative_space_prime_iff {n : Nat} (hn : 5 ≤ n) :
    IsPrime n ↔
      (onSpoke n ∧ ¬∃ a b : Nat, 5 ≤ a ∧ 5 ≤ b ∧ onSpoke a ∧ onSpoke b ∧ a * b = n) := by
  constructor
  · intro hp
    refine ⟨prime_ge_five_on_8_spokes hp hn, ?_⟩
    rintro ⟨a, b, ha5, hb5, _, _, hab⟩
    have hdvd : a ∣ n := ⟨b, hab.symm⟩
    rcases hp.2 a hdvd with ha1 | han
    · omega
    · subst han
      have : a * 2 ≤ a * b := Nat.mul_le_mul_left a (by omega)
      omega
  · rintro ⟨hsp, hno_prod⟩
    refine ⟨by omega, ?_⟩
    intro d hdvd
    rcases hdvd with ⟨q, hq⟩
    have ⟨h2, h3⟩ := (onSpoke_iff_coprime_2_3 n).1 hsp
    by_cases hd1 : d = 1
    · left; exact hd1
    · by_cases hq1 : q = 1
      · right; rw [hq1, Nat.mul_one] at hq; exact hq.symm
      · exfalso
        have hd_pos : 0 < d :=
          Classical.byContradiction fun hz => by
            have : d = 0 := by omega
            subst this; simp at hq; omega
        have hq_pos : 0 < q :=
          Classical.byContradiction fun hz => by
            have : q = 0 := by omega
            subst this; simp at hq; omega
        have hd2 : ¬(2 ∣ d) := fun h => h2 (Nat.dvd_trans h ⟨q, hq⟩)
        have hd3 : ¬(3 ∣ d) := fun h => h3 (Nat.dvd_trans h ⟨q, hq⟩)
        have hq2 : ¬(2 ∣ q) := fun h => h2 (Nat.dvd_trans h ⟨d, by rw [Nat.mul_comm]; exact hq⟩)
        have hq3 : ¬(3 ∣ q) := fun h => h3 (Nat.dvd_trans h ⟨d, by rw [Nat.mul_comm]; exact hq⟩)
        have hd5 : 5 ≤ d := by omega
        have hq5 : 5 ≤ q := by omega
        have hdsp : onSpoke d := (onSpoke_iff_coprime_2_3 d).2 ⟨hd2, hd3⟩
        have hqsp : onSpoke q := (onSpoke_iff_coprime_2_3 q).2 ⟨hq2, hq3⟩
        exact hno_prod ⟨d, q, hd5, hq5, hdsp, hqsp, hq.symm⟩

-- ============================================================================
-- 5. EXACT GROUP ISOMORPHISM `(ℤ/24ℤ)× ≅ (ℤ/2ℤ)³` (THE 8 CORNERS OF A 3D CUBE)
-- ============================================================================

/-- Vertex of the 3D cube `(ℤ/2ℤ)³`, storing the three real quadratic character bits
    `(chiM4, chiM3, chi8)` where `false ↦ +1` and `true ↦ -1`. -/
abbrev CubeVertex := Bool × Bool × Bool

/-- Componentwise XOR multiplication on the 3D cube group `(ℤ/2ℤ)³`. -/
def cubeMul (x y : CubeVertex) : CubeVertex :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

/-- Maps a mod-24 residue `r` to its character-sign triple `(chiM4, chiM3, chi8)`. -/
def unit24ToCube (r : Nat) : CubeVertex :=
  (r % 4 == 3, r % 3 == 2, r % 8 == 3 || r % 8 == 5)

/-- Explicit inverse map from `(ℤ/2ℤ)³` back to the `8` open spokes `{1,5,7,11,13,17,19,23}`. -/
def cubeToUnit24 : CubeVertex → Nat
  | (false, false, false) => 1
  | (false, true,  true)  => 5
  | (true,  false, false) => 7
  | (true,  true,  true)  => 11
  | (false, false, true)  => 13
  | (false, true,  false) => 17
  | (true,  false, true)  => 19
  | (true,  true,  false) => 23

theorem units24_cube_left_inv {r : Nat} (hr : onSpoke r) :
    cubeToUnit24 (unit24ToCube (r % 24)) = r % 24 := by
  unfold onSpoke at hr
  rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

theorem units24_cube_right_inv (v : CubeVertex) :
    unit24ToCube (cubeToUnit24 v) = v ∧ onSpoke (cubeToUnit24 v) := by
  cases v with
  | mk b0 p =>
    cases p with
    | mk b1 b2 =>
      cases b0 <;> cases b1 <;> cases b2 <;> exact ⟨rfl, by simp [cubeToUnit24, onSpoke]⟩

theorem units24_cube_mul_hom {a b : Nat} (ha : onSpoke a) (hb : onSpoke b) :
    unit24ToCube ((a * b) % 24) = cubeMul (unit24ToCube (a % 24)) (unit24ToCube (b % 24)) := by
  rw [Nat.mul_mod]
  unfold onSpoke at ha hb
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb <;>
    rw [ha, hb] <;> rfl

theorem units24_cube_order_two (v : CubeVertex) :
    cubeMul v v = (false, false, false) := by
  cases v with
  | mk b0 p =>
    cases p with
    | mk b1 b2 =>
      cases b0 <;> cases b1 <;> cases b2 <;> rfl

-- ============================================================================
-- 6. EXACT 4D `24-CELL = TESSERACT (16) + 16-CELL (8)` DECOMPOSITION
-- ============================================================================

/-- Integer-scaled 4D coordinate vector `(x, y, z, w)` (unit radius scaled by `2`). -/
abbrev Vec4 := Int × Int × Int × Int

def normSq4 (v : Vec4) : Int :=
  v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2

def distSq4 (u v : Vec4) : Int :=
  let dx := u.1 - v.1
  let dy := u.2.1 - v.2.1
  let dz := u.2.2.1 - v.2.2.1
  let dw := u.2.2.2 - v.2.2.2
  dx * dx + dy * dy + dz * dz + dw * dw

/-- The `16` vertices of the inscribed 4D tesseract: `{±1}⁴` (all at `‖v‖² = 4`). -/
def tesseractVerts : List Vec4 :=
  [(-1,-1,-1,-1), (-1,-1,-1, 1), (-1,-1, 1,-1), (-1,-1, 1, 1),
   (-1, 1,-1,-1), (-1, 1,-1, 1), (-1, 1, 1,-1), (-1, 1, 1, 1),
   ( 1,-1,-1,-1), ( 1,-1,-1, 1), ( 1,-1, 1,-1), ( 1,-1, 1, 1),
   ( 1, 1,-1,-1), ( 1, 1,-1, 1), ( 1, 1, 1,-1), ( 1, 1, 1, 1)]

/-- The `8` vertices of the dual 4D 16-cell (orthoplex): `±2·eᵢ` (all at `‖v‖² = 4`). -/
def orthoplexVerts : List Vec4 :=
  [( 2, 0, 0, 0), (-2, 0, 0, 0),
   ( 0, 2, 0, 0), ( 0,-2, 0, 0),
   ( 0, 0, 2, 0), ( 0, 0,-2, 0),
   ( 0, 0, 0, 2), ( 0, 0, 0,-2)]

/-- All `24` vertices of the regular 4D **24-cell** as `tesseract ⊔ 16-cell`. -/
def cell24Verts : List Vec4 := tesseractVerts ++ orthoplexVerts

/-- The 24-cell consists of `16` tesseract vertices plus `8` disjoint 16-cell vertices,
    all lying exactly on the 4D sphere `x² + y² + z² + w² = 4`. -/
theorem cell24_eq_tesseract_plus_16cell :
    tesseractVerts.length = 16 ∧
    orthoplexVerts.length = 8 ∧
    cell24Verts.length = 24 ∧
    cell24Verts.Nodup ∧
    cell24Verts.all (fun v => normSq4 v == 4) = true := by
  decide

/-- Every vertex of the 24-cell has **exact degree `8`** at minimum nonzero squared distance `4`
    (equal to the circumradius squared, giving `24 × 8 / 2 = 96` edges of the regular 24-cell). -/
theorem cell24_vertex_degree_8_edges_96 :
    cell24Verts.all (fun u =>
      (cell24Verts.filter (fun v => distSq4 u v == 4)).length == 8) = true ∧
    cell24Verts.all (fun u =>
      cell24Verts.all (fun v => u == v || distSq4 u v >= 4)) = true ∧
    24 * 8 / 2 = 96 := by
  decide

end NegativeSpaceSieve24

#print axioms NegativeSpaceSieve24.mod24_partition_16_plus_8
#print axioms NegativeSpaceSieve24.tesseract_count_match
#print axioms NegativeSpaceSieve24.prime_ge_five_on_8_spokes
#print axioms NegativeSpaceSieve24.prime_sq_mod24_eq_one
#print axioms NegativeSpaceSieve24.spoke_avoids_mod9_void_lanes
#print axioms NegativeSpaceSieve24.allUnitsSquareOne_24
#print axioms NegativeSpaceSieve24.twenty_four_is_max_unit_square_mod
#print axioms NegativeSpaceSieve24.negative_space_prime_iff
#print axioms NegativeSpaceSieve24.units24_cube_left_inv
#print axioms NegativeSpaceSieve24.units24_cube_right_inv
#print axioms NegativeSpaceSieve24.units24_cube_mul_hom
#print axioms NegativeSpaceSieve24.units24_cube_order_two
#print axioms NegativeSpaceSieve24.cell24_eq_tesseract_plus_16cell
#print axioms NegativeSpaceSieve24.cell24_vertex_degree_8_edges_96
