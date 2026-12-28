import Main
import Mod24GRHCore

/-!
# Unconditional Mod-24 GRH Corollaries (Instantiated via Levent Alpöge's Lean 4 GRH Proof)

Imports `Main` (`LFunction_ne_zero_of_half_lt_re` and `LFunction_eq_zero_re` from `lsernau/grh-lean`)
and `Mod24GRHCore` to discharge the GRH hypotheses unconditionally for all 7 nontrivial real
Dirichlet characters modulo 24 (`χ_{-3}, χ_{-4}, χ_8, χ_{-8}, χ_{12}, χ_{24}, χ_{-24}`) and
their 8-character Dedekind-style product `mod24ProductL`.

Uses only Lean's standard core axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Mod24GRH

/-- Unconditional GRH right-half-plane nonvanishing for all 7 nontrivial real Dirichlet
    characters modulo 24 (no pole exception at `s = 1`). -/
theorem mod24_nontrivial_LFunction_ne_zero_unconditional
    {χ : DirichletCharacter ℂ 24} (hχ : χ ∈ mod24NontrivialChars)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  mod24_nontrivial_LFunction_ne_zero_of_half_lt_re LFunction_ne_zero_of_half_lt_re hχ hs

/-- Unconditional GRH critical-line zero confinement for all 7 nontrivial real Dirichlet
    characters modulo 24. -/
theorem mod24_nontrivial_LFunction_zeros_on_line_unconditional
    {χ : DirichletCharacter ℂ 24} (hχ : χ ∈ mod24NontrivialChars)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hzero : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1 / 2 :=
  mod24_nontrivial_LFunction_zeros_on_line LFunction_eq_zero_re hχ h0 h1 hzero

/-- Unconditional GRH critical-line zero confinement for the 8-character product
    `∏_{χ mod 24} L(s, χ)` in the critical strip `0 < Re(s) < 1`. -/
theorem mod24ProductL_zeros_on_line_unconditional
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hzero : mod24ProductL s = 0) :
    s.re = 1 / 2 :=
  mod24ProductL_zeros_on_line LFunction_eq_zero_re h0 h1 hzero

end Mod24GRH
