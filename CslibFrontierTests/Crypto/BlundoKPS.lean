/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Blundo et al. Symmetric Bivariate KPS

Executable `decide` checks, exact `PMF` `t`-coalition secrecy / guessing-bound instantiations
over `ZMod 7` (`t = 1`) and `ZMod 11` (`t = 2`), `(t + 1)`-collusion Lagrange recovery attacks,
and negative boundary witnesses (duplicate party identifiers leaking the key and sub-threshold
Lagrange recovery failure).
-/

public section

namespace CslibFrontierTests.Crypto.BlundoKPS

open Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
open Cslib.Probability
open scoped ENNReal

/-- Primes `7` and `11` for concrete finite-field tests. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Sample symmetric degree-`≤ 1` matrix `1 + 2(X + Y) + 3 X Y` over `ZMod 7`. -/
@[expose] def sampleSym7 : SymBivar (ZMod 7) 1 where
  coeff := ![ ![1, 2], ![2, 3] ]
  symm i j := by fin_cases i <;> fin_cases j <;> decide

/-- Sample symmetric degree-`≤ 2` matrix over `ZMod 11`. -/
@[expose] def sampleSym11 : SymBivar (ZMod 11) 2 where
  coeff := ![ ![4, 2, 5], ![2, 6, 1], ![5, 1, 3] ]
  symm i j := by fin_cases i <;> fin_cases j <;> decide

/-- Distinct party identifiers over `ZMod 7`. -/
@[expose] def ids7 : Fin 4 → ZMod 7 := ![1, 2, 3, 5]

/-- Distinct party identifiers over `ZMod 11`. -/
@[expose] def ids11 : Fin 5 → ZMod 11 := ![1, 2, 4, 6, 9]

/-- Size-`1` unauthorized coalition over `ZMod 7` (`t = 1`). -/
@[expose] def coalition7 : Finset (Fin 4) := {0}

/-- Size-`2` unauthorized coalition over `ZMod 11` (`t = 2`). -/
@[expose] def coalition11 : Finset (Fin 5) := {0, 1}

/-- Size-`2` colluding set over `ZMod 7` (`t + 1 = 2`), excluding targets `2` and `3`. -/
@[expose] def collusion7 : Finset (Fin 4) := {0, 1}

/-- Size-`3` colluding set over `ZMod 11` (`t + 1 = 3`), excluding targets `3` and `4`. -/
@[expose] def collusion11 : Finset (Fin 5) := {0, 1, 2}

/-- Non-injective party identifiers colliding party `1` with coalition member `0`. -/
@[expose] def dupIds7 : Fin 3 → ZMod 7 := ![2, 2, 5]

/-- Size-`0` coalition (`t = 0` constant-key boundary). -/
@[expose] def coalition0 : Finset (Fin 4) := ∅

/-- Size-`1` colluding set for `t = 0` (`t + 1 = 1`), recovering every pairwise key. -/
@[expose] def collusion0 : Finset (Fin 4) := {0}

/-- Sample symmetric degree-`0` (constant) matrix over `ZMod 7`. -/
@[expose] def sampleSym0 : SymBivar (ZMod 7) 0 where
  coeff := ![ ![5] ]
  symm i j := by
    fin_cases i
    fin_cases j
    rfl

/-- Injective proof helper for `ids7` via `decide`. -/
theorem ids7_injective : Function.Injective ids7 := by
  intro a b
  revert a b
  decide

/-- Injective proof helper for `ids11` via `decide`. -/
theorem ids11_injective : Function.Injective ids11 := by
  intro a b
  revert a b
  decide

/-! ### 1. Storage dimension and exact pairwise key agreement (`decide`) -/

/-- The number of upper-triangular indices, counted by enumeration, and the closed form of
`card_upperIdx` at the same sizes. -/
theorem card_upperIdx_small :
    Fintype.card (UpperIdx 1) = 3 ∧ Fintype.card (UpperIdx 2) = 6 ∧
      (1 + 1) * (1 + 2) / 2 = 3 ∧ (2 + 1) * (2 + 2) / 2 = 6 := by
  decide

theorem upperIdx_and_symBivar_decidableEq :
    (⟨0, 1, by decide⟩ : UpperIdx 1) ≠ ⟨1, 1, by decide⟩ ∧
      sampleSym7 + 0 = sampleSym7 := by
  decide

theorem key_agreement_zmod7 :
    pairKey sampleSym7 (ids7 1) (ids7 2) = pairKey sampleSym7 (ids7 2) (ids7 1) ∧
      pairKey sampleSym7 (ids7 1) (ids7 2) = (1 : ZMod 7) := by
  decide

theorem key_agreement_zmod11 :
    pairKey sampleSym11 (ids11 3) (ids11 4) = pairKey sampleSym11 (ids11 4) (ids11 3) ∧
      pairKey sampleSym11 (ids11 3) (ids11 4) = (7 : ZMod 11) := by
  decide

theorem eval_keyPoly_zmod7 :
    (keyPoly sampleSym7 (ids7 1)).eval (ids7 2) = (1 : ZMod 7) := by
  rw [eval_keyPoly]
  decide

/-- The share stored by the party with identifier `2` under `sampleSym7` is the polynomial
`5 + Y`: its coefficients are `5` and `1`, and the coefficient above the degree bound is `0`. -/
theorem coeff_keyPoly_zmod7 :
    (keyPoly sampleSym7 (ids7 1)).coeff 0 = (5 : ZMod 7) ∧
      (keyPoly sampleSym7 (ids7 1)).coeff 1 = (1 : ZMod 7) ∧
      (keyPoly sampleSym7 (ids7 1)).coeff 2 = (0 : ZMod 7) := by
  simp only [coeff_keyPoly]
  decide

/-! ### 2. Exact `PMF` `t`-coalition secrecy and guessing bounds (`ZMod 7` and `ZMod 11`) -/

theorem secrecy_uniform_zmod7 (k : ZMod 7) :
    ((PMF.uniformOfFintype (SymBivar (ZMod 7) 1)).map
        (fun A => pairKey A (ids7 1) (ids7 2))) k = (7 : ℝ≥0∞)⁻¹ := by
  have hind := coalition_indepUniform (F := ZMod 7) (t := 1) coalition7 (by decide) ids7
    ids7_injective (u := 1) (v := 2) (by decide) (by decide)
  rw [hind.map_snd, PMF.uniformOfFintype_apply, ZMod.card]
  norm_num

theorem guess_bound_zmod7 (guess : (coalition7 → Polynomial (ZMod 7)) → ZMod 7) :
    (PMF.uniformOfFintype (SymBivar (ZMod 7) 1)).toOuterMeasure
        {A | guess (fun w : coalition7 => keyPoly A (ids7 w.val)) =
          pairKey A (ids7 2) (ids7 3)} = (7 : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using toOuterMeasure_coalition_guess (F := ZMod 7) coalition7 (by decide)
    ids7 ids7_injective (u := 2) (v := 3) (by decide) (by decide) guess

theorem guess_bound_zmod11 (guess : (coalition11 → Polynomial (ZMod 11)) → ZMod 11) :
    (PMF.uniformOfFintype (SymBivar (ZMod 11) 2)).toOuterMeasure
        {A | guess (fun w : coalition11 => keyPoly A (ids11 w.val)) =
          pairKey A (ids11 3) (ids11 4)} = (11 : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using toOuterMeasure_coalition_guess (F := ZMod 11) coalition11 (by decide)
    ids11 ids11_injective (u := 3) (v := 4) (by decide) (by decide) guess

theorem guess_bound_t0_empty (guess : (coalition0 → Polynomial (ZMod 7)) → ZMod 7) :
    (PMF.uniformOfFintype (SymBivar (ZMod 7) 0)).toOuterMeasure
        {A | guess (fun w : coalition0 => keyPoly A (ids7 w.val)) =
          pairKey A (ids7 0) (ids7 1)} = (7 : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using toOuterMeasure_coalition_guess (F := ZMod 7) coalition0 (by decide)
    ids7 ids7_injective (u := 0) (v := 1) (by decide) (by decide) guess

/-! ### 3. Tightness: `(t + 1)`-collusion Lagrange recovery (`decide` + uniqueness) -/

theorem collusion_attack_zmod7 :
    collusionRecover collusion7 ids7 (ids7 2)
        (fun w => pairKey sampleSym7 (ids7 w.val) (ids7 3)) =
      pairKey sampleSym7 (ids7 2) (ids7 3) := by
  decide +kernel

theorem collusion_attack_zmod11 :
    collusionRecover collusion11 ids11 (ids11 3)
        (fun w => pairKey sampleSym11 (ids11 w.val) (ids11 4)) =
      pairKey sampleSym11 (ids11 3) (ids11 4) := by
  decide +kernel

theorem collusion_attack_t0 :
    collusionRecover collusion0 ids7 (ids7 2)
        (fun w => pairKey sampleSym0 (ids7 w.val) (ids7 3)) =
      pairKey sampleSym0 (ids7 2) (ids7 3) := by
  decide

theorem collusion_unique_zmod7 (B : SymBivar (ZMod 7) 1)
    (hAgree : ∀ w ∈ collusion7, pairKey sampleSym7 (ids7 w) (ids7 3) =
      pairKey B (ids7 w) (ids7 3)) :
    pairKey sampleSym7 (ids7 2) (ids7 3) = pairKey B (ids7 2) (ids7 3) := by
  exact pairKey_eq_of_eqOn_collusion collusion7 (by decide) ids7
    ids7_injective.injOn hAgree 2

/-! ### 4. Negative boundary witnesses -/

theorem neg_duplicate_id_leaks_key (A : SymBivar (ZMod 7) 1) :
    (keyPoly A (dupIds7 0)).eval (dupIds7 2) = pairKey A (dupIds7 1) (dupIds7 2) := by
  have hid : dupIds7 0 = dupIds7 1 := by decide
  rw [eval_keyPoly, hid]

theorem neg_subthreshold_recovery_fails :
    collusionRecover coalition7 ids7 (ids7 2)
        (fun w => pairKey sampleSym7 (ids7 w.val) (ids7 3)) ≠
      pairKey sampleSym7 (ids7 2) (ids7 3) := by
  decide

end CslibFrontierTests.Crypto.BlundoKPS
