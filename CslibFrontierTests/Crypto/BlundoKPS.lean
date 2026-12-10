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
# Tests for Symmetric Bivariate KPS (Intermediate Step)

Executable `decide` checks, exact `PMF` `t`-coalition secrecy and `t = 0` guessing-bound checks
over `ZMod 7`, `ZMod 11` (`t = 2`) key-agreement and `(t + 1)`-collusion Lagrange recovery
checks, and negative boundary witnesses (duplicate party identifiers leaking the key and
sub-threshold Lagrange recovery failure).
-/

public section

namespace CslibFrontierTests.Crypto.BlundoKPS

open Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
open Cslib.Crypto.Protocols.SecretSharing.Shamir (SymBivarPoly)
open Cslib.Probability
open scoped ENNReal

/-- Primes `7` and `11` for concrete finite-field tests. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Sample symmetric degree-`≤ 1` matrix `1 + 2(X + Y) + 3 X Y` over `ZMod 7`. -/
@[expose] def sampleSym7 : SymBivarPoly (ZMod 7) 1 where
  coeff := ![ ![1, 2], ![2, 3] ]
  symm i j := by fin_cases i <;> fin_cases j <;> decide

/-- Sample symmetric degree-`≤ 2` matrix over `ZMod 11`. -/
@[expose] def sampleSym11 : SymBivarPoly (ZMod 11) 2 where
  coeff := ![ ![4, 2, 5], ![2, 6, 1], ![5, 1, 3] ]
  symm i j := by fin_cases i <;> fin_cases j <;> decide

/-- Distinct party identifiers over `ZMod 7`. -/
@[expose] def ids7 : Fin 4 → ZMod 7 := ![1, 2, 3, 5]

/-- Distinct party identifiers over `ZMod 11`. -/
@[expose] def ids11 : Fin 5 → ZMod 11 := ![1, 2, 4, 6, 9]

/-- Size-`1` unauthorized coalition over `ZMod 7` (`t = 1`). -/
@[expose] def coalition7 : Finset (Fin 4) := {0}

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
@[expose] def sampleSym0 : SymBivarPoly (ZMod 7) 0 where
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

/-! ### 1. Master-polynomial vs. per-party storage dimension and exact key agreement (`decide`) -/

/-- The number of upper-triangular dealer master-polynomial coefficients at `t = 1` and `t = 2`
(contrasted with the `t + 1` coefficients stored per party in `coeff_keyPoly_zmod7`). -/
theorem card_upperIdx_small :
    Fintype.card (UpperIdx 1) = 3 ∧ Fintype.card (UpperIdx 2) = 6 := by
  decide

theorem upperIdx_and_symBivar_decidableEq :
    (⟨0, 1, by decide⟩ : UpperIdx 1) ≠ ⟨1, 1, by decide⟩ ∧
      sampleSym7 + 0 = sampleSym7 := by
  decide

theorem key_agreement_zmod7 :
    sampleSym7.eval (ids7 1) (ids7 2) = sampleSym7.eval (ids7 2) (ids7 1) ∧
      sampleSym7.eval (ids7 1) (ids7 2) = (1 : ZMod 7) := by
  decide

theorem key_agreement_zmod11 :
    sampleSym11.eval (ids11 3) (ids11 4) = sampleSym11.eval (ids11 4) (ids11 3) ∧
      sampleSym11.eval (ids11 3) (ids11 4) = (7 : ZMod 11) := by
  decide

/-- The share stored by the party with identifier `2` under `sampleSym7` is the polynomial
`5 + Y`: its coefficients are `5` and `1`, and the coefficient above the degree bound is `0`. -/
theorem coeff_keyPoly_zmod7 :
    (sampleSym7.rowPoly (ids7 1)).coeff 0 = (5 : ZMod 7) ∧
      (sampleSym7.rowPoly (ids7 1)).coeff 1 = (1 : ZMod 7) ∧
      (sampleSym7.rowPoly (ids7 1)).coeff 2 = (0 : ZMod 7) := by
  simp only [SymBivarPoly.coeff_rowPoly]
  decide

/-! ### 2. Exact `PMF` `t`-coalition secrecy and `t = 0` guessing bound (`ZMod 7`) -/

theorem secrecy_uniform_zmod7 (k : ZMod 7) :
    ((PMF.uniformOfFintype (SymBivarPoly (ZMod 7) 1)).map
        (fun A => A.eval (ids7 1) (ids7 2))) k = (7 : ℝ≥0∞)⁻¹ := by
  have hind := coalition_indepUniform (F := ZMod 7) (t := 1) coalition7 (by decide) ids7
    ids7_injective (u := 1) (v := 2) (by decide) (by decide)
  rw [hind.map_snd, PMF.uniformOfFintype_apply, ZMod.card]
  norm_num

theorem guess_bound_t0_empty (guess : (coalition0 → Polynomial (ZMod 7)) → ZMod 7) :
    (PMF.uniformOfFintype (SymBivarPoly (ZMod 7) 0)).toOuterMeasure
        {A | guess (fun w : coalition0 => A.rowPoly (ids7 w.val)) =
          A.eval (ids7 0) (ids7 1)} = (7 : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using toOuterMeasure_coalition_guess (F := ZMod 7) coalition0 (by decide)
    ids7 ids7_injective (u := 0) (v := 1) (by decide) (by decide) guess

/-! ### 3. Tightness: `(t + 1)`-collusion Lagrange recovery (`decide`) -/

theorem collusion_attack_zmod7 :
    collusionRecover collusion7 ids7 (ids7 2)
        (fun w => sampleSym7.eval (ids7 w.val) (ids7 3)) =
      sampleSym7.eval (ids7 2) (ids7 3) := by
  decide +kernel

theorem collusion_attack_zmod11 :
    collusionRecover collusion11 ids11 (ids11 3)
        (fun w => sampleSym11.eval (ids11 w.val) (ids11 4)) =
      sampleSym11.eval (ids11 3) (ids11 4) := by
  decide +kernel

theorem collusion_attack_t0 :
    collusionRecover collusion0 ids7 (ids7 2)
        (fun w => sampleSym0.eval (ids7 w.val) (ids7 3)) =
      sampleSym0.eval (ids7 2) (ids7 3) := by
  decide

/-! ### 4. Negative boundary witnesses -/

theorem neg_duplicate_id_leaks_key (A : SymBivarPoly (ZMod 7) 1) :
    (A.rowPoly (dupIds7 0)).eval (dupIds7 2) = A.eval (dupIds7 1) (dupIds7 2) := by
  have hid : dupIds7 0 = dupIds7 1 := by decide
  rw [A.eval_rowPoly, hid]

theorem neg_subthreshold_recovery_fails :
    collusionRecover coalition7 ids7 (ids7 2)
        (fun w => sampleSym7.eval (ids7 w.val) (ids7 3)) ≠
      sampleSym7.eval (ids7 2) (ids7 3) := by
  decide

end CslibFrontierTests.Crypto.BlundoKPS
