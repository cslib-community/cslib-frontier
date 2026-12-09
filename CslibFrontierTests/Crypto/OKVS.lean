/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.OKVS
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete witnesses for Linear OKVS, PaXoS Peeling, and Matched Sparse OKVS

Non-vacuity, computational `decide`, and quantitative witnesses over `ZMod 11` exercising:
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`,
* `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective` and concrete `peelingEncode` evaluation,
* `Cslib.Crypto.OKVS.mem_support_encodeDist_iff` on an explicit right-invertible `3 × 4` matrix,
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` (unfolded from an external
  `module` client without `import all`) and `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OKVS

open Matrix Cslib.Crypto.OKVS Cslib.Probability
open scoped ENNReal

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! ### 1. Polynomial OKVS and PaXoS peeling witnesses -/

/-- The rate-one polynomial OKVS over `ZMod 11` encodes arbitrary values at the keys `2, 5, 7`. -/
example : Function.Surjective ((vandermondeOKVS (ZMod 11) 3).rowMatrix ![2, 5, 7]).mulVec :=
  vandermondeOKVS_surjective (by decide)

/-- A `3 × 4` peelable PaXoS matrix over `ZMod 11` (rate `3 / 4`). -/
private def paxosExampleMatrix : Matrix (Fin 3) (Fin 4) (ZMod 11) :=
  !![1, 0, 0, 3; 2, 5, 0, 1; 0, 4, 6, 0]

/-- A peeling order of `paxosExampleMatrix`. -/
private def paxosExamplePeeling : PeelingOrder paxosExampleMatrix where
  σ := Equiv.refl _
  π := Fin.castSuccEmb
  diag_ne_zero := by decide
  upper_eq_zero := by decide

example : Function.Surjective paxosExampleMatrix.mulVec :=
  paxosExamplePeeling.peelable_surjective

/-- Concrete evaluation of `peelingEncode` on `![1, 2, 3]` yields `![1, 0, 6, 0]` over
`ZMod 11`. -/
example : paxosExamplePeeling.peelingEncode ![1, 2, 3] = ![1, 0, 6, 0] := by
  have h5 : (5 : ZMod 11)⁻¹ = 9 := ZMod.inv_eq_of_mul_eq_one 11 5 9 (by decide)
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have hc0 : paxosExamplePeeling.coeff ![1, 2, 3] 0 = 1 := by
    rw [PeelingOrder.coeff_eq, Finset.sum_eq_zero (fun ⟨_, hj⟩ _ => absurd hj (Fin.not_lt_zero _))]
    change (1 - 0 : ZMod 11) / 1 = 1
    simp
  have hc1 : paxosExamplePeeling.coeff ![1, 2, 3] 1 = 0 := by
    rw [PeelingOrder.coeff_eq, Finset.sum_eq_single ⟨0, by decide⟩]
    · simp only [hc0, div_eq_mul_inv]
      change (2 - 2 * 1 : ZMod 11) * (5 : ZMod 11)⁻¹ = 0
      rw [h5]; decide
    · rintro ⟨j, hj⟩ _ hne
      exact absurd (Subtype.ext (Fin.ext (Nat.lt_one_iff.mp hj))) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc2 : paxosExamplePeeling.coeff ![1, 2, 3] 2 = 6 := by
    rw [PeelingOrder.coeff_eq]
    have hsum : ∑ j : {j : Fin 3 // j < 2},
        paxosExampleMatrix (paxosExamplePeeling.σ 2)
          (paxosExamplePeeling.π (paxosExamplePeeling.σ j)) *
          paxosExamplePeeling.coeff ![1, 2, 3] j = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ => ?_
      fin_cases j
      · change (0 : ZMod 11) * _ = 0; simp
      · change _ * paxosExamplePeeling.coeff ![1, 2, 3] 1 = 0; rw [hc1, mul_zero]
      · exact absurd hj (by decide)
    rw [hsum, div_eq_mul_inv]
    change (3 - 0 : ZMod 11) * (6 : ZMod 11)⁻¹ = 6
    rw [h6]; decide
  ext j
  simp only [PeelingOrder.peelingEncode, Finset.sum_apply, Fin.sum_univ_three, hc0, hc1, hc2]
  fin_cases j <;> decide

/-- Explicit right inverse of `paxosExampleMatrix` over `ZMod 11`, showing the concrete affine
fiber support of `encodeDist` contains `![1, 0, 6, 0]` for target `![1, 2, 3]`. -/
private def paxosExampleRightInv : Matrix (Fin 4) (Fin 3) (ZMod 11) :=
  !![1, 0, 0; 4, 9, 0; 1, 5, 2; 0, 0, 0]

example : ![1, 0, 6, 0] ∈
    (encodeDist paxosExampleMatrix paxosExampleRightInv ![1, 2, 3]).support :=
  (mem_support_encodeDist_iff (by decide : paxosExampleMatrix * paxosExampleRightInv = 1)
    ![1, 2, 3] ![1, 0, 6, 0]).2 (by decide)

/-! ### 2. Matched sparse OKVS witnesses -/

/-- A concrete `2`-key, `3`-slot sparse support map with a left-perfect matching. -/
private def sparseExampleConfig : Fin 2 → Finset (Fin 3) :=
  ![{0, 1}, {1, 2}]

private theorem sparseExampleConfig_matching : HasLeftPerfectMatching sparseExampleConfig :=
  ⟨![0, 2], by decide, by decide⟩

/-- The rank-failure probability of `sparseExampleConfig` over `ZMod 11` is at most `2 / 11`
(stated directly on `PMF.toOuterMeasure` from an external `module` client). -/
example :
    (PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).toOuterMeasure
        {w | ¬ Function.Surjective (sparseMatrix sparseExampleConfig w).mulVec} ≤ 2 / 11 := by
  have h := sparseFailProb_le_of_hasLeftPerfectMatching (F := ZMod 11)
    sparseExampleConfig sparseExampleConfig_matching
  simpa [sparseFailProb, ZMod.card] using h

/-- The row matrix of `sparseOKVS` on two distinct keys fails full row rank with probability at
most `2 / 11` over `ZMod 11`. -/
example :
    (PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).toOuterMeasure
        {w | ¬ Function.Surjective
          ((sparseOKVS sparseExampleConfig w).rowMatrix id).mulVec} ≤ 2 / 11 := by
  have h := sparseOKVS_failProb_le (F := ZMod 11) sparseExampleConfig
    (keys := id) Function.injective_id sparseExampleConfig_matching
  simpa [ZMod.card] using h

end CslibFrontierTests.Crypto.OKVS
