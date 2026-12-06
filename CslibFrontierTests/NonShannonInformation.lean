/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Probability.NonShannon
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for Copy Lemma and non-Shannon information inequalities

Behavioral checks for `condCopy` on a concrete 3-variable joint law (including point masses on
supported and unsupported copy outcomes), exact values of the Vámos polymatroid `vamos4Vec`,
and Matúš's separating family `hMix 2`.
-/

open Cslib.Probability.PMF
open scoped ENNReal

namespace NonShannonInformationTests

/-- A concrete 3-bit joint law `(c, a, b)` where `c` is a uniform bit, `a = c`, and `b = !c`. -/
private noncomputable def threeBitLaw : PMF (Bool × Bool × Bool) :=
  (uniformOfFintype Bool).map fun c => (c, c, !c)

/-- On `threeBitLaw`, `condCopy` preserves the original law `(c, a, b)`, preserves the `(c, a)`
marginal, and gives zero conditional mutual information `I((a, b); a' | c) = 0`. -/
example :
    (condCopy threeBitLaw).map (fun ⟨c, a, b, _⟩ => (c, a, b)) = threeBitLaw ∧
    (condCopy threeBitLaw).map (fun ⟨c, _, _, a'⟩ => (c, a')) =
      threeBitLaw.map (fun ⟨c, a, _⟩ => (c, a)) ∧
    condMutualInfo ((condCopy threeBitLaw).map fun ⟨c, a, b, a'⟩ => (c, (a, b), a')) = 0 :=
  ⟨condCopy_map_orig threeBitLaw, condCopy_map_copy threeBitLaw,
    condMutualInfo_condCopy_eq_zero threeBitLaw⟩

/-- Because `a = c` deterministically in `threeBitLaw`, an inconsistent copy `(true, true, false,
false)` receives zero mass under `condCopy threeBitLaw`. -/
example : condCopy threeBitLaw (true, true, false, false) = 0 := by
  rw [condCopy_apply]
  have hsup : true ∈ ((threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)).map Prod.fst).support := by
    simp [threeBitLaw, PMF.map_comp, Function.comp_def]
  rw [conditionalSnd_apply _ true hsup false]
  have hz : (threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)) (true, false) = 0 := by
    simp [threeBitLaw, PMF.map_comp, Function.comp_def, PMF.map_apply]
  simp [hz]

/-- Concrete values of `vamos4Vec` and separation of `AlmostEntropicCone 4` from `IsPolymatroid`.
-/
example :
    vamos4Vec ∅ = 0 ∧
    vamos4Vec {0} = 2 ∧
    vamos4Vec {0, 1} = 4 ∧
    vamos4Vec {0, 2} = 3 ∧
    IsPolymatroid vamos4Vec ∧
    zhangYeungExpr vamos4Vec {0} {1} {2} {3} = -1 ∧
    vamos4Vec ∉ AlmostEntropicCone 4 := by
  refine ⟨by simp [vamos4Vec], by simp [vamos4Vec], by simp [vamos4Vec], ?_,
    vamos4Vec_isPolymatroid, zhangYeungExpr_vamos4Vec, vamos4Vec_not_mem_almostEntropic⟩
  have hne1 : ({0, 2} : Finset (Fin 4)) ≠ ∅ := by decide
  have hne3 : ({0, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
  have hc2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  simp [vamos4Vec, hne1, hne3, hc2]

/-- At `s = 2`, `hMix 2` satisfies `M_1^{(A)} ≥ 1/2` and `M_2^{(A)} ≥ 1/2` while violating
`M_3^{(A)} = -1/2`. -/
example :
    IsPolymatroid (hMix 2) ∧
    1 / 2 ≤ matusAExpr 1 (hMix 2) {0} {1} {2} {3} ∧
    1 / 2 ≤ matusAExpr 2 (hMix 2) {0} {1} {2} {3} ∧
    matusAExpr 3 (hMix 2) {0} {1} {2} {3} = -(1 / 2) ∧
    hMix 2 ∉ AlmostEntropicCone 4 := by
  obtain ⟨hpm, hle, heq, hnot⟩ := hMix_separates_matusA 2
  exact ⟨hpm, hle 1 (by omega) (by omega), hle 2 (by omega) (by omega), heq, hnot⟩

end NonShannonInformationTests
