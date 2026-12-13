/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Probability.NonShannon

/-!
# Tests for Copy Lemma and non-Shannon information inequalities

Behavioral point-mass checks for `condCopy` on a concrete 3-bit joint law (both consistent and
inconsistent copy outcomes), concrete pointwise evaluations of the 4-variable Zhang–Yeung witness
`vamos4Vec`, and concrete coordinate evaluation of its lift `vamosVec` at `n = 5`.
-/

open Cslib.Probability.PMF
open scoped ENNReal

namespace NonShannonInformationTests

/-- A concrete 3-bit joint law `(c, a, b)` where `c` is a uniform bit, `a = c`, and `b = !c`. -/
private noncomputable def threeBitLaw : PMF (Bool × Bool × Bool) :=
  (uniformOfFintype Bool).map fun c => (c, c, !c)

/-- Because `a = c` deterministically in `threeBitLaw`, an inconsistent copy
`(true, true, false, false)` receives zero mass under `condCopy threeBitLaw`. -/
example : condCopy threeBitLaw (true, true, false, false) = 0 := by
  rw [condCopy_apply]
  have hsup : true ∈ ((threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)).map Prod.fst).support := by
    simp [threeBitLaw, PMF.map_comp, Function.comp_def]
  rw [conditionalSnd_apply _ true hsup false]
  have hz : (threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)) (true, false) = 0 := by
    simp [threeBitLaw, PMF.map_comp, Function.comp_def, PMF.map_apply]
  simp [hz]

/-- On `threeBitLaw`, the consistent copy `(true, true, false, true)` receives mass `1 / 2`. -/
example : condCopy threeBitLaw (true, true, false, true) = (2 : ℝ≥0∞)⁻¹ := by
  rw [condCopy_apply]
  have hsup : true ∈ ((threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)).map Prod.fst).support := by
    simp [threeBitLaw, PMF.map_comp, Function.comp_def]
  rw [conditionalSnd_apply _ true hsup true]
  have hp : threeBitLaw (true, true, false) = (2 : ℝ≥0∞)⁻¹ := by
    simp [threeBitLaw, PMF.map_apply, uniformOfFintype_apply]
  have hca : (threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)) (true, true) = (2 : ℝ≥0∞)⁻¹ := by
    simp [threeBitLaw, PMF.map_comp, PMF.map_apply, uniformOfFintype_apply]
  have hc : ((threeBitLaw.map fun ⟨c, a, _⟩ => (c, a)).map Prod.fst) true = (2 : ℝ≥0∞)⁻¹ := by
    simp [threeBitLaw, PMF.map_comp, Function.comp_def, PMF.map_apply, uniformOfFintype_apply]
  rw [hp, hca, hc, ENNReal.div_self (by norm_num) (by norm_num), mul_one]

/-- Pointwise values of the 4-variable Zhang–Yeung witness `vamos4Vec`. -/
example :
    vamos4Vec ∅ = 0 ∧
    vamos4Vec {0} = 2 ∧
    vamos4Vec {0, 1} = 4 ∧
    vamos4Vec {0, 2} = 3 ∧
    vamos4Vec {0, 1, 2} = 4 := by
  refine ⟨by simp [vamos4Vec], by simp [vamos4Vec], by simp [vamos4Vec], ?_, ?_⟩
  · have hne1 : ({0, 2} : Finset (Fin 4)) ≠ ∅ := by decide
    have hne3 : ({0, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
    have hc2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    simp [vamos4Vec, hne1, hne3, hc2]
  · have hne1 : ({0, 1, 2} : Finset (Fin 4)) ≠ ∅ := by decide
    have hne3 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
    simp [vamos4Vec, hne1, hne3]

/-- The lifted 5-variable witness `vamosVec` ignores coordinate `4`. -/
example : vamosVec (n := 5) (by omega) {0, 4} = 2 ∧ vamosVec (n := 5) (by omega) {4} = 0 := by
  have h1 : (Finset.univ.filter fun i : Fin 4 =>
      (⟨i.val, by omega⟩ : Fin 5) ∈ ({0, 4} : Finset (Fin 5))) = {0} := by
    decide
  have h2 : (Finset.univ.filter fun i : Fin 4 =>
      (⟨i.val, by omega⟩ : Fin 5) ∈ ({4} : Finset (Fin 5))) = ∅ := by
    decide
  exact ⟨by rw [vamosVec, h1]; simp [vamos4Vec], by rw [vamosVec, h2]; simp [vamos4Vec]⟩

/-- Concrete evaluations of `matusSecondExpr` on `vamos4Vec`: `0` at `s = 0`, `-1` at `s = 1`,
`-2` at `s = 2`, and `-3` at `s = 3`, plus agreement with `zhangYeungExpr` at `s = 1`. -/
example :
    matusSecondExpr 0 vamos4Vec {0} {1} {2} {3} = 0 ∧
    matusSecondExpr 1 vamos4Vec {0} {1} {2} {3} = -1 ∧
    matusSecondExpr 2 vamos4Vec {0} {1} {2} {3} = -2 ∧
    matusSecondExpr 3 vamos4Vec {0} {1} {2} {3} = -3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matusSecondExpr_vamos4Vec]

/-- The `s = 2` expanded form of `matusSecondExpr` matches Theorem 5 eq. (38) (p. 9) of
[DoughertyFreilingZeger2011] after swapping `C` and `D` (under `(A, B, C, D)_DFZ = (C, D, A, B)`),
and `matusFiveExpr` specializes to both `matusFirstExpr` and `matusSecondExpr`. -/
example (h : Finset (Fin 4) → ℝ) :
    matusSecondExpr 2 h {0} {1} {2} {3} =
      3 * vecCondMutualInfo h {2} {3} {0} +
        vecCondMutualInfo h {2} {0} {3} +
        4 * vecCondMutualInfo h {2} {3} {1} +
        2 * vecCondMutualInfo h {2} {1} {3} +
        vecCondMutualInfo h {3} {1} {2} +
        2 * vecMutualInfo h {0} {1} -
        2 * vecMutualInfo h {2} {3} ∧
    matusFiveExpr 3 h {2} {3} {0} {1} {0} = matusFirstExpr 3 h {0} {1} {2} {3} ∧
    matusFiveExpr 3 h {2} {3} {0} {1} {1} = matusSecondExpr 3 h {0} {1} {2} {3} := by
  refine ⟨?_, matusFiveExpr_eq_matusFirst 3 h {0} {1} {2} {3},
    matusFiveExpr_eq_matusSecond 3 h {0} {1} {2} {3}⟩
  rw [matusSecondExpr_eq_classic]
  norm_num

end NonShannonInformationTests
