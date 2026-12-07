/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.AffineProximityCheck
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checked accepting and rejecting examples for the shared-seed affine proximity check. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPAffineProximityCheck

open Cslib Code PCP

private local instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩

private abbrev F := ZMod 127

private def domain : Finset F := {0, 1}

private noncomputable def quotientCheck (v : F → F) (_ : Unit) (_ : F) : Bool :=
  @decide (v = 0) (Classical.propDecidable _)

-- Both subchecks and the consistency check accept the honest zero words.
example (x : F) :
    affineProximityCheck (k := 1) 0 (fun _ => 1) (fun _ => 0) domain id
      (fun _ (_ : Unit) _ => true) quotientCheck 0 0 0 () () x = true := by
  simp [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck, quotientCheck]

-- With the same exact words, only consistency can reject the unsatisfiable constant constraint.
example :
    (1 : ℝ) / 200 ≤ ((Cslib.Probability.PMF.uniformOfFintype F).toOuterMeasure
      {x | affineProximityCheck (k := 1) 1 (fun _ => 1) (fun _ => 0) domain id
        (fun _ (_ : Unit) _ => true) quotientCheck 0 0 0 () () x = false}).toReal := by
  classical
  have hsize : domain.card = 2 := by decide
  have h := affineProximityCheck_rejection_ge_of_reedSolomonChecks (k := 1) (d := 0)
    (1 : MvPolynomial (Fin 2) F) (fun _ => 1) (fun _ => 0) (by simp) domain (by simp)
    (by simp) (by norm_num [hsize]) (by
      intro A hA
      exact ⟨0, by simp [domain], by simp [affineConstraintEval]⟩)
    (Cslib.Probability.PMF.uniformOfFintype F) id (PMF.map_id _)
    (fun _ (_ : Unit) _ => true) quotientCheck 0 0 0 () () (sLabel := 1) (sQuotient := 1)
    (by
      intro hfar
      have h := hfar 0 (Submodule.zero_mem _)
      simp at h)
    (by
      intro v proof hfar
      have hv : v ≠ 0 := by
        intro heq
        subst v
        have h := hfar 0 (Submodule.zero_mem _)
        norm_num at h
      have hevent : {x | quotientCheck v proof x = false} = Set.univ := by
        ext x
        simp [quotientCheck, hv]
      rw [hevent, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _),
        ENNReal.toReal_one])
  simpa only [min_eq_right (show (1 : ℝ) / 200 ≤ 1 by norm_num)] using h

end CslibFrontierTests.PCPAffineProximityCheck
