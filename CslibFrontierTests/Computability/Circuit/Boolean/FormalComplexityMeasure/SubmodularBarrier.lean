/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularBarrier
import Mathlib.Tactic.NormNum

/-!
# Tests for Razborov's submodular formal complexity measure barrier

Concrete witnesses exercising:
* a nontrivial submodular `FormalComplexityMeasure 2` and its real embedding `.toReal` (showing
  non-vacuity of `IsSubmodular`, `le_leafSize`, and `measure_le_four_mul`);
* a `0`-variable boundary witness (`μ(false) = 10`) showing why `1 ≤ n` is needed in
  `measure_le_four_mul` and why `measure_le_four_mul_add_consts` carries the constant terms.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularBarrier

open Cslib
open Cslib.Circuits.Boolean

/-- Indicator of truth at `0^n`, a modular (hence submodular) integer formal complexity measure. -/
private def evalZeroMeasure (n : ℕ) : FormalComplexityMeasure n where
  measure f := if f (fun _ => false) then 1 else 0
  input_le _ := by simp
  not_input_le _ := by simp
  and_le f g := by cases hf : f (fun _ => false) <;> cases hg : g (fun _ => false) <;> simp [hf, hg]
  or_le f g := by cases hf : f (fun _ => false) <;> cases hg : g (fun _ => false) <;> simp [hf, hg]

private theorem evalZeroMeasure_isSubmodular (n : ℕ) : (evalZeroMeasure n).IsSubmodular := by
  intro f g
  cases hf : f (fun _ => false) <;> cases hg : g (fun _ => false) <;>
    simp [evalZeroMeasure, hf, hg]

/-- Concrete submodular integer & real formal complexity measure witnesses at `n = 2`. -/
example :
    (evalZeroMeasure 2).measure (fun _ => true) = 1 ∧
    (evalZeroMeasure 2).toReal.IsSubmodular ∧
    (evalZeroMeasure 2).measure (fun _ => true) ≤ 4 * 2 ∧
    (evalZeroMeasure 2).toReal.measure (fun _ => true) ≤ 4 * (2 : ℝ) :=
  ⟨rfl,
   (evalZeroMeasure 2).isSubmodular_toReal_iff.2 (evalZeroMeasure_isSubmodular 2),
   FormalComplexityMeasure.measure_le_four_mul (by decide) (evalZeroMeasure 2)
     (evalZeroMeasure_isSubmodular 2) (fun _ => true),
   RealFormalComplexityMeasure.measure_le_four_mul (by decide) (evalZeroMeasure 2).toReal
     ((evalZeroMeasure 2).isSubmodular_toReal_iff.2 (evalZeroMeasure_isSubmodular 2))
     (fun _ => true)⟩

/-- Concrete `le_leafSize` witnesses for `evalZeroMeasure 2` and `(evalZeroMeasure 2).toReal` on a
constant-free formula computing `fun _ => true`. -/
example :
    let F : Circuits.Formula signature 2 :=
      (Circuits.Formula.input 0).or (Circuits.Formula.input 0).not
    F.leafSize = 2 ∧
    (evalZeroMeasure 2).measure (fun _ => true) ≤ F.leafSize ∧
    (evalZeroMeasure 2).toReal.measure (fun _ => true) ≤ (F.leafSize : ℝ) := by
  intro F
  have hF : F.IsConstantFree := ⟨trivial, trivial⟩
  have hf : F.Computes interpretation (fun _ => true) := fun x => by
    simp [F, Circuits.Formula.or, Circuits.Formula.not, interpretation]
  exact ⟨by decide,
    FormalComplexityMeasure.le_leafSize (evalZeroMeasure 2) hF hf,
    RealFormalComplexityMeasure.le_leafSize (evalZeroMeasure 2).toReal hF hf⟩

/-- Boundary witness at `n = 0`: the literal axioms are vacuous, so a submodular
`RealFormalComplexityMeasure 0` can assign `μ(false) = 10 > 4 * 0`, exercising
`measure_le_four_mul_add_consts`. -/
private def zeroArityWitness : RealFormalComplexityMeasure 0 where
  measure f := if f Fin.elim0 then 0 else 10
  measure_nonneg f := by cases f Fin.elim0 <;> norm_num
  input_le i := i.elim0
  not_input_le i := i.elim0
  and_le f g := by
    cases hf : f Fin.elim0 <;> cases hg : g Fin.elim0 <;> simp [hf, hg]
  or_le f g := by
    cases hf : f Fin.elim0 <;> cases hg : g Fin.elim0 <;> simp [hf, hg]

private theorem zeroArityWitness_isSubmodular : zeroArityWitness.IsSubmodular := by
  intro f g
  cases hf : f Fin.elim0 <;> cases hg : g Fin.elim0 <;>
    simp [zeroArityWitness, hf, hg]

example :
    4 * (0 : ℝ) < zeroArityWitness.measure (fun _ => false) ∧
    zeroArityWitness.measure (fun _ => false) ≤
      4 * (0 : ℝ) + zeroArityWitness.measure (fun _ => false) +
        zeroArityWitness.measure (fun _ => true) := by
  refine ⟨by simp [zeroArityWitness], ?_⟩
  simpa using RealFormalComplexityMeasure.measure_le_four_mul_add_consts zeroArityWitness
    zeroArityWitness_isSubmodular (fun _ => false)

end CslibFrontierTests.Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularBarrier
