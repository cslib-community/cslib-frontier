/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.PIR.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
import Mathlib.Tactic.NormNum

/-!
# Concrete Instantiation Checks for Covering-Code and Unmasked PIR

Direct finite-parameter instantiations of `CslibFrontier.Crypto.Protocols.PIR.Concrete` across the
2-server (`RadiusOneCover.cubeThree`) and 4-server (`RadiusOneCover.cubeFour`) covering-code PIR
schemes from [Chor, Goldreich, Kushilevitz and Sudan, Section 3.3, Corollary
2][ChorGoldreichKushilevitzSudan1998], together with a non-vacuous unmasked 1-server baseline on
`Fin 2` exercising `not_indistinguishableWithin_serverPrivacyGame_of_sep`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePirCoveringCode

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.PIR
open scoped NNReal

/-- Direct concrete `0`-error single-server query privacy for the 2-server cover
`RadiusOneCover.cubeThree` (`Fin 2` database). -/
theorem pir_cubeThree_private_concrete :
    Game.IndistinguishableWithin
      (serverPrivacyGame (RadiusOneCover.cubeThree.scheme (Fin 2)) true (fun _ => 0))
      (serverPrivacyGame (RadiusOneCover.cubeThree.scheme (Fin 2)) true (fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate
    (RadiusOneCover.cubeThree.isPrivate_scheme (ι := Fin 2)) true (fun _ => 0) (fun _ => 1)

/-- Direct concrete `0`-error correctness bound for the 4-server cover
`RadiusOneCover.cubeFour` (`Fin 2` database). -/
theorem pir_cubeFour_correct_concrete :
    Game.SuccWithin (correctnessFailureGame (RadiusOneCover.cubeFour.scheme (Fin 2)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_correctnessFailureGame_of_isCorrect
    (RadiusOneCover.cubeFour.isCorrect_scheme (ι := Fin 2))

/-- Direct concrete `0`-error single-server query privacy for the 4-server cover
`RadiusOneCover.cubeFour` (`Fin 2` database). -/
theorem pir_cubeFour_private_concrete :
    Game.IndistinguishableWithin
      (serverPrivacyGame (RadiusOneCover.cubeFour.scheme (Fin 2)) (false, true) (fun _ => 0))
      (serverPrivacyGame (RadiusOneCover.cubeFour.scheme (Fin 2)) (false, true) (fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate
    (RadiusOneCover.cubeFour.isPrivate_scheme (ι := Fin 2)) (false, true) (fun _ => 0)
    (fun _ => 1)

private def unmaskedSingleServerScheme (ι : Type) : Scheme ι Unit Unit ι Bool where
  query i := pure ((), fun _ => i)
  answer _ x q := x q
  reconstruct _ _ a := a ()

private theorem isCorrect_unmaskedSingleServerScheme (ι : Type) :
    (unmaskedSingleServerScheme ι).IsCorrect := by
  rw [IndexedScheme.isCorrect_iff_eval_run]
  intro x i
  rw [IndexedScheme.eval_run]
  simp only [unmaskedSingleServerScheme, ProbComp.eval_pure, PMF.map, Function.comp_def,
    PMF.pure_bind]

private theorem support_serverQuery_unmasked (ι : Type) (i q : ι)
    (hq : q ∈ (ProbComp.eval ((unmaskedSingleServerScheme ι).serverQuery () i)).support) :
    q = i := by
  rw [IndexedScheme.eval_serverQuery] at hq
  simp only [unmaskedSingleServerScheme, ProbComp.eval_pure, PMF.map, Function.comp_def,
    PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hq
  exact hq

/-- Unmasked 1-server baseline on `Fin 2` is perfectly correct yet violates concrete
`1 / 2`-privacy via `not_indistinguishableWithin_serverPrivacyGame_of_sep`. -/
private theorem pir_unmasked_correct_and_refutes :
    (unmaskedSingleServerScheme (Fin 2)).IsCorrect ∧
      ¬ Game.IndistinguishableWithin
          (serverPrivacyGame (unmaskedSingleServerScheme (Fin 2)) () (0 : Fin 2))
          (serverPrivacyGame (unmaskedSingleServerScheme (Fin 2)) () (1 : Fin 2))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨isCorrect_unmaskedSingleServerScheme (Fin 2), ?_⟩
  refine not_indistinguishableWithin_serverPrivacyGame_of_sep
    (p := fun q => decide (q = (1 : Fin 2))) (n := 1) (r := ()) ?_ ?_ trivial (by norm_num)
  · intro q hq
    rw [support_serverQuery_unmasked (Fin 2) 0 q hq]
    decide
  · intro q hq
    rw [support_serverQuery_unmasked (Fin 2) 1 q hq]
    decide

end CslibFrontierTests.Crypto.ConcretePirCoveringCode
