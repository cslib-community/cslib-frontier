/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for conditional PRGs

Substantive finite instantiations exercising exact `1 / 2` distinguishing breaks, unified real-game
constant-head evaluation (`false`/`true`), opposite-head `1`-advantage separation, and `Finset.univ`
real-game equivalence from `CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Concrete`.
All helper fixtures are theorem-local (`0` exported test `def`s), and no test theorem assumes a
refutable hypothesis.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteCondEpPrg

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Concrete distinguishing advantage `1 / 2` and `Game.IndistinguishableWithin` refutation at
`n = 2` for a zero-padded generator via `headZeroDistinguisher`. -/
theorem test_condEPPRG_headZero_zeroPad :
    let zeroPad (z : List Bool) : List Bool := List.replicate (Nat.log 2 z.length) false ++ z
    Game.succProbability (condEPPRGIdealGame 1 headZeroDistinguisher 2) = 1 / 2 ∧
      Game.advantage
        (condEPPRGRealGame zeroPad (fun _ => Finset.univ)
          (fun _ => Finset.univ_nonempty) headZeroDistinguisher 2)
        (condEPPRGIdealGame 1 headZeroDistinguisher 2) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (condEPPRGRealGame zeroPad (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty))
        (condEPPRGIdealGame 1)
        (fun _ (_ : Unit) adv => IsPPT Turing.MultiTapeTM.encBool adv)
        (fun _ _ => 1 / 4) := by
  intro zeroPad
  have hhead : ∀ x ∈ (Finset.univ : Finset (Cslib.BitString 2)),
      (zeroPad (List.ofFn x)).headD true = false := by
    intro x _
    simp only [zeroPad, List.length_ofFn, show Nat.log 2 2 = 1 by decide,
      List.replicate_one, List.cons_append, List.headD_cons]
  refine ⟨succProbability_condEPPRGIdealGame_headZeroDistinguisher 1 2 (by decide), ?_, ?_⟩
  · exact advantage_condEPPRG_headZeroDistinguisher_eq_half (by decide) hhead
  · exact not_indistinguishableWithin_condEPPRG_of_head_false (by decide) hhead (r := ())
      isPPT_headZeroDistinguisher (by norm_num)

/-- Concrete opposite-head real-ensemble refutation (`false` vs `true` / empty `[]` under
`headD true`), `bool`-parameterized `condEPPRGRealGame` evaluations (`1` and `0`), and
`Finset.univ` real-game equivalence at `n = 2`. -/
theorem test_condEPPRG_oppositeHead_and_univ :
    let falseHead (z : List Bool) : List Bool := false :: z
    let trueHead (z : List Bool) : List Bool := true :: z
    Game.succProbability (condEPPRGRealGame falseHead (fun _ => Finset.univ)
        (fun _ => Finset.univ_nonempty) headZeroDistinguisher 2) = 1 ∧
      Game.succProbability (condEPPRGRealGame trueHead (fun _ => Finset.univ)
          (fun _ => Finset.univ_nonempty) headZeroDistinguisher 2) = 0 ∧
      condEPPRGRealGame falseHead (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
          headZeroDistinguisher 2 =
        ((BitString.uniformList 2).map falseHead).bind
          (fun y => ProbComp.eval (headZeroDistinguisher 2 y)) ∧
      ¬ Game.IndistinguishableWithin
        (condEPPRGRealGame falseHead (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty))
        (condEPPRGRealGame trueHead (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty))
        (fun _ (_ : Unit) adv => IsPPT Turing.MultiTapeTM.encBool adv)
        (fun _ _ => 1 / 2) := by
  intro falseHead trueHead
  have hfalse : ∀ x ∈ (Finset.univ : Finset (Cslib.BitString 2)),
      (falseHead (List.ofFn x)).headD true = false := fun _ _ => rfl
  have htrue : ∀ x ∈ (Finset.univ : Finset (Cslib.BitString 2)),
      (trueHead (List.ofFn x)).headD true = true := fun _ _ => rfl
  refine ⟨succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_eq false hfalse,
    succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_eq true htrue,
    condEPPRGRealGame_univ_eq falseHead headZeroDistinguisher 2,
    not_indistinguishableWithin_condEPPRG_oppositeHead hfalse htrue (r := ())
      isPPT_headZeroDistinguisher (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteCondEpPrg
