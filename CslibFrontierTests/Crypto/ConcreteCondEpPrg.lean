/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for conditional PRGs and one-way regularity buckets

Substantive finite instantiations of exact `1 / 2` distinguishing breaks, exact `= 1` inversion
attacks (`zeroWordInverter`, `idInverter`), and regularity-bucket lower bounds from
`CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Concrete`.
All helper fixtures are theorem-local, and no test theorem assumes a refutable hypothesis.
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

/-- Concrete `= 1` inversion breaks for `zeroWordInverter` (against constant-zero length-preserving
maps) and `idInverter` (`id`), plus concrete regularity-bucket existence at `n = 2`. -/
theorem test_oneWay_attacks_and_regularityBucket :
    let constLenZero (z : List Bool) : List Bool := List.replicate z.length false
    ¬ Game.SuccWithin (fun adv k => ProbComp.eval (inversionGame constLenZero adv k))
        (fun _ (_ : Unit) adv => IsPPT Turing.MultiTapeTM.encBits adv) (fun _ _ => 1 / 2) ∧
      ¬ Game.SuccWithin (fun adv k => ProbComp.eval (inversionGame id adv k))
        (fun _ (_ : Unit) adv => IsPPT Turing.MultiTapeTM.encBits adv) (fun _ _ => 1 / 2) ∧
      ∃ r : Fin 3, (2 : ℝ≥0) ^ r.val / ((2 + 1 : ℝ≥0) * 2 ^ 2) ≤
        Game.succProbability
          (ProbComp.eval (inversionGame constLenZero uniformGuessInverter 2)) := by
  intro constLenZero
  refine ⟨?_, ?_, exists_regularityBucket_succProbability_ge constLenZero 2⟩
  · exact not_succWithin_inversionGame_zeroWordInverter constLenZero (n := 2) (r := ())
      (fun x => by simp only [constLenZero, List.length_ofFn, List.length_replicate])
      isPPT_zeroWordInverter (by norm_num)
  · exact not_succWithin_inversionGame_idInverter id (n := 2) (r := ())
      (fun _ => rfl) isPPT_idInverter (by norm_num)

end CslibFrontierTests.Crypto.ConcreteCondEpPrg
