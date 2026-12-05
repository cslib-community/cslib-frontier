/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula.Concrete
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for ThresholdFormula

Finite non-trivial `ZMod 5` witness tests exercising `0`-error unauthorized privacy
(`formulaViewPrivacy_indistinguishableWithin`), `1 / 2` guessing
(`formulaSecretGuess_unauthorized_succWithin`), `0`-error reconstruction soundness
(`formulaReconstructFail_succWithin`), explicit computable-weight `= 1` authorized distinguishing
and secret-guessing breaks, and the invalid `k = 0` threshold compiler boundary from
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula.Concrete`.
-/

namespace CslibFrontierTests.Crypto.ConcreteThresholdFormula

open Cslib.Circuits
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped Matrix NNReal

public section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def pts4 : Fin 4 → ZMod 5 := ![1, 2, 3, 4]

private theorem pts4_inj : Function.Injective pts4 := by
  decide

private theorem pts4_nz (i : Fin 4) : pts4 i ≠ 0 := by
  fin_cases i <;> decide

private def andFormula : ThresholdFormula (Fin 4) :=
  .threshold 2 [.leaf 0, .leaf 1]

private theorem andFormula_valid : andFormula.IsValid := by
  decide

private theorem andFormula_fanin : andFormula.maxFanin ≤ 4 := by
  decide

private def nestedFormula : ThresholdFormula (Fin 4) :=
  .threshold 2 [.threshold 1 [.leaf 0, .leaf 1], .threshold 2 [.leaf 2, .leaf 3]]

private theorem nestedFormula_valid : nestedFormula.IsValid := by
  decide

private theorem nestedFormula_fanin : nestedFormula.maxFanin ≤ 4 := by
  decide

private def andWeights : (i : ({0, 1} : Finset (Fin 4))) →
    Fin ((andFormula.toMonotoneSpanProgram pts4 andFormula_fanin).rowDim i.val) → ZMod 5 :=
  fun i _ => if i.val = 0 then 2 else 4

private theorem andWeights_sum :
    ∑ i : ({0, 1} : Finset (Fin 4)),
      Matrix.vecMul (andWeights i)
        ((andFormula.toMonotoneSpanProgram pts4 andFormula_fanin).matrix i.val) =
      (andFormula.toMonotoneSpanProgram pts4 andFormula_fanin).target := by
  decide

theorem formula_view_privacy_zmod5 :
    Game.IndistinguishableWithin
      (formulaViewPrivacyGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
        (fun _ => ![1, 2, 3, 4])
        (fun _ => .threshold 2 [.threshold 1 [.leaf 0, .leaf 1], .threshold 2 [.leaf 2, .leaf 3]])
        (fun _ => by decide) (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => 1))
      (formulaViewPrivacyGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
        (fun _ => ![1, 2, 3, 4])
        (fun _ => .threshold 2 [.threshold 1 [.leaf 0, .leaf 1], .threshold 2 [.leaf 2, .leaf 3]])
        (fun _ => by decide) (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => 3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  formulaViewPrivacy_indistinguishableWithin
    (fun _ => pts4) (fun _ => pts4_inj) (fun _ => pts4_nz)
    (fun _ => nestedFormula) (fun _ => nestedFormula_valid) (fun _ => nestedFormula_fanin)
    (fun _ => {0, 2}) (fun _ => by decide) (fun _ => 1) (fun _ => 3) _

theorem formula_secret_guess_zmod5 :
    Game.SuccWithin
      (formulaSecretGuessGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
        (fun _ => ![1, 2, 3, 4])
        (fun _ => .threshold 2 [.threshold 1 [.leaf 0, .leaf 1], .threshold 2 [.leaf 2, .leaf 3]])
        (fun _ => by decide) (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => 1) (fun _ => 3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  formulaSecretGuess_unauthorized_succWithin
    (fun _ => pts4) (fun _ => pts4_inj) (fun _ => pts4_nz)
    (fun _ => nestedFormula) (fun _ => nestedFormula_valid) (fun _ => nestedFormula_fanin)
    (fun _ => {0, 2}) (fun _ => by decide) (fun _ => 1) (fun _ => 3) _

theorem formula_reconstruct_fail_zmod5 :
    Game.SuccWithin
      (formulaReconstructFailGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
        (fun _ => ![1, 2, 3, 4])
        (fun _ => .threshold 2 [.threshold 1 [.leaf 0, .leaf 1], .threshold 2 [.leaf 2, .leaf 3]])
        (fun _ => by decide) (fun _ => PMF.uniformOfFintype _) (fun _ => 4))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  formulaReconstructFail_succWithin
    (fun _ => pts4) (fun _ => pts4_inj) (fun _ => pts4_nz)
    (fun _ => nestedFormula) (fun _ => nestedFormula_valid) (fun _ => nestedFormula_fanin)
    (fun _ => PMF.uniformOfFintype _) (fun _ => 4) _

theorem formula_view_privacy_break_zmod5 :
    ¬ Game.IndistinguishableWithin
        (formulaViewPrivacyGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
          (fun _ => ![1, 2, 3, 4]) (fun _ => .threshold 2 [.leaf 0, .leaf 1])
          (fun _ => by decide) (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 1))
        (formulaViewPrivacyGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
          (fun _ => ![1, 2, 3, 4]) (fun _ => .threshold 2 [.leaf 0, .leaf 1])
          (fun _ => by decide) (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 3))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_formulaViewPrivacy_indistinguishableWithin_of_weight
    (fun _ => pts4) (fun _ => andFormula) (fun _ => andFormula_fanin)
    (fun _ => {0, 1}) (fun _ => andWeights) (fun _ => 1) (fun _ => 3)
    ⟨0, (), andWeights_sum, by decide, by norm_num, trivial⟩

theorem formula_secret_guess_break_zmod5 :
    ¬ Game.SuccWithin
        (formulaSecretGuessGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
          (fun _ => ![1, 2, 3, 4])
          (fun _ =>
            .threshold 2 [.threshold 1 [.leaf 0, .leaf 1], .threshold 2 [.leaf 2, .leaf 3]])
          (fun _ => by decide) (fun _ => ({0, 2, 3} : Finset (Fin 4))) (fun _ => 1) (fun _ => 3))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  not_formulaSecretGuess_succWithin_of_authorized
    (fun _ => pts4) (fun _ => pts4_inj) (fun _ => pts4_nz)
    (fun _ => nestedFormula) (fun _ => nestedFormula_valid) (fun _ => nestedFormula_fanin)
    (fun _ => {0, 2, 3}) (fun _ => 1) (fun _ => 3)
    ⟨0, (), by decide, by decide, by norm_num, trivial⟩

theorem formula_threshold_zero_boundary_zmod5 :
    (ThresholdFormula.threshold (Party := Fin 4) 0 [.leaf 0, .leaf 1]).eval ∅ = true ∧
    ¬ (ThresholdFormula.threshold (Party := Fin 4) 0 [.leaf 0, .leaf 1]).IsValid ∧
    Game.IndistinguishableWithin
      (formulaSourcePrivacyGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
        (fun _ => ![1, 2, 3, 4]) (fun _ => .threshold 0 [.leaf 0, .leaf 1]) (fun _ => by decide)
        (fun _ => PMF.uniformOfFintype _) (fun _ => ∅) (fun _ => 1))
      (formulaSourcePrivacyGame (F := fun _ => ZMod 5) (Party := fun _ => Fin 4)
        (fun _ => ![1, 2, 3, 4]) (fun _ => .threshold 0 [.leaf 0, .leaf 1]) (fun _ => by decide)
        (fun _ => PMF.uniformOfFintype _) (fun _ => ∅) (fun _ => 3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨threshold_zero_eval_empty _, threshold_zero_not_isValid _,
   threshold_zero_empty_privacy (fun _ => pts4) (fun _ => [.leaf 0, .leaf 1])
     (fun _ => by decide) (fun _ => PMF.uniformOfFintype _)
     (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
     (fun _ => 1) (fun _ => 3) _⟩

end

end CslibFrontierTests.Crypto.ConcreteThresholdFormula
