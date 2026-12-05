/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete tests for Plain-model Yao composition bounds and leakage witnesses

Exercises both the positive concrete composition theorem
(`indistinguishableWithin_composedProtocol_garbler` with `faithfulOneBitOTProtocol` at `ε = 0` for
`n > 0`) and the exact `= 1` OT/garbling leakage refutations (`leakyAndGarbling`,
`transparentChoiceOTProtocol`, `faithfulOneBitOTProtocol`).
-/

public section

namespace Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Yao
open Cslib.Probability
open scoped NNReal

/-- Trivial party-`0` simulator for `faithfulOneBitOTProtocol`: party `0` receives no messages in
`faithfulOTSchedule`, so its view is determined solely by its own input. -/
private def faithfulOTGarblerSim (_n : ℕ) (_ : Unit) (J : Finset (Fin 2)) :
    CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) J :=
  fun qI _ => pure fun i =>
    { input := qI i
      coins := ()
      received := match i.val with
        | 0 => ⟨fun h0 => absurd h0 (by decide), ()⟩
        | 1 => ⟨fun _ _ _ => [], ()⟩ }

private theorem faithfulOT_garbler_perfect
    (q : (i : Fin 2) → (batchOTSpec 1 (List Bool)).Query () i) :
    Game.IndistinguishableWithin
      (batchOTIdealGame 1 (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) q)
      (batchOTRealGame 1 (List Bool) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) q)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro n _ D _
  have heq :
      batchOTIdealGame 1 (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) q D n =
      batchOTRealGame 1 (List Bool) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) q D n := by
    unfold batchOTIdealGame batchOTRealGame
    erw [ProbComp.eval_bind, eval_idealJoint]
    simp only [batchOTFunctionality, faithfulOTGarblerSim, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [ProbComp.eval_pure]
    repeat erw [PMF.pure_bind]
    refine congrArg (fun p => ProbComp.eval (D n p)) ?_
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hi0 : i.val = 0 := by simpa [Composition.subCoalition] using i.property
      ext
      · rfl
      · rcases i with ⟨i, hi⟩
        dsimp only at hi0
        subst hi0
        refine Prod.ext (funext fun h => by simp at h) rfl
    · fin_cases j <;> rfl
  rw [heq, Game.advantage_self]

/-- Non-vacuous positive instantiation of `indistinguishableWithin_composedProtocol_garbler`:
composing `leakyAndGarbling` with `faithfulOneBitOTProtocol` is perfectly secure (`ε = 0`) against
a corrupted garbler (`{0}`) for all `0 < n` and all distinguishers. -/
theorem yao_faithfulOT_garbler_composed_concrete (x₀ x₁ : Bool) :
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.IndistinguishableWithin
      (yaoComposedIdealGame leakyAndGarbling andParams {0}
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (andInput x₀ x₁))
      (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) {0} (andInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  ⟨faithfulOTGarblerSim,
   indistinguishableWithin_composedProtocol_garbler rfl leakyAndGarbling_correct andParams
     (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld) faithfulOTGarblerSim
     (andInput x₀ x₁) (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
     (fun _ r => r) (fun _ _ => 0)
     (fun n r_coins => faithfulOT_garbler_perfect (transferQueries n andParams (andInput x₀ x₁)
       r_coins))
     (fun _ _ _ _ _ _ => trivial)⟩

theorem yao_transparentOT_and_leakyGarbling_broken :
    leakyAndGarbling.Correct ∧
    ¬ Game.IndistinguishableWithin
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) {0} (andInput false false))
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) {0} (andInput false true))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) {1} (andInput false false))
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) {1} (andInput true false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨leakyAndGarbling_correct,
   not_transparentOT_composed_indistinguishableWithin_lt (fun _ _ _ => True) 0 () trivial
     (by norm_num),
   not_leakyGarbling_composed_indistinguishableWithin_lt (fun _ _ _ => True) 0 () trivial
     (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests
