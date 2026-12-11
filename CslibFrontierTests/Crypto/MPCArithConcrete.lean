/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Beaver.Concrete
import CslibFrontier.Crypto.Protocols.MPC.BGW.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Concrete
import CslibFrontier.Crypto.Protocols.MPC.SPDZ.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform

/-!
# Concrete-Security Tests for SPDZ, BGW, Beaver, Replicated 3PC, and Bar-Ilan–Beaver

Exercises concrete numerical parameters, `t + 1` threshold breaks, boundary leakage witnesses,
cost thresholds, and exact non-vacuity refutations across:

1. `SPDZ.Concrete` (concrete `p = 7, T = 3` `< 1 / 7` non-vacuity refutation directly on
   `macCheckSoundnessAdvGame`),
2. `BGW.Concrete` (`m = 5, t = 2` over `ZMod 7`, `|I| = 3 = t + 1` advantage-`1` attacks and
   arbitrary-simulator `< 1 / 2` refutations),
3. `Beaver.Concrete` (`m = 4, p = 7`, concrete `0`-error privacy in `beaverTripleWorld`, private
   zero-triple world boundary leak, and arbitrary-simulator `< 1 / 2` refutation via
   `Game.IndistinguishableWithin.not_of_agreeing_ideal_lt`),
4. `Replicated3PC.Concrete` (`ZMod (2 ^ 32)` composite-ring `2`-of-`3` secret reconstruction and
   private zero-mask boundary leakage refutation), and
5. `BarIlanBeaver` and `BarIlanBeaver.Concrete` (`ZMod 7` and `ZMod 2`, generalized `invWorld` /
   `ProbComp.uniform` / `Protocol.run` cost and sharp unit-query thresholds,
   `Game.SuccWithin.not_of_lt` cleared-inverse / cleared-denominator breaks, and
   `Game.IndistinguishableWithin.not_of_lt` zero-sum / zero-denominator / `I = Finset.univ`
   separations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCArithConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Nontrivial (ZMod (2 ^ 32)) := ⟨⟨0, 1, by decide⟩⟩

/-! ### 1. SPDZ concrete `p = 7, T = 3` `macCheckSoundnessAdvGame` refutation -/

example :
    ¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, SPDZ.SPDZMacAdv 7 3) κ =>
        ProbComp.eval (SPDZ.macCheckSoundnessAdvGame 7 3 (A κ).adv (A κ).err (A κ).deltaShift))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) := by
  let err₀ : Fin 3 → ZMod 7 := ![0, 2, 0]
  have herr₀ : err₀ ≠ 0 := by
    intro h
    have h1 : err₀ 1 = 2 := by simp [err₀]
    rw [congrFun h 1] at h1
    exact absurd h1 (by decide)
  exact SPDZ.not_spdzMacCheck_succWithin_lt (p := fun _ => 7) (T := fun _ => 3)
    (fun A => A) (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) 0 ()
    (fun _ => SPDZ.constSPDZMacAdv err₀) trivial herr₀ rfl (by norm_num)

/-! ### 2. BGW `m = 5, t = 2` (`|I| = 3 = t + 1`) threshold-breakdown tests over `ZMod 7` -/

private def bgwParams5 : Params (ZMod 7) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

private abbrev BGW5SumAdv :=
  ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 5))) →
    PartyView (fun _ => ZMod 7) (fun _ => Randomness bgwParams5)
      (BGW.bgwSumSchedule 5 (ZMod 7)) i) × (Fin 5 → ZMod 7) → ProbComp Bool

example (S : ∀ _ : ℕ, CoalitionSimulator (BGW.bgwSumSchedule 5 (ZMod 7))
    (fun _ => ZMod 7) (fun _ => Randomness bgwParams5) (fun _ => ZMod 7) {0, 1, 2}) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : BGW5SumAdv) κ =>
          ProbComp.eval (idealJoint (BGW.bgwSumFunctionality 5) {0, 1, 2} (S κ)
            (![0, 0, 0, 0, 0] : Fin 5 → ZMod 7) >>= D κ))
        (fun (D : BGW5SumAdv) κ =>
          ((BGW.bgwSumProtocol bgwParams5).realJoint noOracleWorld {0, 1, 2}
            (![0, 0, 0, 0, 0] : Fin 5 → ZMod 7)).bind fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : BGW5SumAdv) κ =>
          ProbComp.eval (idealJoint (BGW.bgwSumFunctionality 5) {0, 1, 2} (S κ)
            (![0, 0, 0, 1, 6] : Fin 5 → ZMod 7) >>= D κ))
        (fun (D : BGW5SumAdv) κ =>
          ((BGW.bgwSumProtocol bgwParams5).realJoint noOracleWorld {0, 1, 2}
            (![0, 0, 0, 1, 6] : Fin 5 → ZMod 7)).bind fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) :=
  BGW.not_bgwSum_indistinguishableWithin_of_authorized (F := fun _ => ZMod 7) (fun _ => bgwParams5)
    (fun _ => {0, 1, 2}) S 3 (fun _ => (![0, 0, 0, 0, 0] : Fin 5 → ZMod 7))
    (fun _ => (![0, 0, 0, 1, 6] : Fin 5 → ZMod 7))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 ()
    (by
      dsimp [authorized, bgwParams5]
      decide)
    (by
      funext ⟨i, hi⟩
      fin_cases hi
      · rfl
      · rfl
      · rfl)
    (by decide) (by decide) trivial (by norm_num)

private abbrev BGW5DegRedAdv :=
  ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 5))) →
    PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Randomness bgwParams5)
      (allToAllSchedule 5 (spec := noOracleSpec) (ZMod 7)) i) → ProbComp Bool

example (S : ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 5))) → ZMod 7 × ZMod 7) →
    ProbComp ((i : ({0, 1, 2} : Finset (Fin 5))) →
      PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Randomness bgwParams5)
        (allToAllSchedule 5 (spec := noOracleSpec) (ZMod 7)) i)) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : BGW5DegRedAdv) κ =>
          (((BGW.bgwDegreeReductionProtocol bgwParams5).evalWith noOracleWorld
            (![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)).map
            (fun r => ({0, 1, 2} : Finset (Fin 5)).restrict r.1)).bind
            fun v => ProbComp.eval (D κ v))
        (fun (D : BGW5DegRedAdv) κ => ProbComp.eval (S κ
          (({0, 1, 2} : Finset (Fin 5)).restrict
            (![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)) >>=
          D κ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : BGW5DegRedAdv) κ =>
          (((BGW.bgwDegreeReductionProtocol bgwParams5).evalWith noOracleWorld
            (![(0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)).map
            (fun r => ({0, 1, 2} : Finset (Fin 5)).restrict r.1)).bind
            fun v => ProbComp.eval (D κ v))
        (fun (D : BGW5DegRedAdv) κ => ProbComp.eval (S κ
          (({0, 1, 2} : Finset (Fin 5)).restrict
            (![(0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)) >>=
          D κ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) :=
  BGW.not_bgwDegreeReduction_indistinguishableWithin_of_authorized (F := fun _ => ZMod 7)
    (fun _ => bgwParams5) (fun _ => {0, 1, 2}) S 3
    (fun _ => (![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7))
    (fun _ => (![(0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 ()
    (by
      dsimp [authorized, bgwParams5]
      decide)
    (by
      funext ⟨i, hi⟩
      fin_cases hi
      · rfl
      · rfl
      · rfl)
    (by decide) trivial (by norm_num)

/-! ### 3. Beaver (`m = 4, p = 7`) zero-triple boundary leakage witness -/

private def detZeroBeaverTripleWorld (p m : ℕ) : MultiOracleWorld (Beaver.beaverTripleSpec p m) :=
  fun _ _ => pure (fun _ => ⟨0, 0, 0⟩)

private noncomputable def beaverMulOpeningDistinguisher (p m : ℕ) (I : Finset (Fin m))
    (i₀ : I) (j₀ : Fin m) (target : ZMod p × ZMod p) :
    ((i : I) → PartyView (fun _ => ZMod p × ZMod p) (fun _ => Unit)
      (Beaver.beaverMulSchedule p m) i) × (Fin m → ZMod p) → ProbComp Bool :=
  fun r =>
    let msgs := (broadcastSteps m (spec := Beaver.beaverTripleSpec p m)
      (Msg := ZMod p × ZMod p) (State := fun _ => Unit) (Out := fun _ => Fin m → ZMod p × ZMod p)
      (fun _ _ => 0) (fun _ _ msgs => msgs)).outputAt i₀.val () (r.1 i₀).received.2
    pure (decide (msgs j₀ = target))

private theorem bind_beaverMulOpeningDistinguisher_detZero (p m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) (j₀ : Fin m) (target : ZMod p × ZMod p)
    (xy : Fin m → ZMod p × ZMod p) :
    ((Beaver.beaverMulProtocol p m).realJoint (detZeroBeaverTripleWorld p m) I xy).bind
        (fun r => ProbComp.eval (beaverMulOpeningDistinguisher p m I i₀ j₀ target r)) =
      PMF.pure (decide (xy j₀ = target)) := by
  simp only [Protocol.realJoint, Beaver.evalWith_beaverMulProtocol, detZeroBeaverTripleWorld,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
    beaverMulOpeningDistinguisher, oracleBroadcastView, outputAt_broadcastSteps, Finset.restrict]
  simp [Beaver.localMaskedOpening]

private abbrev Beaver4Adv :=
  ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 4))) →
    PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit)
      (Beaver.beaverMulSchedule 7 4) i) × (Fin 4 → ZMod 7) → ProbComp Bool

example :
    Game.IndistinguishableWithin
      (fun (D : Beaver4Adv) κ =>
        ProbComp.eval (idealJoint (sharedMulFunctionality 4) {0, 1, 2}
          (Beaver.beaverMulSim 7 4 {0, 1, 2})
          (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7) >>= D κ))
      (fun (D : Beaver4Adv) κ =>
        ((Beaver.beaverMulProtocol 7 4).realJoint (Beaver.beaverTripleWorld 7 4) {0, 1, 2}
          (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7)).bind
          fun r => ProbComp.eval (D κ r))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  Beaver.beaverMul_indistinguishableWithin (p := fun _ => 7) {0, 1, 2} (by decide)
    (fun _ => (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7))
    (fun _ (_ : Unit) _ => True)

example (S : ∀ _ : ℕ, CoalitionSimulator (Beaver.beaverMulSchedule 7 4)
    (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit) (fun _ => ZMod 7) {0, 1, 2}) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : Beaver4Adv) κ =>
          ProbComp.eval (idealJoint (sharedMulFunctionality 4) {0, 1, 2} (S κ)
            (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7) >>= D κ))
        (fun (D : Beaver4Adv) κ =>
          ((Beaver.beaverMulProtocol 7 4).realJoint (detZeroBeaverTripleWorld 7 4)
            {0, 1, 2} (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7)).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : Beaver4Adv) κ =>
          ProbComp.eval (idealJoint (sharedMulFunctionality 4) {0, 1, 2} (S κ)
            (![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7) >>= D κ))
        (fun (D : Beaver4Adv) κ =>
          ((Beaver.beaverMulProtocol 7 4).realJoint (detZeroBeaverTripleWorld 7 4)
            {0, 1, 2} (![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7)).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) := by
  let D : Beaver4Adv :=
    fun _ => beaverMulOpeningDistinguisher 7 4 {0, 1, 2} ⟨0, by decide⟩ 3 (0, 0)
  refine Game.IndistinguishableWithin.not_of_agreeing_ideal_lt 0 () D trivial ?_ ?_
  · have hres :
        ({0, 1, 2} : Finset (Fin 4)).restrict
            (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7) =
          ({0, 1, 2} : Finset (Fin 4)).restrict
            (![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7) := by
      funext ⟨i, hi⟩
      fin_cases hi <;> rfl
    have hprod :
        (∑ i : Fin 4,
            ((![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7) i).1) *
            (∑ i : Fin 4,
              ((![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7) i).2) =
          (∑ i : Fin 4,
              ((![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7) i).1) *
            (∑ i : Fin 4,
              ((![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7) i).2) := by
      decide
    simp only [idealJoint, sharedMulFunctionality]
    rw [hres, hprod]
  · simp only [D, bind_beaverMulOpeningDistinguisher_detZero]
    norm_num [Game.advantage, Game.succProbability]

/-! ### 4. Replicated3PC over `ZMod (2 ^ 32)`: `2`-of-`3` recovery and zero-mask leakage -/

private noncomputable def rss3NoMaskSetup (R : Type) [Zero R]
    (xy : Replicated3PC.RSS3Share R × Replicated3PC.RSS3Share R) :
    ProbComp (Fin 3 → Replicated3PC.RSS3MulPartyInput R) :=
  pure fun i => ⟨Replicated3PC.partyHold xy.fst i, Replicated3PC.partyHold xy.snd i, 0⟩

private def rss3NextMsgDistinguisher (R : Type) [DecidableEq R] (target : R) :
    ((i : ({0} : Finset (Fin 3))) →
      PartyView (fun _ => Replicated3PC.RSS3MulPartyInput R) (fun _ => Unit)
        (Replicated3PC.rss3MulSchedule R) i) × (Fin 3 → R × R) → ProbComp Bool :=
  fun r => pure (decide ((r.1 ⟨0, Finset.mem_singleton_self 0⟩).received.1 rfl = target))

private theorem bind_rss3NoMaskSetup_nextMsg (R : Type) [CommRing R] [DecidableEq R]
    (x y : Replicated3PC.RSS3Share R) (target : R) :
    ((ProbComp.eval (rss3NoMaskSetup R (x, y))).bind
        ((Replicated3PC.rss3MulProtocol R).realJoint noOracleWorld {0})).bind
        (fun r => ProbComp.eval (rss3NextMsgDistinguisher R target r)) =
      PMF.pure (decide (Replicated3PC.rss3MulLocal x y 0 1 = target)) := by
  simp only [rss3NoMaskSetup, Protocol.realJoint, Replicated3PC.evalWith_rss3MulProtocol,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
    rss3NextMsgDistinguisher, Replicated3PC.rss3MulViewOf, Replicated3PC.rss3MulLocal,
    Replicated3PC.rss3MulLocalOfHold, Pi.zero_apply]
  rfl

private abbrev RSS3TwoAdv :=
  ∀ _ : ℕ, (ZMod (2 ^ 32) × ZMod (2 ^ 32)) × (ZMod (2 ^ 32) × ZMod (2 ^ 32)) → ProbComp Bool

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : RSS3TwoAdv) κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (0 : ZMod (2 ^ 32)))).map
          fun x => (Replicated3PC.partyHold x 0, Replicated3PC.partyHold x 1)).bind
          fun p => ProbComp.eval (D κ p))
      (fun (D : RSS3TwoAdv) κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (1 : ZMod (2 ^ 32)))).map
          fun x => (Replicated3PC.partyHold x 0, Replicated3PC.partyHold x 1)).bind
          fun p => ProbComp.eval (D κ p))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  Replicated3PC.not_rss3Share_indistinguishableWithin_of_two (R := fun _ => ZMod (2 ^ 32))
    (fun _ => 0) (fun _ => 1) (i := 0) (j := 1) (by decide)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) 0 () (by decide) trivial
    (by norm_num)

private abbrev RSS3MulAdv :=
  ∀ _ : ℕ, ((i : ({0} : Finset (Fin 3))) →
    PartyView (fun _ => Replicated3PC.RSS3MulPartyInput (ZMod (2 ^ 32))) (fun _ => Unit)
      (Replicated3PC.rss3MulSchedule (ZMod (2 ^ 32))) i) ×
    (Fin 3 → ZMod (2 ^ 32) × ZMod (2 ^ 32)) → ProbComp Bool

example (S : ∀ _ : ℕ, SetupSimulator (Replicated3PC.rss3MulSchedule (ZMod (2 ^ 32)))
    (fun _ => Replicated3PC.RSS3MulHold (ZMod (2 ^ 32)))
    (fun _ => Replicated3PC.RSS3MulPartyInput (ZMod (2 ^ 32)))
    (fun _ => Unit) (fun _ => ZMod (2 ^ 32) × ZMod (2 ^ 32)) {0}) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : RSS3MulAdv) κ =>
          ProbComp.eval (idealJoint (Replicated3PC.rss3MulFunctionality (ZMod (2 ^ 32)))
            {0} (S κ) (fun i => ⟨Replicated3PC.partyHold ![0, 0, 0] i,
              Replicated3PC.partyHold ![-1, 1, 0] i⟩) >>= D κ))
        (fun (D : RSS3MulAdv) κ =>
          ((ProbComp.eval (rss3NoMaskSetup (ZMod (2 ^ 32))
              (![0, 0, 0], ![-1, 1, 0]))).bind
            ((Replicated3PC.rss3MulProtocol (ZMod (2 ^ 32))).realJoint noOracleWorld {0})).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : RSS3MulAdv) κ =>
          ProbComp.eval (idealJoint (Replicated3PC.rss3MulFunctionality (ZMod (2 ^ 32)))
            {0} (S κ) (fun i => ⟨Replicated3PC.partyHold ![0, 0, 1] i,
              Replicated3PC.partyHold ![-1, 1, 0] i⟩) >>= D κ))
        (fun (D : RSS3MulAdv) κ =>
          ((ProbComp.eval (rss3NoMaskSetup (ZMod (2 ^ 32))
              (![0, 0, 1], ![-1, 1, 0]))).bind
            ((Replicated3PC.rss3MulProtocol (ZMod (2 ^ 32))).realJoint
              noOracleWorld {0})).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) := by
  let D : RSS3MulAdv := fun _ => rss3NextMsgDistinguisher (ZMod (2 ^ 32)) 0
  refine Game.IndistinguishableWithin.not_of_agreeing_ideal_lt 0 () D trivial ?_ ?_
  · have hinp :
        (({0} : Finset (Fin 3)).restrict fun i =>
            ({ xHold := Replicated3PC.partyHold ![0, 0, 0] i,
               yHold := Replicated3PC.partyHold ![-1, 1, 0] i } :
                Replicated3PC.RSS3MulHold (ZMod (2 ^ 32)))) =
          ({0} : Finset (Fin 3)).restrict fun i =>
            ({ xHold := Replicated3PC.partyHold ![0, 0, 1] i,
               yHold := Replicated3PC.partyHold ![-1, 1, 0] i } :
                Replicated3PC.RSS3MulHold (ZMod (2 ^ 32))) := by
      ext ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      simp [Finset.restrict, Replicated3PC.partyHold]
    simp only [idealJoint, Replicated3PC.rss3MulFunctionality]
    have hrec0 :
        Replicated3PC.reconstruct (fun i => (Replicated3PC.partyHold ![0, 0, 0] i).1) *
            Replicated3PC.reconstruct (fun i => (Replicated3PC.partyHold ![-1, 1, 0] i).1) =
          (0 : ZMod (2 ^ 32)) := by
      simp [Replicated3PC.reconstruct, Replicated3PC.partyHold]
    have hrec1 :
        Replicated3PC.reconstruct (fun i => (Replicated3PC.partyHold ![0, 0, 1] i).1) *
            Replicated3PC.reconstruct (fun i => (Replicated3PC.partyHold ![-1, 1, 0] i).1) =
          (0 : ZMod (2 ^ 32)) := by
      simp [Replicated3PC.reconstruct, Replicated3PC.partyHold]
    rw [hrec0, hrec1]
    simp_rw [hinp]
  · simp only [D, bind_rss3NoMaskSetup_nextMsg]
    have hx0 : Replicated3PC.rss3MulLocal ![0, 0, 0] ![-1, 1, 0] 0 1 = (0 : ZMod (2 ^ 32)) := by
      simp [Replicated3PC.rss3MulLocal, Replicated3PC.rss3MulLocalOfHold, Replicated3PC.partyHold]
    have hx1 : Replicated3PC.rss3MulLocal ![0, 0, 1] ![-1, 1, 0] 0 1 = (1 : ZMod (2 ^ 32)) := by
      simp [Replicated3PC.rss3MulLocal, Replicated3PC.rss3MulLocalOfHold, Replicated3PC.partyHold]
    rw [hx0, hx1]
    norm_num [Game.advantage, Game.succProbability]

/-! ### 5. Bar-Ilan–Beaver cost thresholds, `SuccWithin` breaks, and boundary separations -/

section BarIlanBeaver

open Cslib.Crypto.Protocols.MPC.BarIlanBeaver

example :
    let cost : ℕ → ℕ := fun k => k + 1
    OracleComp.IsCostBounded cost (invWorld (ZMod 7) 3 .sampleMask (fun _ => ())) 55 ∧
      OracleComp.IsCostBounded cost (invWorld (ZMod 7) 3 .sharedMul (fun _ => (1, 2))) 49 ∧
      OracleComp.IsCostBounded cost
        (ProbComp.uniform (ZMod 7)ˣ >>= fun r => ProbComp.sampleAdditiveShares 3 (r : ZMod 7))
        55 ∧
      (invWorld (ZMod 7) 3 .sampleMask (fun _ => ())).IsQueryBounded 2 ∧
      ¬ (invWorld (ZMod 7) 3 .sampleMask (fun _ => ())).IsQueryBounded 1 ∧
      (invWorld (ZMod 7) 3 .sharedMul (fun _ => (1, 2))).IsQueryBounded 1 ∧
      ¬ (invWorld (ZMod 7) 3 .sharedMul (fun _ => (1, 2))).IsQueryBounded 0 ∧
      (ProbOracleComp.run ((divProtocol (ZMod 7) 3).run ![(1, 2), (3, 4), (5, 6)])
        fun r => invWorld (ZMod 7) 3 r.1 r.2).IsQueryBounded 4 := by
  intro cost
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by
    rw [ZMod.card_units_eq_totient]
    decide
  refine ⟨?_, ?_, ?_,
    (isQueryBounded_invWorld_iff (ZMod 7) 3 .sampleMask _ 2).mpr (by decide), ?_,
    (isQueryBounded_invWorld_iff (ZMod 7) 3 .sharedMul _ 1).mpr (by decide), ?_,
    isQueryBounded_run_divProtocol_invWorld (ZMod 7) 3 _⟩
  · simpa [cost, hcard, ZMod.card] using
      isCostBounded_invWorld cost (ZMod 7) 3 .sampleMask (fun _ => ())
  · simpa [cost, ZMod.card] using
      isCostBounded_invWorld cost (ZMod 7) 3 .sharedMul (fun _ => (1, 2))
  · exact (ProbComp.isCostBounded_uniform_bind_iff cost (ZMod 7)ˣ
      (fun r => ProbComp.sampleAdditiveShares 3 (r : ZMod 7)) 55).mpr
      ⟨by simp [cost, hcard], fun r =>
        (ProbComp.isCostBounded_sampleAdditiveShares_iff cost 3 (r : ZMod 7) _).mpr
          (by simp [cost, hcard, ZMod.card])⟩
  · rw [isQueryBounded_invWorld_iff]
    decide
  · rw [isQueryBounded_invWorld_iff]
    decide

example :
    let sc : Schedule 2 (invHybridSpec (ZMod 7) 2) :=
      [.oracle .sharedMul (Function.Embedding.refl (Fin 2))]
    let proto : Protocol 2 (invHybridSpec (ZMod 7) 2) sc
        (fun _ => ZMod 7 × ZMod 7) (fun _ => Bool) (fun _ => ZMod 7) :=
      { sampleCoins := fun _ => ProbComp.uniform Bool
        steps := Steps.oracle (m := 2) (spec := invHybridSpec (ZMod 7) 2)
          (op := .sharedMul) (parties := Function.Embedding.refl (Fin 2)) (sc := [])
          (fun _ ((xy_i, _)) => xy_i) (Steps.done fun i (_, recv) => recv i rfl) }
    OracleComp.IsCostBounded (fun _ => 1)
        (Composition.sampleSlotCoins (Function.Embedding.refl (Fin 2))
          (fun _ => ProbComp.uniform Bool) 0) 2 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 1)
        (proto.run fun _ => (0, 0)) 3 := by
  intro sc proto
  refine ⟨?_, ?_⟩
  · simpa only [Nat.mul_one] using Composition.isCostBounded_sampleSlotCoins
      (Function.Embedding.refl (Fin 2)) (fun _ => ProbComp.uniform Bool) (fun _ => 1)
      (fun _ => (ProbComp.isCostBounded_uniform_iff (fun _ => 1) Bool 1).mpr le_rfl) 0
  · exact proto.isCostBounded_run (fun _ => 1)
      (fun _ => (ProbComp.isCostBounded_uniform_iff (fun _ => 1) Bool 1).mpr le_rfl)
      (fun _ => (0, 0)) (fun _ => 1) Schedule.oracleRounds
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl

example :
    let WithinInv : ℕ → ℕ → (∀ _ : ℕ, ProbComp (Fin 3 → ZMod 7)) → Prop :=
      fun n q A => (A n).IsQueryBounded q
    let Azero : ∀ _ : ℕ, ProbComp (Fin 3 → ZMod 7) :=
      fun _ => ProbComp.sampleAdditiveShares 3 (0 : ZMod 7)
    WithinInv 0 1 Azero ∧
      ¬ Game.SuccWithin (invMulCheckErrorGame (fun _ => ZMod 7) (fun _ => 3)) WithinInv
        (fun _ _ => 1 / 2) ∧
    let WithinDiv : ℕ → ℕ → (∀ _ : ℕ, ProbComp (Fin 2 → ZMod 7 × ZMod 7)) → Prop :=
      fun n q A => (A n).IsQueryBounded q
    let Abad : ∀ _ : ℕ, ProbComp (Fin 2 → ZMod 7 × ZMod 7) :=
      fun _ => pure ![(2, 3), (1, 4)]
    WithinDiv 0 0 Abad ∧
      ¬ Game.SuccWithin (divClearDenomErrorGame (fun _ => ZMod 7) (fun _ => 2)) WithinDiv
        (fun _ _ => 1 / 2) := by
  intro WithinInv Azero
  have hqInv : WithinInv 0 1 Azero :=
    (ProbComp.isCostBounded_sampleAdditiveShares_iff (fun _ => 1) 3 (0 : ZMod 7) 1).mpr le_rfl
  have hprobInv :
      Game.succProbability (invMulCheckErrorGame (fun _ => ZMod 7) (fun _ => 3) Azero 0) = 1 :=
    succProbability_invMulCheckErrorGame_eq_one _ _ 0 Azero fun x hx =>
      ProbComp.sum_sampleAdditiveShares (0 : ZMod 7) hx
  refine ⟨hqInv, Game.SuccWithin.not_of_lt 0 1 Azero hqInv ?_, ?_⟩
  · rw [hprobInv]
    norm_num
  intro WithinDiv Abad
  have hqDiv : WithinDiv 0 0 Abad := OracleComp.IsCostBounded.pure _ 0
  have hprobDiv :
      Game.succProbability (divClearDenomErrorGame (fun _ => ZMod 7) (fun _ => 2) Abad 0) = 1 :=
    succProbability_divClearDenomErrorGame_eq_one _ _ 0 Abad fun ab hab => by
      simp only [Abad, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hab
      subst hab
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by decide, by decide⟩
  refine ⟨hqDiv, Game.SuccWithin.not_of_lt 0 0 Abad hqDiv ?_⟩
  rw [hprobDiv]
  norm_num

example :
    let D0 : ∀ _ : ℕ, JointDistinguisher (invSchedule (ZMod 7) 3) (fun _ => ZMod 7)
        (fun _ => Unit) (fun _ => ZMod 7) {0} :=
      fun _ => invZeroOpenDistinguisher (ZMod 7) 3 {0} ⟨0, by simp⟩
    let Within : ℕ → ℕ → (∀ _, JointDistinguisher (invSchedule (ZMod 7) 3) (fun _ => ZMod 7)
        (fun _ => Unit) (fun _ => ZMod 7) {0}) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Within 0 0 D0 ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (invFunctionality (ZMod 7) 3) {0} (invSim (ZMod 7) 3 {0})
          ![1, 2, 4] (D n) n)
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 4] (D n) n)
        Within (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 4] (D n) n)
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 5] (D n) n)
        Within (fun _ _ => 1 / 2) := by
  intro D0 Within
  have hD : ∀ k v, (D0 k v).IsQueryBounded 0 := fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hz : ∑ i : Fin 3, (![1, 2, 4] : Fin 3 → ZMod 7) i = 0 := by decide
  have hnz : ∑ i : Fin 3, (![1, 2, 5] : Fin 3 → ZMod 7) i ≠ 0 := by decide
  refine ⟨hD, Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD ?_,
    Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD ?_⟩
  · rw [advantage_invProtocol_zero_sum_eq_one ⟨0, by simp⟩ ![1, 2, 4] hz]
    norm_num
  · rw [advantage_invReal_zero_vs_nonzero_eq_one ⟨0, by simp⟩ ![1, 2, 4] ![1, 2, 5] hz hnz]
    norm_num

example :
    let D0 : ∀ _ : ℕ, JointDistinguisher (divSchedule (ZMod 7) 2) (fun _ => ZMod 7 × ZMod 7)
        (divCoins 2) (fun _ => ZMod 7) {0} :=
      fun _ => divZeroDenomDistinguisher (ZMod 7) 2 {0} ⟨0, by simp⟩
    let Within : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 7) 2)
        (fun _ => ZMod 7 × ZMod 7) (divCoins 2) (fun _ => ZMod 7) {0}) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Within 0 0 D0 ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 7) 2) {0} (divSim (ZMod 7) 2 {0})
          ![(2, 3), (1, 4)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 7) 2) (invWorld (ZMod 7) 2) {0}
          ![(2, 3), (1, 4)] (D n) n)
        Within (fun _ _ => 1 / 2) := by
  intro D0 Within
  have hD : ∀ k v, (D0 k v).IsQueryBounded 0 := fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hb : ∑ i : Fin 2, ((![(2, 3), (1, 4)] : Fin 2 → ZMod 7 × ZMod 7) i).2 = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  refine ⟨hD, Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD ?_⟩
  rw [advantage_divProtocol_zero_denom_eq_one ⟨0, by simp⟩ ![(2, 3), (1, 4)] hb]
  norm_num

example :
    let D2 : ∀ _ : ℕ, JointDistinguisher (divSchedule (ZMod 2) 2) (fun _ => ZMod 2 × ZMod 2)
        (divCoins 2) (fun _ => ZMod 2) Finset.univ :=
      fun _ => divUnivInvSumDistinguisher (ZMod 2) 2 Finset.univ rfl
    let Within2 : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 2) 2)
        (fun _ => ZMod 2 × ZMod 2) (divCoins 2) (fun _ => ZMod 2) Finset.univ) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Game.advantage
        (jointIdealGame (divFunctionality (ZMod 2) 2) Finset.univ (divSim (ZMod 2) 2 Finset.univ)
          ![(1, 1), (0, 0)] (D2 0) 0)
        (jointRealGame (divProtocol (ZMod 2) 2) (invWorld (ZMod 2) 2) Finset.univ
          ![(1, 1), (0, 0)] (D2 0) 0) = (1 / 2 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 2) 2) Finset.univ
          (divSim (ZMod 2) 2 Finset.univ) ![(1, 1), (0, 0)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 2) 2) (invWorld (ZMod 2) 2) Finset.univ
          ![(1, 1), (0, 0)] (D n) n)
        Within2 (fun _ _ => 1 / 3) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro D2 Within2
  have hD : ∀ k v, (D2 k v).IsQueryBounded 0 := fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hadv :
      Game.advantage
        (jointIdealGame (divFunctionality (ZMod 2) 2) Finset.univ (divSim (ZMod 2) 2 Finset.univ)
          ![(1, 1), (0, 0)] (D2 0) 0)
        (jointRealGame (divProtocol (ZMod 2) 2) (invWorld (ZMod 2) 2) Finset.univ
          ![(1, 1), (0, 0)] (D2 0) 0) = (1 / 2 : ℝ≥0) := by
    rw [advantage_divProtocol_univ_eq (by decide) rfl ![(1, 1), (0, 0)], ZMod.card,
      ← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    push_cast
    norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D2 hD ?_⟩
  rw [hadv]
  norm_num

example :
    let D7 : ∀ _ : ℕ, JointDistinguisher (divSchedule (ZMod 7) 3) (fun _ => ZMod 7 × ZMod 7)
        (divCoins 3) (fun _ => ZMod 7) Finset.univ :=
      fun _ => divUnivInvSumDistinguisher (ZMod 7) 3 Finset.univ rfl
    let Within7 : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 7) 3)
        (fun _ => ZMod 7 × ZMod 7) (divCoins 3) (fun _ => ZMod 7) Finset.univ) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Game.advantage
        (jointIdealGame (divFunctionality (ZMod 7) 3) Finset.univ (divSim (ZMod 7) 3 Finset.univ)
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0)
        (jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) Finset.univ
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0) = (6 / 7 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 7) 3) Finset.univ
          (divSim (ZMod 7) 3 Finset.univ) ![(2, 1), (1, 1), (0, 1)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) Finset.univ
          ![(2, 1), (1, 1), (0, 1)] (D n) n)
        Within7 (fun _ _ => 5 / 6) := by
  intro D7 Within7
  have hD : ∀ k v, (D7 k v).IsQueryBounded 0 := fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hadv :
      Game.advantage
        (jointIdealGame (divFunctionality (ZMod 7) 3) Finset.univ (divSim (ZMod 7) 3 Finset.univ)
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0)
        (jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) Finset.univ
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0) = (6 / 7 : ℝ≥0) := by
    rw [advantage_divProtocol_univ_eq (by decide) rfl ![(2, 1), (1, 1), (0, 1)], ZMod.card,
      ← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    push_cast
    norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D7 hD ?_⟩
  rw [hadv]
  norm_num

end BarIlanBeaver

end CslibFrontierTests.Crypto.MPCArithConcrete
