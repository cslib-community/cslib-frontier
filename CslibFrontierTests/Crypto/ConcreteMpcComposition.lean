/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security tests for `Cslib.Crypto.Protocols.MPC.Composition.Concrete`

Exercises every composition transfer helper, the `replacementCost`-based `oracleRounds * εSub`
bound, the `L = 1` (`1 / 2 + 1 / 2 = 1`) and `L = 3` (`1 / 8 + 7 * 1 / 8 = 1`) tightness
instantiations, and the `L = 0` empty-schedule boundary check, with zero `False` or refutable
premises.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteMpcComposition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 1. Concrete instantiations of all four `MPC.Composition.Concrete` transfers -/

/-- Coalition-generic version of `tightOuterSim` for `tightOuter 2` across all four transfers. -/
@[expose] noncomputable def tightOuterSim2 (J : Finset (Fin 1)) :
    CoalitionSimulator (tightSchedule (2 ^ 2 - 1)) (fun _ => Unit) (fun _ => ℕ)
      (fun _ => Bool) J :=
  fun _ _ => do
    let c ← ProbComp.sampleBinaryNat 2
    return fun i => ⟨(), c, tightFalseReceived (2 ^ 2 - 1) i.val⟩

/-- Zero-loss perfect-subprotocol composition check on `tightOuter 2` (`0` oracle leaks when
replacing every oracle call by the dummy ideal subprotocol itself). -/
theorem tightOuter2_perfectSub_transfer {OuterResource TargetResource : Type*}
    {W₁ : (n : ℕ) → MultiOracleWorld tightSpec}
    {Sub : (n : ℕ) → (op : Unit) →
      Protocol 1 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool)}
    {S₂ : (n : ℕ) → (op : Unit) → (J : Finset (Fin 1)) →
      CoalitionSimulator ([] : Schedule 1 noOracleSpec) (fun _ => Bool) (fun _ => Unit)
        (fun _ => Bool) J}
    (hSub : ∀ n op, PerfectSemiHonestPrivate (Sub n op) noOracleWorld (W₁ n op) (S₂ n op))
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit) (fun _ => ℕ) (tightSchedule (2 ^ 2 - 1)) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ) (tightSchedule (2 ^ 2 - 1)))
        (Schedule.compose (fun _ => []) (tightSchedule (2 ^ 2 - 1))) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
        (fun _ _ => ()))
      (composeOuterRealGame (fun _ => tightOuter 2) W₁ (fun _ => {0}) (fun _ _ => ()))
      OuterWithin εOuter)
    (mapRes : ℕ → TargetResource → OuterResource)
    (hwithin : ∀ n r D, TargetWithin n r D → OuterWithin n (mapRes n r) fun k =>
      composeDistinguisher (tightOuter 2) (S₂ k) {0} (fun _ => ()) (D k)) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim2) S₂ (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) (fun _ => noOracleWorld) Sub (fun _ => {0})
        (fun _ _ => ()))
      TargetWithin (fun n r => εOuter n (mapRes n r)) :=
  compose_indistinguishableWithin_of_perfectSub (fun _ => tightOuter 2) W₁
    (fun _ => noOracleWorld) (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
    Sub S₂ hSub (fun _ _ => ()) OuterWithin TargetWithin εOuter hOuter mapRes hwithin

/-- Uniform `replacementCost` composition check (`3 * εSub` across `tightSchedule 3`). -/
theorem tightOuter2_outer_and_sub_transfer {OuterResource TargetResource : Type*}
    {W₂ : (n : ℕ) → MultiOracleWorld noOracleSpec}
    {Sub : (n : ℕ) → (op : Unit) →
      Protocol 1 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool)}
    {S₂ : (n : ℕ) → (op : Unit) → (J : Finset (Fin 1)) →
      CoalitionSimulator ([] : Schedule 1 noOracleSpec) (fun _ => Bool) (fun _ => Unit)
        (fun _ => Bool) J}
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit) (fun _ => ℕ) (tightSchedule 3) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ) (tightSchedule 3))
        (Schedule.compose (fun _ => []) (tightSchedule 3)) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0) (εSub : ℕ → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
        (fun _ _ => ()))
      (composeOuterRealGame (fun _ => tightOuter 2) (fun _ => tightWorld) (fun _ => {0})
        (fun _ _ => ()))
      OuterWithin εOuter)
    (hSub : ∀ n op J q d,
      semiHonestAdvantage (Sub n op) (W₂ n) (tightWorld op) J (S₂ n op J) q d ≤ εSub n)
    (mapRes : ℕ → TargetResource → OuterResource)
    (hwithin : ∀ n r D, TargetWithin n r D → OuterWithin n (mapRes n r) fun k =>
      composeDistinguisher (tightOuter 2) (S₂ k) {0} (fun _ => ()) (D k)) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim2) S₂ (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) W₂ Sub (fun _ => {0}) (fun _ _ => ()))
      TargetWithin (fun n r => εOuter n (mapRes n r) + (3 : ℝ≥0) * εSub n) :=
  compose_indistinguishableWithin_of_outer_and_sub_le (fun _ => tightOuter 2)
    (fun _ => tightWorld) W₂ (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
    Sub S₂ (fun _ _ => ()) OuterWithin TargetWithin εOuter εSub hOuter hSub mapRes hwithin

/-- Per-round hybrid-sum check on `tightOuter 2` (`∑ j ∈ Finset.range 3, εRound`). -/
theorem tightOuter2_roundGame_sum_transfer {OuterResource RoundResource TargetResource : Type*}
    {W₂ : (n : ℕ) → MultiOracleWorld noOracleSpec}
    {Sub : (n : ℕ) → (op : Unit) →
      Protocol 1 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool)}
    {S₂ : (n : ℕ) → (op : Unit) → (J : Finset (Fin 1)) →
      CoalitionSimulator ([] : Schedule 1 noOracleSpec) (fun _ => Bool) (fun _ => Unit)
        (fun _ => Bool) J}
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit) (fun _ => ℕ) (tightSchedule 3) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (RoundWithin : ℕ → RoundResource →
      ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (fun _ => []) (fun _ _ => Unit))) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ) (tightSchedule 3))
        (Schedule.compose (fun _ => []) (tightSchedule 3)) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0) (εRound : ℕ → RoundResource → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
        (fun _ _ => ()))
      (composeOuterRealGame (fun _ => tightOuter 2) (fun _ => tightWorld) (fun _ => {0})
        (fun _ _ => ()))
      OuterWithin εOuter)
    (hRound : Game.IndistinguishableWithin (composeRoundIdealGame (fun _ => tightWorld) S₂)
      (composeRoundRealGame W₂ Sub) RoundWithin εRound)
    (mapOuter : ℕ → TargetResource → OuterResource)
    (mapRound : ℕ → TargetResource → ℕ → RoundResource)
    (hwithinOuter : ∀ n r D, TargetWithin n r D → OuterWithin n (mapOuter n r) fun k =>
      composeDistinguisher (tightOuter 2) (S₂ k) {0} (fun _ => ()) (D k))
    (hwithinRound : ∀ n r D, TargetWithin n r D → ∀ j ∈ Finset.range 3,
      RoundWithin n (mapRound n r j) fun k =>
        composeRoundEnv (tightOuter 2) tightWorld (W₂ k) (Sub k) (S₂ k) {0} (fun _ => ())
          (D k) j) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim2) S₂ (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) W₂ Sub (fun _ => {0}) (fun _ _ => ()))
      TargetWithin (fun n r => εOuter n (mapOuter n r) +
        ∑ j ∈ Finset.range 3, εRound n (mapRound n r j)) :=
  compose_indistinguishableWithin_of_roundGame_sum_le (fun _ => tightOuter 2)
    (fun _ => tightWorld) W₂ (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
    Sub S₂ (fun _ _ => ()) OuterWithin RoundWithin TargetWithin εOuter εRound hOuter hRound
    mapOuter mapRound hwithinOuter hwithinRound

/-- Uniform coin-sampled hop transfer check on `tightOuter 2` with `L = 2` (`3 ≤ 2 ^ 2`). -/
theorem tightOuter2_uniformHop_transfer {OuterResource HopResource TargetResource : Type*}
    {W₂ : (n : ℕ) → MultiOracleWorld noOracleSpec}
    {Sub : (n : ℕ) → (op : Unit) →
      Protocol 1 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool)}
    {S₂ : (n : ℕ) → (op : Unit) → (J : Finset (Fin 1)) →
      CoalitionSimulator ([] : Schedule 1 noOracleSpec) (fun _ => Bool) (fun _ => Unit)
        (fun _ => Bool) J}
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit) (fun _ => ℕ) (tightSchedule 3) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (HopWithin : ℕ → HopResource →
      ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (fun _ => []) (fun _ _ => Unit))) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ) (tightSchedule 3))
        (Schedule.compose (fun _ => []) (tightSchedule 3)) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0) (εHop : ℕ → HopResource → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
        (fun _ _ => ()))
      (composeOuterRealGame (fun _ => tightOuter 2) (fun _ => tightWorld) (fun _ => {0})
        (fun _ _ => ()))
      OuterWithin εOuter)
    (hHop : Game.IndistinguishableWithin (composeRoundIdealGame (fun _ => tightWorld) S₂)
      (composeRoundRealGame W₂ Sub) HopWithin εHop)
    (mapOuter : ℕ → TargetResource → OuterResource) (mapHop : ℕ → TargetResource → HopResource)
    (hwithinOuter : ∀ n r D, TargetWithin n r D → OuterWithin n (mapOuter n r) fun k =>
      composeDistinguisher (tightOuter 2) (S₂ k) {0} (fun _ => ()) (D k))
    (hwithinHop : ∀ n r D, TargetWithin n r D → HopWithin n (mapHop n r) fun k =>
      composeUniformHopEnv (tightOuter 2) tightWorld (W₂ k) (Sub k) (S₂ k) {0} (fun _ => ())
        (D k) 2) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim2) S₂ (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) W₂ Sub (fun _ => {0}) (fun _ _ => ()))
      TargetWithin (fun n r => εOuter n (mapOuter n r) + (2 : ℝ≥0) ^ 2 * εHop n (mapHop n r)) :=
  compose_indistinguishableWithin_of_uniformHop_le (fun _ => tightOuter 2)
    (fun _ => tightWorld) W₂ (fun _ => tightOuterFunc) (fun _ => {0}) (fun _ => tightOuterSim2)
    Sub S₂ (fun _ _ => ()) (fun _ => 2) (fun _ => by decide) OuterWithin HopWithin TargetWithin
    εOuter εHop hOuter hHop mapOuter mapHop hwithinOuter hwithinHop

/-! ### 2. Concrete `L = 1` and `L = 3` tightness checks plus `L = 0` boundary check -/

/-- `L = 1` tightness check: outer advantage `1 / 2` plus `1` round hybrid `1 / 2` equals `1`. -/
theorem tightCompose_L1_check :
    semiHonestAdvantage (tightOuter 1) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 1) (fun _ => ())
        (composeDistinguisher (tightOuter 1) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) = (1 / 2 : ℝ≥0) ∧
      semiHonestAdvantage ((tightOuter 1).compose fun _ => tightSub) noOracleWorld tightOuterFunc
        ({0} : Finset (Fin 1))
        (composeSim (tightOuter 1) (tightOuterSim 1) fun _ => tightSubSim)
        (fun _ => ()) tightDist =
      semiHonestAdvantage (tightOuter 1) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 1) (fun _ => ())
        (composeDistinguisher (tightOuter 1) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) +
      ∑ j ∈ Finset.range 1, Game.advantage
        ((composeRoundEnv (tightOuter 1) tightWorld noOracleWorld (fun _ => tightSub)
            (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
          (roundGame fun _ J q =>
            ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)))
        ((composeRoundEnv (tightOuter 1) tightWorld noOracleWorld (fun _ => tightSub)
            (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
          (roundGame fun _ J q => tightSub.realJoint noOracleWorld J q)) := by
  refine ⟨?_, (tightCompose_equality 1 (le_refl 1)).symm⟩
  rw [semiHonestAdvantage_tightOuter_eq]
  norm_num

/-- `L = 3` tightness check: outer advantage `1 / 8`, each of the `7` round hybrids `1 / 8`,
and total composed advantage `1`. -/
theorem tightCompose_L3_check :
    semiHonestAdvantage (tightOuter 3) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 3) (fun _ => ())
        (composeDistinguisher (tightOuter 3) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) = (1 / 8 : ℝ≥0) ∧
      (∀ j < 7, Game.advantage
        ((composeRoundEnv (tightOuter 3) tightWorld noOracleWorld (fun _ => tightSub)
            (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
          (roundGame fun _ J q =>
            ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)))
        ((composeRoundEnv (tightOuter 3) tightWorld noOracleWorld (fun _ => tightSub)
            (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
          (roundGame fun _ J q => tightSub.realJoint noOracleWorld J q)) = (1 / 8 : ℝ≥0)) ∧
      semiHonestAdvantage ((tightOuter 3).compose fun _ => tightSub) noOracleWorld tightOuterFunc
        ({0} : Finset (Fin 1))
        (composeSim (tightOuter 3) (tightOuterSim 3) fun _ => tightSubSim)
        (fun _ => ()) tightDist = 1 := by
  refine ⟨?_, fun j hj => ?_, semiHonestAdvantage_tightOuter_compose_eq_one 3 (by decide)⟩
  · rw [semiHonestAdvantage_tightOuter_eq]
    norm_num
  · rw [tightRoundGame_advantage_eq 3 j hj]
    norm_num

/-- Degenerate `L = 0` (`2 ^ 0 - 1 = 0` oracle rounds) boundary check: `tightOuter 0` still has
exact outer advantage `1` with zero round hybrids. -/
theorem tightCompose_L0_boundary :
    semiHonestAdvantage (tightOuter 0) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 0) (fun _ => ())
        (composeDistinguisher (tightOuter 0) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) = 1 := by
  rw [semiHonestAdvantage_tightOuter_eq]
  norm_num

end CslibFrontierTests.Crypto.ConcreteMpcComposition
