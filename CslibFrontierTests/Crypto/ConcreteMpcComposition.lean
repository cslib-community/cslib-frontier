/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security tests for `Cslib.Crypto.Protocols.MPC.Composition.Concrete`

Exercises zero-assumption concrete instantiations of every composition transfer helper on
`tightOuter 2`, the `replacementCost`-based `oracleRounds * εSub` bound, the `L = 1`
(`1 / 2 + 1 / 2 = 1`) and `L = 3` (`1 / 8 + 7 * 1 / 8 = 1`) tightness instantiations, and the
`L = 0` empty-schedule equality boundary check, with zero `False` or refutable premises and zero
exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcComposition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 1. Discharged concrete instantiations of all four `MPC.Composition.Concrete` transfers -/

private noncomputable def tightDistTargetWithin (k : ℕ) :
    ℕ → Unit → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ) (tightSchedule k))
        (Schedule.compose (fun _ => ([] : Schedule 1 noOracleSpec)) (tightSchedule k)) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop :=
  fun _ _ D => ∀ n, D n = tightDist

private noncomputable def tightDistOuterWithin (L : ℕ)
    (S₂ : (n : ℕ) → (op : Unit) → (J : Finset (Fin 1)) →
      CoalitionSimulator ([] : Schedule 1 noOracleSpec) (fun _ => Bool) (fun _ => Unit)
        (fun _ => Bool) J) :
    ℕ → Unit → ((n : ℕ) → ((i : ({0} : Finset (Fin 1))) →
      PartyView (fun _ => Unit) (fun _ => ℕ) (tightSchedule (2 ^ L - 1)) i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool) → Prop :=
  fun _ _ D => D = fun k =>
    composeDistinguisher (tightOuter L) (S₂ k) {0} (fun _ => ()) tightDist

private theorem tightOuter2_outer_bound :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim 2 {0}) (fun _ _ => ()))
      (composeOuterRealGame (fun _ => tightOuter 2) (fun _ => tightWorld) (fun _ => {0})
        (fun _ _ => ()))
      (tightDistOuterWithin 2 fun _ _ => tightSubSim) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro n _ D hD
  subst hD
  change semiHonestAdvantage (tightOuter 2) tightWorld tightOuterFunc {0} (tightOuterSim 2 {0})
    (fun _ => ()) (composeDistinguisher (tightOuter 2) (fun _ => tightSubSim) {0} (fun _ => ())
      tightDist) ≤ 1 / 4
  rw [semiHonestAdvantage_tightOuter_eq]
  norm_num

/-- Zero-assumption perfect-subprotocol composition check on `tightOuter 2` using a constant-`false`
`1`-party subprotocol. -/
private theorem tightOuter2_perfectSub_transfer :
    let perfectSub :
        Protocol 1 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool) :=
      { sampleCoins := fun _ => pure ()
        steps := Steps.done fun _ _ => false }
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim 2) (fun _ _ => tightSubSim) (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) (fun _ => noOracleWorld) (fun _ _ => perfectSub)
        (fun _ => {0}) (fun _ _ => ()))
      (tightDistTargetWithin 3) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro perfectSub
  have hSub :
      ∀ (_n : ℕ) (_op : Unit),
        PerfectSemiHonestPrivate perfectSub noOracleWorld (tightWorld ()) tightSubSim := by
    intro _ _ I q
    have hideal :
        ProbComp.eval (idealJoint (tightWorld ()) I (tightSubSim I) q) =
          PMF.pure (fun s : I => ⟨q s.val, (), ()⟩, fun _ => false) := by
      simp [idealJoint, tightWorld, tightSubSim, bind_pure_comp]
    have hreal :
        perfectSub.realJoint noOracleWorld I q =
          PMF.pure (fun s : I => ⟨q s.val, (), ()⟩, fun _ => false) := by
      rw [Protocol.realJoint, Protocol.evalWith_eq]
      have hpi :
          ProbComp.eval (OracleComp.pi perfectSub.sampleCoins) = PMF.pure (fun _ => ()) := by
        simp only [perfectSub, OracleComp.pi, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun _ => rfl)
      rw [hpi, PMF.pure_bind,
        show perfectSub.steps = Steps.done fun _ _ => false from rfl,
        Steps.evalWith_done, PMF.map_comp, Function.comp_def]
      change (PMF.pure _).bind (fun _ => PMF.pure _) = _
      rw [PMF.pure_bind]
      rfl
    exact hideal.trans hreal.symm
  exact compose_indistinguishableWithin_of_perfectSub (fun _ => tightOuter 2)
    (fun _ => tightWorld) (fun _ => noOracleWorld) (fun _ => tightOuterFunc) (fun _ => {0})
    (fun _ => tightOuterSim 2) (fun _ _ => perfectSub) (fun _ _ => tightSubSim) hSub
    (fun _ _ => ()) (tightDistOuterWithin 2 fun _ _ => tightSubSim) (tightDistTargetWithin 3)
    (fun _ _ => (1 / 4 : ℝ≥0)) tightOuter2_outer_bound (fun _ r => r) fun _ _ D hD => by
      funext k
      rw [hD k]

/-- Zero-assumption uniform `replacementCost` composition check on `tightOuter 2` (`εOuter = 1 / 4`,
`εSub = 1`, total loss `1 / 4 + 3 * 1`). -/
private theorem tightOuter2_outer_and_sub_transfer :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim 2) (fun _ _ => tightSubSim) (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) (fun _ => noOracleWorld) (fun _ _ => tightSub)
        (fun _ => {0}) (fun _ _ => ()))
      (tightDistTargetWithin 3) (fun _ _ => (1 / 4 : ℝ≥0) + (3 : ℝ≥0) * 1) := by
  have hSub : ∀ (_n : ℕ) (_op : Unit) J q d,
      semiHonestAdvantage tightSub noOracleWorld (tightWorld ()) J (tightSubSim J) q d ≤
        (1 : ℝ≥0) :=
    fun _ _ _ _ _ => Game.advantage_le_one _ _
  exact compose_indistinguishableWithin_of_outer_and_sub_le (fun _ => tightOuter 2)
    (fun _ => tightWorld) (fun _ => noOracleWorld) (fun _ => tightOuterFunc) (fun _ => {0})
    (fun _ => tightOuterSim 2) (fun _ _ => tightSub) (fun _ _ => tightSubSim) (fun _ _ => ())
    (tightDistOuterWithin 2 fun _ _ => tightSubSim) (tightDistTargetWithin 3)
    (fun _ _ => (1 / 4 : ℝ≥0)) (fun _ => 1) tightOuter2_outer_bound hSub (fun _ r => r)
    fun _ _ D hD => by
      funext k
      rw [hD k]

/-- Zero-assumption per-round hybrid-sum check on `tightOuter 2` (`1 / 4 + ∑ j ∈ range 3, 1 / 4`
equals `1`). -/
private theorem tightOuter2_roundGame_sum_transfer :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim 2) (fun _ _ => tightSubSim) (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) (fun _ => noOracleWorld) (fun _ _ => tightSub)
        (fun _ => {0}) (fun _ _ => ()))
      (tightDistTargetWithin 3)
      (fun _ _ => (1 / 4 : ℝ≥0) + ∑ _ ∈ Finset.range 3, (1 / 4 : ℝ≥0)) := by
  let roundWithin :
      ℕ → ℕ → ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (fun _ => []) (fun _ _ => Unit))) → Prop :=
    fun _ j env =>
      j < 3 ∧ env = fun _ => composeRoundEnv (tightOuter 2) tightWorld noOracleWorld
        (fun _ => tightSub) (fun _ => tightSubSim) {0} (fun _ => ()) tightDist j
  have hRound :
      Game.IndistinguishableWithin
        (composeRoundIdealGame (fun _ => tightWorld) (fun _ _ => tightSubSim))
        (composeRoundRealGame (fun _ => noOracleWorld) (fun _ _ => tightSub))
        roundWithin (fun _ _ => (1 / 4 : ℝ≥0)) := by
    intro n j env ⟨hj, henv⟩
    subst henv
    change Game.advantage
      ((composeRoundEnv (tightOuter 2) tightWorld noOracleWorld (fun _ => tightSub)
          (fun _ => tightSubSim) {0} (fun _ => ()) tightDist j).bind
        (roundGame fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)))
      ((composeRoundEnv (tightOuter 2) tightWorld noOracleWorld (fun _ => tightSub)
          (fun _ => tightSubSim) {0} (fun _ => ()) tightDist j).bind
        (roundGame fun _ J q => tightSub.realJoint noOracleWorld J q)) ≤ 1 / 4
    rw [tightRoundGame_advantage_eq 2 j hj]
    norm_num
  exact compose_indistinguishableWithin_of_roundGame_sum_le (fun _ => tightOuter 2)
    (fun _ => tightWorld) (fun _ => noOracleWorld) (fun _ => tightOuterFunc) (fun _ => {0})
    (fun _ => tightOuterSim 2) (fun _ _ => tightSub) (fun _ _ => tightSubSim) (fun _ _ => ())
    (tightDistOuterWithin 2 fun _ _ => tightSubSim) roundWithin (tightDistTargetWithin 3)
    (fun _ _ => (1 / 4 : ℝ≥0)) (fun _ _ => (1 / 4 : ℝ≥0)) tightOuter2_outer_bound hRound
    (fun _ r => r) (fun _ _ j => j)
    (fun _ _ D hD => by funext k; rw [hD k])
    fun _ _ D hD j hj => ⟨Finset.mem_range.mp hj, by funext k; rw [hD k]⟩

/-- Zero-assumption uniform coin-sampled hop transfer check on `tightOuter 2` with `L = 2`
(`εOuter = 1 / 4`, `εHop = 1 / 4`, bound `1 / 4 + 2 ^ 2 * (1 / 4)`). -/
private theorem tightOuter2_uniformHop_transfer :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => tightOuter 2) (fun _ => tightOuterFunc) (fun _ => {0})
        (fun _ => tightOuterSim 2) (fun _ _ => tightSubSim) (fun _ _ => ()))
      (composeRealGame (fun _ => tightOuter 2) (fun _ => noOracleWorld) (fun _ _ => tightSub)
        (fun _ => {0}) (fun _ _ => ()))
      (tightDistTargetWithin 3) (fun _ _ => (1 / 4 : ℝ≥0) + (2 : ℝ≥0) ^ 2 * (1 / 4 : ℝ≥0)) := by
  let hopWithin :
      ℕ → Unit → ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (fun _ => []) (fun _ _ => Unit))) →
        Prop :=
    fun _ _ env =>
      env = fun _ => composeUniformHopEnv (tightOuter 2) tightWorld noOracleWorld
        (fun _ => tightSub) (fun _ => tightSubSim) {0} (fun _ => ()) tightDist 2
  have hHop :
      Game.IndistinguishableWithin
        (composeRoundIdealGame (fun _ => tightWorld) (fun _ _ => tightSubSim))
        (composeRoundRealGame (fun _ => noOracleWorld) (fun _ _ => tightSub))
        hopWithin (fun _ _ => (1 / 4 : ℝ≥0)) := by
    intro n _ env henv
    subst henv
    simp only [composeRoundIdealGame, composeRoundRealGame, composeUniformHopEnv, PMF.bind_bind]
    refine Game.advantage_bind_le_nnreal _ _ _ fun j => ?_
    by_cases hj : j < 3
    · have hadv := tightRoundGame_advantage_eq 2 j hj
      change Game.advantage
        ((composeRoundEnv (tightOuter 2) tightWorld noOracleWorld (fun _ => tightSub)
            (fun _ => tightSubSim) {0} (fun _ => ()) tightDist j).bind
          (roundGame fun _ J q =>
            ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)))
        ((composeRoundEnv (tightOuter 2) tightWorld noOracleWorld (fun _ => tightSub)
            (fun _ => tightSubSim) {0} (fun _ => ()) tightDist j).bind
          (roundGame fun _ J q => tightSub.realJoint noOracleWorld J q)) ≤ 1 / 4
      rw [hadv]
      norm_num
    · have hjge : (tightSchedule 3).oracleRounds ≤ j := by
        have hle : 3 ≤ j := by omega
        simpa [Schedule.oracleRounds] using hle
      rw [composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _ hjge,
        composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _ hjge,
        Game.advantage_self]
      norm_num
  exact compose_indistinguishableWithin_of_uniformHop_le (fun _ => tightOuter 2)
    (fun _ => tightWorld) (fun _ => noOracleWorld) (fun _ => tightOuterFunc) (fun _ => {0})
    (fun _ => tightOuterSim 2) (fun _ _ => tightSub) (fun _ _ => tightSubSim) (fun _ _ => ())
    (fun _ => 2) (fun _ => by decide) (tightDistOuterWithin 2 fun _ _ => tightSubSim) hopWithin
    (tightDistTargetWithin 3) (fun _ _ => (1 / 4 : ℝ≥0)) (fun _ _ => (1 / 4 : ℝ≥0))
    tightOuter2_outer_bound hHop (fun _ r => r) (fun _ r => r)
    (fun _ _ D hD => by funext k; rw [hD k])
    fun _ _ D hD => by funext k; rw [hD k]

/-! ### 2. Concrete `L = 1` and `L = 3` tightness checks plus `L = 0` boundary check -/

/-- `L = 1` tightness check: outer advantage `1 / 2` plus `1` round hybrid `1 / 2` equals `1`. -/
private theorem tightCompose_L1_check :
    semiHonestAdvantage (tightOuter 1) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 1 {0}) (fun _ => ())
        (composeDistinguisher (tightOuter 1) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) = (1 / 2 : ℝ≥0) ∧
      semiHonestAdvantage ((tightOuter 1).compose fun _ => tightSub) noOracleWorld tightOuterFunc
        ({0} : Finset (Fin 1))
        (composeSim (tightOuter 1) (tightOuterSim 1 {0}) fun _ => tightSubSim)
        (fun _ => ()) tightDist =
      semiHonestAdvantage (tightOuter 1) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 1 {0}) (fun _ => ())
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
  refine ⟨?_, (tightCompose_equality 1).symm⟩
  rw [semiHonestAdvantage_tightOuter_eq]
  norm_num

/-- `L = 3` tightness check: outer advantage `1 / 8`, each of the `7` round hybrids `1 / 8`,
and total composed advantage `1`. -/
private theorem tightCompose_L3_check :
    semiHonestAdvantage (tightOuter 3) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 3 {0}) (fun _ => ())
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
        (composeSim (tightOuter 3) (tightOuterSim 3 {0}) fun _ => tightSubSim)
        (fun _ => ()) tightDist = 1 := by
  refine ⟨?_, fun j hj => ?_, semiHonestAdvantage_tightOuter_compose_eq_one 3⟩
  · rw [semiHonestAdvantage_tightOuter_eq]
    norm_num
  · rw [tightRoundGame_advantage_eq 3 j hj]
    norm_num

/-- `L = 0` (`2 ^ 0 - 1 = 0` oracle rounds) boundary check: `tightOuter 0` and its composed
execution both have exact advantage `1`, matching `tightCompose_equality 0`. -/
private theorem tightCompose_L0_boundary :
    semiHonestAdvantage (tightOuter 0) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim 0 {0}) (fun _ => ())
        (composeDistinguisher (tightOuter 0) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) = 1 ∧
      semiHonestAdvantage ((tightOuter 0).compose fun _ => tightSub) noOracleWorld tightOuterFunc
        ({0} : Finset (Fin 1))
        (composeSim (tightOuter 0) (tightOuterSim 0 {0}) fun _ => tightSubSim)
        (fun _ => ()) tightDist = 1 := by
  refine ⟨?_, semiHonestAdvantage_tightOuter_compose_eq_one 0⟩
  rw [semiHonestAdvantage_tightOuter_eq]
  norm_num

end CslibFrontierTests.Crypto.ConcreteMpcComposition
