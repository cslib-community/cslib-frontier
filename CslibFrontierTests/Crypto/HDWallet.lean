/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.HDWallet
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Tests for Additive Hierarchical Deterministic Key Derivation

Executable `decide` checks, negative boundary witnesses (wrong chain code, wrong index, degenerate
`g = 0`, composite `ZMod 6`, unhardened suffix recovery after a mixed prefix, and raw concatenation
vs. `hdPRFInput`), and exact concrete probability evaluations for the hardened ROM games in
`CslibFrontier.Crypto.Protocols.HDWallet`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HDWallet

open Cslib Probability Cslib.Crypto.Protocols.HDWallet

private def sampleTweak (pk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨pk + (cc : ZMod 7) + (i : ZMod 7) + 1, cc + i + 1⟩

private def sampleHardTweak (sk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨sk * 2 + (cc : ZMod 7) + (i : ZMod 7) + 3, cc * 3 + i + 7⟩

private def rootXprv : ExtPrivKey 7 ℕ := ⟨4, 10⟩
private def gen7 : ZMod 7 := 3

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Executable `decide` checks covering unhardened commutation, `List.foldl` path derivation,
parent/root extended-key recovery, and mixed-path derivation. -/
example :
    toExtPubKey gen7 (ckdPriv gen7 sampleTweak rootXprv 2) =
        ckdPub gen7 sampleTweak (toExtPubKey gen7 rootXprv) 2 ∧
      toExtPubKey gen7 (derivePrivPath gen7 sampleTweak rootXprv [0, 3, 5]) =
        derivePubPath gen7 sampleTweak (toExtPubKey gen7 rootXprv) [0, 3, 5] ∧
      recoverParentXprv sampleTweak (toExtPubKey gen7 rootXprv) 2
          (ckdPriv gen7 sampleTweak rootXprv 2).sk = rootXprv ∧
      recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 rootXprv) [0, 3, 5]
          (derivePrivPath gen7 sampleTweak rootXprv [0, 3, 5]).sk = rootXprv ∧
      (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
          [.normal 1, .hardened 2, .normal 4]).chainCode = 50 := by
  simp only [ExtPrivKey.ext_iff, ExtPubKey.ext_iff]
  decide

/-- Negative boundaries: wrong chain code, wrong index, degenerate `g = 0` collision, composite
`ZMod 6` subgroup collapse, and unhardened suffix recovery after a mixed prefix (`midXprv ≠
rootXprv`). -/
example :
    recoverParentXprv sampleTweak ⟨(toExtPubKey gen7 rootXprv).pk, 99⟩ 2
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      recoverParentXprv sampleTweak (toExtPubKey gen7 rootXprv) 3
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      (toExtPubKey (q := 7) (0 : ZMod 7) ⟨1, 10⟩ = toExtPubKey (q := 7) (0 : ZMod 7) ⟨5, 10⟩ ∧
        (⟨1, 10⟩ : ExtPrivKey 7 ℕ) ≠ ⟨5, 10⟩) ∧
      (toExtPubKey (q := 6) (3 : ZMod 6) ⟨1, 5⟩ = toExtPubKey (q := 6) (3 : ZMod 6) ⟨3, 5⟩ ∧
        (⟨1, 5⟩ : ExtPrivKey 6 ℕ) ≠ ⟨3, 5⟩) ∧
      (let midXprv := deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
          [.normal 1, .hardened 2]
        let fullPath := [.normal 1, .hardened 2, .normal 4]
        recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 midXprv) [4]
            (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv fullPath).sk = midXprv ∧
          midXprv ≠ rootXprv) := by
  simp only [ne_eq, ExtPrivKey.ext_iff, ExtPubKey.ext_iff]
  decide

/-- Negative boundary for raw concatenation vs self-delimiting padding: raw concatenation collides
(`[true] ++ [false, true] = [true, false] ++ [true]`), while `hdPRFInput` keeps them distinct. -/
example :
    [true] ++ [false, true] = [true, false] ++ [true] ∧
      hdPRFInput 3 [true] [false, true] ≠ hdPRFInput 3 [true, false] [true] ∧
      (hdPRFInput 3 [true, false] [true]).length = 8 := by
  decide

/-- Exact concrete probability evaluation over `ZMod 7` for `hardenedPredictGame` and
`hardenedPredictHitGame`: a querying adversary achieves `predict = 1` and `hit = 1`. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv1 : ExtPubKey (ZMod 7) Unit → ZMod 7 →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub idx => do
        let out ← ProbOracleComp.query ⟨4, (), idx⟩
        return xpub.pk + out.delta • gen7
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1)) = 1 ∧
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1)) = 1 := by
  classical
  intro xprv7 adv1
  refine ⟨?_, ?_⟩
  · have hev : ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1) = PMF.pure true := by
      simp only [hardenedPredictGame, adv1, xprv7, toExtPubKey, ckdPrivHardened,
        ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        add_smul, decide_true, PMF.bind_const]
    exact Crypto.Game.succProbability_eq_one_iff.mpr hev
  · have hev : ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1) = PMF.pure true := by
      simp only [hardenedPredictHitGame, adv1, xprv7,
        ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        List.nil_append, List.map_cons, List.mem_cons, true_or, decide_true, PMF.bind_const]
    exact Crypto.Game.succProbability_eq_one_iff.mpr hev

/-- Exact concrete probability evaluation over `ZMod 7` for `hardenedSiblingPredictGame` and
`hardenedSiblingPredictHitGame`: a non-querying adversary achieves `hit = 0` and
`predict = 1 / 7`, matching the `hit + 1 / q` bound with equality. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv2 : ExtPubKey (ZMod 7) Unit → ZMod 7 → ZMod 7 → ExtPrivKey 7 Unit →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub _ _ _ => pure xpub.pk
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictHitGame gen7 xprv7 0 1 adv2)) = 0 ∧
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2)) = 1 / 7 := by
  classical
  intro xprv7 adv2
  refine ⟨?_, ?_⟩
  · have hev :
        ProbComp.eval (hardenedSiblingPredictHitGame gen7 xprv7 0 1 adv2) = PMF.pure false := by
      simp only [hardenedSiblingPredictHitGame, adv2, xprv7,
        ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, List.map_nil, List.not_mem_nil, decide_false,
        PMF.bind_const]
    exact Crypto.Game.succProbability_eq_zero_iff.mpr hev
  · have hpred : ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2) =
        (PMF.uniformOfFintype (TweakOut 7 Unit)).bind fun v =>
          PMF.pure (decide (v = ⟨0, ()⟩)) := by
      have hsub : ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2) =
          (PMF.uniformOfFintype (HardQuery 7 Unit (ZMod 7) → TweakOut 7 Unit)).bind fun H =>
            PMF.pure (decide (H ⟨4, (), 1⟩ = ⟨0, ()⟩)) := by
        simp only [hardenedSiblingPredictGame, adv2, xprv7, toExtPubKey, ckdPrivHardened,
          ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
        refine congrArg₂ PMF.bind
          (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
          (funext fun H => ?_)
        congr 1
        refine decide_eq_decide.mpr ?_
        constructor
        · intro h
          have hsc : (4 : ZMod 7) = 4 + (H ⟨4, (), 1⟩).delta :=
            smul_left_injective (ZMod 7) (by decide : gen7 ≠ 0) h
          cases hv : H ⟨4, (), 1⟩ with
          | mk d c =>
            simp only [hv] at hsc
            cases c
            have hd : d = 0 := by
              have := congrArg (fun x => x - 4) hsc
              simpa using this.symm
            simp [hd]
        · intro h
          simp [h]
      rw [hsub]
      have heval := PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit)
        (⟨4, (), 1⟩ : HardQuery 7 Unit (ZMod 7))
      rw [← heval, PMF.bind_map]
      rfl
    have hcard : Fintype.card (TweakOut 7 Unit) = 7 := by
      let e : TweakOut 7 Unit ≃ ZMod 7 :=
        { toFun := fun v => v.delta
          invFun := fun d => ⟨d, ()⟩
          left_inv := fun ⟨_, ()⟩ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, ZMod.card]
    rw [hpred, ← NNReal.coe_inj]
    simp only [Crypto.Game.coe_succProbability, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, hcard]
    simp [one_div]

end CslibFrontierTests.Crypto.HDWallet
