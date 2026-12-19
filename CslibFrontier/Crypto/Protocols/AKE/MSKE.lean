/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Forge
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDH
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.AKE.MSKE.ForgeHop
import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHPre
import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHCouple
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Fischlin–Günther Multi-Stage Key Exchange (`MSKE`) security proof

Re-exports the multi-stage session/partnering/freshness definitions, forward-secrecy and stage
key-independence theorems, active 2-stage MSKE game, and `twoStageSignedDH` protocol from
`CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs`, the certified EUF-CMA reductions `mskeToEUFCMAA`
and `mskeToEUFCMAB` from `CslibFrontier.Crypto.Protocols.AKE.MSKE.Forge`, and the certified
stage-indexed DDH distinguisher `mskeToDDH` from `CslibFrontier.Crypto.Protocols.AKE.MSKE.DDH`,
and proves the concrete 2-stage MSKE advantage bound `mskeAdvantage_twoStageSignedDH_le` and
asymptotic `MSKESecure` theorem `mskeSecure_twoStageSignedDH` from `F.DDH` and `S.EUFCMA`.

Mathematical background context: M. Fischlin and F. Günther, *Multi-Stage Key Exchange and the Case
of Google's QUIC Protocol*, ACM CCS 2014; compare [BonehShoup2023], §21.9, pp. 885–888.

## Main results

* `Cslib.Crypto.Protocols.AKE.mskeAdvantage_twoStageSignedDH_le`: concrete active 2-stage MSKE
  advantage bound via `mskeToEUFCMAA`, `mskeToEUFCMAB`, and `mskeToDDH` plus `10 / 2 ^ n`.
* `Cslib.Crypto.Protocols.AKE.mskeSecure_twoStageSignedDH`: asymptotic `MSKESecure` of
  `twoStageSignedDH F S` from `F.DDH` and `S.EUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411),
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530), and Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete 2-stage MSKE advantage bound and asymptotic security -/

/-- **Concrete active 2-stage MSKE security bound for `twoStageSignedDH`**: the active MSKE
advantage of any adversary is bounded by the four EUF-CMA success probabilities of
`mskeToEUFCMAA` and `mskeToEUFCMAB` (for `ideal ∈ {false, true}`), plus the sum of the two
stage-indexed DDH advantages of `mskeToDDH`, plus `10 / 2 ^ n` exponent-sampling error. -/
theorem mskeAdvantage_twoStageSignedDH_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ)
    (adversary : MSKEAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    mskeAdvantage (twoStageSignedDH F S) (fun m => ProbComp.eval (setupComp m)) adversary n ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) +
      ∑ stage : Fin 2,
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (mskeToDDH F S stage adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (mskeToDDH F S stage adversary) n) +
      10 / (2 : ℝ≥0) ^ n := by
  let setup : ℕ → PMF F.Desc := fun m => ProbComp.eval (setupComp m)
  -- 1. Hop 1 & Hop 2 (forgery elimination for `ideal = false` and `ideal = true`).
  have hReal0 := mskeGame_eq_simMSKEGame F S setup false adversary n
  have hIdeal0 := mskeGame_eq_simMSKEGame F S setup true adversary n
  simp only [Bool.false_eq_true, ↓reduceIte] at hReal0
  simp only [↓reduceIte] at hIdeal0
  have hHop2AF := advantage_simMSKEGame_forgeA_le F S setupComp sigBound false adversary n hsigBound
  have hHop2BF := advantage_simMSKEGame_forgeB_le F S setupComp sigBound false adversary n hsigBound
  have hHop2AT := advantage_simMSKEGame_forgeA_le F S setupComp sigBound true adversary n hsigBound
  have hHop2BT := advantage_simMSKEGame_forgeB_le F S setupComp sigBound true adversary n hsigBound
  simp only [Bool.false_eq_true, ↓reduceIte] at hHop2AF hHop2BF
  simp only [↓reduceIte] at hHop2AT hHop2BT
  have hHop1F := advantage_simMSKEGame_idealKey_le F S setup false false adversary n
  have hHop1T := advantage_simMSKEGame_idealKey_le F S setup true true adversary n
  -- 2. Hop 3 (per-stage DDH bound on `simMSKEGame ... true true`).
  let gR := simMSKEGame F S setup true true (fun _ => none) adversary n
  let gI := simMSKEGame F S setup true true
    (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n
  let stageGame (ideal : Bool) (stage : Fin 2) : Game :=
    (setup n).bind fun d =>
      (ProbComp.eval (S.keyGen n)).bind fun (pkA, skA) =>
        (ProbComp.eval (S.keyGen n)).bind fun (pkB, skB) =>
          (ProbOracleComp.runWith
            (simMSKEChallenger F S n d pkA skA pkB skB true true
              (if ideal then some ((twoStageSignedDH F S).idealKey d) else none))
            (adversary n []) {}).map fun out =>
              out.1 && out.2.tested && mskeFreshBool out.2 && (out.2.testStage == stage)
  have hPart (ideal : Bool) :
      (Game.succProbability (simMSKEGame F S setup true true
        (fun d => if ideal then some ((twoStageSignedDH F S).idealKey d) else none)
        adversary n) : ℝ) =
        ∑ stage : Fin 2, (Game.succProbability (stageGame ideal stage) : ℝ) := by
    have hENN : simMSKEGame F S setup true true
        (fun d => if ideal then some ((twoStageSignedDH F S).idealKey d) else none)
        adversary n true =
        ∑ stage : Fin 2, stageGame ideal stage true := by
      simp only [simMSKEGame, stageGame, PMF.bind_apply, PMF.map_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_congr fun d => ?_
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine congrArg _ (tsum_congr fun kA => ?_)
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine congrArg _ (tsum_congr fun kB => ?_)
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine congrArg _ (tsum_congr fun ⟨b, s⟩ => ?_)
      cases hb : b && s.tested && mskeFreshBool s with
      | false => simp
      | true =>
        rw [Finset.sum_eq_single s.testStage]
        · simp
        · intro st _ hne
          have hne' : (s.testStage == st) = false := beq_false_of_ne (Ne.symm hne)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hR := congrArg ENNReal.toReal hENN
    rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hR
    simpa only [Game.coe_succProbability] using hR
  have hPerStage (stage : Fin 2) :
      Game.advantage (stageGame false stage) (stageGame true stage) ≤
        Game.advantage
          (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
          (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
        4 / (2 : ℝ≥0) ^ n := by
    have hStageEq (ideal : Bool) :
        stageGame ideal stage = (setup n).bind fun d =>
          (ProbComp.eval (S.keyGen n)).bind fun (pkA, skA) =>
            (ProbComp.eval (S.keyGen n)).bind fun (pkB, skB) =>
              (ProbComp.eval (F.sampleExp n d)).bind fun x =>
                (ProbComp.eval (F.sampleExp n d)).bind fun y =>
                  (ProbOracleComp.runWith
                    (mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
                      (if ideal then some ((twoStageSignedDH F S).idealKey d) else none))
                    (adversary n []) {}).map fun out =>
                      out.1 && out.2.tested && mskeFreshBool out.2 &&
                        (out.2.testStage == stage) := by
      simp only [stageGame]
      refine congrArg (PMF.bind (setup n)) (funext fun d =>
        congrArg (PMF.bind _) (funext fun ⟨pkA, skA⟩ =>
          congrArg (PMF.bind _) (funext fun ⟨pkB, skB⟩ => ?_)))
      rw [← mskePreChallenger_eq_sim F S n d pkA skA pkB skB stage,
        mskePreChallenger_presample_x]
      simp only [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      rw [mskePreChallenger_presample_y, PMF.map_bind]
    have hDiff (ideal : Bool) :
        Game.advantage (stageGame ideal stage)
          (if ideal then F.ddhRandomGame setup (mskeToDDH F S stage adversary) n
           else F.ddhRealGame setup (mskeToDDH F S stage adversary) n) ≤ 2 / (2 : ℝ≥0) ^ n := by
      let body (d : F.Desc) (α β : ZMod (F.order d)) : Game :=
        let g := F.generator d
        if ideal then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            ProbComp.eval (mskeToDDH F S stage adversary n d (α • g) (β • g) (γ • g))
        else
          ProbComp.eval (mskeToDDH F S stage adversary n d (α • g) (β • g) ((α * β) • g))
      have hStageBody : stageGame ideal stage = (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun x =>
            (ProbComp.eval (F.sampleExp n d)).bind fun y =>
              body d (x : ZMod (F.order d)) (y : ZMod (F.order d)) := by
        rw [hStageEq ideal]
        refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
        have hSwap (f : List Bool × List Bool → List Bool × List Bool → ℕ → ℕ → Game) :
            ((ProbComp.eval (S.keyGen n)).bind fun kA =>
              (ProbComp.eval (S.keyGen n)).bind fun kB =>
                (ProbComp.eval (F.sampleExp n d)).bind fun x =>
                  (ProbComp.eval (F.sampleExp n d)).bind fun y => f kA kB x y) =
            ((ProbComp.eval (F.sampleExp n d)).bind fun x =>
              (ProbComp.eval (F.sampleExp n d)).bind fun y =>
                (ProbComp.eval (S.keyGen n)).bind fun kA =>
                  (ProbComp.eval (S.keyGen n)).bind fun kB => f kA kB x y) := by
          trans ((ProbComp.eval (S.keyGen n)).bind fun kA =>
            (ProbComp.eval (F.sampleExp n d)).bind fun x =>
              (ProbComp.eval (S.keyGen n)).bind fun kB =>
                (ProbComp.eval (F.sampleExp n d)).bind fun y => f kA kB x y)
          · exact congrArg _ (funext fun kA => PMF.bind_comm _ _ _)
          trans ((ProbComp.eval (F.sampleExp n d)).bind fun x =>
            (ProbComp.eval (S.keyGen n)).bind fun kA =>
              (ProbComp.eval (S.keyGen n)).bind fun kB =>
                (ProbComp.eval (F.sampleExp n d)).bind fun y => f kA kB x y)
          · exact PMF.bind_comm _ _ _
          refine congrArg _ (funext fun x => ?_)
          trans ((ProbComp.eval (S.keyGen n)).bind fun kA =>
            (ProbComp.eval (F.sampleExp n d)).bind fun y =>
              (ProbComp.eval (S.keyGen n)).bind fun kB => f kA kB x y)
          · exact congrArg _ (funext fun kA => PMF.bind_comm _ _ _)
          exact PMF.bind_comm _ _ _
        rw [hSwap]
        refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y => ?_))
        cases ideal with
        | false =>
          simp only [body, Bool.false_eq_true, ↓reduceIte, mskeToDDH, ProbComp.eval_bind,
            ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith]
          refine congrArg (PMF.bind _) (funext fun ⟨pkA, skA⟩ =>
            congrArg (PMF.bind _) (funext fun ⟨pkB, skB⟩ => ?_))
          simpa only [Bool.false_eq_true, ↓reduceIte, PMF.map, Function.comp_def] using
            mskePreChallenger_couple_ddh F S n d pkA skA pkB skB stage x y 0 false (adversary n [])
        | true =>
          simp only [body, ↓reduceIte, mskeToDDH, ProbComp.eval_bind, ProbComp.eval_pure,
            ProbOracleComp.eval_run_interpret_eq_runWith]
          have hPreK (pkA skA pkB skB : List Bool) :
              (ProbOracleComp.runWith
                (mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
                  (some ((twoStageSignedDH F S).idealKey d))) (adversary n []) {}).map
                (fun out => out.1 && out.2.tested && mskeFreshBool out.2 &&
                  (out.2.testStage == stage)) =
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                (ProbOracleComp.runWith (fun q ds => ProbComp.eval (mskeDDHHandler F S
                  ⟨n, d, stage, pkA, skA, pkB, skB,
                    F.encode d ((x : ZMod (F.order d)) • F.generator d),
                    F.encode d ((y : ZMod (F.order d)) • F.generator d),
                    F.encode d (γ • F.generator d)⟩ q ds)) (adversary n []) {}).map
                  (fun out => out.1 && !out.2.aborted && out.2.st.tested &&
                    mskeFreshBool out.2.st && (out.2.st.testStage == stage)) := by
            rw [show (twoStageSignedDH F S).idealKey d =
              (PMF.uniformOfFintype (ZMod (F.order d))).map
                (fun γ => F.encode d (γ • F.generator d)) from rfl,
              mskePreChallenger_presample_k, PMF.map_bind]
            refine congrArg (PMF.bind _) (funext fun γ => ?_)
            simpa only [↓reduceIte] using
              mskePreChallenger_couple_ddh F S n d pkA skA pkB skB stage x y γ true
                (adversary n [])
          simp_rw [hPreK]
          trans ((ProbComp.eval (S.keyGen n)).bind fun kA =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
              (ProbComp.eval (S.keyGen n)).bind fun kB =>
                (ProbOracleComp.runWith (fun q ds => ProbComp.eval (mskeDDHHandler F S
                  ⟨n, d, stage, kA.1, kA.2, kB.1, kB.2,
                    F.encode d ((x : ZMod (F.order d)) • F.generator d),
                    F.encode d ((y : ZMod (F.order d)) • F.generator d),
                    F.encode d (γ • F.generator d)⟩ q ds)) (adversary n []) {}).map
                  (fun out => out.1 && !out.2.aborted && out.2.st.tested &&
                    mskeFreshBool out.2.st && (out.2.st.testStage == stage)))
          · exact congrArg _ (funext fun kA => PMF.bind_comm _ _ _)
          rw [PMF.bind_comm]
          rfl
      have hDDHBody : (if ideal then F.ddhRandomGame setup (mskeToDDH F S stage adversary) n
          else F.ddhRealGame setup (mskeToDDH F S stage adversary) n) =
          (setup n).bind fun d =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => body d α β := by
        cases ideal <;>
          simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame,
            PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, eval_ddhRealExperiment,
            eval_ddhRandomExperiment, body]
      rw [hStageBody, hDDHBody]
      refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
      simpa only [Game.advantage_comm] using
        F.advantage_bind_sampleExp_pair_le n d (body d)
    have hF := hDiff false
    have hT := hDiff true
    simp only [Bool.false_eq_true, ↓reduceIte] at hF
    simp only [↓reduceIte] at hT
    have hTri : Game.advantage (stageGame false stage) (stageGame true stage) ≤
        Game.advantage (stageGame false stage)
          (F.ddhRealGame setup (mskeToDDH F S stage adversary) n) +
        (Game.advantage (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
          (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
         Game.advantage (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n)
          (stageGame true stage)) :=
      (Game.advantage_triangle _ _ _).trans
        (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    rw [Game.advantage_comm (F.ddhRandomGame _ _ _)] at hTri
    calc Game.advantage (stageGame false stage) (stageGame true stage)
        ≤ _ := hTri
      _ ≤ 2 / (2 : ℝ≥0) ^ n +
          (Game.advantage (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
            (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
           2 / (2 : ℝ≥0) ^ n) := add_le_add hF (add_le_add le_rfl hT)
      _ = Game.advantage (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
            (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
          4 / (2 : ℝ≥0) ^ n := by ring
  have hHop3 : Game.advantage gR gI ≤
      ∑ stage : Fin 2,
        Game.advantage (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
          (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
      8 / (2 : ℝ≥0) ^ n := by
    have hReal : (Game.advantage gR gI : ℝ) ≤
        ∑ stage : Fin 2, (Game.advantage (stageGame false stage) (stageGame true stage) : ℝ) := by
      rw [Game.coe_advantage]
      have hR := hPart false; have hI := hPart true
      simp only [Bool.false_eq_true, ↓reduceIte] at hR
      simp only [↓reduceIte] at hI
      rw [hR, hI, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sl _ => ?_)
      rw [Game.coe_advantage]
    have hNN : Game.advantage gR gI ≤
        ∑ stage : Fin 2, Game.advantage (stageGame false stage) (stageGame true stage) := by
      exact_mod_cast hReal
    calc Game.advantage gR gI
        ≤ ∑ stage : Fin 2, Game.advantage (stageGame false stage) (stageGame true stage) := hNN
      _ ≤ ∑ stage : Fin 2,
            (Game.advantage (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
              (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
             4 / (2 : ℝ≥0) ^ n) := Finset.sum_le_sum fun st _ => hPerStage st
      _ = ∑ stage : Fin 2,
            Game.advantage (F.ddhRealGame setup (mskeToDDH F S stage adversary) n)
              (F.ddhRandomGame setup (mskeToDDH F S stage adversary) n) +
          8 / (2 : ℝ≥0) ^ n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  -- 3. Combine all hops via triangle inequality.
  unfold mskeAdvantage mskeRealGame mskeIdealGame
  rw [hReal0, hIdeal0]
  have h12 : Game.advantage
      (simMSKEGame F S setup false false (fun _ => none) adversary n) gR ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound false adversary) n)) :=
    (Game.advantage_triangle _ _ _).trans (add_le_add hHop2AF hHop2BF)
  have h34 : Game.advantage gI
      (simMSKEGame F S setup false false
        (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) +
      2 / (2 : ℝ≥0) ^ n := by
    let gTTs := simMSKEGame F S setup true true (fun d => some (mskeSampleExpKeyLaw F n d))
      adversary n
    let gTFs := simMSKEGame F S setup true false (fun d => some (mskeSampleExpKeyLaw F n d))
      adversary n
    let gFFs := simMSKEGame F S setup false false (fun d => some (mskeSampleExpKeyLaw F n d))
      adversary n
    let gFFi := simMSKEGame F S setup false false
      (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n
    have hT1 := Game.advantage_triangle gI gTTs gFFi
    have hT2 := Game.advantage_triangle gTTs gTFs gFFi
    have hT3 := Game.advantage_triangle gTFs gFFs gFFi
    have h2BT' : Game.advantage gTTs gTFs ≤ Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) := by
      rw [Game.advantage_comm]; exact hHop2BT
    have h2AT' : Game.advantage gTFs gFFs ≤ Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) := by
      rw [Game.advantage_comm]; exact hHop2AT
    have h1F' : Game.advantage gFFs gFFi ≤ 1 / (2 : ℝ≥0) ^ n := by
      rw [Game.advantage_comm]; exact hHop1F
    have hComb : Game.advantage gI gFFi ≤
        1 / (2 : ℝ≥0) ^ n +
        (Game.succProbability (ProbComp.eval (S.eufCmaGame
          (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) +
         (Game.succProbability (ProbComp.eval (S.eufCmaGame
          (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) +
          1 / (2 : ℝ≥0) ^ n)) :=
      hT1.trans (add_le_add hHop1T (hT2.trans (add_le_add h2BT'
        (hT3.trans (add_le_add h2AT' h1F')))))
    calc Game.advantage gI gFFi ≤ _ := hComb
      _ = _ := by ring
  have hAll := (Game.advantage_triangle _ gR _).trans
    (add_le_add h12 ((Game.advantage_triangle gR gI _).trans (add_le_add hHop3 h34)))
  calc _ ≤ _ := hAll
    _ = _ := by ring

/-- **Asymptotic active 2-stage MSKE security of `twoStageSignedDH`**: if `setupComp` is PPT,
`F` satisfies `DDH` under `setupComp`, and `S` is `EUFCMA`-secure, then `twoStageSignedDH F S` is
`MSKESecure` under `setupComp` (with post-acceptance long-term forward secrecy and cross-stage key
independence). -/
theorem mskeSecure_twoStageSignedDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hddh : F.DDH (fun m => ProbComp.eval (setupComp m)))
    (heuf : S.EUFCMA) :
    MSKESecure (twoStageSignedDH F S) (fun m => ProbComp.eval (setupComp m)) := by
  intro adversary hadv
  obtain ⟨sigBound, hsigBoundPPT, hsigBoundLen⟩ := S.toSignatureScheme.exists_sign_length_bound
  have hEufAF : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (mskeToEUFCMAA F S setupComp sigBound false adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      heuf _ (isOraclePPT_mskeToEUFCMAA F S setupComp sigBound false adversary
        hsetup hsigBoundPPT hadv)
  have hEufBF : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (mskeToEUFCMAB F S setupComp sigBound false adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      heuf _ (isOraclePPT_mskeToEUFCMAB F S setupComp sigBound false adversary
        hsetup hsigBoundPPT hadv)
  have hEufAT : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      heuf _ (isOraclePPT_mskeToEUFCMAA F S setupComp sigBound true adversary
        hsetup hsigBoundPPT hadv)
  have hEufBT : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      heuf _ (isOraclePPT_mskeToEUFCMAB F S setupComp sigBound true adversary
        hsetup hsigBoundPPT hadv)
  have hDDH (stage : Fin 2) : Negligible fun n =>
      Game.advantage
        (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S stage adversary) n)
        (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
          (mskeToDDH F S stage adversary) n) :=
    hddh _ (isPPT_mskeToDDH F S stage adversary hadv)
  have hSum : Negligible fun n =>
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) +
      (∑ stage : Fin 2,
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S stage adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (mskeToDDH F S stage adversary) n)) +
      10 / (2 : ℝ≥0) ^ n := by
    have h2 : Negligible fun n =>
        ∑ stage : Fin 2,
          Game.advantage
            (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S stage adversary) n)
            (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
              (mskeToDDH F S stage adversary) n) := by
      have hEq : (fun n => ∑ stage : Fin 2,
          Game.advantage
            (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S stage adversary) n)
            (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
              (mskeToDDH F S stage adversary) n)) =
          fun n =>
            Game.advantage
              (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S 0 adversary) n)
              (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
                (mskeToDDH F S 0 adversary) n) +
            Game.advantage
              (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S 1 adversary) n)
              (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
                (mskeToDDH F S 1 adversary) n) := by
        funext n; simp [Fin.sum_univ_two]
      rw [hEq]
      exact (hDDH 0).add (hDDH 1)
    have hErr : Negligible fun n => (10 : ℝ≥0) / 2 ^ n := by
      have hEq : (fun n => (10 : ℝ≥0) / 2 ^ n) = fun n => (10 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) := by
        funext n; rw [mul_one_div]
      rw [hEq]
      negligible
    exact ((((hEufAF.add hEufBF).add hEufAT).add hEufBT).add h2).add hErr
  exact negligible_of_le hSum fun n =>
    mskeAdvantage_twoStageSignedDH_le F S setupComp sigBound adversary n fun keys hkeys msg sig
      hsig => hsigBoundLen n keys hkeys msg sig hsig

end Cslib.Crypto.Protocols.AKE
