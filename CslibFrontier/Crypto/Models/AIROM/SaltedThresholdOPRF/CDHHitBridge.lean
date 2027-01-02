/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHAdapter
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHTargetBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.OutSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum

/-!
# Internal Bridge from `saltedThreshOPRFHitExperiment` to `saltedThreshOPRFCDHGame`

Internal proof-scaffolding module (not re-exported by `SaltedThresholdOPRF.lean`):
reduces `saltedThreshOPRFHitExperiment` (for `0 < T` and `xDummy : X`) through `SaltedFDH` and
`CDHTargetBridge.avg_fdhTarget_le_cdhGame` to `saltedThreshOPRFCDHGame`, keeping the internal
`oprfToFdh` adapter private to the bridge so no uncertified reduction appears in a public theorem's
upper bound.

**Scope disclosure:** Internal scaffolding for intermediate conditional CDH/target-hitting
reduction steps (and their conditional `AI-ROM`, pure-ROM, and asymptotic lifts) without an
adversary efficiency class; standalone computational CDH hardness is tracked separately in `#25914`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF
open scoped ENNReal

section HitBridge

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

private noncomputable def fdhRealCont [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (a : Salt) (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem : ℕ) (fdhLog : List X)
    (resp : SaltedFdhQuery X Salt G (OprfFdhSt F Party X G State I J)) :
    ProbOracleComp (fun _ : Salt × X => G) Bool :=
  match resp with
  | .forge m sig => ProbOracleComp.query (a, m) >>= fun y =>
      pure (decide (m ∉ fdhLog ∧ sig.salt = a ∧ blsPerm sk sig.preimage = y))
  | .sign m st' => match rem with
    | 0 => pure false
    | k + 1 => ProbOracleComp.query (a, m) >>= fun y =>
        saltedFdhLoop blsPerm sk a (oprfToFdh params I J hIJ g q H_aux idxOut xDummy B)
          k (m :: fdhLog) (some (st', ⟨a, (blsPerm sk).symm y⟩))

omit [DecidableEq Party] in
private theorem length_extractOutLog_round_le [DecidableEq Salt] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (st : Option (State × (G ⊕ Out)))
    (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
    {resp : SaltedThreshOPRFAction F Party X State I}
    {log1 : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)}
    (h1 : (resp, log1) ∈ (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r sk,
      fun i => Shamir.share params r sk i.val, a, st⟩).runState
      fun d l => pure (combineOracle H_in H_aux d,
        l ++ [(d, combineOracle H_in H_aux d)])).run pre)).support) :
    (extractOutLog a log1).length ≤ (extractOutLog a pre).length + T := by
  classical
  let chal : SaltedThreshOPRFChallenge F Party G Salt Out State params I :=
    { commit := Shamir.Feldman.commit params g r sk
      corruptShares := fun i => Shamir.share params r sk i.val
      salt := a, reply := st }
  have hm : (resp, extractOutLog a log1) ∈
      (ProbComp.eval ((simOprfRo a H_aux (B chal) (extractOutLog a pre)).run
        fun q => pure (H_in q))).support := by
    rw [eval_simOprfRo_eq_runState, PMF.mem_support_map_iff]
    exact ⟨(resp, log1), h1, rfl⟩
  exact length_outLog_simOprfRo_le a H_aux H_in (hB chal) _ _ hm

omit [DecidableEq Party] in
private theorem length_extractOutLog_postLoop_le [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (xStar : X) :
    ∀ (rem : ℕ) (st : Option (State × (G ⊕ Out)))
      (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
      (z : Bool × List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      z ∈ (ProbComp.eval (((saltedThreshOPRFPostLoop params I g sk r a B xStar rem st).runState
        fun d l => pure (combineOracle H_in H_aux d,
          l ++ [(d, combineOracle H_in H_aux d)])).run pre)).support →
      (extractOutLog a z.2).length ≤ (extractOutLog a pre).length + (rem + 1) * T
  | rem, st, pre, z, hz => by
    rw [saltedThreshOPRFPostLoop_eq, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨⟨resp, log1⟩, h1, h2⟩ := hz
    have hlen1 := length_extractOutLog_round_le params I g sk r a H_aux H_in hB st pre h1
    have hpure (v : Bool)
        (h : z ∈ (ProbComp.eval (((pure v : ProbOracleComp _ Bool).runState fun d l =>
          pure (combineOracle H_in H_aux d,
            l ++ [(d, combineOracle H_in H_aux d)])).run log1)).support) :
        (extractOutLog a z.2).length ≤ (extractOutLog a pre).length + (rem + 1) * T := by
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at h
      rw [congrArg Prod.snd h]
      exact hlen1.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left T (Nat.succ_pos rem)) _)
    cases resp with
    | guess b => exact hpure b h2
    | challenge _ _ => exact hpure false h2
    | eval server x blind st' =>
      cases rem with
      | zero => exact hpure false h2
      | succ rem' =>
        by_cases hx : x = xStar
        · exact hpure false (by simpa [hx] using h2)
        · simp only [hx, ↓reduceIte, runState_bind, runState_query, StateT.run] at h2
          have h2' := length_extractOutLog_postLoop_le params I g sk r a H_aux H_in hB xStar
            rem' _ _ z h2
          rw [extractOutLog_append_hashIn] at h2'
          linarith

omit [DecidableEq Party] in
/-- A `rem`-evaluation-query adaptive loop whose adversary makes at most `T` random-oracle queries
per round logs at most `(rem + 2) * T` salt-`a` `.hashOut` queries. -/
public theorem length_extractOutLog_trackLoop_le [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
      (z : (Bool × Option X) × List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      z ∈ (ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false sk r a B rem evalLog
        st).runState fun d l => pure (combineOracle H_in H_aux d,
          l ++ [(d, combineOracle H_in H_aux d)])).run pre)).support →
      (extractOutLog a z.2).length ≤ (extractOutLog a pre).length + (rem + 2) * T
  | rem, evalLog, st, pre, z, hz => by
    rw [saltedThreshOPRFTrackLoop_eq, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨⟨resp, log1⟩, h1, h2⟩ := hz
    have hlen1 := length_extractOutLog_round_le params I g sk r a H_aux H_in hB st pre h1
    have hpure (v : Bool × Option X)
        (h : z ∈ (ProbComp.eval (((pure v : ProbOracleComp _ _).runState fun d l =>
          pure (combineOracle H_in H_aux d,
            l ++ [(d, combineOracle H_in H_aux d)])).run log1)).support) :
        (extractOutLog a z.2).length ≤ (extractOutLog a pre).length + (rem + 2) * T := by
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at h
      rw [congrArg Prod.snd h]
      exact hlen1.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left T (Nat.succ_pos _)) _)
    dsimp only [oprfTrackBody] at h2
    cases resp with
    | guess b => exact hpure (b, none) h2
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · exact hpure (false, none) (by simpa [hm] using h2)
      · simp only [hm, ↓reduceIte, Bool.false_eq_true, runState_bind, runState_sample,
          StateT.run_bind, StateT.run_lift, runState_pure, StateT.run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
          Set.mem_singleton_iff] at h2
        obtain ⟨_, ⟨_, -, rfl⟩, u, hu, hzu⟩ := h2
        have hpost := length_extractOutLog_postLoop_le params I g sk r a H_aux H_in hB xStar
          rem _ log1 u hu
        rw [(Prod.mk.inj hzu).2]
        linarith
    | eval server x blind st' =>
      cases rem with
      | zero => exact hpure (false, none) h2
      | succ rem' =>
        simp only [runState_bind, runState_query, StateT.run] at h2
        have hrec := length_extractOutLog_trackLoop_le params I g sk r a H_aux H_in hB rem'
          (x :: evalLog) _ _ z h2
        rw [extractOutLog_append_hashIn] at hrec
        linarith

private theorem post_term_le_forge [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (sk : Fˣ) (a : Salt) (xStar : X) (hIn : G) {fdhLog : List X} (hx : xStar ∉ fdhLog)
    (outLog' : List (X × G)) (idxOut : ℕ) :
    (PMF.pure (decide (outLog'[idxOut]? = some (xStar, (sk : F) • hIn)))) true ≤
      (PMF.pure (decide (xStar ∉ fdhLog ∧ a = a ∧
        blsPerm sk ((outLog'[idxOut]?.map Prod.snd).getD 0) = hIn))) true := by
  by_cases hhit : outLog'[idxOut]? = some (xStar, (sk : F) • hIn)
  · simp [hhit, hx, (blsPerm_eq_iff sk _ _).mp rfl]
  · simp [hhit]

private theorem eval_fdh_sign_succ [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : params.threshold ≤ J.card) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem' : ℕ) (evalLog fdhLog : List X) (chal : Option X) (outLog : List (X × G))
    (server : {p : Party // p ∉ I}) (x : X) (blind : Fˣ) (st' : State) :
    let σ_J : J → F := fun l => Shamir.share params r (sk : F) l.val
    let partialEval := threshOPRFPartialEval (Shamir.share params r (sk : F) server.val)
      ((blind : F) • H_in (a, x))
    ProbComp.eval ((fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B (rem' + 1) fdhLog
        (.sign x ⟨σ_J, rem', evalLog, chal, outLog, server, x, blind, st'⟩)).run
          fun p => pure (H_in p)) =
      ProbComp.eval (((match chal with
        | none => oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B σ_J ((sk : F) • g) a
            rem' evalLog outLog (some (st', .inl partialEval))
        | some xStar => oprfPostStepToFdh params I J hIJ g H_aux idxOut B σ_J ((sk : F) • g) a
            xStar rem' evalLog outLog (some (st', .inl partialEval))) >>=
        fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem' (x :: fdhLog)).run
          fun p => pure (H_in p)) := by
  intro σ_J partialEval
  simp only [fdhRealCont, run_bind, run_query, pure_bind, blsPerm, Equiv.coe_fn_symm_mk]
  rw [saltedFdhLoop, oprfToFdh]
  dsimp only [partialEval, threshOPRFPartialEval]
  rw [bind_assoc, run_bind, run_query, pure_bind,
    simShareInExp_eq_share_smul params r (sk : F) hJ (H_in (a, x)) server.val,
    ← smul_comm (Shamir.share params r (sk : F) server.val) (blind : F)]
  rw [run_bind]
  cases chal with
  | none =>
    congr 4
    funext resp'
    cases resp' <;> cases rem' <;> rfl
  | some _ =>
    congr 4
    funext resp'
    cases resp' <;> cases rem' <;> rfl

private theorem eval_postLoop_idx_le_fdh [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : params.threshold ≤ J.card) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) (xStar : X) :
    ∀ (rem : ℕ) (evalLog fdhLog : List X) (st : Option (State × (G ⊕ Out)))
      (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      xStar ∉ fdhLog →
      ((ProbComp.eval (((saltedThreshOPRFPostLoop params I g (sk : F) r a B xStar rem st).runState
          fun d l => pure (combineOracle H_in H_aux d,
            l ++ [(d, combineOracle H_in H_aux d)])).run pre)).bind fun z =>
          PMF.pure (decide ((extractOutLog a z.2)[idxOut]? =
            some (xStar, (sk : F) • H_in (a, xStar))))) true ≤
      (ProbComp.eval ((oprfPostStepToFdh params I J hIJ g H_aux idxOut B
          (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a xStar rem evalLog
          (extractOutLog a pre) st >>=
        fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem fdhLog).run
          fun x => pure (H_in x))) true
  | rem, evalLog, fdhLog, st, pre, hx => by
    rw [saltedThreshOPRFPostLoop_eq, oprfPostStepToFdh,
      Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ (sk : F) r,
      bind_assoc, run_bind, runState_bind, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      PMF.bind_bind, eval_simOprfRo_eq_runState a H_aux H_in (B _) pre, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨resp, log1⟩ _ => ?_
    dsimp only [Function.comp_apply]
    have hbase := post_term_le_forge sk a xStar (H_in (a, xStar)) hx (extractOutLog a log1) idxOut
    cases resp with
    | guess _ | challenge _ _ => simpa [fdhRealCont, runState_pure, StateT.run_pure, run_bind,
        run_query, run_pure, ProbComp.eval_pure] using hbase
    | eval server x blind st' =>
      cases rem with
      | zero => simpa [fdhRealCont, runState_pure, StateT.run_pure, run_bind, run_query, run_pure,
          ProbComp.eval_pure] using hbase
      | succ rem' =>
        by_cases hxx : x = xStar
        · simpa [hxx, fdhRealCont, runState_pure, StateT.run_pure, run_bind, run_query, run_pure,
            ProbComp.eval_pure] using hbase
        · simp only [hxx, ↓reduceIte, runState_bind, runState_query, StateT.run_bind, pure_bind]
          rw [eval_fdh_sign_succ params I J hIJ hJ g q H_aux idxOut xDummy sk r a H_in B rem'
            evalLog fdhLog (some xStar) (extractOutLog a log1) server x blind st']
          have hrec := eval_postLoop_idx_le_fdh params I J hIJ hJ g q H_aux idxOut xDummy sk r a
            H_in B xStar rem' evalLog (x :: fdhLog)
            (some (st', .inl (threshOPRFPartialEval (Shamir.share params r (sk : F) server.val)
              ((blind : F) • H_in (a, x)))))
            (log1 ++ [((a, .hashIn x), combineOracle H_in H_aux (a, .hashIn x))])
            (fun h => (List.mem_cons.mp h).elim (fun he => hxx he.symm) hx)
          rw [extractOutLog_append_hashIn] at hrec
          exact (le_of_eq (by simp [StateT.run, combineOracle])).trans hrec

private theorem eval_trackLoop_idx_le_fdh [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : params.threshold ≤ J.card) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      ((ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false (sk : F) r a B rem evalLog
          st).runState fun d l => pure (combineOracle H_in H_aux d,
            l ++ [(d, combineOracle H_in H_aux d)])).run pre)).bind fun ⟨⟨_, chal⟩, log⟩ =>
          match chal with
          | none => PMF.pure false
          | some xStar => PMF.pure (decide ((extractOutLog a log)[idxOut]? =
              some (xStar, (sk : F) • H_in (a, xStar))))) true ≤
      (ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B
          (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a rem evalLog
          (extractOutLog a pre) st >>=
        fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem evalLog).run
          fun x => pure (H_in x))) true
  | rem, evalLog, st, pre => by
    rw [saltedThreshOPRFTrackLoop_eq, oprfPreStepToFdh,
      Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ (sk : F) r,
      bind_assoc, run_bind, runState_bind, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      PMF.bind_bind, eval_simOprfRo_eq_runState a H_aux H_in (B _) pre, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨resp, log1⟩ _ => ?_
    dsimp only [Function.comp_apply, oprfTrackBody]
    cases resp with
    | guess _ => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm, runState_pure, StateT.run_pure, ProbComp.eval_pure]
      · simp only [hm, ↓reduceIte, Bool.false_eq_true, runState_bind, runState_sample,
          StateT.run_bind, StateT.run_lift, runState_pure, StateT.run_pure, bind_assoc, run_bind,
          run_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
        refine Probability.PMF.bind_apply_mono_on_support _ true fun yStar _ => ?_
        simpa only [run_bind, ProbComp.eval_bind] using eval_postLoop_idx_le_fdh params I J hIJ hJ
          g q H_aux idxOut xDummy sk r a H_in B xStar rem evalLog evalLog
          (some (stStar, .inr yStar)) log1 hm
    | eval server x blind st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [runState_bind, runState_query, StateT.run_bind, pure_bind]
        rw [eval_fdh_sign_succ params I J hIJ hJ g q H_aux idxOut xDummy sk r a H_in B rem'
          (x :: evalLog) evalLog none (extractOutLog a log1) server x blind st']
        have hrec := eval_trackLoop_idx_le_fdh params I J hIJ hJ g q H_aux idxOut xDummy sk r a
          H_in B rem' (x :: evalLog)
          (some (st', .inl (threshOPRFPartialEval (Shamir.share params r (sk : F) server.val)
            ((blind : F) • H_in (a, x)))))
          (log1 ++ [((a, .hashIn x), combineOracle H_in H_aux (a, .hashIn x))])
        rw [extractOutLog_append_hashIn] at hrec
        exact (le_of_eq (by simp [StateT.run, combineOracle])).trans hrec

private theorem pmf_bind_apply_le_sum {α ι : Type} [Fintype ι]
    (μ : PMF α) (f : α → Game) (g : ι → α → Game)
    (h : ∀ a, f a true ≤ ∑ i : ι, g i a true) :
    (μ.bind f) true ≤ ∑ i : ι, (μ.bind (g i)) true := by
  simpa [Probability.PMF.bind_apply_of_forall] using
    Probability.PMF.bind_apply_le_add_sum μ f (fun _ => PMF.pure false) g true
      (fun a => by simpa using h a)

omit [AddCommGroup G] in
private theorem hit_le_sum_extractOutLog_idx [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (a : Salt) (log : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
    (xStar : X) (target : G) {N : ℕ} (hlen : (extractOutLog a log).length ≤ N) :
    (PMF.pure (log.any fun entry =>
      decide (entry.1 = (a, OPRFORequest.hashOut xStar target)))) true ≤
    ∑ idxOut : Fin N,
      (PMF.pure (decide ((extractOutLog a log)[idxOut.val]? = some (xStar, target)))) true := by
  by_cases hhit : (log.any fun entry =>
      decide (entry.1 = (a, OPRFORequest.hashOut xStar target))) = true
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
      ((mem_extractOutLog_iff a log xStar target).mpr hhit)
    have h1 : (PMF.pure true) true = (PMF.pure (decide ((extractOutLog a log)[k]? =
        some (xStar, target)))) true := by
      simp [List.getElem?_eq_getElem hk, hget]
    rw [hhit, h1]
    exact Finset.single_le_sum (f := fun idxOut : Fin N =>
        (PMF.pure (decide ((extractOutLog a log)[idxOut.val]? = some (xStar, target)))) true)
      (fun _ _ => zero_le) (Finset.mem_univ (⟨k, lt_of_lt_of_le hk hlen⟩ : Fin N))
  · simp [Bool.eq_false_iff.mpr hhit]

private theorem eval_saltedFdhLoop_init_eq [Fintype F]
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ProbComp.eval ((saltedFdhLoop blsPerm sk a
      (oprfToFdh params I J hIJ g q H_aux idxOut xDummy B) q [] none).run
        fun p => pure (H_in p)) =
      (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
        ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B
          (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a q [] [] none >>=
          fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B q []).run
            fun p => pure (H_in p)) := by
  rw [saltedFdhLoop, oprfToFdh]
  dsimp only
  rw [bind_assoc, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    ← Shamir.uniformOfFintype_map_restrict_share params J hJ.le (sk : F), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_def]
  congr 3
  funext resp'
  cases resp' <;> [cases q <;> rfl; rfl]

omit [DecidableEq Party] in
private theorem bfrom_hit_pmf_eq [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    bfromGame O (saltedThreshOPRFHitExperiment params I g q) B =
      O.toPMF.bind fun H_aux => (restrictHashIn O).toPMF.bind fun H_in =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Salt).bind fun a =>
          (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
            (ProbComp.eval (((simulateState logHandler (saltedThreshOPRFTrackLoop params I g false
              (sk : F) r a B q [] none)).run []).run fun d =>
                pure (combineOracle H_in H_aux d))).bind fun ⟨⟨_, chal⟩, log⟩ =>
                match chal with
                | none => PMF.pure false
                | some xStar => PMF.pure (log.any fun entry =>
                    decide (entry.1 = (a, OPRFORequest.hashOut xStar
                      ((sk : F) • H_in (a, xStar))))) := by
  unfold bfromGame evalAgainstOracle saltedThreshOPRFHitExperiment
  conv_lhs => rw [← toPMF_bind_restrictHashIn_combine O]
  simp only [PMF.bind_bind, PMF.bind_map, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun H_aux => congrArg (PMF.bind _) (funext fun H_in =>
    congrArg (PMF.bind _) (funext fun sk => ?_)))
  rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) (PMF.uniformOfFintype Salt)]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun r =>
    congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, log⟩ => ?_)))
  cases chal with
  | none => simp [run_pure, ProbComp.eval_pure]
  | some xStar => simp [combineOracle, run_query, ProbComp.eval_pure]

private theorem hit_trackLoop_le_sum_fdh [Fintype F]
    [DecidableEq G] [DecidableEq Salt] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {q T : ℕ} (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) (g : G) (xDummy : X)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G)
    (sk : Fˣ) (a : Salt) (r : Shamir.Randomness params)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ((ProbComp.eval (((simulateState logHandler (saltedThreshOPRFTrackLoop params I g false
      (sk : F) r a B q [] none)).run []).run fun d => pure (combineOracle H_in H_aux d))).bind
        fun ⟨⟨_, chal⟩, log⟩ => match chal with
          | none => PMF.pure false
          | some xStar => PMF.pure (log.any fun entry =>
              decide (entry.1 = (a, OPRFORequest.hashOut xStar ((sk : F) • H_in (a, xStar))))))
      true ≤
    ∑ idxOut : Fin ((q + 2) * T),
      (ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut.val xDummy B
        (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a q [] [] none >>=
        fdhRealCont params I J hIJ g q H_aux idxOut.val xDummy sk a B q []).run
          fun p => pure (H_in p))) true := by
  have hlog : (fun q s => ((logHandler q).run s).run fun d => pure (combineOracle H_in H_aux d)) =
      fun d l => pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)]) := by
    funext q s
    change (query q >>= fun r => pure (r, s ++ [(q, r)])).run _ = _
    simp [run_query]
  rw [run_simulateState, hlog, PMF.bind_apply]
  let μ := ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false (sk : F) r a B q []
    none).runState fun d l => pure (combineOracle H_in H_aux d,
      l ++ [(d, combineOracle H_in H_aux d)])).run [])
  let gIdx (idxOut : Fin ((q + 2) * T)) :
      (Bool × Option X) × List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out) → ℝ≥0∞ :=
    fun ⟨⟨_, chal⟩, log⟩ =>
      (match chal with
        | none => PMF.pure false
        | some xStar => PMF.pure (decide ((extractOutLog a log)[idxOut.val]? =
            some (xStar, (sk : F) • H_in (a, xStar))))) true
  refine (tsum_le_tsum (g := fun z => μ z * ∑ idxOut : Fin ((q + 2) * T), gIdx idxOut z)
      fun z => ?_).trans ?_
  · by_cases hz : z ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rcases z with ⟨⟨b, chal⟩, log⟩
      cases chal with
      | none => simp [gIdx]
      | some xStar =>
        have hlen := length_extractOutLog_trackLoop_le params I g (sk : F) r a H_aux H_in hB
          q [] none [] ((b, some xStar), log) hz
        exact hit_le_sum_extractOutLog_idx a log xStar ((sk : F) • H_in (a, xStar))
          (by simpa [extractOutLog] using hlen)
    · have h0 : μ z = 0 := by simpa [PMF.mem_support_iff] using hz
      rw [h0, zero_mul]
      exact zero_le
  · simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    exact Finset.sum_le_sum fun idxOut _ => by
      simpa [μ, gIdx, PMF.bind_apply, extractOutLog] using
        eval_trackLoop_idx_le_fdh params I J hIJ hJ.ge g q H_aux idxOut.val xDummy sk r a H_in
          B q [] none []

/-- For `0 < T` and `xDummy : X`, `Pr[HitExperiment]` of an adaptive adversary making at most `T`
random-oracle queries per round reduces through `SaltedFDH` and `CDHTargetBridge` to
`saltedThreshOPRFCDHGame` without exposing the internal `oprfToFdh` adapter. -/
public theorem bfrom_hit_cdh_pos_le [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q T : ℕ} (hT : 0 < T) (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) (g : G) (hg : Function.Bijective fun k : F => k • g)
    (xDummy : X) (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (((q + 1) * (3 * T) + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
          (((q + 1) * (3 * T) : ℕ) : ℝ) *
            (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O B) : ℝ)) := by
  have hOut_pos : (0 : ℝ) < ((q + 2) * T : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hT)
  let fdhG (idxOut : Fin ((q + 2) * T)) (H_aux) : Game := bfromGame (restrictHashIn O)
    (saltedFdhExp blsPerm q) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)
  have hfdh_unfold (idxOut : Fin ((q + 2) * T)) : fdhG idxOut = fun H_aux =>
      (restrictHashIn O).toPMF.bind fun H_in => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
            ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut.val xDummy B
              (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a q [] [] none >>=
              fdhRealCont params I J hIJ g q H_aux idxOut.val xDummy sk a B q []).run
                fun p => pure (H_in p)) := funext fun H_aux => by
    simp only [fdhG, bfromGame, evalAgainstOracle, saltedFdhExp, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_saltedFdhLoop_init_eq params I J hIJ hJ g q H_aux idxOut.val xDummy]
  have henn : (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) true ≤
      ∑ idxOut : Fin ((q + 2) * T), (O.toPMF.bind (fdhG idxOut)) true := by
    rw [bfrom_hit_pmf_eq params I g O B]
    simp_rw [hfdh_unfold]
    exact pmf_bind_apply_le_sum O.toPMF _ _ fun H_aux =>
      pmf_bind_apply_le_sum (restrictHashIn O).toPMF _ _ fun H_in =>
        pmf_bind_apply_le_sum (PMF.uniformOfFintype Fˣ) _ _ fun sk =>
          pmf_bind_apply_le_sum (PMF.uniformOfFintype Salt) _ _ fun a =>
            pmf_bind_apply_le_sum (PMF.uniformOfFintype (Shamir.Randomness params)) _ _
              fun r => hit_trackLoop_le_sum_fdh params I J hIJ hJ g xDummy H_aux H_in sk a r hB
  let tgtP (idxOut : Fin ((q + 2) * T)) (H_aux) : ℝ :=
    (Game.succProbability (saltedFdhTargetInvertGame (fun pk => ⇑(blsPerm pk)) q (3 * T)
      (restrictHashIn O) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) : ℝ)
  have hsum : (Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) :
      ℝ) ≤ ∑ idxOut, ∑ H_aux, (O.toPMF H_aux).toReal *
        (Game.succProbability (fdhG idxOut H_aux) : ℝ) := by
    have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) henn
    rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at hr
    refine hr.trans_eq (Finset.sum_congr rfl fun idxOut _ => ?_)
    rw [Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun H_aux _ => by rw [Game.coe_succProbability]
  have hinner (idxOut : Fin ((q + 2) * T)) :
      ∑ H_aux, (O.toPMF H_aux).toReal * (Game.succProbability (fdhG idxOut H_aux) : ℝ) ≤
        ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ)) +
          (((q + 1) * (3 * T) : ℕ) : ℝ) * ∑ H_aux, (O.toPMF H_aux).toReal * tgtP idxOut H_aux := by
    refine (Finset.sum_le_sum fun H_aux _ => mul_le_mul_of_nonneg_left
      (bfrom_saltedFdh_le (q := q) blsPerm (restrictHashIn O)
        (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)
        (isQueryBounded_oprfToFdh hT params I J hIJ g q H_aux idxOut.val xDummy hB))
      ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul, mul_left_comm (O.toPMF _).toReal, ← Finset.mul_sum]
    rfl
  have hstep := (Finset.sum_le_sum fun idxOut _ => hinner idxOut).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum])
  have havg := mul_le_mul_of_nonneg_left
    (avg_fdhTarget_le_cdhGame (q := q) hT params I J hIJ g hg xDummy O B) hOut_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hOut_pos.ne', one_mul] at havg
  refine (hsum.trans (hstep.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left havg (by positivity))))).trans_eq ?_
  push_cast
  ring

end HitBridge

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
