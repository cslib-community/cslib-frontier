/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHAdapter
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.OutSlice
import CslibFrontier.Probability.PMF.Bind

/-!
# Internal Loop-Coupling Layer from Adaptive OPRF Tracking to Salted FDH

Internal proof-scaffolding module (not re-exported by `SaltedThresholdOPRF.lean`):
couples the adaptive `saltedThreshOPRFTrackLoop` / `saltedThreshOPRFPostLoop` hitting events at
a fixed `.hashOut` query index `idxOut` to `oprfPreStepToFdh` / `oprfPostStepToFdh` followed by
`fdhRealCont`, and equates `bfromGame (restrictHashIn O) (saltedFdhExp blsPerm q)` of
`oprfToFdh` with the initialized `oprfPreStepToFdh >>= fdhRealCont` game.

**Scope disclosure:** Internal scaffolding for intermediate conditional CDH/target-hitting
reduction steps without an adversary efficiency class; standalone computational CDH hardness is
tracked separately in `#25914`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF
open scoped ENNReal

section LoopBridge

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

/-- Recursive continuation executing the remaining `SaltedFDH` rounds of `oprfToFdh` against a
real `Salt x X -> G` hash oracle. -/
@[expose] public noncomputable def fdhRealCont [Fintype F] [Fintype Out] [Nonempty Out]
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

private theorem eval_trackLoop_idx_le_fdh_ennreal [Fintype F] [Fintype Out] [Nonempty Out]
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
        have hrec := eval_trackLoop_idx_le_fdh_ennreal params I J hIJ hJ g q H_aux idxOut xDummy sk
          r a H_in B rem' (x :: evalLog)
          (some (st', .inl (threshOPRFPartialEval (Shamir.share params r (sk : F) server.val)
            ((blind : F) • H_in (a, x)))))
          (log1 ++ [((a, .hashIn x), combineOracle H_in H_aux (a, .hashIn x))])
        rw [extractOutLog_append_hashIn] at hrec
        exact (le_of_eq (by simp [StateT.run, combineOracle])).trans hrec

/-- Couple the `idxOut`-th `.hashOut` target-hitting event of `saltedThreshOPRFTrackLoop` to the
`Game.succProbability` of `oprfPreStepToFdh >>= fdhRealCont`. -/
public theorem eval_trackLoop_idx_le_fdh [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : params.threshold ≤ J.card) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
    (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)) :
    Game.succProbability ((ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false (sk : F) r
        a B rem evalLog st).runState fun d l => pure (combineOracle H_in H_aux d,
          l ++ [(d, combineOracle H_in H_aux d)])).run pre)).bind fun ⟨⟨_, chal⟩, log⟩ =>
        match chal with
        | none => PMF.pure false
        | some xStar => PMF.pure (decide ((extractOutLog a log)[idxOut]? =
            some (xStar, (sk : F) • H_in (a, xStar))))) ≤
      Game.succProbability (ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B
          (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a rem evalLog
          (extractOutLog a pre) st >>=
        fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem evalLog).run
          fun x => pure (H_in x))) :=
  ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    (eval_trackLoop_idx_le_fdh_ennreal params I J hIJ hJ g q H_aux idxOut xDummy sk r a H_in B
      rem evalLog st pre)

/-- Unfold `bfromGame (restrictHashIn O) (saltedFdhExp blsPerm q) (oprfToFdh ...)` into
`oprfPreStepToFdh >>= fdhRealCont` over uniform Shamir randomness `r`. -/
public theorem bfrom_oprfToFdh_eq [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    [Fintype Out] [Nonempty Out] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    bfromGame (restrictHashIn O) (saltedFdhExp blsPerm q)
        (oprfToFdh params I J hIJ g q H_aux idxOut xDummy B) =
      (restrictHashIn O).toPMF.bind fun H_in => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
            ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B
              (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a q [] [] none >>=
              fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B q []).run
                fun p => pure (H_in p)) := by
  simp only [bfromGame, evalAgainstOracle, saltedFdhExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun H_in => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun a => ?_)))
  rw [saltedFdhLoop, oprfToFdh]
  dsimp only
  rw [bind_assoc, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    ← Shamir.uniformOfFintype_map_restrict_share params J hJ.le (sk : F), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_def]
  rw [run_bind, ProbComp.eval_bind]
  congr 2
  funext resp'
  cases resp' <;> [cases q <;> rfl; rfl]

end LoopBridge

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
