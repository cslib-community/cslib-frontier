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

/-- Any `idxOut`-th `.hashOut` target hit before challenge-time FDH abort satisfies the FDH
forgery predicate for `blsPerm sk`. -/
public theorem post_term_imp_forge [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (sk : Fˣ) (a : Salt) (xStar : X) (hIn : G) {fdhLog : List X} (hx : xStar ∉ fdhLog)
    (outLog' : List (X × G)) (idxOut : ℕ) :
    decide (outLog'[idxOut]? = some (xStar, (sk : F) • hIn)) = true →
      decide (xStar ∉ fdhLog ∧ a = a ∧
        blsPerm sk ((outLog'[idxOut]?.map Prod.snd).getD 0) = hIn) = true := by
  intro hhit
  rw [decide_eq_true_eq] at hhit ⊢
  simp [hhit, hx, (blsPerm_eq_iff sk _ _).mp rfl]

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

/-- One-step unfolding of `oprfPostStepToFdh >>= fdhRealCont` against a real `H_in` oracle. -/
public theorem eval_postStep_fdh_eq [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : params.threshold ≤ J.card) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) (xStar : X)
    (rem : ℕ) (evalLog fdhLog : List X) (st : Option (State × (G ⊕ Out)))
    (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)) :
    ProbComp.eval ((oprfPostStepToFdh params I J hIJ g H_aux idxOut B
        (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a xStar rem evalLog
        (extractOutLog a pre) st >>=
      fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem fdhLog).run
        (fun x => pure (H_in x))) =
      (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
          fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
            pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
              pre)).bind fun ⟨resp, log1⟩ =>
        match resp with
        | .guess _ | .challenge _ _ =>
          PMF.pure (decide (xStar ∉ fdhLog ∧ a = a ∧
            blsPerm sk (((extractOutLog a log1)[idxOut]?.map Prod.snd).getD 0) = H_in (a, xStar)))
        | .eval server x blind st' => match rem with
          | 0 =>
            PMF.pure (decide (xStar ∉ fdhLog ∧ a = a ∧
              blsPerm sk (((extractOutLog a log1)[idxOut]?.map Prod.snd).getD 0) = H_in (a, xStar)))
          | rem' + 1 =>
            if x = xStar then
              PMF.pure (decide (xStar ∉ fdhLog ∧ a = a ∧
                blsPerm sk (((extractOutLog a log1)[idxOut]?.map Prod.snd).getD 0) =
                  H_in (a, xStar)))
            else ProbComp.eval ((oprfPostStepToFdh params I J hIJ g H_aux idxOut B
                (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a xStar rem'
                evalLog (extractOutLog a log1)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) >>=
              fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem' (x :: fdhLog)).run
                (fun p => pure (H_in p))) := by
  rw [oprfPostStepToFdh, Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ (sk : F) r,
    bind_assoc, run_bind, ProbComp.eval_bind, eval_simOprfRo_eq_runState a H_aux H_in (B _) pre,
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨resp, log1⟩ => ?_)
  dsimp only [Function.comp_apply]
  cases resp with
  | guess _ | challenge _ _ => simp [fdhRealCont, run_query, ProbComp.eval_pure]
  | eval server x blind st' =>
    cases rem with
    | zero => simp [fdhRealCont, run_query, ProbComp.eval_pure]
    | succ rem' =>
      by_cases hxx : x = xStar
      · simp [hxx, fdhRealCont, run_query, ProbComp.eval_pure]
      · simpa [hxx] using eval_fdh_sign_succ params I J hIJ hJ g q H_aux idxOut xDummy sk r a H_in
          B rem' evalLog fdhLog (some xStar) (extractOutLog a log1) server x blind st'

/-- One-step unfolding of `oprfPreStepToFdh >>= fdhRealCont` against a real `H_in` oracle. -/
public theorem eval_preStep_fdh_eq [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : params.threshold ≤ J.card) (g : G) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
    (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)) :
    ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B
        (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a rem evalLog
        (extractOutLog a pre) st >>=
      fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem evalLog).run
        (fun x => pure (H_in x))) =
      (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
          fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
            pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
              pre)).bind fun ⟨resp, log1⟩ =>
        match resp with
        | .guess _ => PMF.pure (decide (xDummy ∉ evalLog ∧ (0 : G) = H_in (a, xDummy)))
        | .challenge xStar stStar =>
          if xStar ∈ evalLog then PMF.pure (decide (xDummy ∉ evalLog ∧ (0 : G) = H_in (a, xDummy)))
          else (PMF.uniformOfFintype Out).bind fun yStar =>
            ProbComp.eval ((oprfPostStepToFdh params I J hIJ g H_aux idxOut B
                (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a xStar rem
                evalLog (extractOutLog a log1) (some (stStar, .inr yStar)) >>=
              fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem evalLog).run
                (fun p => pure (H_in p)))
        | .eval server x blind st' => match rem with
          | 0 => PMF.pure (decide (xDummy ∉ evalLog ∧ (0 : G) = H_in (a, xDummy)))
          | rem' + 1 =>
            ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B
                (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a rem'
                (x :: evalLog) (extractOutLog a log1)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) >>=
              fdhRealCont params I J hIJ g q H_aux idxOut xDummy sk a B rem' (x :: evalLog)).run
                (fun p => pure (H_in p))) := by
  rw [oprfPreStepToFdh, Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ (sk : F) r,
    bind_assoc, run_bind, ProbComp.eval_bind, eval_simOprfRo_eq_runState a H_aux H_in (B _) pre,
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨resp, log1⟩ => ?_)
  dsimp only [Function.comp_apply]
  cases resp with
  | guess _ => simp [fdhRealCont, run_query, ProbComp.eval_pure]
  | challenge xStar stStar =>
    by_cases hm : xStar ∈ evalLog
    · simp [hm, fdhRealCont, run_query, ProbComp.eval_pure]
    · simp [hm, bind_assoc, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  | eval server x blind st' =>
    cases rem with
    | zero => simp [fdhRealCont, run_query, ProbComp.eval_pure]
    | succ rem' =>
      simpa using eval_fdh_sign_succ params I J hIJ hJ g q H_aux idxOut xDummy sk r a H_in B rem'
        (x :: evalLog) evalLog none (extractOutLog a log1) server x blind st'

omit [DecidableEq Party] in
private theorem eval_postLoop_idx_le_of_step [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (forge : X → List X → List (X × G) → Bool)
    (postWin : X → ℕ → List X → List X → Option (State × (G ⊕ Out)) → List (X × G) → Game)
    (hforge : ∀ xStar fdhLog outLog', xStar ∉ fdhLog →
      decide (outLog'[idxOut]? = some (xStar, (sk : F) • H_in (a, xStar))) = true →
      forge xStar fdhLog outLog' = true)
    (hpost : ∀ xStar rem evalLog fdhLog st pre,
      postWin xStar rem evalLog fdhLog st (extractOutLog a pre) =
        (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
            fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
              pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
                pre)).bind fun ⟨resp, log1⟩ =>
          match resp with
          | .guess _ | .challenge _ _ => PMF.pure (forge xStar fdhLog (extractOutLog a log1))
          | .eval server x blind st' => match rem with
            | 0 => PMF.pure (forge xStar fdhLog (extractOutLog a log1))
            | rem' + 1 =>
              if x = xStar then PMF.pure (forge xStar fdhLog (extractOutLog a log1))
              else postWin xStar rem' evalLog (x :: fdhLog)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) (extractOutLog a log1))
    (xStar : X) :
    ∀ (rem : ℕ) (evalLog fdhLog : List X) (st : Option (State × (G ⊕ Out)))
      (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      xStar ∉ fdhLog →
      ((ProbComp.eval (((saltedThreshOPRFPostLoop params I g (sk : F) r a B xStar rem st).runState
          fun d l => pure (combineOracle H_in H_aux d,
            l ++ [(d, combineOracle H_in H_aux d)])).run pre)).bind fun z =>
          PMF.pure (decide ((extractOutLog a z.2)[idxOut]? =
            some (xStar, (sk : F) • H_in (a, xStar))))) true ≤
      postWin xStar rem evalLog fdhLog st (extractOutLog a pre) true
  | rem, evalLog, fdhLog, st, pre, hx => by
    rw [saltedThreshOPRFPostLoop_eq, hpost, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.bind_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨resp, log1⟩ _ => ?_
    have hbase : (PMF.pure (decide ((extractOutLog a log1)[idxOut]? =
          some (xStar, (sk : F) • H_in (a, xStar))))) true ≤
        (PMF.pure (forge xStar fdhLog (extractOutLog a log1))) true := by
      by_cases hh : decide ((extractOutLog a log1)[idxOut]? =
          some (xStar, (sk : F) • H_in (a, xStar))) = true
      · simp [hh, hforge xStar fdhLog (extractOutLog a log1) hx hh]
      · simp [hh]
    cases resp with
    | guess _ | challenge _ _ =>
      simpa [runState_pure, StateT.run_pure, ProbComp.eval_pure] using hbase
    | eval server x blind st' =>
      cases rem with
      | zero => simpa [runState_pure, StateT.run_pure, ProbComp.eval_pure] using hbase
      | succ rem' =>
        by_cases hxx : x = xStar
        · simpa [hxx, runState_pure, StateT.run_pure, ProbComp.eval_pure] using hbase
        · simp only [hxx, ↓reduceIte, runState_bind, runState_query, StateT.run_bind]
          have hrec := eval_postLoop_idx_le_of_step params I g H_aux idxOut sk r a H_in B forge
            postWin hforge hpost xStar rem' evalLog (x :: fdhLog)
            (some (st', .inl (threshOPRFPartialEval (Shamir.share params r (sk : F) server.val)
              ((blind : F) • H_in (a, x)))))
            (log1 ++ [((a, .hashIn x), combineOracle H_in H_aux (a, .hashIn x))])
            (fun h => (List.mem_cons.mp h).elim (fun he => hxx he.symm) hx)
          rw [extractOutLog_append_hashIn] at hrec
          exact (le_of_eq (by simp [StateT.run, combineOracle])).trans hrec

omit [DecidableEq Party] in
private theorem eval_trackLoop_idx_le_of_step_ennreal [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (preAbort : List X → Bool) (forge : X → List X → List (X × G) → Bool)
    (postWin : X → ℕ → List X → List X → Option (State × (G ⊕ Out)) → List (X × G) → Game)
    (preWin : ℕ → List X → Option (State × (G ⊕ Out)) → List (X × G) → Game)
    (hforge : ∀ xStar fdhLog outLog', xStar ∉ fdhLog →
      decide (outLog'[idxOut]? = some (xStar, (sk : F) • H_in (a, xStar))) = true →
      forge xStar fdhLog outLog' = true)
    (hpost : ∀ xStar rem evalLog fdhLog st pre,
      postWin xStar rem evalLog fdhLog st (extractOutLog a pre) =
        (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
            fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
              pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
                pre)).bind fun ⟨resp, log1⟩ =>
          match resp with
          | .guess _ | .challenge _ _ => PMF.pure (forge xStar fdhLog (extractOutLog a log1))
          | .eval server x blind st' => match rem with
            | 0 => PMF.pure (forge xStar fdhLog (extractOutLog a log1))
            | rem' + 1 =>
              if x = xStar then PMF.pure (forge xStar fdhLog (extractOutLog a log1))
              else postWin xStar rem' evalLog (x :: fdhLog)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) (extractOutLog a log1))
    (hpre : ∀ rem evalLog st pre,
      preWin rem evalLog st (extractOutLog a pre) =
        (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
            fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
              pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
                pre)).bind fun ⟨resp, log1⟩ =>
          match resp with
          | .guess _ => PMF.pure (preAbort evalLog)
          | .challenge xStar stStar =>
            if xStar ∈ evalLog then PMF.pure (preAbort evalLog)
            else (PMF.uniformOfFintype Out).bind fun yStar =>
              postWin xStar rem evalLog evalLog (some (stStar, .inr yStar)) (extractOutLog a log1)
          | .eval server x blind st' => match rem with
            | 0 => PMF.pure (preAbort evalLog)
            | rem' + 1 =>
              preWin rem' (x :: evalLog)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) (extractOutLog a log1)) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      ((ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false (sk : F) r a B rem evalLog
          st).runState fun d l => pure (combineOracle H_in H_aux d,
            l ++ [(d, combineOracle H_in H_aux d)])).run pre)).bind fun ⟨⟨_, chal⟩, log⟩ =>
          match chal with
          | none => PMF.pure false
          | some xStar => PMF.pure (decide ((extractOutLog a log)[idxOut]? =
              some (xStar, (sk : F) • H_in (a, xStar))))) true ≤
      preWin rem evalLog st (extractOutLog a pre) true
  | rem, evalLog, st, pre => by
    rw [saltedThreshOPRFTrackLoop_eq, hpre, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.bind_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨resp, log1⟩ _ => ?_
    dsimp only [oprfTrackBody]
    cases resp with
    | guess _ => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm, runState_pure, StateT.run_pure, ProbComp.eval_pure]
      · simp only [hm, ↓reduceIte, Bool.false_eq_true, runState_bind, runState_sample,
          StateT.run_bind, StateT.run_lift, runState_pure, StateT.run_pure, bind_assoc,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
          ProbComp.eval_uniform]
        exact Probability.PMF.bind_apply_mono_on_support _ true fun yStar _ =>
          eval_postLoop_idx_le_of_step params I g H_aux idxOut sk r a H_in B forge postWin hforge
            hpost xStar rem evalLog evalLog (some (stStar, .inr yStar)) log1 hm
    | eval server x blind st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [runState_bind, runState_query, StateT.run_bind]
        have hrec := eval_trackLoop_idx_le_of_step_ennreal params I g H_aux idxOut sk r a H_in B
          preAbort forge postWin preWin hforge hpost hpre rem' (x :: evalLog)
          (some (st', .inl (threshOPRFPartialEval (Shamir.share params r (sk : F) server.val)
            ((blind : F) • H_in (a, x)))))
          (log1 ++ [((a, .hashIn x), combineOracle H_in H_aux (a, .hashIn x))])
        rw [extractOutLog_append_hashIn] at hrec
        exact (le_of_eq (by simp [StateT.run, combineOracle])).trans hrec

omit [DecidableEq Party] in
/-- Couple the `idxOut`-th `.hashOut` target-hitting event of `saltedThreshOPRFTrackLoop` to any
game pair `(preWin, postWin)` matching its one-step `simOprfRo` transitions. -/
public theorem eval_trackLoop_idx_le_of_step [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H_in : Salt × X → G)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (preAbort : List X → Bool) (forge : X → List X → List (X × G) → Bool)
    (postWin : X → ℕ → List X → List X → Option (State × (G ⊕ Out)) → List (X × G) → Game)
    (preWin : ℕ → List X → Option (State × (G ⊕ Out)) → List (X × G) → Game)
    (hforge : ∀ xStar fdhLog outLog', xStar ∉ fdhLog →
      decide (outLog'[idxOut]? = some (xStar, (sk : F) • H_in (a, xStar))) = true →
      forge xStar fdhLog outLog' = true)
    (hpost : ∀ xStar rem evalLog fdhLog st pre,
      postWin xStar rem evalLog fdhLog st (extractOutLog a pre) =
        (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
            fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
              pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
                pre)).bind fun ⟨resp, log1⟩ =>
          match resp with
          | .guess _ | .challenge _ _ => PMF.pure (forge xStar fdhLog (extractOutLog a log1))
          | .eval server x blind st' => match rem with
            | 0 => PMF.pure (forge xStar fdhLog (extractOutLog a log1))
            | rem' + 1 =>
              if x = xStar then PMF.pure (forge xStar fdhLog (extractOutLog a log1))
              else postWin xStar rem' evalLog (x :: fdhLog)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) (extractOutLog a log1))
    (hpre : ∀ rem evalLog st pre,
      preWin rem evalLog st (extractOutLog a pre) =
        (ProbComp.eval (((B ⟨Shamir.Feldman.commit params g r (sk : F),
            fun i => Shamir.share params r (sk : F) i.val, a, st⟩).runState fun d l =>
              pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run
                pre)).bind fun ⟨resp, log1⟩ =>
          match resp with
          | .guess _ => PMF.pure (preAbort evalLog)
          | .challenge xStar stStar =>
            if xStar ∈ evalLog then PMF.pure (preAbort evalLog)
            else (PMF.uniformOfFintype Out).bind fun yStar =>
              postWin xStar rem evalLog evalLog (some (stStar, .inr yStar)) (extractOutLog a log1)
          | .eval server x blind st' => match rem with
            | 0 => PMF.pure (preAbort evalLog)
            | rem' + 1 =>
              preWin rem' (x :: evalLog)
                (some (st', .inl (threshOPRFPartialEval
                  (Shamir.share params r (sk : F) server.val)
                  ((blind : F) • H_in (a, x))))) (extractOutLog a log1))
    (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
    (pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)) :
    Game.succProbability ((ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false (sk : F) r
        a B rem evalLog st).runState fun d l => pure (combineOracle H_in H_aux d,
          l ++ [(d, combineOracle H_in H_aux d)])).run pre)).bind fun ⟨⟨_, chal⟩, log⟩ =>
        match chal with
        | none => PMF.pure false
        | some xStar => PMF.pure (decide ((extractOutLog a log)[idxOut]? =
            some (xStar, (sk : F) • H_in (a, xStar))))) ≤
      Game.succProbability (preWin rem evalLog st (extractOutLog a pre)) :=
  ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    (eval_trackLoop_idx_le_of_step_ennreal params I g H_aux idxOut sk r a H_in B preAbort forge
      postWin preWin hforge hpost hpre rem evalLog st pre)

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
