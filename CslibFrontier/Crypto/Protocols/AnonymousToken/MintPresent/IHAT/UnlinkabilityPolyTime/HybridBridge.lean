/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Unlinkability.Hops
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Pointwise `PMF` Hybrid Bridges for Keyed `IHAT-UNLINK` Word Reductions

Exposes the two `PMF`-level hop identities connecting the hiding hybrid (`H₂`) to the real
multi-key PRF hybrid (`PRF_real`) and the ideal multi-key PRF hybrid (`H₃ = PRF_ideal`) to a
uniform hidden bit (`PMF.uniformOfFintype Bool`):

* `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.eval_hideProg_true_eq_prfReal`
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.eval_prfIdeal_eq_uniform_bool`

Averaging these exact `PMF` equalities over `ck ← cfg.com.keyGen n` before applying
`Game.advantage` triangle inequality allows
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/UnlinkabilityPolyTime.lean` to
transfer `ihatUnlinkWordGame` cleanly to the keyed word-level ZK, commitment-hiding, and PRF games
without taking `|·|` inside the commitment-key expectation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.PRF (MultiKeyPrfQuery)
open Cslib.ProbOracleComp (simulateState)
open IhatUnlink

section HybridBridge

variable {C : IhatCarriers} [DecidableEq C.PK]

/-! ### 1. Eliminating the `tid < Q` guard and compiling `ihatUnlinkPrfProg` to a joint oracle -/

private def prfHookStep [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (deriveHook : ℕ → C.NfKey → IhatDeriveArg C.Context →
      ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier)
        C.Nullifier) :
    (q : IHAT.UnlinkQuery (ihatTypes C)) →
      StateT (IhatUnlinkSimState C)
        (ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier))
        (IHAT.unlinkReply (ihatTypes C) q) :=
  ihatUnlinkSimStep cfg b
    (pure dummyMsg.nfKey)
    (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
      ProbOracleComp.sample cfg.mint.com.openSample)
    (fun _ s => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    deriveHook
    (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s))

private lemma prfHookStep_congr_lt [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C)
    (hlt : st.tokens.length < Q) {α : Type}
    (k₁ k₂ : IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C →
      ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier) α)
    (hk : ∀ r s', s'.tokens.length ≤ st.tokens.length + 1 → k₁ (r, s') = k₂ (r, s')) :
    ((prfHookStep cfg dummyMsg b (fun tid _ arg =>
        if tid < Q then ProbOracleComp.query ⟨tid, arg⟩
        else pure (cfg.deriveEval dummyMsg.nfKey arg)) q).run st >>= k₁) =
      ((prfHookStep cfg dummyMsg b (fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩) q).run st >>=
        k₂) := by
  have hret (r : IHAT.unlinkReply (ihatTypes C) q) {s' : IhatUnlinkSimState C}
      (hs : s'.tokens.length ≤ st.tokens.length + 1) :
      (pure (r, s') >>= k₁) = (pure (r, s') >>= k₂) := by
    simp only [pure_bind]; exact hk r s' hs
  cases q with
  | issueStart pk ctxIss =>
    simp only [prfHookStep, ihatUnlinkSimStep, StateT.run, pure_bind, bind_assoc, map_eq_pure_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => hk _ _ (Nat.le_succ _)))
  | issueFinish pid resp =>
    dsimp only [prfHookStep, ihatUnlinkSimStep, StateT.run]
    cases st.pending[pid]? with
    | none => exact hret _ (Nat.le_succ _)
    | some o => cases o with
      | none => exact hret _ (Nat.le_succ _)
      | some pend =>
        dsimp only
        split
        · exact hret _ (by simp only [List.length_append, List.length_singleton, le_refl])
        · exact hret _ (Nat.le_succ _)
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [prfHookStep, ihatUnlinkSimStep, StateT.run]
    cases htok : st.tokens[tid]? with
    | none => exact hret _ (Nat.le_succ _)
    | some ht =>
      have htid : tid < Q := Nat.lt_trans (List.getElem?_eq_some_iff.mp htok).1 hlt
      dsimp only
      split
      · exact hret _ (Nat.le_succ _)
      · split
        · exact hret _ (Nat.le_succ _)
        · cases List.findLastMatchIdx? _ anchors with
          | none => exact hret _ (Nat.le_succ _)
          | some idx =>
            simp only [bind_assoc, map_eq_pure_bind, pure_bind]
            exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => hk _ _ (Nat.le_succ _)))
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [prfHookStep, ihatUnlinkSimStep, StateT.run]
    cases h0 : st.tokens[tid0]? with
    | none => exact hret _ (Nat.le_succ _)
    | some ht0 => cases h1 : st.tokens[tid1]? with
      | none => exact hret _ (Nat.le_succ _)
      | some ht1 =>
        have htid : (if b then tid1 else tid0) < Q := by
          cases b <;> exact Nat.lt_trans (List.getElem?_eq_some_iff.mp (by assumption)).1 hlt
        dsimp only
        split
        · exact hret _ (Nat.le_succ _)
        · split
          · exact hret _ (Nat.le_succ _)
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact hret _ (Nat.le_succ _)
            | some idx =>
              simp only [bind_assoc, map_eq_pure_bind, pure_bind]
              exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                hk _ _ (Nat.le_succ _)))

private lemma simulateState_drop_guard [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ) (b : Bool)
    {A : IHAT.UnlinkAdversary (ihatTypes C)} {rem : ℕ} (hA : A.IsQueryBounded rem)
    {st : IhatUnlinkSimState C} (hrem : st.tokens.length + rem ≤ Q) :
    (simulateState (prfHookStep cfg dummyMsg b fun tid _ arg =>
        if tid < Q then ProbOracleComp.query ⟨tid, arg⟩
        else pure (cfg.deriveEval dummyMsg.nfKey arg)) A).run st =
      (simulateState (prfHookStep cfg dummyMsg b fun tid _ arg =>
        ProbOracleComp.query ⟨tid, arg⟩) A).run st := by
  induction hA generalizing st with
  | pure _ _ => rfl
  | liftBind op cont _ _ ih =>
    cases op with
    | inl m =>
      change (simulateState _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run st =
        (simulateState _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run st
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      exact congrArg _ (funext fun x =>
        ih x (by simpa only [Sum.elim_inl, Nat.add_zero] using hrem))
    | inr q =>
      change (simulateState _ (ProbOracleComp.query (spec := IHAT.unlinkReply (ihatTypes C)) q >>=
          cont)).run st =
        (simulateState _ (ProbOracleComp.query (spec := IHAT.unlinkReply (ihatTypes C)) q >>=
          cont)).run st
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind]
      simp only [Sum.elim_inr] at hrem
      exact prfHookStep_congr_lt cfg dummyMsg Q b q st (by omega) _ _ fun r s' hs' =>
        ih r (by dsimp only; omega)

private abbrev PrfCache (C : IhatCarriers) : Type :=
  PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier

private noncomputable def jointPrfOracle [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (ideal b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (sp : IhatUnlinkSimState C × PrfCache C) :
    PMF (IHAT.unlinkReply (ihatTypes C) q × (IhatUnlinkSimState C × PrfCache C)) :=
  (ihatUnlinkSimStep (m := StateT (PrfCache C) PMF) cfg b
      (pure dummyMsg.nfKey)
      (fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
        (0, cfg.mint.com.eval dummyMsg r)))
      (fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
      (fun tid _ arg pst =>
        (if ideal then PRF.evalIdealSlot tid arg pst
         else PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid arg pst).eval)
      (fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
      q sp.1 sp.2).map fun ⟨⟨r, s'⟩, p'⟩ => (r, s', p')

private lemma eval_multiKeyPrf_eq_joint [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) (ideal : Bool) :
    (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfProg cfg dummyMsg Q A) ideal).eval =
      bitGame fun b =>
        (ProbOracleComp.runWith (jointPrfOracle cfg dummyMsg ideal b) A
          (⟨[], [], [], []⟩, ⟨[], []⟩)).map Prod.fst := by
  rw [← eval_coinFlip_eq_bitGame]
  have hdrop : ihatUnlinkPrfProg cfg dummyMsg Q A = do
      let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let b : Bool := decide (coin.val = 1)
      let (guess, _) ← (simulateState
        (prfHookStep cfg dummyMsg b fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩) A).run
        ⟨[], [], [], []⟩
      return decide (guess = b) := by
    simp only [ihatUnlinkPrfProg]
    exact congrArg _ (funext fun coin => congrArg (· >>= _)
      (simulateState_drop_guard cfg dummyMsg Q _ hQ (by simp only [List.length_nil, Nat.zero_add,
        le_refl])))
  rw [hdrop]
  simp only [PRF.multiKeyPrfExperiment, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbOracleComp.runState_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun coin => ?_)
  set b := decide (coin.val = 1)
  have hstep : ∀ q sp,
      ((ProbOracleComp.runWith (fun mq pst =>
          (if ideal then PRF.evalIdealSlot mq.slot mq.input pst
           else PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval mq.slot mq.input pst).eval)
        ((prfHookStep cfg dummyMsg b fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩) q |>.run
          sp.1) sp.2).map fun ⟨⟨r, s'⟩, p'⟩ => (r, s', p')) =
      jointPrfOracle cfg dummyMsg ideal b q sp := fun q ⟨s, p⟩ => by
    let O := fun (mq : MultiKeyPrfQuery (IhatDeriveArg C.Context)) (pst : PrfCache C) =>
      if ideal then PRF.evalIdealSlot mq.slot mq.input pst
      else PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval mq.slot mq.input pst
    have hnat := runState_eval_ihatUnlinkSimStep O cfg b
      (pure dummyMsg.nfKey)
      (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
        ProbOracleComp.sample cfg.mint.com.openSample)
      (fun _ st => ProbOracleComp.sample (cfg.mint.issueProof.simProve st))
      (fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩)
      (fun _ st _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve st))
      q s p
    simp only [jointPrfOracle, prfHookStep, ← ProbOracleComp.eval_runState]
    refine congrArg (PMF.map fun ⟨⟨r, s'⟩, p'⟩ => (r, s', p')) (hnat.trans ?_)
    have hsk : (fun pst => (((pure dummyMsg.nfKey :
          ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier)
            C.NfKey).runState O).run pst).eval) =
        (pure dummyMsg.nfKey : StateT (PrfCache C) PMF C.NfKey) := funext fun pst => by
      simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]; rfl
    have hdc : (fun (_ : IhatComMsg C.NfKey C.Context) pst =>
        ((((fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
          ProbOracleComp.sample cfg.mint.com.openSample).runState O).run pst).eval) =
        fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
          (0, cfg.mint.com.eval dummyMsg r)) := funext fun _ => funext fun pst => by
      simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
        StateT.run_lift, StateT.lift, pmf_norm]
    have hdi : (fun (_ : ℕ) st pst =>
        (((ProbOracleComp.sample (cfg.mint.issueProof.simProve st)).runState O).run pst).eval) =
        fun _ st => StateT.lift (cfg.mint.issueProof.simProve st).eval :=
      funext fun _ => funext fun _ => funext fun pst => by
        simp only [ProbOracleComp.runState_sample, StateT.run_lift, StateT.lift, pmf_norm]
    have hdd : (fun tid (_ : C.NfKey) arg pst =>
        (((ProbOracleComp.query ⟨tid, arg⟩).runState O).run pst).eval) =
        fun tid _ arg pst => (O ⟨tid, arg⟩ pst).eval :=
      funext fun _ => funext fun _ => funext fun _ => funext fun pst => by
        simp only [ProbOracleComp.runState_query]; rfl
    have hdr : (fun (_ : ℕ) st (_ : IhatRedeemAux C) pst =>
        (((some <$> ProbOracleComp.sample (cfg.redeemSys.simProve st)).runState O).run pst).eval) =
        fun _ st _ => StateT.lift ((cfg.redeemSys.simProve st).eval.map some) :=
      funext fun _ => funext fun _ => funext fun _ => funext fun pst => by
        simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
          StateT.run_lift, StateT.lift, pmf_norm]
    simp only [hsk, hdc, hdi, hdd, hdr, O]
  have heq : ProbOracleComp.runWith
      (fun q sp => ((ProbOracleComp.runWith (fun mq pst =>
          (if ideal then PRF.evalIdealSlot mq.slot mq.input pst
           else PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval mq.slot mq.input pst).eval)
        ((prfHookStep cfg dummyMsg b fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩) q |>.run
          sp.1) sp.2).map fun ⟨⟨r, s'⟩, p'⟩ => (r, s', p')))
      A (⟨[], [], [], []⟩, ⟨[], []⟩) =
      ProbOracleComp.runWith (jointPrfOracle cfg dummyMsg ideal b) A
        (⟨[], [], [], []⟩, ⟨[], []⟩) := by
    congr 1; funext q sp; exact hstep q sp
  have hfst := congrArg (·.map fun p => decide (p.1 = b)) heq
  simpa only [PMF.map, Function.comp_def, pmf_norm] using hfst

/-! ### 2. Hop `H₂ = PRF_real`: lazy vs. eager nullifier-key materialization -/

private noncomputable def samplePendingKeys (cfg : IhatConfig C) :
    List (Option (IhatUnlinkSimPending C)) → PMF (List (Option (IhatUnlinkSimPending C)))
  | [] => PMF.pure []
  | none :: ps => (samplePendingKeys cfg ps).map (none :: ·)
  | some p :: ps => cfg.nfKeyGen.eval.bind fun k =>
      (samplePendingKeys cfg ps).map (some { p with nfKey := k } :: ·)

private noncomputable def sampleTokenKeys (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ℕ → List (IhatSimToken C) → PMF (List (IhatSimToken C))
  | _, [] => PMF.pure []
  | i, ht :: ts =>
    match keys.lookup i with
    | some k => (sampleTokenKeys cfg keys (i + 1) ts).map ({ ht with nfKey := k } :: ·)
    | none => cfg.nfKeyGen.eval.bind fun k =>
        (sampleTokenKeys cfg keys (i + 1) ts).map ({ ht with nfKey := k } :: ·)

private noncomputable def materializeKeys (cfg : IhatConfig C)
    (sp : IhatUnlinkSimState C × PrfCache C) : PMF (IhatUnlinkSimState C) :=
  (samplePendingKeys cfg sp.1.pending).bind fun ps =>
    (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).map fun ts =>
      { sp.1 with pending := ps, tokens := ts }

private lemma samplePendingKeys_support (cfg : IhatConfig C) :
    ∀ {ps ps' : List (Option (IhatUnlinkSimPending C))},
      ps' ∈ (samplePendingKeys cfg ps).support →
        ps'.length = ps.length ∧
        ∀ i : ℕ, ps'[i]?.map (Option.map fun (p : IhatUnlinkSimPending C) =>
            (p.cid, p.pk, p.ctxIss, p.c)) =
          ps[i]?.map (Option.map fun (p : IhatUnlinkSimPending C) =>
            (p.cid, p.pk, p.ctxIss, p.c))
  | [], _, h => by
    dsimp only [samplePendingKeys] at h; supp_cases h
    exact ⟨rfl, fun _ => rfl⟩
  | none :: ps, _, h => by
    dsimp only [samplePendingKeys] at h; supp_cases h with ⟨tl, htl, rfl⟩
    obtain ⟨hl, hg⟩ := samplePendingKeys_support cfg htl
    exact ⟨congrArg (· + 1) hl, fun i => by cases i <;> [rfl; exact hg _]⟩
  | some p :: ps, _, h => by
    dsimp only [samplePendingKeys] at h; supp_cases h with ⟨_, _, tl, htl, rfl⟩
    obtain ⟨hl, hg⟩ := samplePendingKeys_support cfg htl
    exact ⟨congrArg (· + 1) hl, fun i => by cases i <;> [rfl; exact hg _]⟩

private lemma samplePendingKeys_append (cfg : IhatConfig C)
    (ps : List (Option (IhatUnlinkSimPending C))) (p : IhatUnlinkSimPending C) :
    samplePendingKeys cfg (ps ++ [some p]) =
      (samplePendingKeys cfg ps).bind fun ps' =>
        cfg.nfKeyGen.eval.map fun k => ps' ++ [some { p with nfKey := k }] := by
  induction ps with
  | nil => simp only [List.nil_append, samplePendingKeys, pmf_norm]; rfl
  | cons hd tl ih => cases hd <;> simp only [List.cons_append, samplePendingKeys, ih, pmf_norm]

private lemma samplePendingKeys_split (cfg : IhatConfig C) :
    ∀ (ps : List (Option (IhatUnlinkSimPending C))) {pid : ℕ} {p : IhatUnlinkSimPending C},
      ps[pid]? = some (some p) →
      samplePendingKeys cfg ps =
        (samplePendingKeys cfg (ps.set pid none)).bind fun ps' =>
          cfg.nfKeyGen.eval.map fun k => ps'.set pid (some { p with nfKey := k })
  | [], _, _, h => nomatch h
  | hd :: tl, 0, p, h => by
    cases Option.some.inj h
    simp only [samplePendingKeys, List.set_cons_zero, pmf_norm]
    pmf_swap with k tl'; rfl
  | hd :: tl, pid + 1, p, h => by
    cases hd <;>
      simp only [samplePendingKeys, List.set_cons_succ, samplePendingKeys_split cfg tl h, pmf_norm]

private lemma sampleTokenKeys_support (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ∀ {i : ℕ} {ts ts' : List (IhatSimToken C)},
      ts' ∈ (sampleTokenKeys cfg keys i ts).support →
        ts'.length = ts.length ∧
        ∀ j, (ts'[j]?.map fun t => (t.cid, t.pk, t.ctxIss, t.c, t.sig)) =
            (ts[j]?.map fun t => (t.cid, t.pk, t.ctxIss, t.c, t.sig)) ∧
          ∀ ht' k, ts'[j]? = some ht' → keys.lookup (i + j) = some k → ht'.nfKey = k
  | _, [], _, h => by
    dsimp only [sampleTokenKeys] at h; supp_cases h
    exact ⟨rfl, fun _ => ⟨rfl, fun _ _ h' => nomatch h'⟩⟩
  | i, ht :: ts, _, h => by
    dsimp only [sampleTokenKeys] at h
    cases hk : keys.lookup i with
    | some k =>
      simp only [hk] at h; supp_cases h with ⟨tl, htl, rfl⟩
      obtain ⟨hl, hg⟩ := sampleTokenKeys_support cfg keys htl
      refine ⟨congrArg (· + 1) hl, fun j => ?_⟩
      cases j with
      | zero => exact ⟨rfl, fun ht' k' h0 hk' => by
          cases Option.some.inj h0; rw [Nat.add_zero, hk] at hk'; exact Option.some.inj hk'⟩
      | succ j =>
        simpa only [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] using hg j
    | none =>
      simp only [hk] at h; supp_cases h with ⟨_, _, tl, htl, rfl⟩
      obtain ⟨hl, hg⟩ := sampleTokenKeys_support cfg keys htl
      refine ⟨congrArg (· + 1) hl, fun j => ?_⟩
      cases j with
      | zero => exact ⟨rfl, fun _ _ _ hk' => by rw [Nat.add_zero, hk] at hk'; exact nomatch hk'⟩
      | succ j =>
        simpa only [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] using hg j

private lemma sampleTokenKeys_getElem?_none (cfg : IhatConfig C) {keys : List (ℕ × C.NfKey)}
    {ts ts' : List (IhatSimToken C)} {j : ℕ}
    (hts : ts' ∈ (sampleTokenKeys cfg keys 0 ts).support) (hj : ts[j]? = none) :
    ts'[j]? = none := by
  have hg := ((sampleTokenKeys_support cfg keys hts).2 j).1
  rw [hj] at hg
  cases h : ts'[j]? with
  | none => rfl
  | some _ => simp only [h, Option.map_some, Option.map_none] at hg; exact nomatch hg

private lemma sampleTokenKeys_getElem?_some (cfg : IhatConfig C) {keys : List (ℕ × C.NfKey)}
    {ts ts' : List (IhatSimToken C)} {j : ℕ} {ht : IhatSimToken C}
    (hts : ts' ∈ (sampleTokenKeys cfg keys 0 ts).support) (hj : ts[j]? = some ht) :
    ∃ ht', ts'[j]? = some ht' ∧
      ht'.cid = ht.cid ∧ ht'.pk = ht.pk ∧ ht'.ctxIss = ht.ctxIss ∧ ht'.c = ht.c ∧
      ht'.sig = ht.sig ∧ (∀ k, keys.lookup j = some k → ht'.nfKey = k) := by
  obtain ⟨hg, hnf⟩ := (sampleTokenKeys_support cfg keys hts).2 j
  rw [hj] at hg
  cases h : ts'[j]? with
  | none => simp only [h, Option.map_none, Option.map_some] at hg; exact nomatch hg
  | some ht' =>
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
    rcases hg with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨ht', rfl, h1, h2, h3, h4, h5, fun k hk =>
      hnf ht' k h (by simpa only [Nat.zero_add] using hk)⟩

private lemma sampleTokenKeys_congr (cfg : IhatConfig C) {k₁ k₂ : List (ℕ × C.NfKey)} {i : ℕ}
    (ts : List (IhatSimToken C)) (h : ∀ j, i ≤ j → k₁.lookup j = k₂.lookup j) :
    sampleTokenKeys cfg k₁ i ts = sampleTokenKeys cfg k₂ i ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons ht tl ih =>
    simp only [sampleTokenKeys, h i (le_refl _)]
    cases k₂.lookup i <;> simp only [ih (i := i + 1) fun j hj => h j (by omega)]

private lemma sampleTokenKeys_append (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ∀ {i : ℕ} (ts : List (IhatSimToken C)) (ht : IhatSimToken C),
      keys.lookup (i + ts.length) = none →
      sampleTokenKeys cfg keys i (ts ++ [ht]) =
        (sampleTokenKeys cfg keys i ts).bind fun ts' =>
          cfg.nfKeyGen.eval.map fun k => ts' ++ [{ ht with nfKey := k }]
  | i, [], ht, hnone => by
    simp only [List.length_nil, Nat.add_zero] at hnone
    simp only [List.nil_append, sampleTokenKeys, hnone, pmf_norm]; rfl
  | i, hd :: tl, ht, hnone => by
    have hnone' : keys.lookup (i + 1 + tl.length) = none := by
      simpa only [List.length_cons,
        show i + (tl.length + 1) = i + 1 + tl.length by omega] using hnone
    simp only [List.cons_append, sampleTokenKeys]
    cases keys.lookup i <;>
      simp only [sampleTokenKeys_append cfg keys (i := i + 1) tl ht hnone', List.cons_append,
        pmf_norm]

private lemma sampleTokenKeys_extract (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ∀ {i tid : ℕ} (ts : List (IhatSimToken C)),
      i ≤ tid → tid < i + ts.length → keys.lookup tid = none →
      sampleTokenKeys cfg keys i ts =
        cfg.nfKeyGen.eval.bind fun k => sampleTokenKeys cfg ((tid, k) :: keys) i ts
  | _, _, [], _, hlt, _ => by simp only [List.length_nil, Nat.add_zero] at hlt; omega
  | i, tid, hd :: tl, hle, hlt, hnone => by
    by_cases heq : i = tid
    · subst heq
      have hc (k : C.NfKey) : sampleTokenKeys cfg ((i, k) :: keys) (i + 1) tl =
          sampleTokenKeys cfg keys (i + 1) tl :=
        sampleTokenKeys_congr cfg tl fun j hj => by
          rw [List.lookup_cons_eq_ite]; exact ite_eq_right (by omega)
      simp only [sampleTokenKeys, hnone, List.lookup_cons_eq_ite, ↓reduceIte, hc]
    · have ih := sampleTokenKeys_extract cfg keys (i := i + 1) tl (by omega)
        (by simp only [List.length_cons] at hlt; omega) hnone
      simp only [sampleTokenKeys, List.lookup_cons_eq_ite, heq, ↓reduceIte]
      cases keys.lookup i with
      | some _ => rw [ih]; simp only [pmf_norm]
      | none => simp only [ih, pmf_norm]; exact PMF.bind_comm _ _ _

private lemma jointPrfReal_keys_lt [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (sp : IhatUnlinkSimState C × PrfCache C)
    (hinv : ∀ p ∈ sp.2.keys, p.1 < sp.1.tokens.length)
    (res : IHAT.unlinkReply (ihatTypes C) q) (sp' : IhatUnlinkSimState C × PrfCache C)
    (hsupp : (res, sp') ∈ (jointPrfOracle cfg dummyMsg false b q sp).support) :
    ∀ p ∈ sp'.2.keys, p.1 < sp'.1.tokens.length := by
  have heval {tid len : ℕ} (hlt : tid < len) {arg : IhatDeriveArg C.Context}
      {pst pst' : PrfCache C} {nf : C.Nullifier} (h : ∀ p ∈ pst.keys, p.1 < len)
      (hs : (nf, pst') ∈ (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid arg pst).eval.support) :
      ∀ p ∈ pst'.keys, p.1 < len := by
    dsimp only [PRF.evalRealSlot] at hs
    cases hlu : pst.keys.lookup tid <;> simp only [hlu] at hs <;> supp_cases hs
    · exact fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hlt) (h p)
    · exact h
  dsimp only [jointPrfOracle] at hsupp
  supp_cases hsupp with ⟨⟨⟨_, s'⟩, p'⟩, hstep, _, rfl⟩
  refine ihatUnlinkSimStep_stateT_preserve cfg b
    (fun s pst => ∀ p ∈ pst.keys, p.1 < s.tokens.length) hinv hstep
    (fun _ _ _ _ _ _ _ _ _ h1 h2 h3 => by
      simp only [stateT_pmf_pure, stateT_pmf_lift] at h1 h2 h3
      supp_cases h1; supp_cases h2; supp_cases h3; exact hinv)
    (fun _ _ _ _ => ⟨fun _ p hp => by
        simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt (hinv p hp),
      fun _ => hinv⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ htok _ h1 h2 => by
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_pmf_lift] at h1 h2; supp_cases h2
      have hk := heval (List.getElem?_eq_some_iff.mp htok).1 hinv h1
      exact ⟨fun _ => hk, fun _ _ => hk⟩)
    (fun tid0 tid1 _ _ _ _ _ _ _ _ h0 h1 _ => ⟨hinv, fun _ _ _ _ _ hd hr => by
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_pmf_lift] at hd hr; supp_cases hr
      have hlt : (if b then tid1 else tid0) < sp.1.tokens.length := by
        cases b <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1
      exact heval hlt hinv hd⟩)

private lemma materializeKeys_prove_step (cfg : IhatConfig C)
    (sp : IhatUnlinkSimState C × PrfCache C) (stPost : IhatUnlinkSimState C)
    {tid : ℕ} {ht : IhatSimToken C} (htok : sp.1.tokens[tid]? = some ht)
    (params : IHAT.RedeemParams (ihatTypes C)) (showIdx : ℕ) :
    (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩ sp.2).eval.bind
      (fun p =>
        (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params p.1)).eval.bind fun pf =>
          (samplePendingKeys cfg sp.1.pending).bind fun ps =>
            (sampleTokenKeys cfg p.2.keys 0 sp.1.tokens).map fun ts' =>
              (some (⟨p.1, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
                { stPost with pending := ps, tokens := ts' })) =
      (samplePendingKeys cfg sp.1.pending).bind fun ps =>
        (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts' =>
          let nf := cfg.deriveEval (ts'[tid]?.map IhatSimToken.nfKey |>.getD ht.nfKey)
            ⟨params.ctxRed, showIdx⟩
          (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params nf)).eval.bind fun pf =>
            PMF.pure (some (⟨nf, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
              { stPost with pending := ps, tokens := ts' }) := by
  let body (nf : C.Nullifier) (ts' : List (IhatSimToken C)) :
      PMF (Option (IhatRedeemRequest C.Nullifier C.RedeemProof) × IhatUnlinkSimState C) :=
    (samplePendingKeys cfg sp.1.pending).bind fun ps =>
      (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params nf)).eval.bind fun pf =>
        PMF.pure (some (⟨nf, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
          { stPost with pending := ps, tokens := ts' })
  have hL : (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩
      sp.2).eval.bind (fun p =>
        (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params p.1)).eval.bind fun pf =>
          (samplePendingKeys cfg sp.1.pending).bind fun ps =>
            (sampleTokenKeys cfg p.2.keys 0 sp.1.tokens).map fun ts' =>
              (some (⟨p.1, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
                { stPost with pending := ps, tokens := ts' })) =
      (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩ sp.2).eval.bind
        fun (nf, pst') => (sampleTokenKeys cfg pst'.keys 0 sp.1.tokens).bind (body nf) := by
    refine congrArg _ (funext fun ⟨nf, pst'⟩ => ?_)
    dsimp only [body]; pmf_swap with pf ps ts'; rfl
  have hder : (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩
      sp.2).eval.bind (fun (nf, pst') =>
        (sampleTokenKeys cfg pst'.keys 0 sp.1.tokens).bind (body nf)) =
      (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts' =>
        body (cfg.deriveEval (ts'[tid]?.map IhatSimToken.nfKey |>.getD ht.nfKey)
          ⟨params.ctxRed, showIdx⟩) ts' := by
    have hlt := (List.getElem?_eq_some_iff.mp htok).1
    cases hlu : sp.2.keys.lookup tid with
    | some k =>
      simp only [PRF.evalRealSlot, hlu, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_
      obtain ⟨ht', hget, _, _, _, _, _, hnf⟩ := sampleTokenKeys_getElem?_some cfg hts' htok
      simp only [hget, Option.map_some, Option.getD_some, hnf k hlu]
    | none =>
      rw [sampleTokenKeys_extract cfg sp.2.keys sp.1.tokens (Nat.zero_le _)
        (by simpa only [Nat.zero_add] using hlt) hlu]
      simp only [PRF.evalRealSlot, hlu, pmf_norm]
      refine congrArg _ (funext fun k =>
        Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_)
      obtain ⟨ht', hget, _, _, _, _, _, hnf⟩ := sampleTokenKeys_getElem?_some cfg hts' htok
      simp only [hget, Option.map_some, Option.getD_some,
        hnf k (by simp only [List.lookup_cons_eq_ite, ↓reduceIte])]
  refine (hL.trans hder).trans ?_
  dsimp only [body]; exact PMF.bind_comm _ _ _

private lemma materializeKeys_pure [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    {q : IHAT.UnlinkQuery (ihatTypes C)} (sp : IhatUnlinkSimState C × PrfCache C)
    {r : IHAT.unlinkReply (ihatTypes C) q} (s' : IhatUnlinkSimState C)
    (hp : s'.pending = sp.1.pending) (ht : s'.tokens = sp.1.tokens)
    (h : ∀ ps ts', ts' ∈ (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).support →
      PMF.pure (r, { s' with pending := ps, tokens := ts' }) =
        hideOracle cfg dummyMsg true b q { sp.1 with pending := ps, tokens := ts' }) :
    (materializeKeys cfg (s', sp.2)).map (r, ·) =
      (materializeKeys cfg sp).bind (hideOracle cfg dummyMsg true b q) := by
  simp only [materializeKeys, hp, ht, pmf_norm]
  exact congrArg _ (funext fun ps =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => h ps ts' hts')

private lemma materializeKeys_step [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (sp : IhatUnlinkSimState C × PrfCache C)
    (hinv : ∀ p ∈ sp.2.keys, p.1 < sp.1.tokens.length) :
    (jointPrfOracle cfg dummyMsg false b q sp).bind
        (fun (a, sp') => (materializeKeys cfg sp').map (a, ·)) =
      (materializeKeys cfg sp).bind (hideOracle cfg dummyMsg true b q) := by
  cases q with
  | issueStart pk ctxIss =>
    simp only [jointPrfOracle, hideOracle, ihatUnlinkSimStep, stateT_pmf_bind, stateT_pmf_lift,
      stateT_pmf_pure, materializeKeys, samplePendingKeys_append, pmf_norm]
    let comPf : PMF (C.Opening × C.IssueProof) := cfg.mint.com.openSample.eval.bind fun r =>
      (cfg.mint.issueProof.simProve ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩).eval.map (r, ·)
    let mk (n : ℕ) (ps : List (Option (IhatUnlinkSimPending C))) (ts : List (IhatSimToken C))
        (nfKey : C.NfKey) (rp : C.Opening × C.IssueProof) :
        (ℕ × IhatIssueRequest C.Com C.IssueProof) × IhatUnlinkSimState C :=
      ((n, ⟨cfg.mint.com.eval dummyMsg rp.1, rp.2⟩),
        { sp.1 with
          pending := ps ++ [some ⟨0, pk, ctxIss, nfKey, cfg.mint.com.eval dummyMsg rp.1⟩],
          tokens := ts })
    have hL : (cfg.mint.com.openSample.eval.bind fun r =>
        (cfg.mint.issueProof.simProve ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩).eval.bind fun pf =>
          (samplePendingKeys cfg sp.1.pending).bind fun ps =>
            cfg.nfKeyGen.eval.bind fun nfKey =>
              (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).map fun ts =>
                mk sp.1.pending.length ps ts nfKey (r, pf)) =
        comPf.bind fun rp => (samplePendingKeys cfg sp.1.pending).bind fun ps =>
          cfg.nfKeyGen.eval.bind fun nfKey =>
            (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts =>
              PMF.pure (mk sp.1.pending.length ps ts nfKey rp) := by
      simp only [comPf, PMF.map, Function.comp_def, pmf_norm]
    have hR : (samplePendingKeys cfg sp.1.pending).bind (fun ps =>
        (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts =>
          cfg.nfKeyGen.eval.bind fun nfKey => comPf.bind fun rp =>
            PMF.pure (mk ps.length ps ts nfKey rp)) =
        (samplePendingKeys cfg sp.1.pending).bind fun ps =>
          (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts =>
            cfg.nfKeyGen.eval.bind fun nfKey =>
              cfg.mint.com.openSample.eval.bind fun r =>
                (cfg.mint.issueProof.simProve
                    ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩).eval.bind fun pf =>
                  PMF.pure (mk ps.length ps ts nfKey (r, pf)) := by
      simp only [comPf, pmf_norm]
    have hsw : comPf.bind (fun rp => (samplePendingKeys cfg sp.1.pending).bind fun ps =>
          cfg.nfKeyGen.eval.bind fun nfKey =>
            (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts =>
              PMF.pure (mk sp.1.pending.length ps ts nfKey rp)) =
        (samplePendingKeys cfg sp.1.pending).bind fun ps =>
          (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts =>
            cfg.nfKeyGen.eval.bind fun nfKey => comPf.bind fun rp =>
              PMF.pure (mk sp.1.pending.length ps ts nfKey rp) := by
      pmf_swap with rp ps nfKey ts; simp only [pmf_norm]
    refine hL.trans ((hsw.trans (Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => by
      simp only [(samplePendingKeys_support cfg hps).1])).trans hR)
  | issueFinish pid resp =>
    dsimp only [jointPrfOracle, hideOracle, ihatUnlinkSimStep, materializeKeys]
    cases hp : sp.1.pending[pid]? with
    | none =>
      simp only [stateT_pmf_pure, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps =>
        congrArg _ (funext fun ts => ?_)
      have hg := (samplePendingKeys_support cfg hps).2 pid
      rw [hp] at hg
      have hp' : ps[pid]? = none := by
        cases h : ps[pid]? with
        | none => rfl
        | some _ => simp only [h, Option.map_some, Option.map_none] at hg; exact nomatch hg
      simp only [hideOracle, ihatUnlinkSimStep, hp', pmf_norm]
    | some pend? => cases pend? with
      | none =>
        simp only [stateT_pmf_pure, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps =>
          congrArg _ (funext fun ts => ?_)
        have hg := (samplePendingKeys_support cfg hps).2 pid
        rw [hp] at hg
        have hp' : ps[pid]? = some none := by
          cases h : ps[pid]? with
          | none => simp only [h, Option.map_none, Option.map_some] at hg; exact nomatch hg
          | some o => cases o with
            | none => rfl
            | some _ => simp only [h, Option.map_some, Option.map_none, Option.some.injEq] at hg
                        exact nomatch hg
        simp only [hideOracle, ihatUnlinkSimStep, hp', pmf_norm]
      | some pend =>
        have hplt := (List.getElem?_eq_some_iff.mp hp).1
        have hnoneKey : sp.2.keys.lookup sp.1.tokens.length = none := by
          cases hlu : sp.2.keys.lookup sp.1.tokens.length with
          | none => rfl
          | some k =>
            obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hlu
            exact absurd (hinv _ (hEq ▸ List.mem_append_cons_self)) (Nat.lt_irrefl _)
        have hsetLem (ps : List (Option (IhatUnlinkSimPending C)))
            (hps : ps ∈ (samplePendingKeys cfg (sp.1.pending.set pid none)).support) :
            pid < ps.length ∧ ∀ x, (ps.set pid x).set pid none = ps := by
          have hg := (samplePendingKeys_support cfg hps).2 pid
          rw [List.getElem?_set_self hplt] at hg
          have hpsNone : ps[pid]? = some none := by
            cases h : ps[pid]? with
            | none => simp only [h, Option.map_none, Option.map_some] at hg; exact nomatch hg
            | some o => cases o with
              | none => rfl
              | some _ => simp only [h, Option.map_some, Option.map_none, Option.some.injEq] at hg
                          exact nomatch hg
          obtain ⟨hlt', hpsEq⟩ := List.getElem?_eq_some_iff.mp hpsNone
          exact ⟨hlt', fun x => by rw [List.set_set, ← hpsEq, List.set_getElem_self]⟩
        rw [samplePendingKeys_split cfg sp.1.pending hp]
        cases hver : cfg.mint.sig.verify pend.pk (cfg.mint.tag pend.c pend.ctxIss) resp with
        | true =>
          simp only [hver, ↓reduceIte, stateT_pmf_pure,
            sampleTokenKeys_append cfg sp.2.keys (i := 0) sp.1.tokens _
              (by simpa only [Nat.zero_add] using hnoneKey), pmf_norm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
          obtain ⟨hlt', hsetId⟩ := hsetLem ps hps
          let out (ts : List (IhatSimToken C)) (k : C.NfKey) : Option ℕ × IhatUnlinkSimState C :=
            (some sp.1.tokens.length,
              { sp.1 with
                pending := ps,
                tokens := ts ++ [⟨pend.cid, pend.pk, pend.ctxIss, k, pend.c, resp⟩] })
          have hsw : (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind (fun ts =>
                cfg.nfKeyGen.eval.map fun k => out ts k) =
              cfg.nfKeyGen.eval.bind fun k =>
                (sampleTokenKeys cfg sp.2.keys 0 sp.1.tokens).bind fun ts =>
                  PMF.pure (out ts k) := by
            pmf_swap with ts k; rfl
          refine hsw.trans (congrArg _ (funext fun k =>
            Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_))
          have htsLen := (sampleTokenKeys_support cfg sp.2.keys hts).1
          simp only [hideOracle, ihatUnlinkSimStep, out, List.getElem?_set_self hlt', hver,
            ↓reduceIte, hsetId, htsLen, pmf_norm]
        | false =>
          simp only [hver, Bool.false_eq_true, ↓reduceIte, stateT_pmf_pure, pmf_norm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
          obtain ⟨hlt', hsetId⟩ := hsetLem ps hps
          simp only [hideOracle, ihatUnlinkSimStep, List.getElem?_set_self hlt', hver,
            Bool.false_eq_true, ↓reduceIte, hsetId, pmf_norm, PMF.bind_const]
          rfl
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [jointPrfOracle, ihatUnlinkSimStep]
    cases htok : sp.1.tokens[tid]? with
    | none =>
      simp only [stateT_pmf_pure, pmf_norm]
      refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
      simp only [hideOracle, ihatUnlinkSimStep, sampleTokenKeys_getElem?_none cfg hts' htok,
        pmf_norm]
    | some ht =>
      cases hcol : IHAT.collidesWithChallenge sp.1.chalQueries tid ctxRed showIndex with
      | true =>
        simp only [↓reduceIte, stateT_pmf_pure, pmf_norm]
        refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
        obtain ⟨ht', h2, _⟩ := sampleTokenKeys_getElem?_some cfg hts' htok
        simp only [hideOracle, ihatUnlinkSimStep, h2, hcol, ↓reduceIte, pmf_norm]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hok
          simp only [stateT_pmf_pure, pmf_norm]
          refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
          obtain ⟨ht', h2, _, _, hctx, _, _, _⟩ := sampleTokenKeys_getElem?_some cfg hts' htok
          simp only [hideOracle, ihatUnlinkSimStep, h2, hcol, hctx, hok, Bool.false_eq_true,
            ↓reduceIte, pmf_norm]
        · rename_i hok
          cases hidx : List.findLastMatchIdx? (fun pk =>
              cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
          | none =>
            simp only [stateT_pmf_pure, pmf_norm]
            refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
            obtain ⟨ht', h2, _, _, hctx, hc, hsig, _⟩ := sampleTokenKeys_getElem?_some cfg hts' htok
            simp only [hideOracle, ihatUnlinkSimStep, h2, hcol, hctx, hok, hc, hsig, hidx,
              Bool.false_eq_true, ↓reduceIte, pmf_norm]
          | some idx =>
            simp only [materializeKeys, stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure,
              pmf_norm]
            let stN := { sp.1 with normQueries := ⟨tid, ctxRed, showIndex⟩ :: sp.1.normQueries }
            refine (materializeKeys_prove_step cfg sp stN htok
                ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ showIndex).trans
              (congrArg _ (funext fun ps =>
                Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_))
            obtain ⟨ht', h2, _, _, hctx, hc, hsig, _⟩ := sampleTokenKeys_getElem?_some cfg hts' htok
            simp only [hideOracle, ihatUnlinkSimStep, stN, h2, hcol, hctx, hok, hc, hsig, hidx,
              Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, pmf_norm]
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [jointPrfOracle, ihatUnlinkSimStep]
    cases h0 : sp.1.tokens[tid0]? with
    | none =>
      simp only [stateT_pmf_pure, pmf_norm]
      refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
      simp only [hideOracle, ihatUnlinkSimStep, sampleTokenKeys_getElem?_none cfg hts' h0, pmf_norm]
    | some ht0 => cases h1 : sp.1.tokens[tid1]? with
      | none =>
        simp only [stateT_pmf_pure, pmf_norm]
        refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
        obtain ⟨ht0', h0', _⟩ := sampleTokenKeys_getElem?_some cfg hts' h0
        simp only [hideOracle, ihatUnlinkSimStep, h0', sampleTokenKeys_getElem?_none cfg hts' h1,
          pmf_norm]
      | some ht1 =>
        simp only [chalAdmBool_eq]
        rcases (Bool.eq_false_or_eq_true (chalAdmBool sp.1 ht0 ht1 tid0 tid1 anchors ctxRed
            showIndex0 showIndex1 maxShows)).symm with hadm | hadm
        · simp only [hadm, Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
          refine materializeKeys_pure cfg dummyMsg b sp sp.1 rfl rfl fun _ _ hts' => ?_
          obtain ⟨ht0', h0', _, hpk0, hctx0, _, _, _⟩ := sampleTokenKeys_getElem?_some cfg hts' h0
          obtain ⟨ht1', h1', _, hpk1, hctx1, _, _, _⟩ := sampleTokenKeys_getElem?_some cfg hts' h1
          simp only [hideOracle, ihatUnlinkSimStep, h0', h1', hpk0, hctx0, hpk1, hctx1,
            chalAdmBool_eq, hadm, Bool.not_false, ↓reduceIte, pmf_norm]
        · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let stC := { sp.1 with
            chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: sp.1.chalQueries }
          cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
          · simp only [Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
            refine materializeKeys_pure cfg dummyMsg b sp stC rfl rfl fun _ _ hts' => ?_
            obtain ⟨ht0', h0', _, hpk0, hctx0, _, _, _⟩ := sampleTokenKeys_getElem?_some cfg hts' h0
            obtain ⟨ht1', h1', _, hpk1, hctx1, _, _, _⟩ := sampleTokenKeys_getElem?_some cfg hts' h1
            simp only [hideOracle, ihatUnlinkSimStep, stC, h0', h1', hpk0, hctx0, hpk1, hctx1,
              chalAdmBool_eq, hadm, hcaps, Bool.not_true, Bool.false_eq_true, Bool.not_false,
              ↓reduceIte, pmf_norm]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have htok : sp.1.tokens[if b then tid1 else tid0]? = some (if b then ht1 else ht0) := by
              cases b <;> assumption
            cases hidx : List.findLastMatchIdx? (sigPred cfg (if b then ht1 else ht0)) anchors
            · simp only [stateT_pmf_pure, pmf_norm]
              refine materializeKeys_pure cfg dummyMsg b sp stC rfl rfl fun _ _ hts' => ?_
              obtain ⟨ht0', h0', _, hpk0, hctx0, hc0, hsig0, _⟩ :=
                sampleTokenKeys_getElem?_some cfg hts' h0
              obtain ⟨ht1', h1', _, hpk1, hctx1, hc1, hsig1, _⟩ :=
                sampleTokenKeys_getElem?_some cfg hts' h1
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx <;>
                simp only [hideOracle, ihatUnlinkSimStep, stC, h0', h1', hpk0, hctx0, hc0, hsig0,
                  hpk1, hctx1, hc1, hsig1, chalAdmBool_eq, hadm, hcaps, hidx, Bool.false_eq_true,
                  Bool.not_true, ↓reduceIte, pmf_norm]
            · simp only [materializeKeys, stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure,
                pmf_norm]
              refine (materializeKeys_prove_step cfg sp stC htok
                  ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
                  (if b then showIndex1 else showIndex0)).trans (congrArg _ (funext fun ps =>
                Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_))
              obtain ⟨ht0', h0', _, hpk0, hctx0, hc0, hsig0, _⟩ :=
                sampleTokenKeys_getElem?_some cfg hts' h0
              obtain ⟨ht1', h1', _, hpk1, hctx1, hc1, hsig1, _⟩ :=
                sampleTokenKeys_getElem?_some cfg hts' h1
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx <;>
                simp only [hideOracle, ihatUnlinkSimStep, stC, h0', h1', hpk0, hctx0, hc0, hsig0,
                  hpk1, hctx1, hc1, hsig1, chalAdmBool_eq, hadm, hcaps, hidx, Bool.false_eq_true,
                  Bool.not_true, ↓reduceIte, Option.map_some, Option.getD_some, pmf_norm]

/-- Exact `PMF` equality linking the `true` commitment-hiding hybrid (`H₂`) of `ihatUnlinkHideProg`
to the real (`false`) multi-key lazy PRF experiment of `ihatUnlinkPrfProg`. -/
theorem IhatUnlink.eval_hideProg_true_eq_prfReal [DecidableEq C.Context] [DecidableEq C.Com]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => ihatUnlinkHideProg cfg dummyMsg A) true).eval =
      (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfProg cfg dummyMsg Q A) false).eval := by
  rw [eval_multiCommit_hideProg, eval_multiKeyPrf_eq_joint cfg dummyMsg A hQ false]
  refine congrArg bitGame (funext fun b => ?_)
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (jointPrfOracle cfg dummyMsg false b) (hideOracle cfg dummyMsg true b)
    (materializeKeys cfg)
    (fun sp => ∀ p ∈ sp.2.keys, p.1 < sp.1.tokens.length)
    (jointPrfReal_keys_lt cfg dummyMsg b)
    (materializeKeys_step cfg dummyMsg b)
    A (⟨[], [], [], []⟩, ⟨[], []⟩) (fun _ h => nomatch h)
  simpa only [materializeKeys, samplePendingKeys, sampleTokenKeys, pmf_norm] using hsim.symm

/-! ### 3. Hop `H₃ = uniform Bool`: ideal multi-key PRF challenge-bit independence -/

private abbrev KeyTuple (C : IhatCarriers) : Type := ℕ × C.Context × ℕ

private def chalKey (b : Bool) (r : IHAT.UnlinkChalRecord (ihatTypes C)) : KeyTuple C :=
  if b then (r.tid1, r.ctxRed, r.showIndex1) else (r.tid0, r.ctxRed, r.showIndex0)

private def normKey (n : IHAT.UnlinkNormRecord (ihatTypes C)) : KeyTuple C :=
  (n.tid, n.ctxRed, n.showIndex)

private noncomputable def fnCacheStep [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (k : KeyTuple C) (cache : KeyTuple C → Option C.Nullifier) :
    PMF (C.Nullifier × (KeyTuple C → Option C.Nullifier)) :=
  match cache k with
  | some y => PMF.pure (y, cache)
  | none => (PMF.uniformOfFintype C.Nullifier).map fun y => (y, Function.update cache k (some y))

private noncomputable def fnCacheOracle [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C))
    (sc : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier)) :
    PMF (IHAT.unlinkReply (ihatTypes C) q ×
      (IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier))) :=
  (ihatUnlinkSimStep (m := StateT (KeyTuple C → Option C.Nullifier) PMF) cfg b
      (pure dummyMsg.nfKey)
      (fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
        (0, cfg.mint.com.eval dummyMsg r)))
      (fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
      (fun tid _ arg => fnCacheStep (tid, arg.ctxRed, arg.showIndex))
      (fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
      q sc.1 sc.2).map fun ⟨⟨r, s'⟩, c'⟩ => (r, s', c')

private def cacheOfPrf [DecidableEq C.Context] (pst : PrfCache C) :
    KeyTuple C → Option C.Nullifier :=
  fun ⟨s, c, i⟩ => ((pst.caches.lookup s).getD []).lookup ⟨c, i⟩

private lemma jointIdeal_map_to_fnCache [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (sp : IhatUnlinkSimState C × PrfCache C) :
    (jointPrfOracle cfg dummyMsg true b q sp).map (fun (a, sp') => (a, sp'.1, cacheOfPrf sp'.2)) =
      fnCacheOracle cfg dummyMsg b q (sp.1, cacheOfPrf sp.2) := by
  have hslot (slot : ℕ) (arg : IhatDeriveArg C.Context) (pst : PrfCache C) :
      (PRF.evalIdealSlot slot arg pst).eval.map (fun (nf, pst') => (nf, cacheOfPrf pst')) =
        fnCacheStep (slot, arg.ctxRed, arg.showIndex) (cacheOfPrf pst) := by
    simp only [PRF.evalIdealSlot, fnCacheStep, cacheOfPrf]
    cases ((pst.caches.lookup slot).getD []).lookup arg with
    | some _ => simp only [pmf_norm]
    | none =>
      simp only [pmf_norm, ProbComp.eval_uniform]
      refine congrArg _ (funext fun y =>
        congrArg PMF.pure (Prod.ext rfl (funext fun ⟨s, c, i⟩ => ?_)))
      by_cases hs : s = slot
      · subst hs; rcases arg with ⟨cr, si⟩
        simp only [cacheOfPrf, List.lookup_cons_eq_ite, ↓reduceIte, Option.getD_some,
          Function.update_apply, Prod.mk.injEq, true_and, IhatDeriveArg.mk.injEq]
      · have hfilt : (pst.caches.filter fun p => p.1 != slot).lookup s = pst.caches.lookup s := by
          rw [List.lookup_eq_map_find?, List.lookup_eq_map_find?, List.find?_filter]
          congr 2; funext ⟨k, _⟩
          exact Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
            exact ⟨And.right, fun h => ⟨h ▸ hs, h⟩⟩)
        simp only [cacheOfPrf, List.lookup_cons_eq_ite, hs, ↓reduceIte, hfilt,
          Function.update_apply, Prod.mk.injEq, false_and]
  have hbind {α β : Type} {x₁ : StateT (PrfCache C) PMF α}
      {x₂ : StateT (KeyTuple C → Option C.Nullifier) PMF α}
      {g₁ : α → StateT (PrfCache C) PMF β}
      {g₂ : α → StateT (KeyTuple C → Option C.Nullifier) PMF β} {t₀ : PrfCache C}
      (hx : (x₁ t₀).map (fun (a, t') => (a, cacheOfPrf t')) = x₂ (cacheOfPrf t₀))
      (hg : ∀ a t', (g₁ a t').map (fun (u, t'') => (u, cacheOfPrf t'')) = g₂ a (cacheOfPrf t')) :
      ((x₁ >>= g₁) t₀).map (fun (u, t'') => (u, cacheOfPrf t'')) = (x₂ >>= g₂) (cacheOfPrf t₀) := by
    change ((x₁ t₀).bind fun p => g₁ p.1 p.2).map _ = (x₂ (cacheOfPrf t₀)).bind fun p => g₂ p.1 p.2
    rw [← hx, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun p => hg p.1 p.2)
  dsimp only [jointPrfOracle, fnCacheOracle]
  simp only [↓reduceIte]
  suffices hsub :
      (ihatUnlinkSimStep (m := StateT (PrfCache C) PMF) cfg b
          (pure dummyMsg.nfKey)
          (fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
            (0, cfg.mint.com.eval dummyMsg r)))
          (fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
          (fun tid _ arg pst => (PRF.evalIdealSlot tid arg pst).eval)
          (fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
          q sp.1 sp.2).map (fun (a, t') => (a, cacheOfPrf t')) =
        ihatUnlinkSimStep (m := StateT (KeyTuple C → Option C.Nullifier) PMF) cfg b
          (pure dummyMsg.nfKey)
          (fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
            (0, cfg.mint.com.eval dummyMsg r)))
          (fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
          (fun tid _ arg => fnCacheStep (tid, arg.ctxRed, arg.showIndex))
          (fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
          q sp.1 (cacheOfPrf sp.2) by
    rw [← hsub, PMF.map_comp, PMF.map_comp]; rfl
  cases q with
  | issueStart pk ctxIss =>
    refine hbind (PMF.pure_map _ _) fun _ t₁ =>
      hbind (by simp only [StateT.lift, pmf_norm]) fun _ t₂ =>
        hbind (by simp only [StateT.lift, pmf_norm]) fun _ _ => PMF.pure_map _ _
  | issueFinish pid resp =>
    dsimp only [ihatUnlinkSimStep]
    cases sp.1.pending[pid]? with
    | none => exact PMF.pure_map _ _
    | some o => cases o with
      | none => exact PMF.pure_map _ _
      | some _ => dsimp only; split <;> exact PMF.pure_map _ _
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases sp.1.tokens[tid]? with
    | none => exact PMF.pure_map _ _
    | some ht =>
      dsimp only; split
      · exact PMF.pure_map _ _
      · split
        · exact PMF.pure_map _ _
        · cases List.findLastMatchIdx? _ anchors with
          | none => exact PMF.pure_map _ _
          | some _ =>
            exact hbind (hslot _ _ sp.2) fun _ t₁ =>
              hbind (by simp only [StateT.lift, pmf_norm]) fun pf? _ => by
                cases pf? <;> exact PMF.pure_map _ _
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases sp.1.tokens[tid0]? with
    | none => exact PMF.pure_map _ _
    | some ht0 => cases sp.1.tokens[tid1]? with
      | none => exact PMF.pure_map _ _
      | some ht1 =>
        dsimp only; split
        · exact PMF.pure_map _ _
        · split
          · exact PMF.pure_map _ _
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact PMF.pure_map _ _
            | some _ =>
              exact hbind (hslot _ _ sp.2) fun _ t₁ =>
                hbind (by simp only [StateT.lift, pmf_norm]) fun pf? _ => by
                  cases pf? <;> exact PMF.pure_map _ _

private structure FnCacheInv (cfg : IhatConfig C)
    (sc : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier)) : Prop where
  tokens_ok : ∀ ht ∈ sc.1.tokens,
    cfg.mint.sig.verify ht.pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig = true
  disjoint : ∀ n ∈ sc.1.normQueries, ∀ r ∈ sc.1.chalQueries,
    normKey n ≠ chalKey false r ∧ normKey n ≠ chalKey true r
  pattern : ∀ r₁ ∈ sc.1.chalQueries, ∀ r₂ ∈ sc.1.chalQueries,
    chalKey false r₁ = chalKey false r₂ ↔ chalKey true r₁ = chalKey true r₂
  supp : ∀ k, (sc.2 k).isSome →
    (∃ n ∈ sc.1.normQueries, normKey n = k) ∨ (∃ r ∈ sc.1.chalQueries, chalKey false r = k)

private def flipCache [DecidableEq C.Context]
    (sc : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier)) :
    IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier) :=
  (sc.1, fun k =>
    match sc.1.chalQueries.find? fun r => decide (chalKey true r = k) with
    | some r => sc.2 (chalKey false r)
    | none => if sc.1.normQueries.any fun n => decide (normKey n = k) then sc.2 k else none)

omit [DecidableEq C.PK] in
private lemma flipCache_fst [DecidableEq C.Context]
    (sc : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier)) :
    (flipCache sc).1 = sc.1 := rfl

omit [DecidableEq C.PK] in
private lemma not_collides_keys [DecidableEq C.Context]
    {chals : List (IHAT.UnlinkChalRecord (ihatTypes C))}
    {tid : ℕ} {ctxRed : C.Context} {showIndex : ℕ}
    (hcol : IHAT.collidesWithChallenge chals tid ctxRed showIndex = false)
    {r : IHAT.UnlinkChalRecord (ihatTypes C)} (hr : r ∈ chals) :
    (tid, ctxRed, showIndex) ≠ chalKey false r ∧ (tid, ctxRed, showIndex) ≠ chalKey true r := by
  have hf := List.any_eq_false.mp hcol r hr
  simp only [decide_eq_true_eq, not_or] at hf
  exact ⟨fun h => hf.1 (by cases h; exact ⟨rfl, rfl, rfl⟩),
    fun h => hf.2 (by cases h; exact ⟨rfl, rfl, rfl⟩)⟩

omit [DecidableEq C.PK] in
private lemma chalKey_iff_of_pattern [DecidableEq C.Context]
    {chals : List (IHAT.UnlinkChalRecord (ihatTypes C))}
    {tid0 tid1 : ℕ} {ctxRed : C.Context} {showIndex0 showIndex1 : ℕ}
    (hpat : IHAT.preservesChallengePattern chals tid0 tid1 ctxRed showIndex0 showIndex1 = true)
    {r : IHAT.UnlinkChalRecord (ihatTypes C)} (hr : r ∈ chals) :
    chalKey false (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
        IHAT.UnlinkChalRecord (ihatTypes C)) = chalKey false r ↔
    chalKey true (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
        IHAT.UnlinkChalRecord (ihatTypes C)) = chalKey true r := by
  have hp := List.all_eq_true.mp hpat r hr
  simp only [decide_eq_true_eq] at hp
  simpa only [chalKey, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] using hp

private lemma fnCacheInv_preserve [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (q : IHAT.UnlinkQuery (ihatTypes C))
    (sc : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier)) (hinv : FnCacheInv cfg sc)
    (res : IHAT.unlinkReply (ihatTypes C) q)
    (sc' : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier))
    (hsupp : (res, sc') ∈ (fnCacheOracle cfg dummyMsg false q sc).support) :
    FnCacheInv cfg sc' := by
  dsimp only [fnCacheOracle] at hsupp
  supp_cases hsupp with ⟨⟨⟨_, s'⟩, c'⟩, hstep, _, rfl⟩
  refine ihatUnlinkSimStep_stateT_preserve cfg false (fun s c => FnCacheInv cfg (s, c)) hinv hstep
    (fun _ _ _ _ _ _ _ _ _ h1 h2 h3 => by
      simp only [stateT_pmf_pure, stateT_pmf_lift] at h1 h2 h3
      supp_cases h1; supp_cases h2; supp_cases h3
      exact ⟨hinv.tokens_ok, hinv.disjoint, hinv.pattern, hinv.supp⟩)
    (fun _ _ _ _ => ⟨fun hv => ⟨fun ht hht => (List.mem_append.mp hht).elim (hinv.tokens_ok ht)
        fun h => by cases List.mem_singleton.mp h; exact hv,
        hinv.disjoint, hinv.pattern, hinv.supp⟩,
      fun _ => ⟨hinv.tokens_ok, hinv.disjoint, hinv.pattern, hinv.supp⟩⟩)
    (fun tid _ ctxRed _ showIndex _ _ _ _ _ _ _ _ hcol h1 h2 => by
      simp only [stateT_pmf_lift] at h2; supp_cases h2
      refine ⟨(fun h => nomatch h), fun _ _ => ⟨hinv.tokens_ok, fun n hn r hr =>
        (List.mem_cons.mp hn).elim (fun h => h ▸ not_collides_keys hcol hr)
          (fun h => hinv.disjoint n h r hr), hinv.pattern, fun k hk => ?_⟩⟩
      dsimp only [fnCacheStep] at h1
      cases hc : sc.2 (tid, ctxRed, showIndex) <;> simp only [hc] at h1 <;> supp_cases h1
      · by_cases hkeq : k = (tid, ctxRed, showIndex)
        · exact Or.inl ⟨⟨tid, ctxRed, showIndex⟩, List.mem_cons_self, hkeq.symm⟩
        · dsimp only at hk; rw [Function.update_of_ne hkeq] at hk
          exact (hinv.supp k hk).elim (fun ⟨n, hn, h⟩ => Or.inl ⟨n, List.mem_cons_of_mem _ hn, h⟩)
            Or.inr
      · exact (hinv.supp k hk).elim (fun ⟨n, hn, h⟩ => Or.inl ⟨n, List.mem_cons_of_mem _ hn, h⟩)
          Or.inr)
    (fun tid0 tid1 _ ctxRed _ showIndex0 showIndex1 _ _ _ _ _ ha => by
      have hchal (c' : KeyTuple C → Option C.Nullifier)
          (hc : c' = sc.2 ∨
            ∃ nf, (nf, c') ∈ (fnCacheStep (tid0, ctxRed, showIndex0) sc.2).support) :
          FnCacheInv cfg
            ({ sc.1 with chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ ::
                sc.1.chalQueries }, c') := by
        let rNew : IHAT.UnlinkChalRecord (ihatTypes C) :=
          ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩
        refine ⟨hinv.tokens_ok, fun n hn r hr => ?_, fun r₁ hr₁ r₂ hr₂ => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨fun h => ha.not_norm0 (by rcases n with ⟨_, _, _⟩; cases h; exact hn),
              fun h => ha.not_norm1 (by rcases n with ⟨_, _, _⟩; cases h; exact hn)⟩
          · exact hinv.disjoint n hn r hr
        · rcases List.mem_cons.mp hr₁ with rfl | hr₁ <;> rcases List.mem_cons.mp hr₂ with rfl | hr₂
          · exact ⟨fun _ => rfl, fun _ => rfl⟩
          · exact chalKey_iff_of_pattern ha.pattern hr₂
          · exact ⟨fun h => ((chalKey_iff_of_pattern ha.pattern hr₁).mp h.symm).symm,
              fun h => ((chalKey_iff_of_pattern ha.pattern hr₁).mpr h.symm).symm⟩
          · exact hinv.pattern r₁ hr₁ r₂ hr₂
        · have hold : ∀ k', (sc.2 k').isSome →
              (∃ n ∈ sc.1.normQueries, normKey n = k') ∨
              (∃ r ∈ rNew :: sc.1.chalQueries, chalKey false r = k') := fun k' hk' =>
            (hinv.supp k' hk').elim Or.inl fun ⟨r, hr, h⟩ =>
              Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
          rcases hc with rfl | ⟨nf, hder⟩
          · exact hold k hk
          · dsimp only [fnCacheStep] at hder
            cases h0 : sc.2 (tid0, ctxRed, showIndex0) <;>
              simp only [h0] at hder <;> supp_cases hder
            · by_cases hkeq : k = (tid0, ctxRed, showIndex0)
              · exact Or.inr ⟨rNew, List.mem_cons_self, hkeq.symm⟩
              · dsimp only at hk; rw [Function.update_of_ne hkeq] at hk; exact hold k hk
            · exact hold k hk
      exact ⟨hchal sc.2 (Or.inl rfl), fun _ nf _ _ _ hd hr => by
        simp only [stateT_pmf_lift] at hr; supp_cases hr; exact hchal _ (Or.inr ⟨nf, hd⟩)⟩)

private lemma flipCache_step [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (q : IHAT.UnlinkQuery (ihatTypes C))
    (sc : IhatUnlinkSimState C × (KeyTuple C → Option C.Nullifier)) (hinv : FnCacheInv cfg sc) :
    (fnCacheOracle cfg dummyMsg false q sc).map (fun (a, sc') => (a, flipCache sc')) =
      fnCacheOracle cfg dummyMsg true q (flipCache sc) := by
  cases q with
  | issueStart pk ctxIss =>
    simp only [fnCacheOracle, ihatUnlinkSimStep, flipCache, stateT_pmf_bind, stateT_pmf_lift,
      stateT_pmf_pure, pmf_norm]
  | issueFinish pid resp =>
    dsimp only [fnCacheOracle, ihatUnlinkSimStep, flipCache]
    cases sc.1.pending[pid]? with
    | none => simp only [stateT_pmf_pure, pmf_norm]
    | some o => cases o with
      | none => simp only [stateT_pmf_pure, pmf_norm]
      | some _ => dsimp only; split <;> simp only [stateT_pmf_pure, pmf_norm]
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [fnCacheOracle, ihatUnlinkSimStep, flipCache_fst]
    cases sc.1.tokens[tid]? with
    | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
    | some ht =>
      dsimp only
      cases hcol : IHAT.collidesWithChallenge sc.1.chalQueries tid ctxRed showIndex with
      | true => simp only [↓reduceIte, stateT_pmf_pure, pmf_norm]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [stateT_pmf_pure, pmf_norm]; rfl
        · cases List.findLastMatchIdx? _ anchors with
          | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
          | some idx =>
            have hfindNone : sc.1.chalQueries.find?
                (fun r => decide (chalKey true r = (tid, ctxRed, showIndex))) = none :=
              List.find?_eq_none.mpr fun r hr => by
                simp only [decide_eq_true_eq]; exact (not_collides_keys hcol hr).2.symm
            have hce : (flipCache sc).2 (tid, ctxRed, showIndex) =
                sc.2 (tid, ctxRed, showIndex) := by
              dsimp only [flipCache]; rw [hfindNone]
              split_ifs with hmem
              · rfl
              · cases hc : sc.2 (tid, ctxRed, showIndex) with
                | none => rfl
                | some _ =>
                  rcases hinv.supp (tid, ctxRed, showIndex)
                      (by simp only [hc, Option.isSome_some]) with
                    ⟨n, hn, heq⟩ | ⟨r, hr, heq⟩
                  · exact absurd (List.any_eq_true.mpr ⟨n, hn, decide_eq_true heq⟩) hmem
                  · exact absurd heq.symm (not_collides_keys hcol hr).1
            have hupd (y? : Option C.Nullifier) :
                flipCache
                  ({ sc.1 with normQueries := ⟨tid, ctxRed, showIndex⟩ :: sc.1.normQueries },
                    y?.elim sc.2 fun y => Function.update sc.2 (tid, ctxRed, showIndex) (some y)) =
                ({ sc.1 with normQueries := ⟨tid, ctxRed, showIndex⟩ :: sc.1.normQueries },
                  y?.elim (flipCache sc).2 fun y =>
                    Function.update (flipCache sc).2 (tid, ctxRed, showIndex) (some y)) := by
              refine Prod.ext rfl (funext fun k => ?_)
              cases y? with
              | none =>
                dsimp only [flipCache, Option.elim_none]
                cases hf : sc.1.chalQueries.find? (fun r => decide (chalKey true r = k)) with
                | some _ => rfl
                | none =>
                  dsimp only; rw [List.any_cons]
                  by_cases hk : normKey (C := C) ⟨tid, ctxRed, showIndex⟩ = k
                  · subst hk
                    simp only [decide_true, Bool.true_or, ↓reduceIte]
                    have hce' := hce.symm
                    dsimp only [flipCache] at hce'
                    rw [hfindNone] at hce'
                    exact hce'
                  · simp only [hk, decide_false, Bool.false_or]
              | some y =>
                dsimp only [flipCache, Option.elim_some]
                cases hf : sc.1.chalQueries.find? (fun r => decide (chalKey true r = k)) with
                | some r =>
                  dsimp only
                  have hr := List.mem_of_find?_eq_some hf
                  have hne : k ≠ (tid, ctxRed, showIndex) :=
                    of_decide_eq_true (List.find?_some
                      (p := fun r => decide (chalKey true r = k)) hf) ▸
                      (not_collides_keys hcol hr).2.symm
                  rw [Function.update_of_ne hne,
                    Function.update_of_ne (not_collides_keys hcol hr).1.symm, hf]
                | none =>
                  dsimp only; rw [List.any_cons]
                  by_cases hk : normKey (C := C) ⟨tid, ctxRed, showIndex⟩ = k
                  · subst hk
                    simp only [normKey, decide_true, Bool.true_or, ↓reduceIte, Function.update_self]
                  · dsimp only [normKey] at hk
                    simp only [normKey, hk, decide_false, Bool.false_or,
                      Function.update_of_ne (Ne.symm hk)]
                    rw [hf]
            simp only [stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure, fnCacheStep, hce,
              pmf_norm]
            cases sc.2 (tid, ctxRed, showIndex) with
            | some _ =>
              have h0 := hupd none; dsimp only [Option.elim_none] at h0
              simpa only [pmf_norm] using congrArg _ (funext fun _ => by rw [h0])
            | none =>
              simp only [pmf_norm]
              exact congrArg _ (funext fun y => congrArg _ (funext fun _ => by
                have hy := hupd (some y); dsimp only [Option.elim_some] at hy; rw [hy]))
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [fnCacheOracle, ihatUnlinkSimStep, flipCache_fst]
    cases h0 : sc.1.tokens[tid0]? with
    | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
    | some ht0 => cases h1 : sc.1.tokens[tid1]? with
      | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
      | some ht1 =>
        simp only [chalAdmBool_eq]
        rcases (Bool.eq_false_or_eq_true (chalAdmBool sc.1 ht0 ht1 tid0 tid1 anchors ctxRed
            showIndex0 showIndex1 maxShows)).symm with hadm | hadm
        · simp only [hadm, Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]; rfl
        · have ha := chalAdm_of_eq_true hadm
          have hce : (flipCache sc).2 (tid1, ctxRed, showIndex1) =
              sc.2 (tid0, ctxRed, showIndex0) := by
            dsimp only [flipCache]
            cases hf : sc.1.chalQueries.find?
                (fun r => decide (chalKey true r = (tid1, ctxRed, showIndex1))) with
            | some r =>
              dsimp only
              have heq1 : chalKey true (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
                  IHAT.UnlinkChalRecord (ihatTypes C)) = chalKey true r :=
                (of_decide_eq_true (List.find?_some (p := fun r =>
                  decide (chalKey true r = (tid1, ctxRed, showIndex1))) hf)).symm
              rw [← (chalKey_iff_of_pattern ha.pattern
                (List.mem_of_find?_eq_some hf)).mpr heq1]; rfl
            | none =>
              dsimp only
              have hnotAny : (sc.1.normQueries.any fun n =>
                  decide (normKey n = (tid1, ctxRed, showIndex1))) = false :=
                List.any_eq_false.mpr fun n hn => by
                  simp only [decide_eq_true_eq]
                  intro h; exact ha.not_norm1 (by rcases n with ⟨_, _, _⟩; cases h; exact hn)
              simp only [hnotAny, Bool.false_eq_true, ↓reduceIte]
              cases hc : sc.2 (tid0, ctxRed, showIndex0) with
              | none => rfl
              | some _ =>
                rcases hinv.supp (tid0, ctxRed, showIndex0)
                    (by simp only [hc, Option.isSome_some]) with
                  ⟨n, hn, heq⟩ | ⟨r, hr, heq⟩
                · exact (ha.not_norm0 (by rcases n with ⟨_, _, _⟩; cases heq; exact hn)).elim
                · have hne1 : chalKey true r ≠ (tid1, ctxRed, showIndex1) := by
                    simpa only [decide_eq_true_eq] using List.find?_eq_none.mp hf r hr
                  exact (hne1 ((chalKey_iff_of_pattern ha.pattern hr).mp heq.symm).symm).elim
          have hupd (y? : Option C.Nullifier) :
              let st' := { sc.1 with
                chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: sc.1.chalQueries }
              flipCache (st', y?.elim sc.2 fun y =>
                  Function.update sc.2 (tid0, ctxRed, showIndex0) (some y)) =
                (st', y?.elim (flipCache sc).2 fun y =>
                  Function.update (flipCache sc).2 (tid1, ctxRed, showIndex1) (some y)) := by
            intro st'
            refine Prod.ext rfl (funext fun k => ?_)
            dsimp only [flipCache, st']
            rw [List.find?_cons]
            by_cases hk : chalKey true (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
                IHAT.UnlinkChalRecord (ihatTypes C)) = k
            · subst hk
              cases y? with
              | none =>
                dsimp only [Option.elim_none]
                simp only [decide_true, chalKey, ↓reduceIte, Bool.false_eq_true]
                exact hce.symm
              | some y =>
                simp only [decide_true, chalKey, ↓reduceIte, Bool.false_eq_true, Option.elim_some,
                  Function.update_self]
            · simp only [hk, decide_false]
              cases y? with
              | none => rfl
              | some y =>
                dsimp only [Option.elim_some]
                simp only [chalKey, ↓reduceIte] at hk
                rw [Function.update_of_ne (Ne.symm hk)]
                cases hf : sc.1.chalQueries.find? (fun r => decide (chalKey true r = k)) with
                | some r =>
                  dsimp only
                  have heq1 : chalKey true r = k := of_decide_eq_true
                    (List.find?_some (p := fun r => decide (chalKey true r = k)) hf)
                  have hne0 : chalKey false r ≠ (tid0, ctxRed, showIndex0) := fun h =>
                    hk (((chalKey_iff_of_pattern ha.pattern
                      (List.mem_of_find?_eq_some hf)).mp h.symm).trans heq1)
                  exact Function.update_of_ne hne0 _ _
                | none =>
                  dsimp only
                  split_ifs with hmem
                  · obtain ⟨n, hn, heq⟩ := List.any_eq_true.mp hmem
                    have hne0 : k ≠ (tid0, ctxRed, showIndex0) := fun h =>
                      ha.not_norm0 (by
                        have heq' := of_decide_eq_true heq
                        rw [h] at heq'; rcases n with ⟨_, _, _⟩; cases heq'; exact hn)
                    exact Function.update_of_ne hne0 _ _
                  · rfl
          simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
          | false =>
            have h0 := hupd none; dsimp only [Option.elim_none] at h0
            simpa only [Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm] using
              congrArg (fun s => PMF.pure (none, s)) h0
          | true =>
            obtain ⟨idx0, hidx0⟩ := List.exists_findLastMatchIdx?_eq_some_of_mem
              (p := fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht0.c ht0.ctxIss) ht0.sig)
              ha.pk0_mem (hinv.tokens_ok ht0 (List.mem_of_getElem? h0))
            obtain ⟨idx1, hidx1⟩ := List.exists_findLastMatchIdx?_eq_some_of_mem
              (p := fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht1.c ht1.ctxIss) ht1.sig)
              ha.pk1_mem (hinv.tokens_ok ht1 (List.mem_of_getElem? h1))
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx0, hidx1,
              stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure, fnCacheStep, hce, pmf_norm]
            cases sc.2 (tid0, ctxRed, showIndex0) with
            | some _ =>
              have h0 := hupd none; dsimp only [Option.elim_none] at h0
              simpa only [pmf_norm] using congrArg _ (funext fun _ => by rw [h0])
            | none =>
              simp only [pmf_norm]
              exact congrArg _ (funext fun y => congrArg _ (funext fun _ => by
                have hy := hupd (some y); dsimp only [Option.elim_some] at hy; rw [hy]))

/-- Exact `PMF` equality showing the ideal (`true`) multi-key lazy PRF hybrid of
`ihatUnlinkPrfProg` has uniform hidden-bit distribution `PMF.uniformOfFintype Bool`. -/
theorem IhatUnlink.eval_prfIdeal_eq_uniform_bool [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfProg cfg dummyMsg Q A) true).eval =
      PMF.uniformOfFintype Bool := by
  rw [eval_multiKeyPrf_eq_joint cfg dummyMsg A hQ true]
  have htoFn (b : Bool) :
      (ProbOracleComp.runWith (jointPrfOracle cfg dummyMsg true b) A
        (⟨[], [], [], []⟩, ⟨[], []⟩)).map Prod.fst =
      (ProbOracleComp.runWith (fnCacheOracle cfg dummyMsg b) A
        (⟨[], [], [], []⟩, fun _ => none)).map Prod.fst := by
    have h1 := congrArg (·.map Prod.fst) (ProbOracleComp.runWith_map_state
      (jointPrfOracle cfg dummyMsg true b) (fnCacheOracle cfg dummyMsg b)
      (fun sp => (sp.1, cacheOfPrf sp.2)) (jointIdeal_map_to_fnCache cfg dummyMsg b)
      A (⟨[], [], [], []⟩, ⟨[], []⟩))
    have hnil : cacheOfPrf (C := C) ⟨[], []⟩ = fun _ => none := funext fun ⟨_, _, _⟩ => rfl
    simpa only [PMF.map_comp, Function.comp_def, hnil] using h1
  have hflip :
      (ProbOracleComp.runWith (fnCacheOracle cfg dummyMsg false) A
        (⟨[], [], [], []⟩, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (fnCacheOracle cfg dummyMsg true) A
        (⟨[], [], [], []⟩, fun _ => none)).map Prod.fst := by
    have h2 := ProbOracleComp.runWith_map_fst_of_invariant
      (fnCacheOracle cfg dummyMsg false) (fnCacheOracle cfg dummyMsg true)
      flipCache (FnCacheInv cfg) (fnCacheInv_preserve cfg dummyMsg)
      (flipCache_step cfg dummyMsg) A (⟨[], [], [], []⟩, fun _ => none)
      ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => nomatch h)⟩
    simpa only [flipCache, List.find?_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte] using h2
  have hconst (b : Bool) :
      (ProbOracleComp.runWith (jointPrfOracle cfg dummyMsg true b) A
        (⟨[], [], [], []⟩, ⟨[], []⟩)).map Prod.fst =
      (ProbOracleComp.runWith (fnCacheOracle cfg dummyMsg true) A
        (⟨[], [], [], []⟩, fun _ => none)).map Prod.fst := by
    rw [htoFn b]; cases b <;> [exact hflip; rfl]
  simp only [bitGame, hconst]
  exact Game.uniform_bool_bind_map_beq_const _

end HybridBridge

end Cslib.Crypto.AnonymousToken.MintPresent
