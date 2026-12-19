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
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Unlinkability & Issuer-Hiding (`IHAT-UNLINK`) for Commit-and-Prove IHAT

Concrete finite-query reduction of `IHAT.unlinkExperiment (commitProveIHAT cfg) A` to
multi-instance secret-opening zero-knowledge (`secretOpeningZKAdvantage`), single-slot commitment
hiding (`Commitment.Scheme.hidingExperiment` via `Commitment.slotHidingReduction`), and single-key
lazy-cache PRF security (`PRF.prfAdvantage` via `PRF.multiKeyPrfReduction`).

For any `Q`-query-bounded adaptive malicious-Anchor/Moderator adversary `A`, the reduction proceeds
through four hybrids:

* `H₀ → H₁`: proved in
  `CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`,
  switching issuance and redemption proofs from honest witness-using provers to witness-free
  simulators via `ihatUnlinkZKDist` (`2 * Q` queries to `IhatZKSpec`).
* `H₁ → H₂`: replaces every committed message `⟨nfKey, ctxIss⟩` with `dummyMsg` via the `Q`-slot
  hiding reduction `ihatUnlinkHideDist` (`Q` commitment queries).
* `H₂ → H₃`: defers nullifier-key sampling to lazy per-token slots and replaces all `Q` keys with
  independent lazy uniform random functions via `ihatUnlinkPrfDist` (`Q` PRF queries, all with
  `belowCap cfg.maxShowsCap arg.showIndex`).
* `H₃`: challenge freshness, pattern preservation (`IHAT.preservesChallengePattern`), and verified
  token signatures make the adversary's view independent of the hidden challenge bit `b`.

Reduction definitions, query-budget and domain-restriction certificates, and the `H₀ → H₁` ZK hop
are re-exported from
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`.

## Scope

All security statements here are **original concrete, finite, query-bounded reduction lemmas** over
`ProbComp` and `ProbOracleComp`, without asymptotic PPT runtime certificates (tracked under
`#7068`). They apply uniformly with or without wire caps (`cfg.maxShowsCap`, `cfg.maxAnchorsCap`)
and require no `sig.Correct`, `issueProof.Complete`, or `redeemSys.Complete` hypothesis.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_unlinkExperiment_advantage_le`:
  concrete `2 * Adv^{SO-ZK} + 2 * Q * Adv^{hide} + 2 * Q * Adv^{PRF}` unlinkability and
  issuer-hiding reduction bound for `commitProveIHAT`.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Security / Unlinkability and Issuer-Hiding (`IHAT-UNLINK`).
* [*vole-mole*][VoleMole2026], Commit-and-Prove IHAT construction and concrete wire caps.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Commitment (MultiCommitCont slotHidingReduction)
open Cslib.Crypto.PRF (MultiKeyPrfQuery multiKeyPrfReduction prfAdvantage)
open Cslib.ProbOracleComp (simulateState)
open IhatUnlink
open scoped ENNReal NNReal

section Unlinkability

variable {C : IhatCarriers} [DecidableEq C.PK]

/-! ### Removing the `tid < Q` guard and Hop `H₂ = PRF_real` (lazy vs. eager `nfKey`) -/

private def prfStepChecked [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ) (b : Bool) :
    (q : IHAT.UnlinkQuery (ihatTypes C)) →
      StateT (IhatUnlinkSimState C)
        (ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier))
        (IHAT.unlinkReply (ihatTypes C) q) :=
  ihatUnlinkSimStep cfg b
    (pure dummyMsg.nfKey)
    (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
      ProbOracleComp.sample cfg.mint.com.openSample)
    (fun _ s => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    (fun tid _ arg =>
      if tid < Q then ProbOracleComp.query ⟨tid, arg⟩
      else pure (cfg.deriveEval dummyMsg.nfKey arg))
    (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s))

private def prfStepUnchecked [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool) :
    (q : IHAT.UnlinkQuery (ihatTypes C)) →
      StateT (IhatUnlinkSimState C)
        (ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier))
        (IHAT.unlinkReply (ihatTypes C) q) :=
  ihatUnlinkSimStep cfg b
    (pure dummyMsg.nfKey)
    (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
      ProbOracleComp.sample cfg.mint.com.openSample)
    (fun _ s => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    (fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩)
    (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s))

private lemma prfStep_bind_congr [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C)
    (hlt : st.tokens.length < Q) {α : Type}
    (k₁ k₂ : IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C →
      ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier) α)
    (hk : ∀ r s', s'.tokens.length ≤ st.tokens.length + 1 → k₁ (r, s') = k₂ (r, s')) :
    ((prfStepChecked cfg dummyMsg Q b q).run st >>= k₁) =
      ((prfStepUnchecked cfg dummyMsg b q).run st >>= k₂) := by
  have hpure (r : IHAT.unlinkReply (ihatTypes C) q) {s' : IhatUnlinkSimState C}
      (hs : s'.tokens.length ≤ st.tokens.length + 1) :
      (pure (r, s') >>= k₁) = (pure (r, s') >>= k₂) :=
    (pure_bind _ _).trans ((hk r s' hs).trans (pure_bind _ _).symm)
  cases q with
  | issueStart pk ctxIss =>
    simp only [prfStepChecked, prfStepUnchecked, ihatUnlinkSimStep, StateT.run, pure_bind,
      bind_assoc, map_eq_pure_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => hk _ _ (Nat.le_succ _)))
  | issueFinish pid resp =>
    dsimp only [prfStepChecked, prfStepUnchecked, ihatUnlinkSimStep, StateT.run]
    cases st.pending[pid]? with
    | none => exact hpure _ (Nat.le_succ _)
    | some pend? => cases pend? with
      | none => exact hpure _ (Nat.le_succ _)
      | some pend =>
        dsimp only
        split
        · exact hpure _ (by simp only [List.length_append, List.length_singleton, le_refl])
        · exact hpure _ (Nat.le_succ _)
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [prfStepChecked, prfStepUnchecked, ihatUnlinkSimStep, StateT.run]
    cases htok : st.tokens[tid]? with
    | none => exact hpure _ (Nat.le_succ _)
    | some ht =>
      have htid : tid < Q := Nat.lt_trans (List.getElem?_eq_some_iff.mp htok).1 hlt
      dsimp only
      split
      · exact hpure _ (Nat.le_succ _)
      · split
        · exact hpure _ (Nat.le_succ _)
        · cases List.findLastMatchIdx? _ anchors with
          | none => exact hpure _ (Nat.le_succ _)
          | some idx =>
            simp only [bind_assoc, map_eq_pure_bind, pure_bind]
            exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => hk _ _ (Nat.le_succ _)))
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [prfStepChecked, prfStepUnchecked, ihatUnlinkSimStep, StateT.run]
    cases h0 : st.tokens[tid0]? with
    | none => exact hpure _ (Nat.le_succ _)
    | some ht0 => cases h1 : st.tokens[tid1]? with
      | none => exact hpure _ (Nat.le_succ _)
      | some ht1 =>
        have htid : (if b then tid1 else tid0) < Q := by
          cases b <;> exact Nat.lt_trans (List.getElem?_eq_some_iff.mp (by assumption)).1 hlt
        dsimp only
        split
        · exact hpure _ (Nat.le_succ _)
        · split
          · exact hpure _ (Nat.le_succ _)
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact hpure _ (Nat.le_succ _)
            | some idx =>
              simp only [bind_assoc, map_eq_pure_bind, pure_bind]
              exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => hk _ _ (Nat.le_succ _)))

private lemma simulateState_prfChecked_eq_unchecked [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ) (b : Bool)
    {A : IHAT.UnlinkAdversary (ihatTypes C)} {rem : ℕ} (hA : A.IsQueryBounded rem)
    {st : IhatUnlinkSimState C} (hlen : st.tokens.length + rem ≤ Q) :
    (simulateState (prfStepChecked cfg dummyMsg Q b) A).run st =
      (simulateState (prfStepUnchecked cfg dummyMsg b) A).run st := by
  induction hA generalizing st with
  | pure a n => rfl
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      change (simulateState _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run st =
        (simulateState _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run st
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      exact congrArg _ (funext fun x =>
        ih x (by simpa only [Sum.elim_inl, Nat.add_zero] using hlen))
    | inr q =>
      change (simulateState _ (ProbOracleComp.query (spec := IHAT.unlinkReply (ihatTypes C)) q >>=
          cont)).run st =
        (simulateState _ (ProbOracleComp.query (spec := IHAT.unlinkReply (ihatTypes C)) q >>=
          cont)).run st
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind]
      simp only [Sum.elim_inr] at hlen
      exact prfStep_bind_congr cfg dummyMsg Q b q st (by omega) _ _ fun r s' hs' =>
        ih r (by dsimp only; omega)

private abbrev PrfSt (C : IhatCarriers) : Type :=
  PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier

private structure PrfJointState (C : IhatCarriers) where
  sim : IhatUnlinkSimState C
  prf : PrfSt C

private noncomputable def prfSimStep [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (ideal b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    StateT (PrfSt C) PMF (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) :=
  ihatUnlinkSimStep (m := StateT (PrfSt C) PMF) cfg b
    (pure dummyMsg.nfKey)
    (fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
      (0, cfg.mint.com.eval dummyMsg r)))
    (fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
    (fun tid _ arg pst =>
      (if ideal then PRF.evalIdealSlot tid arg pst
       else PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid arg pst).eval)
    (fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
    q st

private noncomputable def prfJointOracle [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (ideal b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : PrfJointState C) :
    PMF (IHAT.unlinkReply (ihatTypes C) q × PrfJointState C) :=
  (prfSimStep cfg dummyMsg ideal b q st.sim st.prf).map fun ⟨⟨r, s'⟩, p'⟩ => (r, ⟨s', p'⟩)

private lemma prfJointOracle_eq_runState [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (ideal b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (p : IhatUnlinkSimState C × PrfSt C) :
    let O := fun (mq : MultiKeyPrfQuery (IhatDeriveArg C.Context)) (pst : PrfSt C) =>
      if ideal then PRF.evalIdealSlot mq.slot mq.input pst
      else PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval mq.slot mq.input pst
    ((ProbOracleComp.runWith (fun mq pst => (O mq pst).eval)
        ((prfStepUnchecked cfg dummyMsg b q).run p.1) p.2).map
      fun ⟨⟨r, s'⟩, p'⟩ => (r, s', p')).map
        (fun (r, s', p') => (r, (⟨s', p'⟩ : PrfJointState C))) =
      prfJointOracle cfg dummyMsg ideal b q ⟨p.1, p.2⟩ := by
  intro O
  rcases p with ⟨s, p⟩
  let φ : ∀ {α}, ProbOracleComp _ α → StateT (PrfSt C) PMF α :=
    fun prog pst => ((prog.runState O).run pst).eval
  have hnat := runState_eval_ihatUnlinkSimStep O cfg b
    (pure dummyMsg.nfKey)
    (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
      ProbOracleComp.sample cfg.mint.com.openSample)
    (fun _ st => ProbOracleComp.sample (cfg.mint.issueProof.simProve st))
    (fun tid _ arg => ProbOracleComp.query ⟨tid, arg⟩)
    (fun _ st _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve st))
    q s p
  simp only [prfJointOracle, prfSimStep, ← ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg (PMF.map
    fun (x : (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) × PrfSt C) =>
      match x with | ⟨⟨r, s'⟩, p'⟩ => (r, (⟨s', p'⟩ : PrfJointState C))) (hnat.trans ?_)
  have hsk : φ (pure dummyMsg.nfKey) = pure dummyMsg.nfKey := funext fun pst => by
    simp only [φ, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]; rfl
  have hdc : (fun (_ : IhatComMsg C.NfKey C.Context) =>
      φ ((fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
        ProbOracleComp.sample cfg.mint.com.openSample)) =
      fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
        (0, cfg.mint.com.eval dummyMsg r)) := funext fun _ => funext fun pst => by
    simp only [φ, ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
      StateT.run_lift, StateT.lift, pmf_norm]
  have hdi : (fun (_ : ℕ) st => φ (ProbOracleComp.sample (cfg.mint.issueProof.simProve st))) =
      fun _ st => StateT.lift (cfg.mint.issueProof.simProve st).eval :=
    funext fun _ => funext fun _ => funext fun pst => by
      simp only [φ, ProbOracleComp.runState_sample, StateT.run_lift, StateT.lift, pmf_norm]
  have hdd : (fun tid (_ : C.NfKey) arg => φ (ProbOracleComp.query ⟨tid, arg⟩)) =
      fun tid _ arg pst => (O ⟨tid, arg⟩ pst).eval :=
    funext fun _ => funext fun _ => funext fun _ => funext fun pst => by
      simp only [φ, ProbOracleComp.runState_query]; rfl
  have hdr : (fun (_ : ℕ) st (_ : IhatRedeemAux C) =>
      φ (some <$> ProbOracleComp.sample (cfg.redeemSys.simProve st))) =
      fun _ st _ => StateT.lift ((cfg.redeemSys.simProve st).eval.map some) :=
    funext fun _ => funext fun _ => funext fun _ => funext fun pst => by
      simp only [φ, ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
        StateT.run_lift, StateT.lift, pmf_norm]
  simp only [φ, hsk, hdc, hdi, hdd, hdr, O]

private lemma eval_multiKeyPrf_prfProg [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) (ideal : Bool) :
    (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfProg cfg dummyMsg Q A) ideal).eval =
      bitGame fun b =>
        (ProbOracleComp.runWith (prfJointOracle cfg dummyMsg ideal b) A
          ⟨⟨[], [], [], []⟩, ⟨[], []⟩⟩).map Prod.fst := by
  rw [← eval_coinFlip_eq_bitGame]
  have hprog : ihatUnlinkPrfProg cfg dummyMsg Q A = do
      let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let b : Bool := decide (coin.val = 1)
      let (guess, _) ← (simulateState (prfStepUnchecked cfg dummyMsg b) A).run ⟨[], [], [], []⟩
      return decide (guess = b) := by
    simp only [ihatUnlinkPrfProg]
    exact congrArg _ (funext fun coin => congrArg (· >>= _)
      (simulateState_prfChecked_eq_unchecked cfg dummyMsg Q _ hQ (by simp only [List.length_nil,
        Nat.zero_add, le_refl])))
  rw [hprog]
  simp only [PRF.multiKeyPrfExperiment, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbOracleComp.runState_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun coin => ?_)
  have hmap := ProbOracleComp.runWith_map_state _ _ (fun ⟨s, p⟩ => (⟨s, p⟩ : PrfJointState C))
    (prfJointOracle_eq_runState cfg dummyMsg ideal (decide (coin.val = 1))) A
    (⟨[], [], [], []⟩, ⟨[], []⟩)
  have hfst := congrArg (·.map fun (guess, _) => decide (guess = decide (coin.val = 1))) hmap
  simpa only [PMF.map_comp, PMF.map, Function.comp_def, pmf_norm] using hfst

private noncomputable def fillPending (cfg : IhatConfig C) :
    List (Option (IhatUnlinkSimPending C)) → PMF (List (Option (IhatUnlinkSimPending C)))
  | [] => PMF.pure []
  | none :: ps => (fillPending cfg ps).map (none :: ·)
  | some p :: ps => cfg.nfKeyGen.eval.bind fun k =>
      (fillPending cfg ps).map (some { p with nfKey := k } :: ·)

private noncomputable def fillTokens (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ℕ → List (IhatSimToken C) → PMF (List (IhatSimToken C))
  | _, [] => PMF.pure []
  | i, ht :: ts =>
    match keys.lookup i with
    | some k => (fillTokens cfg keys (i + 1) ts).map ({ ht with nfKey := k } :: ·)
    | none => cfg.nfKeyGen.eval.bind fun k =>
        (fillTokens cfg keys (i + 1) ts).map ({ ht with nfKey := k } :: ·)

private noncomputable def relateLazyToEager (cfg : IhatConfig C) (st : PrfJointState C) :
    PMF (IhatUnlinkSimState C) :=
  (fillPending cfg st.sim.pending).bind fun ps =>
    (fillTokens cfg st.prf.keys 0 st.sim.tokens).map fun ts =>
      { st.sim with pending := ps, tokens := ts }

private lemma fillPending_support_eq (cfg : IhatConfig C) :
    ∀ {ps ps' : List (Option (IhatUnlinkSimPending C))},
      ps' ∈ (fillPending cfg ps).support →
        ps'.length = ps.length ∧
        ∀ (i : ℕ), match ps[i]?, ps'[i]? with
          | none, none => True
          | some none, some none => True
          | some (some p), some (some p') =>
            p'.cid = p.cid ∧ p'.pk = p.pk ∧ p'.ctxIss = p.ctxIss ∧ p'.c = p.c
          | _, _ => False
  | [], _, h => by
    dsimp only [fillPending] at h; supp_cases h
    exact ⟨rfl, fun i => by simp only [List.getElem?_nil]⟩
  | none :: ps, _, h => by
    dsimp only [fillPending] at h; supp_cases h with ⟨tl, htl, rfl⟩
    obtain ⟨hlen, hget⟩ := fillPending_support_eq cfg htl
    exact ⟨by simp only [List.length_cons, hlen], fun i => by cases i with
      | zero => trivial | succ i => exact hget i⟩
  | some p :: ps, _, h => by
    dsimp only [fillPending] at h; supp_cases h with ⟨k, _, tl, htl, rfl⟩
    obtain ⟨hlen, hget⟩ := fillPending_support_eq cfg htl
    exact ⟨by simp only [List.length_cons, hlen], fun i => by cases i with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩ | succ i => exact hget i⟩

private lemma fillPending_getElem?_none (cfg : IhatConfig C)
    {ps ps' : List (Option (IhatUnlinkSimPending C))} {pid : ℕ}
    (hps : ps' ∈ (fillPending cfg ps).support) (hp : ps[pid]? = none) : ps'[pid]? = none := by
  have hg := (fillPending_support_eq cfg hps).2 pid
  rw [hp] at hg
  cases h : ps'[pid]? with | none => rfl | some _ => simp only [h] at hg

private lemma fillPending_getElem?_some_none (cfg : IhatConfig C)
    {ps ps' : List (Option (IhatUnlinkSimPending C))} {pid : ℕ}
    (hps : ps' ∈ (fillPending cfg ps).support) (hp : ps[pid]? = some none) :
    ps'[pid]? = some none := by
  have hg := (fillPending_support_eq cfg hps).2 pid
  rw [hp] at hg
  cases h : ps'[pid]? with
  | none => simp only [h] at hg
  | some o => cases o with | none => rfl | some _ => simp only [h] at hg

private lemma fillPending_append_some (cfg : IhatConfig C)
    (ps : List (Option (IhatUnlinkSimPending C))) (p : IhatUnlinkSimPending C) :
    fillPending cfg (ps ++ [some p]) =
      (fillPending cfg ps).bind fun ps' =>
        cfg.nfKeyGen.eval.map fun k => ps' ++ [some { p with nfKey := k }] := by
  induction ps with
  | nil => simp only [List.nil_append, fillPending, pmf_norm]; rfl
  | cons hd tl ih => cases hd <;> simp only [List.cons_append, fillPending, ih, pmf_norm]

private lemma fillPending_split_some (cfg : IhatConfig C) :
    ∀ (ps : List (Option (IhatUnlinkSimPending C))) {pid : ℕ} {pend : IhatUnlinkSimPending C},
      ps[pid]? = some (some pend) →
      fillPending cfg ps =
        (fillPending cfg (ps.set pid none)).bind fun ps' =>
          cfg.nfKeyGen.eval.map fun k => ps'.set pid (some { pend with nfKey := k })
  | [], _, _, h => nomatch h
  | hd :: tl, 0, pend, h => by
    cases Option.some.inj h
    simp only [fillPending, List.set_cons_zero, pmf_norm]
    pmf_swap with k tl'
    rfl
  | hd :: tl, pid + 1, pend, h => by
    cases hd with
    | none => simp only [fillPending, List.set_cons_succ, fillPending_split_some cfg tl h, pmf_norm]
    | some q =>
      simp only [fillPending, List.set_cons_succ, fillPending_split_some cfg tl h, pmf_norm]

private structure TokenFieldMatch (keys : List (ℕ × C.NfKey)) (i : ℕ)
    (ht ht' : IhatSimToken C) : Prop where
  cid_eq : ht'.cid = ht.cid
  pk_eq : ht'.pk = ht.pk
  ctxIss_eq : ht'.ctxIss = ht.ctxIss
  c_eq : ht'.c = ht.c
  sig_eq : ht'.sig = ht.sig
  nfKey_eq : ∀ k, keys.lookup i = some k → ht'.nfKey = k

private lemma fillTokens_support_eq (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ∀ {i : ℕ} {ts ts' : List (IhatSimToken C)},
      ts' ∈ (fillTokens cfg keys i ts).support →
        ts'.length = ts.length ∧
        ∀ (j : ℕ), match ts[j]?, ts'[j]? with
          | none, none => True
          | some ht, some ht' => TokenFieldMatch keys (i + j) ht ht'
          | _, _ => False
  | _, [], _, h => by
    dsimp only [fillTokens] at h; supp_cases h
    exact ⟨rfl, fun j => by simp only [List.getElem?_nil]⟩
  | i, ht :: ts, _, h => by
    dsimp only [fillTokens] at h
    cases hk : keys.lookup i with
    | some k =>
      simp only [hk] at h; supp_cases h with ⟨tl, htl, rfl⟩
      obtain ⟨hlen, hget⟩ := fillTokens_support_eq cfg keys htl
      refine ⟨by simp only [List.length_cons, hlen], fun j => ?_⟩
      cases j with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, fun k' hk' => by
          rw [Nat.add_zero, hk] at hk'; exact Option.some.inj hk'⟩
      | succ j =>
        simpa only [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] using hget j
    | none =>
      simp only [hk] at h; supp_cases h with ⟨k, _, tl, htl, rfl⟩
      obtain ⟨hlen, hget⟩ := fillTokens_support_eq cfg keys htl
      refine ⟨by simp only [List.length_cons, hlen], fun j => ?_⟩
      cases j with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, fun k' hk' => by
          rw [Nat.add_zero, hk] at hk'; exact nomatch hk'⟩
      | succ j =>
        simpa only [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] using hget j

private lemma fillTokens_getElem?_none (cfg : IhatConfig C) {keys : List (ℕ × C.NfKey)}
    {ts ts' : List (IhatSimToken C)} {j : ℕ}
    (hts : ts' ∈ (fillTokens cfg keys 0 ts).support) (hj : ts[j]? = none) : ts'[j]? = none := by
  have hg := (fillTokens_support_eq cfg keys hts).2 j
  rw [hj] at hg; cases h : ts'[j]? with | none => rfl | some _ => simp only [h] at hg

private lemma fillTokens_getElem?_some (cfg : IhatConfig C) {keys : List (ℕ × C.NfKey)}
    {ts ts' : List (IhatSimToken C)} {j : ℕ} {ht : IhatSimToken C}
    (hts : ts' ∈ (fillTokens cfg keys 0 ts).support) (hj : ts[j]? = some ht) :
    ∃ ht', ts'[j]? = some ht' ∧ TokenFieldMatch keys (0 + j) ht ht' := by
  have hg := (fillTokens_support_eq cfg keys hts).2 j
  rw [hj] at hg; cases h : ts'[j]? with
  | none => simp only [h] at hg | some ht' => simp only [h] at hg; exact ⟨ht', rfl, hg⟩

private lemma fillTokens_congr_keys (cfg : IhatConfig C)
    {keys₁ keys₂ : List (ℕ × C.NfKey)} {i : ℕ} (ts : List (IhatSimToken C))
    (h : ∀ j, i ≤ j → keys₁.lookup j = keys₂.lookup j) :
    fillTokens cfg keys₁ i ts = fillTokens cfg keys₂ i ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons ht tl ih =>
    have htl := ih (i := i + 1) fun j hj => h j (by omega)
    simp only [fillTokens, h i (le_refl _)]
    cases keys₂.lookup i <;> simp only [htl]

private lemma fillTokens_append_none (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ∀ {i : ℕ} (ts : List (IhatSimToken C)) (ht : IhatSimToken C),
      keys.lookup (i + ts.length) = none →
      fillTokens cfg keys i (ts ++ [ht]) =
        (fillTokens cfg keys i ts).bind fun ts' =>
          cfg.nfKeyGen.eval.map fun k => ts' ++ [{ ht with nfKey := k }]
  | i, [], ht, hnone => by
    simp only [List.length_nil, Nat.add_zero] at hnone
    simp only [List.nil_append, fillTokens, hnone, pmf_norm]; rfl
  | i, hd :: tl, ht, hnone => by
    have hnone' : keys.lookup (i + 1 + tl.length) = none := by
      simpa only [List.length_cons, show i + (tl.length + 1) = i + 1 + tl.length by omega]
        using hnone
    simp only [List.cons_append, fillTokens]
    cases keys.lookup i <;>
      simp only [fillTokens_append_none cfg keys (i := i + 1) tl ht hnone', List.cons_append,
        pmf_norm]

private lemma fillTokens_extract_none (cfg : IhatConfig C) (keys : List (ℕ × C.NfKey)) :
    ∀ {i tid : ℕ} (ts : List (IhatSimToken C)),
      i ≤ tid → tid < i + ts.length → keys.lookup tid = none →
      fillTokens cfg keys i ts =
        cfg.nfKeyGen.eval.bind fun k => fillTokens cfg ((tid, k) :: keys) i ts
  | _, _, [], _, hlt, _ => by simp only [List.length_nil, Nat.add_zero] at hlt; omega
  | i, tid, hd :: tl, hle, hlt, hnone => by
    by_cases heq : i = tid
    · subst heq
      have hcongr (k : C.NfKey) : fillTokens cfg ((i, k) :: keys) (i + 1) tl =
          fillTokens cfg keys (i + 1) tl :=
        fillTokens_congr_keys cfg tl fun j hj => by
          rw [List.lookup_cons_eq_ite]; exact ite_eq_right (by omega)
      simp only [fillTokens, hnone, List.lookup_cons_eq_ite, ↓reduceIte, hcongr]
    · have ih := fillTokens_extract_none cfg keys (i := i + 1) tl (by omega)
        (by simp only [List.length_cons] at hlt; omega) hnone
      simp only [fillTokens, List.lookup_cons_eq_ite, heq, ↓reduceIte]
      cases keys.lookup i with
      | some k' => rw [ih]; simp only [pmf_norm]
      | none =>
        simp only [ih, pmf_norm]
        exact PMF.bind_comm _ _ _

private lemma evalRealSlot_keys_preserve (cfg : IhatConfig C) {tid len : ℕ} (hlt : tid < len)
    {arg : IhatDeriveArg C.Context} {pst pst' : PrfSt C} {nf : C.Nullifier}
    (hinv : ∀ p ∈ pst.keys, p.1 < len)
    (hsupp : (nf, pst') ∈ (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid arg pst).eval.support) :
    ∀ p ∈ pst'.keys, p.1 < len := by
  dsimp only [PRF.evalRealSlot] at hsupp
  cases hlu : pst.keys.lookup tid <;> simp only [hlu] at hsupp <;> supp_cases hsupp
  · exact fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hlt) (hinv p)
  · exact hinv

private lemma prfReal_keys_preserve [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : PrfJointState C)
    (hinv : ∀ p ∈ st.prf.keys, p.1 < st.sim.tokens.length)
    (res : IHAT.unlinkReply (ihatTypes C) q) (st' : PrfJointState C)
    (hsupp : (res, st') ∈ (prfJointOracle cfg dummyMsg false b q st).support) :
    ∀ p ∈ st'.prf.keys, p.1 < st'.sim.tokens.length := by
  dsimp only [prfJointOracle, prfSimStep] at hsupp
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
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_pmf_lift] at h1 h2
      supp_cases h2
      have hk := evalRealSlot_keys_preserve cfg (List.getElem?_eq_some_iff.mp htok).1 hinv h1
      exact ⟨fun _ => hk, fun _ _ => hk⟩)
    (fun tid0 tid1 _ _ _ _ _ _ _ _ h0 h1 _ => ⟨hinv, fun _ _ _ _ _ hd hr => by
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_pmf_lift] at hd hr
      supp_cases hr
      have hlt : (if b then tid1 else tid0) < st.sim.tokens.length := by
        cases b <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1
      exact evalRealSlot_keys_preserve cfg hlt hinv hd⟩)

private lemma relateLazyToEager_issueFinish [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (st : PrfJointState C) (hinv : ∀ p ∈ st.prf.keys, p.1 < st.sim.tokens.length)
    (pid : ℕ) (resp : C.Sig) :
    (prfJointOracle cfg dummyMsg false b (.issueFinish pid resp) st).bind
        (fun (a, st') => (relateLazyToEager cfg st').map (a, ·)) =
      (relateLazyToEager cfg st).bind
        (hideOracle cfg dummyMsg true b (.issueFinish pid resp)) := by
  dsimp only [prfJointOracle, prfSimStep, hideOracle, ihatUnlinkSimStep, relateLazyToEager]
  cases hp : st.sim.pending[pid]? with
  | none =>
    simp only [stateT_pmf_pure, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps =>
      congrArg _ (funext fun ts => ?_)
    simp only [hideOracle, ihatUnlinkSimStep, fillPending_getElem?_none cfg hps hp, pmf_norm]
  | some pend? => cases pend? with
    | none =>
      simp only [stateT_pmf_pure, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps =>
        congrArg _ (funext fun ts => ?_)
      simp only [hideOracle, ihatUnlinkSimStep, fillPending_getElem?_some_none cfg hps hp, pmf_norm]
    | some pend =>
      have hplt := (List.getElem?_eq_some_iff.mp hp).1
      have hnoneKey : st.prf.keys.lookup st.sim.tokens.length = none := by
        cases hlu : st.prf.keys.lookup st.sim.tokens.length with
        | none => rfl
        | some k =>
          obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hlu
          exact absurd (hinv _ (hEq ▸ List.mem_append_cons_self)) (Nat.lt_irrefl _)
      have hsetLem (ps : List (Option (IhatUnlinkSimPending C)))
          (hps : ps ∈ (fillPending cfg (st.sim.pending.set pid none)).support) :
          pid < ps.length ∧ ∀ x, (ps.set pid x).set pid none = ps := by
        obtain ⟨hlt', hpsEq⟩ := List.getElem?_eq_some_iff.mp
          (fillPending_getElem?_some_none cfg hps (List.getElem?_set_self hplt))
        exact ⟨hlt', fun x => by rw [List.set_set, ← hpsEq, List.set_getElem_self]⟩
      rw [fillPending_split_some cfg st.sim.pending hp]
      cases hver : cfg.mint.sig.verify pend.pk (cfg.mint.tag pend.c pend.ctxIss) resp with
      | true =>
        simp only [hver, ↓reduceIte, stateT_pmf_pure,
          fillTokens_append_none cfg st.prf.keys (i := 0) st.sim.tokens _
            (by simpa only [Nat.zero_add] using hnoneKey), pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
        obtain ⟨hlt', hsetId⟩ := hsetLem ps hps
        let out (ts : List (IhatSimToken C)) (k : C.NfKey) : Option ℕ × IhatUnlinkSimState C :=
          (some st.sim.tokens.length,
            { st.sim with
              pending := ps,
              tokens := ts ++ [⟨pend.cid, pend.pk, pend.ctxIss, k, pend.c, resp⟩] })
        have hsw : (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind (fun ts =>
              cfg.nfKeyGen.eval.map fun k => out ts k) =
            cfg.nfKeyGen.eval.bind fun k =>
              (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts => PMF.pure (out ts k) := by
          pmf_swap with ts k; rfl
        refine hsw.trans (congrArg _ (funext fun k =>
          Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_))
        have htsLen := (fillTokens_support_eq cfg st.prf.keys hts).1
        simp only [hideOracle, ihatUnlinkSimStep, out, List.getElem?_set_self hlt', hver,
          ↓reduceIte, hsetId, htsLen, pmf_norm]
      | false =>
        simp only [hver, Bool.false_eq_true, ↓reduceIte, stateT_pmf_pure, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
        obtain ⟨hlt', hsetId⟩ := hsetLem ps hps
        simp only [hideOracle, ihatUnlinkSimStep, List.getElem?_set_self hlt', hver,
          Bool.false_eq_true, ↓reduceIte, hsetId, pmf_norm, PMF.bind_const]
        rfl

private lemma relateLazyToEager_derive_step {α : Type} (cfg : IhatConfig C)
    (pst : PrfSt C) (ts : List (IhatSimToken C)) {tid : ℕ} {ht : IhatSimToken C}
    (htok : ts[tid]? = some ht) (arg : IhatDeriveArg C.Context)
    (body : C.Nullifier → List (IhatSimToken C) → PMF α) :
    (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid arg pst).eval.bind
      (fun (nf, pst') => (fillTokens cfg pst'.keys 0 ts).bind (body nf)) =
      (fillTokens cfg pst.keys 0 ts).bind fun ts' =>
        body (cfg.deriveEval (ts'[tid]?.map IhatSimToken.nfKey |>.getD ht.nfKey) arg) ts' := by
  have hlt := (List.getElem?_eq_some_iff.mp htok).1
  cases hlu : pst.keys.lookup tid with
  | some k =>
    simp only [PRF.evalRealSlot, hlu, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_
    obtain ⟨ht', hget, hg⟩ := fillTokens_getElem?_some cfg hts' htok
    simp only [hget, Option.map_some, Option.getD_some,
      hg.nfKey_eq k (by simpa only [Nat.zero_add] using hlu)]
  | none =>
    rw [fillTokens_extract_none cfg pst.keys ts (Nat.zero_le _)
      (by simpa only [Nat.zero_add] using hlt) hlu]
    simp only [PRF.evalRealSlot, hlu, pmf_norm]
    refine congrArg _ (funext fun k =>
      Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_)
    obtain ⟨ht', hget, hg⟩ := fillTokens_getElem?_some cfg hts' htok
    simp only [hget, Option.map_some, Option.getD_some,
      hg.nfKey_eq k (by simp only [Nat.zero_add, List.lookup_cons_eq_ite, ↓reduceIte])]

private lemma relateLazyToEager_prove_step (cfg : IhatConfig C)
    (st : PrfJointState C) (stPost : IhatUnlinkSimState C) {tid : ℕ} {ht : IhatSimToken C}
    (htok : st.sim.tokens[tid]? = some ht) (params : IHAT.RedeemParams (ihatTypes C))
    (showIdx : ℕ) :
    (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩ st.prf).eval.bind
      (fun p =>
        (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params p.1)).eval.bind fun pf =>
          (fillPending cfg st.sim.pending).bind fun ps =>
            (fillTokens cfg p.2.keys 0 st.sim.tokens).map fun ts' =>
              (some (⟨p.1, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
                { stPost with pending := ps, tokens := ts' })) =
      (fillPending cfg st.sim.pending).bind fun ps =>
        (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts' =>
          let nf := cfg.deriveEval (ts'[tid]?.map IhatSimToken.nfKey |>.getD ht.nfKey)
            ⟨params.ctxRed, showIdx⟩
          (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params nf)).eval.bind fun pf =>
            PMF.pure (some (⟨nf, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
              { stPost with pending := ps, tokens := ts' }) := by
  let body : C.Nullifier → List (IhatSimToken C) →
      PMF (Option (IhatRedeemRequest C.Nullifier C.RedeemProof) × IhatUnlinkSimState C) :=
    fun nf ts' => (fillPending cfg st.sim.pending).bind fun ps =>
      (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params nf)).eval.bind fun pf =>
        PMF.pure (some (⟨nf, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
          { stPost with pending := ps, tokens := ts' })
  have hL : (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩
      st.prf).eval.bind (fun p =>
        (cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params p.1)).eval.bind fun pf =>
          (fillPending cfg st.sim.pending).bind fun ps =>
            (fillTokens cfg p.2.keys 0 st.sim.tokens).map fun ts' =>
              (some (⟨p.1, pf⟩ : IhatRedeemRequest C.Nullifier C.RedeemProof),
                { stPost with pending := ps, tokens := ts' })) =
      (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval tid ⟨params.ctxRed, showIdx⟩ st.prf).eval.bind
        (fun (nf, pst') => (fillTokens cfg pst'.keys 0 st.sim.tokens).bind (body nf)) := by
    refine congrArg _ (funext fun ⟨nf, pst'⟩ => ?_)
    dsimp only [body]; pmf_swap with pf ps ts'; rfl
  refine (hL.trans (relateLazyToEager_derive_step cfg st.prf st.sim.tokens htok
    ⟨params.ctxRed, showIdx⟩ body)).trans ?_
  dsimp only [body]
  exact PMF.bind_comm _ _ _

private lemma relateLazyToEager_pure_step [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    {q : IHAT.UnlinkQuery (ihatTypes C)} (st : PrfJointState C)
    {r : IHAT.unlinkReply (ihatTypes C) q} (st' : IhatUnlinkSimState C)
    (hp : st'.pending = st.sim.pending) (ht : st'.tokens = st.sim.tokens)
    (h : ∀ ps ts', ts' ∈ (fillTokens cfg st.prf.keys 0 st.sim.tokens).support →
      PMF.pure (r, { st' with pending := ps, tokens := ts' }) =
        hideOracle cfg dummyMsg true b q { st.sim with pending := ps, tokens := ts' }) :
    (relateLazyToEager cfg ⟨st', st.prf⟩).map (r, ·) =
      (relateLazyToEager cfg st).bind (hideOracle cfg dummyMsg true b q) := by
  simp only [relateLazyToEager, hp, ht, pmf_norm]
  exact congrArg _ (funext fun ps =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => h ps ts' hts')

private lemma relateLazyToEager_redeem [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (st : PrfJointState C)
    (tid : ℕ) (anchors : List C.PK) (ctxRed : C.Context) (chal : C.Challenge)
    (showIndex maxShows : ℕ) :
    (prfJointOracle cfg dummyMsg false b (.redeem tid anchors ctxRed chal showIndex maxShows)
        st).bind (fun (a, st') => (relateLazyToEager cfg st').map (a, ·)) =
      (relateLazyToEager cfg st).bind
        (hideOracle cfg dummyMsg true b (.redeem tid anchors ctxRed chal showIndex maxShows)) := by
  dsimp only [prfJointOracle, prfSimStep, ihatUnlinkSimStep]
  cases htok : st.sim.tokens[tid]? with
  | none =>
    simp only [stateT_pmf_pure, pmf_norm]
    refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
    simp only [hideOracle, ihatUnlinkSimStep, fillTokens_getElem?_none cfg hts' htok, pmf_norm]
  | some ht =>
    cases hcol : IHAT.collidesWithChallenge st.sim.chalQueries tid ctxRed showIndex with
    | true =>
      simp only [↓reduceIte, stateT_pmf_pure, pmf_norm]
      refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
      obtain ⟨ht', h2, _⟩ := fillTokens_getElem?_some cfg hts' htok
      simp only [hideOracle, ihatUnlinkSimStep, h2, hcol, ↓reduceIte, pmf_norm]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hok
        simp only [stateT_pmf_pure, pmf_norm]
        refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
        obtain ⟨ht', h2, hm⟩ := fillTokens_getElem?_some cfg hts' htok
        simp only [hideOracle, ihatUnlinkSimStep, h2, hcol, hm.ctxIss_eq, hok, Bool.false_eq_true,
          ↓reduceIte, pmf_norm]
      · rename_i hok
        cases hidx : List.findLastMatchIdx? (fun pk =>
            cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          simp only [stateT_pmf_pure, pmf_norm]
          refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
          obtain ⟨ht', h2, hm⟩ := fillTokens_getElem?_some cfg hts' htok
          simp only [hideOracle, ihatUnlinkSimStep, h2, hcol, hm.ctxIss_eq, hok, hm.c_eq, hm.sig_eq,
            hidx, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        | some idx =>
          simp only [relateLazyToEager, stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure, pmf_norm]
          let stN := { st.sim with normQueries := ⟨tid, ctxRed, showIndex⟩ :: st.sim.normQueries }
          have hP := relateLazyToEager_prove_step cfg st stN htok
            ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ showIndex
          refine hP.trans (congrArg _ (funext fun ps =>
            Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_))
          obtain ⟨ht', h2, hm⟩ := fillTokens_getElem?_some cfg hts' htok
          simp only [hideOracle, ihatUnlinkSimStep, stN, h2, hcol, hm.ctxIss_eq, hok, hm.c_eq,
            hm.sig_eq, hidx, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
            pmf_norm]

private lemma relateLazyToEager_challenge [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (st : PrfJointState C)
    (tid0 tid1 : ℕ) (anchors : List (ihatTypes C).PK) (ctxRed : (ihatTypes C).Context)
    (chal : (ihatTypes C).Challenge) (showIndex0 showIndex1 maxShows : ℕ) :
    (prfJointOracle cfg dummyMsg false b
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows) st).bind
        (fun (a, st') => (relateLazyToEager cfg st').map (a, ·)) =
      (relateLazyToEager cfg st).bind
        (hideOracle cfg dummyMsg true b
          (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows)) := by
  dsimp only [prfJointOracle, prfSimStep, ihatUnlinkSimStep]
  cases h0 : st.sim.tokens[tid0]? with
  | none =>
    simp only [stateT_pmf_pure, pmf_norm]
    refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
    simp only [hideOracle, ihatUnlinkSimStep, fillTokens_getElem?_none cfg hts' h0, pmf_norm]
  | some ht0 => cases h1 : st.sim.tokens[tid1]? with
    | none =>
      simp only [stateT_pmf_pure, pmf_norm]
      refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
      obtain ⟨ht0', h0', _⟩ := fillTokens_getElem?_some cfg hts' h0
      simp only [hideOracle, ihatUnlinkSimStep, h0', fillTokens_getElem?_none cfg hts' h1, pmf_norm]
    | some ht1 =>
      have hpair := fun {ts'} (hts' : ts' ∈ (fillTokens cfg st.prf.keys 0 st.sim.tokens).support) =>
        And.intro (fillTokens_getElem?_some cfg hts' h0) (fillTokens_getElem?_some cfg hts' h1)
      simp only [chalAdmBool_eq]
      rcases (Bool.eq_false_or_eq_true (chalAdmBool st.sim ht0 ht1 tid0 tid1 anchors ctxRed
          showIndex0 showIndex1 maxShows)).symm with hadm | hadm
      · simp only [hadm, Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
        refine relateLazyToEager_pure_step cfg dummyMsg b st st.sim rfl rfl fun _ _ hts' => ?_
        rcases hpair hts' with ⟨⟨ht0', h0', hm0⟩, ⟨ht1', h1', hm1⟩⟩
        simp only [hideOracle, ihatUnlinkSimStep, h0', h1', hm0.pk_eq, hm0.ctxIss_eq, hm1.pk_eq,
          hm1.ctxIss_eq, chalAdmBool_eq, hadm, Bool.not_false, ↓reduceIte, pmf_norm]
      · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let stC := { st.sim with
          chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: st.sim.chalQueries }
        cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
        · simp only [Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
          refine relateLazyToEager_pure_step cfg dummyMsg b st stC rfl rfl fun _ _ hts' => ?_
          rcases hpair hts' with ⟨⟨ht0', h0', hm0⟩, ⟨ht1', h1', hm1⟩⟩
          simp only [hideOracle, ihatUnlinkSimStep, stC, h0', h1', hm0.pk_eq, hm0.ctxIss_eq,
            hm1.pk_eq, hm1.ctxIss_eq, chalAdmBool_eq, hadm, hcaps, Bool.not_true,
            Bool.false_eq_true, Bool.not_false, ↓reduceIte, pmf_norm]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have htok : st.sim.tokens[if b then tid1 else tid0]? = some (if b then ht1 else ht0) := by
            cases b <;> assumption
          cases hidx : List.findLastMatchIdx? (sigPred cfg (if b then ht1 else ht0)) anchors
          · simp only [stateT_pmf_pure, pmf_norm]
            refine relateLazyToEager_pure_step cfg dummyMsg b st stC rfl rfl fun _ _ hts' => ?_
            rcases hpair hts' with ⟨⟨ht0', h0', hm0⟩, ⟨ht1', h1', hm1⟩⟩
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx <;>
              simp only [hideOracle, ihatUnlinkSimStep, stC, h0', h1', hm0.pk_eq, hm0.ctxIss_eq,
                hm0.c_eq, hm0.sig_eq, hm1.pk_eq, hm1.ctxIss_eq, hm1.c_eq, hm1.sig_eq,
                chalAdmBool_eq, hadm, hcaps, hidx, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                pmf_norm]
          · simp only [relateLazyToEager, stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure,
              pmf_norm]
            refine (relateLazyToEager_prove_step cfg st stC htok
                ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
                (if b then showIndex1 else showIndex0)).trans (congrArg _ (funext fun ps =>
              Probability.PMF.bind_congr_on_support _ _ _ fun ts' hts' => ?_))
            rcases hpair hts' with ⟨⟨ht0', h0', hm0⟩, ⟨ht1', h1', hm1⟩⟩
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx <;>
              simp only [hideOracle, ihatUnlinkSimStep, stC, h0', h1', hm0.pk_eq, hm0.ctxIss_eq,
                hm0.c_eq, hm0.sig_eq, hm1.pk_eq, hm1.ctxIss_eq, hm1.c_eq, hm1.sig_eq,
                chalAdmBool_eq, hadm, hcaps, hidx, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                Option.map_some, Option.getD_some, pmf_norm]

private lemma relateLazyToEager_step [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : PrfJointState C)
    (hinv : ∀ p ∈ st.prf.keys, p.1 < st.sim.tokens.length) :
    (prfJointOracle cfg dummyMsg false b q st).bind
        (fun (a, st') => (relateLazyToEager cfg st').map (a, ·)) =
      (relateLazyToEager cfg st).bind (hideOracle cfg dummyMsg true b q) := by
  cases q with
  | issueStart pk ctxIss =>
    simp only [prfJointOracle, prfSimStep, hideOracle, ihatUnlinkSimStep, stateT_pmf_bind,
      stateT_pmf_lift, stateT_pmf_pure, relateLazyToEager, fillPending_append_some, ↓reduceIte,
      pmf_norm]
    let comPf : PMF (C.Opening × C.IssueProof) := cfg.mint.com.openSample.eval.bind fun r =>
      (cfg.mint.issueProof.simProve ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩).eval.map (r, ·)
    let mk (n : ℕ) (ps : List (Option (IhatUnlinkSimPending C))) (ts : List (IhatSimToken C))
        (nfKey : C.NfKey) (rp : C.Opening × C.IssueProof) :
        (ℕ × IhatIssueRequest C.Com C.IssueProof) × IhatUnlinkSimState C :=
      ((n, ⟨cfg.mint.com.eval dummyMsg rp.1, rp.2⟩),
        { st.sim with
          pending := ps ++ [some ⟨0, pk, ctxIss, nfKey, cfg.mint.com.eval dummyMsg rp.1⟩],
          tokens := ts })
    have hL : (cfg.mint.com.openSample.eval.bind fun r =>
        (cfg.mint.issueProof.simProve ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩).eval.bind fun pf =>
          (fillPending cfg st.sim.pending).bind fun ps =>
            cfg.nfKeyGen.eval.bind fun nfKey =>
              (fillTokens cfg st.prf.keys 0 st.sim.tokens).map fun ts =>
                mk st.sim.pending.length ps ts nfKey (r, pf)) =
        comPf.bind fun rp => (fillPending cfg st.sim.pending).bind fun ps =>
          cfg.nfKeyGen.eval.bind fun nfKey =>
            (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts =>
              PMF.pure (mk st.sim.pending.length ps ts nfKey rp) := by
      simp only [comPf, PMF.map, Function.comp_def, pmf_norm]
    have hR : (fillPending cfg st.sim.pending).bind (fun ps =>
        (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts =>
          cfg.nfKeyGen.eval.bind fun nfKey => comPf.bind fun rp =>
            PMF.pure (mk ps.length ps ts nfKey rp)) =
        (fillPending cfg st.sim.pending).bind fun ps =>
          (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts =>
            cfg.nfKeyGen.eval.bind fun nfKey =>
              cfg.mint.com.openSample.eval.bind fun r =>
                (cfg.mint.issueProof.simProve
                    ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩).eval.bind fun pf =>
                  PMF.pure (mk ps.length ps ts nfKey (r, pf)) := by
      simp only [comPf, pmf_norm]
    refine hL.trans ((?_: _ = _).trans hR)
    have hsw : comPf.bind (fun rp => (fillPending cfg st.sim.pending).bind fun ps =>
          cfg.nfKeyGen.eval.bind fun nfKey =>
            (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts =>
              PMF.pure (mk st.sim.pending.length ps ts nfKey rp)) =
        (fillPending cfg st.sim.pending).bind fun ps =>
          (fillTokens cfg st.prf.keys 0 st.sim.tokens).bind fun ts =>
            cfg.nfKeyGen.eval.bind fun nfKey => comPf.bind fun rp =>
              PMF.pure (mk st.sim.pending.length ps ts nfKey rp) := by
      pmf_swap with rp ps nfKey ts
      simp only [pmf_norm]
    refine hsw.trans (Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => ?_)
    simp only [(fillPending_support_eq cfg hps).1]
  | issueFinish pid resp => exact relateLazyToEager_issueFinish cfg dummyMsg b st hinv pid resp
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    exact relateLazyToEager_redeem cfg dummyMsg b st tid anchors ctxRed chal showIndex maxShows
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    exact relateLazyToEager_challenge cfg dummyMsg b st tid0 tid1 anchors ctxRed chal
      showIndex0 showIndex1 maxShows

private lemma eval_hideProg_true_eq_prfReal [DecidableEq C.Context] [DecidableEq C.Com]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => ihatUnlinkHideProg cfg dummyMsg A) true).eval =
      (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfProg cfg dummyMsg Q A) false).eval := by
  rw [eval_multiCommit_hideProg, eval_multiKeyPrf_prfProg cfg dummyMsg A hQ false]
  refine congrArg bitGame (funext fun b => ?_)
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (prfJointOracle cfg dummyMsg false b) (hideOracle cfg dummyMsg true b)
    (relateLazyToEager cfg)
    (fun st => ∀ p ∈ st.prf.keys, p.1 < st.sim.tokens.length)
    (prfReal_keys_preserve cfg dummyMsg b)
    (relateLazyToEager_step cfg dummyMsg b)
    A ⟨⟨[], [], [], []⟩, ⟨[], []⟩⟩ (fun _ h => nomatch h)
  simpa only [relateLazyToEager, fillPending, fillTokens, pmf_norm] using hsim.symm

private lemma stateMap_ihatUnlinkSimStep {τ₁ τ₂ : Type} [DecidableEq C.Context]
    (f : τ₁ → τ₂) (cfg : IhatConfig C) (b : Bool)
    {sk₁ : StateT τ₁ PMF C.NfKey} {sk₂ : StateT τ₂ PMF C.NfKey}
    {dc₁ : IhatComMsg C.NfKey C.Context → StateT τ₁ PMF (ℕ × C.Com)}
    {dc₂ : IhatComMsg C.NfKey C.Context → StateT τ₂ PMF (ℕ × C.Com)}
    {di₁ : ℕ → IhatIssueStmt C.Context C.Com → StateT τ₁ PMF C.IssueProof}
    {di₂ : ℕ → IhatIssueStmt C.Context C.Com → StateT τ₂ PMF C.IssueProof}
    {dd₁ : ℕ → C.NfKey → IhatDeriveArg C.Context → StateT τ₁ PMF C.Nullifier}
    {dd₂ : ℕ → C.NfKey → IhatDeriveArg C.Context → StateT τ₂ PMF C.Nullifier}
    {dr₁ : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → StateT τ₁ PMF (Option C.RedeemProof)}
    {dr₂ : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → StateT τ₂ PMF (Option C.RedeemProof)}
    (hsk : ∀ t, (sk₁ t).map (fun (a, t') => (a, f t')) = sk₂ (f t))
    (hdc : ∀ m t, (dc₁ m t).map (fun (a, t') => (a, f t')) = dc₂ m (f t))
    (hdi : ∀ cid s t, (di₁ cid s t).map (fun (a, t') => (a, f t')) = di₂ cid s (f t))
    (hdd : ∀ tid k arg t, (dd₁ tid k arg t).map (fun (a, t') => (a, f t')) = dd₂ tid k arg (f t))
    (hdr : ∀ cid s aux t, (dr₁ cid s aux t).map (fun (a, t') => (a, f t')) = dr₂ cid s aux (f t))
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) (t : τ₁) :
    (ihatUnlinkSimStep cfg b sk₁ dc₁ di₁ dd₁ dr₁ q st t).map (fun (a, t') => (a, f t')) =
      ihatUnlinkSimStep cfg b sk₂ dc₂ di₂ dd₂ dr₂ q st (f t) := by
  have hbind {α β : Type} {x₁ : StateT τ₁ PMF α} {x₂ : StateT τ₂ PMF α}
      {g₁ : α → StateT τ₁ PMF β} {g₂ : α → StateT τ₂ PMF β} {t₀ : τ₁}
      (hx : (x₁ t₀).map (fun (a, t') => (a, f t')) = x₂ (f t₀))
      (hg : ∀ a t', (g₁ a t').map (fun (b, t'') => (b, f t'')) = g₂ a (f t')) :
      ((x₁ >>= g₁) t₀).map (fun (b, t'') => (b, f t'')) = (x₂ >>= g₂) (f t₀) := by
    change ((x₁ t₀).bind fun p => g₁ p.1 p.2).map _ = (x₂ (f t₀)).bind fun p => g₂ p.1 p.2
    rw [← hx, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun p => hg p.1 p.2)
  cases q with
  | issueStart pk ctxIss =>
    exact hbind (hsk t) fun _ t₁ => hbind (hdc _ t₁) fun _ t₂ =>
      hbind (hdi _ _ t₂) fun _ _ => PMF.pure_map _ _
  | issueFinish pid resp =>
    dsimp only [ihatUnlinkSimStep]
    cases st.pending[pid]? with
    | none => exact PMF.pure_map _ _
    | some pend? => cases pend? with
      | none => exact PMF.pure_map _ _
      | some pend => dsimp only; split <;> exact PMF.pure_map _ _
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases st.tokens[tid]? with
    | none => exact PMF.pure_map _ _
    | some ht =>
      dsimp only
      split
      · exact PMF.pure_map _ _
      · split
        · exact PMF.pure_map _ _
        · cases List.findLastMatchIdx? _ anchors with
          | none => exact PMF.pure_map _ _
          | some idx =>
            exact hbind (hdd _ _ _ t) fun _ t₁ => hbind (hdr _ _ _ t₁) fun pf? _ => by
              cases pf? <;> exact PMF.pure_map _ _
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases st.tokens[tid0]? with
    | none => exact PMF.pure_map _ _
    | some ht0 => cases st.tokens[tid1]? with
      | none => exact PMF.pure_map _ _
      | some ht1 =>
        dsimp only
        split
        · exact PMF.pure_map _ _
        · split
          · exact PMF.pure_map _ _
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact PMF.pure_map _ _
            | some idx =>
              exact hbind (hdd _ _ _ t) fun _ t₁ => hbind (hdr _ _ _ t₁) fun pf? _ => by
                cases pf? <;> exact PMF.pure_map _ _

/-! ### Ideal world `H₃`: challenge-bit independence -/

private abbrev NfTuple (C : IhatCarriers) : Type := ℕ × C.Context × ℕ

private def chalTuple (b : Bool) (r : IHAT.UnlinkChalRecord (ihatTypes C)) : NfTuple C :=
  if b then (r.tid1, r.ctxRed, r.showIndex1) else (r.tid0, r.ctxRed, r.showIndex0)

private def normTuple (n : IHAT.UnlinkNormRecord (ihatTypes C)) : NfTuple C :=
  (n.tid, n.ctxRed, n.showIndex)

private structure IdealCacheState (C : IhatCarriers) where
  sim : IhatUnlinkSimState C
  cache : NfTuple C → Option C.Nullifier

private noncomputable def idealCacheDerive [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (k : NfTuple C) (cache : NfTuple C → Option C.Nullifier) :
    PMF (C.Nullifier × (NfTuple C → Option C.Nullifier)) :=
  match cache k with
  | some y => PMF.pure (y, cache)
  | none => (PMF.uniformOfFintype C.Nullifier).map fun y => (y, Function.update cache k (some y))

private noncomputable def idealCacheOracle [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (ic : IdealCacheState C) :
    PMF (IHAT.unlinkReply (ihatTypes C) q × IdealCacheState C) :=
  (ihatUnlinkSimStep (m := StateT (NfTuple C → Option C.Nullifier) PMF) cfg b
      (pure dummyMsg.nfKey)
      (fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
        (0, cfg.mint.com.eval dummyMsg r)))
      (fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
      (fun tid _ arg => idealCacheDerive (tid, arg.ctxRed, arg.showIndex))
      (fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
      q ic.sim ic.cache).map fun ⟨⟨r, s'⟩, c'⟩ => (r, ⟨s', c'⟩)

private def prfToCache [DecidableEq C.Context] (pst : PrfSt C) : NfTuple C → Option C.Nullifier :=
  fun ⟨s, c, i⟩ => ((pst.caches.lookup s).getD []).lookup ⟨c, i⟩

omit [DecidableEq C.PK] in
private lemma toIdealCache_evalIdealSlot [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (slot : ℕ) (arg : IhatDeriveArg C.Context) (pst : PrfSt C) :
    (PRF.evalIdealSlot slot arg pst).eval.map (fun (nf, pst') => (nf, prfToCache pst')) =
      idealCacheDerive (slot, arg.ctxRed, arg.showIndex) (prfToCache pst) := by
  simp only [PRF.evalIdealSlot, idealCacheDerive, prfToCache]
  cases ((pst.caches.lookup slot).getD []).lookup arg with
  | some y => simp only [pmf_norm]
  | none =>
    simp only [pmf_norm, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype C.Nullifier))
      (funext fun y => congrArg PMF.pure (Prod.ext rfl (funext fun t => ?_)))
    rcases t with ⟨s, c, i⟩
    by_cases hs : s = slot
    · subst hs
      rcases arg with ⟨cr, si⟩
      simp only [prfToCache, List.lookup_cons_eq_ite, ↓reduceIte, Option.getD_some,
        Function.update_apply, Prod.mk.injEq, true_and, IhatDeriveArg.mk.injEq]
    · have hfilt : (pst.caches.filter fun p => p.1 != slot).lookup s = pst.caches.lookup s := by
        rw [List.lookup_eq_map_find?, List.lookup_eq_map_find?, List.find?_filter]
        congr 2
        funext ⟨k, _⟩
        exact Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
          exact ⟨And.right, fun h => ⟨h ▸ hs, h⟩⟩)
      simp only [prfToCache, List.lookup_cons_eq_ite, hs, ↓reduceIte, hfilt, Function.update_apply,
        Prod.mk.injEq, false_and]

private lemma toIdealCacheState_step [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : PrfJointState C) :
    (prfJointOracle cfg dummyMsg true b q st).map
        (fun (a, st') => (a, (⟨st'.sim, prfToCache st'.prf⟩ : IdealCacheState C))) =
      idealCacheOracle cfg dummyMsg b q ⟨st.sim, prfToCache st.prf⟩ := by
  have hsm := stateMap_ihatUnlinkSimStep (prfToCache (C := C)) cfg b
    (sk₁ := pure dummyMsg.nfKey) (sk₂ := pure dummyMsg.nfKey)
    (dc₁ := fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
      (0, cfg.mint.com.eval dummyMsg r)))
    (dc₂ := fun _ => StateT.lift (cfg.mint.com.openSample.eval.map fun r =>
      (0, cfg.mint.com.eval dummyMsg r)))
    (di₁ := fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
    (di₂ := fun _ s => StateT.lift (cfg.mint.issueProof.simProve s).eval)
    (dd₁ := fun tid _ arg pst => (PRF.evalIdealSlot tid arg pst).eval)
    (dd₂ := fun tid _ arg => idealCacheDerive (tid, arg.ctxRed, arg.showIndex))
    (dr₁ := fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
    (dr₂ := fun _ s _ => StateT.lift ((cfg.redeemSys.simProve s).eval.map some))
    (fun _ => PMF.pure_map _ _)
    (fun _ _ => by simp only [StateT.lift, pmf_norm])
    (fun _ _ _ => by simp only [StateT.lift, pmf_norm])
    (fun tid _ arg pst => toIdealCache_evalIdealSlot tid arg pst)
    (fun _ _ _ _ => by simp only [StateT.lift, pmf_norm])
    q st.sim st.prf
  have hmap := congrArg (PMF.map
    fun (x : (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) ×
        (NfTuple C → Option C.Nullifier)) =>
      match x with | ⟨⟨r, s'⟩, c'⟩ => (r, (⟨s', c'⟩ : IdealCacheState C))) hsm
  simpa only [prfJointOracle, prfSimStep, idealCacheOracle, ↓reduceIte, PMF.map_comp,
    Function.comp_def] using hmap

private structure IdealInv (cfg : IhatConfig C) (ic : IdealCacheState C) : Prop where
  tokens_valid : ∀ ht ∈ ic.sim.tokens,
    cfg.mint.sig.verify ht.pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig = true
  disjoint : ∀ n ∈ ic.sim.normQueries, ∀ r ∈ ic.sim.chalQueries,
    normTuple n ≠ chalTuple false r ∧ normTuple n ≠ chalTuple true r
  pattern : ∀ r₁ ∈ ic.sim.chalQueries, ∀ r₂ ∈ ic.sim.chalQueries,
    chalTuple false r₁ = chalTuple false r₂ ↔ chalTuple true r₁ = chalTuple true r₂
  cache_supp : ∀ k, (ic.cache k).isSome →
    (∃ n ∈ ic.sim.normQueries, normTuple n = k) ∨
    (∃ r ∈ ic.sim.chalQueries, chalTuple false r = k)

private def swapCache [DecidableEq C.Context] (ic : IdealCacheState C) : IdealCacheState C where
  sim := ic.sim
  cache k :=
    match ic.sim.chalQueries.find? fun r => decide (chalTuple true r = k) with
    | some r => ic.cache (chalTuple false r)
    | none =>
      if ic.sim.normQueries.any fun n => decide (normTuple n = k) then ic.cache k else none

omit [DecidableEq C.PK] in
private lemma swapCache_sim [DecidableEq C.Context] (ic : IdealCacheState C) :
    (swapCache ic).sim = ic.sim := rfl

omit [DecidableEq C.PK] in
private lemma not_collidesWithChallenge_tuple [DecidableEq C.Context]
    {chals : List (IHAT.UnlinkChalRecord (ihatTypes C))}
    {tid : ℕ} {ctxRed : C.Context} {showIndex : ℕ}
    (hcol : IHAT.collidesWithChallenge chals tid ctxRed showIndex = false)
    {r : IHAT.UnlinkChalRecord (ihatTypes C)} (hr : r ∈ chals) :
    (tid, ctxRed, showIndex) ≠ chalTuple false r ∧
    (tid, ctxRed, showIndex) ≠ chalTuple true r := by
  have hf := List.any_eq_false.mp hcol r hr
  simp only [decide_eq_true_eq, not_or] at hf
  exact ⟨fun h => hf.1 (by cases h; exact ⟨rfl, rfl, rfl⟩),
    fun h => hf.2 (by cases h; exact ⟨rfl, rfl, rfl⟩)⟩

omit [DecidableEq C.PK] in
private lemma find?_chalTuple_eq_none_of_not_collides [DecidableEq C.Context]
    {chals : List (IHAT.UnlinkChalRecord (ihatTypes C))}
    {tid : ℕ} {ctxRed : C.Context} {showIndex : ℕ}
    (hcol : IHAT.collidesWithChallenge chals tid ctxRed showIndex = false) :
    chals.find? (fun r => decide (chalTuple true r = (tid, ctxRed, showIndex))) = none :=
  List.find?_eq_none.mpr fun r hr => by
    simp only [decide_eq_true_eq]
    exact (not_collidesWithChallenge_tuple hcol hr).2.symm

omit [DecidableEq C.PK] in
private lemma chalTuple_iff_of_preservesChallengePattern [DecidableEq C.Context]
    {chals : List (IHAT.UnlinkChalRecord (ihatTypes C))}
    {tid0 tid1 : ℕ} {ctxRed : C.Context} {showIndex0 showIndex1 : ℕ}
    (hpat : IHAT.preservesChallengePattern chals tid0 tid1 ctxRed showIndex0 showIndex1 = true)
    {r : IHAT.UnlinkChalRecord (ihatTypes C)} (hr : r ∈ chals) :
    chalTuple false (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
        IHAT.UnlinkChalRecord (ihatTypes C)) = chalTuple false r ↔
    chalTuple true (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
        IHAT.UnlinkChalRecord (ihatTypes C)) = chalTuple true r := by
  have hp := List.all_eq_true.mp hpat r hr
  simp only [decide_eq_true_eq] at hp
  simpa only [chalTuple, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] using hp

private lemma idealInv_preserve_redeem [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    {cfg : IhatConfig C} {ic : IdealCacheState C} (hic : IdealInv cfg ic)
    {tid : ℕ} {ctxRed : C.Context} {showIndex : ℕ}
    (hcol : IHAT.collidesWithChallenge ic.sim.chalQueries tid ctxRed showIndex = false)
    {nf : C.Nullifier} {cache' : NfTuple C → Option C.Nullifier}
    (hder : (nf, cache') ∈ (idealCacheDerive (tid, ctxRed, showIndex) ic.cache).support) :
    IdealInv cfg
      ⟨{ ic.sim with normQueries := ⟨tid, ctxRed, showIndex⟩ :: ic.sim.normQueries }, cache'⟩ := by
  refine ⟨hic.tokens_valid, fun n hn r hr =>
    (List.mem_cons.mp hn).elim (fun h => h ▸ not_collidesWithChallenge_tuple hcol hr)
      (fun h => hic.disjoint n h r hr),
    hic.pattern, fun k hk => ?_⟩
  dsimp only [idealCacheDerive] at hder
  cases hc : ic.cache (tid, ctxRed, showIndex) <;> simp only [hc] at hder <;> supp_cases hder
  · by_cases hkeq : k = (tid, ctxRed, showIndex)
    · exact Or.inl ⟨⟨tid, ctxRed, showIndex⟩, List.mem_cons_self, hkeq.symm⟩
    · dsimp only at hk
      rw [Function.update_of_ne hkeq] at hk
      exact (hic.cache_supp k hk).elim (fun ⟨n, hn, h⟩ => Or.inl ⟨n, List.mem_cons_of_mem _ hn, h⟩)
        Or.inr
  · exact (hic.cache_supp k hk).elim (fun ⟨n, hn, h⟩ => Or.inl ⟨n, List.mem_cons_of_mem _ hn, h⟩)
      Or.inr

private lemma idealInv_preserve_challenge [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    {cfg : IhatConfig C} {ic : IdealCacheState C} (hic : IdealInv cfg ic)
    {tid0 tid1 : ℕ} {ctxRed : C.Context} {showIndex0 showIndex1 : ℕ}
    (hnot0 : (⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      ic.sim.normQueries)
    (hnot1 : (⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      ic.sim.normQueries)
    (hpat : IHAT.preservesChallengePattern ic.sim.chalQueries tid0 tid1 ctxRed
      showIndex0 showIndex1 = true)
    {cache' : NfTuple C → Option C.Nullifier}
    (hcache : cache' = ic.cache ∨
      ∃ nf, (nf, cache') ∈ (idealCacheDerive (tid0, ctxRed, showIndex0) ic.cache).support) :
    IdealInv cfg
      ⟨{ ic.sim with
          chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: ic.sim.chalQueries },
        cache'⟩ := by
  let rNew : IHAT.UnlinkChalRecord (ihatTypes C) := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩
  refine ⟨hic.tokens_valid, fun n hn r hr => ?_, fun r₁ hr₁ r₂ hr₂ => ?_, fun k hk => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun h => hnot0 (by rcases n with ⟨t, c, i⟩; cases h; exact hn),
        fun h => hnot1 (by rcases n with ⟨t, c, i⟩; cases h; exact hn)⟩
    · exact hic.disjoint n hn r hr
  · rcases List.mem_cons.mp hr₁ with rfl | hr₁ <;> rcases List.mem_cons.mp hr₂ with rfl | hr₂
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact chalTuple_iff_of_preservesChallengePattern hpat hr₂
    · exact ⟨fun h => ((chalTuple_iff_of_preservesChallengePattern hpat hr₁).mp h.symm).symm,
        fun h => ((chalTuple_iff_of_preservesChallengePattern hpat hr₁).mpr h.symm).symm⟩
    · exact hic.pattern r₁ hr₁ r₂ hr₂
  · have hold : ∀ k, (ic.cache k).isSome →
        (∃ n ∈ ic.sim.normQueries, normTuple n = k) ∨
        (∃ r ∈ rNew :: ic.sim.chalQueries, chalTuple false r = k) := fun k' hk' =>
      (hic.cache_supp k' hk').elim Or.inl fun ⟨r, hr, h⟩ => Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
    rcases hcache with rfl | ⟨nf, hder⟩
    · exact hold k hk
    · dsimp only [idealCacheDerive] at hder
      cases hc : ic.cache (tid0, ctxRed, showIndex0) <;> simp only [hc] at hder <;> supp_cases hder
      · by_cases hkeq : k = (tid0, ctxRed, showIndex0)
        · exact Or.inr ⟨rNew, List.mem_cons_self, hkeq.symm⟩
        · dsimp only at hk
          rw [Function.update_of_ne hkeq] at hk
          exact hold k hk
      · exact hold k hk

private lemma idealInv_preserve [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (ic : IdealCacheState C) (hic : IdealInv cfg ic)
    (res : IHAT.unlinkReply (ihatTypes C) q) (ic' : IdealCacheState C)
    (hsupp : (res, ic') ∈ (idealCacheOracle cfg dummyMsg false q ic).support) :
    IdealInv cfg ic' := by
  dsimp only [idealCacheOracle] at hsupp
  supp_cases hsupp with ⟨⟨⟨_, s'⟩, c'⟩, hstep, _, rfl⟩
  refine ihatUnlinkSimStep_stateT_preserve cfg false (fun s c => IdealInv cfg ⟨s, c⟩) hic hstep
    (fun _ _ _ _ _ _ _ _ _ h1 h2 h3 => by
      simp only [stateT_pmf_pure, stateT_pmf_lift] at h1 h2 h3
      supp_cases h1
      supp_cases h2
      supp_cases h3
      exact ⟨hic.tokens_valid, hic.disjoint, hic.pattern, hic.cache_supp⟩)
    (fun _ _ _ _ => ⟨fun hv => ⟨fun ht hht => (List.mem_append.mp hht).elim (hic.tokens_valid ht)
        fun h => by
          cases List.mem_singleton.mp h
          exact hv,
        hic.disjoint, hic.pattern, hic.cache_supp⟩,
      fun _ => ⟨hic.tokens_valid, hic.disjoint, hic.pattern, hic.cache_supp⟩⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hcol h1 h2 => by
      simp only [stateT_pmf_lift] at h2
      supp_cases h2
      exact ⟨(fun h => nomatch h), fun _ _ => idealInv_preserve_redeem hic hcol h1⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ha =>
      ⟨idealInv_preserve_challenge hic ha.not_norm0 ha.not_norm1 ha.pattern (Or.inl rfl),
        fun _ nf _ _ _ hd hr => by
          simp only [stateT_pmf_lift] at hr
          supp_cases hr
          exact idealInv_preserve_challenge hic ha.not_norm0 ha.not_norm1 ha.pattern
            (Or.inr ⟨nf, hd⟩)⟩)

private lemma swapCache_chal_eq [DecidableEq C.Context]
    {cfg : IhatConfig C} {ic : IdealCacheState C} (hic : IdealInv cfg ic)
    {tid0 tid1 : ℕ} {ctxRed : C.Context} {showIndex0 showIndex1 : ℕ}
    (hnot0 : (⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      ic.sim.normQueries)
    (hnot1 : (⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      ic.sim.normQueries)
    (hpat : IHAT.preservesChallengePattern ic.sim.chalQueries tid0 tid1 ctxRed
      showIndex0 showIndex1 = true) :
    (swapCache ic).cache (tid1, ctxRed, showIndex1) = ic.cache (tid0, ctxRed, showIndex0) := by
  dsimp only [swapCache]
  cases hf : ic.sim.chalQueries.find?
      (fun r => decide (chalTuple true r = (tid1, ctxRed, showIndex1))) with
  | some r =>
    dsimp only
    have heq1 : chalTuple true (⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :
        IHAT.UnlinkChalRecord (ihatTypes C)) = chalTuple true r :=
      (of_decide_eq_true (List.find?_some (p := fun r =>
        decide (chalTuple true r = (tid1, ctxRed, showIndex1))) hf)).symm
    rw [← (chalTuple_iff_of_preservesChallengePattern hpat (List.mem_of_find?_eq_some hf)).mpr heq1]
    rfl
  | none =>
    dsimp only
    have hnotAny : (ic.sim.normQueries.any fun n =>
        decide (normTuple n = (tid1, ctxRed, showIndex1))) = false :=
      List.any_eq_false.mpr fun n hn => by
        simp only [decide_eq_true_eq]
        intro h
        exact hnot1 (by rcases n with ⟨t, c, i⟩; cases h; exact hn)
    simp only [hnotAny, Bool.false_eq_true, ↓reduceIte]
    cases hc : ic.cache (tid0, ctxRed, showIndex0) with
    | none => rfl
    | some y =>
      rcases hic.cache_supp (tid0, ctxRed, showIndex0) (by simp only [hc, Option.isSome_some]) with
        ⟨n, hn, heq⟩ | ⟨r, hr, heq⟩
      · exact (hnot0 (by
          rcases n with ⟨t, c, i⟩
          simp only [normTuple, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          exact hn)).elim
      · have hne1 : chalTuple true r ≠ (tid1, ctxRed, showIndex1) := by
          simpa only [decide_eq_true_eq] using List.find?_eq_none.mp hf r hr
        exact (hne1
          ((chalTuple_iff_of_preservesChallengePattern hpat hr).mp heq.symm).symm).elim

private lemma swapCache_chal_update [DecidableEq C.Context]
    {cfg : IhatConfig C} {ic : IdealCacheState C} (hic : IdealInv cfg ic)
    {tid0 tid1 : ℕ} {ctxRed : C.Context} {showIndex0 showIndex1 : ℕ}
    (hnot0 : (⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      ic.sim.normQueries)
    (hnot1 : (⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      ic.sim.normQueries)
    (hpat : IHAT.preservesChallengePattern ic.sim.chalQueries tid0 tid1 ctxRed
      showIndex0 showIndex1 = true)
    (y? : Option C.Nullifier) :
    let rNew : IHAT.UnlinkChalRecord (ihatTypes C) := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩
    let st' := { ic.sim with chalQueries := rNew :: ic.sim.chalQueries }
    let c0' := match y? with
      | none => ic.cache
      | some y => Function.update ic.cache (tid0, ctxRed, showIndex0) (some y)
    let c1' := match y? with
      | none => (swapCache ic).cache
      | some y => Function.update (swapCache ic).cache (tid1, ctxRed, showIndex1) (some y)
    swapCache ⟨st', c0'⟩ = ⟨st', c1'⟩ := by
  intro rNew st' c0' c1'
  refine congrArg (IdealCacheState.mk st') (funext fun k => ?_)
  dsimp only [swapCache, st']
  rw [List.find?_cons]
  by_cases hk : chalTuple true rNew = k
  · subst hk
    simp only [decide_true, chalTuple, rNew, ↓reduceIte, Bool.false_eq_true]
    cases y? with
    | none => exact (swapCache_chal_eq hic hnot0 hnot1 hpat).symm
    | some y => simp only [c0', c1', Function.update_self]
  · simp only [hk, decide_false]
    cases y? with
    | none => rfl
    | some y =>
      dsimp only [c0', c1']
      have hk1 : k ≠ (tid1, ctxRed, showIndex1) := Ne.symm hk
      rw [Function.update_of_ne hk1]
      cases hf : ic.sim.chalQueries.find? (fun r => decide (chalTuple true r = k)) with
      | some r =>
        dsimp only
        have heq1 : chalTuple true r = k :=
          of_decide_eq_true (List.find?_some (p := fun r => decide (chalTuple true r = k)) hf)
        have hne0 : chalTuple false r ≠ (tid0, ctxRed, showIndex0) := fun h =>
          hk (((chalTuple_iff_of_preservesChallengePattern hpat
            (List.mem_of_find?_eq_some hf)).mp h.symm).trans heq1)
        dsimp only [swapCache]
        rw [hf]
        exact Function.update_of_ne hne0 _ _
      | none =>
        dsimp only
        dsimp only [swapCache]
        rw [hf]
        split_ifs with hmem
        · obtain ⟨n, hn, heq⟩ := List.any_eq_true.mp hmem
          have hne0 : k ≠ (tid0, ctxRed, showIndex0) := fun h =>
            hnot0 (by
              have heq' := of_decide_eq_true heq
              rw [h] at heq'
              rcases n with ⟨t, c, i⟩
              simp only [normTuple, Prod.mk.injEq] at heq'
              rcases heq' with ⟨rfl, rfl, rfl⟩
              exact hn)
          exact Function.update_of_ne hne0 _ _
        · rfl

private lemma swapCache_redeem_eq [DecidableEq C.Context]
    {cfg : IhatConfig C} {ic : IdealCacheState C} (hic : IdealInv cfg ic)
    {tid : ℕ} {ctxRed : C.Context} {showIndex : ℕ}
    (hcol : IHAT.collidesWithChallenge ic.sim.chalQueries tid ctxRed showIndex = false) :
    (swapCache ic).cache (tid, ctxRed, showIndex) = ic.cache (tid, ctxRed, showIndex) := by
  dsimp only [swapCache]
  rw [find?_chalTuple_eq_none_of_not_collides hcol]
  split_ifs with hmem
  · rfl
  · cases hc : ic.cache (tid, ctxRed, showIndex) with
    | none => rfl
    | some y =>
      rcases hic.cache_supp (tid, ctxRed, showIndex) (by simp only [hc, Option.isSome_some]) with
        ⟨n, hn, heq⟩ | ⟨r, hr, heq⟩
      · exact absurd (List.any_eq_true.mpr ⟨n, hn, decide_eq_true heq⟩) hmem
      · exact absurd heq.symm (not_collidesWithChallenge_tuple hcol hr).1

private lemma swapCache_redeem_update [DecidableEq C.Context]
    {cfg : IhatConfig C} {ic : IdealCacheState C} (hic : IdealInv cfg ic)
    {tid : ℕ} {ctxRed : C.Context} {showIndex : ℕ}
    (hcol : IHAT.collidesWithChallenge ic.sim.chalQueries tid ctxRed showIndex = false)
    (y? : Option C.Nullifier) :
    swapCache ⟨{ ic.sim with normQueries := ⟨tid, ctxRed, showIndex⟩ :: ic.sim.normQueries },
      match y? with
      | none => ic.cache
      | some y => Function.update ic.cache (tid, ctxRed, showIndex) (some y)⟩ =
    ⟨{ ic.sim with normQueries := ⟨tid, ctxRed, showIndex⟩ :: ic.sim.normQueries },
      match y? with
      | none => (swapCache ic).cache
      | some y => Function.update (swapCache ic).cache (tid, ctxRed, showIndex) (some y)⟩ := by
  have hce := swapCache_redeem_eq hic hcol
  refine congrArg (IdealCacheState.mk _) (funext fun k => ?_)
  have hnt : normTuple (C := C) ⟨tid, ctxRed, showIndex⟩ = (tid, ctxRed, showIndex) := rfl
  cases y? with
  | none =>
    dsimp only [swapCache]
    cases hf : ic.sim.chalQueries.find? (fun r => decide (chalTuple true r = k)) with
    | some r => rfl
    | none =>
      dsimp only
      rw [List.any_cons, hnt]
      by_cases hk : (tid, ctxRed, showIndex) = k
      · subst hk
        simp only [decide_true, Bool.true_or, ↓reduceIte]
        have hce' := hce.symm
        dsimp only [swapCache] at hce'
        rw [find?_chalTuple_eq_none_of_not_collides hcol] at hce'
        exact hce'
      · simp only [hk, decide_false, Bool.false_or]
  | some y =>
    dsimp only [swapCache]
    cases hf : ic.sim.chalQueries.find? (fun r => decide (chalTuple true r = k)) with
    | some r =>
      dsimp only
      have hr := List.mem_of_find?_eq_some hf
      have hne : k ≠ (tid, ctxRed, showIndex) :=
        of_decide_eq_true (List.find?_some (p := fun r => decide (chalTuple true r = k)) hf) ▸
          (not_collidesWithChallenge_tuple hcol hr).2.symm
      rw [Function.update_of_ne hne,
        Function.update_of_ne (not_collidesWithChallenge_tuple hcol hr).1.symm, hf]
    | none =>
      dsimp only
      rw [List.any_cons, hnt]
      by_cases hk : (tid, ctxRed, showIndex) = k
      · subst hk
        simp only [decide_true, Bool.true_or, ↓reduceIte, Function.update_self]
      · simp only [hk, decide_false, Bool.false_or, Function.update_of_ne (Ne.symm hk)]
        rw [hf]

private lemma swapCache_challenge_step [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (ic : IdealCacheState C) (hic : IdealInv cfg ic)
    (tid0 tid1 : ℕ) (anchors : List (ihatTypes C).PK) (ctxRed : (ihatTypes C).Context)
    (chal : (ihatTypes C).Challenge) (showIndex0 showIndex1 maxShows : ℕ) :
    (idealCacheOracle cfg dummyMsg false
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows) ic).map
        (fun (a, ic') => (a, swapCache ic')) =
      idealCacheOracle cfg dummyMsg true
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows)
        (swapCache ic) := by
  dsimp only [idealCacheOracle, ihatUnlinkSimStep, swapCache_sim]
  cases h0 : ic.sim.tokens[tid0]? with
  | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
  | some ht0 => cases h1 : ic.sim.tokens[tid1]? with
    | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
    | some ht1 =>
      simp only [chalAdmBool_eq]
      rcases (Bool.eq_false_or_eq_true (chalAdmBool ic.sim ht0 ht1 tid0 tid1 anchors ctxRed
          showIndex0 showIndex1 maxShows)).symm with hadm | hadm
      · simp only [hadm, Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
        rfl
      · have ha := chalAdm_of_eq_true hadm
        simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
        | false =>
          have hu := swapCache_chal_update hic ha.not_norm0 ha.not_norm1 ha.pattern none
          simpa only [Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm] using
            congrArg (fun s => PMF.pure (none, s)) hu
        | true =>
          obtain ⟨idx0, hidx0⟩ := List.exists_findLastMatchIdx?_eq_some_of_mem
            (p := fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht0.c ht0.ctxIss) ht0.sig)
            ha.pk0_mem (hic.tokens_valid ht0 (List.mem_of_getElem? h0))
          obtain ⟨idx1, hidx1⟩ := List.exists_findLastMatchIdx?_eq_some_of_mem
            (p := fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht1.c ht1.ctxIss) ht1.sig)
            ha.pk1_mem (hic.tokens_valid ht1 (List.mem_of_getElem? h1))
          have hce := swapCache_chal_eq hic ha.not_norm0 ha.not_norm1 ha.pattern
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx0, hidx1,
            stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure, idealCacheDerive, hce, pmf_norm]
          cases ic.cache (tid0, ctxRed, showIndex0) with
          | some y =>
            have hu := swapCache_chal_update hic ha.not_norm0 ha.not_norm1 ha.pattern none
            simpa only [pmf_norm] using congrArg _ (funext fun pf => by rw [hu])
          | none =>
            simp only [pmf_norm]
            exact congrArg _ (funext fun y => congrArg _ (funext fun pf => by
              have hu := swapCache_chal_update hic ha.not_norm0 ha.not_norm1 ha.pattern (some y)
              rw [hu]))

private lemma swapCache_step [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (ic : IdealCacheState C) (hic : IdealInv cfg ic) :
    (idealCacheOracle cfg dummyMsg false q ic).map (fun (a, ic') => (a, swapCache ic')) =
      idealCacheOracle cfg dummyMsg true q (swapCache ic) := by
  cases q with
  | issueStart pk ctxIss =>
    simp only [idealCacheOracle, ihatUnlinkSimStep, swapCache, stateT_pmf_bind, stateT_pmf_lift,
      stateT_pmf_pure, pmf_norm]
  | issueFinish pid resp =>
    dsimp only [idealCacheOracle, ihatUnlinkSimStep, swapCache_sim]
    cases ic.sim.pending[pid]? with
    | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
    | some pend? => cases pend? with
      | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
      | some pend => dsimp only; split <;> simp only [swapCache, stateT_pmf_pure, pmf_norm]
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [idealCacheOracle, ihatUnlinkSimStep, swapCache_sim]
    cases ic.sim.tokens[tid]? with
    | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
    | some ht =>
      dsimp only
      cases hcol : IHAT.collidesWithChallenge ic.sim.chalQueries tid ctxRed showIndex with
      | true => simp only [↓reduceIte, stateT_pmf_pure, pmf_norm]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [stateT_pmf_pure, pmf_norm]; rfl
        · cases List.findLastMatchIdx? _ anchors with
          | none => simp only [stateT_pmf_pure, pmf_norm]; rfl
          | some idx =>
            have hce := swapCache_redeem_eq hic hcol
            simp only [stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure, idealCacheDerive, hce,
              pmf_norm]
            cases ic.cache (tid, ctxRed, showIndex) with
            | some y =>
              simpa only [pmf_norm] using congrArg _ (funext fun pf => by
                rw [swapCache_redeem_update hic hcol none])
            | none =>
              simp only [pmf_norm]
              exact congrArg _ (funext fun y => congrArg _ (funext fun pf => by
                rw [swapCache_redeem_update hic hcol (some y)]))
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    exact swapCache_challenge_step cfg dummyMsg ic hic tid0 tid1 anchors ctxRed chal
      showIndex0 showIndex1 maxShows

private lemma eval_prfIdeal_eq_uniform_bool [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfProg cfg dummyMsg Q A) true).eval =
      PMF.uniformOfFintype Bool := by
  rw [eval_multiKeyPrf_prfProg cfg dummyMsg A hQ true]
  have htoCache (b : Bool) :
      (ProbOracleComp.runWith (prfJointOracle cfg dummyMsg true b) A
        ⟨⟨[], [], [], []⟩, ⟨[], []⟩⟩).map Prod.fst =
      (ProbOracleComp.runWith (idealCacheOracle cfg dummyMsg b) A
        ⟨⟨[], [], [], []⟩, fun _ => none⟩).map Prod.fst := by
    have h1 := congrArg (·.map Prod.fst) (ProbOracleComp.runWith_map_state
      (prfJointOracle cfg dummyMsg true b) (idealCacheOracle cfg dummyMsg b)
      (fun st => ⟨st.sim, prfToCache st.prf⟩) (toIdealCacheState_step cfg dummyMsg b)
      A ⟨⟨[], [], [], []⟩, ⟨[], []⟩⟩)
    have hnil : prfToCache (C := C) ⟨[], []⟩ = fun _ => none := funext fun ⟨_, _, _⟩ => rfl
    simpa only [PMF.map_comp, Function.comp_def, hnil] using h1
  have hswap :
      (ProbOracleComp.runWith (idealCacheOracle cfg dummyMsg false) A
        ⟨⟨[], [], [], []⟩, fun _ => none⟩).map Prod.fst =
      (ProbOracleComp.runWith (idealCacheOracle cfg dummyMsg true) A
        ⟨⟨[], [], [], []⟩, fun _ => none⟩).map Prod.fst := by
    have h2 := ProbOracleComp.runWith_map_fst_of_invariant
      (idealCacheOracle cfg dummyMsg false) (idealCacheOracle cfg dummyMsg true)
      swapCache (IdealInv cfg) (idealInv_preserve cfg dummyMsg)
      (swapCache_step cfg dummyMsg) A ⟨⟨[], [], [], []⟩, fun _ => none⟩
      ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => nomatch h)⟩
    simpa only [swapCache, List.find?_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte] using h2
  have hconst (b : Bool) :
      (ProbOracleComp.runWith (prfJointOracle cfg dummyMsg true b) A
        ⟨⟨[], [], [], []⟩, ⟨[], []⟩⟩).map Prod.fst =
      (ProbOracleComp.runWith (idealCacheOracle cfg dummyMsg true) A
        ⟨⟨[], [], [], []⟩, fun _ => none⟩).map Prod.fst := by
    rw [htoCache b]
    cases b <;> [exact hswap; rfl]
  simp only [bitGame, hconst]
  exact Game.uniform_bool_bind_map_beq_const _

/-! ### Main concrete unlinkability & issuer-hiding reduction -/

/-- **Concrete unified malicious-Anchor/Moderator unlinkability & issuer-hiding reduction lemma for
`commitProveIHAT`:** bounds the distinguishing advantage on the unmodified `IHAT.unlinkExperiment`
(with or without wire caps) by `2 * Adv^{SO-ZK} + 2 * Q * Adv^{hide} + 2 * Q * Adv^{PRF}`.
Query-bounded concrete reduction lemma (no PPT runtime certificate; `#7068`). Requires NO
`sig.Correct`, `issueProof.Complete`, or `redeemSys.Complete` hypothesis. -/
theorem commitProveIHAT_unlinkExperiment_advantage_le
    [DecidableEq C.Context] [DecidableEq C.Com] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Experiment.advantage
        (IHAT.unlinkExperiment (commitProveIHAT cfg) A false)
        (IHAT.unlinkExperiment (commitProveIHAT cfg) A true) ≤
      2 * secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
            (ihatUnlinkZKDist cfg A) +
      2 * (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg dummyMsg Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg dummyMsg Q A) true) +
      2 * (Q : ℝ≥0) * prfAdvantage cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfDist cfg dummyMsg Q A) := by
  have hbit := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b => (IHAT.unlinkExperiment (commitProveIHAT cfg) A b).eval)
  change Experiment.advantage _ _ = 2 * Game.advantage (bitGame _) (PMF.uniformOfFintype Bool)
    at hbit
  rw [hbit, ← eval_zkDist_false cfg A, ← eval_prfIdeal_eq_uniform_bool cfg dummyMsg A hQ]
  have hhide := Commitment.adaptiveMultiCommit_hiding_eq cfg.mint.com.toCommitmentScheme dummyMsg
    (fun _ => ihatUnlinkHideProg cfg dummyMsg A)
    (fun _ _ => ihatUnlinkHideProg_queryBound cfg dummyMsg A hQ)
  have hprf := PRF.multiKeyPrf_advantage_eq cfg.nfKeyGen cfg.deriveEval Q
    (ihatUnlinkPrfProg cfg dummyMsg Q A)
    ((ihatUnlinkPrfProg_queriesSatisfy_gen cfg dummyMsg Q A).mono fun _ h => h.1)
  have hsum :
      Game.advantage
        (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
          (ihatUnlinkZKDist cfg A) false).eval
        (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
          (ihatUnlinkPrfProg cfg dummyMsg Q A) true).eval ≤
      secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatUnlinkZKDist cfg A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg dummyMsg Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg dummyMsg Q A) true) +
      (Q : ℝ≥0) * prfAdvantage cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfDist cfg dummyMsg Q A) := by
    have h1 : Game.advantage
        (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
          (ihatUnlinkZKDist cfg A) false).eval
        (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
          (fun _ => ihatUnlinkHideProg cfg dummyMsg A) false).eval ≤
        secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
          (ihatUnlinkZKDist cfg A) := by
      rw [← eval_zkDist_true cfg dummyMsg A]
    have h2 : Game.advantage
        (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
          (fun _ => ihatUnlinkHideProg cfg dummyMsg A) false).eval
        (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
          (ihatUnlinkPrfProg cfg dummyMsg Q A) false).eval ≤
        (Q : ℝ≥0) * Experiment.advantage
          (cfg.mint.com.toCommitmentScheme.hidingExperiment
            (ihatUnlinkHideDist cfg dummyMsg Q A) false)
          (cfg.mint.com.toCommitmentScheme.hidingExperiment
            (ihatUnlinkHideDist cfg dummyMsg Q A) true) := by
      rw [← eval_hideProg_true_eq_prfReal cfg dummyMsg A hQ]; exact le_of_eq hhide
    game_trans using [h1, h2, le_of_eq hprf]
    exact le_rfl
  calc _ ≤ 2 * (_ + _ + _) := mul_le_mul_of_nonneg_left hsum (zero_le (a := (2 : ℝ≥0)))
    _ = _ := by simp only [mul_add, mul_assoc]

end Unlinkability

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : IhatCarriers :=
      { PK := Bool, SK := Bool, Context := Bool, Challenge := Unit, NfKey := Fin 2
        Nullifier := Fin 2, Com := Fin 2, Opening := Unit, Target := Fin 2, Sig := Unit
        IssueProof := Unit, RedeemProof := Unit }
    let cfg : IhatConfig C :=
      let com : BlindCom (IhatComMsg (Fin 2) Bool) (Fin 2) Unit := ⟨pure (), fun _ _ => 0⟩
      let sig : Signature.Scheme Bool Bool (Fin 2) Unit :=
        ⟨pure (true, true), fun _ _ => pure (), fun pk _ _ => !pk⟩
      let drv : Fin 2 → Bool → ℕ → Fin 2 := fun k _ idx => if idx = 0 then k else 0
      { nfKeyGen := ProbComp.unifFin 1
        deriveNf := drv
        proofFreeIssue := true
        maxShowsCap := some 2
        maxAnchorsCap := some 2
        mint :=
          { com := com, tag := fun c _ => c, sig := sig
            issueProof :=
              { rel := IhatIssueRel true com, prove := fun _ _ => pure ()
                verify := fun _ _ => true, simProve := fun _ => pure () } }
        redeemSys :=
          { rel := IhatRedeemRel (some 2) (some 2) drv com (fun c _ => c) sig
            prove := fun _ _ => pure (), verify := fun _ _ => true, simProve := fun _ => pure () }
        issueRel_iff := fun _ _ => Iff.rfl, redeemRel_iff := fun _ _ => Iff.rfl }
    let dummyMsg : IhatComMsg (Fin 2) Bool := ⟨0, false⟩
    let A0 : IHAT.UnlinkAdversary (ihatTypes C) := pure true
    let A3 : IHAT.UnlinkAdversary (ihatTypes C) := do
      let _ ← ProbOracleComp.query (IHAT.UnlinkQuery.issueStart (T := ihatTypes C) false false)
      let _ ← ProbOracleComp.query (IHAT.UnlinkQuery.issueFinish (T := ihatTypes C) 0 ())
      let rreq? ← ProbOracleComp.query
        (IHAT.UnlinkQuery.challenge (T := ihatTypes C) 0 0 [false] false () 0 1 2)
      return match rreq? with | some r => decide (r.nf = 0) | none => false
    (ihatUnlinkZKDist cfg A3).IsQueryBounded 6 ∧
    (ihatUnlinkHideProg cfg dummyMsg A3).IsQueryBounded 3 ∧
    (ihatUnlinkPrfDist cfg dummyMsg 3 A3).IsQueryBounded 3 ∧
    (ihatUnlinkPrfDist cfg dummyMsg 3 A3).QueriesSatisfy (fun arg => arg.showIndex < 2) ∧
    Experiment.advantage
      (IHAT.unlinkExperiment (commitProveIHAT cfg) A0 false)
      (IHAT.unlinkExperiment (commitProveIHAT cfg) A0 true) = 0 ∧
    Experiment.advantage
      (IHAT.unlinkExperiment (commitProveIHAT cfg) A3 false)
      (IHAT.unlinkExperiment (commitProveIHAT cfg) A3 true) = 1 / 2 ∧
    Experiment.advantage
      (IHAT.unlinkExperiment (commitProveIHAT cfg) A3 false)
      (IHAT.unlinkExperiment (commitProveIHAT cfg) A3 true) ≤
      2 * secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
            (ihatUnlinkZKDist cfg A3) +
      2 * (3 : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg dummyMsg 3 A3) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist cfg dummyMsg 3 A3) true) +
      2 * (3 : ℝ≥0) * prfAdvantage cfg.nfKeyGen cfg.deriveEval
        (ihatUnlinkPrfDist cfg dummyMsg 3 A3) := by
  intro C cfg dummyMsg A0 A3
  have hQ0 : A0.IsQueryBounded 0 := .pure true 0
  have hQ3 : A3.IsQueryBounded 3 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure
  refine ⟨ihatUnlinkZKDist_queryBound cfg A3 hQ3,
    ihatUnlinkHideProg_queryBound cfg dummyMsg A3 hQ3,
    ihatUnlinkPrfDist_queryBound cfg dummyMsg A3 hQ3,
    ihatUnlinkPrfDist_queriesSatisfy cfg dummyMsg 3 A3,
    ?_, NNReal.eq ?_, commitProveIHAT_unlinkExperiment_advantage_le cfg dummyMsg A3 hQ3⟩
  · have hle := commitProveIHAT_unlinkExperiment_advantage_le cfg dummyMsg A0 hQ0
    have hzk0 : secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatUnlinkZKDist cfg A0) = 0 :=
      secretOpeningZKAdvantage_eq_zero_of_eval_eq _ _ _
        (fun s w _ => by cases s <;> cases w <;> rfl) _
    simpa only [hzk0, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add,
      nonpos_iff_eq_zero] using hle
  · have heval (b : Bool) : (IHAT.unlinkExperiment (commitProveIHAT cfg) A3 b).eval =
        if b then PMF.pure true
        else (PMF.uniformOfFintype (Fin 2)).map fun k => decide (k = 0) := by
      simp only [IHAT.unlinkExperiment, commitProveIHAT, cfg, A3, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure]
      cases b <;>
        simp only [StateT.run, IHAT.unlinkOracle, IHAT.challengeAdmissible, IHAT.validAnchorSet,
          IHAT.preservesChallengePattern, IhatConfig.withinCaps, withinCap, List.findLastMatchIdx?,
          List.length_nil, List.length_singleton, List.nil_append, List.getElem?_cons_zero,
          List.set_cons_zero, List.isEmpty_cons, List.nodup_cons, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, List.mem_singleton, List.all_nil, List.foldl_cons,
          List.foldl_nil, and_self, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          Bool.and_self, Bool.and_true, decide_true, ↓reduceIte,
          show decide (0 < 2) = true from rfl, show decide (1 < 2) = true from rfl,
          show decide (2 ≤ 2) = true from rfl, show decide (1 ≤ 2) = true from rfl,
          show ¬ ((1 : ℕ) = 0) by decide, pmf_norm, PMF.bind_const]
      rw [ProbComp.eval_unifFin]; rfl
    rw [Experiment.coe_advantage, heval false, heval true]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self,
      Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num

end Cslib.Crypto.AnonymousToken.MintPresent
