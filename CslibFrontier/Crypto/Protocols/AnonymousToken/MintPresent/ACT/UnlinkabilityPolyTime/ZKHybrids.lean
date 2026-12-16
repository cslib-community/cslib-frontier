/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.UnlinkabilityPolyTime.State
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Pointwise ZK Hybrid Equivalences and Truncation Soundness for `ACT-UNLINK`

Exports the `ck`-pointwise `PMF` law equivalences needed to average the `ACT-UNLINK` zero-knowledge
hop (`H₀ → H₁`) over `ck ← cfg.com.keyGen n` before taking `Game.advantage`, together with the
query-bounded truncation soundness theorem equating the prefix-truncated word-level ZK queries
against `secretOpeningZKOracle` with the untruncated typed `actUnlinkZKJoint` kernel.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ActZKStore`: commitment-opening store maintained by
  `secretOpeningZKOracle` over `ActComMsg`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkZKJoint`: concrete `PMF` joint transition
  kernel of `actUnlinkSimStep` interacting with `secretOpeningZKOracle`.
* `Cslib.Crypto.AnonymousToken.MintPresent.queryActZKCommitWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.queryActZKProveWord`: prefix-truncated word-level
  `SecretOpeningZKQuery` oracle callers.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.runWith_actUnlinkZKJoint_real`: exact `PMF` equality
  between the `useSim = false` joint kernel and `ACT.unlinkExperiment (commitProveACT cfg)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.runWith_actUnlinkZKJoint_sim`: exact `PMF` equality
  between the `useSim = true` joint kernel and `actUnlinkHideOracle ... false`.
* `Cslib.Crypto.AnonymousToken.MintPresent.runWith_actUnlinkZKWord_eq_typed`: exact `PMF` equality
  between the truncated word-level ZK handler and `actUnlinkZKJoint` for query-bounded adversaries
  under polynomial reply bounds.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Commitment Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Prefix-truncated word-level ZK queries -/

section WordZKQueries

/-- Prefix-truncated word-level `SecretOpeningZKQuery.commit` call decoding `(cid, c)`. -/
@[expose] def queryActZKCommitWord (zkReplyBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (m : ActComMsg (List Bool) (List Bool)) : FunctionOracleComp Unit (ℕ × List Bool) := do
  let qWord := encActZKQuery (.commit m)
  let raw ← List.take (zkReplyBound n (ck.length + qWord.length)) <$>
    ProbOracleComp.query ((), qWord)
  return (Decoder.pair Decoder.nat Decoder.bits).decode raw

/-- Prefix-truncated word-level `SecretOpeningZKQuery.prove` call decoding `Option ActZKProof`. -/
@[expose] def queryActZKProveWord (zkReplyBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (handles : List ℕ) (stmt : ActZKStmt wordActCarriers) (aux : ActZKAux wordActCarriers) :
    FunctionOracleComp Unit (Option (ActZKProof wordActCarriers)) := do
  let qWord := encActZKQuery (.prove handles stmt aux)
  let raw ← List.take (zkReplyBound n (ck.length + qWord.length)) <$>
    ProbOracleComp.query ((), qWord)
  return (Decoder.option actZKProofDecoder).decode raw

end WordZKQueries

/-! ### 2. Joint ZK kernel, invariant, and `H₀`/`H₁` equivalences -/

section ZKJoint

variable {C : ActCarriers}

/-- Commitment-opening store maintained by `secretOpeningZKOracle` for ACT. -/
abbrev ActZKStore (C : ActCarriers) := List (ActComMsg C.NfSecret C.Context × C.Opening)

/-- Concrete `PMF` transition kernel of `actUnlinkSimStep` interacting with
`secretOpeningZKOracle` for `actCombinedSys cfg`. -/
@[expose] noncomputable def actUnlinkZKJoint [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (q : ACT.UnlinkQuery (actTypes C))
    (st : ActUnlinkSimState C × ActZKStore C) :
    PMF (ACT.unlinkReply (actTypes C) q × (ActUnlinkSimState C × ActZKStore C)) :=
  (ProbComp.eval (((actUnlinkSimStep cfg b
      (ProbOracleComp.sample cfg.nfSecretGen)
      (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
      (fun cid s => do
        match ← ProbOracleComp.query
            (SecretOpeningZKQuery.prove [cid] (Sum.inl s) (Sum.inl ())) with
        | some (Sum.inl pf) => return some pf
        | _ => return none)
      (fun cidOld cidNew s aux => do
        match ← ProbOracleComp.query
            (SecretOpeningZKQuery.prove [cidOld, cidNew] (Sum.inr s) (Sum.inr aux)) with
        | some (Sum.inr pf) => return some pf
        | _ => return none)
      q st.1).runState
      (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run st.2)).map
    fun ⟨⟨r, s'⟩, store'⟩ => (r, s', store')

private lemma filterMap_length_of_isSome {α β : Type} {f : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, (f x).isSome) : (xs.filterMap f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b, hfa⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp only [List.filterMap_cons, hfa, List.length_cons]
    exact congrArg Nat.succ (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma filterMap_set_of_isSome {α β : Type} {f : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, (f x).isSome) (i : ℕ) {a : α} {b : β} (ha : f a = some b) :
    (xs.set i a).filterMap f = (xs.filterMap f).set i b := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y, hfx⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    cases i with
    | zero => simp only [List.set_cons_zero, List.filterMap_cons, ha, hfx]
    | succ j =>
      simp only [List.set_cons_succ, List.filterMap_cons, hfx]
      exact congrArg (y :: ·) (ih (fun z hz => h z (List.mem_cons_of_mem x hz)) j)

private structure ActIssInv (cfg : ActConfig C) (store : ActZKStore C)
    (pi : ActUnlinkSimIss C) : Prop where
  credits_pos : 0 < pi.initialCredits
  credits_le : pi.initialCredits ≤ cfg.maxCredit
  store_ok : ∃ r, store[pi.cid]? =
    some (⟨pi.nfSec, pi.ctxIss, if cfg.proofFreeIssue then 0 else pi.initialCredits⟩, r) ∧
    cfg.mint.com.eval
      ⟨pi.nfSec, pi.ctxIss, if cfg.proofFreeIssue then 0 else pi.initialCredits⟩ r = pi.c

private structure ActSimTokInv (cfg : ActConfig C) (store : ActZKStore C)
    (pk : C.PK) (bal : ℕ) (tok : ActSimToken C) : Prop where
  t_le : tok.t ≤ cfg.maxCredit
  x_le : tok.x ≤ cfg.maxCredit
  bal_eq : tok.t + tok.x = bal
  bal_le : bal ≤ cfg.maxCredit
  init_guard : if cfg.proofFreeIssue then (tok.isInit = true → tok.t = 0) else tok.isInit = false
  sig_valid : cfg.mint.sig.verify pk (cfg.mint.tag tok.c ⟨tok.isInit, tok.x, tok.ctxIss⟩) tok.s =
    true
  store_ok : ∃ r, store[tok.cid]? = some (⟨tok.nfSec, tok.ctxIss, tok.t⟩, r) ∧
    cfg.mint.com.eval ⟨tok.nfSec, tok.ctxIss, tok.t⟩ r = tok.c

private structure ActSimPendInv (cfg : ActConfig C) (store : ActZKStore C)
    (pend : ActSimPending C) : Prop where
  tNext_le : pend.tNext ≤ cfg.maxCredit
  store_ok : ∃ r, store[pend.cidNext]? = some (⟨pend.nfSecNext, pend.ctxIss, pend.tNext⟩, r) ∧
    cfg.mint.com.eval ⟨pend.nfSecNext, pend.ctxIss, pend.tNext⟩ r = pend.cNext

private structure ActSimSlotInv (cfg : ActConfig C) (b : Bool) (store : ActZKStore C)
    (pk : C.PK) (ctxIss : C.Context) (ss : ActUnlinkSimSlot C) : Prop where
  bal0_le : ss.bal0 ≤ cfg.maxCredit
  bal1_le : ss.bal1 ≤ cfg.maxCredit
  status_ok : match ss.status with
    | .live tok =>
      tok.ctxIss = ctxIss ∧ ActSimTokInv cfg store pk (if b then ss.bal1 else ss.bal0) tok
    | .held pend =>
      pend.ctxIss = ctxIss ∧ pend.tNext = (if b then ss.bal1 else ss.bal0) ∧
        ActSimPendInv cfg store pend

private structure ActUnlinkZKInv (cfg : ActConfig C) (b : Bool)
    (st : ActUnlinkSimState C × ActZKStore C) : Prop where
  iss_ok : ∀ pi, some pi ∈ st.1.issPending → ActIssInv cfg st.2 pi
  pool_ok : ∀ pt, some pt ∈ st.1.pool → ActSimTokInv cfg st.2 pt.pk pt.bal pt.tok
  spend_ok : ∀ pps, some pps ∈ st.1.spendPending → ActSimPendInv cfg st.2 pps.pend
  pairs_ok : ∀ cp ∈ st.1.pairs,
    ActSimSlotInv cfg b st.2 cp.pk cp.ctxIss cp.leftSlot ∧
    ActSimSlotInv cfg b st.2 cp.pk cp.ctxIss cp.rightSlot

private lemma store_getElem?_append {store : ActZKStore C} {i : ℕ}
    {e x : ActComMsg C.NfSecret C.Context × C.Opening} (h : store[i]? = some x) :
    (store ++ [e])[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

private lemma ActIssInv.append_store {cfg : ActConfig C} {store : ActZKStore C}
    {pi : ActUnlinkSimIss C} (h : ActIssInv cfg store pi) (e) :
    ActIssInv cfg (store ++ [e]) pi :=
  let ⟨r, hr, hc⟩ := h.store_ok
  ⟨h.credits_pos, h.credits_le, r, store_getElem?_append hr, hc⟩

private lemma ActSimTokInv.append_store {cfg : ActConfig C} {store : ActZKStore C}
    {pk : C.PK} {bal : ℕ} {tok : ActSimToken C} (h : ActSimTokInv cfg store pk bal tok) (e) :
    ActSimTokInv cfg (store ++ [e]) pk bal tok :=
  let ⟨r, hr, hc⟩ := h.store_ok
  ⟨h.t_le, h.x_le, h.bal_eq, h.bal_le, h.init_guard, h.sig_valid, r, store_getElem?_append hr, hc⟩

private lemma ActSimPendInv.append_store {cfg : ActConfig C} {store : ActZKStore C}
    {pend : ActSimPending C} (h : ActSimPendInv cfg store pend) (e) :
    ActSimPendInv cfg (store ++ [e]) pend :=
  let ⟨r, hr, hc⟩ := h.store_ok
  ⟨h.tNext_le, r, store_getElem?_append hr, hc⟩

private lemma ActSimSlotInv.append_store {cfg : ActConfig C} {b : Bool} {store : ActZKStore C}
    {pk : C.PK} {ctxIss : C.Context} {ss : ActUnlinkSimSlot C}
    (h : ActSimSlotInv cfg b store pk ctxIss ss) (e) :
    ActSimSlotInv cfg b (store ++ [e]) pk ctxIss ss := by
  refine ⟨h.bal0_le, h.bal1_le, ?_⟩
  have hok := h.status_ok
  rcases hss : ss.status with tok | pend <;> rw [hss] at hok
  · exact ⟨hok.1, hok.2.append_store e⟩
  · obtain ⟨hctx, ht, hp⟩ := hok
    exact ⟨hctx, ht, hp.append_store e⟩

private lemma ActSimPendInv.finalize_ok {cfg : ActConfig C} {store : ActZKStore C}
    {pk : C.PK} {pend : ActSimPending C} {refund : ℕ} {sig : C.Sig}
    (h : ActSimPendInv cfg store pend) (hcap : pend.tNext + refund ≤ cfg.maxCredit)
    (hsig : cfg.mint.sig.verify pk
      (cfg.mint.tag pend.cNext ⟨false, refund, pend.ctxIss⟩) sig = true) :
    ActSimTokInv cfg store pk (pend.tNext + refund)
      ⟨pend.cidNext, pend.ctxIss, pend.nfSecNext, pend.tNext, refund, false, pend.cNext, sig⟩ :=
  ⟨h.tNext_le, by dsimp only; omega, rfl, hcap,
    by cases cfg.proofFreeIssue <;> simp, hsig, h.store_ok⟩

private lemma eval_zk_commit_query (cfg : ActConfig C) (useSim : Bool)
    (m : ActComMsg C.NfSecret C.Context) (store : ActZKStore C) :
    ((secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim
        (SecretOpeningZKQuery.commit m)).run store).eval =
      cfg.mint.com.openSample.eval.map fun r =>
        ((store.length, cfg.mint.com.eval m r), store ++ [(m, r)]) := by
  dsimp only [secretOpeningZKOracle]
  simp only [StateT.run, pmf_norm]

private lemma eval_zk_pure (cfg : ActConfig C) (useSim : Bool) {α : Type}
    (x : α × ActUnlinkSimState C) (store : ActZKStore C) :
    (ProbComp.eval (((pure x : ProbOracleComp (ActZKSpec C) _).runState
        (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run store)).map
      (fun ⟨⟨a, s'⟩, store'⟩ => (a, s', store')) = PMF.pure (x.1, x.2, store) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]

private lemma eval_zk_issueProve_query (cfg : ActConfig C) (useSim : Bool)
    (store : ActZKStore C) (c₀ : ℕ) (ctxIss : C.Context) (nfSec : C.NfSecret) (r : C.Opening)
    (hle : c₀ ≤ cfg.maxCredit) :
    let tInit := if cfg.proofFreeIssue then 0 else c₀
    let c := cfg.mint.com.eval ⟨nfSec, ctxIss, tInit⟩ r
    let e : ActComMsg C.NfSecret C.Context × C.Opening := (⟨nfSec, ctxIss, tInit⟩, r)
    ((secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim
        (SecretOpeningZKQuery.prove [store.length] (Sum.inl ⟨ctxIss, c₀, c⟩) (Sum.inl ()))).run
      (store ++ [e])).eval =
      (if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
       else cfg.mint.issueProof.prove ⟨ctxIss, c₀, c⟩ ⟨nfSec, r⟩).eval.map fun pf =>
        (some (Sum.inl pf), store ++ [e]) := by
  dsimp only
  have hrel : cfg.mint.issueProof.rel
      ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩
      ⟨nfSec, r⟩ := by
    rw [cfg.issueRel_iff]
    cases cfg.proofFreeIssue
    · exact ⟨hle, rfl⟩
    · trivial
  dsimp only [secretOpeningZKOracle]
  simp only [StateT.run, List.mapM_cons, List.mapM_nil, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    actMkWit, actCombinedSys, PresentationSystem.sum, hrel, ↓reduceIte]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]

private lemma eval_zk_issueStart [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (pk : C.PK) (c₀ : ℕ) (ctxIss : C.Context) (hpos : 0 < c₀) (hle : c₀ ≤ cfg.maxCredit) :
    actUnlinkZKJoint cfg b useSim (.issueStart pk c₀ ctxIss) (sim, store) =
      cfg.nfSecretGen.eval.bind fun nfSec =>
        cfg.mint.com.openSample.eval.bind fun r =>
          let tInit := if cfg.proofFreeIssue then 0 else c₀
          let c := cfg.mint.com.eval ⟨nfSec, ctxIss, tInit⟩ r
          (if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
           else cfg.mint.issueProof.prove ⟨ctxIss, c₀, c⟩ ⟨nfSec, r⟩).eval.map fun pf =>
            (some (sim.issPending.length, ⟨c, pf⟩),
              { sim with
                issPending := sim.issPending ++ [some ⟨store.length, pk, c₀, ctxIss, nfSec, c⟩] },
              store ++ [(⟨nfSec, ctxIss, tInit⟩, r)]) := by
  dsimp only [actUnlinkZKJoint, actUnlinkSimStep]
  simp only [hpos, hle, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    StateT.run_bind, StateT.run_lift, pmf_norm]
  refine congrArg _ (funext fun nfSec => ?_)
  rw [eval_zk_commit_query]
  simp only [pmf_norm]
  refine congrArg _ (funext fun r => ?_)
  rw [eval_zk_issueProve_query cfg useSim store c₀ ctxIss nfSec r hle]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure,
    StateT.run_pure, PMF.map, pmf_norm]

private lemma eval_zk_spendProve_query (cfg : ActConfig C) (useSim : Bool)
    (store : ActZKStore C) (pk : C.PK) (bal : ℕ) (tok : ActSimToken C)
    (htok : ActSimTokInv cfg store pk bal tok) (chal : C.Challenge) (debit : ℕ)
    (hdebit : debit ≤ bal) (nfSecNext : C.NfSecret) (rNext : C.Opening)
    {rOld : C.Opening}
    (hgetOld : store[tok.cid]? = some (⟨tok.nfSec, tok.ctxIss, tok.t⟩, rOld))
    (hcomOld : cfg.mint.com.eval ⟨tok.nfSec, tok.ctxIss, tok.t⟩ rOld = tok.c) :
    let tNext := tok.t + tok.x - debit
    let e : ActComMsg C.NfSecret C.Context × C.Opening := (⟨nfSecNext, tok.ctxIss, tNext⟩, rNext)
    let cNext := cfg.mint.com.eval ⟨nfSecNext, tok.ctxIss, tNext⟩ rNext
    let stmt := ⟨pk, tok.ctxIss, chal, cfg.deriveNf tok.nfSec, debit, cNext⟩
    let wit : ActSpendWit C.NfSecret C.Opening C.Com C.Sig :=
      ⟨tok.nfSec, tok.t, rOld, tok.x, tok.isInit, tok.c, tok.s, nfSecNext, tNext, rNext⟩
    ((secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim
        (SecretOpeningZKQuery.prove [tok.cid, store.length] (Sum.inr stmt)
          (Sum.inr ⟨tok.x, tok.isInit, tok.c, tok.s⟩))).run (store ++ [e])).eval =
      (if useSim then cfg.spendSys.simProve stmt else cfg.spendSys.prove stmt wit).eval.map
        fun pf => (some (Sum.inr pf), store ++ [e]) := by
  dsimp only
  have hbalEq := htok.bal_eq
  have hbalLe := htok.bal_le
  have hrel : cfg.spendSys.rel
      ⟨pk, tok.ctxIss, chal, cfg.deriveNf tok.nfSec, debit,
        cfg.mint.com.eval ⟨nfSecNext, tok.ctxIss, tok.t + tok.x - debit⟩ rNext⟩
      ⟨tok.nfSec, tok.t, rOld, tok.x, tok.isInit, tok.c, tok.s,
        nfSecNext, tok.t + tok.x - debit, rNext⟩ := by
    rw [cfg.spendRel_iff]
    exact ⟨htok.t_le, htok.x_le, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, htok.init_guard, rfl, hcomOld, htok.sig_valid, rfl⟩
  dsimp only [secretOpeningZKOracle]
  simp only [StateT.run, List.mapM_cons, List.mapM_nil, store_getElem?_append hgetOld,
    List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, actMkWit, actCombinedSys, PresentationSystem.sum,
    hrel, ↓reduceIte]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]

private lemma eval_zk_spend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (tid : ℕ) (pt : ActUnlinkSimPool C) (hget : sim.pool[tid]? = some (some pt))
    (htok : ActSimTokInv cfg store pt.pk pt.bal pt.tok) (chal : C.Challenge) (debit : ℕ)
    (hpos : 0 < debit) (hle : debit ≤ pt.bal) :
    ∃ rOld, store[pt.tok.cid]? = some (⟨pt.tok.nfSec, pt.tok.ctxIss, pt.tok.t⟩, rOld) ∧
      cfg.mint.com.eval ⟨pt.tok.nfSec, pt.tok.ctxIss, pt.tok.t⟩ rOld = pt.tok.c ∧
      actUnlinkZKJoint cfg b useSim (.spend tid chal debit) (sim, store) =
        cfg.nfSecretGen.eval.bind fun nfSecNext =>
          cfg.mint.com.openSample.eval.bind fun rNext =>
            let tNext := pt.bal - debit
            let cNext := cfg.mint.com.eval ⟨nfSecNext, pt.tok.ctxIss, tNext⟩ rNext
            let stmt := ⟨pt.pk, pt.tok.ctxIss, chal, cfg.deriveNf pt.tok.nfSec, debit, cNext⟩
            let wit : ActSpendWit C.NfSecret C.Opening C.Com C.Sig :=
              ⟨pt.tok.nfSec, pt.tok.t, rOld, pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s,
                nfSecNext, tNext, rNext⟩
            (if useSim then cfg.spendSys.simProve stmt
             else cfg.spendSys.prove stmt wit).eval.map fun pf =>
              (some (sim.spendPending.length, ⟨cfg.deriveNf pt.tok.nfSec, debit, cNext, pf⟩),
                { sim with
                  pool := sim.pool.set tid none
                  spendPending := sim.spendPending ++
                    [some ⟨pt.pk, ⟨store.length, pt.tok.ctxIss, nfSecNext, tNext, cNext⟩⟩] },
                store ++ [(⟨nfSecNext, pt.tok.ctxIss, tNext⟩, rNext)]) := by
  obtain ⟨rOld, hgetOld, hcomOld⟩ := htok.store_ok
  refine ⟨rOld, hgetOld, hcomOld, ?_⟩
  dsimp only [actUnlinkZKJoint, actUnlinkSimStep]
  simp only [hget, hpos, hle, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    StateT.run_bind, StateT.run_lift, pmf_norm]
  refine congrArg _ (funext fun nfSecNext => ?_)
  rw [eval_zk_commit_query]
  simp only [pmf_norm]
  refine congrArg _ (funext fun rNext => ?_)
  have hp := eval_zk_spendProve_query cfg useSim store pt.pk pt.bal pt.tok htok chal debit hle
    nfSecNext rNext hgetOld hcomOld
  dsimp only at hp
  rw [htok.bal_eq] at hp
  rw [hp]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure,
    StateT.run_pure, PMF.map, pmf_norm]

private lemma eval_zk_pairSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (pid : ℕ) (cp : ActUnlinkSimPair C) (hget : sim.pairs[pid]? = some cp)
    (slot : ACT.PairSlot) (tok : ActSimToken C) (hstat : (cp.getSlot slot).status = .live tok)
    (hssInv : ActSimSlotInv cfg b store cp.pk cp.ctxIss (cp.getSlot slot))
    (chal : C.Challenge) (debit : ℕ)
    (hpos : 0 < debit) (hle0 : debit ≤ (cp.getSlot slot).bal0)
    (hle1 : debit ≤ (cp.getSlot slot).bal1) :
    ∃ rOld, store[tok.cid]? = some (⟨tok.nfSec, cp.ctxIss, tok.t⟩, rOld) ∧
      cfg.mint.com.eval ⟨tok.nfSec, cp.ctxIss, tok.t⟩ rOld = tok.c ∧
      actUnlinkZKJoint cfg b useSim (.pairSpend pid slot chal debit) (sim, store) =
        cfg.nfSecretGen.eval.bind fun nfSecNext =>
          cfg.mint.com.openSample.eval.bind fun rNext =>
            let tNext := tok.t + tok.x - debit
            let cNext := cfg.mint.com.eval ⟨nfSecNext, cp.ctxIss, tNext⟩ rNext
            let stmt := ⟨cp.pk, cp.ctxIss, chal, cfg.deriveNf tok.nfSec, debit, cNext⟩
            let wit : ActSpendWit C.NfSecret C.Opening C.Com C.Sig :=
              ⟨tok.nfSec, tok.t, rOld, tok.x, tok.isInit, tok.c, tok.s, nfSecNext, tNext, rNext⟩
            (if useSim then cfg.spendSys.simProve stmt
             else cfg.spendSys.prove stmt wit).eval.map fun pf =>
              let ss' : ActUnlinkSimSlot C :=
                ⟨.held ⟨store.length, cp.ctxIss, nfSecNext, tNext, cNext⟩,
                  (cp.getSlot slot).bal0 - debit, (cp.getSlot slot).bal1 - debit⟩
              (some ⟨cfg.deriveNf tok.nfSec, debit, cNext, pf⟩,
                { sim with pairs := sim.pairs.set pid (cp.updateSlot slot ss') },
                store ++ [(⟨nfSecNext, cp.ctxIss, tNext⟩, rNext)]) := by
  have hok := hssInv.status_ok
  rw [hstat] at hok
  obtain ⟨hctx, htok⟩ := hok
  have hdeb : debit ≤ (if b then (cp.getSlot slot).bal1 else (cp.getSlot slot).bal0) := by
    cases b <;> [exact hle0; exact hle1]
  obtain ⟨rOld, hgetOld, hcomOld⟩ := htok.store_ok
  refine ⟨rOld, hctx ▸ hgetOld, hctx ▸ hcomOld, ?_⟩
  dsimp only [actUnlinkZKJoint, actUnlinkSimStep]
  simp only [hget, ActUnlinkSimPair.match_slot, hstat, hpos, hle0, hle1, and_self, decide_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
    StateT.run_lift, pmf_norm]
  refine congrArg _ (funext fun nfSecNext => ?_)
  rw [eval_zk_commit_query]
  simp only [pmf_norm]
  refine congrArg _ (funext fun rNext => ?_)
  have hp := eval_zk_spendProve_query cfg useSim store cp.pk _ tok htok chal debit hdeb
    nfSecNext rNext hgetOld hcomOld
  dsimp only at hp
  rw [hctx] at hp
  rw [hp]
  cases useSim <;> cases slot <;> simp only [Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runState_pure, StateT.run_pure, PMF.map, pmf_norm, ActUnlinkSimPair.updateSlot]

private lemma actUnlinkZKInv_step [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (q : ACT.UnlinkQuery (actTypes C))
    (st : ActUnlinkSimState C × ActZKStore C) (hinv : ActUnlinkZKInv cfg b st)
    (a : ACT.unlinkReply (actTypes C) q) (st' : ActUnlinkSimState C × ActZKStore C)
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim q st).support) :
    ActUnlinkZKInv cfg b st' := by
  rcases st with ⟨sim, store⟩
  cases q with
  | issueStart pk c₀ ctxIss =>
    by_cases hc : 0 < c₀ ∧ c₀ ≤ cfg.maxCredit
    · rw [eval_zk_issueStart cfg b useSim sim store pk c₀ ctxIss hc.1 hc.2] at hstep
      supp_cases hstep with ⟨nfSec, _, r, _, _, _, _, rfl⟩
      let e : ActComMsg C.NfSecret C.Context × C.Opening :=
        (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)
      refine ⟨fun pi h => (List.mem_append.mp h).elim
          (fun hm => (hinv.iss_ok pi hm).append_store e) fun hm => ?_,
        fun pt h => (hinv.pool_ok pt h).append_store e,
        fun pps h => (hinv.spend_ok pps h).append_store e,
        fun cp h => ⟨(hinv.pairs_ok cp h).1.append_store e, (hinv.pairs_ok cp h).2.append_store e⟩⟩
      simp only [List.mem_singleton, Option.some.injEq] at hm
      subst hm
      exact ⟨hc.1, hc.2, r, by simp, rfl⟩
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
      simp only [hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure,
        PMF.mem_support_pure_iff] at hstep
      cases hstep; exact hinv
  | issueFinish iid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
    rcases hget : sim.issPending[iid]? with _ | _ | pi <;>
      simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
      try exact hstep.2.symm ▸ hinv
    have hpi := hinv.iss_ok pi (List.mem_of_getElem? hget)
    have hiss' : ∀ pi', some pi' ∈ sim.issPending.set iid none → ActIssInv cfg store pi' :=
      fun pi' h => (List.mem_or_eq_of_mem_set h).elim (hinv.iss_ok pi') (fun h' => nomatch h')
    split at hstep
    · rename_i hc
      rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      cases hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hiss', fun pt h => (List.mem_append.mp h).elim (hinv.pool_ok pt) fun hm => ?_,
        hinv.spend_ok, hinv.pairs_ok⟩
      simp only [List.mem_singleton, Option.some.injEq] at hm
      subst hm
      obtain ⟨_, hle, r, hgetr, hcomr⟩ := hpi
      cases hpf : cfg.proofFreeIssue <;>
        simp only [hpf, actIssueAttr, Bool.false_eq_true, ↓reduceIte] at hc hgetr hcomr ⊢
      · exact ⟨hle, Nat.zero_le _, Nat.add_zero _, hle, by simp [hpf], hc.2, r, hgetr, hcomr⟩
      · exact ⟨Nat.zero_le _, hle, Nat.zero_add _, hle, by simp [hpf], hc.2, r, hgetr, hcomr⟩
    · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      cases hstep; exact ⟨hiss', hinv.pool_ok, hinv.spend_ok, hinv.pairs_ok⟩
  | spend tid chal debit =>
    by_cases hpt : ∃ pt, sim.pool[tid]? = some (some pt)
    · obtain ⟨pt, hget⟩ := hpt
      by_cases hc : 0 < debit ∧ debit ≤ pt.bal
      · have htok := hinv.pool_ok pt (List.mem_of_getElem? hget)
        have hbalLe := htok.bal_le
        obtain ⟨_, _, _, heval⟩ :=
          eval_zk_spend cfg b useSim sim store tid pt hget htok chal debit hc.1 hc.2
        rw [heval] at hstep
        supp_cases hstep with ⟨nfSecNext, _, rNext, _, _, _, _, rfl⟩
        let e : ActComMsg C.NfSecret C.Context × C.Opening :=
          (⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩, rNext)
        refine ⟨fun pi h => (hinv.iss_ok pi h).append_store e,
          fun pt' h => (List.mem_or_eq_of_mem_set h).elim
            (fun hm => (hinv.pool_ok pt' hm).append_store e) (fun hm => nomatch hm),
          fun pps h => (List.mem_append.mp h).elim
            (fun hm => (hinv.spend_ok pps hm).append_store e) fun hm => ?_,
          fun cp h => ⟨(hinv.pairs_ok cp h).1.append_store e,
            (hinv.pairs_ok cp h).2.append_store e⟩⟩
        simp only [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        exact ⟨by dsimp only; omega, rNext, by simp, rfl⟩
      · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
        simp only [hget, hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        exact hstep.2.symm ▸ hinv
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
      rcases hget : sim.pool[tid]? with _ | _ | pt <;>
        simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
        first | exact hstep.2.symm ▸ hinv | exact absurd ⟨pt, hget⟩ hpt
  | finalizeSpend psid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
    rcases hget : sim.spendPending[psid]? with _ | _ | pps <;>
      simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
      try exact hstep.2.symm ▸ hinv
    split at hstep
    · rename_i hc
      rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      cases hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hinv.iss_ok,
        fun pt h => (List.mem_append.mp h).elim (hinv.pool_ok pt) fun hm => ?_,
        fun pps' h => (List.mem_or_eq_of_mem_set h).elim (hinv.spend_ok pps')
          (fun h' => nomatch h'), hinv.pairs_ok⟩
      simp only [List.mem_singleton, Option.some.injEq] at hm
      subst hm
      exact (hinv.spend_ok pps (List.mem_of_getElem? hget)).finalize_ok hc.1 hc.2
    · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      cases hstep; exact hinv
  | pair tid0 tid1 =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
    split at hstep
    · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep; cases hstep; exact hinv
    · rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
        rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
        simp only [h0, h1, eval_zk_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
        try exact hstep.2.symm ▸ hinv
      split at hstep
      · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep; cases hstep; exact hinv
      · rename_i hc
        rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
        cases hstep
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
        have hpt0 := hinv.pool_ok pt0 (List.mem_of_getElem? h0)
        have hpt1 := hinv.pool_ok pt1 (List.mem_of_getElem? h1)
        refine ⟨hinv.iss_ok, fun pt h => (List.mem_or_eq_of_mem_set h).elim (fun h' =>
            (List.mem_or_eq_of_mem_set h').elim (hinv.pool_ok pt) (fun h'' => nomatch h''))
            (fun h' => nomatch h'), hinv.spend_ok, fun cp hcp => ?_⟩
        rcases List.mem_append.mp hcp with hm | hm
        · exact hinv.pairs_ok cp hm
        · simp only [List.mem_singleton] at hm
          subst hm
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ⟨⟨hpt0.bal_le, hpt1.bal_le, rfl, hpt0⟩,
              ⟨hpt1.bal_le, hpt0.bal_le, hc.2.symm, hc.1 ▸ hpt1⟩⟩
          · exact ⟨⟨hpt0.bal_le, hpt1.bal_le, hc.2.symm, hc.1 ▸ hpt1⟩,
              ⟨hpt1.bal_le, hpt0.bal_le, rfl, hpt0⟩⟩
  | pairSpend pid slot chal debit =>
    rcases hget : sim.pairs[pid]? with _ | cp
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
      simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      cases hstep; exact hinv
    · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
      have hssInv : ActSimSlotInv cfg b store cp.pk cp.ctxIss (cp.getSlot slot) := by
        cases slot <;> [exact hcpInv.1; exact hcpInv.2]
      rcases hstat : (cp.getSlot slot).status with tok | p
      · by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
        · obtain ⟨hpos, hle0, hle1⟩ := hc
          obtain ⟨_, _, _, heval⟩ :=
            eval_zk_pairSpend cfg b useSim sim store pid cp hget slot tok hstat hssInv chal debit
              hpos hle0 hle1
          rw [heval] at hstep
          supp_cases hstep with ⟨nfSecNext, _, rNext, _, _, _, _, rfl⟩
          let e : ActComMsg C.NfSecret C.Context × C.Opening :=
            (⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩, rNext)
          refine ⟨fun pi h => (hinv.iss_ok pi h).append_store e,
            fun pt h => (hinv.pool_ok pt h).append_store e,
            fun pps h => (hinv.spend_ok pps h).append_store e, fun cp' hcp' => ?_⟩
          rcases List.mem_or_eq_of_mem_set hcp' with hm | rfl
          · exact ⟨(hinv.pairs_ok cp' hm).1.append_store e,
              (hinv.pairs_ok cp' hm).2.append_store e⟩
          · have hok := hssInv.status_ok
            rw [hstat] at hok
            have hbal0 := hssInv.bal0_le
            have hbal1 := hssInv.bal1_le
            have hbalEq := hok.2.bal_eq
            have hnew : ActSimSlotInv cfg b (store ++ [e]) cp.pk cp.ctxIss
                ⟨.held ⟨store.length, cp.ctxIss, nfSecNext, tok.t + tok.x - debit,
                  cfg.mint.com.eval ⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩ rNext⟩,
                  (cp.getSlot slot).bal0 - debit, (cp.getSlot slot).bal1 - debit⟩ :=
              ⟨by dsimp only; omega, by dsimp only; omega, rfl,
                by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hbalEq ⊢ <;> omega,
                ⟨by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hbalEq ⊢ <;> omega,
                  rNext, by simp only [e, List.getElem?_append_right le_rfl, Nat.sub_self,
                    List.getElem?_cons_zero], rfl⟩⟩
            cases slot
            · exact ⟨hnew, hcpInv.2.append_store e⟩
            · exact ⟨hcpInv.1.append_store e, hnew⟩
        · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
          simp only [hget, ActUnlinkSimPair.match_slot, hstat, hc, decide_false, Bool.not_false,
            ↓reduceIte, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
          cases hstep; exact hinv
      · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
        simp only [hget, ActUnlinkSimPair.match_slot, hstat, eval_zk_pure,
          PMF.mem_support_pure_iff] at hstep
        cases hstep; exact hinv
  | pairFinalize pid slot resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hstep
    rcases hget : sim.pairs[pid]? with _ | cp <;>
      simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
    · cases hstep; exact hinv
    · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
      have hssInv : ActSimSlotInv cfg b store cp.pk cp.ctxIss (cp.getSlot slot) := by
        cases slot <;> [exact hcpInv.1; exact hcpInv.2]
      simp only [ActUnlinkSimPair.match_slot] at hstep
      rcases hstat : (cp.getSlot slot).status with tok | psp <;>
        simp only [hstat, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      · cases hstep; exact hinv
      · split at hstep
        · rename_i hc
          rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
          cases hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hb0, hb1⟩, hsig⟩ := hc
          have hok := hssInv.status_ok
          rw [hstat] at hok
          obtain ⟨hctx, htEq, hpsp⟩ := hok
          refine ⟨hinv.iss_ok, hinv.pool_ok, hinv.spend_ok, fun cp' hcp' => ?_⟩
          rcases List.mem_or_eq_of_mem_set hcp' with hm | rfl
          · exact hinv.pairs_ok cp' hm
          · have hcap : psp.tNext + resp.refund ≤ cfg.maxCredit := by
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at htEq <;> omega
            have htokNew := hpsp.finalize_ok hcap (by simpa only [hctx] using hsig)
            have hadd : (if b then (cp.getSlot slot).bal1 else (cp.getSlot slot).bal0) +
                resp.refund =
                if b then (cp.getSlot slot).bal1 + resp.refund
                else (cp.getSlot slot).bal0 + resp.refund := by cases b <;> rfl
            have hnew : ActSimSlotInv cfg b store cp.pk cp.ctxIss
                ⟨.live ⟨psp.cidNext, cp.ctxIss, psp.nfSecNext, psp.tNext, resp.refund, false,
                  psp.cNext, resp.sig⟩,
                  (cp.getSlot slot).bal0 + resp.refund, (cp.getSlot slot).bal1 + resp.refund⟩ :=
              ⟨hb0, hb1, rfl, by simpa only [hctx, htEq, hadd] using htokNew⟩
            cases slot
            · exact ⟨hnew, hcpInv.2⟩
            · exact ⟨hcpInv.1, hnew⟩
        · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
          cases hstep; exact hinv

/-! #### Real-world reconstruction (`H₀ = ACT.unlinkExperiment`) -/

private def toRealIss (store : ActZKStore C) (pi : ActUnlinkSimIss C) :
    Option (ACT.UnlinkPendingIssue (actTypes C)) :=
  (store[pi.cid]?).map fun (_, r) =>
    ⟨pi.pk, pi.initialCredits, pi.ctxIss, ⟨pi.nfSec, r, pi.ctxIss, pi.c⟩⟩

private def toRealTok (store : ActZKStore C) (tok : ActSimToken C) :
    Option (actTypes C).Token :=
  (store[tok.cid]?).map fun (_, r) => ⟨tok.nfSec, tok.t, r, tok.x, tok.isInit, tok.c, tok.s⟩

private def toRealPool (store : ActZKStore C) (pt : ActUnlinkSimPool C) :
    Option (ACT.PoolToken (actTypes C)) :=
  (toRealTok store pt.tok).map fun t => ⟨pt.pk, pt.tok.ctxIss, pt.bal, t⟩

private def toRealPend (store : ActZKStore C) (p : ActSimPending C) :
    Option (actTypes C).PendingSpend :=
  (store[p.cidNext]?).map fun (_, r) => ⟨p.nfSecNext, p.tNext, r, p.ctxIss, p.cNext⟩

private def toRealSpend (store : ActZKStore C) (pps : ActUnlinkSimSpend C) :
    Option (ACT.PoolPendingSpend (actTypes C)) :=
  (toRealPend store pps.pend).map fun p => ⟨pps.pk, pps.pend.ctxIss, pps.pend.tNext, p⟩

private def toRealSlot (store : ActZKStore C) (ss : ActUnlinkSimSlot C) :
    Option (ACT.PairSlotState (actTypes C)) :=
  match ss.status with
  | .live tok => (toRealTok store tok).map fun t => ⟨.live t, ss.bal0, ss.bal1⟩
  | .held p => (toRealPend store p).map fun p' => ⟨.held p', ss.bal0, ss.bal1⟩

private def toRealPair (store : ActZKStore C) (cp : ActUnlinkSimPair C) :
    Option (ACT.ChallengePair (actTypes C)) :=
  (toRealSlot store cp.leftSlot).bind fun l =>
    (toRealSlot store cp.rightSlot).map fun r => ⟨cp.pk, cp.ctxIss, l, r⟩

private def toRealState (st : ActUnlinkSimState C × ActZKStore C) :
    ACT.UnlinkState (actTypes C) where
  issPending := st.1.issPending.map fun o => o.bind (toRealIss st.2)
  pool := st.1.pool.map fun o => o.bind (toRealPool st.2)
  spendPending := st.1.spendPending.map fun o => o.bind (toRealSpend st.2)
  pairs := st.1.pairs.filterMap (toRealPair st.2)

private lemma toRealSlot_spec {cfg : ActConfig C} {b : Bool} {store : ActZKStore C}
    {pk : C.PK} {ctx : C.Context} {ss : ActUnlinkSimSlot C}
    (h : ActSimSlotInv cfg b store pk ctx ss) :
    (toRealSlot store ss).isSome ∧
      ∀ e, toRealSlot (store ++ [e]) ss = toRealSlot store ss := by
  have hok := h.status_ok
  rcases hst : ss.status with tok | p <;> rw [hst] at hok
  · obtain ⟨r, hr, _⟩ := hok.2.store_ok
    exact ⟨by simp [toRealSlot, hst, toRealTok, hr],
      fun e => by simp [toRealSlot, hst, toRealTok, store_getElem?_append hr, hr]⟩
  · obtain ⟨_, _, hp⟩ := hok
    obtain ⟨r, hr, _⟩ := hp.store_ok
    exact ⟨by simp [toRealSlot, hst, toRealPend, hr],
      fun e => by simp [toRealSlot, hst, toRealPend, store_getElem?_append hr, hr]⟩

private lemma toRealPair_spec {cfg : ActConfig C} {b : Bool} {store : ActZKStore C}
    {cp : ActUnlinkSimPair C}
    (h : ActSimSlotInv cfg b store cp.pk cp.ctxIss cp.leftSlot ∧
      ActSimSlotInv cfg b store cp.pk cp.ctxIss cp.rightSlot) :
    ∃ rl rr, toRealSlot store cp.leftSlot = some rl ∧
      toRealSlot store cp.rightSlot = some rr ∧
      toRealPair store cp = some ⟨cp.pk, cp.ctxIss, rl, rr⟩ := by
  obtain ⟨rl, hrl⟩ := Option.isSome_iff_exists.mp (toRealSlot_spec h.1).1
  obtain ⟨rr, hrr⟩ := Option.isSome_iff_exists.mp (toRealSlot_spec h.2).1
  exact ⟨rl, rr, hrl, hrr, by simp only [toRealPair, hrl, hrr, Option.bind_some, Option.map_some]⟩

private lemma toRealPair_isSome {cfg : ActConfig C} {b : Bool} {store : ActZKStore C}
    {cp : ActUnlinkSimPair C}
    (h : ActSimSlotInv cfg b store cp.pk cp.ctxIss cp.leftSlot ∧
      ActSimSlotInv cfg b store cp.pk cp.ctxIss cp.rightSlot) :
    (toRealPair store cp).isSome := by
  obtain ⟨_, _, _, _, hcp⟩ := toRealPair_spec h; rw [hcp]; rfl

private lemma toRealState_append_parts {cfg : ActConfig C} {b : Bool}
    {sim : ActUnlinkSimState C} {store : ActZKStore C}
    (hinv : ActUnlinkZKInv cfg b (sim, store))
    (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    sim.issPending.map (fun o => o.bind (toRealIss (store ++ [e]))) =
      sim.issPending.map (fun o => o.bind (toRealIss store)) ∧
    sim.pool.map (fun o => o.bind (toRealPool (store ++ [e]))) =
      sim.pool.map (fun o => o.bind (toRealPool store)) ∧
    sim.spendPending.map (fun o => o.bind (toRealSpend (store ++ [e]))) =
      sim.spendPending.map (fun o => o.bind (toRealSpend store)) ∧
    sim.pairs.filterMap (toRealPair (store ++ [e])) = sim.pairs.filterMap (toRealPair store) := by
  refine ⟨List.map_congr_left fun o ho => ?_, List.map_congr_left fun o ho => ?_,
    List.map_congr_left fun o ho => ?_, List.filterMap_congr rfl fun cp hcp => ?_⟩
  · cases o with | none => rfl | some pi =>
    obtain ⟨r, hr, _⟩ := (hinv.iss_ok pi ho).store_ok
    simp only [Option.bind_some, toRealIss, store_getElem?_append hr, hr]
  · cases o with | none => rfl | some pt =>
    obtain ⟨r, hr, _⟩ := (hinv.pool_ok pt ho).store_ok
    simp only [Option.bind_some, toRealPool, toRealTok, store_getElem?_append hr, hr]
  · cases o with | none => rfl | some pps =>
    obtain ⟨r, hr, _⟩ := (hinv.spend_ok pps ho).store_ok
    simp only [Option.bind_some, toRealSpend, toRealPend, store_getElem?_append hr, hr]
  · simp only [toRealPair, (toRealSlot_spec (hinv.pairs_ok cp hcp).1).2 e,
      (toRealSlot_spec (hinv.pairs_ok cp hcp).2).2 e]

private lemma spendReq_guard_of_tokInv [DecidableEq C.Com]
    (cfg : ActConfig C) {store : ActZKStore C} {pk : C.PK} {bal debit : ℕ}
    {tok : ActSimToken C} {r : C.Opening}
    (htok : ActSimTokInv cfg store pk bal tok)
    (hcom : cfg.mint.com.eval ⟨tok.nfSec, tok.ctxIss, tok.t⟩ r = tok.c)
    (hdebit : debit ≤ bal) :
    (decide (tok.t ≤ cfg.maxCredit ∧ tok.x ≤ cfg.maxCredit ∧ debit ≤ cfg.maxCredit ∧
        debit ≤ tok.t + tok.x ∧ tok.t + tok.x - debit ≤ cfg.maxCredit) &&
      (if cfg.proofFreeIssue then !tok.isInit || decide (tok.t = 0) else !tok.isInit) &&
      decide (cfg.mint.com.eval ⟨tok.nfSec, tok.ctxIss, tok.t⟩ r = tok.c) &&
      cfg.mint.sig.verify pk (cfg.mint.tag tok.c ⟨tok.isInit, tok.x, tok.ctxIss⟩) tok.s) =
    true := by
  have hbalEq := htok.bal_eq
  have hbalLe := htok.bal_le
  have hinit : (if cfg.proofFreeIssue then !tok.isInit || decide (tok.t = 0)
      else !tok.isInit) = true := by
    have hi := htok.init_guard
    cases hpf : cfg.proofFreeIssue <;> cases his : tok.isInit <;>
      simp only [hpf, his, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
        Bool.true_or, Bool.false_or, decide_eq_true_eq, true_implies] at hi ⊢
    · exact Bool.noConfusion hi
    · exact hi
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨htok.t_le, htok.x_le, by omega, by omega, by omega⟩, hinit⟩, hcom⟩, htok.sig_valid⟩

private lemma toRealPair_updateSlot_eq {store : ActZKStore C} {cp : ActUnlinkSimPair C}
    {rl rr rs' : ACT.PairSlotState (actTypes C)} {ss' : ActUnlinkSimSlot C}
    (slot : ACT.PairSlot) (hrl : toRealSlot store cp.leftSlot = some rl)
    (hrr : toRealSlot store cp.rightSlot = some rr) (hs : toRealSlot store ss' = some rs') :
    toRealPair store (cp.updateSlot slot ss') =
      some (ACT.ChallengePair.setSlot ⟨cp.pk, cp.ctxIss, rl, rr⟩ slot rs') := by
  cases slot <;>
    simp only [toRealPair, ActUnlinkSimPair.updateSlot, ACT.ChallengePair.setSlot, hrl, hrr, hs,
      Option.bind_some, Option.map_some]

private lemma toRealPair_slot_spec {cfg : ActConfig C} {b : Bool} {store : ActZKStore C}
    {cp : ActUnlinkSimPair C} (slot : ACT.PairSlot)
    (hcp : ActSimSlotInv cfg b store cp.pk cp.ctxIss cp.leftSlot ∧
      ActSimSlotInv cfg b store cp.pk cp.ctxIss cp.rightSlot) :
    ∃ rl rr, toRealSlot store cp.leftSlot = some rl ∧
      toRealSlot store cp.rightSlot = some rr ∧
      toRealPair store cp = some ⟨cp.pk, cp.ctxIss, rl, rr⟩ ∧
      ActSimSlotInv cfg b store cp.pk cp.ctxIss (cp.getSlot slot) ∧
      toRealSlot store (cp.getSlot slot) =
        some (ACT.ChallengePair.getSlot ⟨cp.pk, cp.ctxIss, rl, rr⟩ slot) := by
  obtain ⟨rl, rr, hrl, hrr, hrcp⟩ := toRealPair_spec hcp
  refine ⟨rl, rr, hrl, hrr, hrcp, ?_, ?_⟩
  · cases slot <;> [exact hcp.1; exact hcp.2]
  · cases slot <;> [exact hrl; exact hrr]

private lemma actUnlinkZKJoint_step_real [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C × ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b st) :
    (actUnlinkZKJoint cfg b false q st).map (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b q (toRealState st)).eval := by
  rcases st with ⟨sim, store⟩
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b q).run _).eval
  cases q with
  | issueStart pk c₀ ctxIss =>
    by_cases hc : 0 < c₀ ∧ c₀ ≤ cfg.maxCredit
    · have hval : actValidInitCredit cfg c₀ = true := by
        simp only [actValidInitCredit, hc.1, hc.2, decide_true, Bool.or_true, Bool.and_true]
      rw [eval_zk_issueStart cfg b false sim store pk c₀ ctxIss hc.1 hc.2]
      dsimp only [ACT.unlinkOracle]
      simp only [commitProveACT, hc.1, hc.2, and_self, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hval, StateT.run_bind, StateT.run_lift, StateT.run_get,
        StateT.run_set, StateT.run_pure, pmf_norm]
      refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r => congrArg _ (funext fun _ =>
        ?_)))
      let e : ActComMsg C.NfSecret C.Context × C.Opening :=
        (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)
      obtain ⟨hissP, hpoolP, hspP, hpairsP⟩ := toRealState_append_parts hinv e
      have htail : toRealIss (store ++ [e])
          ⟨store.length, pk, c₀, ctxIss, nfSec,
            cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ =
          some ⟨pk, c₀, ctxIss, ⟨nfSec, r, ctxIss,
            cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩⟩ := by
        simp only [toRealIss, e, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.map_some]
      dsimp only [e] at hissP hpoolP hspP hpairsP htail
      simp only [Function.comp_def, toRealState, List.length_map, List.map_append,
        List.map_singleton, Option.bind_some, htail, hissP, hpoolP, hspP, hpairsP]
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
      simp only [commitProveACT, hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure,
        StateT.run_pure, pmf_norm]
  | issueFinish iid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState]
    rcases hget : sim.issPending[iid]? with _ | _ | pi <;>
      simp only [List.getElem?_map, hget, Option.map_none, Option.map_some, Option.bind_none,
        Option.bind_some, eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
    have hpi := hinv.iss_ok pi (List.mem_of_getElem? hget)
    obtain ⟨r, hr, _⟩ := hpi.store_ok
    have hissEq : toRealIss store pi = some ⟨pi.pk, pi.initialCredits, pi.ctxIss,
        ⟨pi.nfSec, r, pi.ctxIss, pi.c⟩⟩ := by simp only [toRealIss, hr, Option.map_some]
    have hval : actValidInitCredit cfg pi.initialCredits = true := by
      simp only [actValidInitCredit, hpi.credits_pos, hpi.credits_le, decide_true,
        Bool.or_true, Bool.and_true]
    split
    · rename_i hc
      rw [eval_zk_pure]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hpoolEq : toRealPool store ⟨pi.pk, pi.initialCredits,
          ⟨pi.cid, pi.ctxIss, pi.nfSec, if cfg.proofFreeIssue then 0 else pi.initialCredits,
            if cfg.proofFreeIssue then pi.initialCredits else 0, cfg.proofFreeIssue, pi.c,
            resp.sig⟩⟩ = some ⟨pi.pk, pi.ctxIss, pi.initialCredits,
          ⟨pi.nfSec, if cfg.proofFreeIssue then 0 else pi.initialCredits, r,
            if cfg.proofFreeIssue then pi.initialCredits else 0, cfg.proofFreeIssue, pi.c,
            resp.sig⟩⟩ := by simp only [toRealPool, toRealTok, hr, Option.map_some]
      simp only [hissEq, commitProveACT, hc.1, hc.2, hval, and_self, decide_true, Bool.and_true,
        ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, pmf_norm,
        List.map_set, Option.bind_none, List.map_append, List.map_singleton, List.length_map,
        Option.bind_some, hpoolEq]
    · rename_i hc
      rw [eval_zk_pure]
      have hf : (decide (resp.amount = pi.initialCredits ∧ True) &&
          actValidInitCredit cfg pi.initialCredits && cfg.mint.sig.verify pi.pk
            (cfg.mint.tag pi.c (actIssueAttr cfg.proofFreeIssue pi.initialCredits pi.ctxIss))
            resp.sig) = false := by
        simpa only [and_true, hval, Bool.and_true] using Bool.eq_false_iff.mpr hc
      simp only [hissEq, commitProveACT, eq_self, hf, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, pmf_norm, List.map_set,
        Option.bind_none]
  | spend tid chal debit =>
    by_cases hpt : ∃ pt, sim.pool[tid]? = some (some pt)
    · obtain ⟨pt, hget⟩ := hpt
      have htok := hinv.pool_ok pt (List.mem_of_getElem? hget)
      by_cases hc : 0 < debit ∧ debit ≤ pt.bal
      · obtain ⟨rOld, hgetOld, hcomOld, heval⟩ :=
          eval_zk_spend cfg b false sim store tid pt hget htok chal debit hc.1 hc.2
        rw [heval]
        have hpoolEq : toRealPool store pt = some ⟨pt.pk, pt.tok.ctxIss, pt.bal,
            ⟨pt.tok.nfSec, pt.tok.t, rOld, pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩⟩ := by
          simp only [toRealPool, toRealTok, hgetOld, Option.map_some]
        have hguard := spendReq_guard_of_tokInv cfg htok hcomOld hc.2
        dsimp only [ACT.unlinkOracle]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState, List.getElem?_map, hget,
          Option.map_some, Option.bind_some, hpoolEq, decide_eq_true (And.intro hc.1 hc.2),
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, commitProveACT, hguard, StateT.run_lift,
          StateT.run_set, StateT.run_pure, PMF.map, pmf_norm]
        simp only [htok.bal_eq]
        refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext =>
          congrArg _ (funext fun _ => ?_)))
        let e : ActComMsg C.NfSecret C.Context × C.Opening :=
          (⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩, rNext)
        obtain ⟨hissP, hpoolP, hspP, hpairsP⟩ := toRealState_append_parts hinv e
        have hspEq : toRealSpend (store ++ [e])
            ⟨pt.pk, ⟨store.length, pt.tok.ctxIss, nfSecNext, pt.bal - debit,
              cfg.mint.com.eval ⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩ rNext⟩⟩ =
            some ⟨pt.pk, pt.tok.ctxIss, pt.bal - debit,
              ⟨nfSecNext, pt.bal - debit, rNext, pt.tok.ctxIss,
                cfg.mint.com.eval ⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩ rNext⟩⟩ := by
          simp only [toRealSpend, toRealPend, e, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.map_some]
        dsimp only [e] at hissP hpoolP hspP hpairsP hspEq
        simp only [List.length_map, List.map_set, List.map_append, List.map_singleton,
          Option.bind_none, Option.bind_some, hspEq, hissP, hpoolP, hspP, hpairsP]
      · obtain ⟨rOld, hgetOld, _⟩ := htok.store_ok
        have hpoolEq : toRealPool store pt = some ⟨pt.pk, pt.tok.ctxIss, pt.bal,
            ⟨pt.tok.nfSec, pt.tok.t, rOld, pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩⟩ := by
          simp only [toRealPool, toRealTok, hgetOld, Option.map_some]
        dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState, List.getElem?_map, hget,
          Option.map_some, Option.bind_some, hpoolEq, hc, decide_false, Bool.not_false, ↓reduceIte,
          eval_zk_pure, StateT.run_pure, pmf_norm]
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
      rcases hget : sim.pool[tid]? with _ | _ | pt <;>
        simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState, List.getElem?_map, hget,
          Option.map_none, Option.map_some, Option.bind_none, eval_zk_pure, StateT.run_pure,
          pmf_norm]
      exact absurd ⟨pt, hget⟩ hpt
  | finalizeSpend psid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState]
    rcases hget : sim.spendPending[psid]? with _ | _ | pps <;>
      simp only [List.getElem?_map, hget, Option.map_none, Option.map_some, Option.bind_none,
        Option.bind_some, eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
    obtain ⟨r, hr, _⟩ := (hinv.spend_ok pps (List.mem_of_getElem? hget)).store_ok
    have hspEq : toRealSpend store pps = some ⟨pps.pk, pps.pend.ctxIss, pps.pend.tNext,
        ⟨pps.pend.nfSecNext, pps.pend.tNext, r, pps.pend.ctxIss, pps.pend.cNext⟩⟩ := by
      simp only [toRealSpend, toRealPend, hr, Option.map_some]
    split
    · rename_i hc
      rw [eval_zk_pure]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have href : resp.refund ≤ cfg.maxCredit := by omega
      have hpoolEq : toRealPool store ⟨pps.pk, pps.pend.tNext + resp.refund,
          ⟨pps.pend.cidNext, pps.pend.ctxIss, pps.pend.nfSecNext, pps.pend.tNext, resp.refund,
            false, pps.pend.cNext, resp.sig⟩⟩ =
          some ⟨pps.pk, pps.pend.ctxIss, pps.pend.tNext + resp.refund,
            ⟨pps.pend.nfSecNext, pps.pend.tNext, r, resp.refund, false, pps.pend.cNext,
              resp.sig⟩⟩ := by simp only [toRealPool, toRealTok, hr, Option.map_some]
      simp only [hspEq, commitProveACT, hc.1, hc.2, href, and_self, decide_true, Bool.not_true,
        Bool.false_eq_true, Bool.and_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, pmf_norm, List.map_set, Option.bind_none, List.map_append,
        List.map_singleton, List.length_map, Option.bind_some, hpoolEq]
    · rename_i hc
      rw [eval_zk_pure]
      simp only [hspEq, commitProveACT]
      by_cases hcap : pps.pend.tNext + resp.refund ≤ cfg.maxCredit
      · have hsig : cfg.mint.sig.verify pps.pk
            (cfg.mint.tag pps.pend.cNext ⟨false, resp.refund, pps.pend.ctxIss⟩) resp.sig =
            false := by
          simpa only [hcap, decide_true, Bool.true_and, Bool.not_eq_true] using hc
        simp only [hcap, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsig,
          Bool.and_false, StateT.run_pure, pmf_norm]
      · simp only [hcap, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure, pmf_norm]
  | pair tid0 tid1 =>
    have hisSome : ∀ cp ∈ sim.pairs, (toRealPair store cp).isSome :=
      fun cp hcp => toRealPair_isSome (hinv.pairs_ok cp hcp)
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState]
    split
    · rw [eval_zk_pure]; simp only [StateT.run_pure, pmf_norm]
    · rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
        simp only [List.getElem?_map, h0, Option.map_none, Option.map_some, Option.bind_none,
          Option.bind_some, eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
      obtain ⟨r0, hr0, _⟩ := (hinv.pool_ok pt0 (List.mem_of_getElem? h0)).store_ok
      have hp0 : toRealPool store pt0 = some ⟨pt0.pk, pt0.tok.ctxIss, pt0.bal,
          ⟨pt0.tok.nfSec, pt0.tok.t, r0, pt0.tok.x, pt0.tok.isInit, pt0.tok.c, pt0.tok.s⟩⟩ := by
        simp only [toRealPool, toRealTok, hr0, Option.map_some]
      rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
        simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, hp0,
          eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
      obtain ⟨r1, hr1, _⟩ := (hinv.pool_ok pt1 (List.mem_of_getElem? h1)).store_ok
      have hp1 : toRealPool store pt1 = some ⟨pt1.pk, pt1.tok.ctxIss, pt1.bal,
          ⟨pt1.tok.nfSec, pt1.tok.t, r1, pt1.tok.x, pt1.tok.isInit, pt1.tok.c, pt1.tok.s⟩⟩ := by
        simp only [toRealPool, toRealTok, hr1, Option.map_some]
      simp only [hp1]
      split
      · rw [eval_zk_pure]; simp only [StateT.run_pure, pmf_norm]
      · rw [eval_zk_pure]
        have hpairEq : toRealPair store ⟨pt0.pk, pt0.tok.ctxIss,
            ⟨.live (if b then pt1.tok else pt0.tok), pt0.bal, pt1.bal⟩,
            ⟨.live (if b then pt0.tok else pt1.tok), pt1.bal, pt0.bal⟩⟩ =
            some ⟨pt0.pk, pt0.tok.ctxIss,
              ⟨.live (if b then ⟨pt1.tok.nfSec, pt1.tok.t, r1, pt1.tok.x, pt1.tok.isInit,
                  pt1.tok.c, pt1.tok.s⟩
                else ⟨pt0.tok.nfSec, pt0.tok.t, r0, pt0.tok.x, pt0.tok.isInit,
                  pt0.tok.c, pt0.tok.s⟩), pt0.bal, pt1.bal⟩,
              ⟨.live (if b then ⟨pt0.tok.nfSec, pt0.tok.t, r0, pt0.tok.x, pt0.tok.isInit,
                  pt0.tok.c, pt0.tok.s⟩
                else ⟨pt1.tok.nfSec, pt1.tok.t, r1, pt1.tok.x, pt1.tok.isInit,
                  pt1.tok.c, pt1.tok.s⟩), pt1.bal, pt0.bal⟩⟩ := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, toRealPair, toRealSlot,
            toRealTok, hr0, hr1, Option.map_some, Option.bind_some]
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, pmf_norm,
          List.map_set, Option.bind_none, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, filterMap_length_of_isSome hisSome, hpairEq]
  | pairSpend pid slot chal debit =>
    have hisSome : ∀ cp ∈ sim.pairs, (toRealPair store cp).isSome :=
      fun cp hcp => toRealPair_isSome (hinv.pairs_ok cp hcp)
    rcases hget : sim.pairs[pid]? with _ | cp
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
        List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_none, eval_zk_pure,
        StateT.run_pure, pmf_norm]
    · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
      obtain ⟨rl, rr, hrl, hrr, hrcp, hssInv, hgetSlot⟩ := toRealPair_slot_spec slot hcpInv
      rcases hstat : (cp.getSlot slot).status with tok | p
      · obtain ⟨hctx, htok⟩ := hstat ▸ hssInv.status_ok
        by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
        · obtain ⟨hpos, hle0, hle1⟩ := hc
          obtain ⟨rOld, hgetOld, hcomOld, heval⟩ := eval_zk_pairSpend cfg b false sim store pid cp
            hget slot tok hstat hssInv chal debit hpos hle0 hle1
          rw [heval]
          have hdeb : debit ≤ (if b then (cp.getSlot slot).bal1 else (cp.getSlot slot).bal0) := by
            cases b <;> [exact hle0; exact hle1]
          have hguard := spendReq_guard_of_tokInv cfg htok (hctx ▸ hcomOld) hdeb
          simp only [hctx] at hguard
          simp only [toRealSlot, hstat, toRealTok, hctx ▸ hgetOld, Option.map_some,
            Option.some.injEq] at hgetSlot
          dsimp only [ACT.unlinkOracle]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
            List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_some, hrcp,
            ← hgetSlot, hpos, hle0, hle1, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, commitProveACT, hguard, StateT.run_lift, StateT.run_set, StateT.run_pure,
            PMF.map, pmf_norm]
          refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext =>
            congrArg _ (funext fun _ => ?_)))
          let e : ActComMsg C.NfSecret C.Context × C.Opening :=
            (⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩, rNext)
          obtain ⟨hissP, hpoolP, hspP, hpairsP⟩ := toRealState_append_parts hinv e
          have hAppIsSome : ∀ c ∈ sim.pairs, (toRealPair (store ++ [e]) c).isSome :=
            fun c hc => toRealPair_isSome ⟨(hinv.pairs_ok c hc).1.append_store e,
              (hinv.pairs_ok c hc).2.append_store e⟩
          have hss' : toRealSlot (store ++ [e])
              ⟨.held ⟨store.length, cp.ctxIss, nfSecNext, tok.t + tok.x - debit,
                  cfg.mint.com.eval ⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩ rNext⟩,
                (cp.getSlot slot).bal0 - debit, (cp.getSlot slot).bal1 - debit⟩ =
              some ⟨.held ⟨nfSecNext, tok.t + tok.x - debit, rNext, cp.ctxIss,
                  cfg.mint.com.eval ⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩ rNext⟩,
                (cp.getSlot slot).bal0 - debit, (cp.getSlot slot).bal1 - debit⟩ := by
            simp only [toRealSlot, toRealPend, e, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.map_some]
          have hsetList := filterMap_set_of_isSome hAppIsSome pid
            (toRealPair_updateSlot_eq slot ((toRealSlot_spec hcpInv.1).2 e ▸ hrl)
              ((toRealSlot_spec hcpInv.2).2 e ▸ hrr) hss')
          dsimp only [e] at hissP hpoolP hspP hpairsP hsetList
          simp only [hissP, hpoolP, hspP, hsetList, hpairsP]
        · obtain ⟨rOld, hgetOld, _⟩ := htok.store_ok
          simp only [toRealSlot, hstat, toRealTok, hgetOld, Option.map_some,
            Option.some.injEq] at hgetSlot
          dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
            List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_some, hrcp,
            ← hgetSlot, ActUnlinkSimPair.match_slot, hstat, hc, decide_false, Bool.not_false,
            ↓reduceIte, eval_zk_pure, StateT.run_pure, pmf_norm]
      · obtain ⟨_, _, hp⟩ := hstat ▸ hssInv.status_ok
        obtain ⟨r, hr, _⟩ := hp.store_ok
        simp only [toRealSlot, hstat, toRealPend, hr, Option.map_some,
          Option.some.injEq] at hgetSlot
        dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
          List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_some, hrcp,
          ← hgetSlot,
          ActUnlinkSimPair.match_slot, hstat, eval_zk_pure, StateT.run_pure, pmf_norm]
  | pairFinalize pid slot resp =>
    have hisSome : ∀ cp ∈ sim.pairs, (toRealPair store cp).isSome :=
      fun cp hcp => toRealPair_isSome (hinv.pairs_ok cp hcp)
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep, ACT.unlinkOracle]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
      List.getElem?_filterMap_of_forall_isSome hisSome]
    rcases hget : sim.pairs[pid]? with _ | cp <;> simp only [Option.bind_none, Option.bind_some]
    · rw [eval_zk_pure]; simp only [StateT.run_pure, pmf_norm]
    · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
      obtain ⟨rl, rr, hrl, hrr, hrcp, hssInv, hgetSlot⟩ := toRealPair_slot_spec slot hcpInv
      simp only [ActUnlinkSimPair.match_slot, hrcp]
      rcases hstat : (cp.getSlot slot).status with tok | psp <;> dsimp only
      · rw [eval_zk_pure]
        have hok := hssInv.status_ok; rw [hstat] at hok
        obtain ⟨r, hr, _⟩ := hok.2.store_ok
        simp only [toRealSlot, hstat, toRealTok, hr, Option.map_some, Option.some.injEq] at hgetSlot
        simp only [← hgetSlot, StateT.run_pure, pmf_norm]
      · have hok := hssInv.status_ok; rw [hstat] at hok
        obtain ⟨hctx, _, hpsp⟩ := hok
        obtain ⟨r, hr, _⟩ := hpsp.store_ok
        simp only [toRealSlot, hstat, toRealPend, hr, Option.map_some,
          Option.some.injEq] at hgetSlot
        split <;> rename_i hc
        · rw [eval_zk_pure]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hb0, hb1⟩, hsig⟩ := hc
          have href : resp.refund ≤ cfg.maxCredit := by omega
          have hsetPair := toRealPair_updateSlot_eq slot hrl hrr
            (by simp only [toRealSlot, toRealTok, hr, Option.map_some] :
              toRealSlot store ⟨.live ⟨psp.cidNext, cp.ctxIss, psp.nfSecNext, psp.tNext,
                resp.refund, false, psp.cNext, resp.sig⟩,
                (cp.getSlot slot).bal0 + resp.refund, (cp.getSlot slot).bal1 + resp.refund⟩ =
              some ⟨.live ⟨psp.nfSecNext, psp.tNext, r, resp.refund, false, psp.cNext, resp.sig⟩,
                (cp.getSlot slot).bal0 + resp.refund, (cp.getSlot slot).bal1 + resp.refund⟩)
          simp only [← hgetSlot, commitProveACT, hb0, hb1, hsig, hctx, href, and_self, decide_true,
            Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte, StateT.run_bind,
            StateT.run_set, StateT.run_pure, pure_bind, pmf_norm]
          cases slot <;> (
            dsimp only [ActUnlinkSimPair.updateSlot, ACT.ChallengePair.setSlot] at hsetPair
            rw [filterMap_set_of_isSome hisSome pid hsetPair]
            rfl)
        · rw [eval_zk_pure]
          simp only [← hgetSlot, commitProveACT]
          by_cases hcap :
              (cp.getSlot slot).bal0 + resp.refund ≤ cfg.maxCredit ∧
              (cp.getSlot slot).bal1 + resp.refund ≤ cfg.maxCredit
          · have hsig : cfg.mint.sig.verify cp.pk
                (cfg.mint.tag psp.cNext ⟨false, resp.refund, cp.ctxIss⟩) resp.sig = false := by
              simpa only [hcap.1, hcap.2, and_self, decide_true, Bool.true_and,
                Bool.not_eq_true] using hc
            simp only [hcap.1, hcap.2, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, hsig, Bool.and_false, StateT.run_pure, pmf_norm]
          · simp only [hcap, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure, pmf_norm]

/-! #### Simulated-world erasure (`H₁ = actUnlinkHideOracle ... false`) -/

private abbrev eraseIssCid (pi : ActUnlinkSimIss C) : ActUnlinkSimIss C := { pi with cid := 0 }
private abbrev eraseTokCid (tok : ActSimToken C) : ActSimToken C := { tok with cid := 0 }
private abbrev erasePendCid (p : ActSimPending C) : ActSimPending C := { p with cidNext := 0 }

private abbrev eraseSlotCid (ss : ActUnlinkSimSlot C) : ActUnlinkSimSlot C :=
  { ss with
    status := match ss.status with
      | .live tok => .live (eraseTokCid tok)
      | .held p => .held (erasePendCid p) }

private def erasePairCid (cp : ActUnlinkSimPair C) : ActUnlinkSimPair C :=
  { cp with leftSlot := eraseSlotCid cp.leftSlot, rightSlot := eraseSlotCid cp.rightSlot }

private def eraseCids (st : ActUnlinkSimState C × ActZKStore C) : ActUnlinkSimState C where
  issPending := st.1.issPending.map (Option.map eraseIssCid)
  pool := st.1.pool.map (Option.map fun pt => { pt with tok := eraseTokCid pt.tok })
  spendPending := st.1.spendPending.map
    (Option.map fun pps => { pps with pend := erasePendCid pps.pend })
  pairs := st.1.pairs.map erasePairCid

private lemma erasePairCid_getSlot (cp : ActUnlinkSimPair C) (slot : ACT.PairSlot) :
    (erasePairCid cp).getSlot slot = eraseSlotCid (cp.getSlot slot) := by
  cases slot <;> rfl

private lemma actUnlinkZKJoint_step_sim [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C × ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b st) :
    (actUnlinkZKJoint cfg b true q st).map (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false q (eraseCids st) := by
  rcases st with ⟨sim, store⟩
  cases q with
  | issueStart pk c₀ ctxIss =>
    by_cases hc : 0 < c₀ ∧ c₀ ≤ cfg.maxCredit
    · rw [eval_zk_issueStart cfg b true sim store pk c₀ ctxIss hc.1 hc.2]
      dsimp only [actUnlinkHideOracle, actUnlinkSimStep]
      simp only [hc.1, hc.2, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        PMF.map, pmf_norm, eraseCids, eraseIssCid, List.length_map, List.map_append,
        List.map_singleton, Option.map_some]
    · dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
      simp only [hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure, pmf_norm]
  | issueFinish iid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
    rcases hget : sim.issPending[iid]? with _ | _ | pi <;>
      simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
        eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
    split <;>
      simp only [eval_zk_pure, pmf_norm, List.map_set, Option.map_none,
        List.map_append, List.map_singleton, List.length_map, Option.map_some]
  | spend tid chal debit =>
    by_cases hpt : ∃ pt, sim.pool[tid]? = some (some pt)
    · obtain ⟨pt, hget⟩ := hpt
      by_cases hc : 0 < debit ∧ debit ≤ pt.bal
      · have htok := hinv.pool_ok pt (List.mem_of_getElem? hget)
        obtain ⟨_, _, _, heval⟩ :=
          eval_zk_spend cfg b true sim store tid pt hget htok chal debit hc.1 hc.2
        rw [heval]
        dsimp only [actUnlinkHideOracle, actUnlinkSimStep]
        simp only [eraseCids, List.getElem?_map, hget, Option.map_some, hc.1, hc.2, and_self,
          decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PMF.map, pmf_norm,
          List.map_set, Option.map_none, List.map_append, List.map_singleton, List.length_map]
      · dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
        simp only [eraseCids, List.getElem?_map, hget, Option.map_some, hc, decide_false,
          Bool.not_false, ↓reduceIte, eval_zk_pure, pmf_norm]
    · dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
      rcases hget : sim.pool[tid]? with _ | _ | pt <;>
        simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
          eval_zk_pure, pmf_norm]
      exact absurd ⟨pt, hget⟩ hpt
  | finalizeSpend psid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
    rcases hget : sim.spendPending[psid]? with _ | _ | pps <;>
      simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
        eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
    split <;>
      simp only [eval_zk_pure, pmf_norm, List.map_set, Option.map_none,
        List.map_append, List.map_singleton, List.length_map, Option.map_some]
  | pair tid0 tid1 =>
    dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
    split
    · rw [eval_zk_pure]; simp only [pmf_norm]
    · rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
        rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
        simp only [eraseCids, List.getElem?_map, h0, h1, Option.map_none, Option.map_some,
          eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
      split
      · rw [eval_zk_pure]; simp only [pmf_norm]
      · rw [eval_zk_pure]
        cases b <;>
          simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, List.map_set, Option.map_none,
            List.map_append, List.map_singleton, List.length_map, erasePairCid]
  | pairSpend pid slot chal debit =>
    rcases hget : sim.pairs[pid]? with _ | cp
    · dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
      simp only [eraseCids, List.getElem?_map, hget, Option.map_none, eval_zk_pure, pmf_norm]
    · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
      have hssInv : ActSimSlotInv cfg b store cp.pk cp.ctxIss (cp.getSlot slot) := by
        cases slot <;> [exact hcpInv.1; exact hcpInv.2]
      rcases hstat : (cp.getSlot slot).status with tok | p
      · by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
        · obtain ⟨hpos, hle0, hle1⟩ := hc
          obtain ⟨_, _, _, heval⟩ :=
            eval_zk_pairSpend cfg b true sim store pid cp hget slot tok hstat hssInv chal debit
              hpos hle0 hle1
          rw [heval]
          dsimp only [actUnlinkHideOracle, actUnlinkSimStep]
          simp only [eraseCids, List.getElem?_map, hget, Option.map_some,
            ActUnlinkSimPair.match_slot, erasePairCid_getSlot, hstat, hpos, hle0, hle1, and_self,
            decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PMF.map, pmf_norm,
            List.map_set]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            by cases slot <;> rfl)))
        · dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
          simp only [eraseCids, List.getElem?_map, hget, Option.map_some,
            ActUnlinkSimPair.match_slot, erasePairCid_getSlot, hstat, hc, decide_false,
            Bool.not_false, ↓reduceIte, eval_zk_pure, pmf_norm]
      · dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
        simp only [eraseCids, List.getElem?_map, hget, Option.map_some, ActUnlinkSimPair.match_slot,
          erasePairCid_getSlot, hstat, eval_zk_pure, pmf_norm]
  | pairFinalize pid slot resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkHideOracle, actUnlinkSimStep]
    rcases hget : sim.pairs[pid]? with _ | cp <;>
      simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
        eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
    simp only [ActUnlinkSimPair.match_slot, erasePairCid_getSlot]
    rcases hstat : (cp.getSlot slot).status with tok | psp <;>
      simp only [eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
    dsimp only [erasePairCid]
    split
    · next hc =>
      rw [eval_zk_pure]
      cases slot <;> simp only [hc, ↓reduceIte, pmf_norm, List.map_set, erasePairCid]
    · next hc =>
      rw [eval_zk_pure]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, pmf_norm]

/-- Exact `PMF` equality between running `A` against `actUnlinkZKJoint cfg b false` and
`ACT.unlinkExperiment (commitProveACT cfg) A b`. -/
theorem runWith_actUnlinkZKJoint_real [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool) (A : ACT.UnlinkAdversary (actTypes C)) :
    (ProbOracleComp.runWith (actUnlinkZKJoint cfg b false) A
        (⟨[], [], [], []⟩, [])).map Prod.fst =
      (ACT.unlinkExperiment (commitProveACT cfg) A b).eval := by
  have hinitInv : ActUnlinkZKInv cfg b (⟨[], [], [], []⟩, []) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hsim := ProbOracleComp.runWith_map_fst_of_invariant
    (actUnlinkZKJoint cfg b false)
    (fun q s => (ACT.unlinkOracle (commitProveACT cfg) b q s).eval)
    toRealState (ActUnlinkZKInv cfg b) (actUnlinkZKInv_step cfg b false)
    (actUnlinkZKJoint_step_real cfg b) A (⟨[], [], [], []⟩, []) hinitInv
  simpa only [ACT.unlinkExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState,
    toRealState, List.map_nil, List.filterMap_nil] using hsim

/-- Exact `PMF` equality between running `A` against `actUnlinkZKJoint cfg b true` and
`actUnlinkHideOracle cfg dummyNfSec dummyCtx b false`. -/
theorem runWith_actUnlinkZKJoint_sim [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (A : ACT.UnlinkAdversary (actTypes C)) :
    (ProbOracleComp.runWith (actUnlinkZKJoint cfg b true) A
        (⟨[], [], [], []⟩, [])).map Prod.fst =
      (ProbOracleComp.runWith (actUnlinkHideOracle cfg dummyNfSec dummyCtx b false) A
        ⟨[], [], [], []⟩).map Prod.fst := by
  have hinitInv : ActUnlinkZKInv cfg b (⟨[], [], [], []⟩, []) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  simpa only [eraseCids, List.map_nil] using ProbOracleComp.runWith_map_fst_of_invariant
    (actUnlinkZKJoint cfg b true) (actUnlinkHideOracle cfg dummyNfSec dummyCtx b false)
    eraseCids (ActUnlinkZKInv cfg b) (actUnlinkZKInv_step cfg b true)
    (actUnlinkZKJoint_step_sim cfg dummyNfSec dummyCtx b) A (⟨[], [], [], []⟩, []) hinitInv

end ZKJoint

/-! ### 3. Query-bounded truncation soundness for word-level ZK distinguisher -/

section TruncationSoundness

/-- Store-support invariant ensuring every entry committed into `secretOpeningZKOracle`'s store
has `nfSec` supported by `cfg.nfSecretGen n`, `credit ≤ cfg.maxCredit n`, and `opening` supported
by `cfg.com.openSample n`. -/
private def ActUnlinkZKStoreOk (cfg : WordActConfig) (n : ℕ)
    (store : ActZKStore wordActCarriers) : Prop :=
  ∀ e ∈ store,
    e.1.nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support ∧
    e.1.credit ≤ cfg.maxCredit n ∧
    e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support

private lemma runWith_congr_of_queryBounded_inv {Op σ α : Type}
    (h₁ h₂ : Op × List Bool → StateT σ PMF (List Bool))
    (inv : ℕ → σ → Prop)
    (hstep : ∀ rem q s, 0 < rem → inv rem s →
      h₁ q s = h₂ q s ∧
      ∀ r s', (r, s') ∈ (h₁ q s).support → inv (rem - 1) s')
    (prog : FunctionOracleComp Op α) :
    ∀ rem s, prog.IsQueryBounded rem → inv rem s →
      ProbOracleComp.runWith h₁ prog s = ProbOracleComp.runWith h₂ prog s := by
  induction prog with
  | pure a => intro _ _ _ _; rfl
  | liftBind q cont ih =>
    intro rem s hQ hinv
    cases q with
    | inl m =>
      have hsub := (OracleComp.IsCostBounded.liftBind_iff.mp hQ).2
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret,
        PFunctor.FreeM.liftM, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
      refine congrArg _ (funext fun x => ?_)
      have hih := ih x rem s (hsub x) hinv
      simpa only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret] using hih
    | inr req =>
      obtain ⟨hpos, hsub⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hQ
      simp only [Sum.elim_inr] at hpos hsub
      obtain ⟨heq, hpres⟩ := hstep rem req s hpos hinv
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret,
        PFunctor.FreeM.liftM, OracleComp.sumHandler, StateT.run_bind,
        PMF.monad_bind_eq_bind]
      dsimp only [StateT.run]
      rw [← heq]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hmem => ?_
      have hih := ih r (rem - 1) s' (hsub r) (hpres r s' hmem)
      simpa only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, StateT.run] using
        hih

private lemma eval_word_zkCommit_eq (cfg : WordActConfig) (zkReplyBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (useSim : Bool)
    (m : ActComMsg (List Bool) (List Bool)) (store : ActZKStore wordActCarriers)
    (hComCap : ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
      (encProd encNat encBits (store.length, cfg.com.eval n ck (encActComMsg m) r)).length ≤
        zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) :
    (ProbOracleComp.runWith
      (fun (req : Unit × List Bool) (st : ActZKStore wordActCarriers) =>
        (ProbComp.eval ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com
            (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
            (actZKQueryDecoder.decode req.2)).run st)).map
          fun x => (encodeActZKReply (actZKQueryDecoder.decode req.2) x.1, x.2))
      (queryActZKCommitWord zkReplyBound n ck m) store) =
    (ProbComp.eval ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim (.commit m)).run store)) := by
  have hq : actZKQueryDecoder.decode (encActZKQuery (.commit m)) = .commit m :=
    actZKQueryDecoder.decode_enc _
  simp only [queryActZKCommitWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, encodeActZKReply, pmf_norm,
    PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
  revert hq; generalize actZKQueryDecoder.decode (encActZKQuery (.commit m)) = q; rintro rfl
  rw [eval_zk_commit_query]
  simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, PMF.map, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rw [List.take_of_length_le (hComCap r hr), (Decoder.pair Decoder.nat Decoder.bits).decode_enc]

private lemma eval_word_zkProve_eq (cfg : WordActConfig) (zkReplyBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (useSim : Bool)
    (handles : List ℕ) (stmt : ActZKStmt wordActCarriers) (aux : ActZKAux wordActCarriers)
    (store : ActZKStore wordActCarriers)
    (hProveCap : ∀ pf, (some pf, store) ∈ (ProbComp.eval ((secretOpeningZKOracle
        (cfg.toTyped n ck).mint.com (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
        (.prove handles stmt aux)).run store)).support →
      (encSilentOption encActZKProof (some pf)).length ≤
        zkReplyBound n (ck.length + (encActZKQuery (.prove handles stmt aux)).length)) :
    (ProbOracleComp.runWith
      (fun (req : Unit × List Bool) (st : ActZKStore wordActCarriers) =>
        (ProbComp.eval ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com
            (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
            (actZKQueryDecoder.decode req.2)).run st)).map
          fun x => (encodeActZKReply (actZKQueryDecoder.decode req.2) x.1, x.2))
      (queryActZKProveWord zkReplyBound n ck handles stmt aux) store) =
    (ProbComp.eval ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
        (.prove handles stmt aux)).run store)) := by
  have hq : actZKQueryDecoder.decode (encActZKQuery (.prove handles stmt aux)) =
      .prove handles stmt aux := actZKQueryDecoder.decode_enc _
  simp only [queryActZKProveWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, encodeActZKReply, pmf_norm,
    PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
  revert hq
  generalize actZKQueryDecoder.decode (encActZKQuery (.prove handles stmt aux)) = q
  rintro rfl
  refine Eq.trans (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pf?, st'⟩ hmem => ?_)
    (PMF.bind_pure _)
  have hstEq : st' = store := by
    dsimp only [secretOpeningZKOracle, StateT.run] at hmem
    rcases hopt : (handles.mapM fun cid => store[cid]?).bind (fun entries => actMkWit entries aux)
      with _ | wit <;> rw [hopt] at hmem
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact hmem.2
    · by_cases hrel : (actCombinedSys (cfg.toTyped n ck)).rel stmt wit
      · simp only [hrel, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
        obtain ⟨_, _, h⟩ := hmem
        exact (Prod.mk.inj h).2.symm
      · simp only [hrel, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        exact hmem.2
  subst hstEq
  cases pf? with
  | none =>
    simp only [encSilentOption_none, List.take_nil, Decoder.option, List.isEmpty_nil, ↓reduceIte]
  | some pf =>
    rw [List.take_of_length_le (hProveCap pf hmem), (Decoder.option actZKProofDecoder).decode_enc]

/-- Exact `PMF` equality between running `A n ck` via `actUnlinkSimHandlerWord` with truncated
word-level ZK queries against `secretOpeningZKOracle` and running `A.toTyped n ck` against
`actUnlinkZKJoint (cfg.toTyped n ck) b useSim`, whenever `A n ck` makes at most `qCap` queries
and `zkReplyBound` covers all supported commitment and proof replies. -/
theorem runWith_actUnlinkZKWord_eq_typed (cfg : WordActConfig) (zkReplyBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (b useSim : Bool) (qCap : ℕ)
    (A : WordActUnlinkAdversary) (hQ : (A n ck).IsQueryBounded qCap)
    (hComCap : ∀ (cid : ℕ), cid < qCap →
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
          zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length))
    (hIssCap : ∀ (cid : ℕ) (stmt : ActIssueStmt (List Bool) (List Bool))
      (nfSec r pf : List Bool),
      nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encActIssueStmt stmt)
          (encActIssueWit ⟨nfSec, r⟩))).support ∨
       pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encActIssueStmt stmt))).support) →
      (encSilentOption encActZKProof (some (.inl pf))).length ≤
        zkReplyBound n (ck.length +
          (encActZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hSpCap : ∀ (cidOld cidNew : ℕ)
      (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
      (aux : ActSpendAux wordActCarriers)
      (nfOld rOld nfNew rNew pf : List Bool) (tOld tNew : ℕ),
      nfOld ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
      rOld ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      tOld ≤ cfg.maxCredit n →
      nfNew ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
      rNew ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      tNew ≤ cfg.maxCredit n →
      (pf ∈ (ProbComp.eval (cfg.spendSys.prove n ck (encActSpendStmt stmt)
          (encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
            nfNew, tNew, rNew⟩))).support ∨
       pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck (encActSpendStmt stmt))).support) →
      (encSilentOption encActZKProof (some (.inr pf))).length ≤
        zkReplyBound n (ck.length +
          (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length)) :
    let zkOracle : Unit × List Bool → StateT (ActZKStore wordActCarriers) PMF (List Bool) :=
      fun req st =>
        let q := actZKQueryDecoder.decode req.2
        (ProbComp.eval ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com
            (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q).run st)).map
          fun ⟨r, st'⟩ => (encodeActZKReply q r, st')
    (ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers) =>
        (ProbOracleComp.runWith zkOracle
          (actUnlinkSimHandlerWord cfg n ck b
            (queryActZKCommitWord zkReplyBound n ck)
            (fun cid s =>
              (fun r => match r with | some (.inl pf) => some pf | _ => none) <$>
                queryActZKProveWord zkReplyBound n ck [cid] (.inl s) (.inl ()))
            (fun c1 c2 s aux =>
              (fun r => match r with | some (.inr pf) => some pf | _ => none) <$>
                queryActZKProveWord zkReplyBound n ck [c1, c2] (.inr s) (.inr aux))
            req st.1) st.2).map fun ⟨⟨r, s'⟩, store'⟩ => (r, s', store'))
      (A n ck) (⟨[], [], [], []⟩, [])).map Prod.fst =
    (ProbOracleComp.runWith (actUnlinkZKJoint (cfg.toTyped n ck) b useSim)
      (A.toTyped n ck) (⟨[], [], [], []⟩, [])).map Prod.fst := by
  intro zkOracle
  rw [WordActUnlinkAdversary.toTyped, ProbOracleComp.runWith_simulate]
  refine congrArg (PMF.map Prod.fst) ?_
  let hW : Unit × List Bool →
      StateT (ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers) PMF (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith zkOracle
        (actUnlinkSimHandlerWord cfg n ck b
          (queryActZKCommitWord zkReplyBound n ck)
          (fun cid s =>
            (fun r => match r with | some (.inl pf) => some pf | _ => none) <$>
              queryActZKProveWord zkReplyBound n ck [cid] (.inl s) (.inl ()))
          (fun c1 c2 s aux =>
            (fun r => match r with | some (.inr pf) => some pf | _ => none) <$>
              queryActZKProveWord zkReplyBound n ck [c1, c2] (.inr s) (.inr aux))
          req st.1) st.2).map fun ⟨⟨r, s'⟩, store'⟩ => (r, s', store')
  let hT : Unit × List Bool →
      StateT (ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers) PMF (List Bool) :=
    fun req st =>
      let q := actUnlinkQueryDecoder.decode req.2
      (actUnlinkZKJoint (cfg.toTyped n ck) b useSim q st).map
        fun ⟨r, st'⟩ => (encodeActUnlinkReply q r, st')
  have hSimStep :
      (fun (req : Unit × List Bool)
           (st : ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers) =>
        ProbOracleComp.runWith (actUnlinkZKJoint (cfg.toTyped n ck) b useSim)
          (encodeActUnlinkReply (actUnlinkQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actUnlinkQueryDecoder.decode req.2)) st) = hT := by
    funext req st
    simp only [hT, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    rfl
  rw [hSimStep]
  let inv : ℕ → ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers → Prop :=
    fun rem st =>
      ActUnlinkZKInv (cfg.toTyped n ck) b st ∧
      ActUnlinkZKStoreOk cfg n st.2 ∧
      st.2.length + rem ≤ qCap
  have hinit : inv qCap (⟨[], [], [], []⟩, []) :=
    ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h)⟩,
     ⟨(fun _ h => nomatch h), by simp⟩⟩
  refine runWith_congr_of_queryBounded_inv hW hT inv (fun rem req st hpos hinv => ?_)
    (A n ck) qCap (⟨[], [], [], []⟩, []) hQ hinit
  rcases st with ⟨sim, store⟩
  obtain ⟨hZK, hOk, hLen⟩ := hinv
  dsimp only at hOk hLen
  have hStepEq : hW req (sim, store) = hT req (sim, store) := by
    dsimp only [hW, hT, zkOracle, actUnlinkSimHandlerWord, actUnlinkZKJoint]
    generalize actUnlinkQueryDecoder.decode req.2 = q
    cases q with
    | issueStart pk c₀ ctxIss =>
      dsimp only [actUnlinkSimStep]
      by_cases hc : 0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit
      · simp only [decide_eq_true hc, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
          StateT.run_lift, pmf_norm, PMF.map_bind, PMF.bind_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSec hnf => ?_
        rw [eval_word_zkCommit_eq cfg zkReplyBound n ck useSim _ store
          (fun r hr => hComCap store.length (by omega) _ r hr)]
        rw [eval_zk_commit_query]
        simp only [pmf_norm, PMF.bind_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        rw [eval_word_zkProve_eq cfg zkReplyBound n ck useSim _ _ _ _]
        · refine congrArg _ (funext fun ⟨pf?, st'⟩ => ?_)
          cases pf? with
          | none =>
            simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
              Prod.map_apply, id_eq]
          | some pf =>
            cases pf with
            | inl p =>
              simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                Prod.map_apply, id_eq]
            | inr p =>
              simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                Prod.map_apply, id_eq]
        · intro pf hpf
          have hq := eval_zk_issueProve_query (cfg.toTyped n ck) useSim store c₀ ctxIss nfSec r hc.2
          rw [hq] at hpf
          dsimp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord] at hpf
          cases useSim with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq,
              Option.some.injEq] at hpf
            obtain ⟨p, hp, hpEq, _⟩ := hpf
            subst hpEq
            exact hIssCap store.length _ nfSec r p hnf hr (Or.inl hp)
          | true =>
            simp only [↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq, Option.some.injEq] at hpf
            obtain ⟨p, hp, hpEq, _⟩ := hpf
            subst hpEq
            exact hIssCap store.length _ nfSec r p hnf hr (Or.inr hp)
      · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure,
          StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | issueFinish iid resp =>
      dsimp only [actUnlinkSimStep]
      rcases sim.issPending[iid]? with _ | _ | pi <;>
        dsimp only <;>
        try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]; done)
      split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
        ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | spend tid chal debit =>
      dsimp only [actUnlinkSimStep]
      rcases hget : sim.pool[tid]? with _ | _ | pt <;>
        dsimp only <;>
        try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]; done)
      by_cases hc : 0 < debit ∧ debit ≤ pt.bal
      · have htok := hZK.pool_ok pt (List.mem_of_getElem? hget)
        obtain ⟨rOld, hgetOld, hcomOld⟩ := htok.store_ok
        have hOldOk := hOk _ (List.mem_of_getElem? hgetOld)
        simp only [decide_eq_true hc, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
          StateT.run_lift, pmf_norm, PMF.map_bind, PMF.bind_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSecNext hnf => ?_
        rw [eval_word_zkCommit_eq cfg zkReplyBound n ck useSim _ store
          (fun r hr => hComCap store.length (by omega) _ r hr)]
        rw [eval_zk_commit_query]
        simp only [pmf_norm, PMF.bind_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun rNext hr => ?_
        rw [eval_word_zkProve_eq cfg zkReplyBound n ck useSim _ _ _ _]
        · refine congrArg _ (funext fun ⟨pf?, st'⟩ => ?_)
          cases pf? with
          | none =>
            simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
              Prod.map_apply, id_eq]
          | some pf =>
            cases pf with
            | inl p =>
              simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                Prod.map_apply, id_eq]
            | inr p =>
              simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                Prod.map_apply, id_eq]
        · intro pf hpf
          have hq := eval_zk_spendProve_query (cfg.toTyped n ck) useSim store pt.pk pt.bal pt.tok
            htok chal debit hc.2 nfSecNext rNext hgetOld hcomOld
          rw [htok.bal_eq] at hq
          rw [hq] at hpf
          dsimp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord] at hpf
          have htNewLe : pt.bal - debit ≤ cfg.maxCredit n :=
            Nat.le_trans (Nat.sub_le _ _) htok.bal_le
          cases useSim with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq,
              Option.some.injEq] at hpf
            obtain ⟨p, hp, hpEq, _⟩ := hpf
            subst hpEq
            exact hSpCap pt.tok.cid store.length _ ⟨pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩
              pt.tok.nfSec rOld nfSecNext rNext p pt.tok.t (pt.bal - debit)
              hOldOk.1 hOldOk.2.2 hOldOk.2.1 hnf hr htNewLe (Or.inl hp)
          | true =>
            simp only [↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq, Option.some.injEq] at hpf
            obtain ⟨p, hp, hpEq, _⟩ := hpf
            subst hpEq
            exact hSpCap pt.tok.cid store.length _ ⟨pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩
              pt.tok.nfSec rOld nfSecNext rNext p pt.tok.t (pt.bal - debit)
              hOldOk.1 hOldOk.2.2 hOldOk.2.1 hnf hr htNewLe (Or.inr hp)
      · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure,
          StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | finalizeSpend psid resp =>
      dsimp only [actUnlinkSimStep]
      rcases sim.spendPending[psid]? with _ | _ | pps <;>
        dsimp only <;>
        try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]; done)
      split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
        ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | pair tid0 tid1 =>
      dsimp only [actUnlinkSimStep]
      by_cases htid : tid0 = tid1
      · simp only [decide_eq_true htid, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
          Prod.map_apply, id_eq]
      · simp only [decide_eq_false htid, Bool.false_eq_true, ↓reduceIte]
        rcases sim.pool[tid0]? with _ | _ | pt0 <;>
          rcases sim.pool[tid1]? with _ | _ | pt1 <;>
          dsimp only <;>
          try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
            ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]; done)
        by_cases hcond : pt0.pk = pt1.pk ∧ pt0.tok.ctxIss = pt1.tok.ctxIss
        · simp only [decide_eq_true hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure,
            StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
        · simp only [decide_eq_false hcond, Bool.not_false, ↓reduceIte,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure,
            StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | pairSpend pid slot chal debit =>
      dsimp only [actUnlinkSimStep]
      rcases hget : sim.pairs[pid]? with _ | cp <;> dsimp only
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
      · simp only [ActUnlinkSimPair.match_slot]
        rcases hstat : (cp.getSlot slot).status with tok | p <;> dsimp only
        · by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
          · have hcpInv := hZK.pairs_ok cp (List.mem_of_getElem? hget)
            have hssInv : ActSimSlotInv (cfg.toTyped n ck) b store cp.pk cp.ctxIss
                (cp.getSlot slot) := by cases slot <;> [exact hcpInv.1; exact hcpInv.2]
            have hok := hssInv.status_ok; rw [hstat] at hok
            obtain ⟨hctx, htok⟩ := hok
            obtain ⟨rOld, hgetOld, hcomOld⟩ := htok.store_ok
            have hOldOk := hOk _ (List.mem_of_getElem? hgetOld)
            have hdeb : debit ≤
                (if b then (cp.getSlot slot).bal1 else (cp.getSlot slot).bal0) := by
              cases b <;> [exact hc.2.1; exact hc.2.2]
            simp only [decide_eq_true hc, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, pmf_norm,
              PMF.map_bind, PMF.bind_map, Function.comp_def]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSecNext hnf => ?_
            rw [eval_word_zkCommit_eq cfg zkReplyBound n ck useSim _ store
              (fun r hr => hComCap store.length (by omega) _ r hr)]
            rw [eval_zk_commit_query]
            simp only [pmf_norm, PMF.bind_map, Function.comp_def]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun rNext hr => ?_
            rw [eval_word_zkProve_eq cfg zkReplyBound n ck useSim _ _ _ _]
            · refine congrArg _ (funext fun ⟨pf?, st'⟩ => ?_)
              cases pf? with
              | none =>
                simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                  Prod.map_apply, id_eq]
              | some pf =>
                cases pf with
                | inl p =>
                  simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                    Prod.map_apply, id_eq]
                | inr p =>
                  simp [ProbOracleComp.runWith_pure, ProbOracleComp.runState_pure, pmf_norm,
                    Prod.map_apply, id_eq]
            · intro pf hpf
              have hq := eval_zk_spendProve_query (cfg.toTyped n ck) useSim store cp.pk _ tok
                htok chal debit hdeb nfSecNext rNext hgetOld hcomOld
              rw [hctx] at hq
              rw [hq] at hpf
              dsimp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord] at hpf
              have htNewLe : tok.t + tok.x - debit ≤ cfg.maxCredit n := by
                have hmax : (cfg.toTyped n ck).maxCredit = cfg.maxCredit n := rfl
                have := htok.bal_eq; have := htok.bal_le; omega
              cases useSim with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq,
                  Option.some.injEq] at hpf
                obtain ⟨p, hp, hpEq, _⟩ := hpf
                subst hpEq
                exact hSpCap tok.cid store.length _ ⟨tok.x, tok.isInit, tok.c, tok.s⟩
                  tok.nfSec rOld nfSecNext rNext p tok.t (tok.t + tok.x - debit)
                  hOldOk.1 hOldOk.2.2 hOldOk.2.1 hnf hr htNewLe (Or.inl hp)
              | true =>
                simp only [↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq,
                  Option.some.injEq] at hpf
                obtain ⟨p, hp, hpEq, _⟩ := hpf
                subst hpEq
                exact hSpCap tok.cid store.length _ ⟨tok.x, tok.isInit, tok.c, tok.s⟩
                  tok.nfSec rOld nfSecNext rNext p tok.t (tok.t + tok.x - debit)
                  hOldOk.1 hOldOk.2.2 hOldOk.2.1 hnf hr htNewLe (Or.inr hp)
          · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
        · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
            ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
    | pairFinalize pid slot resp =>
      dsimp only [actUnlinkSimStep]
      rcases sim.pairs[pid]? with _ | cp <;> dsimp only
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
      · simp only [ActUnlinkSimPair.match_slot]
        rcases (cp.getSlot slot).status with tok | psp <;> dsimp only
        · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
            ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
        · split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
            ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, Prod.map_apply, id_eq]
  refine ⟨hStepEq, fun r st' hmem => ?_⟩
  rw [hStepEq] at hmem
  dsimp only [hT] at hmem
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨rep, ⟨sim', store'⟩⟩, hsup, hEq⟩ := hmem
  cases hEq
  refine ⟨actUnlinkZKInv_step (cfg.toTyped n ck) b useSim _ (sim, store) hZK rep
    (sim', store') hsup, ?_⟩
  dsimp only
  generalize actUnlinkQueryDecoder.decode req.2 = q at rep hsup
  cases q with
  | issueStart pk c₀ ctxIss =>
    by_cases hc : 0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit
    · rw [eval_zk_issueStart (cfg.toTyped n ck) b useSim sim store pk c₀ ctxIss hc.1 hc.2] at hsup
      supp_cases hsup with ⟨nfSec, hnf, r0, hr0, _, _, _, hEq'⟩
      obtain ⟨_, rfl⟩ := hEq'
      refine ⟨fun e he => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
      rcases List.mem_append.mp he with h | h
      · exact hOk e h
      · simp only [List.mem_singleton] at h; subst h
        refine ⟨hnf, ?_, hr0⟩
        have hle : c₀ ≤ cfg.maxCredit n := hc.2
        dsimp only [WordActConfig.toTyped]
        by_cases hpf : cfg.proofFreeIssue
        · simp only [hpf, ↓reduceIte]; exact Nat.zero_le _
        · simp only [hpf]; exact hle
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
      simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte, ProbOracleComp.runState_pure,
        StateT.run_pure, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
      exact hsup.2.2 ▸ ⟨hOk, by omega⟩
  | issueFinish iid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
    rcases hget : sim.issPending[iid]? with _ | _ | pi <;>
      simp only [hget, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup <;>
      try exact hsup.2.2 ▸ ⟨hOk, by omega⟩
    split at hsup <;>
      (simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
       exact hsup.2.2 ▸ ⟨hOk, by omega⟩)
  | spend tid chal debit =>
    by_cases hpt : ∃ pt, sim.pool[tid]? = some (some pt)
    · obtain ⟨pt, hget⟩ := hpt
      by_cases hc : 0 < debit ∧ debit ≤ pt.bal
      · have htok := hZK.pool_ok pt (List.mem_of_getElem? hget)
        obtain ⟨_, _, _, heval⟩ := eval_zk_spend (cfg.toTyped n ck) b useSim sim store tid pt
          hget htok chal debit hc.1 hc.2
        rw [heval] at hsup
        supp_cases hsup with ⟨nfSecNext, hnf, rNext, hrNext, _, _, _, hEq'⟩
        obtain ⟨_, rfl⟩ := hEq'
        refine ⟨fun e he => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
        rcases List.mem_append.mp he with h | h
        · exact hOk e h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨hnf, Nat.le_trans (Nat.sub_le _ _) htok.bal_le, hrNext⟩
      · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
        simp only [hget, decide_eq_false hc, Bool.not_false, ↓reduceIte,
          ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hsup
        exact hsup.2.2 ▸ ⟨hOk, by omega⟩
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
      rcases hget : sim.pool[tid]? with _ | _ | pt <;>
        simp only [hget, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup <;>
        first | exact hsup.2.2 ▸ ⟨hOk, by omega⟩ | exact absurd ⟨pt, hget⟩ hpt
  | finalizeSpend psid resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
    rcases hget : sim.spendPending[psid]? with _ | _ | pps <;>
      simp only [hget, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup <;>
      try exact hsup.2.2 ▸ ⟨hOk, by omega⟩
    split at hsup <;>
      (simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
       exact hsup.2.2 ▸ ⟨hOk, by omega⟩)
  | pair tid0 tid1 =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
    split at hsup
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
      exact hsup.2.2 ▸ ⟨hOk, by omega⟩
    · rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
        rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
        simp only [h0, h1, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup <;>
        try exact hsup.2.2 ▸ ⟨hOk, by omega⟩
      split at hsup <;>
        (simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
         exact hsup.2.2 ▸ ⟨hOk, by omega⟩)
  | pairSpend pid slot chal debit =>
    rcases hget : sim.pairs[pid]? with _ | cp
    · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
      simp only [hget, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
      exact hsup.2.2 ▸ ⟨hOk, by omega⟩
    · have hcpInv := hZK.pairs_ok cp (List.mem_of_getElem? hget)
      have hssInv : ActSimSlotInv (cfg.toTyped n ck) b store cp.pk cp.ctxIss
          (cp.getSlot slot) := by cases slot <;> [exact hcpInv.1; exact hcpInv.2]
      rcases hstat : (cp.getSlot slot).status with tok | p
      · by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
        · obtain ⟨_, _, _, heval⟩ := eval_zk_pairSpend (cfg.toTyped n ck) b useSim sim store
            pid cp hget slot tok hstat hssInv chal debit hc.1 hc.2.1 hc.2.2
          rw [heval] at hsup
          supp_cases hsup with ⟨nfSecNext, hnf, rNext, hrNext, _, _, _, hEq'⟩
          obtain ⟨_, rfl⟩ := hEq'
          refine ⟨fun e he => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
          rcases List.mem_append.mp he with h | h
          · exact hOk e h
          · simp only [List.mem_singleton] at h; subst h
            have hok := hssInv.status_ok; rw [hstat] at hok
            refine ⟨hnf, ?_, hrNext⟩
            dsimp only
            have hmax : (cfg.toTyped n ck).maxCredit = cfg.maxCredit n := rfl
            have := hok.2.bal_eq; have := hok.2.bal_le; omega
        · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
          simp only [hget, ActUnlinkSimPair.match_slot, hstat, decide_eq_false hc, Bool.not_false,
            ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
          exact hsup.2.2 ▸ ⟨hOk, by omega⟩
      · dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
        simp only [hget, ActUnlinkSimPair.match_slot, hstat, ProbOracleComp.runState_pure,
          StateT.run_pure, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
        exact hsup.2.2 ▸ ⟨hOk, by omega⟩
  | pairFinalize pid slot resp =>
    dsimp only [actUnlinkZKJoint, actUnlinkSimStep] at hsup
    rcases hget : sim.pairs[pid]? with _ | cp <;>
      simp only [hget, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
    · exact hsup.2.2 ▸ ⟨hOk, by omega⟩
    · simp only [ActUnlinkSimPair.match_slot] at hsup
      rcases hstat : (cp.getSlot slot).status with tok | psp <;>
        simp only [hstat, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
      · exact hsup.2.2 ▸ ⟨hOk, by omega⟩
      · split at hsup <;>
          (simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
           exact hsup.2.2 ▸ ⟨hOk, by omega⟩)

end TruncationSoundness

end Cslib.Crypto.AnonymousToken.MintPresent
