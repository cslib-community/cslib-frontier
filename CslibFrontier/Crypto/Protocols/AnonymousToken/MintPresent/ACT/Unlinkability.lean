/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Unlinkability.Hops
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Malicious-Moderator Unlinkability and Balance-Hiding for Commit-and-Prove ACT

Proves the concrete, finite-query malicious-Moderator unlinkability and balance-hiding reduction
for `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT` against the unmodified
`Cslib.Crypto.AnonymousToken.ACT.unlinkExperiment` (covering multi-round spends, stalled/no-update
slots, initial-vs-change unlinkability, and balance-hiding in both proof-free and proof-bearing
issuance modes).

The reduction proceeds through two concrete hybrids on the bit-guessing form of `ACT-UNLINK`,
building on the shared definitions, query bounds, and dummy-hybrid bit-independence theorem
re-exported from `CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Unlinkability.Hops`:

1. **Zero-knowledge hop (`H₀ → H₁`):** `actUnlinkZKDist` routes every honest commitment and
   issuance/spend proof through `secretOpeningZKOracle` for `actCombinedSys cfg`, replacing real
   proofs by witness-free simulated proofs (`simProve`) at a `2 * Q` query budget.
2. **Adaptive multi-commitment hiding hop (`H₁ → H₂`):** `actUnlinkHideProg` and its single-slot
   reduction `actUnlinkHideDist` (`Commitment.slotHidingReduction`) switch all `≤ Q` commitments
   from real token messages to a fixed dummy message `⟨dummyNfSec, dummyCtx, 0⟩`.
3. **Perfect bit-independence in `H₂`:** proved as `eval_actUnlinkMultiCommit_dummy` in
   `ACT.Unlinkability.Hops`, showing that guessing `b` in `H₂` succeeds with probability `1 / 2`.

## Scope

All security bounds in this module are **original concrete, finite-query reduction lemmas**
(`Adv(A) ≤ 2 * Adv^{SO-ZK}(D_A) + 2 * Q * Adv^{hide}(B_A)`) over `ProbComp` and `ProbOracleComp`
with explicit reduction programs and explicit `IsQueryBounded` query bounds. They are **not**
asymptotic PPT security theorems (no Turing-machine runtime certificates; tracked under `#7068`).
The reduction requires neither `sig.Correct` nor `spendSys.Complete`, since the malicious Moderator
supplies all signatures and no honest verification check gates the unlinkability challenger.

## Main definitions

Re-exported from `CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Unlinkability.Hops`:

* `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimIss`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimPool`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimSpend`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimSlotStatus`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimSlot`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimPair`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimState`: opening-free state records for the
  `ACT-UNLINK` reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkSimStep`: shared `ACT-UNLINK` transition
  parameterized by commitment and proving callbacks.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkZKDist`: explicit `SecretOpeningZK`
  distinguisher for `ACT.unlinkExperiment`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideDist`: adaptive `Q`-slot commitment-pair
  program and single-slot `TwoStage` commitment-hiding reduction.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkZKDist_queryBound` (re-exported):
  `actUnlinkZKDist` makes at most `2 * Q` queries whenever the adversary makes at most `Q` queries.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideProg_queryBound` (re-exported):
  `actUnlinkHideProg` makes at most `Q` commitment queries whenever the adversary makes at most `Q`
  queries.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_unlinkExperiment_advantage_le`: concrete
  finite-query malicious-Moderator unlinkability and balance-hiding reduction bounding
  `ACT.unlinkExperiment` advantage by `2 * Adv^{SO-ZK} + 2 * Q * Adv^{hide}`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`, `#proof-status`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT construction.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Commitment Cslib.Probability
open scoped NNReal

section Unlinkability

variable {C : ActCarriers}

/-! #### Slot setter and list helpers -/

private def ActUnlinkSimPair.setSlot (cp : ActUnlinkSimPair C) (slot : ACT.PairSlot)
    (ss : ActUnlinkSimSlot C) : ActUnlinkSimPair C :=
  match slot with
  | .left => { cp with leftSlot := ss }
  | .right => { cp with rightSlot := ss }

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

/-! #### Joint ZK oracle, invariant, and exact step evaluators -/

private abbrev ActZKStore (C : ActCarriers) := List (ActComMsg C.NfSecret C.Context × C.Opening)

private def actUnlinkZKHandler [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b : Bool) :
    (q : ACT.UnlinkQuery (actTypes C)) →
      StateT (ActUnlinkSimState C) (ProbOracleComp (ActZKSpec C))
        (ACT.unlinkReply (actTypes C) q) :=
  actUnlinkSimStep cfg b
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

private noncomputable def actUnlinkZKJoint [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (q : ACT.UnlinkQuery (actTypes C))
    (st : ActUnlinkSimState C × ActZKStore C) :
    PMF (ACT.unlinkReply (actTypes C) q × (ActUnlinkSimState C × ActZKStore C)) :=
  (ProbComp.eval (((actUnlinkZKHandler cfg b q st.1).runState
      (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run st.2)).map
    fun ⟨⟨r, s'⟩, store'⟩ => (r, s', store')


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
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep]
  simp only [hpos, hle, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    StateT.run_bind, StateT.run_lift, pmf_norm]
  refine congrArg _ (funext fun nfSec => ?_)
  rw [eval_zk_commit_query]
  simp only [pmf_norm]
  refine congrArg _ (funext fun r => ?_)
  have hrel : cfg.mint.issueProof.rel
      ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩
      ⟨nfSec, r⟩ := by
    rw [cfg.issueRel_iff]
    cases cfg.proofFreeIssue
    · exact ⟨hle, rfl⟩
    · trivial
  have hp : ((secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim
        (SecretOpeningZKQuery.prove [store.length]
          (Sum.inl ⟨ctxIss, c₀,
            cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩)
          (Sum.inl ()))).run
        (store ++ [(⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)])).eval =
      (if useSim then
          cfg.mint.issueProof.simProve
            ⟨ctxIss, c₀,
              cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩
        else
          cfg.mint.issueProof.prove
            ⟨ctxIss, c₀,
              cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩
            ⟨nfSec, r⟩).eval.map fun pf =>
        (some (Sum.inl pf),
          store ++ [(⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)]) := by
    dsimp only [secretOpeningZKOracle]
    simp only [StateT.run, List.mapM_cons, List.mapM_nil, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      actMkWit, actCombinedSys, PresentationSystem.sum, hrel, ↓reduceIte]
    cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]
  rw [hp]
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
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep]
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
                { sim with pairs := sim.pairs.set pid (cp.setSlot slot ss') },
                store ++ [(⟨nfSecNext, cp.ctxIss, tNext⟩, rNext)]) := by
  have hok := hssInv.status_ok
  rw [hstat] at hok
  obtain ⟨hctx, htok⟩ := hok
  have hdeb : debit ≤ (if b then (cp.getSlot slot).bal1 else (cp.getSlot slot).bal0) := by
    cases b <;> [exact hle0; exact hle1]
  obtain ⟨rOld, hgetOld, hcomOld⟩ := htok.store_ok
  refine ⟨rOld, hctx ▸ hgetOld, hctx ▸ hcomOld, ?_⟩
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep]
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
    ProbOracleComp.runState_pure, StateT.run_pure, PMF.map, pmf_norm, ActUnlinkSimPair.setSlot]

private lemma actUnlinkZKInv_issueStart [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (pk : C.PK) (c₀ : ℕ) (ctxIss : C.Context)
    {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.issueStart pk c₀ ctxIss)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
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
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure,
      PMF.mem_support_pure_iff] at hstep
    cases hstep
    exact hinv

private lemma actUnlinkZKInv_issueFinish [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (iid : ℕ) (resp : ActIssueResponse C.Sig)
    {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.issueFinish iid resp)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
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
    cases hstep
    exact ⟨hiss', hinv.pool_ok, hinv.spend_ok, hinv.pairs_ok⟩

private lemma actUnlinkZKInv_spend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (tid : ℕ) (chal : C.Challenge) (debit : ℕ)
    {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.spend tid chal debit)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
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
        fun cp h => ⟨(hinv.pairs_ok cp h).1.append_store e, (hinv.pairs_ok cp h).2.append_store e⟩⟩
      simp only [List.mem_singleton, Option.some.injEq] at hm
      subst hm
      exact ⟨by dsimp only; omega, rNext, by simp, rfl⟩
    · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
      simp only [hget, hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      exact hstep.2.symm ▸ hinv
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
    rcases hget : sim.pool[tid]? with _ | _ | pt <;>
      simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
      first | exact hstep.2.symm ▸ hinv | exact absurd ⟨pt, hget⟩ hpt

private lemma actUnlinkZKInv_finalizeSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (psid : ℕ) (resp : ActSpendResponse C.Sig)
    {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.finalizeSpend psid resp)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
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
    cases hstep
    exact hinv

private lemma actUnlinkZKInv_pair [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (tid0 tid1 : ℕ) {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.pair tid0 tid1)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
  split at hstep
  · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
    cases hstep
    exact hinv
  · rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
      rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
      simp only [h0, h1, eval_zk_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
      try exact hstep.2.symm ▸ hinv
    split at hstep
    · rw [eval_zk_pure, PMF.mem_support_pure_iff] at hstep
      cases hstep
      exact hinv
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

private lemma actUnlinkZKInv_pairSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (pid : ℕ) (slot : ACT.PairSlot)
    (chal : C.Challenge) (debit : ℕ) {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.pairSpend pid slot chal debit)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
  rcases hget : sim.pairs[pid]? with _ | cp
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
    simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
    cases hstep
    exact hinv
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
        · exact ⟨(hinv.pairs_ok cp' hm).1.append_store e, (hinv.pairs_ok cp' hm).2.append_store e⟩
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
      · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
        simp only [hget, ActUnlinkSimPair.match_slot, hstat, hc, decide_false, Bool.not_false,
          ↓reduceIte, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
        cases hstep
        exact hinv
    · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
      simp only [hget, ActUnlinkSimPair.match_slot, hstat, eval_zk_pure,
        PMF.mem_support_pure_iff] at hstep
      cases hstep
      exact hinv

private lemma actUnlinkZKInv_pairFinalize [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b (sim, store)) (pid : ℕ) (slot : ACT.PairSlot)
    (resp : ActSpendResponse C.Sig) {a st'}
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim (.pairFinalize pid slot resp)
      (sim, store)).support) : ActUnlinkZKInv cfg b st' := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep] at hstep
  rcases hget : sim.pairs[pid]? with _ | cp <;>
    simp only [hget, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
  · cases hstep
    exact hinv
  · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
    have hssInv : ActSimSlotInv cfg b store cp.pk cp.ctxIss (cp.getSlot slot) := by
      cases slot <;> [exact hcpInv.1; exact hcpInv.2]
    simp only [ActUnlinkSimPair.match_slot] at hstep
    rcases hstat : (cp.getSlot slot).status with tok | psp <;>
      simp only [hstat, eval_zk_pure, PMF.mem_support_pure_iff] at hstep
    · cases hstep
      exact hinv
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
          have hadd : (if b then (cp.getSlot slot).bal1 else (cp.getSlot slot).bal0) + resp.refund =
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
        cases hstep
        exact hinv

private lemma actUnlinkZKInv_step [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b useSim : Bool) (q : ACT.UnlinkQuery (actTypes C))
    (st : ActUnlinkSimState C × ActZKStore C) (hinv : ActUnlinkZKInv cfg b st)
    (a : ACT.unlinkReply (actTypes C) q) (st' : ActUnlinkSimState C × ActZKStore C)
    (hstep : (a, st') ∈ (actUnlinkZKJoint cfg b useSim q st).support) :
    ActUnlinkZKInv cfg b st' := by
  rcases st with ⟨sim, store⟩
  cases q with
  | issueStart pk c₀ ctxIss =>
    exact actUnlinkZKInv_issueStart cfg b useSim sim store hinv pk c₀ ctxIss hstep
  | issueFinish iid resp =>
    exact actUnlinkZKInv_issueFinish cfg b useSim sim store hinv iid resp hstep
  | spend tid chal debit =>
    exact actUnlinkZKInv_spend cfg b useSim sim store hinv tid chal debit hstep
  | finalizeSpend psid resp =>
    exact actUnlinkZKInv_finalizeSpend cfg b useSim sim store hinv psid resp hstep
  | pair tid0 tid1 => exact actUnlinkZKInv_pair cfg b useSim sim store hinv tid0 tid1 hstep
  | pairSpend pid slot chal debit =>
    exact actUnlinkZKInv_pairSpend cfg b useSim sim store hinv pid slot chal debit hstep
  | pairFinalize pid slot resp =>
    exact actUnlinkZKInv_pairFinalize cfg b useSim sim store hinv pid slot resp hstep

/-! #### State reconstruction `toRealState` (`H₀ = G_real`) -/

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
  obtain ⟨_, _, _, _, hcp⟩ := toRealPair_spec h
  rw [hcp]
  rfl

private lemma toRealState_append_store {cfg : ActConfig C} {b : Bool}
    {sim : ActUnlinkSimState C} {store : ActZKStore C}
    (hinv : ActUnlinkZKInv cfg b (sim, store))
    (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    toRealState (sim, store ++ [e]) = toRealState (sim, store) := by
  cases sim with | mk iss pool sp pairs =>
  simp only [toRealState, ACT.UnlinkState.mk.injEq]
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
  have h := toRealState_append_store hinv e
  simpa only [toRealState, ACT.UnlinkState.mk.injEq] using h

private lemma toRealPair_append_isSome {cfg : ActConfig C} {b : Bool}
    {sim : ActUnlinkSimState C} {store : ActZKStore C}
    (hinv : ActUnlinkZKInv cfg b (sim, store))
    (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    ∀ c ∈ sim.pairs, (toRealPair (store ++ [e]) c).isSome :=
  fun c hc => toRealPair_isSome ⟨(hinv.pairs_ok c hc).1.append_store e,
    (hinv.pairs_ok c hc).2.append_store e⟩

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

private lemma toRealPool_of_inv {cfg : ActConfig C} {store : ActZKStore C} {pt : ActUnlinkSimPool C}
    (htok : ActSimTokInv cfg store pt.pk pt.bal pt.tok) :
    ∃ r, store[pt.tok.cid]? = some (⟨pt.tok.nfSec, pt.tok.ctxIss, pt.tok.t⟩, r) ∧
      toRealPool store pt = some ⟨pt.pk, pt.tok.ctxIss, pt.bal,
        ⟨pt.tok.nfSec, pt.tok.t, r, pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩⟩ := by
  obtain ⟨r, hr, _⟩ := htok.store_ok
  exact ⟨r, hr, by simp only [toRealPool, toRealTok, hr, Option.map_some]⟩

private lemma toRealPair_setSlot_eq {store : ActZKStore C} {cp : ActUnlinkSimPair C}
    {rl rr rs' : ACT.PairSlotState (actTypes C)} {ss' : ActUnlinkSimSlot C}
    (slot : ACT.PairSlot) (hrl : toRealSlot store cp.leftSlot = some rl)
    (hrr : toRealSlot store cp.rightSlot = some rr) (hs : toRealSlot store ss' = some rs') :
    toRealPair store (cp.setSlot slot ss') =
      some (ACT.ChallengePair.setSlot ⟨cp.pk, cp.ctxIss, rl, rr⟩ slot rs') := by
  cases slot <;>
    simp only [toRealPair, ActUnlinkSimPair.setSlot, ACT.ChallengePair.setSlot, hrl, hrr, hs,
      Option.bind_some, Option.map_some]

private lemma actUnlinkZKJoint_real_issueStart [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (pk : C.PK) (c₀ : ℕ) (ctxIss : C.Context) :
    (actUnlinkZKJoint cfg b false (.issueStart pk c₀ ctxIss) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.issueStart pk c₀ ctxIss)
        (toRealState (sim, store))).eval := by
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.issueStart pk c₀ ctxIss)).run _).eval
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
    dsimp only [e] at hissP hpoolP hspP hpairsP
    have htail : toRealIss (store ++ [e])
        ⟨store.length, pk, c₀, ctxIss, nfSec,
          cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ =
        some ⟨pk, c₀, ctxIss, ⟨nfSec, r, ctxIss,
          cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩⟩ := by
      simp only [toRealIss, e, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.map_some]
    dsimp only [e] at htail
    simp only [Function.comp_def, toRealState, List.length_map, List.map_append,
      List.map_singleton, Option.bind_some, htail, hissP, hpoolP, hspP, hpairsP]
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
    simp only [commitProveACT, hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure,
      StateT.run_pure, pmf_norm]

private lemma actUnlinkZKJoint_real_issueFinish [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (iid : ℕ) (resp : ActIssueResponse C.Sig) :
    (actUnlinkZKJoint cfg b false (.issueFinish iid resp) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.issueFinish iid resp)
        (toRealState (sim, store))).eval := by
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.issueFinish iid resp)).run _).eval
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState]
  rcases hget : sim.issPending[iid]? with _ | _ | pi <;>
    simp only [List.getElem?_map, hget, Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some, eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
  have hpi := hinv.iss_ok pi (List.mem_of_getElem? hget)
  obtain ⟨r, hr, _⟩ := hpi.store_ok
  dsimp only at hr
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

private lemma actUnlinkZKJoint_real_spend [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) :
    (actUnlinkZKJoint cfg b false (.spend tid chal debit) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.spend tid chal debit)
        (toRealState (sim, store))).eval := by
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.spend tid chal debit)).run _).eval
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
        Option.map_some, Option.bind_some, hpoolEq, hc.1, hc.2, and_self, decide_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, commitProveACT, hguard, StateT.run_lift,
        StateT.run_set, StateT.run_pure, PMF.map, pmf_norm]
      simp only [htok.bal_eq]
      refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext =>
        congrArg _ (funext fun _ => ?_)))
      let e : ActComMsg C.NfSecret C.Context × C.Opening :=
        (⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩, rNext)
      obtain ⟨hissP, hpoolP, hspP, hpairsP⟩ := toRealState_append_parts hinv e
      dsimp only [e] at hissP hpoolP hspP hpairsP
      have hspEq : toRealSpend (store ++ [e])
          ⟨pt.pk, ⟨store.length, pt.tok.ctxIss, nfSecNext, pt.bal - debit,
            cfg.mint.com.eval ⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩ rNext⟩⟩ =
          some ⟨pt.pk, pt.tok.ctxIss, pt.bal - debit,
            ⟨nfSecNext, pt.bal - debit, rNext, pt.tok.ctxIss,
              cfg.mint.com.eval ⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩ rNext⟩⟩ := by
        simp only [toRealSpend, toRealPend, e, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.map_some]
      dsimp only [e] at hspEq
      simp only [List.length_map, List.map_set, List.map_append, List.map_singleton,
        Option.bind_none, Option.bind_some, hspEq, hissP, hpoolP, hspP, hpairsP]
    · obtain ⟨_, _, hpoolEq⟩ := toRealPool_of_inv htok
      dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState, List.getElem?_map, hget,
        Option.map_some, Option.bind_some, hpoolEq, hc, decide_false, Bool.not_false, ↓reduceIte,
        eval_zk_pure, StateT.run_pure, pmf_norm]
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
    rcases hget : sim.pool[tid]? with _ | _ | pt <;>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState, List.getElem?_map, hget,
        Option.map_none, Option.map_some, Option.bind_none, eval_zk_pure, StateT.run_pure, pmf_norm]
    exact absurd ⟨pt, hget⟩ hpt

private lemma actUnlinkZKJoint_real_finalizeSpend [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (psid : ℕ) (resp : ActSpendResponse C.Sig) :
    (actUnlinkZKJoint cfg b false (.finalizeSpend psid resp) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.finalizeSpend psid resp)
        (toRealState (sim, store))).eval := by
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.finalizeSpend psid resp)).run _).eval
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState]
  rcases hget : sim.spendPending[psid]? with _ | _ | pps <;>
    simp only [List.getElem?_map, hget, Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some, eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
  obtain ⟨r, hr, _⟩ := (hinv.spend_ok pps (List.mem_of_getElem? hget)).store_ok
  dsimp only at hr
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
          (cfg.mint.tag pps.pend.cNext ⟨false, resp.refund, pps.pend.ctxIss⟩) resp.sig = false := by
        simpa only [hcap, decide_true, Bool.true_and, Bool.not_eq_true] using hc
      simp only [hcap, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsig,
        Bool.and_false, StateT.run_pure, pmf_norm]
    · simp only [hcap, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure, pmf_norm]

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

private lemma actUnlinkZKJoint_real_pair [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (tid0 tid1 : ℕ) :
    (actUnlinkZKJoint cfg b false (.pair tid0 tid1) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.pair tid0 tid1)
        (toRealState (sim, store))).eval := by
  have hisSome : ∀ cp ∈ sim.pairs, (toRealPair store cp).isSome :=
    fun cp hcp => toRealPair_isSome (hinv.pairs_ok cp hcp)
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.pair tid0 tid1)).run _).eval
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState]
  split
  · rename_i heq
    rw [eval_zk_pure]
    simp only [StateT.run_pure, pmf_norm]
  · rename_i hne
    rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
      simp only [List.getElem?_map, h0, Option.map_none, Option.map_some, Option.bind_none,
        Option.bind_some, eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
    obtain ⟨r0, hr0, hp0⟩ := toRealPool_of_inv (hinv.pool_ok pt0 (List.mem_of_getElem? h0))
    rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
      simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, hp0,
        eval_zk_pure, PMF.pure_map, StateT.run_pure, ProbComp.eval_pure]
    obtain ⟨r1, hr1, hp1⟩ := toRealPool_of_inv (hinv.pool_ok pt1 (List.mem_of_getElem? h1))
    simp only [hp1]
    split <;> rename_i hc
    · rw [eval_zk_pure]
      simp only [StateT.run_pure, pmf_norm]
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

private lemma toRealSlot_held_append (store : ActZKStore C) (nf : C.NfSecret) (ctx : C.Context)
    (rem : ℕ) (r : C.Opening) (c : C.Com) (b0 b1 : ℕ) :
    toRealSlot (store ++ [(⟨nf, ctx, rem⟩, r)])
      ⟨.held ⟨store.length, ctx, nf, rem, c⟩, b0, b1⟩ =
    some ⟨.held ⟨nf, rem, r, ctx, c⟩, b0, b1⟩ := by
  simp only [toRealSlot, toRealPend, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.map_some]

private lemma actUnlinkZKJoint_real_pairSpend [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (pid : ℕ) (slot : ACT.PairSlot) (chal : C.Challenge) (debit : ℕ) :
    (actUnlinkZKJoint cfg b false (.pairSpend pid slot chal debit) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.pairSpend pid slot chal debit)
        (toRealState (sim, store))).eval := by
  have hisSome : ∀ cp ∈ sim.pairs, (toRealPair store cp).isSome :=
    fun cp hcp => toRealPair_isSome (hinv.pairs_ok cp hcp)
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.pairSpend pid slot chal debit)).run _).eval
  rcases hget : sim.pairs[pid]? with _ | cp
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
      List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_none, eval_zk_pure,
      StateT.run_pure, pmf_norm]
  · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
    dsimp only at hcpInv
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
        have hsetList := filterMap_set_of_isSome (toRealPair_append_isSome hinv e) pid
          (toRealPair_setSlot_eq slot ((toRealSlot_spec hcpInv.1).2 e ▸ hrl)
            ((toRealSlot_spec hcpInv.2).2 e ▸ hrr)
            (toRealSlot_held_append store nfSecNext cp.ctxIss (tok.t + tok.x - debit) rNext
              (cfg.mint.com.eval ⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩ rNext)
              ((cp.getSlot slot).bal0 - debit) ((cp.getSlot slot).bal1 - debit)))
        dsimp only [e] at hissP hpoolP hspP hpairsP hsetList
        simp only [hissP, hpoolP, hspP, hsetList, hpairsP]
      · obtain ⟨rOld, hgetOld, _⟩ := htok.store_ok
        simp only [toRealSlot, hstat, toRealTok, hgetOld, Option.map_some,
          Option.some.injEq] at hgetSlot
        dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
          List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_some, hrcp,
          ← hgetSlot, ActUnlinkSimPair.match_slot, hstat, hc, decide_false, Bool.not_false,
          ↓reduceIte, eval_zk_pure, StateT.run_pure, pmf_norm]
    · obtain ⟨_, _, hp⟩ := hstat ▸ hssInv.status_ok
      obtain ⟨r, hr, _⟩ := hp.store_ok
      simp only [toRealSlot, hstat, toRealPend, hr, Option.map_some, Option.some.injEq] at hgetSlot
      dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
        List.getElem?_filterMap_of_forall_isSome hisSome, hget, Option.bind_some, hrcp, ← hgetSlot,
        ActUnlinkSimPair.match_slot, hstat, eval_zk_pure, StateT.run_pure, pmf_norm]

private lemma actUnlinkZKJoint_real_pairFinalize [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (pid : ℕ) (slot : ACT.PairSlot) (resp : ActSpendResponse C.Sig) :
    (actUnlinkZKJoint cfg b false (.pairFinalize pid slot resp) (sim, store)).map
        (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b (.pairFinalize pid slot resp)
        (toRealState (sim, store))).eval := by
  have hisSome : ∀ cp ∈ sim.pairs, (toRealPair store cp).isSome :=
    fun cp hcp => toRealPair_isSome (hinv.pairs_ok cp hcp)
  change _ = ((ACT.unlinkOracle (commitProveACT cfg) b (.pairFinalize pid slot resp)).run _).eval
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkSimStep, ACT.unlinkOracle]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, toRealState,
    List.getElem?_filterMap_of_forall_isSome hisSome]
  rcases hget : sim.pairs[pid]? with _ | cp <;> simp only [Option.bind_none, Option.bind_some]
  · rw [eval_zk_pure]
    simp only [StateT.run_pure, pmf_norm]
  · have hcpInv := hinv.pairs_ok cp (List.mem_of_getElem? hget)
    dsimp only at hcpInv
    obtain ⟨rl, rr, hrl, hrr, hrcp, hssInv, hgetSlot⟩ := toRealPair_slot_spec slot hcpInv
    simp only [ActUnlinkSimPair.match_slot, hrcp]
    rcases hstat : (cp.getSlot slot).status with tok | psp <;> dsimp only
    · rw [eval_zk_pure]
      have hok := hssInv.status_ok
      rw [hstat] at hok
      obtain ⟨r, hr, _⟩ := hok.2.store_ok
      simp only [toRealSlot, hstat, toRealTok, hr, Option.map_some, Option.some.injEq] at hgetSlot
      simp only [← hgetSlot, StateT.run_pure, pmf_norm]
    · have hok := hssInv.status_ok
      rw [hstat] at hok
      obtain ⟨hctx, _, hpsp⟩ := hok
      obtain ⟨r, hr, _⟩ := hpsp.store_ok
      simp only [toRealSlot, hstat, toRealPend, hr, Option.map_some, Option.some.injEq] at hgetSlot
      split <;> rename_i hc
      · rw [eval_zk_pure]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hb0, hb1⟩, hsig⟩ := hc
        have href : resp.refund ≤ cfg.maxCredit := by omega
        have hsetPair := toRealPair_setSlot_eq slot hrl hrr
          (by simp only [toRealSlot, toRealTok, hr, Option.map_some] :
            toRealSlot store ⟨.live ⟨psp.cidNext, cp.ctxIss, psp.nfSecNext, psp.tNext, resp.refund,
              false, psp.cNext, resp.sig⟩,
              (cp.getSlot slot).bal0 + resp.refund, (cp.getSlot slot).bal1 + resp.refund⟩ =
            some ⟨.live ⟨psp.nfSecNext, psp.tNext, r, resp.refund, false, psp.cNext, resp.sig⟩,
              (cp.getSlot slot).bal0 + resp.refund, (cp.getSlot slot).bal1 + resp.refund⟩)
        simp only [← hgetSlot, commitProveACT, hb0, hb1, hsig, hctx, href, and_self, decide_true,
          Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte, StateT.run_bind,
          StateT.run_set, StateT.run_pure, pure_bind, pmf_norm]
        cases slot <;> (
          dsimp only [ActUnlinkSimPair.setSlot, ACT.ChallengePair.setSlot] at hsetPair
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

private lemma actUnlinkZKJoint_step_real [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C × ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b st) :
    (actUnlinkZKJoint cfg b false q st).map (fun (a, st') => (a, toRealState st')) =
      (ACT.unlinkOracle (commitProveACT cfg) b q (toRealState st)).eval := by
  rcases st with ⟨sim, store⟩
  cases q with
  | issueStart pk c₀ ctxIss =>
    exact actUnlinkZKJoint_real_issueStart cfg b sim store hinv pk c₀ ctxIss
  | issueFinish iid resp => exact actUnlinkZKJoint_real_issueFinish cfg b sim store hinv iid resp
  | spend tid chal debit => exact actUnlinkZKJoint_real_spend cfg b sim store hinv tid chal debit
  | finalizeSpend psid resp =>
    exact actUnlinkZKJoint_real_finalizeSpend cfg b sim store hinv psid resp
  | pair tid0 tid1 => exact actUnlinkZKJoint_real_pair cfg b sim store hinv tid0 tid1
  | pairSpend pid slot chal debit =>
    exact actUnlinkZKJoint_real_pairSpend cfg b sim store hinv pid slot chal debit
  | pairFinalize pid slot resp =>
    exact actUnlinkZKJoint_real_pairFinalize cfg b sim store hinv pid slot resp

/-! #### Erasing commitment handles (`H₁ = H₁'`) -/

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

private lemma actUnlinkZKJoint_sim_issueStart [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (pk : C.PK) (c₀ : ℕ) (ctxIss : C.Context) :
    (actUnlinkZKJoint cfg b true (.issueStart pk c₀ ctxIss) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.issueStart pk c₀ ctxIss)
        (eraseCids (sim, store)) := by
  by_cases hc : 0 < c₀ ∧ c₀ ≤ cfg.maxCredit
  · rw [eval_zk_issueStart cfg b true sim store pk c₀ ctxIss hc.1 hc.2]
    dsimp only [actUnlinkHideOracle, actUnlinkSimStep]
    simp only [hc.1, hc.2, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      PMF.map, pmf_norm, eraseCids, eraseIssCid, List.length_map,
      List.map_append, List.map_singleton, Option.map_some]
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte, eval_zk_pure, pmf_norm]

private lemma actUnlinkZKJoint_sim_issueFinish [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (iid : ℕ) (resp : ActIssueResponse C.Sig) :
    (actUnlinkZKJoint cfg b true (.issueFinish iid resp) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.issueFinish iid resp)
        (eraseCids (sim, store)) := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
  rcases hget : sim.issPending[iid]? with _ | _ | pi <;>
    simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
      eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
  split <;>
    simp only [eval_zk_pure, pmf_norm, List.map_set, Option.map_none,
      List.map_append, List.map_singleton, List.length_map, Option.map_some]

private lemma actUnlinkZKJoint_sim_spend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) :
    (actUnlinkZKJoint cfg b true (.spend tid chal debit) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.spend tid chal debit)
        (eraseCids (sim, store)) := by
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
    · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
      simp only [eraseCids, List.getElem?_map, hget, Option.map_some, hc, decide_false,
        Bool.not_false, ↓reduceIte, eval_zk_pure, pmf_norm]
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
    rcases hget : sim.pool[tid]? with _ | _ | pt <;>
      simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
        eval_zk_pure, pmf_norm]
    exact absurd ⟨pt, hget⟩ hpt

private lemma actUnlinkZKJoint_sim_finalizeSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (psid : ℕ) (resp : ActSpendResponse C.Sig) :
    (actUnlinkZKJoint cfg b true (.finalizeSpend psid resp) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.finalizeSpend psid resp)
        (eraseCids (sim, store)) := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
  rcases hget : sim.spendPending[psid]? with _ | _ | pps <;>
    simp only [eraseCids, List.getElem?_map, hget, Option.map_none, Option.map_some,
      eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
  split <;>
    simp only [eval_zk_pure, pmf_norm, List.map_set, Option.map_none,
      List.map_append, List.map_singleton, List.length_map, Option.map_some]

private lemma actUnlinkZKJoint_sim_pair [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (tid0 tid1 : ℕ) :
    (actUnlinkZKJoint cfg b true (.pair tid0 tid1) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.pair tid0 tid1)
        (eraseCids (sim, store)) := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
  split
  · rw [eval_zk_pure]
    simp only [pmf_norm]
  · rcases h0 : sim.pool[tid0]? with _ | _ | pt0 <;>
      rcases h1 : sim.pool[tid1]? with _ | _ | pt1 <;>
      simp only [eraseCids, List.getElem?_map, h0, h1, Option.map_none, Option.map_some,
        eval_zk_pure, PMF.pure_map, ProbComp.eval_pure]
    split
    · rw [eval_zk_pure]
      simp only [pmf_norm]
    · rw [eval_zk_pure]
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, List.map_set, Option.map_none,
          List.map_append, List.map_singleton, List.length_map, erasePairCid]

private lemma erasePairCid_getSlot (cp : ActUnlinkSimPair C) (slot : ACT.PairSlot) :
    (erasePairCid cp).getSlot slot = eraseSlotCid (cp.getSlot slot) := by
  cases slot <;> rfl

private lemma actUnlinkZKJoint_sim_pairSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C) (hinv : ActUnlinkZKInv cfg b (sim, store))
    (pid : ℕ) (slot : ACT.PairSlot) (chal : C.Challenge) (debit : ℕ) :
    (actUnlinkZKJoint cfg b true (.pairSpend pid slot chal debit) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.pairSpend pid slot chal debit)
        (eraseCids (sim, store)) := by
  rcases hget : sim.pairs[pid]? with _ | cp
  · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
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
        simp only [eraseCids, List.getElem?_map, hget, Option.map_some, ActUnlinkSimPair.match_slot,
          erasePairCid_getSlot, hstat, hpos, hle0, hle1, and_self, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, PMF.map, pmf_norm, List.map_set]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          by cases slot <;> rfl)))
      · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
        simp only [eraseCids, List.getElem?_map, hget, Option.map_some,
          ActUnlinkSimPair.match_slot, erasePairCid_getSlot, hstat, hc, decide_false,
          Bool.not_false, ↓reduceIte, eval_zk_pure, pmf_norm]
    · dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
      simp only [eraseCids, List.getElem?_map, hget, Option.map_some, ActUnlinkSimPair.match_slot,
        erasePairCid_getSlot, hstat, eval_zk_pure, pmf_norm]

private lemma actUnlinkZKJoint_sim_pairFinalize [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (sim : ActUnlinkSimState C) (store : ActZKStore C)
    (pid : ℕ) (slot : ACT.PairSlot) (resp : ActSpendResponse C.Sig) :
    (actUnlinkZKJoint cfg b true (.pairFinalize pid slot resp) (sim, store)).map
        (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false (.pairFinalize pid slot resp)
        (eraseCids (sim, store)) := by
  dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, actUnlinkHideOracle, actUnlinkSimStep]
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

private lemma actUnlinkZKJoint_step_sim [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C × ActZKStore C)
    (hinv : ActUnlinkZKInv cfg b st) :
    (actUnlinkZKJoint cfg b true q st).map (fun (a, st') => (a, eraseCids st')) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx b false q (eraseCids st) := by
  rcases st with ⟨sim, store⟩
  cases q with
  | issueStart pk c₀ ctxIss =>
    exact actUnlinkZKJoint_sim_issueStart cfg dummyNfSec dummyCtx b sim store pk c₀ ctxIss
  | issueFinish iid resp =>
    exact actUnlinkZKJoint_sim_issueFinish cfg dummyNfSec dummyCtx b sim store iid resp
  | spend tid chal debit =>
    exact actUnlinkZKJoint_sim_spend cfg dummyNfSec dummyCtx b sim store hinv tid chal debit
  | finalizeSpend psid resp =>
    exact actUnlinkZKJoint_sim_finalizeSpend cfg dummyNfSec dummyCtx b sim store psid resp
  | pair tid0 tid1 =>
    exact actUnlinkZKJoint_sim_pair cfg dummyNfSec dummyCtx b sim store tid0 tid1
  | pairSpend pid slot chal debit =>
    exact actUnlinkZKJoint_sim_pairSpend cfg dummyNfSec dummyCtx b sim store hinv
      pid slot chal debit
  | pairFinalize pid slot resp =>
    exact actUnlinkZKJoint_sim_pairFinalize cfg dummyNfSec dummyCtx b sim store pid slot resp


/-! #### Experiment evaluation bridges and main theorem -/

private lemma eval_actUnlinkZKExperiment [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (A : ACT.UnlinkAdversary (actTypes C)) (useSim : Bool) :
    (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
        (actUnlinkZKDist cfg A) useSim).eval =
      (PMF.uniformOfFintype Bool).bind fun b =>
        ((ProbOracleComp.runWith (actUnlinkZKJoint cfg b useSim) A
            (⟨[], [], [], []⟩, [])).map Prod.fst).map (· == b) := by
  rw [← eval_unifFin_one_map_decide, PMF.bind_map]
  simp only [secretOpeningZKExperiment, actUnlinkZKDist, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_lift, StateT.run_pure, pmf_norm]
  refine congrArg _ (funext fun coin => ?_)
  rw [ProbOracleComp.runState_simulateState, ProbComp.eval_map, ProbOracleComp.eval_runState]
  simp only [PMF.map, pmf_norm]
  refine congrArg₂ PMF.bind
    (congrArg (fun f => ProbOracleComp.runWith f A _) ?_) (funext fun x => ?_)
  · funext q st
    dsimp only [actUnlinkZKJoint, actUnlinkZKHandler, StateT.run]
    simp only [PMF.map, Function.comp_def]
    congr 4
  · cases x.1 <;> cases decide (coin.val = 1) <;> rfl


/-- **Concrete malicious-Moderator unlinkability & balance-hiding reduction lemma for
`commitProveACT`:** bounds the distinguishing advantage on the unmodified `ACT.unlinkExperiment`
(covering multi-round spends, stalled/NoUpdate slots, initial-vs-change unlinkability, and
balance-hiding) by `2 * Adv^{SO-ZK} + 2 * Q * Adv^{hide}`. Query-bounded concrete reduction lemma
(no PPT runtime certificate; `#7068`). Requires NO `sig.Correct` or `spendSys.Complete`. -/
theorem commitProveACT_unlinkExperiment_advantage_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.UnlinkAdversary (actTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Experiment.advantage
        (ACT.unlinkExperiment (commitProveACT cfg) A false)
        (ACT.unlinkExperiment (commitProveACT cfg) A true) ≤
      2 * secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
            (actUnlinkZKDist cfg A) +
      2 * (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfg dummyNfSec dummyCtx Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfg dummyNfSec dummyCtx Q A) true) := by
  have hinitInv (b : Bool) : ActUnlinkZKInv cfg b (⟨[], [], [], []⟩, []) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hH0 : (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
      (actUnlinkZKDist cfg A) false).eval =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ACT.unlinkExperiment (commitProveACT cfg) A b).eval.map (· == b) := by
    rw [eval_actUnlinkZKExperiment]
    refine congrArg _ (funext fun b => ?_)
    have hsim := ProbOracleComp.runWith_map_fst_of_invariant
      (actUnlinkZKJoint cfg b false)
      (fun q s => (ACT.unlinkOracle (commitProveACT cfg) b q s).eval)
      toRealState (ActUnlinkZKInv cfg b) (actUnlinkZKInv_step cfg b false)
      (actUnlinkZKJoint_step_real cfg b) A (⟨[], [], [], []⟩, []) (hinitInv b)
    simpa only [ACT.unlinkExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState,
      toRealState, List.map_nil, List.filterMap_nil] using congrArg (·.map (· == b)) hsim
  have hH1 : (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
      (actUnlinkZKDist cfg A) true).eval =
      (multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A) false).eval := by
    rw [eval_actUnlinkZKExperiment, eval_actUnlinkMultiCommit]
    refine congrArg _ (funext fun b => ?_)
    simpa only [eraseCids, List.map_nil] using congrArg (·.map (· == b))
      (ProbOracleComp.runWith_map_fst_of_invariant
        (actUnlinkZKJoint cfg b true) (actUnlinkHideOracle cfg dummyNfSec dummyCtx b false)
        eraseCids (ActUnlinkZKInv cfg b) (actUnlinkZKInv_step cfg b true)
        (actUnlinkZKJoint_step_sim cfg dummyNfSec dummyCtx b) A (⟨[], [], [], []⟩, [])
        (hinitInv b))
  have hmulti := adaptiveMultiCommit_hiding_eq cfg.mint.com.toCommitmentScheme
    ⟨dummyNfSec, dummyCtx, 0⟩ (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A)
    (fun _ _ => actUnlinkHideProg_queryBound cfg dummyNfSec dummyCtx A hQ)
  calc Experiment.advantage (ACT.unlinkExperiment (commitProveACT cfg) A false)
        (ACT.unlinkExperiment (commitProveACT cfg) A true)
      = 2 * Game.guessingAdvantage ((PMF.uniformOfFintype Bool).bind fun b =>
          (ACT.unlinkExperiment (commitProveACT cfg) A b).eval.map (· == b)) :=
        Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq fun b =>
          (ACT.unlinkExperiment (commitProveACT cfg) A b).eval
    _ = 2 * Game.advantage
          (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
            (actUnlinkZKDist cfg A) false).eval
          (multiCommitExperiment cfg.mint.com.toCommitmentScheme
            (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A) true).eval := by
        rw [Game.guessingAdvantage, hH0, eval_actUnlinkMultiCommit_dummy]
    _ ≤ 2 * (secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
            (actUnlinkZKDist cfg A) +
          Experiment.advantage
            (multiCommitExperiment cfg.mint.com.toCommitmentScheme
              (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A) false)
            (multiCommitExperiment cfg.mint.com.toCommitmentScheme
              (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A) true)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [secretOpeningZKAdvantage, Experiment.advantage, Experiment.advantage, ← hH1]
        exact Game.advantage_triangle _ _ _
    _ = _ := by
        rw [hmulti, mul_add, ← mul_assoc]
        rfl

end Unlinkability

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Unit, Challenge := Unit, NfSecret := Unit,
        Nullifier := Unit, Com := ℕ, Opening := Unit, Target := Unit, Sig := Unit,
        IssueProof := Unit, SpendProof := Unit }
    let mkCfg (comEval : ActComMsg Unit Unit → Unit → ℕ) : ActConfig C :=
      { maxCredit := 10
        proofFreeIssue := false
        nfSecretGen := pure ()
        deriveNf := id
        mint :=
          { com := ⟨pure (), comEval⟩
            tag := fun _ _ => ()
            sig := ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            issueProof :=
              { rel := ActIssueRel 10 false ⟨pure (), comEval⟩
                prove := fun _ _ => pure ()
                verify := fun _ _ => true
                simProve := fun _ => pure () } }
        spendSys :=
          { rel := ActSpendRel 10 false id ⟨pure (), comEval⟩ (fun _ _ => ())
              ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            prove := fun _ _ => pure ()
            verify := fun _ _ => false
            simProve := fun _ => pure () }
        issueRel_iff := fun _ _ => Iff.rfl
        spendRel_iff := fun _ _ => Iff.rfl }
    let cfgHide := mkCfg (fun _ _ => 0)
    let A₀ : ACT.UnlinkAdversary (actTypes C) := pure false
    let A₆ : ACT.UnlinkAdversary (actTypes C) := do
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C)) (.issueStart () 2 ())
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C))
        (.issueFinish 0 ⟨2, ()⟩)
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C)) (.issueStart () 3 ())
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C))
        (.issueFinish 1 ⟨3, ()⟩)
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C)) (.pair 0 1)
      let r ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C))
        (.pairSpend 0 .left () 1)
      pure (match r with | some req => decide (req.cNext = 1) | none => false)
    (actUnlinkZKDist cfgHide A₀).IsQueryBounded (2 * 0) ∧
    (actUnlinkHideProg cfgHide () () A₀).IsQueryBounded 0 ∧
    (actUnlinkZKDist cfgHide A₆).IsQueryBounded (2 * 6) ∧
    (actUnlinkHideProg cfgHide () () A₆).IsQueryBounded 6 ∧
    ¬ cfgHide.spendSys.Complete ∧
    Experiment.advantage
        (ACT.unlinkExperiment (commitProveACT cfgHide) A₆ false)
        (ACT.unlinkExperiment (commitProveACT cfgHide) A₆ true) ≤
      2 * secretOpeningZKAdvantage cfgHide.mint.com (actCombinedSys cfgHide) actMkWit
          (actUnlinkZKDist cfgHide A₆) +
      2 * 6 * Experiment.advantage
        (cfgHide.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfgHide () () 6 A₆) false)
        (cfgHide.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfgHide () () 6 A₆) true) ∧
    2 * secretOpeningZKAdvantage cfgHide.mint.com (actCombinedSys cfgHide) actMkWit
        (actUnlinkZKDist cfgHide A₆) +
      2 * 6 * Experiment.advantage
        (cfgHide.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfgHide () () 6 A₆) false)
        (cfgHide.mint.com.toCommitmentScheme.hidingExperiment
          (actUnlinkHideDist cfgHide () () 6 A₆) true) < 1 := by
  intro C mkCfg cfgHide A₀ A₆
  have hQ₀ : A₀.IsQueryBounded 0 := .pure false 0
  have hQ₆ : A₆.IsQueryBounded 6 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun _ => .pure _ 0
  have hNotComp : ¬ cfgHide.spendSys.Complete := by
    intro hcomp
    let stmt : ActSpendStmt Unit Unit Unit Unit ℕ := ⟨(), (), (), (), 1, 0⟩
    let wit : ActSpendWit Unit Unit ℕ Unit := ⟨(), 2, (), 0, false, 0, (), (), 1, ()⟩
    have hrel : cfgHide.spendSys.rel stmt wit :=
      ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hv := hcomp stmt wit hrel () (by simp only [cfgHide, mkCfg, pmf_norm,
      PMF.mem_support_pure_iff])
    exact Bool.noConfusion hv
  have hzk : secretOpeningZKAdvantage cfgHide.mint.com (actCombinedSys cfgHide) actMkWit
      (actUnlinkZKDist cfgHide A₆) = 0 :=
    secretOpeningZKAdvantage_eq_zero_of_eval_eq cfgHide.mint.com (actCombinedSys cfgHide) actMkWit
      (fun s w _ => by cases s <;> cases w <;> rfl) _
  have hhide : Experiment.advantage
      (cfgHide.mint.com.toCommitmentScheme.hidingExperiment
        (actUnlinkHideDist cfgHide () () 6 A₆) false)
      (cfgHide.mint.com.toCommitmentScheme.hidingExperiment
        (actUnlinkHideDist cfgHide () () 6 A₆) true) = 0 := by
    rw [Experiment.advantage, Commitment.Scheme.eval_hidingExperiment,
      Commitment.Scheme.eval_hidingExperiment]
    have hperf : cfgHide.mint.com.toCommitmentScheme.PerfectlyHidingAt () := fun _ _ => rfl
    simp only [Game.withSetup,
      Commitment.Scheme.eval_lrExperiment_eq_of_perfectlyHidingAt hperf _ false true,
      Game.advantage_self]
  refine ⟨actUnlinkZKDist_queryBound cfgHide A₀ hQ₀,
    actUnlinkHideProg_queryBound cfgHide () () A₀ hQ₀,
    actUnlinkZKDist_queryBound cfgHide A₆ hQ₆,
    actUnlinkHideProg_queryBound cfgHide () () A₆ hQ₆,
    hNotComp,
    commitProveACT_unlinkExperiment_advantage_le cfgHide () () A₆ hQ₆, ?_⟩
  rw [hzk, hhide]
  simp only [mul_zero, add_zero]
  exact zero_lt_one

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Unit, Challenge := Unit, NfSecret := Unit,
        Nullifier := Unit, Com := ℕ, Opening := Unit, Target := Unit, Sig := Unit,
        IssueProof := Unit, SpendProof := Unit }
    let cfgLeaky : ActConfig C :=
      { maxCredit := 10
        proofFreeIssue := false
        nfSecretGen := pure ()
        deriveNf := id
        mint :=
          { com := ⟨pure (), fun m _ => m.credit⟩
            tag := fun _ _ => ()
            sig := ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            issueProof :=
              { rel := ActIssueRel 10 false ⟨pure (), fun m _ => m.credit⟩
                prove := fun _ _ => pure ()
                verify := fun _ _ => true
                simProve := fun _ => pure () } }
        spendSys :=
          { rel := ActSpendRel 10 false id ⟨pure (), fun m _ => m.credit⟩ (fun _ _ => ())
              ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            prove := fun _ _ => pure ()
            verify := fun _ _ => false
            simProve := fun _ => pure () }
        issueRel_iff := fun _ _ => Iff.rfl
        spendRel_iff := fun _ _ => Iff.rfl }
    let A₆ : ACT.UnlinkAdversary (actTypes C) := do
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C)) (.issueStart () 2 ())
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C))
        (.issueFinish 0 ⟨2, ()⟩)
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C)) (.issueStart () 3 ())
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C))
        (.issueFinish 1 ⟨3, ()⟩)
      let _ ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C)) (.pair 0 1)
      let r ← ProbOracleComp.query (spec := ACT.unlinkReply (actTypes C))
        (.pairSpend 0 .left () 1)
      pure (match r with | some req => decide (req.cNext = 1) | none => false)
    Experiment.advantage
      (ACT.unlinkExperiment (commitProveACT cfgLeaky) A₆ false)
      (ACT.unlinkExperiment (commitProveACT cfgLeaky) A₆ true) = 1 := by
  intro C cfgLeaky A₆
  have heval (b : Bool) :
      ProbComp.eval (ACT.unlinkExperiment (commitProveACT cfgLeaky) A₆ b) = PMF.pure (!b) := by
    cases b <;>
      simp only [ACT.unlinkExperiment, A₆, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_lift, StateT.run_pure, ACT.unlinkOracle,
        commitProveACT, actValidInitCredit, cfgLeaky, pure_bind, pmf_norm, Bool.false_eq_true,
        ↓reduceIte, List.nil_append, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, List.length_nil,
        List.length_cons, Nat.zero_add, Nat.add_zero, Nat.zero_le, Nat.reduceSub,
        Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceEqDiff, and_self, true_and, eq_self,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_or, ACT.ChallengePair.getSlot, ACT.ChallengePair.setSlot,
        show decide (2 = 1) = false by decide]
  rw [Experiment.advantage, heval false, heval true]
  apply NNReal.eq
  simp only [Game.advantage, Game.succProbability, Bool.not_false, Bool.not_true,
    PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, ENNReal.toNNReal_one, ENNReal.toNNReal_zero,
    coe_nnDist, NNReal.dist_eq, NNReal.coe_one, NNReal.coe_zero, sub_zero, abs_one]

end Cslib.Crypto.AnonymousToken.MintPresent
