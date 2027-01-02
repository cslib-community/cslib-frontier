/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.KP800Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.SoundnessBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `VOLE-ACT` Challenge-Binding Decomposition and `ctx_cred` Tag-Only vs Com-Only Asymmetry

This module formalizes an intermediate adaptive `ACT-ChalBind` bad-event decomposition step for
the `vole-mole-rs` (`653e0e88`) squeezed-nullifier `VOLE-ACT` scheme `voleAct653Scheme`, together
with two sharp design-necessity separations for `src/act/{issue,spend}.rs`:

1. **Intermediate `ACT-ChalBind` bad-event decomposition
   (`voleAct653_chalBind_of_noBadEvents`, `voleAct653NfCollision_implies_kp800Collision`,
   `voleAct653ChalBindTraceOracle_preserves_inv`, `runVoleAct653ChalBindTrace_inv`,
   `runVoleAct653ChalBindTrace_project`, `voleAct653_chalBindExperiment_succProbability_le`):**
   An instrumented trace oracle `voleAct653ChalBindTraceOracle` wraps
   `ACT.chalBindOracle (voleAct653Scheme π sig spendSys)` identically while logging honest client
   `(t, r)` openings and simulated spend statements `qSim`. Because `ACT.chalBindAccept` requires
   `(nf, ctx_cred, chal, debit) ∉ st.logged`, any accepting output automatically targets a fresh
   spend statement `stmt* ∉ qSim` (showing **weak** simulation extractability
   `VoleVitH.WeakSimExtWin` suffices). On any trace without `WeakSimExtWin`, the extracted valid
   spend witness (satisfying `VoleAct653SpendRel`, hence `wit.t ≤ u64Max`) must match an honest
   nullifier `voleAct653Nf π t_h r_h` (with `t_h ≤ u64Max`), forcing either **honest opening
   recovery** (`VoleAct653HonestOpeningRecovery`) or a genuine **`24`-byte `KP800` nullifier
   collision** (`VoleAct653NfCollision`, bridged to `voleAct653ComValidSet` by
   `voleAct653NfCollision_implies_kp800Collision`). This is an intermediate bad-event decomposition
   step for fixed `π` and caller-supplied `ext`; full FAEST v3 VitH simulation extractability,
   honest-opening hiding under adaptive presentations, and `IdealPerm` wiring remain open under
   `#24661`.
2. **Sharp raw-`nf` separation (`rawNf_chalBind_eq_one`):**
   On `VoleAct.Scheme`'s raw-`nf` proof-free scheme `voleActScheme` (`deriveNf = id`), an explicit
   `3`-query adversary `rawNfChalBindAdv` (`clientIssue`, `clientSpend`, `issue`) copies an honest
   client's revealed `nf` into a colluding commitment `Com(nf, ctx, 0, 0)` and wins
   `ACT.chalBindExperiment` under any `chal₂ ≠ chal₁` with probability `1`.
3. **Sharp `ctx_cred` `Tag`-only vs `Com`-only asymmetry:**
   * `ablation_ctxComOnly_cons_eq_one`: moving `ctx_cred` out of `Tag` and into `Com`/`nf` ONLY
     (even keeping squeezed `nf`, `is_init`, `is_init → t = 0`, and exact `65`-bit balance checks)
     breaks per-context `ACT.consExperiment` with probability `1` in `2` queries for any
     `ctx₁ ≠ ctx₂`, because proof-free issuance never inspects what `ctx_cred` is hidden in `c`.
   * `voleAct653_tagOnly_ctxIndependence`, `voleAct653_tagOnly_finalizeIssue_rejects_wrongCtx`, and
     `voleAct653_tagOnly_finalizeSpend_rejects_wrongCtx`: in `vole-mole-rs` (`653e0e88`), `Com` and
     `nf` are independent of `ctx_cred` (requiring `(ctx_cred, nf)`-scoped replay tracking), while
     `Tag` separates distinct contexts injectively and both finalizers reject mismatched `ctx_cred`.

## Main definitions

* `VoleAct653ChalBindTrace`, `updateChalBindTrace`, `voleAct653ChalBindTraceOracle`,
  `runVoleAct653ChalBindTrace`, `VoleAct653ChalBindTraceInv`: instrumented `ACT-ChalBind` trace
  state, oracle, distribution, and invariant for `voleAct653Scheme`.
* `VoleAct653HonestOpeningRecovery`, `VoleAct653NfCollision`: concrete bad events for
  `ACT-ChalBind` (requiring `VoleAct653SpendRel` and `u64`-bounded balances).
* `rawNfChalBindAdv`: `3`-query `ACT-ChalBind` adversary against raw-`nf` `voleActScheme`.
* `voleAct653ComWithCtx`, `voleAct653NfWithCtx`, `voleAct653TagNoCtx`,
  `voleAct653SchemeCtxComOnly`, `ctxComOnlyAblationAdv`: `ctx_cred` `Com`-only ablation.

## Main results

* `voleAct653NfCollision_implies_kp800Collision`, `voleAct653_chalBind_of_noBadEvents`,
  `voleAct653ChalBindTraceOracle_preserves_inv`, `runVoleAct653ChalBindTrace_inv`,
  `runVoleAct653ChalBindTrace_project`, `voleAct653_chalBindExperiment_succProbability_le`:
  collision-bridge soundness, deterministic core, trace coupling/invariants, and intermediate
  adaptive `ACT-ChalBind` bad-event decomposition.
* `rawNfChalBindAdv_queryBound`, `rawNf_chalBind_eq_one`: `3`-query probability-`1` break of
  `ACT-ChalBind` on raw-`nf` proof-free `voleActScheme`.
* `ctxComOnlyAblationAdv_queryBound`, `ablation_ctxComOnly_cons_eq_one`: `2`-query probability-`1`
  break of per-context `ACT-CONS` when `ctx_cred` is placed in `Com` only instead of `Tag`.
* `voleAct653_tagOnly_ctxIndependence`, `voleAct653_tagOnly_finalizeIssue_rejects_wrongCtx`,
  `voleAct653_tagOnly_finalizeSpend_rejects_wrongCtx`: exact `Tag`-only `ctx_cred` behavior of
  `voleAct653Scheme`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.VoleVitH

/-! ### 1. Instrumented `ACT-ChalBind` trace and intermediate bad-event decomposition -/

/-- Instrumented `ACT-ChalBind` challenger state wrapping `ACT.ChalBindState` with ghost logs of
honest `(t, r)` openings and simulated spend statements `qSim`. -/
structure VoleAct653ChalBindTrace (PK SK Sig SpendProof : Type) where
  /-- Issuer public key (`kt.pk = kt.vk`). -/
  pk : PK
  /-- Underlying `ACT.ChalBindState` of `voleAct653Scheme`. -/
  st : ACT.ChalBindState (voleAct653Types PK SK Sig SpendProof)
  /-- All honest `(t, r)` openings created via `clientIssue` or `clientFinalize`. -/
  honestOpenings : List (ℕ × FixedBytes 24)
  /-- All spend statements whose proofs were emitted and logged by `clientSpend` (`qSim`). -/
  qSim : List (VoleAct653SpendStmt PK)

/-- Pure state-update post-processor for `voleAct653ChalBindTraceOracle`. -/
@[expose] def updateChalBindTrace {PK SK Sig SpendProof : Type}
    (q : ACT.ChalBindQuery (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof)
    (ans : ACT.chalBindReply (voleAct653Types PK SK Sig SpendProof) q)
    (st' : ACT.ChalBindState (voleAct653Types PK SK Sig SpendProof)) :
    VoleAct653ChalBindTrace PK SK Sig SpendProof :=
  match q, ans with
  | .clientIssue _ _, some reply =>
    match st'.tokens[reply.tid]? with
    | some (some ht) =>
      { tr with st := st', honestOpenings := (ht.token.t, ht.token.r) :: tr.honestOpenings }
    | _ => { tr with st := st' }
  | .clientFinalize _ _, some tid =>
    match st'.tokens[tid]? with
    | some (some ht) =>
      { tr with st := st', honestOpenings := (ht.token.t, ht.token.r) :: tr.honestOpenings }
    | _ => { tr with st := st' }
  | .clientSpend tid chal _, some (_, sreq) =>
    match tr.st.tokens[tid]? with
    | some (some ht) =>
      if st'.logged.length = tr.st.logged.length then { tr with st := st' }
      else
        let stmt : VoleAct653SpendStmt PK :=
          ⟨tr.pk, ht.ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩
        { tr with st := st', qSim := stmt :: tr.qSim }
    | _ => { tr with st := st' }
  | _, _ => { tr with st := st' }

/-- `updateChalBindTrace` always stores `st'` in the `.st` field without altering it. -/
@[simp, scoped grind =] theorem updateChalBindTrace_st {PK SK Sig SpendProof : Type}
    (q : ACT.ChalBindQuery (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof)
    (ans : ACT.chalBindReply (voleAct653Types PK SK Sig SpendProof) q)
    (st' : ACT.ChalBindState (voleAct653Types PK SK Sig SpendProof)) :
    (updateChalBindTrace q tr ans st').st = st' := by
  cases q with
  | clientIssue _ _ =>
    cases ans with
    | none => rfl
    | some _ =>
      dsimp only [updateChalBindTrace]
      split <;> rfl
  | clientSpend _ _ _ =>
    cases ans with
    | none => rfl
    | some _ =>
      dsimp only [updateChalBindTrace]
      split
      · split <;> rfl
      · rfl
  | clientFinalize _ _ =>
    cases ans with
    | none => rfl
    | some _ =>
      dsimp only [updateChalBindTrace]
      split <;> rfl
  | issue _ _ _ | spend _ _ _ | refund _ _ => rfl

/-- Instrumented `ACT-ChalBind` oracle for `voleAct653Scheme`, wrapping `ACT.chalBindOracle`
identically while recording `honestOpenings` and `qSim`. -/
@[expose] noncomputable def voleAct653ChalBindTraceOracle {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (kt : ACT.KeyTriple PK PK SK)
    (q : ACT.ChalBindQuery (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof) :
    ProbComp (ACT.chalBindReply (voleAct653Types PK SK Sig SpendProof) q ×
      VoleAct653ChalBindTrace PK SK Sig SpendProof) := do
  let (ans, st') ← (ACT.chalBindOracle (voleAct653Scheme π sig spendSys) kt q).run tr.st
  return (ans, updateChalBindTrace q tr ans st')

/-- Output-and-trace distribution induced by running an adaptive `ACT-ChalBind` adversary `A`
against `voleAct653ChalBindTraceOracle`. -/
@[expose] noncomputable def runVoleAct653ChalBindTrace {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (voleAct653Types PK SK Sig SpendProof)) :
    PMF (ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof) ×
      VoleAct653ChalBindTrace PK SK Sig SpendProof) :=
  ProbComp.eval do
    let kt ← (voleAct653Scheme π sig spendSys).keyGen
    let (out, tr) ← ((A kt.pk (mode.exposedKey kt)).runState
      (voleAct653ChalBindTraceOracle π sig spendSys kt)).run
        ⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩
    return (out, tr)

/-- Target spend statement `(pk, ctxIss, chal, nf, debit, cNext)` induced by a `ChalBindOutput`. -/
@[expose] def VoleAct653ChalBindTrace.targetStmt {PK SK Sig SpendProof : Type}
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof)
    (out : ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof)) :
    VoleAct653SpendStmt PK :=
  ⟨tr.pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩

/-- Honest opening recovery event: the extractor recovers a valid spend witness (satisfying
`VoleAct653SpendRel`) whose `(t, r)` opening belongs to an honest client token
(`(wit.t, wit.r) ∈ tr.honestOpenings`). -/
@[expose] def VoleAct653HonestOpeningRecovery {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (out : ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof) : Prop :=
  ∃ wit,
    ext (tr.targetStmt out) out.req.proof = some wit ∧
    VoleAct653SpendRel π sig (tr.targetStmt out) wit ∧
    (wit.t, wit.r) ∈ tr.honestOpenings

/-- `24`-byte `KP800` nullifier collision event: an extracted valid spend witness (satisfying
`VoleAct653SpendRel`, hence `wit.t ≤ u64Max`) carries an opening `(wit.t, wit.r)` distinct from an
honest client's `u64`-bounded `(t_h, r_h)` (`p.1 ≤ u64Max`), yet collides under `voleAct653Nf π`
(bridged to `voleAct653ComValidSet` by `voleAct653NfCollision_implies_kp800Collision`). -/
@[expose] def VoleAct653NfCollision {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (out : ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof) : Prop :=
  ∃ wit p,
    ext (tr.targetStmt out) out.req.proof = some wit ∧
    VoleAct653SpendRel π sig (tr.targetStmt out) wit ∧
    p ∈ tr.honestOpenings ∧
    p.1 ≤ u64Max ∧
    (wit.t, wit.r) ≠ p ∧
    voleAct653Nf π wit.t wit.r = voleAct653Nf π p.1 p.2

/-- Collision-bridge soundness for `VoleAct653NfCollision`: any trace triggering
`VoleAct653NfCollision` witnesses two distinct valid `100`-byte `KP800` commitment states in
`voleAct653ComValidSet` (`|Valid| = 2^256`) colliding on their squeezed `24`-byte nullifier
`bytes 32..56` (ruling out mod-`2^64` wraparound false positives and matching
`voleAct653Nf_idealPerm_collision_le`). -/
theorem voleAct653NfCollision_implies_kp800Collision {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {out : ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof)}
    {tr : VoleAct653ChalBindTrace PK SK Sig SpendProof}
    (h : VoleAct653NfCollision π sig ext out tr) :
    ∃ s₁ ∈ voleAct653ComValidSet, ∃ s₂ ∈ voleAct653ComValidSet,
      s₁ ≠ s₂ ∧ (voleAct653NfSplitEquiv (π s₁)).1 = (voleAct653NfSplitEquiv (π s₂)).1 := by
  obtain ⟨wit, ⟨th, rh⟩, _, hRel, _, hthLe, hne, hnfEq⟩ := h
  refine ⟨voleAct653ComState ⟨natToFixedBytesLE 8 wit.t, wit.r⟩,
    mem_voleAct653ComValidSet.mpr ⟨_, rfl⟩,
    voleAct653ComState ⟨natToFixedBytesLE 8 th, rh⟩,
    mem_voleAct653ComValidSet.mpr ⟨_, rfl⟩, ?_, hnfEq⟩
  intro hst
  obtain ⟨htb, hr⟩ := VoleAct653ComInput.mk.inj (voleAct653ComState_injective hst)
  have ht := natToFixedBytesLE_injOn 8 (Nat.lt_of_le_of_lt hRel.t_le u64Max_lt_pow64)
    (Nat.lt_of_le_of_lt hthLe u64Max_lt_pow64) htb
  exact hne (Prod.ext ht hr)

/-- Invariant maintained across every step of `voleAct653ChalBindTraceOracle`, tracking honest
client token openings, `u64` bounds on committed balances, nullifier-to-opening alignment, and
membership of simulated spend statements `qSim` in `st.logged`. -/
structure VoleAct653ChalBindTraceInv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof) : Prop where
  /-- Every live honest token's `(t, r)` opening is logged in `tr.honestOpenings`. -/
  tokOpen : ∀ ht, some ht ∈ tr.st.tokens → (ht.token.t, ht.token.r) ∈ tr.honestOpenings
  /-- Every pending honest spend has `tNext ≤ u64Max`. -/
  pendBound : ∀ hps, some hps ∈ tr.st.pendingSpends → hps.pending.tNext ≤ u64Max
  /-- Every logged honest opening has `t ≤ u64Max`. -/
  openBound : ∀ p ∈ tr.honestOpenings, p.1 ≤ u64Max
  /-- Every honest nullifier derives from a logged honest opening via `voleAct653Nf π`. -/
  nfOpen : ∀ nf ∈ tr.st.honestNullifiers, ∃ p ∈ tr.honestOpenings, voleAct653Nf π p.1 p.2 = nf
  /-- Every simulated spend statement in `tr.qSim` appears in `tr.st.logged`. -/
  qSimLogged : ∀ stmt ∈ tr.qSim,
    (⟨stmt.nf, stmt.ctxCred, stmt.chal, stmt.debit⟩ :
      ACT.ChalBindEntry (voleAct653Types PK SK Sig SpendProof)) ∈ tr.st.logged

/-- Deterministic core of `VOLE-ACT` challenge binding: whenever the trace invariants hold and
neither weak simulation-extractability failure (against `tr.qSim`), nor honest opening recovery,
nor a `KP800` nullifier collision occurs, `ACT.chalBindAccept` returns `false`. -/
theorem voleAct653_chalBind_of_noBadEvents {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {out : ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof)}
    {tr : VoleAct653ChalBindTrace PK SK Sig SpendProof}
    (hNfOpen : ∀ nf ∈ tr.st.honestNullifiers, ∃ p ∈ tr.honestOpenings, voleAct653Nf π p.1 p.2 = nf)
    (hOpenBound : ∀ p ∈ tr.honestOpenings, p.1 ≤ u64Max)
    (hQSimLogged : ∀ stmt ∈ tr.qSim,
      ∃ e ∈ tr.st.logged,
        e.nf = stmt.nf ∧ e.ctxIss = stmt.ctxCred ∧ e.chal = stmt.chal ∧ e.spent = stmt.debit)
    (hNoSE : ¬ WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify ext tr.qSim
      [(tr.targetStmt out, out.req.proof)])
    (hNoRec : ¬ VoleAct653HonestOpeningRecovery π sig ext out tr)
    (hNoColl : ¬ VoleAct653NfCollision π sig ext out tr) :
    ACT.chalBindAccept (voleAct653Scheme π sig spendSys) tr.pk tr.st out = false := by
  by_contra hne
  have hacc : ACT.chalBindAccept (voleAct653Scheme π sig spendSys) tr.pk tr.st out = true := by
    cases h : ACT.chalBindAccept (voleAct653Scheme π sig spendSys) tr.pk tr.st out
    · exact absurd h hne
    · rfl
  dsimp only [ACT.chalBindAccept, voleAct653Scheme] at hacc
  split_ifs at hacc with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hwin : out.req.nf ∈ tr.st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ :
          ACT.ChalBindEntry (voleAct653Types PK SK Sig SpendProof)) ∉ tr.st.logged := by
      simpa using hacc
    have hfresh : tr.targetStmt out ∉ tr.qSim := fun hmem => by
      obtain ⟨⟨enf, ectx, echal, espent⟩, heMem, rfl, rfl, rfl, rfl⟩ := hQSimLogged _ hmem
      exact hwin.2 heMem
    have hex : ∃ wit, ext (tr.targetStmt out) out.req.proof = some wit ∧
        VoleAct653SpendRel π sig (tr.targetStmt out) wit := by
      by_contra hno
      exact hNoSE ⟨(tr.targetStmt out, out.req.proof), List.mem_singleton_self _,
        hcond.2, hfresh, hno⟩
    obtain ⟨wit, hExt, hRel⟩ := hex
    obtain ⟨p, hpMem, hpNf⟩ := hNfOpen out.req.nf hwin.1
    by_cases heq : (wit.t, wit.r) = p
    · exact hNoRec ⟨wit, hExt, hRel, heq ▸ hpMem⟩
    · exact hNoColl ⟨wit, p, hExt, hRel, hpMem, hOpenBound p hpMem, heq,
        hRel.nf_eq.trans hpNf.symm⟩

private lemma mem_set_none_imp {α : Type} {xs : List (Option α)} {idx : ℕ} {a : α}
    (h : some a ∈ xs.set idx none) : some a ∈ xs := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h
  rw [List.length_set] at hk
  by_cases hki : k = idx
  · subst hki
    rw [List.getElem_set_self hk] at heq
    cases heq
  · rw [List.getElem_set_ne (Ne.symm hki)] at heq
    exact List.mem_iff_getElem.mpr ⟨k, hk, heq⟩

private lemma inv_of_appendToken {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {tr : VoleAct653ChalBindTrace PK SK Sig SpendProof}
    (hinv : VoleAct653ChalBindTraceInv π tr)
    {ctx : FixedBytes 32} {tok : VoleAct653Token Sig} (htLe : tok.t ≤ u64Max)
    {ps : List (Option (ACT.HonestPendingSpend (voleAct653Types PK SK Sig SpendProof)))}
    (hps : ∀ h, some h ∈ ps → h.pending.tNext ≤ u64Max) :
    VoleAct653ChalBindTraceInv π
      { tr with
        st := { tr.st with tokens := tr.st.tokens ++ [some ⟨ctx, tok⟩], pendingSpends := ps }
        honestOpenings := (tok.t, tok.r) :: tr.honestOpenings } := by
  refine ⟨fun ht hht => ?_, hps, fun p hp => ?_, fun nf hnf => ?_, hinv.qSimLogged⟩
  · rcases List.mem_append.mp hht with h1 | h2
    · exact List.mem_cons_of_mem _ (hinv.tokOpen ht h1)
    · cases Option.some.inj (List.mem_singleton.mp h2)
      exact List.mem_cons_self
  · exact (List.mem_cons.mp hp).elim (· ▸ htLe) (hinv.openBound p)
  · obtain ⟨p, hp1, hp2⟩ := hinv.nfOpen nf hnf
    exact ⟨p, List.mem_cons_of_mem _ hp1, hp2⟩

/-- Every supported step of `voleAct653ChalBindTraceOracle` preserves `tr.pk = kt.pk` and
`VoleAct653ChalBindTraceInv π`. -/
theorem voleAct653ChalBindTraceOracle_preserves_inv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (kt : ACT.KeyTriple PK PK SK)
    (q : ACT.ChalBindQuery (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ChalBindTrace PK SK Sig SpendProof)
    (hpk : tr.pk = kt.pk) (hinv : VoleAct653ChalBindTraceInv π tr)
    (a : ACT.chalBindReply (voleAct653Types PK SK Sig SpendProof) q)
    (tr' : VoleAct653ChalBindTrace PK SK Sig SpendProof)
    (hmem : (a, tr') ∈
      (ProbComp.eval (voleAct653ChalBindTraceOracle π sig spendSys kt q tr)).support) :
    tr'.pk = kt.pk ∧ VoleAct653ChalBindTraceInv π tr' := by
  supp_cases hmem [voleAct653ChalBindTraceOracle] with ⟨⟨ans, st'⟩, hor, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  have hnoop {x : ACT.chalBindReply _ q}
      (h : (a, st') ∈ (ProbComp.eval (StateT.run (pure x) tr.st)).support)
      (hu : updateChalBindTrace q tr x tr.st = tr) :
      (updateChalBindTrace q tr a st').pk = kt.pk ∧
        VoleAct653ChalBindTraceInv π (updateChalBindTrace q tr a st') := by
    simp only [StateT.run_pure, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rw [h.1, h.2, hu]
    exact ⟨hpk, hinv⟩
  cases q <;> simp only [ACT.chalBindOracle, StateT.run_bind, StateT.run_get, pmf_norm] at hor
  · next req c₀ ctxIss =>
    split_ifs at hor <;> try exact hnoop hor rfl
    supp_cases hor [StateT.run_lift]
    exact ⟨hpk, hinv⟩
  · next req ctxIss chal =>
    cases hvs : (voleAct653Scheme π sig spendSys).verifySpend kt.vk req ctxIss chal <;>
      try exact hnoop (by simpa [hvs] using hor) rfl
    simp only [hvs, StateT.run_bind, StateT.run_get, pmf_norm] at hor
    split_ifs at hor <;>
      (supp_cases hor [StateT.run_bind, StateT.run_set, StateT.run_pure]
       exact ⟨hpk, ⟨hinv.tokOpen, hinv.pendBound, hinv.openBound, hinv.nfOpen, hinv.qSimLogged⟩⟩)
  · next rid amount =>
    rcases hget : tr.st.pendingRef[rid]? with _ | _ | refSt <;>
      try exact hnoop (by simpa [hget] using hor) rfl
    supp_cases hor [hget, StateT.run_bind, StateT.run_set, StateT.run_lift]
    exact ⟨hpk, ⟨hinv.tokOpen, hinv.pendBound, hinv.openBound, hinv.nfOpen, hinv.qSimLogged⟩⟩
  · next c₀ ctxIss =>
    split_ifs at hor <;> try exact hnoop hor rfl
    simp only [StateT.run_bind, StateT.run_lift, pmf_norm, PMF.mem_support_bind_iff] at hor
    rcases hor with ⟨_ | ⟨pend, ireq⟩, _, h1⟩ <;> try exact hnoop h1 rfl
    simp only [StateT.run_bind, StateT.run_lift, pmf_norm, PMF.mem_support_bind_iff] at h1
    rcases h1 with ⟨_ | iresp, _, h2⟩ <;> try exact hnoop h2 rfl
    cases hfin : (voleAct653Scheme π sig spendSys).finalizeIssue pend kt.pk c₀ ctxIss iresp <;>
      try exact hnoop (by simpa [hfin] using h2) rfl
    rename_i tok
    supp_cases h2 [hfin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure]
    have ht0 : tok.t = 0 := by
      dsimp only [voleAct653Scheme] at hfin
      split at hfin <;> grind
    simpa [updateChalBindTrace] using
      ⟨hpk, inv_of_appendToken hinv (ht0 ▸ Nat.zero_le _) hinv.pendBound⟩
  · next tid chal debit =>
    rcases hget : tr.st.tokens[tid]? with _ | _ | ht <;>
      try exact hnoop (by simpa [hget] using hor) rfl
    simp only [hget, StateT.run_bind, StateT.run_lift, pmf_norm, PMF.mem_support_bind_iff] at hor
    rcases hor with ⟨_ | ⟨psp, sreq⟩, hsr?, hpost⟩ <;> try exact hnoop hpost rfl
    have hsr_props : sreq.nf = voleAct653Nf π ht.token.t ht.token.r ∧ psp.tNext ≤ u64Max := by
      dsimp only [voleAct653Scheme] at hsr?
      split_ifs at hsr? with hbad
      · simp_all [pmf_norm]
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          not_or, not_not, Bool.not_eq_false] at hbad
        supp_cases hsr?
        exact ⟨rfl, by grind⟩
    have hpend_upd : ∀ hps, some hps ∈ tr.st.pendingSpends ++ [some ⟨ht.ctxIss, psp⟩] →
        hps.pending.tNext ≤ u64Max := fun hps hhps =>
      (List.mem_append.mp hhps).elim (hinv.pendBound hps)
        (fun h => Option.some.inj (List.mem_singleton.mp h) ▸ hsr_props.2)
    cases hver : (voleAct653Scheme π sig spendSys).verifySpend kt.vk sreq ht.ctxIss chal <;>
      supp_cases hpost [hver, StateT.run_bind, StateT.run_set, StateT.run_pure]
    · simp only [updateChalBindTrace, hget, ↓reduceIte]
      exact ⟨hpk, ⟨fun h hm => hinv.tokOpen h (mem_set_none_imp hm), hpend_upd,
        hinv.openBound, hinv.nfOpen, hinv.qSimLogged⟩⟩
    · rename_i vs
      have hvs_eq : vs.nf = sreq.nf ∧ vs.spent = sreq.debit := by
        dsimp only [voleAct653Scheme] at hver
        split at hver <;> grind
      simp only [updateChalBindTrace, hget, List.length_cons, Nat.succ_ne_self, ↓reduceIte]
      exact ⟨hpk, ⟨fun h hm => hinv.tokOpen h (mem_set_none_imp hm), hpend_upd, hinv.openBound,
        fun nf hnf => (List.mem_cons.mp hnf).elim
          (fun h => h.symm ▸ ⟨(ht.token.t, ht.token.r),
            hinv.tokOpen ht (List.mem_of_getElem? hget), (hvs_eq.1.trans hsr_props.1).symm⟩)
          (hinv.nfOpen nf),
        fun stmt hstmt => (List.mem_cons.mp hstmt).elim
          (fun h => by simp [h, ← hvs_eq.1, ← hvs_eq.2])
          (fun h => List.mem_cons_of_mem _ (hinv.qSimLogged stmt h))⟩⟩
  · next psid resp =>
    rcases hget : tr.st.pendingSpends[psid]? with _ | _ | hps <;>
      try exact hnoop (by simpa [hget] using hor) rfl
    cases hfin : (voleAct653Scheme π sig spendSys).finalizeSpend
        hps.pending kt.pk hps.ctxIss resp <;>
      try exact hnoop (by simpa [hget, hfin] using hor) rfl
    rename_i tok'
    supp_cases hor [hget, hfin, StateT.run_bind, StateT.run_set, StateT.run_pure]
    have htok_t : tok'.t = hps.pending.tNext := by
      dsimp only [voleAct653Scheme] at hfin
      split at hfin <;> grind
    simpa [updateChalBindTrace] using ⟨hpk, inv_of_appendToken hinv
      (htok_t ▸ hinv.pendBound hps (List.mem_of_getElem? hget))
      fun h hmem => hinv.pendBound h (mem_set_none_imp hmem)⟩

/-- Every `(out, tr)` in the support of `runVoleAct653ChalBindTrace` satisfies
`VoleAct653ChalBindTraceInv π tr`. -/
theorem runVoleAct653ChalBindTrace_inv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (voleAct653Types PK SK Sig SpendProof)) :
    ∀ p ∈ (runVoleAct653ChalBindTrace π sig spendSys mode A).support,
      VoleAct653ChalBindTraceInv π p.2 := by
  intro ⟨out, tr⟩ hmem
  supp_cases hmem [runVoleAct653ChalBindTrace, ProbOracleComp.eval_runState] with
    ⟨kt, _, ⟨out', tr'⟩, hrun, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  have hinit : kt.pk = kt.pk ∧ VoleAct653ChalBindTraceInv π
      (⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩ :
        VoleAct653ChalBindTrace PK SK Sig SpendProof) :=
    ⟨rfl, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  exact (ProbOracleComp.runWith_invariant
    (fun q st => ProbComp.eval (voleAct653ChalBindTraceOracle π sig spendSys kt q st))
    (fun st => st.pk = kt.pk ∧ VoleAct653ChalBindTraceInv π st)
    (fun q st hst a st' hstep =>
      voleAct653ChalBindTraceOracle_preserves_inv π sig spendSys kt q st hst.1 hst.2 a st' hstep)
    (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩
    hinit out tr hrun).2

/-- Exact coupling between `runVoleAct653ChalBindTrace` (projected via `ACT.chalBindAccept`) and
`ACT.chalBindExperiment (voleAct653Scheme π sig spendSys) mode A`. -/
theorem runVoleAct653ChalBindTrace_project {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (voleAct653Types PK SK Sig SpendProof)) :
    (runVoleAct653ChalBindTrace π sig spendSys mode A).map
        (fun p => ACT.chalBindAccept (voleAct653Scheme π sig spendSys) p.2.pk p.2.st p.1) =
      ProbComp.eval (ACT.chalBindExperiment (voleAct653Scheme π sig spendSys) mode A) := by
  simp only [runVoleAct653ChalBindTrace, ACT.chalBindExperiment, pmf_norm, PMF.map_bind,
    ProbOracleComp.eval_runState]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kt hkt => ?_
  have hvk : kt.vk = kt.pk := by
    supp_cases hkt [voleAct653Scheme] with ⟨_, _, rfl⟩
    rfl
  have hstep : ∀ q tr,
      (ProbComp.eval (voleAct653ChalBindTraceOracle π sig spendSys kt q tr)).map
          (fun p => (p.1, p.2.st)) =
        ProbComp.eval (ACT.chalBindOracle (voleAct653Scheme π sig spendSys) kt q tr.st) :=
    fun q tr => by
      simp only [voleAct653ChalBindTraceOracle, pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, updateChalBindTrace_st, Prod.mk.eta]
      rfl
  have hmap := ProbOracleComp.runWith_map_state
    (fun q tr => ProbComp.eval (voleAct653ChalBindTraceOracle π sig spendSys kt q tr))
    (fun q st => ProbComp.eval (ACT.chalBindOracle (voleAct653Scheme π sig spendSys) kt q st))
    (·.st) hstep (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩
  have hpk_const : ∀ p ∈ (ProbOracleComp.runWith
      (fun q tr => ProbComp.eval (voleAct653ChalBindTraceOracle π sig spendSys kt q tr))
      (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩).support,
      p.2.pk = kt.vk := fun p hp => by
    have hinit : kt.pk = kt.pk ∧ VoleAct653ChalBindTraceInv π
        (⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩ :
          VoleAct653ChalBindTrace PK SK Sig SpendProof) :=
      ⟨rfl, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
    exact (ProbOracleComp.runWith_invariant
      (fun q tr => ProbComp.eval (voleAct653ChalBindTraceOracle π sig spendSys kt q tr))
      (fun tr => tr.pk = kt.pk ∧ VoleAct653ChalBindTraceInv π tr)
      (fun q tr htr a tr' hstep =>
        voleAct653ChalBindTraceOracle_preserves_inv π sig spendSys kt q tr htr.1 htr.2 a tr' hstep)
      (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, ⟨[], [], [], [], [], []⟩, [], []⟩
      hinit p.1 p.2 hp).1.trans hvk.symm
  have hfin := congrArg (PMF.map fun p =>
    ACT.chalBindAccept (voleAct653Scheme π sig spendSys) kt.vk p.2 p.1) hmap
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hfin
  rw [← hfin]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by rw [hpk_const p hp]

/-- **Intermediate adaptive `ACT-ChalBind` bad-event decomposition step for `voleAct653Scheme`**:
for any fixed permutation `π`, caller-supplied extractor `ext`, and adaptive adversary `A` against
`ACT.chalBindExperiment (voleAct653Scheme π sig spendSys) mode`, its winning probability is bounded
by the sum of weak simulation-extractability failure (`WeakSimExtWin` against `tr.qSim`), honest
opening recovery (`VoleAct653HonestOpeningRecovery`), and `24`-byte `KP800` nullifier collision
(`VoleAct653NfCollision`) on `runVoleAct653ChalBindTrace`.

This is an intermediate bad-event decomposition step, not an end-to-end security reduction:
reducing these three trace bad events to FAEST v3 VitH simulation extractability, adaptive
honest-opening hiding, and `IdealPerm` nullifier-collision resistance remains open under `#24661`.
-/
theorem voleAct653_chalBindExperiment_succProbability_le {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (voleAct653Types PK SK Sig SpendProof)) :
    let μ := runVoleAct653ChalBindTrace π sig spendSys mode A
    (Experiment.succProbability
        (ACT.chalBindExperiment (voleAct653Scheme π sig spendSys) mode A) : ℝ) ≤
      (μ.toOuterMeasure {p | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify ext
          p.2.qSim [(p.2.targetStmt p.1, p.1.req.proof)]}).toReal +
      (μ.toOuterMeasure {p | VoleAct653HonestOpeningRecovery π sig ext p.1 p.2}).toReal +
      (μ.toOuterMeasure {p | VoleAct653NfCollision π sig ext p.1 p.2}).toReal := by
  intro μ
  set E1 : Set (ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof) ×
      VoleAct653ChalBindTrace PK SK Sig SpendProof) :=
    {p | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify ext
      p.2.qSim [(p.2.targetStmt p.1, p.1.req.proof)]}
  set E2 : Set (ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof) ×
      VoleAct653ChalBindTrace PK SK Sig SpendProof) :=
    {p | VoleAct653HonestOpeningRecovery π sig ext p.1 p.2}
  set E3 : Set (ACT.ChalBindOutput (voleAct653Types PK SK Sig SpendProof) ×
      VoleAct653ChalBindTrace PK SK Sig SpendProof) :=
    {p | VoleAct653NfCollision π sig ext p.1 p.2}
  have hsub : μ.toOuterMeasure
        {p | ACT.chalBindAccept (voleAct653Scheme π sig spendSys) p.2.pk p.2.st p.1 = true} ≤
      μ.toOuterMeasure (E1 ∪ E2 ∪ E3) := by
    refine μ.toOuterMeasure_mono fun p ⟨hacc, hmem⟩ => ?_
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hinv := runVoleAct653ChalBindTrace_inv π sig spendSys mode A p hmem
    have hfalse := voleAct653_chalBind_of_noBadEvents
      hinv.nfOpen hinv.openBound
      (fun stmt hstmt => ⟨_, hinv.qSimLogged stmt hstmt, rfl, rfl, rfl, rfl⟩)
      hnot.1.1 hnot.1.2 hnot.2
    change ACT.chalBindAccept (voleAct653Scheme π sig spendSys) p.2.pk p.2.st p.1 = true at hacc
    rw [hfalse] at hacc
    cases hacc
  have hunion : μ.toOuterMeasure (E1 ∪ E2 ∪ E3) ≤
      μ.toOuterMeasure E1 + μ.toOuterMeasure E2 + μ.toOuterMeasure E3 :=
    (MeasureTheory.measure_union_le _ _).trans
      (add_le_add_left (MeasureTheory.measure_union_le _ _) _)
  have hprob : (Experiment.succProbability
        (ACT.chalBindExperiment (voleAct653Scheme π sig spendSys) mode A) : ℝ) =
      (μ.toOuterMeasure
        {p | ACT.chalBindAccept (voleAct653Scheme π sig spendSys)
          p.2.pk p.2.st p.1 = true}).toReal := by
    rw [Experiment.succProbability, Game.succProbability,
      ← runVoleAct653ChalBindTrace_project π sig spendSys mode A,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hprob]
  have hle := hsub.trans hunion
  ennreal_to_real at hle
  exact hle

/-! ### 2. Sharp separation: raw-`nf` proof-free `voleActScheme` breaks `ACT-ChalBind` w.p. `1` -/

/-- Three-query `ACT-ChalBind` adversary against raw-`nf` proof-free `voleActScheme`
(`VoleAct.Scheme`, where `deriveNf = id`): issues `1` honest token, spends it under `chal₁`
to learn `nf`, issues a colluding commitment `Com(nf, ctx, 0, 0)` with the same `nf`, and outputs
an accepting spend proof under `chal₂ ≠ chal₁`. -/
@[expose] def rawNfChalBindAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (ctx : FixedBytes 16) (chal₁ chal₂ : FixedBytes 32) (fallbackProof : SpendProof) :
    ACT.ChalBindAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  fun pk _vk? => do
    let ci? ← ProbOracleComp.query
      (ACT.ChalBindQuery.clientIssue (T := actTypes (voleActCarriers PK SK Sig SpendProof)) 1 ctx)
    match ci? with
    | none => return ⟨⟨0, 1, 0, fallbackProof⟩, ctx, chal₂⟩
    | some ci =>
      let cs? ← ProbOracleComp.query
        (ACT.ChalBindQuery.clientSpend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ci.tid chal₁ 1)
      match cs? with
      | none => return ⟨⟨0, 1, 0, fallbackProof⟩, ctx, chal₂⟩
      | some (_, sreq) =>
        let nf := sreq.nf
        let c := kp800ActCom π ⟨nf, ctx, 0⟩ 0
        let resp? ← ProbOracleComp.query
          (ACT.ChalBindQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof))
            ⟨c, ()⟩ 1 ctx)
        match resp? with
        | none => return ⟨⟨nf, 1, c, fallbackProof⟩, ctx, chal₂⟩
        | some resp =>
          let stmt : VoleActSpendStmt PK := ⟨pk, ctx, chal₂, nf, 1, c⟩
          let wit : VoleActSpendWit Sig := ⟨nf, 0, 0, 1, true, c, resp.sig, nf, 0, 0⟩
          let pf ← ProbOracleComp.sample (prove stmt wit)
          return ⟨⟨nf, 1, c, pf⟩, ctx, chal₂⟩

/-- `rawNfChalBindAdv` makes at most `3` oracle queries (`clientIssue`, `clientSpend`, `issue`). -/
theorem rawNfChalBindAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (ctx : FixedBytes 16) (chal₁ chal₂ : FixedBytes 32) (fallbackProof : SpendProof)
    (pk : PK) (vk? : Option PK) :
    (rawNfChalBindAdv (SK := SK) π prove ctx chal₁ chal₂ fallbackProof
      pk vk?).IsQueryBounded 3 := by
  dsimp only [rawNfChalBindAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun ci? => ?_
  cases ci? with
  | none => exact .pure _ 2
  | some _ =>
    refine ProbOracleComp.isCostBounded_query_bind fun cs? => ?_
    cases cs? with
    | none => exact .pure _ 1
    | some _ =>
      refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
      cases resp? with
      | none => exact .pure _ 0
      | some _ => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- **Sharp raw-`nf` separation**: on `VoleAct.Scheme`'s proof-free raw-`nf` scheme `voleActScheme`
(`deriveNf = id`), `rawNfChalBindAdv` wins `ACT.chalBindExperiment` with probability `1` for any
`chal₁ ≠ chal₂` using `3` oracle queries (`rawNfChalBindAdv_queryBound`). This formally motivates
`vole-mole-rs`'s squeezed `(c, nf) := KP800(COM_DST || t || r)` construction. -/
theorem rawNf_chalBind_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit)
    (mode : ACT.VerifiabilityMode)
    (ctx : FixedBytes 16) {chal₁ chal₂ : FixedBytes 32} (hChal : chal₁ ≠ chal₂)
    (fallbackProof : SpendProof) :
    Experiment.succProbability
      (ACT.chalBindExperiment (voleActScheme π sig spendSys hRel) mode
        (rawNfChalBindAdv π spendSys.prove ctx chal₁ chal₂ fallbackProof)) = 1 := by
  let S := voleActScheme π sig spendSys hRel
  have hC : S.Correct := voleActScheme_correct π sig hSig spendSys hSpend hRel
  have h1le : 1 ≤ u64Max := by decide
  have heval :
      (ACT.chalBindExperiment S mode
        (rawNfChalBindAdv π spendSys.prove ctx chal₁ chal₂ fallbackProof)).eval =
      PMF.pure true := by
    simp only [ACT.chalBindExperiment, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hkp : (kt.pk, kt.sk) ∈ (ProbComp.eval sig.keyGen).support ∧ kt.vk = kt.pk := by
      supp_cases hkt [S, voleActScheme, commitProveACT] with ⟨kp, hkp, rfl⟩
      exact ⟨hkp, rfl⟩
    dsimp only [rawNfChalBindAdv]
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      ACT.chalBindOracle, StateT.run_lift, show S.maxCredit = u64Max from rfl,
      Nat.zero_lt_one, h1le, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ir? hir? => ?_
    obtain ⟨pend, ireq, rfl⟩ := hC.issueReq_isSome Nat.zero_lt_one h1le hir?
    simp only [StateT.run_bind, StateT.run_lift, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun resp? hresp? => ?_
    obtain ⟨iresp, rfl⟩ := hC.issueResp_isSome hkt Nat.zero_lt_one h1le hir? hresp?
    obtain ⟨tok, hfin, _⟩ := hC.finalizeIssue_eq hkt Nat.zero_lt_one h1le hir? hresp?
    have hreach : S.ReachableToken kt ctx 1 tok :=
      .of_issue hkt Nat.zero_lt_one h1le hir? hresp? hfin
    have hfit : S.DebitFits 1 1 := ⟨le_rfl, h1le, Nat.zero_le _⟩
    simp only [hfin, List.length_nil, List.nil_append, List.getElem?_cons_zero,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      ACT.chalBindOracle, StateT.run_get, StateT.run_set, StateT.run_lift, StateT.run_pure,
      pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun sr? hsr? => ?_
    obtain ⟨psp, sreq, rfl⟩ := hC.spendReq_isSome hreach Nat.zero_lt_one hfit hsr?
    obtain ⟨vs, hver, _⟩ := hC.verifySpend_eq hreach Nat.zero_lt_one hfit hsr?
    have hvs_nf : vs.nf = sreq.nf := by
      dsimp only [S, voleActScheme, commitProveACT] at hver
      split at hver <;> cases hver
      rfl
    simp only [hver, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, StateT.run_bind, ACT.chalBindOracle, StateT.run_set,
      StateT.run_lift, StateT.run_pure, show S.maxCredit = u64Max from rfl, Nat.zero_lt_one,
      h1le, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    have hiss : (S.issueResp kt.sk ⟨kp800ActCom π ⟨sreq.nf, ctx, 0⟩ 0, ()⟩ 1 ctx).eval =
        (sig.sign kt.sk
          (kp800ActTag4 π (kp800ActCom π ⟨sreq.nf, ctx, 0⟩ 0) ⟨true, 1, ctx⟩)).eval.bind
          fun σ => PMF.pure (some ⟨1, σ⟩) := by
      simp [S, voleActScheme, commitProveACT, voleActConfig, actValidInitCredit, actIssueAttr,
        proofFreeIssueSystem, h1le, pmf_norm, PMF.map, Function.comp_def]
    rw [hiss]
    simp only [pmf_norm, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun σ hσ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf hpf => ?_
    have hsig_ok : sig.verify kt.pk
        (kp800ActTag4 π (kp800ActCom π ⟨sreq.nf, ctx, 0⟩ 0) ⟨true, 1, ctx⟩) σ = true :=
      hSig (kt.pk, kt.sk) hkp.1 _ σ hσ
    have hpf_ok : spendSys.verify
        ⟨kt.pk, ctx, chal₂, sreq.nf, 1, kp800ActCom π ⟨sreq.nf, ctx, 0⟩ 0⟩ pf = true :=
      hSpend _ _ ((hRel _ _).mpr
        { t_le := Nat.zero_le _, x_le := h1le, tNext_le := Nat.zero_le _, debit_le := h1le,
          balance_eq := rfl, init_guard := fun _ => rfl, nf_eq := rfl, com_eq := rfl,
          sig_valid := hsig_ok, comNext_eq := rfl }) pf hpf
    have hneEntry : (⟨sreq.nf, ctx, chal₂, 1⟩ :
        ACT.ChalBindEntry (actTypes (voleActCarriers PK SK Sig SpendProof))) ≠
        ⟨sreq.nf, ctx, chal₁, vs.spent⟩ := fun h => hChal (ACT.ChalBindEntry.mk.inj h).2.2.1.symm
    simp only [ACT.chalBindAccept, S, voleActScheme, commitProveACT, voleActConfig, hkp.2, h1le,
      hpf_ok, decide_true, Bool.and_self, ↓reduceIte, hvs_nf, List.mem_singleton, true_and,
      hneEntry, not_false_eq_true]
  change Experiment.succProbability
    (ACT.chalBindExperiment S mode
      (rawNfChalBindAdv π spendSys.prove ctx chal₁ chal₂ fallbackProof)) = 1
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-! ### 3. Sharp `ctx_cred` `Tag`-only vs `Com`-only asymmetry (`vole-mole-rs` `653e0e88`) -/

/-- Ablated `100`-byte `Com` state that places `ctx_cred` in bytes `32..64` (still `COM_DST` at
bytes `96..100`) while `Tag` drops `ctx_cred`. -/
@[expose] def voleAct653ComWithCtxState (t : ℕ) (r : FixedBytes 24) (ctxCred : FixedBytes 32) :
    FixedBytes 100 :=
  FixedBytes.ofListExact
    ((natToFixedBytesLE 8 t).toList ++ r.toList ++ ctxCred.toList ++ List.replicate 32 0 ++
      voleAct653DstCom)
    (by simp only [voleAct653DstCom, FixedBytes.length_toList, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil])

/-- Ablated `Com`-with-`ctx_cred` commitment (`bytes 0..32`). -/
@[expose] def voleAct653ComWithCtx (π : Equiv.Perm (FixedBytes 100))
    (t : ℕ) (r : FixedBytes 24) (ctxCred : FixedBytes 32) : FixedBytes 32 :=
  (kp800StateSplitEquiv (π (voleAct653ComWithCtxState t r ctxCred))).1

/-- Ablated `Com`-with-`ctx_cred` squeezed nullifier (`bytes 32..56`). -/
@[expose] def voleAct653NfWithCtx (π : Equiv.Perm (FixedBytes 100))
    (t : ℕ) (r : FixedBytes 24) (ctxCred : FixedBytes 32) : FixedBytes 24 :=
  (voleAct653NfSplitEquiv (π (voleAct653ComWithCtxState t r ctxCred))).1

/-- Ablated `Tag` omitting `ctx_cred` (hard-coding `ctx_cred := 0`). -/
@[expose] def voleAct653TagNoCtx (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (x : ℕ) (salt : FixedBytes 16) (isInit : Bool) : FixedBytes 45 :=
  voleAct653Tag π c x salt 0 isInit

/-- Ablated spend relation moving `ctx_cred` out of `Tag` and into `Com`/`nf` ONLY, keeping
squeezed `nf`, `is_init`, `is_init → t = 0`, and exact `65`-bit balance conservation. -/
structure VoleAct653SpendRelCtxComOnly {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig) : Prop where
  /-- Old committed credit fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Tag-bound credit fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- Next committed credit fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public debit fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- Exact `65`-bit balance conservation `t + x = t_next + debit`. -/
  balance_eq : wit.t + wit.x = wit.tNext + stmt.debit
  /-- Initial-token guard `is_init = true → t = 0`. -/
  init_guard : wit.isInit = true → wit.t = 0
  /-- Old commitment includes `ctx_cred`. -/
  com_eq : voleAct653ComWithCtx π wit.t wit.r stmt.ctxCred = wit.c
  /-- Squeezed nullifier includes `ctx_cred`. -/
  nf_eq : voleAct653NfWithCtx π wit.t wit.r stmt.ctxCred = stmt.nf
  /-- Issuer signature verifies on `Tag` WITHOUT `ctx_cred`. -/
  sig_valid : sig.verify stmt.pk (voleAct653TagNoCtx π wit.c wit.x wit.salt wit.isInit) wit.s = true
  /-- New commitment includes `ctx_cred`. -/
  comNext_eq : voleAct653ComWithCtx π wit.tNext wit.rNext stmt.ctxCred = stmt.cNext

/-- Ablated `ACT.Scheme` with `ctx_cred` in `Com`/`nf` ONLY (omitted from `Tag`). -/
@[expose] noncomputable def voleAct653SchemeCtxComOnly {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof) :
    ACT.Scheme (voleAct653Types PK SK Sig SpendProof) :=
  { voleAct653Scheme π sig spendSys with
    issueResp := fun sk c c₀ _ctxCred =>
      if !decide (c₀ ≤ u64Max) then pure none
      else do
        let salt ← ProbComp.uniform (FixedBytes 16)
        let s ← sig.sign sk (voleAct653TagNoCtx π c c₀ salt true)
        return some ⟨c₀, salt, s⟩
    issueRefund := fun sk refSt refund =>
      if !decide (refund ≤ u64Max) then pure none
      else do
        let salt ← ProbComp.uniform (FixedBytes 16)
        let s ← sig.sign sk (voleAct653TagNoCtx π refSt.cNext refund salt false)
        return some ⟨refund, salt, s⟩ }

/-- Two-query cross-context laundering adversary against `voleAct653SchemeCtxComOnly`: commits
`c = ComWithCtx(0, 0, ctx₂)`, issues `1` credit under `ctx₁`, then spends `1` credit under `ctx₂`.
-/
@[expose] def ctxComOnlyAblationAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleAct653SpendStmt PK → VoleAct653SpendWit Sig → ProbComp SpendProof)
    (ctx₁ ctx₂ chal : FixedBytes 32) :
    ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof) :=
  fun pk _vk? => do
    let c := voleAct653ComWithCtx π 0 0 ctx₂
    let resp? ← ProbOracleComp.query
      (ACT.ConsQuery.issue (T := voleAct653Types PK SK Sig SpendProof) c 1 ctx₁)
    match resp? with
    | none => return ()
    | some resp =>
      let nf := voleAct653NfWithCtx π 0 0 ctx₂
      let stmt : VoleAct653SpendStmt PK := ⟨pk, ctx₂, chal, nf, 1, c⟩
      let wit : VoleAct653SpendWit Sig := ⟨0, 0, 1, true, resp.salt, c, resp.sig, 0, 0⟩
      let pf ← ProbOracleComp.sample (prove stmt wit)
      let _ ← ProbOracleComp.query
        (ACT.ConsQuery.spend (T := voleAct653Types PK SK Sig SpendProof)
          ⟨nf, 1, c, pf⟩ ctx₂ chal)
      return ()

/-- `ctxComOnlyAblationAdv` makes at most `2` oracle queries (`1` `.issue` + `1` `.spend`). -/
theorem ctxComOnlyAblationAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleAct653SpendStmt PK → VoleAct653SpendWit Sig → ProbComp SpendProof)
    (ctx₁ ctx₂ chal : FixedBytes 32) (pk : PK) (vk? : Option PK) :
    (ctxComOnlyAblationAdv (SK := SK) π prove ctx₁ ctx₂ chal pk vk?).IsQueryBounded 2 := by
  dsimp only [ctxComOnlyAblationAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
  cases resp? with
  | none => exact .pure () 1
  | some _ =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure () 0

/-- **Sharp `ctx_cred` `Com`-only failure**: placing `ctx_cred` in `Com`/`nf` ONLY (omitting it
from `Tag`) lets `ctxComOnlyAblationAdv` break per-context `ACT.consExperiment` with probability
`1` in `2` queries for any `ctx₁ ≠ ctx₂`, even with squeezed `nf`, `is_init`, and exact `65`-bit
balance checks. -/
theorem ablation_ctxComOnly_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, VoleAct653SpendRelCtxComOnly π sig stmt wit → spendSys.rel stmt wit)
    (mode : ACT.VerifiabilityMode) {ctx₁ ctx₂ : FixedBytes 32} (hCtx : ctx₁ ≠ ctx₂)
    (chal : FixedBytes 32) :
    Experiment.succProbability
      (ACT.consExperiment (voleAct653SchemeCtxComOnly π sig spendSys) mode
        (ctxComOnlyAblationAdv π spendSys.prove ctx₁ ctx₂ chal)) = 1 := by
  have h1le : 1 ≤ u64Max := by decide
  have heval :
      (ACT.consExperiment (voleAct653SchemeCtxComOnly π sig spendSys) mode
        (ctxComOnlyAblationAdv π spendSys.prove ctx₁ ctx₂ chal)).eval = PMF.pure true := by
    simp only [ACT.consExperiment,
      show (voleAct653SchemeCtxComOnly π sig spendSys).keyGen =
        (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> sig.keyGen from rfl, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    simp only [ctxComOnlyAblationAdv, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind, pmf_norm]
    have hq1 : ((ACT.consOracle (voleAct653SchemeCtxComOnly π sig spendSys) ⟨kp.1, kp.1, kp.2⟩
        (.issue (voleAct653ComWithCtx π 0 0 ctx₂) 1 ctx₁)).run ⟨[], [], [], [], []⟩).eval =
        (ProbComp.uniform (FixedBytes 16)).eval.bind fun salt =>
          (sig.sign kp.2
            (voleAct653TagNoCtx π (voleAct653ComWithCtx π 0 0 ctx₂) 1 salt true)).eval.bind
            fun s => PMF.pure (some ⟨1, salt, s⟩, ⟨[(ctx₁, 1)], [], [], [], []⟩) := by
      simp only [StateT.run, ACT.consOracle, voleAct653SchemeCtxComOnly, voleAct653Scheme,
        Nat.zero_lt_one, h1le, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, pmf_norm]
    rw [hq1]
    simp only [pmf_norm, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun salt _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun σ hσ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf hpf => ?_
    have hsig_ok : sig.verify kp.1
        (voleAct653TagNoCtx π (voleAct653ComWithCtx π 0 0 ctx₂) 1 salt true) σ = true :=
      hSig kp hkp _ σ hσ
    have hpf_ok : spendSys.verify
        ⟨kp.1, ctx₂, chal, voleAct653NfWithCtx π 0 0 ctx₂, 1,
          voleAct653ComWithCtx π 0 0 ctx₂⟩ pf = true :=
      hSpend _ _ (hRel _ _
        { t_le := Nat.zero_le _, x_le := h1le, tNext_le := Nat.zero_le _, debit_le := h1le,
          balance_eq := rfl, init_guard := fun _ => rfl, com_eq := rfl, nf_eq := rfl,
          sig_valid := hsig_ok, comNext_eq := rfl }) pf hpf
    simp only [StateT.run, ACT.consOracle, voleAct653SchemeCtxComOnly, voleAct653Scheme, h1le,
      hpf_ok, decide_true, Bool.and_self, ↓reduceIte, List.not_mem_nil, decide_false,
      Bool.false_eq_true, ACT.consAccept, ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded,
      ACT.ConsState.totalSpent, ACT.sumForCtx, hCtx, List.map_cons, List.map_nil, List.any_cons,
      List.any_nil, List.filter_cons, List.filter_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Bool.or_false, Nat.zero_lt_one, pmf_norm]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- **Sharp `Tag`-only `ctx_cred` characterization (`vole-mole-rs` `653e0e88`)**:
`voleAct653TagState` separates distinct `ctx_cred` values injectively (preventing cross-context
laundering), whereas `voleAct653Com` and `voleAct653Nf` omit `ctx_cred` (so two credentials in
distinct contexts sharing `(t, r)` yield identical `(c, nf)`, requiring `(ctx_cred, nf)`-scoped
double-spend sets rather than a global `nf` set). -/
theorem voleAct653_tagOnly_ctxIndependence (c : FixedBytes 32) (x : FixedBytes 8)
    (salt : FixedBytes 16) {ctx₁ ctx₂ : FixedBytes 32} (hCtx : ctx₁ ≠ ctx₂) (isInit : Bool) :
    voleAct653TagState ⟨c, x, salt, ctx₁, isInit⟩ ≠
      voleAct653TagState ⟨c, x, salt, ctx₂, isInit⟩ :=
  fun h => hCtx (VoleAct653TagInput.mk.inj (voleAct653TagState_injective h)).2.2.2.1

/-- `voleAct653Scheme.finalizeIssue` rejects mismatched `ctx_cred` unconditionally. -/
theorem voleAct653_tagOnly_finalizeIssue_rejects_wrongCtx {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (pend : VoleAct653PendingToken) (pk : PK) (c₀ : ℕ) (ctxCred : FixedBytes 32)
    (resp : VoleAct653IssueResponse Sig) (hCtx : pend.ctxCred ≠ ctxCred) :
    (voleAct653Scheme π sig spendSys).finalizeIssue pend pk c₀ ctxCred resp = none := by
  simp [voleAct653Scheme, hCtx]

/-- `voleAct653Scheme.finalizeSpend` rejects mismatched `ctx_cred` unconditionally. -/
theorem voleAct653_tagOnly_finalizeSpend_rejects_wrongCtx {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (psp : VoleAct653PendingSpend) (pk : PK) (ctxCred : FixedBytes 32)
    (resp : VoleAct653SpendResponse Sig) (hCtx : psp.ctxCred ≠ ctxCred) :
    (voleAct653Scheme π sig spendSys).finalizeSpend psp pk ctxCred resp = none := by
  simp [voleAct653Scheme, hCtx]

/-! ### Non-vacuity sanity check -/

private example :
    let π := Equiv.refl (FixedBytes 100)
    let ctx₁ : FixedBytes 32 := 0
    let ctx₂ : FixedBytes 32 := FixedBytes.ofListExact (1 :: List.replicate 31 0) (by decide)
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSys : PresentationSystem (VoleAct653SpendStmt Bool)
        (VoleAct653SpendWit (Bool × FixedBytes 45)) Unit :=
      ⟨VoleAct653SpendRelCtxComOnly π sig, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩
    let st0 : ACT.ChalBindState (voleAct653Types Bool Bool (Bool × FixedBytes 45) Unit) :=
      ⟨[], [], [], [], [], []⟩
    let tr0 : VoleAct653ChalBindTrace Bool Bool (Bool × FixedBytes 45) Unit :=
      ⟨true, st0, [], []⟩
    voleAct653TagState ⟨0, 0, 0, ctx₁, true⟩ ≠ voleAct653TagState ⟨0, 0, 0, ctx₂, true⟩ ∧
    (updateChalBindTrace (.refund 0 0) tr0 none st0).st = st0 ∧
    Experiment.succProbability (ACT.consExperiment (voleAct653SchemeCtxComOnly π sig spendSys) .pub
      (ctxComOnlyAblationAdv π spendSys.prove ctx₁ ctx₂ 0)) = 1 := by
  intro π ctx₁ ctx₂ sig spendSys st0 tr0
  have hctxNe : ctx₁ ≠ ctx₂ := fun h => by
    have h0 := congrArg (fun b : FixedBytes 32 => b.toList[0]'(by simp)) h
    simp only [ctx₁, ctx₂, FixedBytes.toList_ofListExact, List.getElem_cons_zero] at h0
    exact absurd h0 (by decide)
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend : spendSys.Complete := fun _ _ _ _ _ => rfl
  exact ⟨voleAct653_tagOnly_ctxIndependence 0 0 0 hctxNe true, by grind,
    ablation_ctxComOnly_cons_eq_one π sig hSig spendSys hSpend (fun _ _ h => h) .pub hctxNe 0⟩

end Cslib.Crypto.AnonymousToken.VoleAct
