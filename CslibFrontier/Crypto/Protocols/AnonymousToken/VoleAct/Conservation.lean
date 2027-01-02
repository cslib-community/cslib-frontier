/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.KP800Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.SoundnessBounds
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Credit Conservation, Salted UOV Bridge, and `FinalizeSpend` Overflow Analysis for `VOLE-ACT`

This module formalizes concrete credit conservation (`ACT-CONS`) for `vole-mole-rs` (`653e0e88`)
`voleAct653Scheme`, connects it to `VoleVitH.WeakSimExtWin` /
`VoleVitH.toOuterMeasure_weakSimExtWin_le_of_goodLine` and `DraftUOVBridge` salted UOV, and proves
sharp boundary results for the `FinalizeSpend` `u64` overflow edge case (`src/act/tests.rs:366-448`)
and `65`-bit vs. `64`-bit balance arithmetic (tracked in `#24661`).

## Main results

1. **Deterministic proof-free salted-tag conservation (`voleAct653_conservation_of_noBadEvents`)**:
   for any finite transcript of proof-free salted issuances, verified spends, and one-shot optional
   or delayed refunds (including intermediate overflowed tokens with `t + x > u64Max`), if every
   accepted spend extracts a witness satisfying `VoleAct653SpendRel` (or equivalently
   `∃ aux, VoleAct653SpendCircuit`), spent `(ctx, nf)` pairs are distinct, and there is no UOV tag
   forgery, no `KP800` `Tag` collision, and no full `(t, r)` `KP800` `Com` collision, then
   `totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx` for every `ctx : FixedBytes 32`.
2. **Adaptive `ACT.consExperiment` bad-event decomposition
   (`voleAct653_consExperiment_succProbability_le`,
   `voleAct653_consExperiment_succProbability_le_of_goodLine`)**: couples
   `ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A` identically to an instrumented
   transcript execution `runVoleAct653ConsTrace` via `ProbOracleComp.runWith_map_state`, bounding
   its success probability by the sum of `VoleVitH.WeakSimExtWin` (further reducible under
   `HasBitnessConstraints`), UOV tag forgery, `Tag` collision, and `(t, r)` `Com` collision.
3. **Salted UOV classical-ROM bridge (`voleAct_saltedUOV_romDraftConservation_le`)**: instantiates
   `DraftUOVBridge.romDraftExtractedConservation_saltedScheme_succProbability_le` for `kp800ActCom`
   with `16`-byte salt (`|Salt| = 2^128`) and `45`-byte UOV target at `bound = 2^64`.
4. **Sharp `FinalizeSpend` overflow and `65`-bit arithmetic boundaries**:
   * `voleAct653_finalizeSpend_overflow_reachable`: exhibits an honest `ReachableToken` with
     `t = u64Max`, `x = u64Max`, and `balance = 2 * u64Max > u64Max`, proving `finalizeSpend`
     accepts it (matching `vole-mole-rs/src/act/tests.rs:366-448`).
   * `voleAct653_overflow_debitFits_iff`: proves `DebitFits (2 * u64Max) debit ↔ debit = u64Max`
     (so smaller debits hit `ChangeOverflow`, while spending `u64Max` succeeds).
   * `mod64BalanceAblationAdv_queryBound`, `ablation_mod64Balance_cons_eq_one`: dropping bit `64`
     of the balance equation (`(t + x) % 2^64 = (t_next + d) % 2^64`) breaks `ACT.consExperiment`
     with probability `1` in `2` oracle queries (`t = 0, x = 1, t_next = u64Max, d = 2`).

## Scope

* Concrete bounds on `VoleAct653TagForgery`, `VoleAct653TagCollision`, and `VoleAct653ComCollision`
  correspond to UOV EUF-CMA / salted hash-and-sign (`DraftUOVBridge`) and `KP800` ideal-permutation
  collision resistance (`KP800Bridge`); full ROM/ICM VitH weak SE remains open under `#24661`.
* All bounds are finite query-bounded `ProbComp`/`PMF` inequalities without Word-RAM runtime
  certificates.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE].
* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359][KosugeXagawa2022].
-/

public section

open scoped NNReal BigOperators

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleVitH

/-! ### Instrumented `ACT-CONS` trace records and bad events -/

/-- Logged accepted proof-free issuance record `(ctx_cred, c₀, c, salt)`. -/
structure VoleAct653IssueRecord where
  /-- Credential context `ctx_cred`. -/
  ctxCred : FixedBytes 32
  /-- Issued initial credit `c₀`. -/
  amount : ℕ
  /-- Client commitment `c`. -/
  c : FixedBytes 32
  /-- Fresh `16`-byte signing salt sampled by the issuer. -/
  salt : FixedBytes 16
  deriving DecidableEq

/-- Logged accepted spend record `(ctx_cred, nf, debit, c_next, chal, proof)`. -/
structure VoleAct653SpendRecord (SpendProof : Type) where
  /-- Credential context `ctx_cred`. -/
  ctxCred : FixedBytes 32
  /-- Revealed squeezed nullifier `nf`. -/
  nf : FixedBytes 24
  /-- Public debit amount `d`. -/
  debit : ℕ
  /-- Change commitment `c_next`. -/
  cNext : FixedBytes 32
  /-- Per-spend challenge `chal`. -/
  chal : FixedBytes 32
  /-- Accepted spend proof. -/
  proof : SpendProof
  deriving DecidableEq

/-- Logged accepted refund record `(rid, ctx_cred, refund, c_next, salt)`. -/
structure VoleAct653RefundRecord where
  /-- One-shot handle index `rid` referencing the parent spend in chronological order. -/
  rid : ℕ
  /-- Credential context `ctx_cred` inherited from the parent spend. -/
  ctxCred : FixedBytes 32
  /-- Granted refund amount `x'`. -/
  refund : ℕ
  /-- Parent spend's change commitment `c_next`. -/
  cNext : FixedBytes 32
  /-- Fresh `16`-byte signing salt sampled by the issuer. -/
  salt : FixedBytes 16
  deriving DecidableEq

/-- Instrumented `ACT-CONS` challenger state mirroring `ACT.ConsState` while retaining commitments,
salts, challenges, proofs, and refund parent indices. `issued` and `refunded` are stored
newest-first, while `spends` is stored oldest-first so index `rid` aligns with `pendingRef`. -/
structure VoleAct653ConsTrace (PK SpendProof : Type) where
  /-- Issuer public verification key `pk`. -/
  pk : PK
  /-- Accepted issuance records (newest-first). -/
  issued : List VoleAct653IssueRecord
  /-- Accepted spend records (oldest-first, indexed by `rid`). -/
  spends : List (VoleAct653SpendRecord SpendProof)
  /-- Accepted refund records (newest-first). -/
  refunded : List VoleAct653RefundRecord
  /-- One-shot refund handle slots (`none` once consumed). -/
  pendingRef : List (Option (FixedBytes 32 × ActRefundState (FixedBytes 32) (FixedBytes 32)))

/-- Spend statement reconstructed from `pk` and a logged `VoleAct653SpendRecord`. -/
@[expose] def VoleAct653SpendRecord.toStmt {PK SpendProof : Type} (pk : PK)
    (sr : VoleAct653SpendRecord SpendProof) : VoleAct653SpendStmt PK :=
  ⟨pk, sr.ctxCred, sr.chal, sr.nf, sr.debit, sr.cNext⟩

/-- Statement-proof output pairs recorded in a `VoleAct653ConsTrace` for `VoleVitH.WeakSimExtWin`.
-/
@[expose] def VoleAct653ConsTrace.spendOutputs {PK SpendProof : Type}
    (tr : VoleAct653ConsTrace PK SpendProof) :
    List (VoleAct653SpendStmt PK × SpendProof) :=
  tr.spends.map fun sr => (sr.toStmt tr.pk, sr.proof)

/-- Context-scoped total issued credits in `tr`. -/
@[expose] def VoleAct653ConsTrace.totalIssued {PK SpendProof : Type}
    (tr : VoleAct653ConsTrace PK SpendProof) (ctx : FixedBytes 32) : ℕ :=
  ACT.sumForCtx (tr.issued.map fun r => (r.ctxCred, r.amount)) ctx

/-- Context-scoped total refunded credits in `tr`. -/
@[expose] def VoleAct653ConsTrace.totalRefunded {PK SpendProof : Type}
    (tr : VoleAct653ConsTrace PK SpendProof) (ctx : FixedBytes 32) : ℕ :=
  ACT.sumForCtx (tr.refunded.map fun r => (r.ctxCred, r.refund)) ctx

/-- Context-scoped total spent debits in `tr`. -/
@[expose] def VoleAct653ConsTrace.totalSpent {PK SpendProof : Type}
    (tr : VoleAct653ConsTrace PK SpendProof) (ctx : FixedBytes 32) : ℕ :=
  ACT.sumForCtx (tr.spends.map fun r => (r.ctxCred, r.debit)) ctx

/-- Bad event: an extracted valid spend witness carries a verifying `Tag` output that was never
signed by any issuance or refund record in `tr`. -/
@[expose] def VoleAct653TagForgery {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop :=
  ∃ sr ∈ tr.spends, ∃ wit,
    ext (sr.toStmt tr.pk) sr.proof = some wit ∧
    VoleAct653SpendRel π sig (sr.toStmt tr.pk) wit ∧
    (∀ ir ∈ tr.issued,
      voleAct653Tag π wit.c wit.x wit.salt sr.ctxCred wit.isInit ≠
        voleAct653Tag π ir.c ir.amount ir.salt ir.ctxCred true) ∧
    (∀ rr ∈ tr.refunded,
      voleAct653Tag π wit.c wit.x wit.salt sr.ctxCred wit.isInit ≠
        voleAct653Tag π rr.cNext rr.refund rr.salt rr.ctxCred false)

/-- Bad event: an extracted spend witness hits the `45`-byte `voleAct653Tag` of an issuance or
refund record on a distinct `(c, x, salt, ctx_cred, is_init)` tuple. -/
@[expose] def VoleAct653TagCollision {PK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop :=
  ∃ sr ∈ tr.spends, ∃ wit, ext (sr.toStmt tr.pk) sr.proof = some wit ∧
    ((∃ ir ∈ tr.issued,
        voleAct653Tag π wit.c wit.x wit.salt sr.ctxCred wit.isInit =
          voleAct653Tag π ir.c ir.amount ir.salt ir.ctxCred true ∧
        (wit.c, wit.x, wit.salt, sr.ctxCred, wit.isInit) ≠
          (ir.c, ir.amount, ir.salt, ir.ctxCred, true)) ∨
     (∃ rr ∈ tr.refunded,
        voleAct653Tag π wit.c wit.x wit.salt sr.ctxCred wit.isInit =
          voleAct653Tag π rr.cNext rr.refund rr.salt rr.ctxCred false ∧
        (wit.c, wit.x, wit.salt, sr.ctxCred, wit.isInit) ≠
          (rr.cNext, rr.refund, rr.salt, rr.ctxCred, false)))

/-- Bad event: two extracted spend openings `(t₁, r₁) ≠ (t₂, r₂)` (input or change openings from
`tr.spends`) produce the same `32`-byte commitment `voleAct653Com π`. -/
@[expose] def VoleAct653ComCollision {PK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop :=
  ∃ sr₁ ∈ tr.spends, ∃ wit₁, ext (sr₁.toStmt tr.pk) sr₁.proof = some wit₁ ∧
  ∃ sr₂ ∈ tr.spends, ∃ wit₂, ext (sr₂.toStmt tr.pk) sr₂.proof = some wit₂ ∧
    (((wit₁.t, wit₁.r) ≠ (wit₂.t, wit₂.r) ∧
        voleAct653Com π wit₁.t wit₁.r = voleAct653Com π wit₂.t wit₂.r) ∨
     ((wit₁.t, wit₁.r) ≠ (wit₂.tNext, wit₂.rNext) ∧
        voleAct653Com π wit₁.t wit₁.r = voleAct653Com π wit₂.tNext wit₂.rNext))

/-! ### Deterministic proof-free salted-tag conservation core -/

private lemma sum_attach_le_of_inj {α β : Type} {S : Finset α} {T : Finset β}
    (g : {a // a ∈ S} → β) (wA : α → ℕ) (wB : β → ℕ)
    (hmem : ∀ a : {a // a ∈ S}, g a ∈ T)
    (hinj : Function.Injective g)
    (hle : ∀ a : {a // a ∈ S}, wA a.val ≤ wB (g a)) :
    ∑ a ∈ S, wA a ≤ ∑ b ∈ T, wB b := by
  classical
  calc ∑ a ∈ S, wA a
      = ∑ a : {a // a ∈ S}, wA a.val := (Finset.sum_attach S wA).symm
    _ ≤ ∑ a : {a // a ∈ S}, wB (g a) := Finset.sum_le_sum fun a _ => hle a
    _ = ∑ b ∈ Finset.univ.image g, wB b :=
        (Finset.sum_image (f := wB) fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ b ∈ T, wB b :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun a _ => hmem a)

private lemma sumForCtx_eq_fin_sum {α : Type} (xs : List α)
    (ctxOf : α → FixedBytes 32) (valOf : α → ℕ) (ctx : FixedBytes 32) :
    ACT.sumForCtx (xs.map fun a => (ctxOf a, valOf a)) ctx =
      ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => ctxOf (xs.get i) = ctx),
        valOf (xs.get i) := by
  induction xs with
  | nil => simp [ACT.sumForCtx]
  | cons a xs ih =>
    change ACT.sumForCtx ((ctxOf a, valOf a) :: xs.map fun b => (ctxOf b, valOf b)) ctx =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (xs.length + 1) => ctxOf ((a :: xs).get i) = ctx),
        valOf ((a :: xs).get i)
    rw [Finset.sum_filter, Fin.sum_univ_succ, ← Finset.sum_filter]
    change ACT.sumForCtx ((ctxOf a, valOf a) :: xs.map fun b => (ctxOf b, valOf b)) ctx =
      (if ctxOf a = ctx then valOf a else 0) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => ctxOf (xs.get i) = ctx),
          valOf (xs.get i)
    rw [← ih]
    by_cases hc : ctxOf a = ctx <;> simp [ACT.sumForCtx, hc]

private lemma spend_match_record {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {tr : VoleAct653ConsTrace PK SpendProof}
    (hNoForge : ¬ VoleAct653TagForgery π sig ext tr)
    (hNoTagColl : ¬ VoleAct653TagCollision π ext tr)
    {i : Fin tr.spends.length} {wit : VoleAct653SpendWit Sig}
    (hExt : ext ((tr.spends.get i).toStmt tr.pk) (tr.spends.get i).proof = some wit)
    (hRel : VoleAct653SpendRel π sig ((tr.spends.get i).toStmt tr.pk) wit) :
    (wit.isInit = true → ∃ j : Fin tr.issued.length,
        (tr.issued.get j).c = wit.c ∧ (tr.issued.get j).amount = wit.x ∧
        (tr.issued.get j).ctxCred = (tr.spends.get i).ctxCred) ∧
    (wit.isInit = false → ∃ k : Fin tr.refunded.length,
        (tr.refunded.get k).cNext = wit.c ∧ (tr.refunded.get k).refund = wit.x ∧
        (tr.refunded.get k).ctxCred = (tr.spends.get i).ctxCred) := by
  have hHit :
      (∃ ir ∈ tr.issued,
        voleAct653Tag π wit.c wit.x wit.salt (tr.spends.get i).ctxCred wit.isInit =
          voleAct653Tag π ir.c ir.amount ir.salt ir.ctxCred true) ∨
      (∃ rr ∈ tr.refunded,
        voleAct653Tag π wit.c wit.x wit.salt (tr.spends.get i).ctxCred wit.isInit =
          voleAct653Tag π rr.cNext rr.refund rr.salt rr.ctxCred false) := by
    by_contra hnone
    push Not at hnone
    exact hNoForge ⟨tr.spends.get i, List.get_mem _ i, wit, hExt, hRel, hnone.1, hnone.2⟩
  rcases hHit with ⟨ir, hir, heq⟩ | ⟨rr, hrr, heq⟩
  · have htuple : (wit.c, wit.x, wit.salt, (tr.spends.get i).ctxCred, wit.isInit) =
        (ir.c, ir.amount, ir.salt, ir.ctxCred, true) := by
      by_contra hne
      exact hNoTagColl ⟨tr.spends.get i, List.get_mem _ i, wit, hExt,
        Or.inl ⟨ir, hir, heq, hne⟩⟩
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨hc, hx, _, hctx, hb⟩ := htuple
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hir
    exact ⟨fun _ => ⟨j, hc.symm, hx.symm, hctx.symm⟩,
      fun h => absurd (hb.symm.trans h) (by decide)⟩
  · have htuple : (wit.c, wit.x, wit.salt, (tr.spends.get i).ctxCred, wit.isInit) =
        (rr.cNext, rr.refund, rr.salt, rr.ctxCred, false) := by
      by_contra hne
      exact hNoTagColl ⟨tr.spends.get i, List.get_mem _ i, wit, hExt,
        Or.inr ⟨rr, hrr, heq, hne⟩⟩
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨hc, hx, _, hctx, hb⟩ := htuple
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hrr
    exact ⟨fun h => absurd (hb.symm.trans h) (by decide),
      fun _ => ⟨k, hc.symm, hx.symm, hctx.symm⟩⟩

private lemma spend_com_inj {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {tr : VoleAct653ConsTrace PK SpendProof}
    (hNodupNf : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).Nodup)
    (hNoComColl : ¬ VoleAct653ComCollision π ext tr)
    (witOf : Fin tr.spends.length → VoleAct653SpendWit Sig)
    (hExtOf : ∀ i, ext ((tr.spends.get i).toStmt tr.pk) (tr.spends.get i).proof = some (witOf i))
    (hRelOf : ∀ i, VoleAct653SpendRel π sig ((tr.spends.get i).toStmt tr.pk) (witOf i))
    {i₁ i₂ : Fin tr.spends.length}
    (hctx : (tr.spends.get i₁).ctxCred = (tr.spends.get i₂).ctxCred)
    (hc : (witOf i₁).c = (witOf i₂).c) : i₁ = i₂ := by
  have htr : ((witOf i₁).t, (witOf i₁).r) = ((witOf i₂).t, (witOf i₂).r) := by
    by_contra hne
    exact hNoComColl ⟨tr.spends.get i₁, List.get_mem _ i₁, witOf i₁, hExtOf i₁,
      tr.spends.get i₂, List.get_mem _ i₂, witOf i₂, hExtOf i₂,
      Or.inl ⟨hne, (hRelOf i₁).com_eq.trans (hc.trans (hRelOf i₂).com_eq.symm)⟩⟩
  obtain ⟨ht, hr⟩ := Prod.mk.inj htr
  have hnf : (tr.spends.get i₁).nf = (tr.spends.get i₂).nf :=
    (hRelOf i₁).nf_eq.symm.trans (by rw [ht, hr]; exact (hRelOf i₂).nf_eq)
  have hpair : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).get ⟨i₁.val, by simp⟩ =
      (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).get ⟨i₂.val, by simp⟩ := by
    simpa only [List.get_eq_getElem, List.getElem_map] using Prod.ext hctx hnf
  exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hNodupNf) hpair))

/-- **Deterministic proof-free salted-tag conservation core (`vole-mole-rs` `653e0e88`)**:
given any finite trace of issuances, verified spends, and one-shot optional or delayed refunds
(allowing intermediate overflowed tokens with `t + x > u64Max`), if spent `(ctx, nf)` pairs are
distinct and none of `WeakSimExtWin`, `VoleAct653TagForgery`, `VoleAct653TagCollision`, or
`VoleAct653ComCollision` occurs, then `totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx` for
every context `ctx`. -/
theorem voleAct653_conservation_of_noBadEvents {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (verify : VoleAct653SpendStmt PK → SpendProof → Bool)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof)
    (hVer : ∀ sr ∈ tr.spends, verify (sr.toStmt tr.pk) sr.proof = true)
    (hNodupNf : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).Nodup)
    (hRefParent : ∀ rr ∈ tr.refunded,
      ∃ hlt : rr.rid < tr.spends.length,
        (tr.spends.get ⟨rr.rid, hlt⟩).ctxCred = rr.ctxCred ∧
        (tr.spends.get ⟨rr.rid, hlt⟩).cNext = rr.cNext)
    (hNodupRid : (tr.refunded.map fun rr => rr.rid).Nodup)
    (hNoSE : ¬ WeakSimExtWin (VoleAct653SpendRel π sig) verify ext [] tr.spendOutputs)
    (hNoForge : ¬ VoleAct653TagForgery π sig ext tr)
    (hNoTagColl : ¬ VoleAct653TagCollision π ext tr)
    (hNoComColl : ¬ VoleAct653ComCollision π ext tr)
    (ctx : FixedBytes 32) :
    tr.totalSpent ctx ≤ tr.totalIssued ctx + tr.totalRefunded ctx := by
  classical
  have hexWit : ∀ i : Fin tr.spends.length,
      ∃ wit, ext ((tr.spends.get i).toStmt tr.pk) (tr.spends.get i).proof = some wit ∧
        VoleAct653SpendRel π sig ((tr.spends.get i).toStmt tr.pk) wit := fun i => by
    by_contra hno
    exact hNoSE ⟨((tr.spends.get i).toStmt tr.pk, (tr.spends.get i).proof),
      List.mem_map.mpr ⟨tr.spends.get i, List.get_mem _ i, rfl⟩,
      hVer _ (List.get_mem _ i), List.not_mem_nil, hno⟩
  let witOf : Fin tr.spends.length → VoleAct653SpendWit Sig := fun i => (hexWit i).choose
  have hExtOf (i : Fin tr.spends.length) := (hexWit i).choose_spec.1
  have hRelOf (i : Fin tr.spends.length) := (hexWit i).choose_spec.2
  let S : Finset (Fin tr.spends.length) :=
    Finset.univ.filter fun i => (tr.spends.get i).ctxCred = ctx
  let Sinit := S.filter fun i => (witOf i).isInit = true
  let Schg := S.filter fun i => (witOf i).isInit = false
  let Ictx : Finset (Fin tr.issued.length) :=
    Finset.univ.filter fun j => (tr.issued.get j).ctxCred = ctx
  let Rctx : Finset (Fin tr.refunded.length) :=
    Finset.univ.filter fun k => (tr.refunded.get k).ctxCred = ctx
  have hComInj {i₁ i₂} (h₁ : i₁ ∈ S) (h₂ : i₂ ∈ S) (hc : (witOf i₁).c = (witOf i₂).c) : i₁ = i₂ :=
    spend_com_inj hNodupNf hNoComColl witOf hExtOf hRelOf
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hc
  have hfI (i : {i // i ∈ Sinit}) : ∃ j ∈ Ictx,
      (tr.issued.get j).c = (witOf i.val).c ∧ (tr.issued.get j).amount = (witOf i.val).x := by
    obtain ⟨hS, hinit⟩ := Finset.mem_filter.mp i.property
    obtain ⟨j, hc, hx, hctx⟩ :=
      (spend_match_record hNoForge hNoTagColl (hExtOf i.val) (hRelOf i.val)).1 hinit
    exact ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hctx.trans (Finset.mem_filter.mp hS).2⟩, hc, hx⟩
  have hInitLe : ∑ i ∈ Sinit, ((witOf i).t + (witOf i).x) ≤ tr.totalIssued ctx := by
    have h0 : ∑ i ∈ Sinit, ((witOf i).t + (witOf i).x) = ∑ i ∈ Sinit, (witOf i).x :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hRelOf i).init_guard (Finset.mem_filter.mp hi).2, zero_add]
    rw [h0, VoleAct653ConsTrace.totalIssued, sumForCtx_eq_fin_sum]
    exact sum_attach_le_of_inj (fun i => (hfI i).choose) (fun i => (witOf i).x)
      (fun j => (tr.issued.get j).amount) (fun i => (hfI i).choose_spec.1)
      (fun i₁ i₂ heq => Subtype.ext (hComInj (Finset.mem_filter.mp i₁.property).1
        (Finset.mem_filter.mp i₂.property).1 ((hfI i₁).choose_spec.2.1.symm.trans
          ((congrArg (fun j => (tr.issued.get j).c) heq).trans (hfI i₂).choose_spec.2.1))))
      fun i => le_of_eq (hfI i).choose_spec.2.2.symm
  have hfR (i : {i // i ∈ Schg}) : ∃ k ∈ Rctx,
      (tr.refunded.get k).cNext = (witOf i.val).c ∧
        (tr.refunded.get k).refund = (witOf i.val).x := by
    obtain ⟨hS, hchg⟩ := Finset.mem_filter.mp i.property
    obtain ⟨k, hc, hx, hctx⟩ :=
      (spend_match_record hNoForge hNoTagColl (hExtOf i.val) (hRelOf i.val)).2 hchg
    exact ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hctx.trans (Finset.mem_filter.mp hS).2⟩, hc, hx⟩
  let gR : {i // i ∈ Schg} → Fin tr.refunded.length := fun i => (hfR i).choose
  have hgR_inj : Function.Injective gR := fun i₁ i₂ heq => Subtype.ext <|
    hComInj (Finset.mem_filter.mp i₁.property).1 (Finset.mem_filter.mp i₂.property).1
      ((hfR i₁).choose_spec.2.1.symm.trans
        ((congrArg (fun k => (tr.refunded.get k).cNext) heq).trans (hfR i₂).choose_spec.2.1))
  have hChgXLe : ∑ i ∈ Schg, (witOf i).x ≤ tr.totalRefunded ctx := by
    rw [VoleAct653ConsTrace.totalRefunded, sumForCtx_eq_fin_sum]
    exact sum_attach_le_of_inj gR (fun i => (witOf i).x) (fun k => (tr.refunded.get k).refund)
      (fun i => (hfR i).choose_spec.1) hgR_inj fun i => le_of_eq (hfR i).choose_spec.2.2.symm
  let pOf : {i // i ∈ Schg} → Fin tr.spends.length := fun i =>
    ⟨(tr.refunded.get (gR i)).rid, (hRefParent _ (List.get_mem _ (gR i))).choose⟩
  have hChgTLe : ∑ i ∈ Schg, (witOf i).t ≤ ∑ i ∈ S, (witOf i).tNext :=
    sum_attach_le_of_inj pOf (fun i => (witOf i).t) (fun i => (witOf i).tNext)
      (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hRefParent _ (List.get_mem _ (gR i))).choose_spec.1.trans
          (Finset.mem_filter.mp (hfR i).choose_spec.1).2⟩)
      (fun i₁ i₂ heq => by
        have hfin : (⟨(gR i₁).val, by simp⟩ : Fin (tr.refunded.map (·.rid)).length) =
            ⟨(gR i₂).val, by simp⟩ :=
          (List.nodup_iff_injective_get.mp hNodupRid) (by
            have hrid : tr.refunded[(gR i₁).val].rid = tr.refunded[(gR i₂).val].rid :=
              congrArg Fin.val heq
            simpa only [List.get_eq_getElem, List.getElem_map] using hrid)
        exact hgR_inj (Fin.ext (Fin.mk.inj hfin)))
      fun i => le_of_eq <| by
        have hcom : voleAct653Com π (witOf i.val).t (witOf i.val).r =
            voleAct653Com π (witOf (pOf i)).tNext (witOf (pOf i)).rNext := by
          rw [(hRelOf i.val).com_eq, (hRelOf (pOf i)).comNext_eq]
          exact (hfR i).choose_spec.2.1.symm.trans
            (hRefParent _ (List.get_mem _ (gR i))).choose_spec.2.symm
        have htr : ((witOf i.val).t, (witOf i.val).r) =
            ((witOf (pOf i)).tNext, (witOf (pOf i)).rNext) := by
          by_contra hne
          exact hNoComColl ⟨tr.spends.get i.val, List.get_mem _ i.val, witOf i.val, hExtOf i.val,
            tr.spends.get (pOf i), List.get_mem _ (pOf i), witOf (pOf i), hExtOf (pOf i),
            Or.inr ⟨hne, hcom⟩⟩
        exact (Prod.mk.inj htr).1
  have hPart : ∑ i ∈ S, ((witOf i).t + (witOf i).x) =
      (∑ i ∈ Sinit, ((witOf i).t + (witOf i).x)) +
        ((∑ i ∈ Schg, (witOf i).t) + ∑ i ∈ Schg, (witOf i).x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => Bool.noConfusion (h1.symm.trans h2))]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    cases (witOf i).isInit <;> simp
  have hBalSum : (∑ i ∈ S, (witOf i).tNext) + tr.totalSpent ctx =
      ∑ i ∈ S, ((witOf i).t + (witOf i).x) := by
    rw [VoleAct653ConsTrace.totalSpent, sumForCtx_eq_fin_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hRelOf i).balance_eq.symm
  omega

/-! ### Exact coupling to `ACT.consExperiment` and `VoleVitH` composition -/

/-- Instrumented stateful `ACT-CONS` oracle for `voleAct653Scheme`, mirroring `ACT.consOracle`
while logging full issuance, spend, and refund records. -/
@[expose] noncomputable def voleAct653ConsTraceOracle {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (kt : ACT.KeyTriple PK PK SK)
    (q : ACT.ConsQuery (voleAct653Types PK SK Sig SpendProof)) :
    StateT (VoleAct653ConsTrace PK SpendProof) ProbComp
      (ACT.consReply (voleAct653Types PK SK Sig SpendProof) q) := fun st =>
  match q with
  | .issue c c₀ ctxCred =>
    if !(decide (0 < c₀ ∧ c₀ ≤ u64Max)) then pure (none, st)
    else do
      let salt ← ProbComp.uniform (FixedBytes 16)
      let s ← sig.sign kt.sk (voleAct653Tag π c c₀ salt ctxCred true)
      return (some ⟨c₀, salt, s⟩,
        { st with issued := ⟨ctxCred, c₀, c, salt⟩ :: st.issued })
  | .spend req ctxCred chal =>
    if !(decide (req.debit ≤ u64Max) &&
        spendSys.verify ⟨kt.vk, ctxCred, chal, req.nf, req.debit, req.cNext⟩ req.proof) then
      pure (none, st)
    else if decide ((ctxCred, req.nf) ∈ st.spends.map fun r => (r.ctxCred, r.nf)) then
      pure (none, st)
    else
      let rid := st.pendingRef.length
      let sr : VoleAct653SpendRecord SpendProof :=
        ⟨ctxCred, req.nf, req.debit, req.cNext, chal, req.proof⟩
      let st' := { st with
        spends := st.spends ++ [sr]
        pendingRef := st.pendingRef ++ [some (ctxCred, ⟨req.cNext, ctxCred⟩)] }
      pure (some ⟨req.nf, req.debit, rid⟩, st')
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | some (some (ctxCred, refSt)) => do
      let stConsumed := { st with pendingRef := st.pendingRef.set rid none }
      if !decide (amount ≤ u64Max) then pure (none, stConsumed)
      else do
        let salt ← ProbComp.uniform (FixedBytes 16)
        let s ← sig.sign kt.sk (voleAct653Tag π refSt.cNext amount salt refSt.ctxIss false)
        return (some ⟨amount, salt, s⟩,
          { stConsumed with refunded := ⟨rid, ctxCred, amount, refSt.cNext, salt⟩ :: st.refunded })
    | _ => pure (none, st)

/-- Joint instrumented execution of `A` in `ACT-CONS` against `voleAct653Scheme`. -/
@[expose] noncomputable def runVoleAct653ConsTrace {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof)) :
    PMF (VoleAct653ConsTrace PK SpendProof) :=
  ProbComp.eval do
    let kt ← (voleAct653Scheme π sig spendSys).keyGen
    let (_, tr) ← ((A kt.pk (mode.exposedKey kt)).runState
      (voleAct653ConsTraceOracle π sig spendSys kt)).run ⟨kt.pk, [], [], [], []⟩
    return tr

private def projectConsState {PK SK Sig SpendProof : Type}
    (tr : VoleAct653ConsTrace PK SpendProof) :
    ACT.ConsState (voleAct653Types PK SK Sig SpendProof) where
  issued := tr.issued.map fun r => (r.ctxCred, r.amount)
  spent := tr.spends.reverse.map fun r => (r.ctxCred, r.debit)
  refunded := tr.refunded.map fun r => (r.ctxCred, r.refund)
  spentNfs := tr.spends.reverse.map fun r => (r.ctxCred, r.nf)
  pendingRef := tr.pendingRef

private structure TraceOracleInv {PK SpendProof : Type}
    (verify : VoleAct653SpendStmt PK → SpendProof → Bool)
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop where
  ver : ∀ sr ∈ tr.spends, verify (sr.toStmt tr.pk) sr.proof = true
  nodupNf : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).Nodup
  lenEq : tr.pendingRef.length = tr.spends.length
  pendingMatch : ∀ rid ctx refSt, tr.pendingRef[rid]? = some (some (ctx, refSt)) →
    ∃ hlt : rid < tr.spends.length,
      (tr.spends.get ⟨rid, hlt⟩).ctxCred = ctx ∧
      (tr.spends.get ⟨rid, hlt⟩).cNext = refSt.cNext ∧
      refSt.ctxIss = ctx
  refParent : ∀ rr ∈ tr.refunded,
    ∃ hlt : rr.rid < tr.spends.length,
      (tr.spends.get ⟨rr.rid, hlt⟩).ctxCred = rr.ctxCred ∧
      (tr.spends.get ⟨rr.rid, hlt⟩).cNext = rr.cNext
  refCleared : ∀ rr ∈ tr.refunded, tr.pendingRef[rr.rid]? = some none
  nodupRid : (tr.refunded.map fun rr => rr.rid).Nodup

private lemma traceOracle_spend_inv {PK SpendProof : Type}
    {verify : VoleAct653SpendStmt PK → SpendProof → Bool}
    {tr : VoleAct653ConsTrace PK SpendProof} (hinv : TraceOracleInv verify tr)
    {req : ActSpendRequest (FixedBytes 24) (FixedBytes 32) SpendProof}
    {ctxCred chal : FixedBytes 32}
    (hver : verify ⟨tr.pk, ctxCred, chal, req.nf, req.debit, req.cNext⟩ req.proof = true)
    (hfresh : (ctxCred, req.nf) ∉ tr.spends.map fun r => (r.ctxCred, r.nf)) :
    TraceOracleInv verify
      { tr with
        spends := tr.spends ++ [⟨ctxCred, req.nf, req.debit, req.cNext, chal, req.proof⟩]
        pendingRef := tr.pendingRef ++ [some (ctxCred, ⟨req.cNext, ctxCred⟩)] } := by
  have hlen := hinv.lenEq
  refine ⟨?_, ?_, by simp [hlen], ?_, ?_, ?_, hinv.nodupRid⟩
  · intro sr hsr
    rcases List.mem_append.mp hsr with h1 | h2
    · exact hinv.ver sr h1
    · obtain rfl := List.mem_singleton.mp h2
      exact hver
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hinv.nodupNf, List.nodup_singleton _, fun x hx y hy heq =>
      hfresh (List.mem_singleton.mp hy ▸ heq ▸ hx)⟩
  · intro rid ctx refSt hget
    by_cases hlt : rid < tr.pendingRef.length
    · rw [List.getElem?_append_left hlt] at hget
      obtain ⟨hltS, h1, h2, h3⟩ := hinv.pendingMatch rid ctx refSt hget
      exact ⟨by simp; omega,
        by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h1,
        by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h2, h3⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
      have hzero : rid - tr.pendingRef.length = 0 := by
        by_contra hnz
        rw [List.getElem?_eq_none (by simp; omega)] at hget
        cases hget
      have hridEq : rid = tr.spends.length := by omega
      simp only [hzero, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      refine ⟨by simp; omega, ?_, ?_, rfl⟩ <;> simp [List.get_eq_getElem, hridEq]
  · intro rr hrr
    obtain ⟨hltS, h1, h2⟩ := hinv.refParent rr hrr
    exact ⟨by simp; omega,
      by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h1,
      by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h2⟩
  · intro rr hrr
    obtain ⟨hltS, _, _⟩ := hinv.refParent rr hrr
    rw [List.getElem?_append_left (by omega)]
    exact hinv.refCleared rr hrr

private lemma traceOracle_refund_inv {PK SpendProof : Type}
    {verify : VoleAct653SpendStmt PK → SpendProof → Bool}
    {tr : VoleAct653ConsTrace PK SpendProof} (hinv : TraceOracleInv verify tr)
    {rid amount : ℕ} {ctxCred : FixedBytes 32}
    {refSt : ActRefundState (FixedBytes 32) (FixedBytes 32)}
    (hget : tr.pendingRef[rid]? = some (some (ctxCred, refSt)))
    (salt? : Option (FixedBytes 16)) :
    TraceOracleInv verify
      { tr with
        pendingRef := tr.pendingRef.set rid none
        refunded := match salt? with
          | none => tr.refunded
          | some salt => ⟨rid, ctxCred, amount, refSt.cNext, salt⟩ :: tr.refunded } := by
  have hltP : rid < tr.pendingRef.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  have hpend : ∀ r' c' rs', (tr.pendingRef.set rid none)[r']? = some (some (c', rs')) →
      ∃ hlt : r' < tr.spends.length,
        (tr.spends.get ⟨r', hlt⟩).ctxCred = c' ∧
        (tr.spends.get ⟨r', hlt⟩).cNext = rs'.cNext ∧ rs'.ctxIss = c' := fun r' c' rs' hg' => by
    by_cases hne : r' = rid
    · subst hne; simp [List.getElem?_set_self hltP] at hg'
    · rw [List.getElem?_set_ne (Ne.symm hne)] at hg'
      exact hinv.pendingMatch r' c' rs' hg'
  have hclrOld : ∀ rr ∈ tr.refunded, (tr.pendingRef.set rid none)[rr.rid]? = some none :=
    fun rr hrr => by
      by_cases hne : rr.rid = rid
      · rw [hne]; simp [List.getElem?_set_self hltP]
      · rw [List.getElem?_set_ne (Ne.symm hne)]; exact hinv.refCleared rr hrr
  cases salt? with
  | none =>
    exact ⟨hinv.ver, hinv.nodupNf, by simp [hinv.lenEq], hpend, hinv.refParent,
      hclrOld, hinv.nodupRid⟩
  | some salt =>
    obtain ⟨hltS, hctxS, hcNextS, _⟩ := hinv.pendingMatch rid ctxCred refSt hget
    refine ⟨hinv.ver, hinv.nodupNf, by simp [hinv.lenEq], hpend, ?_, ?_, ?_⟩
    · intro rr hrr
      rcases List.mem_cons.mp hrr with rfl | htail
      · exact ⟨hltS, hctxS, hcNextS⟩
      · exact hinv.refParent rr htail
    · intro rr hrr
      rcases List.mem_cons.mp hrr with rfl | htail
      · simp [List.getElem?_set_self hltP]
      · exact hclrOld rr htail
    · refine List.nodup_cons.mpr ⟨fun hmemRid => ?_, hinv.nodupRid⟩
      obtain ⟨rr, hrr, hridEq⟩ := List.mem_map.mp hmemRid
      have hclr := hinv.refCleared rr hrr
      rw [hridEq, hget] at hclr
      cases hclr

private lemma traceOracle_preserves_inv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (kt : ACT.KeyTriple PK PK SK) (hvk : kt.vk = kt.pk)
    (q : ACT.ConsQuery (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ConsTrace PK SpendProof)
    (hpk : tr.pk = kt.pk) (hinv : TraceOracleInv spendSys.verify tr)
    (a : ACT.consReply (voleAct653Types PK SK Sig SpendProof) q)
    (tr' : VoleAct653ConsTrace PK SpendProof)
    (hmem : (a, tr') ∈ (ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q tr)).support) :
    tr'.pk = kt.pk ∧ TraceOracleInv spendSys.verify tr' := by
  cases q with
  | issue c c₀ ctxCred =>
    dsimp only [voleAct653ConsTraceOracle] at hmem
    split_ifs at hmem with hbad
    · supp_cases hmem; exact ⟨hpk, hinv⟩
    · supp_cases hmem
      exact ⟨hpk, ⟨hinv.ver, hinv.nodupNf, hinv.lenEq, hinv.pendingMatch, hinv.refParent,
        hinv.refCleared, hinv.nodupRid⟩⟩
  | spend req ctxCred chal =>
    dsimp only [voleAct653ConsTraceOracle] at hmem
    split_ifs at hmem with hbad hdup
    · supp_cases hmem; exact ⟨hpk, hinv⟩
    · supp_cases hmem; exact ⟨hpk, hinv⟩
    · supp_cases hmem
      have hok : req.debit ≤ u64Max ∧
          spendSys.verify ⟨kt.vk, ctxCred, chal, req.nf, req.debit, req.cNext⟩
            req.proof = true := by
        simpa using hbad
      have hfresh : (ctxCred, req.nf) ∉ tr.spends.map fun r => (r.ctxCred, r.nf) := by
        simpa using hdup
      exact ⟨hpk, traceOracle_spend_inv hinv (by simpa [hpk, ← hvk] using hok.2) hfresh⟩
  | refund rid amount =>
    dsimp only [voleAct653ConsTraceOracle] at hmem
    cases hget : tr.pendingRef[rid]? with
    | none => rw [hget] at hmem; supp_cases hmem; exact ⟨hpk, hinv⟩
    | some slot =>
      cases slot with
      | none => rw [hget] at hmem; supp_cases hmem; exact ⟨hpk, hinv⟩
      | some entry =>
        rcases entry with ⟨ctxCred, refSt⟩
        rw [hget] at hmem
        split_ifs at hmem with hbad
        · supp_cases hmem
          exact ⟨hpk, traceOracle_refund_inv (amount := amount) hinv hget none⟩
        · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
          rcases hmem with ⟨salt, _, _, _, hEq⟩
          cases hEq
          exact ⟨hpk, traceOracle_refund_inv (amount := amount) hinv hget (some salt)⟩

private lemma runVoleAct653ConsTrace_project {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof)) :
    (runVoleAct653ConsTrace π sig spendSys mode A).map
        (fun tr => ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof)
          (projectConsState (SK := SK) (Sig := Sig) tr)) =
      ProbComp.eval (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A) := by
  simp only [runVoleAct653ConsTrace, ACT.consExperiment, pmf_norm, PMF.map_bind,
    ProbOracleComp.eval_runState]
  refine congrArg (PMF.bind _) (funext fun kt => ?_)
  have hstep (q : ACT.ConsQuery (voleAct653Types PK SK Sig SpendProof))
      (tr : VoleAct653ConsTrace PK SpendProof) :
      (ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q tr)).map
          (fun (a, tr') => (a, projectConsState (SK := SK) (Sig := Sig) tr')) =
        ProbComp.eval (ACT.consOracle (voleAct653Scheme π sig spendSys) kt q
          (projectConsState (SK := SK) (Sig := Sig) tr)) := by
    cases q with
    | issue c c₀ ctxCred =>
      simp only [voleAct653ConsTraceOracle, ACT.consOracle, voleAct653Scheme, projectConsState]
      by_cases hvalid : 0 < c₀ ∧ c₀ ≤ u64Max
      · simp [hvalid, pmf_norm, PMF.map_bind]
      · simp [hvalid, pmf_norm]
    | spend req ctxCred chal =>
      simp only [voleAct653ConsTraceOracle, ACT.consOracle, voleAct653Scheme, projectConsState]
      by_cases hok : (decide (req.debit ≤ u64Max) &&
          spendSys.verify ⟨kt.vk, ctxCred, chal, req.nf, req.debit, req.cNext⟩ req.proof) = true
      · have hmemEq : ((ctxCred, req.nf) ∈ tr.spends.map fun r => (r.ctxCred, r.nf)) ↔
            ((ctxCred, req.nf) ∈ tr.spends.reverse.map fun r => (r.ctxCred, r.nf)) := by
          simp [List.mem_map]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmemEq]
        by_cases hdup : (ctxCred, req.nf) ∈ tr.spends.reverse.map fun r => (r.ctxCred, r.nf)
        · simp only [hdup, decide_true, ↓reduceIte, pmf_norm, PMF.pure_map]
        · simp only [hdup, decide_false, Bool.false_eq_true, ↓reduceIte, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
            pmf_norm, PMF.pure_map]
      · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          pmf_norm, PMF.pure_map]
    | refund rid amount =>
      simp only [voleAct653ConsTraceOracle, ACT.consOracle, voleAct653Scheme, projectConsState]
      cases hget : tr.pendingRef[rid]? with
      | none => simp [pmf_norm]
      | some slot =>
        cases slot with
        | none => simp [pmf_norm]
        | some entry =>
          by_cases hle : amount ≤ u64Max
          · simp [hle, pmf_norm, PMF.map_bind]
          · simp [hle, pmf_norm]
  have hmap := ProbOracleComp.runWith_map_state
    (fun q tr => ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q tr))
    (fun q st => ProbComp.eval (ACT.consOracle (voleAct653Scheme π sig spendSys) kt q st))
    (projectConsState (SK := SK) (Sig := Sig))
    hstep (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, [], [], [], []⟩
  have hproj0 : projectConsState (SK := SK) (Sig := Sig)
      (⟨kt.pk, [], [], [], []⟩ : VoleAct653ConsTrace PK SpendProof) = ⟨[], [], [], [], []⟩ := rfl
  rw [hproj0] at hmap
  have hfin := congrArg
    (PMF.map fun p => ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof) p.2) hmap
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hfin

private lemma sumForCtx_reverse {Context : Type} [DecidableEq Context]
    (xs : List (Context × ℕ)) (ctx : Context) :
    ACT.sumForCtx xs.reverse ctx = ACT.sumForCtx xs ctx := by
  simp only [ACT.sumForCtx, List.filter_reverse, List.map_reverse, List.sum_reverse]

/-- **Concrete adaptive `ACT-CONS` security bound for `voleAct653Scheme`**:
for any adaptive adversary `A` against `ACT.consExperiment (voleAct653Scheme π sig spendSys) mode`,
its credit-conservation winning probability is bounded by the sum of `VoleVitH.WeakSimExtWin`,
UOV tag forgery, `KP800` `Tag` collision, and full `(t, r)` `KP800` `Com` collision probabilities
on `runVoleAct653ConsTrace`. -/
theorem voleAct653_consExperiment_succProbability_le {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof)) :
    let μ := runVoleAct653ConsTrace π sig spendSys mode A
    (Experiment.succProbability
        (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A) : ℝ) ≤
      (μ.toOuterMeasure {tr | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify ext []
          tr.spendOutputs}).toReal +
      (μ.toOuterMeasure {tr | VoleAct653TagForgery π sig ext tr}).toReal +
      (μ.toOuterMeasure {tr | VoleAct653TagCollision π ext tr}).toReal +
      (μ.toOuterMeasure {tr | VoleAct653ComCollision π ext tr}).toReal := by
  intro μ
  have hinv_supp : ∀ tr ∈ μ.support, TraceOracleInv spendSys.verify tr := by
    intro tr htr
    simp only [μ, runVoleAct653ConsTrace, pmf_norm, ProbOracleComp.eval_runState] at htr
    supp_cases htr with ⟨kt, hkt, ⟨_, tr'⟩, hrun, rfl⟩
    have hvk : kt.vk = kt.pk := by
      supp_cases hkt [voleAct653Scheme] with ⟨_, _, rfl⟩
      rfl
    have hinit : kt.pk = kt.pk ∧ TraceOracleInv spendSys.verify
        (⟨kt.pk, [], [], [], []⟩ : VoleAct653ConsTrace PK SpendProof) :=
      ⟨rfl, ⟨(fun _ h => nomatch h), List.nodup_nil, rfl, (fun _ _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩⟩
    exact (ProbOracleComp.runWith_invariant
      (fun q st => ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q st))
      (fun st => st.pk = kt.pk ∧ TraceOracleInv spendSys.verify st)
      (fun q st hst a st' hstep =>
        traceOracle_preserves_inv π sig spendSys kt hvk q st hst.1 hst.2 a st' hstep)
      (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, [], [], [], []⟩ hinit () tr hrun).2
  set E1 : Set (VoleAct653ConsTrace PK SpendProof) :=
    {tr | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify ext [] tr.spendOutputs}
  set E2 : Set (VoleAct653ConsTrace PK SpendProof) := {tr | VoleAct653TagForgery π sig ext tr}
  set E3 : Set (VoleAct653ConsTrace PK SpendProof) := {tr | VoleAct653TagCollision π ext tr}
  set E4 : Set (VoleAct653ConsTrace PK SpendProof) := {tr | VoleAct653ComCollision π ext tr}
  have hsub : μ.toOuterMeasure {tr | ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof)
        (projectConsState (SK := SK) (Sig := Sig) tr) = true} ≤
      μ.toOuterMeasure (E1 ∪ E2 ∪ E3 ∪ E4) := by
    refine μ.toOuterMeasure_mono fun tr ⟨hacc, hmem⟩ => ?_
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    have hinv := hinv_supp tr hmem
    simp only [ACT.consAccept, List.any_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨ctx, _, hlt⟩ := hacc
    have hcons := voleAct653_conservation_of_noBadEvents π sig spendSys.verify ext tr
      hinv.ver hinv.nodupNf hinv.refParent hinv.nodupRid h1 h2 h3 h4 ctx
    simp only [ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded, ACT.ConsState.totalSpent,
      projectConsState, List.map_reverse, sumForCtx_reverse] at hlt
    exact Nat.not_lt.mpr hcons hlt
  have hprob : (Experiment.succProbability
      (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A) : ENNReal) =
      μ.toOuterMeasure {tr | ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof)
        (projectConsState (SK := SK) (Sig := Sig) tr) = true} := by
    rw [Experiment.succProbability, Game.succProbability,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ← runVoleAct653ConsTrace_project π sig spendSys mode A,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hunion : μ.toOuterMeasure (E1 ∪ E2 ∪ E3 ∪ E4) ≤
      μ.toOuterMeasure E1 + μ.toOuterMeasure E2 + μ.toOuterMeasure E3 + μ.toOuterMeasure E4 :=
    (MeasureTheory.measure_union_le _ _).trans <| add_le_add
      ((MeasureTheory.measure_union_le _ _).trans <| add_le_add
        (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl
  have hle := hprob.le.trans (hsub.trans hunion)
  ennreal_to_real at hle
  exact hle

/-- **Composition with `VoleVitH.toOuterMeasure_weakSimExtWin_le_of_goodLine`**:
when `spendSys` is backed by a `HasBitnessConstraints` polynomial constraint system `C` whose binary
solutions decode into `VoleAct653SpendRel` witnesses and a good-line small-VOLE extractor outside
`badVith`, the `WeakSimExtWin` term of `voleAct653_consExperiment_succProbability_le` reduces
directly to `Pr[badVith]`. -/
theorem voleAct653_consExperiment_succProbability_le_of_goodLine
    {PK SK Sig SpendProof F : Type} [Field F] [CharP F 2] [Module (ZMod 2) F]
    {τ n M : ℕ} {BlockChal : Fin τ → Type}
    [∀ i, AddCommGroup (BlockChal i)] [∀ i, Module (ZMod 2) (BlockChal i)]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (W : (∀ i : Fin τ, BlockChal i) →ₗ[ZMod 2] F) (hWinj : Function.Injective W)
    (C : VoleAct653SpendStmt PK → Fin M → MvPolynomial (Fin n) F)
    (hbit : ∀ x, HasBitnessConstraints (C x))
    (decodeWit : (Fin n → ZMod 2) → VoleAct653SpendWit Sig)
    (extBits : VoleAct653SpendStmt PK → SpendProof → Option (Fin n → ZMod 2))
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof))
    (badVith : Set (VoleAct653ConsTrace PK SpendProof))
    (hrel_of_sat : ∀ x (w : Fin n → ZMod 2),
      (∀ r : Fin M, MvPolynomial.eval (fun j => zmod2ToField (w j)) (C x r) = 0) →
      VoleAct653SpendRel π sig x (decodeWit w))
    (hgood_line : ∀ tr ∈ (runVoleAct653ConsTrace π sig spendSys mode A).support, tr ∉ badVith →
      ∀ p ∈ tr.spendOutputs, spendSys.verify p.1 p.2 = true → p.1 ∉ ([] : List _) →
        ∃ (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2) (s : Fin n → F)
          (δ δ' : ∀ i : Fin τ, BlockChal i),
          δ ≠ δ' ∧
          (∀ r : Fin M, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C p.1 r) = 0) ∧
          (∀ j : Fin n, s j * W (δ + δ') = W (fun i => (u i j + corr i j) • (δ i + δ' i))) ∧
          ((∃ i : Fin τ,
              VoleAct653SpendRel π sig p.1 (decodeWit (vithCandidateWitness d u corr i))) →
            ∃ w, extBits p.1 p.2 = some w ∧ VoleAct653SpendRel π sig p.1 (decodeWit w))) :
    let μ := runVoleAct653ConsTrace π sig spendSys mode A
    let ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig) :=
      fun stmt pf => (extBits stmt pf).map decodeWit
    (Experiment.succProbability
        (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A) : ℝ) ≤
      (μ.toOuterMeasure badVith).toReal +
      (μ.toOuterMeasure {tr | VoleAct653TagForgery π sig ext tr}).toReal +
      (μ.toOuterMeasure {tr | VoleAct653TagCollision π ext tr}).toReal +
      (μ.toOuterMeasure {tr | VoleAct653ComCollision π ext tr}).toReal := by
  intro μ ext
  have hbase := voleAct653_consExperiment_succProbability_le π sig spendSys ext mode A
  have hvith := toOuterMeasure_weakSimExtWin_le_of_goodLine W hWinj C hbit
    (fun stmt w => VoleAct653SpendRel π sig stmt (decodeWit w))
    spendSys.verify (fun _ => extBits) (fun _ => []) VoleAct653ConsTrace.spendOutputs
    μ badVith hrel_of_sat hgood_line
  have hmono : (μ.toOuterMeasure {tr | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify
        ext [] tr.spendOutputs}).toReal ≤
      (μ.toOuterMeasure {tr | WeakSimExtWin (fun stmt w =>
        VoleAct653SpendRel π sig stmt (decodeWit w)) spendSys.verify extBits []
        tr.spendOutputs}).toReal := by
    have hle : μ.toOuterMeasure {tr | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify
          ext [] tr.spendOutputs} ≤
        μ.toOuterMeasure {tr | WeakSimExtWin (fun stmt w =>
          VoleAct653SpendRel π sig stmt (decodeWit w)) spendSys.verify extBits []
          tr.spendOutputs} := by
      refine MeasureTheory.measure_mono fun tr ⟨p, hp, hv, hfresh, hfail⟩ =>
        ⟨p, hp, hv, hfresh, fun ⟨w, hw, hrel⟩ => hfail ⟨decodeWit w, by simp [ext, hw], hrel⟩⟩
    ennreal_to_real at hle
    exact hle
  linarith

/-! ### Salted UOV classical-ROM bridge (`DraftUOVBridge`) -/

/-- Keyless `Commitment.Scheme` wrapper around `VoleAct.Scheme`'s `kp800ActCom π` (`16`-byte
opening `r`, `24`-byte `nf`, `16`-byte `ctx`, `ℕ`-valued credit), matching the carrier interface of
`DraftUOVBridge`. -/
@[expose] noncomputable def voleActComScheme (π : Equiv.Perm (FixedBytes 100)) :
    Crypto.Commitment.Scheme Unit (FixedBytes 24 × FixedBytes 16 × ℕ)
      (FixedBytes 32) (FixedBytes 16) where
  keyGen := pure ()
  commit _ := fun (nf, ctx, t) => do
    let r ← ProbComp.uniform (FixedBytes 16)
    return (kp800ActCom π ⟨nf, ctx, t⟩ r, r)
  verify _ := fun (nf, ctx, t) c r => decide (kp800ActCom π ⟨nf, ctx, t⟩ r = c)
  nontrivial_msg := ⟨(0, 0, 0), (0, 0, 1), by simp⟩

/-- Concrete salted-UOV classical-ROM credit-conservation instantiation for `VOLE-ACT` reusing
`DraftUOVBridge.romDraftExtractedConservation_saltedScheme_succProbability_le` with `kp800ActCom π`,
`16`-byte salt (`|Salt| = 2^128`), `45`-byte UOV target, and `u64` range bound `2^64`. -/
theorem voleAct_saltedUOV_romDraftConservation_le
    {PolicyState PK SK Preimage IssueHint : Type} [Finite Preimage]
    (π : Equiv.Perm (FixedBytes 100))
    (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK (FixedBytes 45) Preimage)
    (policy : IssuerBridge.IssuerPolicy PolicyState (FixedBytes 16) (FixedBytes 24)
      (FixedBytes 32) IssueHint)
    (A : DraftUOVBridge.ROMDraftExtractedAdversary (FixedBytes 24) (FixedBytes 16) (FixedBytes 16)
      (FixedBytes 32) PK (FixedBytes 16 × Option Preimage)
      ((FixedBytes 32 × ℕ) × FixedBytes 16) (FixedBytes 45) IssueHint)
    {q_R q_H : ℕ} (hA : DraftUOVBridge.ROMDraftExtractedCallBounded A q_R q_H) :
    let com : FixedBytes 24 → FixedBytes 16 → ℕ → FixedBytes 16 → FixedBytes 32 :=
      fun nf ctx t r => kp800ActCom π ⟨nf, ctx, t⟩ r
    let S := UOV.HashAndSign.saltedScheme (M := FixedBytes 32 × ℕ) sys (FixedBytes 16)
    Game.succProbability
        (DraftUOVBridge.romDraftExtractedConservationExperiment com S policy (2 ^ 64) A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform (FixedBytes 45))
          (UOV.HashAndSign.saltedInverter sys (FixedBytes 16) (q_H + q_R + q_R)
            (UOV.HashAndSign.romTargetForger com S
              (DraftUOVBridge.romDraftBridgeAdversary com S policy (2 ^ 64) A)))).succProbability +
      (UOV.HashAndSign.psExperimentReal sys
        (UOV.HashAndSign.saltedPSDistinguisher sys (FixedBytes 16)
          (UOV.HashAndSign.romTargetForger com S
            (DraftUOVBridge.romDraftBridgeAdversary com S policy (2 ^ 64) A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.saltedPSDistinguisher sys (FixedBytes 16)
            (UOV.HashAndSign.romTargetForger com S
              (DraftUOVBridge.romDraftBridgeAdversary com S policy (2 ^ 64) A)))) +
      ((q_R * (q_H + q_R + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * ((2 ^ 128 : ℕ) : ℝ≥0)⁻¹ +
      ((voleActComScheme π).bindingExperiment
        (UOV.HashAndSign.saltedCommitmentBindingReduction com sys
          (DraftUOVBridge.romDraftBridgeAdversary com S policy (2 ^ 64) A))).succProbability := by
  intro com S
  have h := DraftUOVBridge.romDraftExtractedConservation_saltedScheme_succProbability_le
    com (voleActComScheme π) (fun _ _ _ _ _ _ => rfl) sys policy (2 ^ 64)
    (Salt := FixedBytes 16) A hA
  have hcard : Fintype.card (FixedBytes 16) = 2 ^ 128 := by rw [FixedBytes.card]
  rwa [hcard] at h

/-! ### Sharp `FinalizeSpend` overflow edge case and mod-`2^64` ablation -/

private lemma voleAct653_reachableToken_components {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    {kt : ACT.KeyTriple PK PK SK} {ctxCred : FixedBytes 32} {bal : ℕ}
    {tok : (voleAct653Types PK SK Sig SpendProof).Token}
    (htok : (voleAct653Scheme π sig spendSys).ReachableToken kt ctxCred bal tok) :
    tok.t ≤ u64Max ∧ tok.x ≤ u64Max ∧ tok.t + tok.x = bal := by
  induction htok with
  | @of_issue c₀ pend req resp tok _ _ hc₀_le _ _ hfin =>
    change c₀ ≤ u64Max at hc₀_le
    dsimp only [voleAct653Scheme] at hfin
    split at hfin
    · cases hfin; exact ⟨Nat.zero_le _, hc₀_le, zero_add _⟩
    · cases hfin
  | @of_spend_refund bal debit refund chal tok tok' psp sreq vs sresp _ _ hfit hcap hsreq _
      href hfin ih =>
    change refund ≤ u64Max at hcap
    change debit ≤ bal ∧ debit ≤ u64Max ∧ bal - debit ≤ u64Max at hfit
    dsimp only [voleAct653Scheme] at hsreq href hfin
    split at hsreq
    · simp at hsreq
    · supp_cases hsreq
      split at href
      · simp at href
      · supp_cases href
        split at hfin
        · cases hfin
          dsimp only
          exact ⟨by omega, hcap, by omega⟩
        · cases hfin

private lemma voleAct653_reachable_step {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof}
    (hC : (voleAct653Scheme π sig spendSys).Correct)
    {kt : ACT.KeyTriple PK PK SK} {ctxCred chal : FixedBytes 32} {bal debit refund : ℕ}
    {tok : (voleAct653Types PK SK Sig SpendProof).Token}
    (hreach : (voleAct653Scheme π sig spendSys).ReachableToken kt ctxCred bal tok)
    (hd_pos : 0 < debit) (hfit : (voleAct653Scheme π sig spendSys).DebitFits bal debit)
    (hcap : (voleAct653Scheme π sig spendSys).RefundFits (bal - debit) refund) :
    ∃ tok', (voleAct653Scheme π sig spendSys).ReachableToken
      kt ctxCred (bal - debit + refund) tok' := by
  let S := voleAct653Scheme π sig spendSys
  obtain ⟨sr?, hsr?⟩ := (ProbComp.eval (S.spendReq tok kt.pk ctxCred chal debit)).support_nonempty
  obtain ⟨psp, sr, rfl⟩ := hC.spendReq_isSome hreach hd_pos hfit hsr?
  obtain ⟨vs, hver, _⟩ := hC.verifySpend_eq hreach hd_pos hfit hsr?
  have hpend : S.ReachablePendingSpend kt ctxCred (bal - debit) psp vs.refundState :=
    .intro hreach hd_pos hfit hsr? hver
  obtain ⟨ref?, href?⟩ :=
    (ProbComp.eval (S.issueRefund kt.sk vs.refundState refund)).support_nonempty
  obtain ⟨ref, rfl⟩ := hC.issueRefund_isSome hpend hcap href?
  obtain ⟨tok', hfin, _⟩ := hC.finalizeSpend_eq hpend hcap href?
  exact ⟨tok', .of_spend_refund hreach hd_pos hfit hcap hsr? hver href? hfin⟩

/-- **Overflow reachability (`src/act/tests.rs:366-448`)**: under `sig.Correct` and
`spendSys.Complete`, `voleAct653Scheme` admits an honest `ReachableToken` with `t = u64Max`,
`x = u64Max`, and total balance `2 * u64Max > u64Max` (accepted by `finalizeSpend`, matching
`Credential::balance() == None` in `vole-mole-rs`). -/
theorem voleAct653_finalizeSpend_overflow_reachable {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔ VoleAct653SpendRel π sig stmt wit)
    (ctxCred chal : FixedBytes 32) :
    ∃ kt tok,
      (voleAct653Scheme π sig spendSys).ReachableToken kt ctxCred (2 * u64Max) tok ∧
      tok.t = u64Max ∧ tok.x = u64Max ∧
      u64Max < (voleAct653Scheme π sig spendSys).balance tok := by
  have hC := voleAct653Scheme_correct π sig hSig spendSys hSpend hRel
  let S := voleAct653Scheme π sig spendSys
  obtain ⟨kt, hkt⟩ := (ProbComp.eval S.keyGen).support_nonempty
  have hposMax : 0 < u64Max := by decide
  obtain ⟨ireq?, hireq?⟩ := (ProbComp.eval (S.issueReq u64Max ctxCred)).support_nonempty
  obtain ⟨pend, ireq, rfl⟩ := hC.issueReq_isSome hposMax le_rfl hireq?
  obtain ⟨iresp?, hiresp?⟩ :=
    (ProbComp.eval (S.issueResp kt.sk ireq u64Max ctxCred)).support_nonempty
  obtain ⟨iresp, rfl⟩ := hC.issueResp_isSome hkt hposMax le_rfl hireq? hiresp?
  obtain ⟨tok₀, hfin₀, _⟩ := hC.finalizeIssue_eq hkt hposMax le_rfl hireq? hiresp?
  have hreach₀ : S.ReachableToken kt ctxCred u64Max tok₀ :=
    .of_issue hkt hposMax le_rfl hireq? hiresp? hfin₀
  have hfit₁ : S.DebitFits u64Max 1 :=
    ⟨by decide, by change 1 ≤ u64Max; decide, by change u64Max - 1 ≤ u64Max; decide⟩
  obtain ⟨tok₁, hreach₁⟩ :=
    voleAct653_reachable_step (chal := chal) hC hreach₀ Nat.zero_lt_one hfit₁
      (by change u64Max ≤ u64Max; exact le_rfl)
  have hd2_pos : 0 < u64Max - 1 := by decide
  have hfit₂ : S.DebitFits (u64Max - 1 + u64Max) (u64Max - 1) :=
    ⟨Nat.le_add_right _ _, by change u64Max - 1 ≤ u64Max; omega,
      by change u64Max - 1 + u64Max - (u64Max - 1) ≤ u64Max; omega⟩
  obtain ⟨tok₂, hreach₂'⟩ :=
    voleAct653_reachable_step (chal := chal) hC hreach₁ hd2_pos hfit₂
      (by change u64Max ≤ u64Max; exact le_rfl)
  have hreach₂ : S.ReachableToken kt ctxCred (2 * u64Max) tok₂ := by
    have heq : u64Max - 1 + u64Max - (u64Max - 1) + u64Max = 2 * u64Max := by omega
    rwa [heq] at hreach₂'
  have hcomp := voleAct653_reachableToken_components π sig spendSys hreach₂
  have hbal : S.balance tok₂ = 2 * u64Max := hC.balance_eq_of_reachable hreach₂
  exact ⟨kt, tok₂, hreach₂, by omega, by omega, by rw [hbal]; omega⟩

/-- **Exact `ChangeOverflow` boundary (`src/act/spend.rs:276-282`)**: on an overflowed token with
balance `2 * u64Max`, `DebitFits (2 * u64Max) debit` holds iff `debit = u64Max` (any smaller debit
triggers `ChangeOverflow`, while spending `u64Max` restores `t_next = u64Max`). -/
theorem voleAct653_overflow_debitFits_iff {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (debit : ℕ) :
    (voleAct653Scheme π sig spendSys).DebitFits (2 * u64Max) debit ↔ debit = u64Max := by
  change (debit ≤ 2 * u64Max ∧ debit ≤ u64Max ∧ 2 * u64Max - debit ≤ u64Max) ↔ debit = u64Max
  omega

/-- Ablated `VoleAct653SpendRel` replacing the exact `65`-bit balance check `t + x = t_next + d`
with the `64`-bit modular wraparound check `(t + x) % 2^64 = (t_next + d) % 2^64`. -/
structure VoleAct653SpendRelMod64 {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig) : Prop where
  /-- Old committed credit fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public debit fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- Wrapping `64`-bit balance check (drops bit `64`). -/
  balance_mod64 : (wit.t + wit.x) % 2 ^ 64 = (wit.tNext + stmt.debit) % 2 ^ 64
  /-- Proof-free issuance guard: initial credentials must commit `t = 0`. -/
  init_guard : wit.isInit = true → wit.t = 0
  /-- Old commitment matches squeezed `Com(t, r)[0..32]`. -/
  com_eq : voleAct653Com π wit.t wit.r = wit.c
  /-- Revealed nullifier matches squeezed `Com(t, r)[32..56]`. -/
  nf_eq : voleAct653Nf π wit.t wit.r = stmt.nf
  /-- Issuer signature verifies on salted `Tag(c, x, salt, ctx_cred, is_init)`. -/
  sig_valid : sig.verify stmt.pk
    (voleAct653Tag π wit.c wit.x wit.salt stmt.ctxCred wit.isInit) wit.s = true
  /-- New commitment matches squeezed `Com(t_next, r_next)[0..32]`. -/
  comNext_eq : voleAct653Com π wit.tNext wit.rNext = stmt.cNext

/-- Two-query `ACT-CONS` adversary exploiting a `64`-bit wrapping balance check: issues
`c = Com(0, 0)` with `c₀ = 1` (`isInit = true`), then spends `debit = 2` with `tNext = u64Max`
since `(0 + 1) % 2^64 = 1 = (u64Max + 2) % 2^64`. -/
@[expose] def mod64BalanceAblationAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleAct653SpendStmt PK → VoleAct653SpendWit Sig → ProbComp SpendProof)
    (ctxCred chal : FixedBytes 32) :
    ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof) :=
  fun pk _vk? => do
    let r : FixedBytes 24 := 0
    let c := voleAct653Com π 0 r
    let resp? ← ProbOracleComp.query
      (ACT.ConsQuery.issue (T := voleAct653Types PK SK Sig SpendProof) c 1 ctxCred)
    match resp? with
    | none => return ()
    | some resp =>
      let nf := voleAct653Nf π 0 r
      let cNext := voleAct653Com π u64Max r
      let stmt : VoleAct653SpendStmt PK := ⟨pk, ctxCred, chal, nf, 2, cNext⟩
      let wit : VoleAct653SpendWit Sig := ⟨r, 0, 1, true, resp.salt, c, resp.sig, u64Max, r⟩
      let pf ← ProbOracleComp.sample (prove stmt wit)
      let _ ← ProbOracleComp.query
        (ACT.ConsQuery.spend (T := voleAct653Types PK SK Sig SpendProof)
          ⟨nf, 2, cNext, pf⟩ ctxCred chal)
      return ()

/-- `mod64BalanceAblationAdv` makes at most `2` oracle queries (`1` `.issue` + `1` `.spend`). -/
theorem mod64BalanceAblationAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleAct653SpendStmt PK → VoleAct653SpendWit Sig → ProbComp SpendProof)
    (ctxCred chal : FixedBytes 32) (pk : PK) (vk? : Option PK) :
    (mod64BalanceAblationAdv (SK := SK) π prove ctxCred chal pk vk?).IsQueryBounded 2 := by
  dsimp only [mod64BalanceAblationAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
  cases resp? with
  | none => exact .pure () 1
  | some _ =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure () 0

/-- **Necessity of the `65`-bit balance check**: assuming `sig.Correct` and `spendSys.Complete` for
a spend system accepting `VoleAct653SpendRelMod64` (retaining `isInit`, `init_guard`, `ctx_cred`,
salt, and squeezed `nf`), `mod64BalanceAblationAdv` wins `ACT.consExperiment` with probability `1`
in `2` oracle queries. -/
theorem ablation_mod64Balance_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hMod64 : ∀ stmt wit, VoleAct653SpendRelMod64 π sig stmt wit → spendSys.rel stmt wit)
    (mode : ACT.VerifiabilityMode) (ctxCred chal : FixedBytes 32) :
    Experiment.succProbability (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode
      (mod64BalanceAblationAdv π spendSys.prove ctxCred chal)) = 1 := by
  have h1le : 1 ≤ u64Max := by decide
  have h2le : 2 ≤ u64Max := by decide
  have hmod : (0 + 1) % 2 ^ 64 = (u64Max + 2) % 2 ^ 64 := by decide
  have heval : (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode
      (mod64BalanceAblationAdv π spendSys.prove ctxCred chal)).eval = PMF.pure true := by
    simp only [ACT.consExperiment,
      show (voleAct653Scheme π sig spendSys).keyGen = (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> sig.keyGen
        from rfl, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    simp only [mod64BalanceAblationAdv, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind, pmf_norm]
    have hq1 : ((ACT.consOracle (voleAct653Scheme π sig spendSys) ⟨kp.1, kp.1, kp.2⟩
        (.issue (voleAct653Com π 0 0) 1 ctxCred)).run ⟨[], [], [], [], []⟩).eval =
        (ProbComp.uniform (FixedBytes 16)).eval.bind fun salt =>
          (sig.sign kp.2 (voleAct653Tag π (voleAct653Com π 0 0) 1 salt ctxCred true)).eval.bind
            fun s => PMF.pure (some ⟨1, salt, s⟩, ⟨[(ctxCred, 1)], [], [], [], []⟩) := by
      simp only [StateT.run, ACT.consOracle, voleAct653Scheme, Nat.zero_lt_one, h1le, and_self,
        decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    rw [hq1]
    simp only [pmf_norm, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun salt _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf hpf => ?_
    have hsigOk := hSig kp hkp _ s hs
    have hok := hSpend _ _ (hMod64 _ _
      ⟨Nat.zero_le _, h1le, le_rfl, h2le, hmod, fun _ => rfl, rfl, rfl, hsigOk, rfl⟩) pf hpf
    simp only [StateT.run, ACT.consOracle, voleAct653Scheme, h2le, decide_true, hok, Bool.and_self,
      ↓reduceIte, List.not_mem_nil, decide_false, Bool.false_eq_true, ACT.consAccept,
      ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded, ACT.ConsState.totalSpent,
      ACT.sumForCtx, List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.filter_cons,
      List.filter_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Bool.or_false, Nat.one_lt_ofNat,
      pmf_norm]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSys : PresentationSystem (VoleAct653SpendStmt Bool)
        (VoleAct653SpendWit (Bool × FixedBytes 45))
        (VoleAct653SpendWit (Bool × FixedBytes 45)) :=
      ⟨VoleAct653SpendRel π sig, fun _ wit => pure wit,
        fun stmt pf => checkVoleAct653SpendRel π sig stmt pf,
        fun _ => pure ⟨0, 0, 0, false, 0, 0, (false, 0), 0, 0⟩⟩
    ¬ (voleAct653Scheme π sig spendSys).DebitFits (2 * u64Max) 0 ∧
      (voleAct653Scheme π sig spendSys).DebitFits (2 * u64Max) u64Max ∧
      (∃ kt tok, (voleAct653Scheme π sig spendSys).ReachableToken kt 0 (2 * u64Max) tok ∧
        tok.t = u64Max ∧ tok.x = u64Max) := by
  intro rc π sig spendSys
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend : spendSys.Complete := fun stmt wit hrel pf hpf => by
    simp only [spendSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkVoleAct653SpendRel_eq_true_iff π sig stmt pf).mpr hrel
  obtain ⟨kt, tok, hr, ht, hx, _⟩ :=
    voleAct653_finalizeSpend_overflow_reachable π sig hSig spendSys hSpend (fun _ _ => Iff.rfl) 0 0
  exact ⟨by rw [voleAct653_overflow_debitFits_iff]; decide,
    (voleAct653_overflow_debitFits_iff π sig spendSys u64Max).mpr rfl, ⟨kt, tok, hr, ht, hx⟩⟩

end Cslib.Crypto.AnonymousToken.VoleAct
