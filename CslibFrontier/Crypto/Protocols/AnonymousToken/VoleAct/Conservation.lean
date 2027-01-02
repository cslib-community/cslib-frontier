/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.KP800Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.SoundnessBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Credit Conservation Bad-Event Decomposition and `FinalizeSpend` Overflow Analysis for `VOLE-ACT`

This module formalizes the deterministic credit-conservation core, an intermediate adaptive
`ACT-CONS` bad-event decomposition step for `vole-mole-rs` (`653e0e88`) `voleAct653Scheme`, and
sharp boundary results for the `FinalizeSpend` `u64` overflow edge case (`src/act/tests.rs:366-448`)
and `65`-bit vs. `64`-bit balance arithmetic (tracked in `#24661`).

## Main results

1. **Deterministic proof-free salted-tag conservation (`voleAct653_conservation_of_noBadEvents`)**:
   for any finite transcript of `u64`-bounded proof-free salted issuances, verified spends, and
   one-shot optional or delayed refunds (including intermediate overflowed tokens with
   `t + x > u64Max`), if every accepted spend extracts a witness satisfying `VoleAct653SpendRel`
   (or equivalently `∃ aux, VoleAct653SpendCircuit`), spent `(ctx, nf)` pairs are distinct, and
   there is no UOV tag forgery, no `KP800` `Tag` collision, and no full `(t, r)` `KP800` `Com`
   collision, then `totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx` for every
   `ctx : FixedBytes 32`.
2. **Collision-bridge soundness (`voleAct653TagCollision_implies_kp800Collision`,
   `voleAct653ComCollision_implies_kp800Collision`)**: because `VoleAct653TagCollision` and
   `VoleAct653ComCollision` require `VoleAct653SpendRel` together with `u64`-bounded issuance and
   refund amounts, neither bad event can be triggered by mod-`2^64` wraparound; each directly
   witnesses a genuine distinct-state `KP800` collision in `voleAct653TagValidSet` (`2^705`) or
   `voleAct653ComValidSet` (`2^256`).
3. **Intermediate adaptive `ACT.consExperiment` bad-event decomposition
   (`runVoleAct653ConsTrace_project`, `voleAct653ConsTraceOracle_preserves_inv`,
   `runVoleAct653ConsTrace_inv`, `voleAct653_consExperiment_succProbability_le`)**: couples
   `ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A` identically to an instrumented
   transcript execution `runVoleAct653ConsTrace` via `ProbOracleComp.runWith_map_state` and bounds
   its winning probability by the sum of `VoleVitH.WeakSimExtWin`, `VoleAct653TagForgery`,
   `VoleAct653TagCollision`, and `VoleAct653ComCollision` for a fixed permutation `π` and
   caller-supplied extractor `ext`. Reducing these four trace bad events to FAEST v3 VitH
   simulation extractability, UOV EUF-CMA, and `IdealPerm` remains open under `#24661`.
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

* `voleAct653_consExperiment_succProbability_le` is an intermediate bad-event decomposition step,
  not an end-to-end reduction to standard hardness assumptions: it fixes `π` and leaves `ext`
  abstract, with concrete reductions of `WeakSimExtWin`, `VoleAct653TagForgery`,
  `VoleAct653TagCollision`, and `VoleAct653ComCollision` to FAEST v3 VitH SE, UOV EUF-CMA, and
  `IdealPerm` remaining open under `#24661`.
* All bounds are finite query-bounded `ProbComp`/`PMF` inequalities without Word-RAM runtime
  certificates.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE].
-/

public section

open scoped NNReal BigOperators

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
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

/-- Bad event: an extracted valid spend witness (satisfying `VoleAct653SpendRel`, hence
`wit.x ≤ u64Max`) hits the `45`-byte `voleAct653Tag` of a `u64`-bounded issuance or refund record
on a distinct `(c, x, salt, ctx_cred, is_init)` tuple. Because cross-context collisions
(`sr.ctxCred ≠ ir.ctxCred` or `sr.ctxCred ≠ rr.ctxCred`) are allowed, wiring an `IdealPerm`
reduction targets the global `voleAct653TagValidSet` (`|Valid| = 2^705`, `~2^-95` inverse-query
term) rather than fixed-context `voleAct653TagValidSetForCtx` (`|Valid| = 2^449`). -/
@[expose] def VoleAct653TagCollision {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop :=
  ∃ sr ∈ tr.spends, ∃ wit,
    ext (sr.toStmt tr.pk) sr.proof = some wit ∧
    VoleAct653SpendRel π sig (sr.toStmt tr.pk) wit ∧
    ((∃ ir ∈ tr.issued,
        ir.amount ≤ u64Max ∧
        voleAct653Tag π wit.c wit.x wit.salt sr.ctxCred wit.isInit =
          voleAct653Tag π ir.c ir.amount ir.salt ir.ctxCred true ∧
        (wit.c, wit.x, wit.salt, sr.ctxCred, wit.isInit) ≠
          (ir.c, ir.amount, ir.salt, ir.ctxCred, true)) ∨
     (∃ rr ∈ tr.refunded,
        rr.refund ≤ u64Max ∧
        voleAct653Tag π wit.c wit.x wit.salt sr.ctxCred wit.isInit =
          voleAct653Tag π rr.cNext rr.refund rr.salt rr.ctxCred false ∧
        (wit.c, wit.x, wit.salt, sr.ctxCred, wit.isInit) ≠
          (rr.cNext, rr.refund, rr.salt, rr.ctxCred, false)))

/-- Bad event: two extracted valid spend witnesses from `tr.spends` (both satisfying
`VoleAct653SpendRel`, hence `wit₁.t, wit₂.t, wit₂.tNext ≤ u64Max`) yield distinct openings
`(t₁, r₁) ≠ (t₂, r₂)` (input/input or input/change) sharing the same `32`-byte commitment
`voleAct653Com π`. -/
@[expose] def VoleAct653ComCollision {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop :=
  ∃ sr₁ ∈ tr.spends, ∃ wit₁,
    ext (sr₁.toStmt tr.pk) sr₁.proof = some wit₁ ∧
    VoleAct653SpendRel π sig (sr₁.toStmt tr.pk) wit₁ ∧
  ∃ sr₂ ∈ tr.spends, ∃ wit₂,
    ext (sr₂.toStmt tr.pk) sr₂.proof = some wit₂ ∧
    VoleAct653SpendRel π sig (sr₂.toStmt tr.pk) wit₂ ∧
    (((wit₁.t, wit₁.r) ≠ (wit₂.t, wit₂.r) ∧
        voleAct653Com π wit₁.t wit₁.r = voleAct653Com π wit₂.t wit₂.r) ∨
     ((wit₁.t, wit₁.r) ≠ (wit₂.tNext, wit₂.rNext) ∧
        voleAct653Com π wit₁.t wit₁.r = voleAct653Com π wit₂.tNext wit₂.rNext))

/-- Collision-bridge soundness for `VoleAct653TagCollision`: any trace triggering
`VoleAct653TagCollision` witnesses two distinct valid `100`-byte `KP800` tag states in global
`voleAct653TagValidSet` (`|Valid| = 2^705`) colliding on their `45`-byte UOV target prefix (ruling
out mod-`2^64` wraparound false positives via `voleAct653Tag_inj_of_noCollision`). -/
theorem voleAct653TagCollision_implies_kp800Collision {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {tr : VoleAct653ConsTrace PK SpendProof}
    (h : VoleAct653TagCollision π sig ext tr) :
    ∃ s₁ ∈ voleAct653TagValidSet, ∃ s₂ ∈ voleAct653TagValidSet,
      s₁ ≠ s₂ ∧ (uovTargetOutputEquiv (π s₁)).1 = (uovTargetOutputEquiv (π s₂)).1 := by
  by_contra hnone
  push Not at hnone
  have hNoColl : ∀ s₁ ∈ voleAct653TagValidSet, ∀ s₂ ∈ voleAct653TagValidSet,
      (uovTargetOutputEquiv (π s₁)).1 = (uovTargetOutputEquiv (π s₂)).1 → s₁ = s₂ :=
    fun s₁ h₁ s₂ h₂ heq => by_contra fun hne => hnone s₁ h₁ s₂ h₂ hne heq
  obtain ⟨_, _, wit, _, hRel, hdisj⟩ := h
  rcases hdisj with ⟨ir, _, hirLe, htag, hne⟩ | ⟨rr, _, hrrLe, htag, hne⟩
  · obtain ⟨hc, hx, hs, hctx, hb⟩ :=
      voleAct653Tag_inj_of_noCollision hNoColl hRel.x_le hirLe htag
    exact hne (by simp only [hc, hx, hs, hctx, hb])
  · obtain ⟨hc, hx, hs, hctx, hb⟩ :=
      voleAct653Tag_inj_of_noCollision hNoColl hRel.x_le hrrLe htag
    exact hne (by simp only [hc, hx, hs, hctx, hb])

/-- Collision-bridge soundness for `VoleAct653ComCollision`: any trace triggering
`VoleAct653ComCollision` witnesses two distinct valid `100`-byte `KP800` commitment states in
`voleAct653ComValidSet` (`|Valid| = 2^256`) colliding on their `32`-byte commitment prefix (ruling
out mod-`2^64` wraparound false positives via `voleAct653Com_inj_of_noCollision`). -/
theorem voleAct653ComCollision_implies_kp800Collision {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {tr : VoleAct653ConsTrace PK SpendProof}
    (h : VoleAct653ComCollision π sig ext tr) :
    ∃ s₁ ∈ voleAct653ComValidSet, ∃ s₂ ∈ voleAct653ComValidSet,
      s₁ ≠ s₂ ∧ (kp800StateSplitEquiv (π s₁)).1 = (kp800StateSplitEquiv (π s₂)).1 := by
  by_contra hnone
  push Not at hnone
  have hNoColl : ∀ s₁ ∈ voleAct653ComValidSet, ∀ s₂ ∈ voleAct653ComValidSet,
      (kp800StateSplitEquiv (π s₁)).1 = (kp800StateSplitEquiv (π s₂)).1 → s₁ = s₂ :=
    fun s₁ h₁ s₂ h₂ heq => by_contra fun hne => hnone s₁ h₁ s₂ h₂ hne heq
  obtain ⟨_, _, wit₁, _, hRel₁, _, _, wit₂, _, hRel₂, hdisj⟩ := h
  rcases hdisj with ⟨hne, hcom⟩ | ⟨hne, hcom⟩
  · obtain ⟨ht, hr⟩ := voleAct653Com_inj_of_noCollision hNoColl hRel₁.t_le hRel₂.t_le hcom
    exact hne (Prod.ext ht hr)
  · obtain ⟨ht, hr⟩ := voleAct653Com_inj_of_noCollision hNoColl hRel₁.t_le hRel₂.tNext_le hcom
    exact hne (Prod.ext ht hr)

/-! ### Deterministic proof-free salted-tag conservation core -/

private lemma spend_match_record {PK SK Sig SpendProof : Type}
    {π : Equiv.Perm (FixedBytes 100)}
    {sig : Signature.Scheme PK SK (FixedBytes 45) Sig}
    {ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig)}
    {tr : VoleAct653ConsTrace PK SpendProof}
    (hIssBound : ∀ ir ∈ tr.issued, ir.amount ≤ u64Max)
    (hRefBound : ∀ rr ∈ tr.refunded, rr.refund ≤ u64Max)
    (hNoForge : ¬ VoleAct653TagForgery π sig ext tr)
    (hNoTagColl : ¬ VoleAct653TagCollision π sig ext tr)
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
      exact hNoTagColl ⟨tr.spends.get i, List.get_mem _ i, wit, hExt, hRel,
        Or.inl ⟨ir, hir, hIssBound ir hir, heq, hne⟩⟩
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨hc, hx, _, hctx, hb⟩ := htuple
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hir
    exact ⟨fun _ => ⟨j, hc.symm, hx.symm, hctx.symm⟩,
      fun h => absurd (hb.symm.trans h) (by decide)⟩
  · have htuple : (wit.c, wit.x, wit.salt, (tr.spends.get i).ctxCred, wit.isInit) =
        (rr.cNext, rr.refund, rr.salt, rr.ctxCred, false) := by
      by_contra hne
      exact hNoTagColl ⟨tr.spends.get i, List.get_mem _ i, wit, hExt, hRel,
        Or.inr ⟨rr, hrr, hRefBound rr hrr, heq, hne⟩⟩
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨hc, hx, _, hctx, hb⟩ := htuple
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hrr
    exact ⟨fun h => absurd (hb.symm.trans h) (by decide),
      fun _ => ⟨k, hc.symm, hx.symm, hctx.symm⟩⟩

private lemma match_spend_subset {α Sig : Type} {n : ℕ}
    {S T : Finset (Fin n)} (hTS : T ⊆ S)
    {witOf : Fin n → VoleAct653SpendWit Sig}
    {ctx : FixedBytes 32} {ctxS : Fin n → FixedBytes 32}
    (hSctx : ∀ i ∈ S, ctxS i = ctx)
    (hComInj : ∀ {i₁ i₂}, i₁ ∈ S → i₂ ∈ S → (witOf i₁).c = (witOf i₂).c → i₁ = i₂)
    (L : List α) (cOf : α → FixedBytes 32) (valOf : α → ℕ) (ctxOf : α → FixedBytes 32)
    (hMatch : ∀ i ∈ T, ∃ j : Fin L.length,
      cOf (L.get j) = (witOf i).c ∧ valOf (L.get j) = (witOf i).x ∧ ctxOf (L.get j) = ctxS i) :
    ∃ g : {i // i ∈ T} → Fin L.length,
      Function.Injective g ∧
      (∀ i, ctxOf (L.get (g i)) = ctx) ∧
      (∀ i, cOf (L.get (g i)) = (witOf i.val).c) ∧
      ∑ i ∈ T, (witOf i).x ≤ ACT.sumForCtx (L.map fun a => (ctxOf a, valOf a)) ctx := by
  classical
  let g : {i // i ∈ T} → Fin L.length := fun i => (hMatch i.val i.property).choose
  have hspec (i : {i // i ∈ T}) := (hMatch i.val i.property).choose_spec
  have hctx (i : {i // i ∈ T}) : ctxOf (L.get (g i)) = ctx :=
    (hspec i).2.2.trans (hSctx i.val (hTS i.property))
  have hinj : Function.Injective g := fun i₁ i₂ heq =>
    Subtype.ext (hComInj (hTS i₁.property) (hTS i₂.property)
      ((hspec i₁).1.symm.trans ((congrArg (fun j => cOf (L.get j)) heq).trans (hspec i₂).1)))
  refine ⟨g, hinj, hctx, fun i => (hspec i).1, ?_⟩
  rw [ACT.sumForCtx_eq_fin_sum]
  exact ACT.sum_attach_le_of_inj g (fun i => (witOf i).x) (fun j => valOf (L.get j))
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hctx i⟩) hinj
    fun i => le_of_eq (hspec i).2.1.symm

/-- **Deterministic proof-free salted-tag conservation core (`vole-mole-rs` `653e0e88`)**:
given any finite trace of `u64`-bounded issuances, verified spends, and `u64`-bounded one-shot
optional or delayed refunds (allowing intermediate overflowed tokens with `t + x > u64Max`), if
spent `(ctx, nf)` pairs are distinct and none of `WeakSimExtWin`, `VoleAct653TagForgery`,
`VoleAct653TagCollision`, or `VoleAct653ComCollision` occurs, then
`totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx` for every context `ctx`. -/
theorem voleAct653_conservation_of_noBadEvents {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (verify : VoleAct653SpendStmt PK → SpendProof → Bool)
    (ext : VoleAct653SpendStmt PK → SpendProof → Option (VoleAct653SpendWit Sig))
    (tr : VoleAct653ConsTrace PK SpendProof)
    (hVer : ∀ sr ∈ tr.spends, verify (sr.toStmt tr.pk) sr.proof = true)
    (hIssBound : ∀ ir ∈ tr.issued, ir.amount ≤ u64Max)
    (hRefBound : ∀ rr ∈ tr.refunded, rr.refund ≤ u64Max)
    (hNodupNf : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).Nodup)
    (hRefParent : ∀ rr ∈ tr.refunded,
      ∃ hlt : rr.rid < tr.spends.length,
        (tr.spends.get ⟨rr.rid, hlt⟩).ctxCred = rr.ctxCred ∧
        (tr.spends.get ⟨rr.rid, hlt⟩).cNext = rr.cNext)
    (hNodupRid : (tr.refunded.map fun rr => rr.rid).Nodup)
    (hNoSE : ¬ WeakSimExtWin (VoleAct653SpendRel π sig) verify ext [] tr.spendOutputs)
    (hNoForge : ¬ VoleAct653TagForgery π sig ext tr)
    (hNoTagColl : ¬ VoleAct653TagCollision π sig ext tr)
    (hNoComColl : ¬ VoleAct653ComCollision π sig ext tr)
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
  have hComInj {i₁ i₂} (h₁ : i₁ ∈ S) (h₂ : i₂ ∈ S) (hc : (witOf i₁).c = (witOf i₂).c) :
      i₁ = i₂ := by
    have htr : ((witOf i₁).t, (witOf i₁).r) = ((witOf i₂).t, (witOf i₂).r) := by
      by_contra hne
      exact hNoComColl ⟨tr.spends.get i₁, List.get_mem _ i₁, witOf i₁, hExtOf i₁, hRelOf i₁,
        tr.spends.get i₂, List.get_mem _ i₂, witOf i₂, hExtOf i₂, hRelOf i₂,
        Or.inl ⟨hne, (hRelOf i₁).com_eq.trans (hc.trans (hRelOf i₂).com_eq.symm)⟩⟩
    obtain ⟨ht, hr⟩ := Prod.mk.inj htr
    have hnf : (tr.spends.get i₁).nf = (tr.spends.get i₂).nf := by
      have h2 := (hRelOf i₂).nf_eq
      rw [← ht, ← hr] at h2
      exact (hRelOf i₁).nf_eq.symm.trans h2
    have hpair : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).get ⟨i₁.val, by simp⟩ =
        (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).get ⟨i₂.val, by simp⟩ := by
      have hctxEq := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      simpa only [List.get_eq_getElem, List.getElem_map] using Prod.ext hctxEq hnf
    exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hNodupNf) hpair))
  obtain ⟨_, _, _, _, hInitXLe⟩ := match_spend_subset (T := Sinit) (Finset.filter_subset _ S)
    (fun _ h => (Finset.mem_filter.mp h).2) hComInj tr.issued (·.c) (·.amount) (·.ctxCred)
    fun i hi => (spend_match_record hIssBound hRefBound hNoForge hNoTagColl (hExtOf i) (hRelOf i)).1
      (Finset.mem_filter.mp hi).2
  have hInitLe : ∑ i ∈ Sinit, ((witOf i).t + (witOf i).x) ≤ tr.totalIssued ctx := by
    have h0 : ∑ i ∈ Sinit, ((witOf i).t + (witOf i).x) = ∑ i ∈ Sinit, (witOf i).x :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hRelOf i).init_guard (Finset.mem_filter.mp hi).2, zero_add]
    exact h0.le.trans hInitXLe
  obtain ⟨gR, hgR_inj, hgR_ctx, hgR_c, hChgXLe⟩ := match_spend_subset (T := Schg)
    (Finset.filter_subset _ S) (fun _ h => (Finset.mem_filter.mp h).2) hComInj tr.refunded
    (·.cNext) (·.refund) (·.ctxCred) fun i hi =>
      (spend_match_record hIssBound hRefBound hNoForge hNoTagColl (hExtOf i) (hRelOf i)).2
        (Finset.mem_filter.mp hi).2
  change ∑ i ∈ Schg, (witOf i).x ≤ tr.totalRefunded ctx at hChgXLe
  let pOf : {i // i ∈ Schg} → Fin tr.spends.length := fun i =>
    ⟨(tr.refunded.get (gR i)).rid, (hRefParent _ (List.get_mem _ (gR i))).choose⟩
  have hChgTLe : ∑ i ∈ Schg, (witOf i).t ≤ ∑ i ∈ S, (witOf i).tNext :=
    ACT.sum_attach_le_of_inj pOf (fun i => (witOf i).t) (fun i => (witOf i).tNext)
      (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hRefParent _ (List.get_mem _ (gR i))).choose_spec.1.trans (hgR_ctx i)⟩)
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
          exact (hgR_c i).symm.trans (hRefParent _ (List.get_mem _ (gR i))).choose_spec.2.symm
        have htr : ((witOf i.val).t, (witOf i.val).r) =
            ((witOf (pOf i)).tNext, (witOf (pOf i)).rNext) := by
          by_contra hne
          exact hNoComColl ⟨tr.spends.get i.val, List.get_mem _ i.val, witOf i.val, hExtOf i.val,
            hRelOf i.val, tr.spends.get (pOf i), List.get_mem _ (pOf i), witOf (pOf i),
            hExtOf (pOf i), hRelOf (pOf i), Or.inr ⟨hne, hcom⟩⟩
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
    rw [VoleAct653ConsTrace.totalSpent, ACT.sumForCtx_eq_fin_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hRelOf i).balance_eq.symm
  omega

/-! ### Exact coupling to `ACT.consExperiment` and intermediate bad-event decomposition -/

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

/-- Forgetful projection mapping an instrumented `VoleAct653ConsTrace` to the standard
`ACT.ConsState` of `voleAct653Scheme`. -/
@[expose] def VoleAct653ConsTrace.toConsState {PK SK Sig SpendProof : Type}
    (tr : VoleAct653ConsTrace PK SpendProof) :
    ACT.ConsState (voleAct653Types PK SK Sig SpendProof) where
  issued := tr.issued.map fun r => (r.ctxCred, r.amount)
  spent := tr.spends.reverse.map fun r => (r.ctxCred, r.debit)
  refunded := tr.refunded.map fun r => (r.ctxCred, r.refund)
  spentNfs := tr.spends.reverse.map fun r => (r.ctxCred, r.nf)
  pendingRef := tr.pendingRef

/-- Invariant maintained across every transition of `voleAct653ConsTraceOracle`, recording
verification, `u64` issuance/refund bounds, nullifier uniqueness, one-shot refund handles, and
parent-spend alignment. -/
structure VoleAct653ConsTraceInv {PK SpendProof : Type}
    (verify : VoleAct653SpendStmt PK → SpendProof → Bool)
    (tr : VoleAct653ConsTrace PK SpendProof) : Prop where
  /-- Every logged spend passed `verify`. -/
  ver : ∀ sr ∈ tr.spends, verify (sr.toStmt tr.pk) sr.proof = true
  /-- Every logged issuance amount fits in `u64`. -/
  issBound : ∀ ir ∈ tr.issued, ir.amount ≤ u64Max
  /-- Every logged refund amount fits in `u64`. -/
  refBound : ∀ rr ∈ tr.refunded, rr.refund ≤ u64Max
  /-- Logged `(ctx_cred, nf)` spend pairs are pairwise distinct. -/
  nodupNf : (tr.spends.map fun sr => (sr.ctxCred, sr.nf)).Nodup
  /-- Refund handle table has the same length as `tr.spends`. -/
  lenEq : tr.pendingRef.length = tr.spends.length
  /-- Every live refund handle matches its parent spend record. -/
  pendingMatch : ∀ rid ctx refSt, tr.pendingRef[rid]? = some (some (ctx, refSt)) →
    ∃ hlt : rid < tr.spends.length,
      (tr.spends.get ⟨rid, hlt⟩).ctxCred = ctx ∧
      (tr.spends.get ⟨rid, hlt⟩).cNext = refSt.cNext ∧
      refSt.ctxIss = ctx
  /-- Every logged refund matches its parent spend record. -/
  refParent : ∀ rr ∈ tr.refunded,
    ∃ hlt : rr.rid < tr.spends.length,
      (tr.spends.get ⟨rr.rid, hlt⟩).ctxCred = rr.ctxCred ∧
      (tr.spends.get ⟨rr.rid, hlt⟩).cNext = rr.cNext
  /-- Every logged refund has already cleared its one-shot handle slot. -/
  refCleared : ∀ rr ∈ tr.refunded, tr.pendingRef[rr.rid]? = some none
  /-- Logged refund parent indices `rid` are pairwise distinct. -/
  nodupRid : (tr.refunded.map fun rr => rr.rid).Nodup

/-- Every supported step of `voleAct653ConsTraceOracle` preserves `tr.pk = kt.pk` and
`VoleAct653ConsTraceInv spendSys.verify`. -/
theorem voleAct653ConsTraceOracle_preserves_inv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (kt : ACT.KeyTriple PK PK SK) (hvk : kt.vk = kt.pk)
    (q : ACT.ConsQuery (voleAct653Types PK SK Sig SpendProof))
    (tr : VoleAct653ConsTrace PK SpendProof)
    (hpk : tr.pk = kt.pk) (hinv : VoleAct653ConsTraceInv spendSys.verify tr)
    (a : ACT.consReply (voleAct653Types PK SK Sig SpendProof) q)
    (tr' : VoleAct653ConsTrace PK SpendProof)
    (hmem : (a, tr') ∈ (ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q tr)).support) :
    tr'.pk = kt.pk ∧ VoleAct653ConsTraceInv spendSys.verify tr' := by
  cases q with
  | issue c c₀ ctxCred =>
    dsimp only [voleAct653ConsTraceOracle] at hmem
    split_ifs at hmem with hbad
    · supp_cases hmem
      exact ⟨hpk, hinv⟩
    · have hc₀ : ¬c₀ = 0 ∧ c₀ ≤ u64Max := by simpa using hbad
      supp_cases hmem
      exact ⟨hpk, ⟨hinv.ver, fun ir hir => (List.mem_cons.mp hir).elim (· ▸ hc₀.2)
        (hinv.issBound ir), hinv.refBound, hinv.nodupNf, hinv.lenEq, hinv.pendingMatch,
        hinv.refParent, hinv.refCleared, hinv.nodupRid⟩⟩
  | spend req ctxCred chal =>
    dsimp only [voleAct653ConsTraceOracle] at hmem
    split_ifs at hmem with hbad hdup
    · supp_cases hmem
      exact ⟨hpk, hinv⟩
    · supp_cases hmem
      exact ⟨hpk, hinv⟩
    · supp_cases hmem
      have hok : req.debit ≤ u64Max ∧
          spendSys.verify ⟨tr.pk, ctxCred, chal, req.nf, req.debit, req.cNext⟩
            req.proof = true := by
        simpa [hpk, ← hvk] using hbad
      have hfresh : (ctxCred, req.nf) ∉ tr.spends.map fun r => (r.ctxCred, r.nf) := by
        simpa using hdup
      have hlen := hinv.lenEq
      refine ⟨hpk, ⟨fun sr hsr => ?_, hinv.issBound, hinv.refBound, ?_, by simp [hlen],
        fun rid ctx refSt hget => ?_, fun rr hrr => ?_, fun rr hrr => ?_, hinv.nodupRid⟩⟩
      · rcases List.mem_append.mp hsr with h1 | h2
        · exact hinv.ver sr h1
        · obtain rfl := List.mem_singleton.mp h2
          exact hok.2
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hinv.nodupNf, List.nodup_singleton _,
          fun x hx y hy heq => hfresh (List.mem_singleton.mp hy ▸ heq ▸ hx)⟩
      · by_cases hlt : rid < tr.pendingRef.length
        · rw [List.getElem?_append_left hlt] at hget
          obtain ⟨hltS, h1, h2, h3⟩ := hinv.pendingMatch rid ctx refSt hget
          exact ⟨by simp [Nat.lt_succ_of_lt hltS],
            by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h1,
            by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h2, h3⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
          have hlt1 := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_singleton] at hlt1
          have hridEq : rid = tr.spends.length := by omega
          simp only [show rid - tr.pendingRef.length = 0 by omega, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hget
          obtain ⟨rfl, rfl⟩ := hget
          refine ⟨by simp [hridEq], ?_, ?_, rfl⟩ <;> simp [List.get_eq_getElem, hridEq]
      · obtain ⟨hltS, h1, h2⟩ := hinv.refParent rr hrr
        exact ⟨by simp [Nat.lt_succ_of_lt hltS],
          by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h1,
          by simpa [List.get_eq_getElem, List.getElem_append_left hltS] using h2⟩
      · obtain ⟨hltS, _, _⟩ := hinv.refParent rr hrr
        rw [List.getElem?_append_left (by omega)]
        exact hinv.refCleared rr hrr
  | refund rid amount =>
    dsimp only [voleAct653ConsTraceOracle] at hmem
    rcases hget : tr.pendingRef[rid]? with _ | _ | ⟨ctxCred, refSt⟩
    · simp only [hget, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact ⟨hmem.2 ▸ hpk, hmem.2 ▸ hinv⟩
    · simp only [hget, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact ⟨hmem.2 ▸ hpk, hmem.2 ▸ hinv⟩
    · have hltP : rid < tr.pendingRef.length := (List.getElem?_eq_some_iff.mp hget).1
      have hpend r' c' rs' (hg' : (tr.pendingRef.set rid none)[r']? = some (some (c', rs'))) := by
        rw [List.getElem?_set] at hg'
        split_ifs at hg'
        · exact nomatch hg'
        · exact hinv.pendingMatch r' c' rs' hg'
      have hclrOld rr (hrr : rr ∈ tr.refunded) :
          (tr.pendingRef.set rid none)[rr.rid]? = some none := by
        rw [List.getElem?_set]
        split_ifs
        · rfl
        · exact hinv.refCleared rr hrr
      rw [hget] at hmem
      split_ifs at hmem with hbad
      · supp_cases hmem
        exact ⟨hpk, ⟨hinv.ver, hinv.issBound, hinv.refBound, hinv.nodupNf, by simp [hinv.lenEq],
          hpend, hinv.refParent, hclrOld, hinv.nodupRid⟩⟩
      · have hle : amount ≤ u64Max := by simpa using hbad
        simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
        rcases hmem with ⟨salt, _, _, _, hEq⟩
        cases hEq
        obtain ⟨hltS, hctxS, hcNextS, _⟩ := hinv.pendingMatch rid ctxCred refSt hget
        refine ⟨hpk, ⟨hinv.ver, hinv.issBound,
          fun rr hrr => (List.mem_cons.mp hrr).elim (· ▸ hle) (hinv.refBound rr),
          hinv.nodupNf, by simp [hinv.lenEq], hpend,
          fun rr hrr => (List.mem_cons.mp hrr).elim (fun h => h.symm ▸ ⟨hltS, hctxS, hcNextS⟩)
            (hinv.refParent rr),
          fun rr hrr => (List.mem_cons.mp hrr).elim
            (fun h => h.symm ▸ List.getElem?_set_self hltP) (hclrOld rr),
          List.nodup_cons.mpr ⟨fun hmemRid => ?_, hinv.nodupRid⟩⟩⟩
        obtain ⟨rr, hrr, hridEq⟩ := List.mem_map.mp hmemRid
        have hclr := hinv.refCleared rr hrr
        rw [hridEq, hget] at hclr
        cases hclr

/-- Every trace in the support of `runVoleAct653ConsTrace` satisfies
`VoleAct653ConsTraceInv spendSys.verify`. -/
theorem runVoleAct653ConsTrace_inv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof)) :
    ∀ tr ∈ (runVoleAct653ConsTrace π sig spendSys mode A).support,
      VoleAct653ConsTraceInv spendSys.verify tr := by
  intro tr htr
  simp only [runVoleAct653ConsTrace, pmf_norm, ProbOracleComp.eval_runState] at htr
  supp_cases htr with ⟨kt, hkt, ⟨_, tr'⟩, hrun, rfl⟩
  have hvk : kt.vk = kt.pk := by
    supp_cases hkt [voleAct653Scheme] with ⟨_, _, rfl⟩
    rfl
  have hinit : kt.pk = kt.pk ∧ VoleAct653ConsTraceInv spendSys.verify
      (⟨kt.pk, [], [], [], []⟩ : VoleAct653ConsTrace PK SpendProof) :=
    ⟨rfl, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
      List.nodup_nil, rfl, (fun _ _ _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩⟩
  exact (ProbOracleComp.runWith_invariant
    (fun q st => ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q st))
    (fun st => st.pk = kt.pk ∧ VoleAct653ConsTraceInv spendSys.verify st)
    (fun q st hst a st' hstep =>
      voleAct653ConsTraceOracle_preserves_inv π sig spendSys kt hvk q st hst.1 hst.2 a st' hstep)
    (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, [], [], [], []⟩ hinit () tr hrun).2

/-- Exact coupling between `runVoleAct653ConsTrace` (projected via `toConsState` and
`ACT.consAccept`) and `ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A`. -/
theorem runVoleAct653ConsTrace_project {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (voleAct653Types PK SK Sig SpendProof)) :
    (runVoleAct653ConsTrace π sig spendSys mode A).map
        (fun tr => ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof)
          (tr.toConsState (SK := SK) (Sig := Sig))) =
      ProbComp.eval (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A) := by
  simp only [runVoleAct653ConsTrace, ACT.consExperiment, pmf_norm, PMF.map_bind,
    ProbOracleComp.eval_runState]
  refine congrArg (PMF.bind _) (funext fun kt => ?_)
  have hstep (q : ACT.ConsQuery (voleAct653Types PK SK Sig SpendProof))
      (tr : VoleAct653ConsTrace PK SpendProof) :
      (ProbComp.eval (voleAct653ConsTraceOracle π sig spendSys kt q tr)).map
          (fun (a, tr') => (a, tr'.toConsState (SK := SK) (Sig := Sig))) =
        ProbComp.eval (ACT.consOracle (voleAct653Scheme π sig spendSys) kt q
          (tr.toConsState (SK := SK) (Sig := Sig))) := by
    cases q with
    | issue c c₀ ctxCred =>
      simp only [voleAct653ConsTraceOracle, ACT.consOracle, voleAct653Scheme,
        VoleAct653ConsTrace.toConsState]
      by_cases hvalid : 0 < c₀ ∧ c₀ ≤ u64Max
      · simp [hvalid, pmf_norm, PMF.map_bind]
      · simp [hvalid, pmf_norm]
    | spend req ctxCred chal =>
      simp only [voleAct653ConsTraceOracle, ACT.consOracle, voleAct653Scheme,
        VoleAct653ConsTrace.toConsState]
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
      simp only [voleAct653ConsTraceOracle, ACT.consOracle, voleAct653Scheme,
        VoleAct653ConsTrace.toConsState]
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
    (VoleAct653ConsTrace.toConsState (SK := SK) (Sig := Sig))
    hstep (A kt.pk (mode.exposedKey kt)) ⟨kt.pk, [], [], [], []⟩
  have hproj0 : VoleAct653ConsTrace.toConsState (SK := SK) (Sig := Sig)
      (⟨kt.pk, [], [], [], []⟩ : VoleAct653ConsTrace PK SpendProof) = ⟨[], [], [], [], []⟩ := rfl
  rw [hproj0] at hmap
  have hfin := congrArg
    (PMF.map fun p => ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof) p.2) hmap
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hfin

/-- **Intermediate adaptive `ACT-CONS` bad-event decomposition step for `voleAct653Scheme`**:
for any fixed permutation `π`, caller-supplied extractor `ext`, and adaptive adversary `A` against
`ACT.consExperiment (voleAct653Scheme π sig spendSys) mode`, the winning probability is bounded by
the sum of the four trace bad-event probabilities (`VoleVitH.WeakSimExtWin`,
`VoleAct653TagForgery`, `VoleAct653TagCollision`, and `VoleAct653ComCollision`) on
`runVoleAct653ConsTrace`.

This is an intermediate bad-event decomposition step, not an end-to-end security reduction:
reducing these four trace bad events to FAEST v3 VitH simulation extractability, UOV EUF-CMA, and
`IdealPerm` collision resistance remains open under `#24661`. -/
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
      (μ.toOuterMeasure {tr | VoleAct653TagCollision π sig ext tr}).toReal +
      (μ.toOuterMeasure {tr | VoleAct653ComCollision π sig ext tr}).toReal := by
  intro μ
  set E1 : Set (VoleAct653ConsTrace PK SpendProof) :=
    {tr | WeakSimExtWin (VoleAct653SpendRel π sig) spendSys.verify ext [] tr.spendOutputs}
  set E2 : Set (VoleAct653ConsTrace PK SpendProof) := {tr | VoleAct653TagForgery π sig ext tr}
  set E3 : Set (VoleAct653ConsTrace PK SpendProof) := {tr | VoleAct653TagCollision π sig ext tr}
  set E4 : Set (VoleAct653ConsTrace PK SpendProof) := {tr | VoleAct653ComCollision π sig ext tr}
  have hsub : μ.toOuterMeasure {tr | ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof)
        (tr.toConsState (SK := SK) (Sig := Sig)) = true} ≤
      μ.toOuterMeasure (E1 ∪ E2 ∪ E3 ∪ E4) := by
    refine μ.toOuterMeasure_mono fun tr ⟨hacc, hmem⟩ => ?_
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    have hinv := runVoleAct653ConsTrace_inv π sig spendSys mode A tr hmem
    simp only [ACT.consAccept, List.any_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨ctx, _, hlt⟩ := hacc
    have hcons := voleAct653_conservation_of_noBadEvents π sig spendSys.verify ext tr
      hinv.ver hinv.issBound hinv.refBound hinv.nodupNf hinv.refParent hinv.nodupRid
      h1 h2 h3 h4 ctx
    simp only [ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded, ACT.ConsState.totalSpent,
      VoleAct653ConsTrace.toConsState, List.map_reverse, ACT.sumForCtx_reverse] at hlt
    exact Nat.not_lt.mpr hcons hlt
  have hprob : (Experiment.succProbability
      (ACT.consExperiment (voleAct653Scheme π sig spendSys) mode A) : ENNReal) =
      μ.toOuterMeasure {tr | ACT.consAccept (T := voleAct653Types PK SK Sig SpendProof)
        (tr.toConsState (SK := SK) (Sig := Sig)) = true} := by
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

/-! ### Sharp `FinalizeSpend` overflow edge case and mod-`2^64` ablation -/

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
`spendSys.Complete` (for any `spendSys` accepting `VoleAct653SpendRel`), `voleAct653Scheme` admits
an honest `ReachableToken` with `t = u64Max`, `x = u64Max`, and total balance
`2 * u64Max > u64Max` (accepted by `finalizeSpend`, matching `Credential::balance() == None` in
`vole-mole-rs`). -/
theorem voleAct653_finalizeSpend_overflow_reachable {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, VoleAct653SpendRel π sig stmt wit → spendSys.rel stmt wit)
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
    ⟨by decide, show 1 ≤ u64Max by decide, show u64Max - 1 ≤ u64Max by decide⟩
  obtain ⟨tok₁, hreach₁⟩ :=
    voleAct653_reachable_step (chal := chal) (refund := u64Max) hC hreach₀ Nat.zero_lt_one hfit₁
      (show u64Max ≤ u64Max from le_rfl)
  have hd2_pos : 0 < u64Max - 1 := by decide
  have hfit₂ : S.DebitFits (u64Max - 1 + u64Max) (u64Max - 1) :=
    ⟨Nat.le_add_right _ _, show u64Max - 1 ≤ u64Max by decide,
      show u64Max - 1 + u64Max - (u64Max - 1) ≤ u64Max by decide⟩
  obtain ⟨tok₂, hreach₂'⟩ :=
    voleAct653_reachable_step (chal := chal) (refund := u64Max) hC hreach₁ hd2_pos hfit₂
      (show u64Max ≤ u64Max from le_rfl)
  have hreach₂ : S.ReachableToken kt ctxCred (2 * u64Max) tok₂ := by
    have heq : u64Max - 1 + u64Max - (u64Max - 1) + u64Max = 2 * u64Max := by omega
    rwa [heq] at hreach₂'
  have hcomp := voleAct653_reachableToken_bounds π sig spendSys hreach₂
  have hbal : S.balance tok₂ = 2 * u64Max := hC.balance_eq_of_reachable hreach₂
  have hlt : u64Max < S.balance tok₂ := by
    rw [hbal]
    omega
  exact ⟨kt, tok₂, hreach₂, by omega, by omega, hlt⟩

/-- **Exact `ChangeOverflow` boundary (`src/act/spend.rs:276-282`)**: instantiating the generic
`ACT.Scheme` boundary at `2 * S.maxCredit` (`u64Max`), on an overflowed token with balance
`2 * u64Max`, `DebitFits (2 * u64Max) debit` holds iff `debit = u64Max` (any smaller debit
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
    voleAct653_finalizeSpend_overflow_reachable π sig hSig spendSys hSpend (fun _ _ h => h) 0 0
  have hnot0 : ¬ (voleAct653Scheme π sig spendSys).DebitFits (2 * u64Max) 0 := by
    rw [voleAct653_overflow_debitFits_iff]
    decide
  exact ⟨hnot0, (voleAct653_overflow_debitFits_iff π sig spendSys u64Max).mpr rfl,
    ⟨kt, tok, hr, ht, hx⟩⟩

private example :
    let π := Equiv.refl (FixedBytes 100)
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSysMod64 : PresentationSystem (VoleAct653SpendStmt Bool)
        (VoleAct653SpendWit (Bool × FixedBytes 45)) Unit :=
      ⟨VoleAct653SpendRelMod64 π sig, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩
    Experiment.succProbability (ACT.consExperiment (voleAct653Scheme π sig spendSysMod64) .pub
      (mod64BalanceAblationAdv π spendSysMod64.prove 0 0)) = 1 := by
  intro π sig spendSysMod64
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend : spendSysMod64.Complete := fun _ _ _ _ _ => rfl
  exact ablation_mod64Balance_cons_eq_one π sig hSig spendSysMod64 hSpend (fun _ _ h => h) .pub 0 0

end Cslib.Crypto.AnonymousToken.VoleAct
