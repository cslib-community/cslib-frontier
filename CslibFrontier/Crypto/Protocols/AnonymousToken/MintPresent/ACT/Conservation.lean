/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Credit Conservation for Generic Commit-and-Prove ACT

Proves concrete, finite-query fiscal-soundness (credit-conservation) reductions for
`Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT` against the unmodified
`Cslib.Crypto.AnonymousToken.ACT.consExperiment` in both `.pub` and `.priv` verifiability modes
and in both issuance modes:

* **Proof-free tagged issuance (`proofFreeIssue = true`):** bounded by existential signature
  unforgeability (`Signature.Scheme.eufCmaExperiment`), four-argument tag collision
  (`actTagDistinctFull`), commitment binding (`Commitment.Scheme.bindingExperiment`), and
  multi-proof spend extraction failure (`multiExtractFailExperiment`).
* **Proof-bearing issuance (`proofFreeIssue = false`):** bounded by existential signature
  unforgeability, two-argument `(c, delta)` tag collision (`actTagDistinctComDelta`), commitment
  binding over combined issuance and spend openings, multi-proof issuance extraction failure, and
  multi-proof spend extraction failure.

## Scope

All security bounds in this module are **original concrete, finite-query reduction lemmas**
(`Adv(A) ≤ ∑ Adv(B_A)`) over `ProbComp` and `ProbOracleComp` with explicit reduction programs and
explicit `IsQueryBounded` query bounds. They are **not** asymptotic PPT security theorems (no
Turing-machine runtime certificates; tracked under `#7068`). Both conservation bounds are
parameterized by caller-supplied straight-line extractors (`spendExtract`, and `issExtract` in
proof-bearing mode), retaining the extraction-failure probabilities explicitly on the right-hand
side with extractor-independent extraction adversaries (`actConsSpendExtractAdv`,
`actConsIssueExtractAdv`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ActIssueRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActRefundRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActConsTranscript`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActConsTranscript.signedPairs`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActConsTranscript.WellFormed`: split-refund
  conservation transcript representation and structural well-formedness.
* `Cslib.Crypto.AnonymousToken.MintPresent.actTagCollisionExperiment`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTagDistinctFull`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTagDistinctComDelta`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTagDistinctCom`: tag-collision experiment and
  distinction predicates.
* `Cslib.Crypto.AnonymousToken.MintPresent.actConsSignHandler`,
  `Cslib.Crypto.AnonymousToken.MintPresent.runActConsTranscript`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsSigForger`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsTagCollider`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsComBinder`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsSpendExtractAdv`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsIssueExtractAdv`: explicit conservation
  transcript runner and reduction adversaries.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.actSplitConservation_proofFree`: deterministic
  finite-transcript credit conservation in proof-free tagged issuance mode.
* `Cslib.Crypto.AnonymousToken.MintPresent.actConsSigForger_queryBound`: `actConsSigForger`
  preserves the adversary's oracle query budget `q`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actConsComBinder_credits_le`: every candidate binding
  collision emitted by `actConsComBinder` carries credits `≤ cfg.maxCredit` on both sides.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_consExperiment_succProbability_le`:
  concrete finite-query credit-conservation reduction in proof-free mode (`.pub` and `.priv`).
* `MintPresent.commitProveACT_consExperiment_proofBearing_succProbability_le`: concrete
  finite-query credit-conservation reduction in proof-bearing mode (`.pub` and `.priv`).

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`, `#proof-status`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], split-refund ACT credit conservation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Fiscal soundness / credit conservation (`ACT.consExperiment`) -/

section Conservation

variable {C : ActCarriers}

/-- Logged accepted issuance query in an `ACT-CONS` transcript. -/
structure ActIssueRecord (C : ActCarriers) where
  /-- Issuance context. -/
  ctxIss : C.Context
  /-- Issued credit amount `c₀` (`0 < c₀ ≤ maxCredit`). -/
  amount : ℕ
  /-- Submitted commitment `c`. -/
  c : C.Com
  /-- Submitted issuance proof. -/
  proof : C.IssueProof

/-- Logged accepted spend query in an `ACT-CONS` transcript (indexed by refund handle `rid`). -/
structure ActSpendRecord (C : ActCarriers) where
  /-- Verified spend statement. -/
  stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com
  /-- Accepted spend proof. -/
  proof : C.SpendProof

/-- Logged accepted one-shot refund query pointing to `spends[rid]`. -/
structure ActRefundRecord (C : ActCarriers) where
  /-- Index into `spends` of the refunded spend handle. -/
  rid : ℕ
  /-- Issuance context of `spends[rid]`. -/
  ctxIss : C.Context
  /-- Change commitment `spends[rid].stmt.cNext`. -/
  cNext : C.Com
  /-- Granted refund amount (`≤ maxCredit`). -/
  amount : ℕ

/-- Pure split-refund `ACT-CONS` transcript (reusable by both standard-model and ROM/IPM
proofs). -/
structure ActConsTranscript (C : ActCarriers) where
  /-- Accepted issuance records. -/
  issues : List (ActIssueRecord C)
  /-- Accepted spend records in `rid` order (`spends[rid]` is handle `rid`). -/
  spends : List (ActSpendRecord C)
  /-- Accepted one-shot refund records. -/
  refunds : List (ActRefundRecord C)
  /-- Remaining unconsumed refund-handle flags aligned with `spends`. -/
  pendingRef : List (Option (C.Context × ActRefundState C.Com C.Context))

/-- All `(c, attr)` pairs signed by the issuer in `tr` (issues and refunds). -/
@[expose] def ActConsTranscript.signedPairs (proofFreeIssue : Bool) (tr : ActConsTranscript C) :
    List (ActTagPair C.Com C.Context) :=
  (tr.issues.map fun i => ⟨i.c, actIssueAttr proofFreeIssue i.amount i.ctxIss⟩) ++
  (tr.refunds.map fun r => ⟨r.cNext, ⟨false, r.amount, r.ctxIss⟩⟩)

/-- Structural well-formedness of a split-refund `ACT-CONS` transcript. -/
structure ActConsTranscript.WellFormed (maxCredit : ℕ) (pk : C.PK)
    (tr : ActConsTranscript C) : Prop where
  /-- Every issued amount lies in `[1, maxCredit]`. -/
  issues_le : ∀ i ∈ tr.issues, 0 < i.amount ∧ i.amount ≤ maxCredit
  /-- Every spend statement targets `pk` and has `debit ≤ maxCredit`. -/
  spends_ok : ∀ s ∈ tr.spends, s.stmt.pk = pk ∧ s.stmt.debit ≤ maxCredit
  /-- Accepted `(ctxIss, nf)` pairs are pairwise distinct (atomic double-spend store). -/
  spentNfs_nodup : (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)).Nodup
  /-- Refund handles `rid` are pairwise distinct (one-shot refund table). -/
  refund_rids_nodup : (tr.refunds.map ActRefundRecord.rid).Nodup
  /-- Every refund points to its exact originating spend and satisfies `amount ≤ maxCredit`. -/
  refunds_match : ∀ r ∈ tr.refunds, ∃ h : r.rid < tr.spends.length,
    r.ctxIss = tr.spends[r.rid].stmt.ctxIss ∧
    r.cNext = tr.spends[r.rid].stmt.cNext ∧
    r.amount ≤ maxCredit

private lemma sumForCtx_map_eq_sum_fin {α Context : Type} [DecidableEq Context]
    (xs : List α) (f : α → Context) (g : α → ℕ) (ctx : Context) :
    ACT.sumForCtx (xs.map fun a => (f a, g a)) ctx =
      ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => f xs[i] = ctx), g xs[i] := by
  rw [Finset.sum_filter]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, ACT.sumForCtx, List.map_cons, List.filter_cons,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      at ih ⊢
    by_cases h : f a = ctx
    · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, ih]

private lemma sum_le_sum_of_exists_inj {α β : Type*}
    {s : Finset α} {t : Finset β} (f : α → ℕ) (g : β → ℕ) (rel : α → β → Prop)
    (hex : ∀ a ∈ s, ∃ b ∈ t, rel a b ∧ f a = g b)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ∀ b, rel a₁ b → rel a₂ b → a₁ = a₂) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let b₀ := (hex a₀ ha₀).choose
    let φ (a : α) : β := if h : a ∈ s then (hex a h).choose else b₀
    calc ∑ a ∈ s, f a
        = ∑ a ∈ s, g (φ a) := Finset.sum_congr rfl fun a ha => by
            obtain ⟨_, _, hfg⟩ := (hex a ha).choose_spec
            simpa only [φ, ha, ↓reduceDIte] using hfg
      _ = ∑ b ∈ s.image φ, g b := (Finset.sum_image fun a₁ ha₁ a₂ ha₂ hφ => by
            have ha₁' : a₁ ∈ s := ha₁
            have ha₂' : a₂ ∈ s := ha₂
            simp only [φ, ha₁', ha₂', ↓reduceDIte] at hφ
            obtain ⟨_, hr₁, _⟩ := (hex a₁ ha₁').choose_spec
            obtain ⟨_, hr₂, _⟩ := (hex a₂ ha₂').choose_spec
            exact hinj a₁ ha₁' a₂ ha₂' _ hr₁ (hφ ▸ hr₂)).symm
      _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun a ha => by
            obtain ⟨hbt, _, _⟩ := (hex a ha).choose_spec
            simpa only [φ, ha, ↓reduceDIte] using hbt)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _

private lemma com_inj_of_bind {pf : Bool} (cfg : ActConfig C) (pk : C.PK)
    (tr : ActConsTranscript C) (hwf : tr.WellFormed cfg.maxCredit pk)
    (wits : Fin tr.spends.length → ActSpendWit C.NfSecret C.Opening C.Com C.Sig)
    (hrel : ∀ j, ActSpendRel cfg.maxCredit pf cfg.deriveNf cfg.mint.com cfg.mint.tag
      cfg.mint.sig tr.spends[j].stmt (wits j))
    (hbind : ∀ j₁ j₂ : Fin tr.spends.length,
      cfg.mint.com.eval ⟨(wits j₁).nfSec, tr.spends[j₁].stmt.ctxIss, (wits j₁).t⟩ (wits j₁).r =
      cfg.mint.com.eval ⟨(wits j₂).nfSec, tr.spends[j₂].stmt.ctxIss, (wits j₂).t⟩ (wits j₂).r →
      (⟨(wits j₁).nfSec, tr.spends[j₁].stmt.ctxIss, (wits j₁).t⟩ : ActComMsg _ _) =
        ⟨(wits j₂).nfSec, tr.spends[j₂].stmt.ctxIss, (wits j₂).t⟩)
    {j₁ j₂ : Fin tr.spends.length} (hc : (wits j₁).c = (wits j₂).c) : j₁ = j₂ := by
  have hmsg := hbind j₁ j₂ (((hrel j₁).com_eq.trans hc).trans (hrel j₂).com_eq.symm)
  have hctx : tr.spends[j₁].stmt.ctxIss = tr.spends[j₂].stmt.ctxIss :=
    congrArg ActComMsg.ctxIss hmsg
  have hnfSec : (wits j₁).nfSec = (wits j₂).nfSec := congrArg ActComMsg.nfSec hmsg
  have hnf : tr.spends[j₁].stmt.nf = tr.spends[j₂].stmt.nf :=
    (hrel j₁).nf_eq.symm.trans ((congrArg cfg.deriveNf hnfSec).trans (hrel j₂).nf_eq)
  have heq : (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf))[j₁.val]'(by simp) =
      (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf))[j₂.val]'(by simp) := by
    simp only [List.getElem_map, Prod.mk.injEq]
    exact ⟨hctx, hnf⟩
  exact Fin.ext ((List.Nodup.getElem_inj_iff hwf.spentNfs_nodup).mp heq)

private lemma actSplitConservation_core [DecidableEq C.Context]
    (tr : ActConsTranscript C)
    (wits : Fin tr.spends.length → ActSpendWit C.NfSecret C.Opening C.Com C.Sig)
    (ctx : C.Context)
    (hcomInj : ∀ j₁ j₂ : Fin tr.spends.length, (wits j₁).c = (wits j₂).c → j₁ = j₂)
    (hbal : ∀ j, (wits j).t + (wits j).x = (wits j).tNext + tr.spends[j].stmt.debit)
    (hsrc : ∀ j : Fin tr.spends.length, tr.spends[j].stmt.ctxIss = ctx →
      (∃ k : Fin tr.issues.length, tr.issues[k].ctxIss = ctx ∧
        tr.issues[k].c = (wits j).c ∧ (wits j).t + (wits j).x = tr.issues[k].amount) ∨
      (∃ k : Fin tr.refunds.length, ∃ j' : Fin tr.spends.length,
        tr.refunds[k].ctxIss = ctx ∧ tr.refunds[k].cNext = (wits j).c ∧
        tr.spends[j'].stmt.ctxIss = ctx ∧ tr.spends[j'].stmt.cNext = (wits j).c ∧
        (wits j).t = (wits j').tNext ∧ (wits j).x = tr.refunds[k].amount)) :
    ACT.sumForCtx (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)) ctx ≤
      ACT.sumForCtx (tr.issues.map fun i => (i.ctxIss, i.amount)) ctx +
      ACT.sumForCtx (tr.refunds.map fun r => (r.ctxIss, r.amount)) ctx := by
  classical
  let J : Finset (Fin tr.spends.length) :=
    Finset.univ.filter fun j => tr.spends[j].stmt.ctxIss = ctx
  let I : Finset (Fin tr.issues.length) := Finset.univ.filter fun k => tr.issues[k].ctxIss = ctx
  let R : Finset (Fin tr.refunds.length) := Finset.univ.filter fun k => tr.refunds[k].ctxIss = ctx
  let isIss (j : Fin tr.spends.length) : Prop :=
    ∃ k : Fin tr.issues.length, tr.issues[k].ctxIss = ctx ∧
      tr.issues[k].c = (wits j).c ∧ (wits j).t + (wits j).x = tr.issues[k].amount
  let Jiss := J.filter isIss
  let Jref := J.filter fun j => ¬isIss j
  have hrefSpec (j : Fin tr.spends.length) (hj : j ∈ Jref) :=
    (hsrc j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2).resolve_left
      (Finset.mem_filter.mp hj).2
  have hsumIss : ∑ j ∈ Jiss, ((wits j).t + (wits j).x) ≤ ∑ k ∈ I, tr.issues[k].amount :=
    sum_le_sum_of_exists_inj _ _ (fun j k => tr.issues[k].c = (wits j).c)
      (fun j hj => by
        obtain ⟨k, hctx, hc, hval⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hctx⟩, hc, hval⟩)
      (fun j₁ _ j₂ _ k h₁ h₂ => hcomInj j₁ j₂ (h₁.symm.trans h₂))
  have hsumRefT : ∑ j ∈ Jref, (wits j).t ≤ ∑ j' ∈ J, (wits j').tNext :=
    sum_le_sum_of_exists_inj _ _ (fun j j' => tr.spends[j'].stmt.cNext = (wits j).c)
      (fun j hj => by
        obtain ⟨_, j', _, _, hctx', hcNext, ht, _⟩ := hrefSpec j hj
        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hctx'⟩, hcNext, ht⟩)
      (fun j₁ _ j₂ _ j' h₁ h₂ => hcomInj j₁ j₂ (h₁.symm.trans h₂))
  have hsumRefX : ∑ j ∈ Jref, (wits j).x ≤ ∑ k ∈ R, tr.refunds[k].amount :=
    sum_le_sum_of_exists_inj _ _ (fun j k => tr.refunds[k].cNext = (wits j).c)
      (fun j hj => by
        obtain ⟨k, _, hctx, hc, _, _, _, hx⟩ := hrefSpec j hj
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hctx⟩, hc, hx⟩)
      (fun j₁ _ j₂ _ k h₁ h₂ => hcomInj j₁ j₂ (h₁.symm.trans h₂))
  have hbalSum : ∑ j ∈ J, (wits j).tNext + ∑ j ∈ J, tr.spends[j].stmt.debit =
      ∑ j ∈ Jiss, ((wits j).t + (wits j).x) +
        (∑ j ∈ Jref, (wits j).t + ∑ j ∈ Jref, (wits j).x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    change ∑ j ∈ J, _ = ∑ j ∈ J.filter isIss, _ + ∑ j ∈ J.filter (fun j => ¬isIss j), _
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_congr rfl fun j _ => (hbal j).symm
  rw [sumForCtx_map_eq_sum_fin, sumForCtx_map_eq_sum_fin, sumForCtx_map_eq_sum_fin]
  change ∑ j ∈ J, tr.spends[j].stmt.debit ≤
    ∑ k ∈ I, tr.issues[k].amount + ∑ k ∈ R, tr.refunds[k].amount
  omega

/-- **Pure deterministic split-refund conservation core (proof-free mode):**
for any well-formed transcript and extracted spend witnesses satisfying `ActSpendRel`, if every
spent target lies in the signed set, `tag` has no collision on the transcript's `(c, attr)` pairs,
and `com` is message-binding on the transcript's openings, then every context `ctx` satisfies
`totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx`. (Requires no temporal ordering; handles
`debit = 0`, `t + x > maxCredit`, omitted/delayed refunds, and duplicate commitments.) -/
theorem actSplitConservation_proofFree [DecidableEq C.Context]
    (cfg : ActConfig C) (pk : C.PK)
    (tr : ActConsTranscript C) (hwf : tr.WellFormed cfg.maxCredit pk)
    (wits : Fin tr.spends.length → ActSpendWit C.NfSecret C.Opening C.Com C.Sig)
    (hrel : ∀ j, ActSpendRel cfg.maxCredit true cfg.deriveNf cfg.mint.com cfg.mint.tag
      cfg.mint.sig tr.spends[j].stmt (wits j))
    (hsigned : ∀ j,
      cfg.mint.tag (wits j).c ⟨(wits j).isInit, (wits j).x, tr.spends[j].stmt.ctxIss⟩ ∈
        (tr.signedPairs true).map fun p => cfg.mint.tag p.c p.attr)
    (htagInj : ∀ p₁ p₂,
      p₁ ∈ tr.signedPairs true →
      (∃ j, p₂ = ⟨(wits j).c, ⟨(wits j).isInit, (wits j).x, tr.spends[j].stmt.ctxIss⟩⟩) →
      cfg.mint.tag p₁.c p₁.attr = cfg.mint.tag p₂.c p₂.attr → p₁ = p₂)
    (hcomBind :
      let opens : List (OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) :=
        (List.ofFn fun j =>
          ⟨⟨(wits j).nfSec, tr.spends[j].stmt.ctxIss, (wits j).t⟩, (wits j).r⟩) ++
        (List.ofFn fun j =>
          ⟨⟨(wits j).nfSecNext, tr.spends[j].stmt.ctxIss, (wits j).tNext⟩, (wits j).rNext⟩)
      ∀ a ∈ opens, ∀ b ∈ opens,
        cfg.mint.com.eval a.msg a.opening = cfg.mint.com.eval b.msg b.opening → a.msg = b.msg)
    (ctx : C.Context) :
    ACT.sumForCtx (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)) ctx ≤
      ACT.sumForCtx (tr.issues.map fun i => (i.ctxIss, i.amount)) ctx +
      ACT.sumForCtx (tr.refunds.map fun r => (r.ctxIss, r.amount)) ctx := by
  let opens : List (OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) :=
    (List.ofFn fun i => ⟨⟨(wits i).nfSec, tr.spends[i].stmt.ctxIss, (wits i).t⟩, (wits i).r⟩) ++
    (List.ofFn fun i =>
      ⟨⟨(wits i).nfSecNext, tr.spends[i].stmt.ctxIss, (wits i).tNext⟩, (wits i).rNext⟩)
  have hmemOld (j : Fin tr.spends.length) :
      (⟨⟨(wits j).nfSec, tr.spends[j].stmt.ctxIss, (wits j).t⟩, (wits j).r⟩ :
        OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) ∈ opens :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hmemNext (j : Fin tr.spends.length) :
      (⟨⟨(wits j).nfSecNext, tr.spends[j].stmt.ctxIss, (wits j).tNext⟩, (wits j).rNext⟩ :
        OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) ∈ opens :=
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  refine actSplitConservation_core tr wits ctx
    (fun j₁ j₂ => com_inj_of_bind cfg pk tr hwf wits hrel
      (fun a b heq => hcomBind _ (hmemOld a) _ (hmemOld b) heq))
    (fun j => (hrel j).balance_eq) fun j hj => ?_
  obtain ⟨p₁, hp₁, htag⟩ := List.mem_map.mp (hsigned j)
  have hpEq := htagInj p₁ _ hp₁ ⟨j, rfl⟩ htag
  rw [hpEq] at hp₁
  rcases List.mem_append.mp hp₁ with hiss | href
  · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hiss
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [actIssueAttr, ↓reduceIte, ActTagPair.mk.injEq, ActTagAttr.mk.injEq] at heq
    obtain ⟨hc, his, hdel, hctx⟩ := heq
    have ht0 : (wits j).t = 0 := (hrel j).init_guard his.symm
    exact Or.inl ⟨⟨k, hk⟩, hctx.trans hj, hc, by simp only [Fin.getElem_fin]; omega⟩
  · obtain ⟨r, hr, heq⟩ := List.mem_map.mp href
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    simp only [ActTagPair.mk.injEq, ActTagAttr.mk.injEq] at heq
    obtain ⟨hc, _, hdel, hctxR⟩ := heq
    obtain ⟨hlt, hctx, hcNext, _⟩ := hwf.refunds_match _ hr
    let j' : Fin tr.spends.length := ⟨tr.refunds[k].rid, hlt⟩
    have hmsg := hcomBind _ (hmemOld j) _ (hmemNext j')
      (((hrel j).com_eq.trans hc.symm).trans (hcNext.trans (hrel j').comNext_eq.symm))
    exact Or.inr ⟨⟨k, hk⟩, j', hctxR.trans hj, hc, hctx.symm.trans (hctxR.trans hj),
      hcNext.symm.trans hc, congrArg ActComMsg.credit hmsg, hdel.symm⟩

/-- Tag-collision experiment parameterized by a distinction predicate `distinct` (full 4-arg
`p₁ ≠ p₂` for proof-free mode; 2-arg `(p₁.c, p₁.attr.delta) ≠ (p₂.c, p₂.attr.delta)` for
proof-bearing mode; commitment-only `p₁.c ≠ p₂.c` for non-reissue challenge binding). Always
enforces `delta ≤ maxCredit` on both sides so fixed-width credit encoding stays injective. -/
@[expose] def actTagCollisionExperiment [DecidableEq C.Target]
    (maxCredit : ℕ) (tag : C.Com → ActTagAttr C.Context → C.Target)
    (distinct : ActTagPair C.Com C.Context → ActTagPair C.Com C.Context → Bool)
    (B : ProbComp (Option (ActTagPair C.Com C.Context × ActTagPair C.Com C.Context))) :
    Experiment := do
  match ← B with
  | none => return false
  | some (p₁, p₂) =>
    return distinct p₁ p₂ &&
      decide (p₁.attr.delta ≤ maxCredit ∧ p₂.attr.delta ≤ maxCredit) &&
      decide (tag p₁.c p₁.attr = tag p₂.c p₂.attr)

/-- Full 4-argument tag distinction `(c, isInit, delta, ctxIss)` for proof-free mode. -/
@[expose] def actTagDistinctFull [DecidableEq C.Com] [DecidableEq C.Context]
    (p₁ p₂ : ActTagPair C.Com C.Context) : Bool :=
  decide (p₁ ≠ p₂)

/-- 2-argument tag distinction `(c, delta)` for proof-bearing mode (allows `tag` to ignore
`isInit` and `ctxIss`). -/
@[expose] def actTagDistinctComDelta [DecidableEq C.Com]
    (p₁ p₂ : ActTagPair C.Com C.Context) : Bool :=
  decide (p₁.c ≠ p₂.c ∨ p₁.attr.delta ≠ p₂.attr.delta)

/-- Commitment-only tag distinction `c₁ ≠ c₂` (used in non-reissue challenge binding). -/
@[expose] def actTagDistinctCom [DecidableEq C.Com]
    (p₁ p₂ : ActTagPair C.Com C.Context) : Bool :=
  decide (p₁.c ≠ p₂.c)

/-- Stateful `ACT-CONS` handler forwarding every accepted `.issue` and `.refund` signing call to
an external single-key signing oracle while recording the full `ActConsTranscript`. -/
@[expose] def actConsSignHandler [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (pk : C.PK) (q : ACT.ConsQuery (actTypes C)) :
    StateT (ActConsTranscript C) (ProbOracleComp (fun _ : C.Target => C.Sig))
      (ACT.consReply (actTypes C) q) := fun tr =>
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof) then
      pure (none, tr)
    else do
      let σ ← ProbOracleComp.query
        (cfg.mint.tag req.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss))
      return (some ⟨c₀, σ⟩, { tr with issues := ⟨ctxIss, c₀, req.c, req.proof⟩ :: tr.issues })
  | .spend req ctxIss chal =>
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩
    if !(decide (req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt req.proof) then
      pure (none, tr)
    else if decide ((ctxIss, req.nf) ∈ tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)) then
      pure (none, tr)
    else
      let rid := tr.pendingRef.length
      pure (some ⟨req.nf, req.debit, rid⟩,
        { tr with
          spends := tr.spends ++ [⟨stmt, req.proof⟩]
          pendingRef := tr.pendingRef ++ [some (ctxIss, ⟨req.cNext, ctxIss⟩)] })
  | .refund rid amount =>
    match tr.pendingRef[rid]? with
    | some (some (ctxIss, refSt)) =>
      let tr' := { tr with pendingRef := tr.pendingRef.set rid none }
      if !decide (amount ≤ cfg.maxCredit) then
        pure (none, tr')
      else do
        let σ ← ProbOracleComp.query (cfg.mint.tag refSt.cNext ⟨false, amount, refSt.ctxIss⟩)
        return (some ⟨amount, σ⟩,
          { tr' with refunds := ⟨rid, ctxIss, refSt.cNext, amount⟩ :: tr'.refunds })
    | _ => pure (none, tr)

/-- Run an `ACT-CONS` adversary locally with a fresh key pair, returning `(pk, transcript)`. -/
@[expose] def runActConsTranscript [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (actTypes C)) : ProbComp (C.PK × ActConsTranscript C) := do
  let kp ← cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some kp.1 | .priv => none
  let (_, tr) ←
    ((ProbOracleComp.simulateState (actConsSignHandler cfg kp.1) (A kp.1 vk?)).run
      ⟨[], [], [], []⟩).run (cfg.mint.sig.sign kp.2)
  return (kp.1, tr)

/-- Explicit EUF-CMA forger extracted from an `ACT-CONS` adversary. -/
@[expose] def actConsSigForger [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Signature.Forger C.PK C.Target C.Sig := fun pk => do
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let (_, tr) ←
    (ProbOracleComp.simulateState (actConsSignHandler cfg pk) (A pk vk?)).run ⟨[], [], [], []⟩
  let signedTargets :=
    (tr.signedPairs cfg.proofFreeIssue).map fun p => cfg.mint.tag p.c p.attr
  let found? := tr.spends.findSome? fun rec =>
    match spendExtract rec.stmt rec.proof with
    | none => none
    | some w =>
      let tgt := cfg.mint.tag w.c ⟨w.isInit, w.x, rec.stmt.ctxIss⟩
      if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
            cfg.mint.tag cfg.mint.sig rec.stmt w &&
          decide (tgt ∉ signedTargets) then
        some (tgt, w.s)
      else none
  return found?.getD (default, default)

/-- `actConsSigForger` makes at most `q` signing queries whenever `A` makes at most `q` oracle
queries (`.issue` and `.refund` each make at most `1`; `.spend` makes `0`). -/
theorem actConsSigForger_queryBound [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) {q : ℕ}
    (hA : ∀ pk vk?, (A pk vk?).IsQueryBounded q) (pk : C.PK) :
    (actConsSigForger cfg mode spendExtract A pk).IsQueryBounded q := by
  have hh (qu : ACT.ConsQuery (actTypes C)) (tr : ActConsTranscript C) :
      (actConsSignHandler cfg pk qu tr).IsQueryBounded 1 := by
    cases qu with
    | issue req c₀ ctxIss =>
      dsimp only [actConsSignHandler]
      split
      · exact .pure _ 1
      · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
    | spend req ctxIss chal =>
      dsimp only [actConsSignHandler]
      split
      · exact .pure _ 1
      · split <;> exact .pure _ 1
    | refund rid amount =>
      dsimp only [actConsSignHandler]
      cases hget : tr.pendingRef[rid]? with
      | none => exact .pure _ 1
      | some slot =>
        cases slot with
        | none => exact .pure _ 1
        | some entry =>
          rcases entry with ⟨ctxIss, refSt⟩
          dsimp only
          split
          · exact .pure _ 1
          · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  have hsim := ProbOracleComp.simulateState_isQueryBounded (actConsSignHandler cfg pk) hh
    (hA pk vk?) ⟨[], [], [], []⟩
  rw [Nat.one_mul] at hsim
  exact hsim.bind fun _ => .pure _ 0

/-- Explicit tag-collision reduction for `ACT-CONS` (searches signed pairs vs. valid extracted
spend tag pairs under `distinct`). -/
@[expose] def actConsTagCollider [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (distinct : ActTagPair C.Com C.Context → ActTagPair C.Com C.Context → Bool)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    ProbComp (Option (ActTagPair C.Com C.Context × ActTagPair C.Com C.Context)) := do
  let (_, tr) ← runActConsTranscript cfg mode A
  let signed := tr.signedPairs cfg.proofFreeIssue
  let spentPairs := tr.spends.filterMap fun rec =>
    match spendExtract rec.stmt rec.proof with
    | some w =>
      if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig rec.stmt w then
        some (⟨w.c, ⟨w.isInit, w.x, rec.stmt.ctxIss⟩⟩ : ActTagPair C.Com C.Context)
      else none
    | none => none
  return spentPairs.findSome? fun p₂ =>
    (signed.find? fun p₁ =>
      distinct p₁ p₂ && decide (cfg.mint.tag p₁.c p₁.attr = cfg.mint.tag p₂.c p₂.attr)).map
      fun p₁ => (p₁, p₂)

/-- Explicit `Commitment.Scheme.bindingExperiment` reduction for `ACT-CONS` (collects all valid
extracted spend openings, plus extracted issue openings when `issExtract? = some e`). -/
@[expose] def actConsComBinder [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.NfSecret] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyCtx : C.Context)
    (issExtract? : Option (ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening)))
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Unit → ProbComp (Commitment.BindingCollision
      (ActComMsg C.NfSecret C.Context) C.Com C.Opening) := fun _ => do
  let (_, tr) ← runActConsTranscript cfg mode A
  let spendOpens : List (OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) :=
    tr.spends.flatMap fun rec =>
      match spendExtract rec.stmt rec.proof with
      | some w =>
        if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
            cfg.mint.tag cfg.mint.sig rec.stmt w then
          [⟨⟨w.nfSec, rec.stmt.ctxIss, w.t⟩, w.r⟩,
           ⟨⟨w.nfSecNext, rec.stmt.ctxIss, w.tNext⟩, w.rNext⟩]
        else []
      | none => []
  let issOpens : List (OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) :=
    match issExtract? with
    | none => []
    | some ie => tr.issues.filterMap fun rec =>
        (ie ⟨rec.ctxIss, rec.amount, rec.c⟩ rec.proof).map fun iw =>
          ⟨⟨iw.nfSec, rec.ctxIss, rec.amount⟩, iw.r⟩
  match findBindingCollision cfg.mint.com.eval (issOpens ++ spendOpens) with
  | some col => return col
  | none =>
    let nf₀ ← cfg.nfSecretGen
    let r₀ ← cfg.mint.com.openSample
    let m₀ : ActComMsg C.NfSecret C.Context := ⟨nf₀, dummyCtx, 0⟩
    return ⟨cfg.mint.com.eval m₀ r₀, m₀, r₀, m₀, r₀⟩

/-! #### Transcript invariant and shared reduction lemmas -/

private structure ActConsInv (cfg : ActConfig C) (pk : C.PK) (tr : ActConsTranscript C) : Prop where
  issues_ok : ∀ i ∈ tr.issues,
    0 < i.amount ∧ i.amount ≤ cfg.maxCredit ∧
      cfg.mint.issueProof.verify ⟨i.ctxIss, i.amount, i.c⟩ i.proof = true
  spends_ok : ∀ s ∈ tr.spends,
    s.stmt.pk = pk ∧ s.stmt.debit ≤ cfg.maxCredit ∧ cfg.spendSys.verify s.stmt s.proof = true
  spentNfs_nodup : (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)).Nodup
  refund_rids_nodup : (tr.refunds.map ActRefundRecord.rid).Nodup
  refunds_match : ∀ r ∈ tr.refunds, ∃ h : r.rid < tr.spends.length,
    r.ctxIss = tr.spends[r.rid].stmt.ctxIss ∧
    r.cNext = tr.spends[r.rid].stmt.cNext ∧
    r.amount ≤ cfg.maxCredit

private lemma ActConsInv.toWellFormed {cfg : ActConfig C} {pk : C.PK} {tr : ActConsTranscript C}
    (h : ActConsInv cfg pk tr) : tr.WellFormed cfg.maxCredit pk where
  issues_le i hi :=
    let ⟨hpos, hle, _⟩ := h.issues_ok i hi
    ⟨hpos, hle⟩
  spends_ok s hs :=
    let ⟨hpk, hle, _⟩ := h.spends_ok s hs
    ⟨hpk, hle⟩
  spentNfs_nodup := h.spentNfs_nodup
  refund_rids_nodup := h.refund_rids_nodup
  refunds_match := h.refunds_match

private structure ActConsRefundInv (cfg : ActConfig C) (tr : ActConsTranscript C) : Prop where
  refund_rids_nodup : (tr.refunds.map ActRefundRecord.rid).Nodup
  refunds_match : ∀ r ∈ tr.refunds, ∃ h : r.rid < tr.spends.length,
    r.ctxIss = tr.spends[r.rid].stmt.ctxIss ∧
    r.cNext = tr.spends[r.rid].stmt.cNext ∧
    r.amount ≤ cfg.maxCredit
  pendingRef_len : tr.pendingRef.length = tr.spends.length
  pendingRef_ok : ∀ (rid : ℕ) (e : C.Context × ActRefundState C.Com C.Context),
    tr.pendingRef[rid]? = some (some e) →
    ∃ h : rid < tr.spends.length,
      e = (tr.spends[rid].stmt.ctxIss,
        ⟨tr.spends[rid].stmt.cNext, tr.spends[rid].stmt.ctxIss⟩) ∧
      rid ∉ tr.refunds.map ActRefundRecord.rid

private structure ActConsSignInv (cfg : ActConfig C) (pk : C.PK)
    (st : ActConsTranscript C × List (C.Target × C.Sig)) : Prop where
  issues_ok : ∀ i ∈ st.1.issues,
    0 < i.amount ∧ i.amount ≤ cfg.maxCredit ∧
      cfg.mint.issueProof.verify ⟨i.ctxIss, i.amount, i.c⟩ i.proof = true
  spends_ok : ∀ s ∈ st.1.spends,
    s.stmt.pk = pk ∧ s.stmt.debit ≤ cfg.maxCredit ∧ cfg.spendSys.verify s.stmt s.proof = true
  spentNfs_nodup : (st.1.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)).Nodup
  log_iff : ∀ tgt, tgt ∈ st.2.map Prod.fst ↔
    tgt ∈ (st.1.signedPairs cfg.proofFreeIssue).map fun p => cfg.mint.tag p.c p.attr

private def actConsLogO (cfg : ActConfig C) (sk : C.SK) :
    C.Target → StateT (List (C.Target × C.Sig)) ProbComp C.Sig :=
  fun q log => (fun σ => (σ, log ++ [(q, σ)])) <$> cfg.mint.sig.sign sk q

private noncomputable def actConsJointOracle [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (kp : C.PK × C.SK) (q : ACT.ConsQuery (actTypes C))
    (st : ActConsTranscript C × List (C.Target × C.Sig)) :
    PMF (ACT.consReply (actTypes C) q × (ActConsTranscript C × List (C.Target × C.Sig))) :=
  (ProbComp.eval (((actConsSignHandler cfg kp.1 q st.1).runState
      (actConsLogO cfg kp.2)).run st.2)).map
    fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')

private lemma actConsJoint_pure (cfg : ActConfig C) (sk : C.SK)
    {α : Type} (x : α × ActConsTranscript C) (l : List (C.Target × C.Sig)) :
    (ProbComp.eval (((pure x : ProbOracleComp _ _).runState (actConsLogO cfg sk)).run l)).map
      (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) = PMF.pure (x.1, x.2, l) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]

private lemma actConsJoint_query (cfg : ActConfig C) (sk : C.SK)
    {α : Type} (tgt : C.Target) (f : C.Sig → α × ActConsTranscript C)
    (l : List (C.Target × C.Sig)) :
    (ProbComp.eval (((ProbOracleComp.query tgt >>= fun σ => pure (f σ)).runState
        (actConsLogO cfg sk)).run l)).map (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      (ProbComp.eval (cfg.mint.sig.sign sk tgt)).map
        fun σ => ((f σ).1, (f σ).2, l ++ [(tgt, σ)]) := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, actConsLogO, PMF.map, pmf_norm]

private lemma mem_support_actConsJoint_pure {α : Type} {cfg : ActConfig C} {sk : C.SK}
    {x : α × ActConsTranscript C} {l : List (C.Target × C.Sig)}
    {a : α} {st' : ActConsTranscript C × List (C.Target × C.Sig)}
    (h : (a, st') ∈ ((ProbComp.eval (((pure x : ProbOracleComp _ _).runState
        (actConsLogO cfg sk)).run l)).map fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')).support) :
    st' = (x.2, l) := by
  rw [actConsJoint_pure, PMF.mem_support_pure_iff] at h
  exact congrArg Prod.snd h

private lemma mem_support_actConsJoint_query {α : Type} {cfg : ActConfig C} {sk : C.SK}
    {tgt : C.Target} {f : C.Sig → α × ActConsTranscript C} {l : List (C.Target × C.Sig)}
    {a : α} {st' : ActConsTranscript C × List (C.Target × C.Sig)}
    (h : (a, st') ∈ ((ProbComp.eval (((ProbOracleComp.query tgt >>= fun σ => pure (f σ)).runState
        (actConsLogO cfg sk)).run l)).map fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')).support) :
    ∃ σ, st' = ((f σ).2, l ++ [(tgt, σ)]) := by
  rw [actConsJoint_query, PMF.mem_support_map_iff] at h
  obtain ⟨σ, _, hEq⟩ := h
  exact ⟨σ, congrArg Prod.snd hEq.symm⟩

private lemma actConsJointOracle_proj [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (kp : C.PK × C.SK) (q : ACT.ConsQuery (actTypes C))
    (st : ActConsTranscript C × List (C.Target × C.Sig)) :
    (actConsJointOracle cfg kp q st).map (fun ⟨a, s, _⟩ => (a, s)) =
      ProbComp.eval (((actConsSignHandler cfg kp.1 q).run st.1).run (cfg.mint.sig.sign kp.2)) := by
  rcases st with ⟨tr, log⟩
  dsimp only [actConsJointOracle]
  change (PMF.map (fun ⟨a, s, _⟩ => (a, s)) (PMF.map (fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t'))
      (((actConsSignHandler cfg kp.1 q tr).runState (actConsLogO cfg kp.2)).run log).eval)) =
    ((actConsSignHandler cfg kp.1 q tr).run (cfg.mint.sig.sign kp.2)).eval
  cases q with
  | issue req c₀ ctxIss =>
    dsimp only [actConsSignHandler]
    split
    · rw [actConsJoint_pure]
      simp only [ProbOracleComp.run_pure, pmf_norm]
    · rw [actConsJoint_query, PMF.map_comp]
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
        PMF.map, pmf_norm]
  | spend req ctxIss chal =>
    dsimp only [actConsSignHandler]
    split
    · rw [actConsJoint_pure]
      simp only [ProbOracleComp.run_pure, pmf_norm]
    · split <;> (rw [actConsJoint_pure]; simp only [ProbOracleComp.run_pure, pmf_norm])
  | refund rid amount =>
    dsimp only [actConsSignHandler]
    split
    · split
      · rw [actConsJoint_pure]
        simp only [ProbOracleComp.run_pure, pmf_norm]
      · rw [actConsJoint_query, PMF.map_comp]
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
          PMF.map, pmf_norm]
    · rw [actConsJoint_pure]
      simp only [ProbOracleComp.run_pure, pmf_norm]

private lemma actConsRefundInv_step [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (kp : C.PK × C.SK) (q : ACT.ConsQuery (actTypes C))
    (st : ActConsTranscript C × List (C.Target × C.Sig)) (hinv : ActConsRefundInv cfg st.1)
    (a : ACT.consReply (actTypes C) q) (st' : ActConsTranscript C × List (C.Target × C.Sig))
    (hstep : (a, st') ∈ (actConsJointOracle cfg kp q st).support) :
    ActConsRefundInv cfg st'.1 := by
  rcases st with ⟨s, l⟩
  dsimp only at hinv
  cases q <;> dsimp only [actConsJointOracle, actConsSignHandler] at hstep
  · split at hstep
    · exact (congrArg Prod.fst (mem_support_actConsJoint_pure hstep)) ▸ hinv
    · obtain ⟨_, rfl⟩ := mem_support_actConsJoint_query hstep
      exact ⟨hinv.refund_rids_nodup, hinv.refunds_match, hinv.pendingRef_len, hinv.pendingRef_ok⟩
  · split at hstep
    · exact (congrArg Prod.fst (mem_support_actConsJoint_pure hstep)) ▸ hinv
    · split at hstep
      · exact (congrArg Prod.fst (mem_support_actConsJoint_pure hstep)) ▸ hinv
      · rw [mem_support_actConsJoint_pure hstep]
        refine ⟨hinv.refund_rids_nodup, fun r hr => ?_,
          by simp only [List.length_append, List.length_singleton, hinv.pendingRef_len],
          fun rid e hg => ?_⟩
        · obtain ⟨hlt, hctx, hcn, ha⟩ := hinv.refunds_match r hr
          exact ⟨List.length_append .. ▸ Nat.lt_succ_of_lt hlt,
            by simpa only [List.getElem_append_left hlt] using hctx,
            by simpa only [List.getElem_append_left hlt] using hcn, ha⟩
        · rcases lt_or_ge rid s.pendingRef.length with hlt | hge
          · obtain ⟨hl', heq, hno⟩ := hinv.pendingRef_ok rid e (List.getElem?_append_left hlt ▸ hg)
            exact ⟨List.length_append .. ▸ Nat.lt_succ_of_lt hl',
              by simpa only [List.getElem_append_left hl'] using heq, hno⟩
          · rcases eq_or_lt_of_le hge with rfl | hgt
            · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] at hg
              exact ⟨List.length_append .. ▸ hinv.pendingRef_len ▸ Nat.lt_succ_self _,
                by simpa only [hinv.pendingRef_len, List.getElem_append_right le_rfl,
                  Nat.sub_self, List.getElem_cons_zero] using Option.some.inj hg.symm,
                fun hm => let ⟨r, hr, hreq⟩ := List.mem_map.mp hm
                  Nat.ne_of_lt (hinv.refunds_match r hr).1 (hinv.pendingRef_len ▸ hreq)⟩
            · rw [List.getElem?_eq_none (by
                  simpa only [List.length_append, List.length_singleton] using
                    Nat.succ_le_of_lt hgt)] at hg
              cases hg
  · rename_i rid amount
    split at hstep
    · rename_i ctxIss refSt hget
      obtain ⟨hlt, heq, hnot⟩ := hinv.pendingRef_ok rid _ hget
      cases heq
      have hpend {r' e} (hg : (s.pendingRef.set rid none)[r']? = some (some e)) :
          r' ≠ rid ∧ s.pendingRef[r']? = some (some e) := by
        rcases eq_or_ne r' rid with rfl | hne
        · cases List.getElem?_set_self (hinv.pendingRef_len.symm ▸ hlt) ▸ hg
        · exact ⟨hne, List.getElem?_set_ne (Ne.symm hne) ▸ hg⟩
      split at hstep
      · rw [mem_support_actConsJoint_pure hstep]
        exact ⟨hinv.refund_rids_nodup, hinv.refunds_match,
          by simp only [List.length_set, hinv.pendingRef_len],
          fun r' e hg => hinv.pendingRef_ok r' e (hpend hg).2⟩
      · rename_i ha
        simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at ha
        obtain ⟨_, rfl⟩ := mem_support_actConsJoint_query hstep
        exact ⟨List.nodup_cons.mpr ⟨hnot, hinv.refund_rids_nodup⟩,
          fun r hr => (List.mem_cons.mp hr).elim (fun h => match r, h with
            | _, rfl => ⟨hlt, rfl, rfl, ha⟩) (hinv.refunds_match r),
          by simp only [List.length_set, hinv.pendingRef_len], fun r' e hg =>
            let ⟨hl', he', hno'⟩ := hinv.pendingRef_ok r' e (hpend hg).2
            ⟨hl', he', List.mem_cons.not.mpr (not_or.mpr ⟨(hpend hg).1, hno'⟩)⟩⟩
    · exact (congrArg Prod.fst (mem_support_actConsJoint_pure hstep)) ▸ hinv

private lemma actConsSignInv_step [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (kp : C.PK × C.SK) (q : ACT.ConsQuery (actTypes C))
    (st : ActConsTranscript C × List (C.Target × C.Sig))
    (href : ActConsRefundInv cfg st.1) (hst : ActConsSignInv cfg kp.1 st)
    (a : ACT.consReply (actTypes C) q) (st' : ActConsTranscript C × List (C.Target × C.Sig))
    (hstep : (a, st') ∈ (actConsJointOracle cfg kp q st).support) :
    ActConsSignInv cfg kp.1 st' := by
  rcases st with ⟨s, l⟩
  dsimp only [actConsJointOracle] at hstep
  cases q with
  | issue req c₀ ctxIss =>
    dsimp only [actConsSignHandler] at hstep
    split at hstep
    · exact (mem_support_actConsJoint_pure hstep) ▸ hst
    · rename_i hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hpos, hle⟩, _⟩, hver⟩ := hc
      obtain ⟨_, rfl⟩ := mem_support_actConsJoint_query hstep
      refine ⟨fun i hi => (List.mem_cons.mp hi).elim (fun h => h ▸ ⟨hpos, hle, hver⟩)
        (hst.issues_ok i), hst.spends_ok, hst.spentNfs_nodup, fun t => ?_⟩
      simp only [hst.log_iff t, ActConsTranscript.signedPairs, List.map_append, List.map_cons,
        List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto
  | spend req ctxIss chal =>
    dsimp only [actConsSignHandler] at hstep
    split at hstep
    · exact (mem_support_actConsJoint_pure hstep) ▸ hst
    · rename_i hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
      split at hstep
      · exact (mem_support_actConsJoint_pure hstep) ▸ hst
      · rename_i hnf
        simp only [decide_eq_true_eq] at hnf
        rw [mem_support_actConsJoint_pure hstep]
        refine ⟨hst.issues_ok, fun r hr => (List.mem_append.mp hr).elim (hst.spends_ok r)
          (fun h => List.mem_singleton.mp h ▸ ⟨rfl, hc.1, hc.2⟩), ?_, hst.log_iff⟩
        rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hst.spentNfs_nodup, List.nodup_singleton _, fun x hx y hy h =>
          hnf ((List.mem_singleton.mp hy ▸ h) ▸ hx)⟩
  | refund rid amount =>
    dsimp only [actConsSignHandler] at hstep
    split at hstep
    · rename_i ctxIss refSt hget
      obtain ⟨_, heq, _⟩ := href.pendingRef_ok rid _ hget
      obtain ⟨hctx, hrf⟩ := Prod.mk.inj heq
      split at hstep
      · rw [mem_support_actConsJoint_pure hstep]
        exact ⟨hst.issues_ok, hst.spends_ok, hst.spentNfs_nodup, hst.log_iff⟩
      · obtain ⟨_, rfl⟩ := mem_support_actConsJoint_query hstep
        refine ⟨hst.issues_ok, hst.spends_ok, hst.spentNfs_nodup, fun t => ?_⟩
        have hctxEq : refSt.ctxIss = ctxIss := by rw [hrf, hctx]
        simp only [hst.log_iff t, ActConsTranscript.signedPairs, List.map_append, List.map_cons,
          List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hctxEq]
        tauto
    · exact (mem_support_actConsJoint_pure hstep) ▸ hst

private lemma actConsJoint_runWith_proj [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (kp : C.PK × C.SK) (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (actTypes C)) :
    (ProbOracleComp.runWith (actConsJointOracle cfg kp)
        (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
        (⟨[], [], [], []⟩, [])).map (fun ⟨a, s'⟩ => (a, s'.1)) =
      ProbOracleComp.runWith
        (fun q tr => ProbComp.eval (((actConsSignHandler cfg kp.1 q).run tr).run
          (cfg.mint.sig.sign kp.2)))
        (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
        ⟨[], [], [], []⟩ :=
  ProbOracleComp.runWith_map_state (actConsJointOracle cfg kp) _ Prod.fst
    (actConsJointOracle_proj cfg kp) _ _

private lemma actConsTranscript_inv [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (A : ACT.ConsAdversary (actTypes C)) :
    ∀ x ∈ (ProbComp.eval (runActConsTranscript cfg mode A)).support,
      ActConsInv cfg x.1 x.2 := by
  rintro ⟨pk, tr⟩ hmem
  supp_cases hmem [runActConsTranscript, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState] with ⟨kp, _, ⟨u, tr'⟩, hrun, rfl, rfl⟩
  rw [← actConsJoint_runWith_proj cfg kp mode A, PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨u', st'⟩, hst', hEq⟩ := hrun
  cases hEq
  have hemp : ActConsRefundInv cfg ⟨[], [], [], []⟩ ∧
      ActConsSignInv cfg kp.1 (⟨[], [], [], []⟩, []) :=
    ⟨⟨List.nodup_nil, (fun _ h => nomatch h), rfl, fun _ _ h => by cases h⟩,
     ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil, fun _ => Iff.rfl⟩⟩
  obtain ⟨href, hsign⟩ := ProbOracleComp.runWith_invariant (actConsJointOracle cfg kp)
    (fun st => ActConsRefundInv cfg st.1 ∧ ActConsSignInv cfg kp.1 st)
    (fun q st ⟨hr, hs⟩ a st' hstep =>
      ⟨actConsRefundInv_step cfg kp q st hr a st' hstep,
       actConsSignInv_step cfg kp q st hr hs a st' hstep⟩)
    _ _ hemp u st' hst'
  exact ⟨hsign.issues_ok, hsign.spends_ok, hsign.spentNfs_nodup,
    href.refund_rids_nodup, href.refunds_match⟩

private def allOpens [DecidableEq C.Nullifier] [DecidableEq C.Com] (cfg : ActConfig C)
    (issExtract? : Option (ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening)))
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (tr : ActConsTranscript C) : List (OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening) :=
  (match issExtract? with
    | none => []
    | some ie => tr.issues.filterMap fun rec =>
        (ie ⟨rec.ctxIss, rec.amount, rec.c⟩ rec.proof).map fun iw =>
          ⟨⟨iw.nfSec, rec.ctxIss, rec.amount⟩, iw.r⟩) ++
  (tr.spends.flatMap fun rec =>
    match spendExtract rec.stmt rec.proof with
    | some w =>
      if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig rec.stmt w then
        [⟨⟨w.nfSec, rec.stmt.ctxIss, w.t⟩, w.r⟩,
         ⟨⟨w.nfSecNext, rec.stmt.ctxIss, w.tNext⟩, w.rNext⟩]
      else []
    | none => [])

/-- Every `BindingCollision` in the support of `actConsComBinder` carries credits `≤ cfg.maxCredit`
on both sides (so fixed-width credit encoding preserves `msg₀ ≠ msg₁`). -/
theorem actConsComBinder_credits_le [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.NfSecret] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyCtx : C.Context)
    (issExtract? : Option (ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening)))
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C))
    {col : Commitment.BindingCollision (ActComMsg C.NfSecret C.Context) C.Com C.Opening}
    (hmem : col ∈ (ProbComp.eval
      (actConsComBinder cfg mode dummyCtx issExtract? spendExtract A ())).support) :
    col.msg₀.credit ≤ cfg.maxCredit ∧ col.msg₁.credit ≤ cfg.maxCredit := by
  supp_cases hmem [actConsComBinder] with ⟨res, hres, hpost⟩
  have hinv := actConsTranscript_inv cfg mode A res hres
  have hall (o : OpenedMsg (ActComMsg C.NfSecret C.Context) C.Opening)
      (ho : o ∈ allOpens cfg issExtract? spendExtract res.2) :
      o.msg.credit ≤ cfg.maxCredit := by
    rcases List.mem_append.mp ho with hi | hs
    · cases issExtract? with
      | none => exact nomatch hi
      | some ie =>
        obtain ⟨rec, hrec, hmap⟩ := List.mem_filterMap.mp hi
        cases hopt : ie ⟨rec.ctxIss, rec.amount, rec.c⟩ rec.proof with
        | none => simp only [hopt, Option.map_none, reduceCtorEq] at hmap
        | some iw =>
          simp only [hopt, Option.map_some, Option.some.injEq] at hmap
          subst hmap
          obtain ⟨_, hle, _⟩ := hinv.issues_ok rec hrec
          exact hle
    · obtain ⟨rec, _, hfl⟩ := List.mem_flatMap.mp hs
      cases hopt : spendExtract rec.stmt rec.proof with
      | none => simp only [hopt, List.not_mem_nil] at hfl
      | some w =>
        simp only [hopt] at hfl
        split at hfl
        · rename_i hchk
          have hrel := (checkActSpendRel_eq_true_iff ..).mp hchk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
          rcases hfl with rfl | rfl
          · exact hrel.t_le
          · exact hrel.tNext_le
        · exact nomatch hfl
  change col ∈ (match findBindingCollision cfg.mint.com.eval
      (allOpens cfg issExtract? spendExtract res.2) with
    | some col => pure col
    | none => do
      let nf₀ ← cfg.nfSecretGen
      let r₀ ← cfg.mint.com.openSample
      let m₀ : ActComMsg C.NfSecret C.Context := ⟨nf₀, dummyCtx, 0⟩
      pure (⟨cfg.mint.com.eval m₀ r₀, m₀, r₀, m₀, r₀⟩ :
        Commitment.BindingCollision (ActComMsg C.NfSecret C.Context) C.Com C.Opening)).eval.support
    at hpost
  cases hfind : findBindingCollision cfg.mint.com.eval
      (allOpens cfg issExtract? spendExtract res.2) with
  | some c =>
    rw [hfind] at hpost
    supp_cases hpost
    obtain ⟨h0, h1, _, _, _⟩ := findBindingCollision_some hfind
    exact ⟨hall _ h0, hall _ h1⟩
  | none =>
    rw [hfind] at hpost
    supp_cases hpost
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Extractor-independent adversary outputting all accepted `(spendStmt, spendProof)` pairs from
an `ACT-CONS` execution. -/
@[expose] def actConsSpendExtractAdv [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (actTypes C)) :
    ProbComp (List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) := do
  let (_, tr) ← runActConsTranscript cfg mode A
  return tr.spends.map fun r => (r.stmt, r.proof)

/-- Extractor-independent adversary outputting all accepted `(issueStmt, issueProof)` pairs from
an `ACT-CONS` execution (used only in proof-bearing mode). -/
@[expose] def actConsIssueExtractAdv [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (actTypes C)) :
    ProbComp (List (ActIssueStmt C.Context C.Com × C.IssueProof)) := do
  let (_, tr) ← runActConsTranscript cfg mode A
  return tr.issues.map fun r => (⟨r.ctxIss, r.amount, r.c⟩, r.proof)

/-! #### Shared distribution couplings and bad-event bounds -/

private def trToConsState (tr : ActConsTranscript C) : ACT.ConsState (actTypes C) where
  issued := tr.issues.map fun i => (i.ctxIss, i.amount)
  spent := (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)).reverse
  refunded := tr.refunds.map fun r => (r.ctxIss, r.amount)
  spentNfs := (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)).reverse
  pendingRef := tr.pendingRef

private lemma consAccept_trToConsState_eq_false [DecidableEq C.Context]
    (tr : ActConsTranscript C)
    (h : ∀ ctx,
      ACT.sumForCtx (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)) ctx ≤
        ACT.sumForCtx (tr.issues.map fun i => (i.ctxIss, i.amount)) ctx +
        ACT.sumForCtx (tr.refunds.map fun r => (r.ctxIss, r.amount)) ctx) :
    ACT.consAccept (trToConsState tr) = false := by
  simp only [ACT.consAccept, List.any_eq_false, decide_eq_true_eq, not_lt]
  intro ctx _
  have hrev : ACT.sumForCtx ((tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)).reverse) ctx =
      ACT.sumForCtx (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)) ctx := by
    simp only [ACT.sumForCtx, List.filter_reverse, List.map_reverse, List.sum_reverse]
  simpa only [ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded, ACT.ConsState.totalSpent,
    trToConsState, hrev] using h ctx

private lemma eval_consExperiment_eq [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (A : ACT.ConsAdversary (actTypes C)) :
    ProbComp.eval (ACT.consExperiment (commitProveACT cfg) mode A) =
      (ProbComp.eval (runActConsTranscript cfg mode A)).map
        fun x => ACT.consAccept (trToConsState x.2) := by
  simp only [ACT.consExperiment, runActConsTranscript,
    show (commitProveACT cfg).keyGen =
      (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen from rfl,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  have hstep (q : ACT.ConsQuery (actTypes C)) (tr : ActConsTranscript C) :
      (ProbComp.eval (((actConsSignHandler cfg kp.1 q).run tr).run (cfg.mint.sig.sign kp.2))).map
        (fun x => (x.1, trToConsState x.2)) =
      ProbComp.eval (ACT.consOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩ q
        (trToConsState tr)) := by
    cases q with
    | issue req c₀ ctxIss =>
      dsimp only [actConsSignHandler, ACT.consOracle, commitProveACT, StateT.run]
      cases h1 : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) <;>
        cases h2 : actValidInitCredit cfg c₀ <;>
        cases h3 : cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof <;>
        simp only [Bool.and_false, Bool.and_true, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm, trToConsState, List.map_cons]
    | spend req ctxIss chal =>
      dsimp only [actConsSignHandler, ACT.consOracle, commitProveACT, StateT.run]
      cases h1 : decide (req.debit ≤ cfg.maxCredit) &&
          cfg.spendSys.verify ⟨kp.1, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
          pmf_norm]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hmem : decide ((ctxIss, req.nf) ∈ (trToConsState tr).spentNfs) =
            decide ((ctxIss, req.nf) ∈ tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)) :=
          decide_eq_decide.mpr List.mem_reverse
        rw [hmem]
        cases h2 : decide ((ctxIss, req.nf) ∈ tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
            pmf_norm, trToConsState, List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append]
    | refund rid amount =>
      dsimp only [actConsSignHandler, ACT.consOracle, commitProveACT, trToConsState, StateT.run]
      rcases tr.pendingRef[rid]? with _ | _ | ⟨ctxIss, refSt⟩
      · simp only [ProbOracleComp.run_pure, pmf_norm]
      · simp only [ProbOracleComp.run_pure, pmf_norm]
      · dsimp only
        cases ha : decide (amount ≤ cfg.maxCredit) <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
            pmf_norm, List.map_cons]
  have hvk : mode.exposedKey ⟨kp.1, kp.1, kp.2⟩ =
      match (generalizing := false) mode with | .pub => some kp.1 | .priv => none := by
    cases mode <;> rfl
  rw [hvk]
  have hsim := congrArg (PMF.map fun x => ACT.consAccept x.2) (ProbOracleComp.runWith_map_state
    (oracle := fun q tr => ProbComp.eval (((actConsSignHandler cfg kp.1 q).run tr).run
      (cfg.mint.sig.sign kp.2)))
    (oracle' := fun q st =>
      ProbComp.eval (ACT.consOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩ q st))
    trToConsState hstep
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    ⟨[], [], [], []⟩)
  rw [PMF.map_comp] at hsim
  simpa only [Function.comp_def, trToConsState, List.map_nil, List.reverse_nil, PMF.map]
    using hsim.symm

private def badSigPred [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : ActConfig C)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (tr : ActConsTranscript C) : Bool :=
  let signedTargets := (tr.signedPairs cfg.proofFreeIssue).map fun p => cfg.mint.tag p.c p.attr
  (tr.spends.findSome? fun rec =>
    match spendExtract rec.stmt rec.proof with
    | none => none
    | some w =>
      let tgt := cfg.mint.tag w.c ⟨w.isInit, w.x, rec.stmt.ctxIss⟩
      if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
            cfg.mint.tag cfg.mint.sig rec.stmt w &&
          decide (tgt ∉ signedTargets) then
        some (tgt, w.s)
      else none).isSome

private def badTagPred [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : ActConfig C)
    (distinct : ActTagPair C.Com C.Context → ActTagPair C.Com C.Context → Bool)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (tr : ActConsTranscript C) : Bool :=
  let signed := tr.signedPairs cfg.proofFreeIssue
  let spentPairs := tr.spends.filterMap fun rec =>
    match spendExtract rec.stmt rec.proof with
    | some w =>
      if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig rec.stmt w then
        some (⟨w.c, ⟨w.isInit, w.x, rec.stmt.ctxIss⟩⟩ : ActTagPair C.Com C.Context)
      else none
    | none => none
  (spentPairs.findSome? fun p₂ =>
    (signed.find? fun p₁ =>
      distinct p₁ p₂ && decide (cfg.mint.tag p₁.c p₁.attr = cfg.mint.tag p₂.c p₂.attr)).map
      fun p₁ => (p₁, p₂)).isSome

private def badBindPred [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.NfSecret] [DecidableEq C.Com] (cfg : ActConfig C)
    (issExtract? : Option (ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening)))
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (tr : ActConsTranscript C) : Bool :=
  (findBindingCollision cfg.mint.com.eval (allOpens cfg issExtract? spendExtract tr)).isSome

private noncomputable def listExtractFailPred {Stmt Wit Proof : Type}
    (sys : PresentationSystem Stmt Wit Proof) (ext : Stmt → Proof → Option Wit)
    (xs : List (Stmt × Proof)) : Bool :=
  open Classical in
  xs.any fun sp =>
    sys.verify sp.1 sp.2 &&
      match ext sp.1 sp.2 with
      | none => true
      | some w => !decide (sys.rel sp.1 w)

private lemma succProb_badSig_le_eufCma [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Game.succProbability
        ((ProbComp.eval (runActConsTranscript cfg mode A)).map
          fun x => badSigPred cfg spendExtract x.2) ≤
      Experiment.succProbability
        (cfg.mint.sig.eufCmaExperiment (actConsSigForger cfg mode spendExtract A)) := by
  refine Game.succProbability_mono ?_
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, ProbOracleComp.runLogWith,
    ProbOracleComp.logOracle, Signer.ofSign, actConsSigForger, runActConsTranscript,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.runState_simulateState, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hjointDef : (fun q (st : ActConsTranscript C × List (C.Target × C.Sig)) =>
      PMF.map (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t'))
        (ProbOracleComp.runWith
          (fun q' l => PMF.map (fun r => (r, l ++ [(q', r)])) (cfg.mint.sig.sign kp.2 q').eval)
          ((actConsSignHandler cfg kp.1 q).run st.1) st.2)) = actConsJointOracle cfg kp := by
    funext q st
    simp only [actConsJointOracle, actConsLogO, ProbOracleComp.eval_runState, PMF.map, pmf_norm]
    rfl
  rw [hjointDef, ← actConsJoint_runWith_proj cfg kp mode A]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun z hmem => ?_
  rcases z with ⟨u, tr, log⟩
  cases hbad : badSigPred cfg spendExtract tr
  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · have hemp : ActConsRefundInv cfg ⟨[], [], [], []⟩ ∧
        ActConsSignInv cfg kp.1 (⟨[], [], [], []⟩, []) :=
      ⟨⟨List.nodup_nil, (fun _ h => nomatch h), rfl, fun _ _ h => by cases h⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil, fun _ => Iff.rfl⟩⟩
    obtain ⟨_, hsign⟩ := ProbOracleComp.runWith_invariant (actConsJointOracle cfg kp)
      (fun st => ActConsRefundInv cfg st.1 ∧ ActConsSignInv cfg kp.1 st)
      (fun q st ⟨hr, hs⟩ a st' hstep =>
        ⟨actConsRefundInv_step cfg kp q st hr a st' hstep,
         actConsSignInv_step cfg kp q st hr hs a st' hstep⟩)
      _ _ hemp u (tr, log) hmem
    simp only [badSigPred, Option.isSome_iff_exists] at hbad
    obtain ⟨⟨tgt, σ⟩, hfind⟩ := hbad
    rw [hfind, Option.getD_some]
    obtain ⟨rec, hrec, hmatch⟩ := List.exists_of_findSome?_eq_some hfind
    cases hopt : spendExtract rec.stmt rec.proof with
    | none => simp only [hopt, reduceCtorEq] at hmatch
    | some w =>
      simp only [hopt] at hmatch
      split at hmatch
      · rename_i hchk
        cases hmatch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hrel := (checkActSpendRel_eq_true_iff ..).mp hchk.1
        have hpk : rec.stmt.pk = kp.1 := (hsign.spends_ok rec hrec).1
        have hfresh : cfg.mint.tag w.c ⟨w.isInit, w.x, rec.stmt.ctxIss⟩ ∉ log.map Prod.fst :=
          fun hm => hchk.2 ((hsign.log_iff _).mp hm)
        simp only [freshMessage, hpk ▸ hrel.sig_valid, hfresh, not_false_eq_true, decide_true,
          Bool.and_true, le_refl]
      · cases hmatch

private lemma succProb_badTag_le_tagCollision [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Target] (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (distinct : ActTagPair C.Com C.Context → ActTagPair C.Com C.Context → Bool)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Game.succProbability
        ((ProbComp.eval (runActConsTranscript cfg mode A)).map
          fun x => badTagPred cfg distinct spendExtract x.2) ≤
      Experiment.succProbability
        (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag distinct
          (actConsTagCollider cfg mode distinct spendExtract A)) := by
  refine Game.succProbability_mono ?_
  simp only [actTagCollisionExperiment, actConsTagCollider, PMF.map, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun x hx => ?_
  cases hbad : badTagPred cfg distinct spendExtract x.2
  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · have hinv := actConsTranscript_inv cfg mode A x hx
    simp only [badTagPred, Option.isSome_iff_exists] at hbad
    obtain ⟨⟨p₁, p₂⟩, hfind⟩ := hbad
    rw [hfind]
    obtain ⟨p₂', hp₂', hmap⟩ := List.exists_of_findSome?_eq_some hfind
    cases hfl : (x.2.signedPairs cfg.proofFreeIssue).find?
        (fun p => distinct p p₂' &&
          decide (cfg.mint.tag p.c p.attr = cfg.mint.tag p₂'.c p₂'.attr)) with
    | none => simp only [hfl, Option.map_none, reduceCtorEq] at hmap
    | some p₁' =>
      simp only [hfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      have hp₁mem := List.mem_of_find?_eq_some hfl
      have hpred := List.find?_some hfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      have hd₁ : p₁'.attr.delta ≤ cfg.maxCredit := by
        rcases List.mem_append.mp hp₁mem with hi | hr
        · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hi
          cases cfg.proofFreeIssue
          · exact Nat.zero_le _
          · obtain ⟨_, hle, _⟩ := hinv.issues_ok i hi'
            exact hle
        · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨_, _, _, hle⟩ := hinv.refunds_match r hr'
          exact hle
      have hd₂ : p₂'.attr.delta ≤ cfg.maxCredit := by
        obtain ⟨rec, _, hfm⟩ := List.mem_filterMap.mp hp₂'
        cases hopt : spendExtract rec.stmt rec.proof with
        | none => simp only [hopt, reduceCtorEq] at hfm
        | some w =>
          simp only [hopt] at hfm
          split at hfm
          · rename_i hchk
            cases hfm
            exact ((checkActSpendRel_eq_true_iff ..).mp hchk).x_le
          · cases hfm
      simp only [hpred.1, hd₁, hd₂, hpred.2, and_self, decide_true, Bool.and_true,
        ProbComp.eval_pure, le_refl]

private lemma succProb_badBind_le_binding [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.NfSecret] [DecidableEq C.Com] (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyCtx : C.Context)
    (issExtract? : Option (ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening)))
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Game.succProbability
        ((ProbComp.eval (runActConsTranscript cfg mode A)).map
          fun x => badBindPred cfg issExtract? spendExtract x.2) ≤
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actConsComBinder cfg mode dummyCtx issExtract? spendExtract A)) := by
  refine Game.succProbability_mono ?_
  have heq : ProbComp.eval (cfg.mint.com.toCommitmentScheme.bindingExperiment
        (actConsComBinder cfg mode dummyCtx issExtract? spendExtract A)) =
      (ProbComp.eval (runActConsTranscript cfg mode A)).map
        fun x => badBindPred cfg issExtract? spendExtract x.2 := by
    simp only [Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
      BlindCom.toCommitmentScheme, actConsComBinder, pmf_norm, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    cases hfind : findBindingCollision cfg.mint.com.eval
        (allOpens cfg issExtract? spendExtract x.2) with
    | some col =>
      obtain ⟨_, _, hne, he0, he1⟩ := findBindingCollision_some hfind
      simp only [allOpens] at hfind
      simp only [hfind, badBindPred, allOpens, hne, he0, he1, ne_eq, not_false_eq_true,
        decide_true, Bool.and_true, Option.isSome_some, pmf_norm]
    | none =>
      simp only [allOpens] at hfind
      simp only [hfind, badBindPred, allOpens, ne_eq, not_true_eq_false, decide_false,
        Bool.false_and, Option.isSome_none, pmf_norm, PMF.bind_const]
  rw [heq]

private lemma eval_multiExtractFail_bind_eq {Stmt Wit Proof α : Type}
    (sys : PresentationSystem Stmt Wit Proof) (ext : Stmt → Proof → Option Wit)
    (μ : ProbComp α) (f : α → List (Stmt × Proof)) :
    ProbComp.eval (multiExtractFailExperiment sys ext (do let a ← μ; return f a)) =
      (ProbComp.eval μ).map fun a => listExtractFailPred sys ext (f a) := by
  simp only [multiExtractFailExperiment, listExtractFailPred, PMF.map, pmf_norm]
  congr 1

private lemma extract_of_listExtractFailPred_eq_false {Stmt Wit Proof : Type}
    {sys : PresentationSystem Stmt Wit Proof} {ext : Stmt → Proof → Option Wit}
    {xs : List (Stmt × Proof)} (h : listExtractFailPred sys ext xs = false)
    {stmt : Stmt} {prf : Proof} (hmem : (stmt, prf) ∈ xs) (hver : sys.verify stmt prf = true) :
    ∃ w, ext stmt prf = some w ∧ sys.rel stmt w := by
  classical
  have hno := List.any_eq_false.mp h (stmt, prf) hmem
  rw [hver, Bool.true_and] at hno
  cases hopt : ext stmt prf with
  | none =>
    rw [hopt] at hno
    exact absurd rfl hno
  | some w =>
    rw [hopt] at hno
    refine ⟨w, rfl, ?_⟩
    by_contra hn
    exact hno (by simp only [hn, decide_false, Bool.not_false])

private lemma extractSpends_of_not_bad [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [DecidableEq C.NfSecret] [DecidableEq C.Com] [DecidableEq C.Target]
    {cfg : ActConfig C} {pk : C.PK} {tr : ActConsTranscript C}
    {distinct : ActTagPair C.Com C.Context → ActTagPair C.Com C.Context → Bool}
    {issExtract? : Option (ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening))}
    {spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig)}
    (hinv : ActConsInv cfg pk tr)
    (hExt : listExtractFailPred cfg.spendSys spendExtract
      (tr.spends.map fun r => (r.stmt, r.proof)) = false)
    (hSig : badSigPred cfg spendExtract tr = false)
    (hTag : badTagPred cfg distinct spendExtract tr = false)
    (hBind : badBindPred cfg issExtract? spendExtract tr = false) :
    ∃ wits : Fin tr.spends.length → ActSpendWit C.NfSecret C.Opening C.Com C.Sig,
      (∀ j, ActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com cfg.mint.tag
        cfg.mint.sig tr.spends[j].stmt (wits j)) ∧
      (∀ j, cfg.mint.tag (wits j).c ⟨(wits j).isInit, (wits j).x, tr.spends[j].stmt.ctxIss⟩ ∈
        (tr.signedPairs cfg.proofFreeIssue).map fun p => cfg.mint.tag p.c p.attr) ∧
      (∀ p₁ ∈ tr.signedPairs cfg.proofFreeIssue, ∀ j,
        cfg.mint.tag p₁.c p₁.attr =
          cfg.mint.tag (wits j).c ⟨(wits j).isInit, (wits j).x, tr.spends[j].stmt.ctxIss⟩ →
        distinct p₁ ⟨(wits j).c, ⟨(wits j).isInit, (wits j).x, tr.spends[j].stmt.ctxIss⟩⟩ = false) ∧
      (∀ a ∈ allOpens cfg issExtract? spendExtract tr,
        ∀ b ∈ allOpens cfg issExtract? spendExtract tr,
        cfg.mint.com.eval a.msg a.opening = cfg.mint.com.eval b.msg b.opening → a.msg = b.msg) ∧
      (∀ j, (⟨⟨(wits j).nfSec, tr.spends[j].stmt.ctxIss, (wits j).t⟩, (wits j).r⟩ :
          OpenedMsg _ _) ∈ allOpens cfg issExtract? spendExtract tr ∧
        (⟨⟨(wits j).nfSecNext, tr.spends[j].stmt.ctxIss, (wits j).tNext⟩, (wits j).rNext⟩ :
          OpenedMsg _ _) ∈ allOpens cfg issExtract? spendExtract tr) := by
  have hex (j : Fin tr.spends.length) :
      ∃ w, spendExtract tr.spends[j.val].stmt tr.spends[j.val].proof = some w ∧
        ActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com cfg.mint.tag
          cfg.mint.sig tr.spends[j.val].stmt w := by
    have hrec := List.getElem_mem j.isLt
    obtain ⟨_, _, hver⟩ := hinv.spends_ok _ hrec
    obtain ⟨w, hopt, hrel⟩ := extract_of_listExtractFailPred_eq_false hExt
      (List.mem_map.mpr ⟨_, hrec, rfl⟩) hver
    exact ⟨w, hopt, (cfg.spendRel_iff _ _).mp hrel⟩
  let wits (j : Fin tr.spends.length) := (hex j).choose
  have hspec (j : Fin tr.spends.length) := (hex j).choose_spec
  have hchk (j : Fin tr.spends.length) := (checkActSpendRel_eq_true_iff ..).mpr (hspec j).2
  refine ⟨wits, fun j => (hspec j).2, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [badSigPred, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      List.findSome?_eq_none_iff] at hSig
    have hnone := hSig _ (List.getElem_mem j.isLt)
    dsimp only at hnone
    rw [(hspec j).1] at hnone
    dsimp only at hnone
    rw [hchk j, Bool.true_and] at hnone
    by_contra hnot
    dsimp only [wits] at hnot
    simp only [Fin.getElem_fin] at hnot
    simp only [decide_eq_true hnot, ↓reduceIte, reduceCtorEq] at hnone
  · intro p₁ hp₁ j htagEq
    rw [badTagPred, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      List.findSome?_eq_none_iff] at hTag
    have hnone := hTag _ (List.mem_filterMap.mpr ⟨_, List.getElem_mem j.isLt, by
      rw [(hspec j).1]
      dsimp only
      rw [hchk j]
      rfl⟩)
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hnone
    have hbad := hnone p₁ hp₁
    by_contra hne
    exact hbad (Bool.and_eq_true_iff.mpr ⟨Bool.eq_true_of_not_eq_false hne, decide_eq_true htagEq⟩)
  · rw [badBindPred, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hBind
    exact findBindingCollision_eq_none_iff.mp hBind
  · intro j
    have hmem : ∀ o ∈ [⟨⟨(wits j).nfSec, tr.spends[j.val].stmt.ctxIss, (wits j).t⟩, (wits j).r⟩,
        ⟨⟨(wits j).nfSecNext, tr.spends[j.val].stmt.ctxIss, (wits j).tNext⟩, (wits j).rNext⟩],
        o ∈ allOpens cfg issExtract? spendExtract tr := fun o ho =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem j.isLt, by
        rw [(hspec j).1]
        dsimp only
        rw [hchk j]
        exact ho⟩)
    exact ⟨hmem _ (List.mem_cons_self ..), hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

private lemma succProb_map_le_add4 {α : Type} (μ : PMF α) {e b1 b2 b3 b4 : α → Bool}
    (h : ∀ x ∈ μ.support, e x = true → b1 x = true ∨ b2 x = true ∨ b3 x = true ∨ b4 x = true) :
    Game.succProbability (μ.map e) ≤
      Game.succProbability (μ.map b1) + Game.succProbability (μ.map b2) +
      Game.succProbability (μ.map b3) + Game.succProbability (μ.map b4) := by
  have h1 := Game.succProbability_bind_pure_le_add μ (f := e)
    (g₁ := fun x => (b1 x || b2 x) || b3 x) (g₂ := b4) fun x hx he => by
    rcases h x hx he with h | h | h | h
    · exact Or.inl (by simp only [h, Bool.true_or])
    · exact Or.inl (by simp only [h, Bool.or_true, Bool.true_or])
    · exact Or.inl (by simp only [h, Bool.or_true])
    · exact Or.inr h
  have h2 := Game.succProbability_bind_pure_le_add μ (f := fun x => (b1 x || b2 x) || b3 x)
    (g₁ := fun x => b1 x || b2 x) (g₂ := b3) (fun _ _ h => Bool.or_eq_true_iff.mp h)
  have h3 := Game.succProbability_bind_pure_le_add μ (f := fun x => b1 x || b2 x)
    (g₁ := b1) (g₂ := b2) (fun _ _ h => Bool.or_eq_true_iff.mp h)
  exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)

/-- **Concrete fiscal-soundness / credit-conservation reduction lemma (proof-free mode):**
intermediate finite-query extractor-parameterized bound (not an asymptotic PPT theorem; `#7068`)
on the unmodified `ACT.consExperiment` in either verifiability mode (`.pub` or `.priv`). -/
theorem commitProveACT_consExperiment_succProbability_le
    [DecidableEq C.Context] [DecidableEq C.Nullifier] [DecidableEq C.NfSecret]
    [DecidableEq C.Com] [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (hPF : cfg.proofFreeIssue = true)
    (mode : ACT.VerifiabilityMode) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) mode A) ≤
      Experiment.succProbability
        (cfg.mint.sig.eufCmaExperiment (actConsSigForger cfg mode spendExtract A)) +
      Experiment.succProbability
        (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctFull
          (actConsTagCollider cfg mode actTagDistinctFull spendExtract A)) +
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actConsComBinder cfg mode dummyCtx none spendExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment cfg.spendSys spendExtract
          (actConsSpendExtractAdv cfg mode A)) := by
  rw [Experiment.succProbability, eval_consExperiment_eq]
  refine (succProb_map_le_add4 (ProbComp.eval (runActConsTranscript cfg mode A))
      (b1 := fun x => badSigPred cfg spendExtract x.2)
      (b2 := fun x => badTagPred cfg actTagDistinctFull spendExtract x.2)
      (b3 := fun x => badBindPred cfg none spendExtract x.2)
      (b4 := fun x => listExtractFailPred cfg.spendSys spendExtract
        (x.2.spends.map fun r => (r.stmt, r.proof))) ?_).trans
    (add_le_add (add_le_add (add_le_add
      (succProb_badSig_le_eufCma cfg mode spendExtract A)
      (succProb_badTag_le_tagCollision cfg mode actTagDistinctFull spendExtract A))
      (succProb_badBind_le_binding cfg mode dummyCtx none spendExtract A))
      (by rw [Experiment.succProbability, actConsSpendExtractAdv,
            eval_multiExtractFail_bind_eq]))
  intro x hx hacc
  by_contra hno
  simp only [not_or, Bool.not_eq_true] at hno
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hno
  have hinv := actConsTranscript_inv cfg mode A x hx
  obtain ⟨wits, hrel, hsigned, htag, hbind, hopens⟩ :=
    extractSpends_of_not_bad hinv hb4 hb1 hb2 hb3
  have hcons (ctx : C.Context) := actSplitConservation_proofFree cfg x.1 x.2 hinv.toWellFormed
    wits (fun j => hPF ▸ hrel j) (fun j => hPF ▸ hsigned j)
    (fun p₁ p₂ hp₁ ⟨j, hp₂⟩ hteq => by
      subst hp₂
      have hd := htag p₁ (hPF.symm ▸ hp₁) j hteq
      simpa only [actTagDistinctFull, decide_eq_false_iff_not, not_not] using hd)
    (fun a ha b hb heq => by
      have hsub : ∀ o ∈
          (List.ofFn fun j =>
            ⟨⟨(wits j).nfSec, x.2.spends[j].stmt.ctxIss, (wits j).t⟩, (wits j).r⟩) ++
          (List.ofFn fun j =>
            ⟨⟨(wits j).nfSecNext, x.2.spends[j].stmt.ctxIss, (wits j).tNext⟩, (wits j).rNext⟩),
          o ∈ allOpens cfg none spendExtract x.2 := fun o ho => by
        rcases List.mem_append.mp ho with h | h <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
        · exact (hopens j).1
        · exact (hopens j).2
      exact hbind a (hsub a ha) b (hsub b hb) heq) ctx
  rw [consAccept_trToConsState_eq_false x.2 hcons] at hacc
  exact Bool.noConfusion hacc

/-- **Concrete credit-conservation reduction lemma (proof-bearing mode):**
uses 2-argument tag distinction `actTagDistinctComDelta` (so `tag(c, x)` ignoring `isInit` and
`ctxIss` incurs zero spurious collision) and adds the issuance-proof extraction-failure term.
Intermediate finite-query extractor-parameterized bound (not an asymptotic PPT theorem;
`#7068`). -/
theorem commitProveACT_consExperiment_proofBearing_succProbability_le
    [DecidableEq C.Context] [DecidableEq C.Nullifier] [DecidableEq C.NfSecret]
    [DecidableEq C.Com] [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (hPB : cfg.proofFreeIssue = false)
    (mode : ACT.VerifiabilityMode) (dummyCtx : C.Context)
    (issExtract : ActIssueStmt C.Context C.Com → C.IssueProof →
      Option (ActIssueWit C.NfSecret C.Opening))
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ConsAdversary (actTypes C)) :
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) mode A) ≤
      Experiment.succProbability
        (cfg.mint.sig.eufCmaExperiment (actConsSigForger cfg mode spendExtract A)) +
      Experiment.succProbability
        (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctComDelta
          (actConsTagCollider cfg mode actTagDistinctComDelta spendExtract A)) +
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actConsComBinder cfg mode dummyCtx (some issExtract) spendExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment cfg.mint.issueProof issExtract
          (actConsIssueExtractAdv cfg mode A)) +
      Experiment.succProbability
        (multiExtractFailExperiment cfg.spendSys spendExtract
          (actConsSpendExtractAdv cfg mode A)) := by
  let b4 (tr : ActConsTranscript C) := listExtractFailPred cfg.mint.issueProof issExtract
    (tr.issues.map fun r => (⟨r.ctxIss, r.amount, r.c⟩, r.proof))
  let b5 (tr : ActConsTranscript C) := listExtractFailPred cfg.spendSys spendExtract
    (tr.spends.map fun r => (r.stmt, r.proof))
  rw [Experiment.succProbability, eval_consExperiment_eq]
  refine ((succProb_map_le_add4 (ProbComp.eval (runActConsTranscript cfg mode A))
      (b1 := fun x => badSigPred cfg spendExtract x.2)
      (b2 := fun x => badTagPred cfg actTagDistinctComDelta spendExtract x.2)
      (b3 := fun x => badBindPred cfg (some issExtract) spendExtract x.2)
      (b4 := fun x => b4 x.2 || b5 x.2) ?_).trans
    (add_le_add le_rfl (Game.succProbability_bind_pure_le_add _
      fun _ _ h => Bool.or_eq_true_iff.mp h))).trans ?_
  · intro x hx hacc
    by_contra hno
    simp only [not_or, Bool.or_eq_true, Bool.not_eq_true] at hno
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hno
    have hinv := actConsTranscript_inv cfg mode A x hx
    obtain ⟨wits, hrel, hsigned, htag, hbind, hopens⟩ :=
      extractSpends_of_not_bad hinv hb5 hb1 hb2 hb3
    have hcons (ctx : C.Context) := actSplitConservation_core x.2 wits ctx
      (fun j₁ j₂ => com_inj_of_bind cfg x.1 x.2 hinv.toWellFormed wits hrel
        (fun a b heq => hbind _ (hopens a).1 _ (hopens b).1 heq))
      (fun j => (hrel j).balance_eq) fun j hj => by
        obtain ⟨p₁, hp₁, hteq⟩ := List.mem_map.mp (hsigned j)
        have hcd := htag p₁ hp₁ j hteq
        simp only [actTagDistinctComDelta, decide_eq_false_iff_not, not_or, not_not] at hcd
        rcases List.mem_append.mp hp₁ with hiss | href
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hiss
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
          obtain ⟨_, _, hver⟩ := hinv.issues_ok _ hi
          obtain ⟨iw, hiw, hirel⟩ := extract_of_listExtractFailPred_eq_false hb4
            (List.mem_map.mpr ⟨_, hi, rfl⟩) hver
          have hcom := (cfg.issueRel_iff _ _).mp hirel
          simp only [ActIssueRel, actIssueAttr, hPB, Bool.false_eq_true, ↓reduceIte] at hcom hcd
          have hmsg := hbind _ (hopens j).1 _
            (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hi, congrArg (Option.map _) hiw⟩))
            (((hrel j).com_eq.trans hcd.1.symm).trans hcom.2.symm)
          exact Or.inl ⟨⟨k, hk⟩, (congrArg ActComMsg.ctxIss hmsg).symm.trans hj, hcd.1, by
            simpa only [Fin.getElem_fin, hcd.2.symm, add_zero] using congrArg ActComMsg.credit hmsg⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp href
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
          obtain ⟨hlt, hctx, hcNext, _⟩ := hinv.refunds_match _ hr
          have hmsg := hbind _ (hopens j).1 _ (hopens ⟨x.2.refunds[k].rid, hlt⟩).2
            (((hrel j).com_eq.trans hcd.1.symm).trans
              (hcNext.trans (hrel ⟨x.2.refunds[k].rid, hlt⟩).comNext_eq.symm))
          exact Or.inr ⟨⟨k, hk⟩, ⟨x.2.refunds[k].rid, hlt⟩,
            hctx.trans ((congrArg ActComMsg.ctxIss hmsg).symm.trans hj), hcd.1,
            (congrArg ActComMsg.ctxIss hmsg).symm.trans hj, hcNext.symm.trans hcd.1,
            congrArg ActComMsg.credit hmsg, hcd.2.symm⟩
    exact Bool.noConfusion (consAccept_trToConsState_eq_false x.2 hcons ▸ hacc)
  · rw [← add_assoc]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (succProb_badSig_le_eufCma cfg mode spendExtract A)
      (succProb_badTag_le_tagCollision cfg mode actTagDistinctComDelta spendExtract A))
      (succProb_badBind_le_binding cfg mode dummyCtx (some issExtract) spendExtract A))
      (le_of_eq (congrArg Game.succProbability
        (eval_multiExtractFail_bind_eq cfg.mint.issueProof issExtract _ _).symm)))
      (le_of_eq (congrArg Game.succProbability
        (eval_multiExtractFail_bind_eq cfg.spendSys spendExtract _ _).symm))

end Conservation

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Bool, Challenge := Unit, NfSecret := Unit,
        Nullifier := Unit, Com := ℕ, Opening := Unit, Target := ℕ × ℕ, Sig := Unit,
        IssueProof := Unit, SpendProof := Unit }
    let p₁ : ActTagPair ℕ Bool := ⟨1, ⟨true, 5, false⟩⟩
    let p₂ : ActTagPair ℕ Bool := ⟨1, ⟨false, 5, true⟩⟩
    let p₃ : ActTagPair ℕ Bool := ⟨1, ⟨false, 6, true⟩⟩
    let tag2 (c : ℕ) (a : ActTagAttr Bool) : ℕ × ℕ := (c, a.delta)
    actTagDistinctFull (C := C) p₁ p₂ = true ∧
    actTagDistinctComDelta (C := C) p₁ p₂ = false ∧
    actTagDistinctComDelta (C := C) p₁ p₃ = true ∧
    actTagDistinctCom (C := C) p₁ p₃ = false ∧
    Experiment.succProbability
      (actTagCollisionExperiment (C := C) 10 tag2 (actTagDistinctFull (C := C))
        (pure (some (p₁, p₂)))) = 1 ∧
    Experiment.succProbability
      (actTagCollisionExperiment (C := C) 10 tag2 (actTagDistinctComDelta (C := C))
        (pure (some (p₁, p₂)))) = 0 ∧
    Experiment.succProbability
      (actTagCollisionExperiment (C := C) 4 tag2 (actTagDistinctFull (C := C))
        (pure (some (p₁, p₂)))) = 0 := by
  intro C p₁ p₂ p₃ tag2
  have h1 : actTagDistinctFull (C := C) p₁ p₂ = true := by
    simp only [actTagDistinctFull, decide_eq_true_eq, ne_eq, p₁, p₂, ActTagPair.mk.injEq,
      ActTagAttr.mk.injEq]
    decide
  have h2 : actTagDistinctComDelta (C := C) p₁ p₂ = false := by
    simp only [actTagDistinctComDelta, decide_eq_false_iff_not, not_or, not_not, p₁, p₂]
    exact ⟨trivial, trivial⟩
  have h3 : actTagDistinctComDelta (C := C) p₁ p₃ = true := by
    simp only [actTagDistinctComDelta, decide_eq_true_eq, ne_eq, p₁, p₃]
    decide
  have h4 : actTagDistinctCom (C := C) p₁ p₃ = false := by
    simp only [actTagDistinctCom, decide_eq_false_iff_not, not_not, p₁, p₃]
  refine ⟨h1, h2, h3, h4, NNReal.eq ?_, NNReal.eq ?_, NNReal.eq ?_⟩
  · simp only [Experiment.succProbability, Game.succProbability, actTagCollisionExperiment,
      h1, tag2, p₁, p₂, pmf_norm, PMF.pure_apply, show decide (5 ≤ 10 ∧ 5 ≤ 10) = true by decide,
      decide_true, Bool.and_true, ↓reduceIte, ENNReal.toNNReal_one, NNReal.coe_one]
  · simp only [Experiment.succProbability, Game.succProbability, actTagCollisionExperiment,
      h2, tag2, p₁, p₂, pmf_norm, PMF.pure_apply, Bool.false_and, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero]
  · simp only [Experiment.succProbability, Game.succProbability, actTagCollisionExperiment,
      h1, tag2, p₁, p₂, pmf_norm, PMF.pure_apply, show decide (5 ≤ 4 ∧ 5 ≤ 4) = false by decide,
      Bool.and_false, Bool.false_and, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero,
      NNReal.coe_zero]

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Unit, Challenge := Unit, NfSecret := ℕ,
        Nullifier := ℕ, Com := ℕ × ℕ, Opening := Unit, Target := (ℕ × ℕ) × (Bool × ℕ),
        Sig := Unit, IssueProof := Unit, SpendProof := Unit }
    let com : BlindCom (ActComMsg ℕ Unit) (ℕ × ℕ) Unit :=
      { openSample := pure (), eval := fun m _ => (m.nfSec, m.credit) }
    let sig : Signature.Scheme Unit Unit ((ℕ × ℕ) × (Bool × ℕ)) Unit :=
      { keyGen := pure ((), ()), sign := fun _ _ => pure (), verify := fun _ _ _ => true }
    let tag (c : ℕ × ℕ) (a : ActTagAttr Unit) : (ℕ × ℕ) × (Bool × ℕ) := (c, (a.isInit, a.delta))
    let cfg : ActConfig C :=
      { maxCredit := 10, proofFreeIssue := true, nfSecretGen := pure 0, deriveNf := id,
        mint :=
          { com, tag, sig,
            issueProof :=
              { rel := ActIssueRel 10 true com, prove := fun _ _ => pure (),
                verify := fun _ _ => true, simProve := fun _ => pure () } }
        spendSys :=
          { rel := ActSpendRel 10 true id com tag sig, prove := fun _ _ => pure (),
            verify := fun _ _ => true, simProve := fun _ => pure () }
        issueRel_iff := fun _ _ => Iff.rfl, spendRel_iff := fun _ _ => Iff.rfl }
    let tr : ActConsTranscript C :=
      { issues := [⟨(), 5, (1, 0), ()⟩]
        spends := [⟨⟨(), (), (), 1, 2, (2, 3)⟩, ()⟩, ⟨⟨(), (), (), 2, 4, (3, 0)⟩, ()⟩]
        refunds := [⟨0, (), (2, 3), 1⟩]
        pendingRef := [none, some ((), ⟨(3, 0), ()⟩)] }
    let A : ACT.ConsAdversary (actTypes C) := fun _ _ => pure ()
    ACT.sumForCtx (tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.debit)) () ≤
      ACT.sumForCtx (tr.issues.map fun i => (i.ctxIss, i.amount)) () +
      ACT.sumForCtx (tr.refunds.map fun r => (r.ctxIss, r.amount)) () ∧
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) .pub A) < 1 ∧
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) .pub A) ≤
      Experiment.succProbability
        (cfg.mint.sig.eufCmaExperiment (actConsSigForger cfg .pub (fun _ _ => none) A)) +
      Experiment.succProbability
        (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctFull
          (actConsTagCollider cfg .pub actTagDistinctFull (fun _ _ => none) A)) +
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actConsComBinder cfg .pub () none (fun _ _ => none) A)) +
      Experiment.succProbability
        (multiExtractFailExperiment cfg.spendSys (fun _ _ => none)
          (actConsSpendExtractAdv cfg .pub A)) := by
  intro C com sig tag cfg tr A
  let wits : Fin tr.spends.length → ActSpendWit C.NfSecret C.Opening C.Com C.Sig
    | ⟨0, _⟩ => { nfSec := 1, nfSecNext := 2, r := (), rNext := (), c := (1, 0),
                  t := 0, tNext := 3, isInit := true, x := 5, s := () }
    | ⟨1, _⟩ => { nfSec := 2, nfSecNext := 3, r := (), rNext := (), c := (2, 3),
                  t := 3, tNext := 0, isInit := false, x := 1, s := () }
  have hwf : tr.WellFormed cfg.maxCredit () :=
    ⟨by decide, by decide, by decide, by decide, by
      intro r hr
      simp only [tr, List.mem_singleton] at hr
      subst hr
      exact ⟨by decide, rfl, rfl, by decide⟩⟩
  have hcons := actSplitConservation_proofFree cfg () tr hwf wits
    (fun j => by
      fin_cases j
      · exact ⟨by decide, by decide, by decide, by decide, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨by decide, by decide, by decide, by decide, rfl, fun h => Bool.noConfusion h,
          rfl, rfl, rfl, rfl⟩)
    (fun j => by
      fin_cases j
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun p₁ p₂ _ _ h => by
      rcases p₁ with ⟨c₁, ⟨b₁, d₁, ⟨⟩⟩⟩
      rcases p₂ with ⟨c₂, ⟨b₂, d₂, ⟨⟩⟩⟩
      simp only [cfg, tag] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
    (fun a _ b _ h => by
      rcases a with ⟨⟨n₁, ⟨⟩, c₁⟩, ⟨⟩⟩
      rcases b with ⟨⟨n₂, ⟨⟩, c₂⟩, ⟨⟩⟩
      simp only [cfg, com] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl) ()
  have hzero : Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) .pub A) = 0 :=
    NNReal.eq (by
      simp only [Experiment.succProbability, Game.succProbability, ACT.consExperiment,
        commitProveACT, cfg, sig, A, ProbOracleComp.runState_pure, StateT.run_pure,
        ACT.consAccept, List.map_nil, List.any_nil, pmf_norm, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero])
  exact ⟨hcons, hzero.symm ▸ (by norm_num : (0 : ℝ≥0) < 1),
    commitProveACT_consExperiment_succProbability_le cfg rfl .pub () (fun _ _ => none) A⟩

end Cslib.Crypto.AnonymousToken.MintPresent
