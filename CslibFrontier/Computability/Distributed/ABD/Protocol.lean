/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ABD.Defs
public import CslibFrontier.Computability.Distributed.ABD.Liveness
import CslibFrontier.Computability.Distributed.ABD.InvariantSteps

/-!
# Cardinality-quorum multi-writer atomic register emulation

This module re-exports the two-phase `(n - t)`-cardinality quorum multi-writer multi-reader
register emulation protocol `abdProtocol` (`ABD.Defs`) and its fair-crash termination theorem
`abd_terminates` (`ABD.Liveness`), and establishes explicit linearizability (`abd_linearizable`)
and combined safety/liveness (`implementsAtomicRegister_abd`) as an independent specialization
**after** Lynch and Shvartsman ([LynchShvartsman1997], §4.1–4.2) and Attiya, Bar-Noy, and Dolev
([AttiyaBarNoyDolev1995], §4).

`ABD.InvariantSteps` is imported privately so the internal `ABDGood` invariant stays hidden from
downstream clients.

## Main definitions

* `Cslib.Distributed.ABD.Tag`, `Cslib.Distributed.ABD.initTag`,
  `Cslib.Distributed.ABD.nextWriteTag`, `Cslib.Distributed.ABD.ABDMsg`,
  `Cslib.Distributed.ABD.ClientPhase`, `Cslib.Distributed.ABD.ABDState`,
  `Cslib.Distributed.ABD.abdInit`, `Cslib.Distributed.ABD.abdOnInvoke`,
  `Cslib.Distributed.ABD.abdOnRecv`, `Cslib.Distributed.ABD.abdProtocol`: re-exported from
  `ABD.Defs`.

## Main results

* `Cslib.Distributed.ABD.quorum_inter_nonempty`, `Cslib.Distributed.ABD.quorum_inter_notMem`,
  `Cslib.Distributed.ABD.tr_repTag_mono`, `Cslib.Distributed.ABD.mTr_repTag_mono`,
  `Cslib.Distributed.ABD.abd_terminates`: re-exported from `ABD.Defs` and `ABD.Liveness`.
* `Cslib.Distributed.ABD.abd_linearizable`: every reachable state of `abdProtocol` has a
  linearizable execution history when `2 * t < Fintype.card P`.
* `Cslib.Distributed.ABD.implementsAtomicRegister_abd`: `abdProtocol` implements a `t`-resilient
  wait-free linearizable atomic register when `2 * t < Fintype.card P`.

## References

* [H. Attiya, A. Bar-Noy, D. Dolev, *Sharing memory robustly in message-passing
  systems*][AttiyaBarNoyDolev1995]
* [N. A. Lynch, A. A. Shvartsman, *Robust emulation of shared memory using dynamic
  quorum-acknowledged broadcasts*][LynchShvartsman1997]
-/

public section

namespace Cslib.Distributed.ABD

open Cslib

/-! ### Explicit linearization order by `(tag, isRead, opId)` -/

/-- Lexicographic key `(tag, (isRead, opId))` ordering ABD operations: writes precede reads at the
same tag, and distinct reads at the same tag are ordered by invocation index `opId`. -/
private def abdLinKey {P V : Type*} (opTag : ℕ → Option (Tag P)) (hist : List (OpRecord P V))
    (i : ℕ) : Tag P ×ₗ Bool ×ₗ ℕ :=
  toLex ((opTag i).getD (initTag P),
    toLex ((hist[i]?.map (fun r => r.kind.isRead)).getD false, i))

private lemma abdLinKey_injective {P V : Type*} {opTag : ℕ → Option (Tag P)}
    {hist : List (OpRecord P V)} : Function.Injective (abdLinKey opTag hist) :=
  fun _ _ heq => congrArg (fun x => (ofLex (ofLex x).2).2) heq

private lemma abdLinKey_lt_of_tag_lt {P V : Type*} [LinearOrder P]
    {opTag : ℕ → Option (Tag P)} {hist : List (OpRecord P V)}
    {i j : ℕ} {τ₁ τ₂ : Tag P} (h₁ : opTag i = some τ₁) (h₂ : opTag j = some τ₂)
    (hlt : τ₁ < τ₂) : abdLinKey opTag hist i < abdLinKey opTag hist j := by
  unfold abdLinKey
  rw [h₁, h₂, Option.getD_some, Option.getD_some, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hlt

private lemma abdLinKey_lt_of_le_tag {P V : Type*} [LinearOrder P]
    {opTag : ℕ → Option (Tag P)} {hist : List (OpRecord P V)}
    {i j : ℕ} (hi : i < hist.length) (hj : j < hist.length)
    {τ₁ τ₂ : Tag P} (h₁ : opTag i = some τ₁) (h₂ : opTag j = some τ₂) (hle : τ₁ ≤ τ₂)
    (hsec : hist[i].kind.isRead < hist[j].kind.isRead ∨
      (hist[i].kind.isRead = hist[j].kind.isRead ∧ i < j)) :
    abdLinKey opTag hist i < abdLinKey opTag hist j := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact abdLinKey_lt_of_tag_lt h₁ h₂ hlt
  · simp only [abdLinKey, h₁, h₂, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some, Option.map_some, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or,
      true_and]
    exact hsec

private lemma pairwise_lt_index_of_key_lt {α β : Type*} [Preorder β] {key : α → β}
    {seq : List α} (hsorted : seq.Pairwise fun a b => key a < key b)
    {i j : ℕ} (hi : i < seq.length) (hj : j < seq.length)
    (hlt : key seq[i] < key seq[j]) : i < j := by
  have hs : StrictMono (fun p : Fin seq.length => key (seq.get p)) := fun i j hij =>
    hsorted.rel_getElem_of_lt i.isLt j.isLt hij
  exact (hs.lt_iff_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩)).mp hlt

private lemma abdLinKey_lt_of_prec {P V : Type*} [Fintype P] [LinearOrder P]
    {v₀ : V} {t : ℕ} {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {a b : ℕ} {τ_a τ_b : Tag P} (hpr : prec s.history a b)
    (hτ_a : opTag a = some τ_a) (hτ_b : opTag b = some τ_b) :
    abdLinKey opTag s.history a < abdLinKey opTag s.history b := by
  obtain ⟨ha_lt, hb_lt, r, hr, hlt⟩ := hpr
  have hpt := hg.prec_tag a b hb_lt τ_a τ_b ⟨ha_lt, hb_lt, r, hr, hlt⟩ hτ_a hτ_b
  have hab : a < b := idx_lt_of_invStep_lt hg.inv_mono ha_lt hb_lt
    (lt_of_le_of_lt (((hg.hist_wf a ha_lt).2.1 r hr).1) hlt)
  cases hkb : s.history[b].kind with
  | write _ =>
    rw [hkb] at hpt
    exact abdLinKey_lt_of_tag_lt hτ_a hτ_b hpt
  | read =>
    rw [hkb] at hpt
    refine abdLinKey_lt_of_le_tag ha_lt hb_lt hτ_a hτ_b hpt ?_
    cases hka : s.history[a].kind <;> simp [OpKind.isRead, hkb, hab]

/-- Candidate linearization sequence sorting all tagged eligible operations by `abdLinKey`. -/
private def abdLinSeq {P V : Type*} [LinearOrder P]
    (opTag : ℕ → Option (Tag P)) (hist : List (OpRecord P V)) : List ℕ :=
  ((List.range hist.length).filter fun i =>
    (opTag i).isSome && decide (∃ hi : i < hist.length, hist[i].isEligible)).mergeSort
    fun i j => decide (abdLinKey opTag hist i ≤ abdLinKey opTag hist j)

private lemma abdLinSeq_spec {P V : Type*} [LinearOrder P]
    (opTag : ℕ → Option (Tag P)) (hist : List (OpRecord P V)) :
    (abdLinSeq opTag hist).Nodup ∧
    (∀ i, i ∈ abdLinSeq opTag hist ↔
      ∃ hi : i < hist.length, (opTag i).isSome = true ∧ hist[i].isEligible) ∧
    (abdLinSeq opTag hist).Pairwise
      (fun a b => abdLinKey opTag hist a < abdLinKey opTag hist b) := by
  have hperm := List.mergeSort_perm
    ((List.range hist.length).filter fun i =>
      (opTag i).isSome && decide (∃ hi : i < hist.length, hist[i].isEligible))
    (fun i j => decide (abdLinKey opTag hist i ≤ abdLinKey opTag hist j))
  have hnd : (abdLinSeq opTag hist).Nodup :=
    hperm.nodup_iff.mpr (List.Nodup.filter _ List.nodup_range)
  refine ⟨hnd, fun i => ?_, ?_⟩
  · simp only [abdLinSeq, hperm.mem_iff, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨fun ⟨hi, hs, _, hel⟩ => ⟨hi, hs, hel⟩, fun ⟨hi, hs, hel⟩ => ⟨hi, hs, hi, hel⟩⟩
  · exact (List.pairwise_mergeSort
      (le := fun i j => decide (abdLinKey opTag hist i ≤ abdLinKey opTag hist j))
      (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun _ _ => by simp [le_total]) _).imp₂ (S := (· ≠ ·))
      (fun _ _ hab hne =>
        lt_of_le_of_ne (of_decide_eq_true hab) (fun h => hne (abdLinKey_injective h))) hnd

/-- Independent cardinality-quorum envelope safety specialization (`abd_linearizable`), **after**
[LynchShvartsman1997], §4.1–4.2 (and not the cited Theorem 4.5 or [AttiyaBarNoyDolev1995]
Theorem 4.9 endpoint): when `2 * t < Fintype.card P`, every state `s` reachable under
`abdProtocol P V v₀ t` satisfies `Linearizable v₀ s.history`. Whereas [LynchShvartsman1997]
(§4.1–4.2, Theorem 4.5) proves atomicity over separate fixed read/write quorum families, a
broadcast abstraction, and a per-processor client request queue, this theorem proves
linearizability for Lean's concrete `(n - t)`-cardinality quorum envelope protocol with idle-only
client invocations. -/
theorem abd_linearizable {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V]
    {t : ℕ} (h2t : 2 * t < Fintype.card P) (v₀ : V)
    {s : State P (ABDState P V) (ABDMsg P V) V}
    (hr : (abdProtocol P V v₀ t).Reachable s) : Linearizable v₀ s.history := by
  obtain ⟨opTag, hg⟩ := reachable_abdGood h2t hr
  set seq := abdLinSeq opTag s.history with hseq
  obtain ⟨hnd, hmem_seq, hsorted⟩ := abdLinSeq_spec opTag s.history
  rw [← hseq] at hnd hmem_seq hsorted
  refine ⟨seq, hnd, ?_, ?_, (seqValid_iff_registerValAfter v₀ s.history seq).mpr
    ⟨fun i hi => ⟨((hmem_seq i).mp hi).1, ((hmem_seq i).mp hi).2.2⟩, ?_⟩⟩
  · intro i hi hcomp
    obtain ⟨_, _, hdr, hdw, _⟩ := hg.hist_wf i hi
    cases hst : s.history[i].status with
    | pending => simp [hst] at hcomp
    | doneRead stp rv =>
      obtain ⟨hk, hsome⟩ := hdr stp rv hst
      exact (hmem_seq i).mpr ⟨hi, hsome, by simp [OpRecord.isEligible, hk, hst]⟩
    | doneWrite stp =>
      obtain ⟨⟨_, hk⟩, hsome⟩ := hdw stp hst
      exact (hmem_seq i).mpr ⟨hi, hsome, by simp [OpRecord.isEligible, hk, hst]⟩
  · intro a ha b hb hpr
    obtain ⟨τ_a, hτ_a⟩ := Option.isSome_iff_exists.mp ((hmem_seq a).mp ha).2.1
    obtain ⟨τ_b, hτ_b⟩ := Option.isSome_iff_exists.mp ((hmem_seq b).mp hb).2.1
    exact pairwise_lt_index_of_key_lt hsorted (List.idxOf_lt_length_of_mem ha)
      (List.idxOf_lt_length_of_mem hb)
      (by simpa [List.getElem_idxOf] using abdLinKey_lt_of_prec hg hpr hτ_a hτ_b)
  · intro k hk hi_k stp r_val hst_r
    obtain ⟨τ_r, hτ_r⟩ :=
      Option.isSome_iff_exists.mp ((hmem_seq seq[k]).mp (List.getElem_mem hk)).2.1
    have hkr : s.history[seq[k]].kind = .read := ((hg.hist_wf seq[k] hi_k).2.2.1 stp r_val hst_r).1
    have hpref_le : ∀ w ∈ seq.take k, ∀ τ_w, opTag w = some τ_w → τ_w ≤ τ_r := by
      intro w hw τ_w hτ_w
      obtain ⟨m, hm_len, rfl⟩ := List.getElem_of_mem hw
      have hmk : m < k := (List.length_take ▸ hm_len).trans_le (Nat.min_le_left _ _)
      have hlt : abdLinKey opTag s.history (seq.take k)[m] <
          abdLinKey opTag s.history seq[k] := by
        simpa [List.getElem_take] using
          (List.pairwise_iff_getElem.mp hsorted) m k (hmk.trans hk) hk hmk
      exact le_of_not_gt fun hgt => lt_asymm hlt (abdLinKey_lt_of_tag_lt hτ_r hτ_w hgt)
    have all_reads : ∀ {sub : List ℕ}, (∀ x ∈ sub, x ∈ seq.take k) →
        (∀ x ∈ sub, ∀ (hx : x < s.history.length) vx τ_x,
          s.history[x].kind = .write vx → opTag x = some τ_x → τ_x ≤ τ_r → False) →
        ∀ x ∈ sub, ∃ hx : x < s.history.length, s.history[x].kind = .read := fun hsub hno x hx => by
      obtain ⟨hx_lt, hsome_x, _⟩ := (hmem_seq x).mp (List.mem_of_mem_take (hsub x hx))
      obtain ⟨τ_x, hτ_x⟩ := Option.isSome_iff_exists.mp hsome_x
      cases hkx : s.history[x].kind with
      | read => exact ⟨hx_lt, hkx⟩
      | write vx => exact absurd (hpref_le x (hsub x hx) τ_x hτ_x) (hno x hx hx_lt vx τ_x hkx hτ_x)
    rcases hg.val_valid.2.2 seq[k] hi_k stp r_val τ_r hst_r hτ_r with ⟨rfl, rfl⟩ |
        ⟨w, hw_lt, hkw, hτ_w⟩
    · exact (registerValAfter_reads (all_reads (fun _ hx => hx) fun x _ hx vx τ_x hkx hτ_x hle =>
        let ⟨seq_x, hτ_eq⟩ := hg.write_unique.1 x hx vx τ_x hkx hτ_x
        not_lt_of_ge (hτ_eq ▸ hle) (initTag_lt_nextWriteTag seq_x _))).symm
    · have hw_elig : s.history[w].isEligible := by
        cases hsw : s.history[w].status with
        | pending | doneWrite _ => simp [OpRecord.isEligible, hkw, hsw]
        | doneRead sr vr => exact absurd ((hg.hist_wf w hw_lt).2.2.1 sr vr hsw).1 (by simp [hkw])
      have hw_seq : w ∈ seq := (hmem_seq w).mpr ⟨hw_lt, by simp [hτ_w], hw_elig⟩
      have hlt_k := pairwise_lt_index_of_key_lt hsorted (List.idxOf_lt_length_of_mem hw_seq) hk
        (by simpa [List.getElem_idxOf] using (abdLinKey_lt_of_le_tag hw_lt hi_k hτ_w hτ_r le_rfl
          (Or.inl (by simp [OpKind.isRead, hkw, hkr]))))
      obtain ⟨before, after, hsplit⟩ :=
        List.append_of_mem ((List.mem_take_iff_idxOf_lt hw_seq).mpr hlt_k)
      have hafter_gt : ∀ x ∈ after, abdLinKey opTag s.history w < abdLinKey opTag s.history x :=
        (List.pairwise_cons.mp (List.pairwise_append.mp (hsplit ▸ hsorted.take)).2.1).1
      have hafter_mem : ∀ x ∈ after, x ∈ seq.take k := fun x hx => hsplit ▸ by simp [hx]
      rw [hsplit, registerValAfter_append, registerValAfter_cons, List.getElem?_eq_getElem hw_lt]
      simpa [hkw] using (registerValAfter_reads (all_reads hafter_mem
        fun x hx hx_lt vx τ_x hkx hτ_x hle => by
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact lt_asymm (hafter_gt x hx) (abdLinKey_lt_of_tag_lt hτ_x hτ_w hlt)
          · obtain rfl := hg.write_unique.2 x w hx_lt hw_lt vx r_val τ_x hkx hkw hτ_x hτ_w
            exact lt_irrefl _ (hafter_gt x hx))).symm

/-- Combined safety and fair-crash termination (`implementsAtomicRegister_abd`) for the
cardinality-quorum envelope specialization **after** [LynchShvartsman1997], §4.1–4.2 (and not the
cited Theorem 4.5 or [AttiyaBarNoyDolev1995] Theorem 4.9 endpoint): when `2 * t < Fintype.card P`,
`abdProtocol P V v₀ t` satisfies `ImplementsAtomicRegister v₀ t` over concrete point-to-point
envelopes with `(n - t)`-cardinality quorums, idle-only invocations, and eventual delivery outside
`F` (pairing `abd_linearizable` with the separate liveness property `abd_terminates`, without
read/write quorum-family generality, per-processor request queues, or cost bounds). -/
theorem implementsAtomicRegister_abd {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P]
    [DecidableEq V] {t : ℕ} (h2t : 2 * t < Fintype.card P) (v₀ : V) :
    (abdProtocol P V v₀ t).ImplementsAtomicRegister v₀ t where
  linearizable _ hr := abd_linearizable h2t v₀ hr
  terminates _ hF _ _ ha k₀ i hi₀ hc := abd_terminates h2t v₀ hF ha k₀ i hi₀ hc

end Cslib.Distributed.ABD
