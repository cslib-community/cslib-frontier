/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Filter

/-!
# Asynchronous Message-Passing Envelopes and Fair Delivery Schedulers

Shared point-to-point message envelopes (`Envelope`), sender tagging (`tagSender`), all-to-all
broadcast (`broadcastAll`), execution slice/persistence helpers (`forall_mem_extract`,
`omega_persist_of_not_serves`), and generic fair round-robin draining schedulers built on
`Cslib.LTS.OmegaExecution.flatten_mTr` (`exists_fair_omegaExecution_of_phase`,
`exists_fair_omegaExecution_of_multisetDrain`, `exists_fair_append`).

Shared across `Cslib.Distributed.ABD`, `Cslib.Distributed.AsyncByzantine`,
`Cslib.Distributed.ApproxAgreement`, and `Cslib.Distributed.ChandyLamport`.

## Main definitions

* `Cslib.Distributed.Envelope`: point-to-point envelope carrying `src`, `dest`, and `body`.
* `Cslib.Distributed.tagSender`: tag an outgoing `(dest, body)` pair emitted by `src`.
* `Cslib.Distributed.broadcastAll`: multiset broadcasting payload `m` to every process in `P`.

## Main results

* `Cslib.Distributed.mem_broadcastAll_tag`, `Cslib.Distributed.mem_map_tagSender_broadcastAll`,
  `Cslib.Distributed.count_bind_tagSender_ite`: membership and multiplicity lemmas for tagged
  broadcasts and initial message multisets.
* `Cslib.Distributed.forall_mem_extract`, `Cslib.Distributed.omega_persist_of_not_serves`:
  extracted-slice lifting and bounded-interval persistence along `LTS.OmegaExecution`.
* `Cslib.Distributed.exists_fair_omegaExecution_of_phase`,
  `Cslib.Distributed.exists_fair_omegaExecution_of_multisetDrain`,
  `Cslib.Distributed.exists_fair_append`: fair infinite execution constructors via `flatten_mTr`.
-/

public section

namespace Cslib.Distributed

open Cslib Cslib.ωSequence

/-! ### Envelopes and broadcast helpers -/

/-- A point-to-point message envelope in transit from `src` to `dest` carrying payload `body`. -/
@[ext]
structure Envelope (P M : Type*) where
  /-- Sender process identity. -/
  src : P
  /-- Destination process identity. -/
  dest : P
  /-- Message payload. -/
  body : M
  deriving @[expose] DecidableEq

/-- Tag a `(dest, body)` pair emitted by `src` as an `Envelope`. -/
@[expose] def tagSender {P M : Type*} (src : P) : P × M → Envelope P M
  | (dest, body) => ⟨src, dest, body⟩

@[simp]
theorem tagSender_src {P M : Type*} (src : P) (pm : P × M) : (tagSender src pm).src = src := rfl

@[simp]
theorem tagSender_dest {P M : Type*} (src : P) (pm : P × M) : (tagSender src pm).dest = pm.1 := rfl

@[simp]
theorem tagSender_body {P M : Type*} (src : P) (pm : P × M) : (tagSender src pm).body = pm.2 := rfl

/-- Broadcast payload `m` to every process `q : P` (including the sender itself). -/
@[expose] def broadcastAll (P : Type*) {M : Type*} [Fintype P] (m : M) : Multiset (P × M) :=
  Finset.univ.val.map fun q => (q, m)

@[simp]
theorem card_broadcastAll {P M : Type*} [Fintype P] (m : M) :
    (broadcastAll P m).card = Fintype.card P := by
  simp [broadcastAll]

/-- Broadcasting `m` from `src` sends an envelope `⟨src, q, m⟩` to every recipient `q : P`. -/
theorem mem_broadcastAll_tag {P M : Type*} [Fintype P] (src q : P) (m : M) :
    ⟨src, q, m⟩ ∈ (broadcastAll P m).map (tagSender src) :=
  Multiset.mem_map.mpr ⟨(q, m), Multiset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩, rfl⟩

/-- An envelope `e` lies in `(broadcastAll P m).map (tagSender src)` if and only if its sender is
`src` and its payload is `m`. -/
theorem mem_map_tagSender_broadcastAll {P M : Type*} [Fintype P]
    {src : P} {m : M} {e : Envelope P M} :
    e ∈ (broadcastAll P m).map (tagSender src) ↔ e.src = src ∧ e.body = m := by
  refine ⟨fun h => ?_, fun ⟨hsrc, hbody⟩ => ?_⟩
  · simp only [broadcastAll, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at h
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · cases e; cases hsrc; cases hbody; exact mem_broadcastAll_tag _ _ _

/-- In a `Finset.univ`-bind of sender-tagged outgoing multisets skipping senders in `F`, the
multiplicity of any envelope `e` with `e.src ∉ F` depends only on `e.src`'s outgoing multiset. -/
theorem count_bind_tagSender_ite {P M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (F : Finset P) (f : P → Multiset (P × M)) {e : Envelope P M} (hnot : e.src ∉ F) :
    (Finset.univ.val.bind fun p => if p ∈ F then 0 else (f p).map (tagSender p)).count e =
      ((f e.src).map (tagSender e.src)).count e := by
  simp only [Multiset.count_bind, Finset.sum_map_val]
  rw [Finset.sum_eq_single e.src (fun p _ hne => ?_) (by simp)]
  · simp [hnot]
  split_ifs
  · exact Multiset.count_zero _
  · exact Multiset.count_eq_zero_of_notMem fun h => by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h; exact hne rfl

/-! ### Execution extraction and persistence helpers -/

/-- If `P (xs j)` holds for every `j ≥ k₀`, then `P` holds for every element of `xs.extract k₀ k₁`.
-/
theorem forall_mem_extract {α : Type*} {xs : ωSequence α} {P : α → Prop} {k₀ k₁ : ℕ}
    (h : ∀ j, k₀ ≤ j → P (xs j)) : ∀ a ∈ xs.extract k₀ k₁, P a := fun _ ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [xs.get_extract (by simpa [ωSequence.length_extract] using hi)]
  exact h (k₀ + i) (Nat.le_add_right k₀ i)

/-- If a state predicate `Q` is preserved across every transition whose action does not satisfy
`Done`, then `Q (ss k)` persists to `Q (ss j)` whenever `k ≤ j` and no action in `[k, j)`
satisfies `Done`. -/
theorem omega_persist_of_not_serves {State Action : Type*} {lts : LTS State Action}
    {Q : State → Prop} {Done : Action → Prop}
    (hstep : ∀ {s a s'}, lts.Tr s a s' → Q s → ¬ Done a → Q s')
    {ss : ωSequence State} {xs : ωSequence Action} (hexec : lts.OmegaExecution ss xs)
    {k j : ℕ} (hkj : k ≤ j) (hQ : Q (ss k))
    (hnot : ∀ i, k ≤ i → i < j → ¬ Done (xs i)) : Q (ss j) := by
  induction j, hkj using Nat.le_induction with
  | base => exact hQ
  | succ j hkj ih =>
    exact hstep (hexec j) (ih fun i hki hij => hnot i hki (Nat.lt_succ_of_lt hij))
      (hnot j hkj (Nat.lt_succ_self j))

/-! ### Generic fair phase-flattening and multiset-draining schedulers -/

/-- **Generic fair phase-flattening scheduler:** given a state invariant `Inv`, an action predicate
`ActPred`, a fair-obligation predicate `Pending x s` / `Serves x a`, a stutter action preserving
`Inv`, and a phase builder `phase` producing a valid `Inv`-preserving `ActPred`-trace serving every
currently `Pending` obligation, any `Inv`-state `s₀` extends to a fair infinite execution whose
actions all satisfy `ActPred`. Empty phases are automatically padded with `[stutter]`. -/
theorem exists_fair_omegaExecution_of_phase {State Action ι : Type*} {lts : LTS State Action}
    {Inv : State → Prop} {ActPred : Action → Prop}
    {Pending : ι → State → Prop} {Serves : ι → Action → Prop}
    (stutter : Action) (phase : State → List Action × State)
    {s₀ : State} (hinv₀ : Inv s₀)
    (hstutter : ∀ s, Inv s → lts.Tr s stutter s) (hstutter_act : ActPred stutter)
    (hphase : ∀ s, Inv s →
      let res := phase s
      lts.MTr s res.1 res.2 ∧ Inv res.2 ∧
      (∀ a ∈ res.1, ActPred a) ∧ (∀ x, Pending x s → ∃ a ∈ res.1, Serves x a))
    (hpersist : ∀ {s a s' x}, lts.Tr s a s' → Pending x s → ¬ Serves x a → Pending x s') :
    ∃ ss xs, ss 0 = s₀ ∧ lts.OmegaExecution ss xs ∧
      (∀ x k, Pending x (ss k) → ∃ j, k ≤ j ∧ Serves x (xs j)) ∧ ∀ k, ActPred (xs k) := by
  let step (s : State) : List Action × State :=
    let res := phase s; if res.1.isEmpty then ([stutter], s) else res
  have hstep (s : State) (hinv : Inv s) :
      let res := step s
      lts.MTr s res.1 res.2 ∧ 0 < res.1.length ∧ Inv res.2 ∧
      (∀ a ∈ res.1, ActPred a) ∧ (∀ x, Pending x s → ∃ a ∈ res.1, Serves x a) := by
    obtain ⟨hmtr, hinv', hact, hserv⟩ := hphase s hinv
    dsimp only [step]
    cases hemp : (phase s).1.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hmtr, List.length_pos_iff_ne_nil.mpr (List.isEmpty_eq_false_iff.mp hemp),
        hinv', hact, hserv⟩
    · have hnil : (phase s).1 = [] := List.isEmpty_iff.mp hemp
      simp only [↓reduceIte, List.length_singleton, Nat.zero_lt_one, true_and,
        List.mem_singleton, forall_eq]
      exact ⟨LTS.MTr.single lts (hstutter s hinv), hinv, hstutter_act,
        fun x hx => let ⟨_, ha, _⟩ := hserv x hx; by simp [hnil] at ha⟩
  let seq : ℕ → List Action × State := Nat.rec ([], s₀) fun _ r => step r.2
  have hinv_seq (k : ℕ) : Inv (seq k).2 := Nat.rec hinv₀ (fun _ ih => (hstep _ ih).2.2.1) k
  let ts : ωSequence State := ωSequence.mk fun k => (seq k).2
  let xls : ωSequence (List Action) := (ωSequence.mk fun k => (seq k).1).tail
  have hseg (k : ℕ) :
      lts.MTr (ts k) (xls k) (ts (k + 1)) ∧ 0 < (xls k).length ∧ Inv (ts (k + 1)) ∧
      (∀ a ∈ xls k, ActPred a) ∧ (∀ x, Pending x (ts k) → ∃ a ∈ xls k, Serves x a) :=
    hstep (seq k).2 (hinv_seq k)
  have hpos : ∀ k, 0 < (xls k).length := fun k => (hseg k).2.1
  let : Inhabited Action := ⟨stutter⟩
  obtain ⟨ss, hexec, hts⟩ := LTS.OmegaExecution.flatten_mTr (fun k => (hseg k).1) hpos
  refine ⟨ss, xls.flatten, by simpa [cumLen_zero, ts, seq] using hts 0, hexec, ?_, ?_⟩
  · intro x k hx
    by_contra! hnot
    have hk_le : k ≤ xls.cumLen k := (cumLen_strictMono hpos).id_le k
    have hx_cum : Pending x (ts k) := hts k ▸
      omega_persist_of_not_serves (fun htr hq hns => hpersist htr hq hns) hexec hk_le hx
        fun i hki _ => hnot i hki
    obtain ⟨a, ha_mem, ha_serv⟩ := (hseg k).2.2.2.2 x hx_cum
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ha_mem
    exact hnot (xls.cumLen k + i) (hk_le.trans (Nat.le_add_right _ _))
      (by rwa [flatten_get_add xls hi hpos, heq])
  · exact (forall_flatten_iff hpos ActPred).mpr fun k =>
      List.forall_iff_forall_mem.mpr (hseg k).2.2.2.1

private lemma mTr_map_deliver {State Action Item : Type*} [DecidableEq Item]
    {lts : LTS State Action} {msgs : State → Multiset Item} {P : Item → Prop}
    {deliverAct : Item → Action} {doDeliver : Item → State → State}
    (hdeliver_tr : ∀ s e, e ∈ msgs s → P e → lts.Tr s (deliverAct e) (doDeliver e s))
    (hdeliver_msgs : ∀ s e, (msgs s).erase e ≤ msgs (doDeliver e s))
    (s : State) (es : List Item) (hle : Multiset.ofList es ≤ msgs s) (hP : ∀ e ∈ es, P e) :
    lts.MTr s (es.map deliverAct) (es.foldl (fun st e => doDeliver e st) s) := by
  induction es generalizing s with
  | nil => exact .refl
  | cons e es ih =>
    have hcons : e ::ₘ Multiset.ofList es ≤ msgs s := by simpa using hle
    exact .stepL (hdeliver_tr s e (Multiset.mem_of_le hle (by simp)) (hP e List.mem_cons_self))
      (ih (doDeliver e s)
        (le_trans (by simpa using Multiset.erase_le_erase e hcons) (hdeliver_msgs s e))
        fun x hx => hP x (List.mem_cons_of_mem e hx))

/-- **Generic fair multiset-draining scheduler:** every state `s₀` of a multiset-delivery LTS
extends to an infinite fair execution in which every in-flight item `e ∈ msgs s` satisfying `P e`
is eventually delivered by `deliverAct e` and every action satisfies `ActPred`. -/
theorem exists_fair_omegaExecution_of_multisetDrain {State Action Item : Type*} [DecidableEq Item]
    {lts : LTS State Action} {msgs : State → Multiset Item} {P : Item → Prop}
    (deliverAct : Item → Action) (doDeliver : Item → State → State) (stutter : Action)
    (ActPred : Action → Prop) (s₀ : State)
    (hdeliver_tr : ∀ s e, e ∈ msgs s → P e → lts.Tr s (deliverAct e) (doDeliver e s))
    (hdeliver_msgs : ∀ s e, (msgs s).erase e ≤ msgs (doDeliver e s))
    (hstutter_tr : ∀ s, lts.Tr s stutter s)
    (hpersist : ∀ {s a s' e}, lts.Tr s a s' → e ∈ msgs s → a ≠ deliverAct e → e ∈ msgs s')
    (hact_deliver : ∀ e, P e → ActPred (deliverAct e)) (hact_stutter : ActPred stutter) :
    ∃ ss xs, ss 0 = s₀ ∧ lts.OmegaExecution ss xs ∧
      (∀ e, P e → ∀ k, e ∈ msgs (ss k) → ∃ j, k ≤ j ∧ xs j = deliverAct e) ∧
      ∀ k, ActPred (xs k) := by
  classical
  obtain ⟨ss, xs, h0, hexec, hfair, hact⟩ :=
    exists_fair_omegaExecution_of_phase (lts := lts) (Inv := fun _ => True) (ActPred := ActPred)
      (Pending := fun e s => P e ∧ e ∈ msgs s) (Serves := fun e a => a = deliverAct e) stutter
      (fun s => let es := ((msgs s).filter P).toList
        (es.map deliverAct, es.foldl (fun st e => doDeliver e st) s))
      trivial (fun s _ => hstutter_tr s) hact_stutter
      (fun s _ => by
        have hP : ∀ e ∈ ((msgs s).filter P).toList, P e := fun e he =>
          (Multiset.mem_filter.mp (Multiset.mem_toList.mp he)).2
        exact ⟨mTr_map_deliver hdeliver_tr hdeliver_msgs s _
            (by simpa only [Multiset.coe_toList] using Multiset.filter_le P (msgs s)) hP,
          trivial,
          by simpa only [List.forall_mem_map] using fun e he => hact_deliver e (hP e he),
          fun e ⟨heP, hem⟩ => ⟨deliverAct e,
            List.mem_map.mpr ⟨e, Multiset.mem_toList.mpr (Multiset.mem_filter.mpr ⟨hem, heP⟩), rfl⟩,
            rfl⟩⟩)
      (fun htr ⟨heP, hem⟩ hne => ⟨heP, hpersist htr hem hne⟩)
  exact ⟨ss, xs, h0, hexec, fun e heP k hem => hfair e k ⟨heP, hem⟩, hact⟩

/-- Prepending a finite trace `hmtr : lts.MTr s₀ xl s` to a fair infinite suffix `(ss', xs')`
starting at `s` yields a fair infinite execution `(ss, xl ++ω xs')` starting at `s₀`, visiting `s`
at step `xl.length`, and satisfying `ActPred` from `xl.length` onward. -/
theorem exists_fair_append {State Action ι : Type*} {lts : LTS State Action}
    {P : ι → Prop} {Ready : ι → State → Prop} {Serves : ι → Action → Prop}
    {ActPred : Action → Prop}
    {s₀ s : State} {xl : List Action} (hmtr : lts.MTr s₀ xl s)
    {ss' : ωSequence State} {xs' : ωSequence Action}
    (h0 : ss' 0 = s) (hexec : lts.OmegaExecution ss' xs')
    (hfair : ∀ x, P x → ∀ k, Ready x (ss' k) → ∃ j, k ≤ j ∧ Serves x (xs' j))
    (hact : ∀ k, ActPred (xs' k))
    (hpersist : ∀ {u a u' x}, lts.Tr u a u' → Ready x u → ¬ Serves x a → Ready x u') :
    ∃ ss xs k,
      (ss 0 = s₀ ∧ lts.OmegaExecution ss xs ∧
        ∀ x, P x → ∀ m, Ready x (ss m) → ∃ j, m ≤ j ∧ Serves x (xs j)) ∧
      ss k = s ∧ ∀ j, k ≤ j → ActPred (xs j) := by
  obtain ⟨ss, hω, hstart, hat, hdrop⟩ := hexec.append hmtr h0
  have hss' (n : ℕ) : ss (xl.length + n) = ss' n := by rw [← hdrop, get_drop]
  refine ⟨ss, xl ++ω xs', xl.length, ⟨hstart, hω, ?_⟩, hat, fun j hle => ?_⟩
  · intro x hx m hm
    by_contra! hnot
    have hmem : Ready x (ss' (m - xl.length)) := hss' (m - xl.length) ▸
      omega_persist_of_not_serves (fun htr hq hns => hpersist htr hq hns) hω (by omega) hm
        fun i hmi _ => hnot i hmi
    obtain ⟨j, _, hj⟩ := hfair x hx (m - xl.length) hmem
    exact hnot (xl.length + j) (by omega) (by simpa [get_append_right] using hj)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [get_append_right] using hact d

end Cslib.Distributed
