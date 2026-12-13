/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation.Defs

/-!
# Internal edge-visit progress and semantic invariants for label propagation

This internal module defines the intra-component progress relation (`Step`), settled-edge and
done-slot predicates (`State.Done`, `State.Settled`), the semantic invariant (`SemInv`), and
preservation lemmas across `visit` and `List.foldl (visit labels)`. It is imported privately by
`Propagation.Scan` and `Propagation` so that these internal invariants do not leak into the
public API of `CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation`.

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.State.Done`: a slot that is visited and off the stack.
* `Cslib.Complexity.UniqueGames.Propagation.State.Settled`: an edge with both endpoints visited and
  satisfied by every surviving guess.
* `Cslib.Complexity.UniqueGames.Propagation.Step`: monotone progress within a component's search.
* `Cslib.Complexity.UniqueGames.Propagation.SemInv`: semantic invariant against a satisfying
  labelling and component seed.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.foldl_visit_step`, `foldl_visit_settled`,
  `foldl_visit_sem`, `foldl_visit_length`, `foldl_visit_get`, `foldl_visit_comp`: progress,
  settling, semantic-invariant, length, table, and component preservation across edge folds.
-/

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded

/-! ## Monotone search progress -/

section Progress

variable {α : Type}

namespace State

/-- A slot is done when it is visited and no longer on the stack. -/
@[expose] def Done (S : State α) (v : ℕ) : Prop := (S.get v).isSome ∧ v ∉ S.stack

/-- An edge is settled when both endpoints are visited and every surviving guess satisfies it. -/
@[expose] def Settled (S : State α) (e : Edge (α → α)) : Prop :=
  ∃ f h, S.get e.src = some f ∧ S.get e.dst = some h ∧
    ∀ a, S.cand a = true → e.constraint (f a) = h a

end State

/-- Monotone progress within one component's search: stored tables persist, candidates only
shrink, done slots are unchanged, every new stack entry is a newly visited slot, and no
weighted potential increases. -/
structure Step (S T : State α) : Prop where
  /-- Stored tables persist. -/
  get : ∀ v f, S.get v = some f → T.get v = some f
  /-- Candidates only shrink. -/
  cand : ∀ a, T.cand a = true → S.cand a = true
  /-- The done slots are unchanged. -/
  done : ∀ v, T.Done v ↔ S.Done v
  /-- The number of slots is unchanged. -/
  length : T.table.length = S.table.length
  /-- A new stack entry is a newly visited slot. -/
  stack : ∀ v, v ∈ T.stack → v ∈ S.stack ∨ ((S.get v).isNone ∧ (T.get v).isSome)
  /-- The component is unchanged. -/
  comp : T.comp = S.comp
  /-- No weighted potential increases. -/
  wpot : ∀ w, T.wpot w ≤ S.wpot w

/-- `Step` is reflexive. -/
private theorem Step.refl (S : State α) : Step S S :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ => Iff.rfl, rfl, fun _ h => Or.inl h, rfl, fun _ => le_rfl⟩

/-- `Step` is transitive. -/
private theorem Step.trans {S T U : State α} (h₁ : Step S T) (h₂ : Step T U) : Step S U where
  get v f h := h₂.get v f (h₁.get v f h)
  cand a h := h₁.cand a (h₂.cand a h)
  done v := (h₂.done v).trans (h₁.done v)
  length := h₂.length.trans h₁.length
  stack v hv := by
    rcases h₂.stack v hv with hv | ⟨hT, hU⟩
    · rcases h₁.stack v hv with hv | ⟨hS, hT'⟩
      · exact Or.inl hv
      · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hT'
        exact Or.inr ⟨hS, by rw [h₂.get v f hf]; rfl⟩
    · refine Or.inr ⟨?_, hU⟩
      cases hS : S.get v with
      | none => rfl
      | some f => simp [h₁.get v f hS] at hT
  comp := h₂.comp.trans h₁.comp
  wpot w := (h₂.wpot w).trans (h₁.wpot w)

/-- A settled edge stays settled along a `Step`. -/
theorem State.Settled.mono {S T : State α} {e : Edge (α → α)} (h : S.Settled e)
    (hST : Step S T) : T.Settled e := by
  obtain ⟨f, k, hf, hk, hfk⟩ := h
  exact ⟨f, k, hST.get _ _ hf, hST.get _ _ hk, fun a ha => hfk a (hST.cand a ha)⟩

/-- Pushing an unvisited slot in range is a `Step`. -/
private theorem step_push {S : State α} {w : ℕ} (hw : w < S.table.length) (hnone : S.get w = none)
    (f : α → α) : Step S (push S w f) where
  get v g hv := (get_push_ne S (ne_of_apply_ne S.get (by simp [hnone, hv])) f).trans hv
  cand _ h := h
  done v := by
    by_cases hv : w = v
    · subst hv; simp [State.Done, push, hnone]
    · simp only [State.Done, get_push_ne S hv]; simp [push, Ne.symm hv]
  length := length_push S w f
  stack v hv := by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr ⟨by simp [hnone], by simp [get_push_self hw]⟩
    · exact Or.inl hv
  comp := rfl
  wpot w' := by
    have h := Finset.sum_erase_add _ w' (mem_unvisited hw hnone)
    rw [State.wpot, unvisited_push S w f]
    simp only [State.wpot, push, List.map_cons, List.sum_cons]; omega

end Progress

/-! ## Visiting edges -/

section Visit

variable {α : Type} [DecidableEq α]

private theorem step_prune (S : State α) (e : Edge (α → α)) : Step S (prune S e) := by
  obtain ⟨p, hp⟩ := prune_eq S e
  rw [hp]
  exact ⟨fun _ _ h => h, fun a h => by simp only [Bool.and_eq_true] at h; exact h.1,
    fun _ => Iff.rfl, rfl, fun _ h => Or.inl h, rfl, fun _ => le_rfl⟩

private theorem step_extend (labels : List α) {S : State α} {e : Edge (α → α)}
    (hsrc : e.src < S.table.length) (hdst : e.dst < S.table.length) :
    Step S (extend labels S e) := by
  unfold extend
  split
  · exact step_push hdst (by assumption) _
  · exact step_push hsrc (by assumption) _
  · exact Step.refl S

/-- Visiting an edge with endpoints in range is a `Step`. -/
private theorem step_visit (labels : List α) {S : State α} {e : Edge (α → α)}
    (hsrc : e.src < S.table.length) (hdst : e.dst < S.table.length) :
    Step S (visit labels S e) :=
  (step_extend labels hsrc hdst).trans (step_prune _ e)

private theorem get_extend (labels : List α) {S : State α} (e : Edge (α → α)) {v : ℕ}
    {f : α → α} (hv : S.get v = some f) : (extend labels S e).get v = some f := by
  unfold extend
  split
  · rename_i hd
    exact (get_push_ne S (ne_of_apply_ne S.get (by simp [hd, hv])) _).trans hv
  · rename_i hs _
    exact (get_push_ne S (ne_of_apply_ne S.get (by simp [hs, hv])) _).trans hv
  · exact hv

private theorem cand_extend (labels : List α) (S : State α) (e : Edge (α → α)) :
    (extend labels S e).cand = S.cand := by
  unfold extend
  split <;> rfl

private theorem length_extend (labels : List α) (S : State α) (e : Edge (α → α)) :
    (extend labels S e).table.length = S.table.length := by
  unfold extend
  split <;> first | exact length_push _ _ _ | rfl

/-- Visiting an edge keeps the stored tables. -/
private theorem get_visit (labels : List α) {S : State α} (e : Edge (α → α)) {v : ℕ} {f : α → α}
    (hv : S.get v = some f) : (visit labels S e).get v = some f :=
  (get_prune _ e v).trans (get_extend labels e hv)

/-- Visiting an edge keeps the number of slots. -/
private theorem length_visit (labels : List α) (S : State α) (e : Edge (α → α)) :
    (visit labels S e).table.length = S.table.length := by
  obtain ⟨_, hp⟩ := prune_eq (extend labels S e) e
  simpa only [visit, hp] using length_extend labels S e

/-- Visiting an edge with a visited endpoint settles it. -/
private theorem visit_settled (labels : List α) {S : State α} {e : Edge (α → α)}
    (hsrc : e.src < S.table.length) (hdst : e.dst < S.table.length)
    (hvis : (S.get e.src).isSome ∨ (S.get e.dst).isSome) :
    (visit labels S e).Settled e := by
  obtain ⟨f, h, hf, hh⟩ : ∃ f h, (extend labels S e).get e.src = some f ∧
      (extend labels S e).get e.dst = some h := by
    cases hs : S.get e.src <;> cases hd : S.get e.dst
    · simp [hs, hd] at hvis
    · exact ⟨_, _, by simpa [extend, hs, hd] using get_push_self hsrc _, get_extend labels e hd⟩
    · exact ⟨_, _, get_extend labels e hs, by simpa [extend, hs, hd] using get_push_self hdst _⟩
    · exact ⟨_, _, get_extend labels e hs, get_extend labels e hd⟩
  refine ⟨f, h, (get_prune _ e _).trans hf, (get_prune _ e _).trans hh, fun a ha => ?_⟩
  simp only [visit, prune, hf, hh, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ha.2

/-- The semantic invariant against a satisfying labelling `τ` and a seed `s`: every stored table
sends the seed's label to the vertex's label, and the seed's label is still a candidate. -/
structure SemInv (τ : ℕ → α) (s : ℕ) (S : State α) : Prop where
  /-- Every stored table sends `τ s` to the vertex's label under `τ`. -/
  val : ∀ v f, S.get v = some f → f (τ s) = τ v
  /-- The seed's label `τ s` remains a candidate. -/
  cand : S.cand (τ s) = true

omit [DecidableEq α] in
/-- Pushing a table that sends the seed's label to the vertex's label keeps every stored table
correct. -/
private theorem SemInv.val_push {τ : ℕ → α} {s : ℕ} {S : State α} (h : SemInv τ s S) {w : ℕ}
    {g : α → α} (hg : g (τ s) = τ w) {v : ℕ} {f : α → α} (hv : (push S w g).get v = some f) :
    f (τ s) = τ v := by
  rcases eq_or_ne w v with rfl | hw
  · by_cases hlt : w < S.table.length
    · exact Option.some.inj ((get_push_self hlt _).symm.trans hv) ▸ hg
    · rw [push, State.get, List.set_eq_of_length_le (by omega)] at hv
      exact h.val _ _ hv
  · exact h.val _ _ ((get_push_ne S hw g).symm.trans hv)

private theorem sem_extend {labels : List α} (hlabels : ∀ a, a ∈ labels) {τ : ℕ → α} {s : ℕ}
    {S : State α} {e : Edge (α → α)} (hπ : Function.Injective e.constraint)
    (hsat : e.constraint (τ e.src) = τ e.dst) (h : SemInv τ s S) :
    SemInv τ s (extend labels S e) := by
  refine ⟨fun v f hv => ?_, by rw [cand_extend]; exact h.cand⟩
  unfold extend at hv
  split at hv
  · rename_i f0 hs hd
    exact h.val_push (by simp only [Function.comp_apply, h.val _ _ hs, hsat]) hv
  · rename_i h0 hs hd
    exact h.val_push
      (by simp only [Function.comp_apply, h.val _ _ hd, ← hsat, preimage_apply hπ (hlabels _)]) hv
  · exact h.val _ _ hv

private theorem sem_prune {τ : ℕ → α} {s : ℕ} {S : State α} {e : Edge (α → α)}
    (hsat : e.constraint (τ e.src) = τ e.dst) (h : SemInv τ s S) :
    SemInv τ s (prune S e) := by
  refine ⟨fun v f hv => h.val v f (by rwa [get_prune] at hv), ?_⟩
  unfold prune
  split
  · rename_i f0 h0 hs hd
    simp only [h.cand, h.val _ _ hs, h.val _ _ hd, hsat, decide_true, Bool.and_self]
  · exact h.cand

private theorem sem_visit {labels : List α} (hlabels : ∀ a, a ∈ labels) {τ : ℕ → α} {s : ℕ}
    {S : State α} {e : Edge (α → α)} (hπ : Function.Injective e.constraint)
    (hsat : e.constraint (τ e.src) = τ e.dst) (h : SemInv τ s S) :
    SemInv τ s (visit labels S e) :=
  sem_prune hsat (sem_extend hlabels hπ hsat h)

/-- Visiting a list of edges with endpoints in range is a `Step`. -/
theorem foldl_visit_step (labels : List α) (l : List (Edge (α → α))) {S : State α}
    (hl : ∀ e ∈ l, e.src < S.table.length ∧ e.dst < S.table.length) :
    Step S (l.foldl (visit labels) S) := by
  induction l generalizing S with
  | nil => exact Step.refl S
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.forall_mem_cons.1 hl
    exact (step_visit labels he.1 he.2).trans (ih (by rwa [length_visit]))

/-- Visiting a list of edges incident to a visited slot settles every edge in the list. -/
theorem foldl_visit_settled (labels : List α) {u : ℕ} (l : List (Edge (α → α)))
    {S : State α} (hl : ∀ e ∈ l, e.src < S.table.length ∧ e.dst < S.table.length)
    (hinc : ∀ e ∈ l, e.src = u ∨ e.dst = u) (hu : (S.get u).isSome) :
    ∀ e ∈ l, (l.foldl (visit labels) S).Settled e := by
  induction l generalizing S with
  | nil => simp
  | cons e l ih =>
    obtain ⟨hb, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨he, hinc⟩ := List.forall_mem_cons.1 hinc
    have hl' : ∀ d ∈ l, d.src < (visit labels S e).table.length ∧
        d.dst < (visit labels S e).table.length := by rwa [length_visit]
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hu
    rw [List.forall_mem_cons]
    refine ⟨?_, ih hl' hinc (by rw [get_visit labels e hf]; rfl)⟩
    exact (visit_settled labels hb.1 hb.2
      (he.imp (fun h : e.src = u => h ▸ hu) (fun h : e.dst = u => h ▸ hu))).mono
      (foldl_visit_step labels l hl')

/-- Visiting a list of injective edges satisfied by `τ` preserves `SemInv τ s`. -/
theorem foldl_visit_sem {labels : List α} (hlabels : ∀ a, a ∈ labels) {τ : ℕ → α}
    {s : ℕ} (l : List (Edge (α → α))) {S : State α}
    (hl : ∀ e ∈ l, Function.Injective e.constraint ∧ e.constraint (τ e.src) = τ e.dst)
    (h : SemInv τ s S) : SemInv τ s (l.foldl (visit labels) S) :=
  l.foldlRecOn (motive := SemInv τ s) _ h fun _ hT e he =>
    sem_visit hlabels (hl e he).1 (hl e he).2 hT

/-- Visiting a list of edges keeps the number of slots. -/
theorem foldl_visit_length (labels : List α) (l : List (Edge (α → α))) (S : State α) :
    (l.foldl (visit labels) S).table.length = S.table.length :=
  l.foldlRecOn (motive := fun T : State α => T.table.length = S.table.length) _ rfl fun _ hT _ _ =>
    (length_visit _ _ _).trans hT

/-- Visiting a list of edges keeps the stored tables. -/
theorem foldl_visit_get (labels : List α) (l : List (Edge (α → α))) {S : State α} {v : ℕ}
    {f : α → α} (hv : S.get v = some f) : (l.foldl (visit labels) S).get v = some f :=
  l.foldlRecOn (motive := fun T : State α => T.get v = some f) _ hv fun _ hT e _ =>
    get_visit labels e hT

/-- Visiting a list of edges keeps the processed component list unchanged. -/
theorem foldl_visit_comp (labels : List α) (l : List (Edge (α → α))) (S : State α) :
    (l.foldl (visit labels) S).comp = S.comp :=
  l.foldlRecOn (motive := fun T : State α => T.comp = S.comp) _ rfl fun T hT e _ => by
    obtain ⟨_, hp⟩ := prune_eq (extend labels T e) e
    have hext : (extend labels T e).comp = T.comp := by unfold extend; split <;> rfl
    exact (congrArg State.comp hp).trans (hext.trans hT)

end Visit

end Cslib.Complexity.UniqueGames.Propagation
