/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Relation

/-!
# Finite-word rewriting

A pair of words gives a rewrite rule. The rewriting relation applies a rule inside an arbitrary
prefix and suffix. We retain the `PostCorrespondence` namespace and its top and bottom convention
so the existing correspondence constructions use the same rules.

## Main definitions

* `Cslib.PostCorrespondence.Domino`: a pair of words, its top and its bottom.
* `Cslib.PostCorrespondence.Domino.map`: image of a domino under a symbol map.
* `Cslib.PostCorrespondence.Domino.Rewrites`: one rewriting step by a single domino.
* `Cslib.PostCorrespondence.Rewrites`: one rewriting step replacing an occurrence of a domino's
  top word by its bottom word.

## Main results

* `Cslib.PostCorrespondence.Domino.exists_rewrites_iff_isInfix`: a domino is applicable to a word
  iff its top occurs as an infix.
* `Cslib.PostCorrespondence.Domino.rewrites_map_append_iff`,
  `Cslib.PostCorrespondence.Domino.isInfix_map_append_iff`,
  `Cslib.PostCorrespondence.Domino.isInfix_map_iff`: rewriting and applicability of a mapped domino
  against a mapped word (optionally followed by a disjoint suffix).
* `Cslib.PostCorrespondence.Rewrites.mono`: enlarging the rule set preserves single-step rewriting.
* `Cslib.PostCorrespondence.Rewrites.append_left`,
  `Cslib.PostCorrespondence.Rewrites.append_right`: single rewriting steps are closed under
  prepending and appending arbitrary words.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_append_left`,
  `Cslib.PostCorrespondence.reflTransGen_rewrites_append_right`: multi-step rewriting is closed
  under prepending and appending arbitrary words.
* `Cslib.PostCorrespondence.eq_of_append_cons_of_forall_not`: unique splitting of a list around a
  marker satisfying a predicate absent from both sides.
-/

public section

namespace Cslib.PostCorrespondence

open Relation

variable {α β : Type*}

-- Exposed so that `decide` can evaluate the derived `DecidableEq` instance in client modules.
@[expose] public section DominoDef

/-- A domino: a pair of words, its top and its bottom. -/
structure Domino (α : Type*) where
  /-- The top word. -/
  top : List α
  /-- The bottom word. -/
  bottom : List α
deriving DecidableEq

end DominoDef

namespace Domino

/-- Map both words of a domino along `f`. -/
@[expose] def map (f : α → β) (d : Domino α) : Domino β :=
  ⟨d.top.map f, d.bottom.map f⟩

@[simp] theorem map_top (f : α → β) (d : Domino α) : (d.map f).top = d.top.map f := rfl

@[simp] theorem map_bottom (f : α → β) (d : Domino α) : (d.map f).bottom = d.bottom.map f := rfl

/-- One rewriting step replacing an occurrence of `d.top` by `d.bottom`. -/
@[expose] def Rewrites (d : Domino α) (u v : List α) : Prop :=
  ∃ p s, u = p ++ d.top ++ s ∧ v = p ++ d.bottom ++ s

theorem Rewrites.append_left {d : Domino α} {u v : List α} (h : d.Rewrites u v) (w : List α) :
    d.Rewrites (w ++ u) (w ++ v) := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨w ++ p, s, by simp only [List.append_assoc], by simp only [List.append_assoc]⟩

theorem Rewrites.append_right {d : Domino α} {u v : List α} (h : d.Rewrites u v) (w : List α) :
    d.Rewrites (u ++ w) (v ++ w) := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨p, s ++ w, by simp only [List.append_assoc], by simp only [List.append_assoc]⟩

/-- If `a` does not occur in `d.top`, any rewriting step by `d` preserves membership of `a`. -/
theorem Rewrites.mem_of_notMem_top {d : Domino α} {u v : List α} {a : α}
    (ha : a ∉ d.top) (h : d.Rewrites u v) (hu : a ∈ u) : a ∈ v := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  rcases List.mem_append.mp hu with hpt | hs
  · exact List.mem_append_left _
      (List.mem_append_left _ ((List.mem_append.mp hpt).resolve_right ha))
  · exact List.mem_append_right _ hs

/-- If a singleton-top domino `[a] → rhs` rewrites `u`, then `a ∈ u`. -/
theorem Rewrites.mem_of_top_singleton {a : α} {rhs u v : List α}
    (h : (Domino.mk [a] rhs).Rewrites u v) : a ∈ u := by
  obtain ⟨p, s, rfl, -⟩ := h
  simp

/-- A domino can rewrite `u` iff `d.top` occurs as a contiguous factor (infix) of `u`. -/
theorem exists_rewrites_iff_isInfix (d : Domino α) (u : List α) :
    (∃ v, d.Rewrites u v) ↔ d.top.IsInfix u := by
  constructor
  · rintro ⟨_, p, s, rfl, -⟩
    exact ⟨p, s, rfl⟩
  · rintro ⟨p, s, rfl⟩
    exact ⟨p ++ d.bottom ++ s, p, s, rfl, rfl⟩

/-- Applying a symbol map preserves single-domino rewriting. -/
theorem Rewrites.map (f : α → β) {d : Domino α} {u v : List α} (h : d.Rewrites u v) :
    (d.map f).Rewrites (u.map f) (v.map f) := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨p.map f, s.map f, by simp [Domino.map], by simp [Domino.map]⟩

/-- If `f` is injective, rewriting `u.map f` by `d.map f` corresponds to rewriting `u` by `d`. -/
theorem rewrites_map_iff {f : α → β} (hf : Function.Injective f) {d : Domino α} {u : List α}
    {w : List β} :
    (d.map f).Rewrites (u.map f) w ↔ ∃ v, d.Rewrites u v ∧ w = v.map f := by
  constructor
  · rintro ⟨p', s', hu, rfl⟩
    rw [List.append_assoc, List.map_eq_append_iff] at hu
    obtain ⟨p, r, rfl, rfl, hr⟩ := hu
    rw [List.map_eq_append_iff] at hr
    obtain ⟨t, s, rfl, ht, rfl⟩ := hr
    have htd : t = d.top := (List.map_injective_iff.mpr hf) ht
    subst htd
    exact ⟨p ++ d.bottom ++ s, ⟨p, s, by simp [List.append_assoc], rfl⟩, by simp [Domino.map]⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv.map f

/-- If `f` is injective, `d.top` is nonempty, and no letter of `z` lies in the range of `f`,
then `d.map f` rewrites `u.map f ++ z` iff `d` rewrites `u` with `z` unchanged. -/
theorem rewrites_map_append_iff {f : α → β} (hf : Function.Injective f) {d : Domino α}
    (hd : d.top ≠ []) {u : List α} {z w : List β} (hz : ∀ b ∈ z, b ∉ Set.range f) :
    (d.map f).Rewrites (u.map f ++ z) w ↔ ∃ v, d.Rewrites u v ∧ w = v.map f ++ z := by
  constructor
  · rintro ⟨p', s', hu, rfl⟩
    rcases List.append_eq_append_iff.mp hu with ⟨c, hpc, hzs⟩ | ⟨c, huc, hzs⟩
    · cases c with
      | nil =>
        have hrew : (d.map f).Rewrites (u.map f) (p' ++ (d.map f).bottom ++ []) :=
          ⟨p', [], by simpa using hpc.symm, rfl⟩
        obtain ⟨v, hv, hvw⟩ := (rewrites_map_iff hf).mp hrew
        exact ⟨v, hv, by simpa [hzs] using congrArg (· ++ s') hvw⟩
      | cons b bs =>
        exfalso
        have hne : (b :: bs) ≠ [] := List.cons_ne_nil _ _
        have hmem_z : (b :: bs).getLast hne ∈ z := by
          rw [hzs]
          exact List.mem_append_left _ (List.getLast_mem hne)
        have htop_ne : (d.map f).top ≠ [] := by simpa [Domino.map] using hd
        have hlast := congrArg (fun l => l.getLast?) hpc
        rw [List.getLast?_append_of_ne_nil _ htop_ne, List.getLast?_append_of_ne_nil _ hne,
          List.getLast?_eq_some_getLast htop_ne, List.getLast?_eq_some_getLast hne,
          Option.some.injEq] at hlast
        have hmem_top : (b :: bs).getLast hne ∈ d.top.map f := by
          rw [← hlast]
          exact List.getLast_mem htop_ne
        obtain ⟨a, -, ha⟩ := List.mem_map.mp hmem_top
        exact hz _ hmem_z ⟨a, ha⟩
    · have hrew : (d.map f).Rewrites (u.map f) (p' ++ (d.map f).bottom ++ c) :=
        ⟨p', c, huc, rfl⟩
      obtain ⟨v, hv, hvw⟩ := (rewrites_map_iff hf).mp hrew
      exact ⟨v, hv, by rw [hzs, ← List.append_assoc, hvw]⟩
  · rintro ⟨v, hv, rfl⟩
    exact (hv.map f).append_right z

/-- Under the same disjoint-suffix hypotheses, `d.map f` is applicable to `u.map f ++ z` iff `d` is
applicable to `u`. -/
theorem isInfix_map_append_iff {f : α → β} (hf : Function.Injective f) {d : Domino α}
    {u : List α} {z : List β} (hz : ∀ b ∈ z, b ∉ Set.range f) :
    (d.map f).top.IsInfix (u.map f ++ z) ↔ d.top.IsInfix u := by
  by_cases hd : d.top = []
  · simp [hd]
  · rw [← exists_rewrites_iff_isInfix, ← exists_rewrites_iff_isInfix]
    exact ⟨fun ⟨_, hw⟩ => let ⟨v, hv, _⟩ := (rewrites_map_append_iff hf hd hz).mp hw; ⟨v, hv⟩,
      fun ⟨v, hv⟩ => ⟨v.map f ++ z, (rewrites_map_append_iff hf hd hz).mpr ⟨v, hv, rfl⟩⟩⟩

/-- If `f` is injective, `(d.map f).top` occurs as an infix of `u.map f` iff `d.top` occurs as an
infix of `u`. -/
theorem isInfix_map_iff {f : α → β} (hf : Function.Injective f) {d : Domino α} {u : List α} :
    (d.map f).top.IsInfix (u.map f) ↔ d.top.IsInfix u := by
  simpa using isInfix_map_append_iff hf (d := d) (u := u) (z := []) (by simp)

/-- If `a` occurs neither in `p` nor in `q`, then replacing `[a]` by `rhs` in `p ++ [a] ++ q`
uniquely produces `p ++ rhs ++ q`. -/
theorem rewrites_unique_elem {a : α} {p q rhs v : List α} (hp : a ∉ p) (hq : a ∉ q)
    (hrew : (Domino.mk [a] rhs).Rewrites (p ++ [a] ++ q) v) :
    v = p ++ rhs ++ q := by
  obtain ⟨p', s', heq, rfl⟩ := hrew
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at heq
  rcases List.append_eq_append_iff.mp heq with ⟨c, rfl, hsc⟩ | ⟨c, rfl, hsc⟩
  · cases c with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at hsc ⊢
      rw [hsc]
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hsc
      exact (hq (by rw [hsc.2]; simp)).elim
  · cases c with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at hsc ⊢
      rw [hsc]
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hsc
      exact (hp (by simp [hsc.1])).elim

/-- Replacing `[a]` by `rhs` in the singleton word `[a]` uniquely yields `rhs`. -/
theorem rewrites_singleton_self {a : α} {rhs v : List α}
    (hrew : (Domino.mk [a] rhs).Rewrites [a] v) : v = rhs := by
  simpa using rewrites_unique_elem List.not_mem_nil List.not_mem_nil (by simpa using hrew)

end Domino

/-- One rewriting step with a set `R` of dominoes, read as a semi-Thue system: an occurrence of the
top word of a domino of `R` is replaced by its bottom word. -/
@[expose] def Rewrites (R : Domino α → Prop) (u v : List α) : Prop :=
  ∃ p d s, R d ∧ u = p ++ d.top ++ s ∧ v = p ++ d.bottom ++ s

/-- Multi-rule rewriting is the union of single-domino rewriting over `R`. -/
theorem rewrites_iff_exists_domino {R : Domino α → Prop} {u v : List α} :
    Rewrites R u v ↔ ∃ d, R d ∧ d.Rewrites u v := by
  constructor
  · rintro ⟨p, d, s, hd, hu, hv⟩
    exact ⟨d, hd, p, s, hu, hv⟩
  · rintro ⟨d, hd, p, s, hu, hv⟩
    exact ⟨p, d, s, hd, hu, hv⟩

/-- Enlarging the rule set preserves single-step rewriting. -/
theorem Rewrites.mono {R₁ R₂ : Domino α → Prop} (hsub : ∀ d, R₁ d → R₂ d)
    {u v : List α} (h : Rewrites R₁ u v) : Rewrites R₂ u v := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  exact ⟨p, d, s, hsub d hd, rfl, rfl⟩

theorem Rewrites.append_left {R : Domino α → Prop} {u v : List α} (h : Rewrites R u v)
    (w : List α) : Rewrites R (w ++ u) (w ++ v) := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  exact ⟨w ++ p, d, s, hd, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

theorem Rewrites.append_right {R : Domino α → Prop} {u v : List α} (h : Rewrites R u v)
    (w : List α) : Rewrites R (u ++ w) (v ++ w) := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  exact ⟨p, d, s ++ w, hd, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

theorem reflTransGen_rewrites_append_left {R : Domino α → Prop} {u v : List α}
    (h : ReflTransGen (Rewrites R) u v) (w : List α) :
    ReflTransGen (Rewrites R) (w ++ u) (w ++ v) :=
  ReflTransGen.lift (w ++ ·) (fun _ _ (h : Rewrites R _ _) => h.append_left w) _ _ h

theorem reflTransGen_rewrites_append_right {R : Domino α → Prop} {u v : List α}
    (h : ReflTransGen (Rewrites R) u v) (w : List α) :
    ReflTransGen (Rewrites R) (u ++ w) (v ++ w) :=
  ReflTransGen.lift (· ++ w) (fun _ _ (h : Rewrites R _ _) => h.append_right w) _ _ h

/-- Unique splitting around a marker satisfying `P`: if `P y` and no element of `u` or `v`
satisfies `P`, then `p ++ y :: s = u ++ x :: v` forces `p = u`, `y = x`, and `s = v`. -/
theorem eq_of_append_cons_of_forall_not {P : α → Prop} {x y : α} (hy : P y)
    {p s u v : List α} (hu : ∀ z ∈ u, ¬P z) (hv : ∀ z ∈ v, ¬P z)
    (heq : p ++ y :: s = u ++ x :: v) : p = u ∧ y = x ∧ s = v := by
  induction p generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl, List.cons.inj heq⟩
    | cons a u' => exact absurd hy (hu y ((List.cons.inj heq).1 ▸ List.mem_cons_self))
  | cons a p' ih =>
    cases u with
    | nil =>
      exact absurd hy (hv y ((List.cons.inj heq).2 ▸ List.mem_append_right p' List.mem_cons_self))
    | cons b u' =>
      obtain ⟨rfl, hrest⟩ := List.cons.inj heq
      obtain ⟨h1, h2, h3⟩ := ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)) hrest
      exact ⟨congrArg (a :: ·) h1, h2, h3⟩

end Cslib.PostCorrespondence
