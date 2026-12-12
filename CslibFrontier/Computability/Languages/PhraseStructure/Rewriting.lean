/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.WordRewrite
import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Semi-Thue rewriting laws for grammar normal forms

Extends `CslibFrontier.Foundations.Computability.WordRewrite` (`Cslib.PostCorrespondence.Domino`,
`Cslib.PostCorrespondence.Rewrites`) with structural rewriting lemmas used across phrase-structure
and context-sensitive grammar transformations:

* monotonicity in the rule set, functoriality along symbol maps, and reversal;
* unique marker splitting (`eq_of_append_cons_of_forall_not`);
* the **barrier fusion lemma** (`reflTransGen_rewrites_barrier_iff`): replacing a rule
  `u₁ ++ u₂ → v₁ ++ v₂` by two rules `u₁ → v₁ ++ [z]` and `z :: u₂ → v₂` with a fresh separator
  symbol `z` preserves reachability between `z`-free words;
* the **context-sensitive pair-swap simulation** (`reflTransGen_rewrites_pairSwap_iff`): replacing a
  length-2 rule `A B → C D` by the four context-sensitive rules `A B → Z₁ B`, `Z₁ B → Z₁ Z₂`,
  `Z₁ Z₂ → C Z₂`, `C Z₂ → C D` preserves reachability between `{Z₁, Z₂}`-free words whenever all
  other rules are non-erasing with nonempty left-hand sides.

## Main definitions

* `Cslib.PostCorrespondence.Domino.reverse`: reverse both words of a domino.

## Main results

* `Cslib.PostCorrespondence.reflTransGen_rewrites_mono`: monotonicity in the rule set.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_map_iff`: injective letter maps preserve and
  reflect rewriting.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_reverse_iff`: reversing every rule reverses the
  rewriting relation.
* `Cslib.PostCorrespondence.eq_of_append_cons_of_forall_not`: unique splitting of a list around a
  marker satisfying a predicate absent from both sides.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_barrier_iff`: barrier fusion for splitting rules
  with a fresh separator symbol.
* `Cslib.PostCorrespondence.reflTransGen_rewrites_pairSwap_iff`: four-step context-sensitive
  simulation of a binary rewrite rule `A B → C D`.
-/

public section

namespace Cslib.PostCorrespondence

open Relation

variable {α β : Type*}

/-! ### Domino reversal and basic functoriality -/

/-- Reverse both words of a domino. -/
@[expose] def Domino.reverse (d : Domino α) : Domino α :=
  ⟨d.top.reverse, d.bottom.reverse⟩

@[simp] theorem Domino.reverse_top (d : Domino α) : d.reverse.top = d.top.reverse := rfl

@[simp] theorem Domino.reverse_bottom (d : Domino α) : d.reverse.bottom = d.bottom.reverse := rfl

@[simp] theorem Domino.reverse_reverse (d : Domino α) : d.reverse.reverse = d := by
  cases d
  simp [Domino.reverse]

theorem Rewrites.mono {R S : Domino α → Prop} (hRS : ∀ d, R d → S d) {u v : List α}
    (h : Rewrites R u v) : Rewrites S u v := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  exact ⟨p, d, s, hRS d hd, rfl, rfl⟩

theorem reflTransGen_rewrites_mono {R S : Domino α → Prop} (hRS : ∀ d, R d → S d) {u v : List α}
    (h : ReflTransGen (Rewrites R) u v) : ReflTransGen (Rewrites S) u v :=
  ReflTransGen.lift id (fun _ _ hr => Rewrites.mono hRS hr) _ _ h

theorem Rewrites.map {R : Domino α → Prop} {S : Domino β → Prop} (f : α → β)
    (hRS : ∀ d, R d → S (d.map f)) {u v : List α} (h : Rewrites R u v) :
    Rewrites S (u.map f) (v.map f) := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  exact ⟨p.map f, d.map f, s.map f, hRS d hd, by simp [Domino.map], by simp [Domino.map]⟩

theorem reflTransGen_rewrites_map {R : Domino α → Prop} {S : Domino β → Prop} (f : α → β)
    (hRS : ∀ d, R d → S (d.map f)) {u v : List α} (h : ReflTransGen (Rewrites R) u v) :
    ReflTransGen (Rewrites S) (u.map f) (v.map f) :=
  ReflTransGen.lift (List.map f) (fun _ _ hr => hr.map f hRS) _ _ h

theorem reflTransGen_rewrites_map_iff {R : Domino α → Prop} {f : α → β}
    (hf : Function.Injective f) {u v : List α} :
    ReflTransGen (Rewrites (fun e => ∃ d, R d ∧ e = d.map f)) (u.map f) (v.map f) ↔
      ReflTransGen (Rewrites R) u v := by
  constructor
  · intro h
    suffices ∀ y, ReflTransGen (Rewrites (fun e => ∃ d, R d ∧ e = d.map f)) (u.map f) y →
        ∃ w, y = w.map f ∧ ReflTransGen (Rewrites R) u w by
      obtain ⟨w, hw, hder⟩ := this _ h
      exact (List.map_injective_iff.mpr hf hw) ▸ hder
    intro y hy
    induction hy with
    | refl => exact ⟨u, rfl, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨w, rfl, hder⟩ := ih
      obtain ⟨_, ⟨d, hd, rfl⟩, hrew⟩ := rewrites_iff_exists_domino.mp hstep
      obtain ⟨w', hrew', rfl⟩ := (Domino.rewrites_map_iff hf).mp hrew
      exact ⟨w', rfl, hder.tail (rewrites_iff_exists_domino.mpr ⟨d, hd, hrew'⟩)⟩
  · exact reflTransGen_rewrites_map f fun d hd => ⟨d, hd, rfl⟩

theorem Rewrites.reverse {R : Domino α → Prop} {u v : List α} (h : Rewrites R u v) :
    Rewrites (fun e => R e.reverse) u.reverse v.reverse := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  refine ⟨s.reverse, d.reverse, p.reverse, by simpa using hd, ?_, ?_⟩ <;>
    simp [List.append_assoc]

theorem reflTransGen_rewrites_reverse_iff {R : Domino α → Prop} {u v : List α} :
    ReflTransGen (Rewrites (fun e => R e.reverse)) u.reverse v.reverse ↔
      ReflTransGen (Rewrites R) u v := by
  constructor
  · intro h
    have h' :
        ReflTransGen (Rewrites fun e => R e.reverse.reverse) u.reverse.reverse v.reverse.reverse :=
      ReflTransGen.lift List.reverse (fun _ _ hr => hr.reverse) _ _ h
    simpa only [List.reverse_reverse, Domino.reverse_reverse] using h'
  · exact ReflTransGen.lift List.reverse (fun _ _ hr => hr.reverse) _ _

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

/-! ### Barrier fusion lemma -/

private theorem append_singleton_eq_append_split {L R p u s : List α} {z : α}
    (heq : L ++ [z] ++ R = p ++ u ++ s) (hz : z ∉ u) :
    (∃ q, L = p ++ u ++ q ∧ q ++ [z] ++ R = s) ∨
      (∃ q, p = L ++ [z] ++ q ∧ R = q ++ u ++ s) := by
  by_cases hle : p.length + u.length ≤ L.length
  · left
    refine ⟨L.drop (p.length + u.length), ?_, ?_⟩
    · have h2 := congrArg (List.take (p.length + u.length)) heq
      rw [List.append_assoc L, List.take_append_of_le_length hle,
        List.take_left' (by rw [List.length_append])] at h2
      have htd := List.take_append_drop (p.length + u.length) L
      rw [h2] at htd
      exact htd.symm
    · have h3 := congrArg (List.drop (p.length + u.length)) heq
      rw [List.append_assoc L, List.drop_append_of_le_length hle,
        List.drop_left' (by rw [List.length_append])] at h3
      simpa [List.append_assoc] using h3
  · have hlt : L.length < p.length := by
      by_contra hge
      have hidx : L.length - p.length < u.length := by omega
      have hget := congrArg (fun l => l[L.length]?) heq
      have hl : (L ++ [z] ++ R)[L.length]? = some z := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have hr : (p ++ u ++ s)[L.length]? = some u[L.length - p.length] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
      rw [hl, hr, Option.some.injEq] at hget
      exact hz (hget ▸ List.getElem_mem hidx)
    right
    refine ⟨p.drop (L.length + 1), ?_, ?_⟩
    · have h2 := congrArg (List.take (L.length + 1)) heq
      rw [List.take_left' (by simp), List.append_assoc p,
        List.take_append_of_le_length (by omega)] at h2
      have htd := List.take_append_drop (L.length + 1) p
      rw [← h2] at htd
      exact htd.symm
    · have h3 := congrArg (List.drop (L.length + 1)) heq
      rw [List.drop_left' (by simp), List.append_assoc p,
        List.drop_append_of_le_length (by omega)] at h3
      simpa [List.append_assoc] using h3

private theorem append_singleton_eq_append_cons_split {L R p u s : List α} {z : α}
    (heq : L ++ [z] ++ R = p ++ (z :: u) ++ s) (hz : z ∉ u) :
    (p = L ∧ R = u ++ s) ∨
      (∃ q, L = p ++ (z :: u) ++ q ∧ q ++ [z] ++ R = s) ∨
      (∃ q, p = L ++ [z] ++ q ∧ R = q ++ (z :: u) ++ s) := by
  by_cases hp : p.length = L.length
  · left
    have hL := congrArg (List.take L.length) heq
    rw [List.append_assoc L, List.take_left, List.append_assoc p, ← hp, List.take_left] at hL
    have hR := congrArg (List.drop L.length) heq
    rw [List.append_assoc L, List.drop_left, List.append_assoc p, ← hp, List.drop_left,
      List.singleton_append, List.cons_append] at hR
    exact ⟨hL.symm, (List.cons.inj hR).2⟩
  · by_cases hlt : p.length < L.length
    · have hle : p.length + (z :: u).length ≤ L.length := by
        by_contra hgt
        have hidx : L.length - (p.length + 1) < u.length := by
          simp only [List.length_cons] at hgt
          omega
        have hget := congrArg (fun l => l[L.length]?) heq
        have hl : (L ++ [z] ++ R)[L.length]? = some z := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
          simp
        have hrewrite : p ++ (z :: u) ++ s = (p ++ [z]) ++ (u ++ s) := by simp [List.append_assoc]
        rw [hrewrite] at hget
        have hr : ((p ++ [z]) ++ (u ++ s))[L.length]? = some u[L.length - (p.length + 1)] := by
          rw [List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
          simp
        rw [hl, hr, Option.some.injEq] at hget
        exact hz (hget ▸ List.getElem_mem hidx)
      right
      left
      refine ⟨L.drop (p.length + (z :: u).length), ?_, ?_⟩
      · have h1 := congrArg (List.take (p.length + (z :: u).length)) heq
        rw [List.append_assoc L, List.take_append_of_le_length hle,
          List.take_left' (by rw [List.length_append])] at h1
        have htd := List.take_append_drop (p.length + (z :: u).length) L
        rw [h1] at htd
        exact htd.symm
      · have h2 := congrArg (List.drop (p.length + (z :: u).length)) heq
        rw [List.append_assoc L, List.drop_append_of_le_length hle,
          List.drop_left' (by rw [List.length_append])] at h2
        simpa [List.append_assoc] using h2
    · right
      right
      have hgt : L.length + 1 ≤ p.length := by omega
      refine ⟨p.drop (L.length + 1), ?_, ?_⟩
      · have h1 := congrArg (List.take (L.length + 1)) heq
        rw [List.take_left' (by simp), List.append_assoc p,
          List.take_append_of_le_length hgt] at h1
        have htd := List.take_append_drop (L.length + 1) p
        rw [← h1] at htd
        exact htd.symm
      · have h2 := congrArg (List.drop (L.length + 1)) heq
        rw [List.drop_left' (by simp), List.append_assoc p,
          List.drop_append_of_le_length hgt] at h2
        simpa [List.append_assoc] using h2

private theorem barrier_decompose {R : Domino α → Prop} {z : α} {u₁ v₁ u₂ v₂ : List α}
    (hzR : ∀ d, R d → z ∉ d.top) (hzu₁ : z ∉ u₁) (hzu₂ : z ∉ u₂) :
    let R' : Domino α → Prop := fun d =>
      R d ∨ d = ⟨u₁ ++ u₂, v₁ ++ v₂⟩ ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩
    ∀ {m : ℕ} {L Rw w₂ : List α}, z ∉ w₂ →
      RelatesInSteps (Rewrites R') (L ++ [z] ++ Rw) w₂ m →
      ∃ k₁ k₂ k₃ L' s, k₁ + k₂ + 1 + k₃ = m ∧
        RelatesInSteps (Rewrites R') L L' k₁ ∧
        RelatesInSteps (Rewrites R') Rw (u₂ ++ s) k₂ ∧
        RelatesInSteps (Rewrites R') (L' ++ v₂ ++ s) w₂ k₃ := by
  intro R' m
  induction m with
  | zero =>
    intro L Rw w₂ hzw h
    cases h
    exact absurd (by simp) hzw
  | succ m ih =>
    intro L Rw w₂ hzw h
    obtain ⟨w₁, hstep, hrest⟩ := h.succ'
    obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
    have hside
        (hsp : (∃ q, L = p ++ d.top ++ q ∧ q ++ [z] ++ Rw = s) ∨
          (∃ q, p = L ++ [z] ++ q ∧ Rw = q ++ d.top ++ s)) :
        ∃ k₁ k₂ k₃ L' s', k₁ + k₂ + 1 + k₃ = m + 1 ∧
          RelatesInSteps (Rewrites R') L L' k₁ ∧
          RelatesInSteps (Rewrites R') Rw (u₂ ++ s') k₂ ∧
          RelatesInSteps (Rewrites R') (L' ++ v₂ ++ s') w₂ k₃ := by
      rcases hsp with ⟨q, hL, hR⟩ | ⟨q, hp, hR⟩
      · have hstepL : Rewrites R' L (p ++ d.bottom ++ q) := ⟨p, d, q, hd, hL, rfl⟩
        have hw₁ : p ++ d.bottom ++ s = (p ++ d.bottom ++ q) ++ [z] ++ Rw := by
          rw [← hR]
          simp [List.append_assoc]
        obtain ⟨k₁, k₂, k₃, L', s', hsum, h1, h2, h3⟩ := ih hzw (hw₁ ▸ hrest)
        exact ⟨k₁ + 1, k₂, k₃, L', s', by omega, h1.head _ _ _ _ hstepL, h2, h3⟩
      · have hstepR : Rewrites R' Rw (q ++ d.bottom ++ s) := ⟨q, d, s, hd, hR, rfl⟩
        have hw₁ : p ++ d.bottom ++ s = L ++ [z] ++ (q ++ d.bottom ++ s) := by
          rw [hp]
          simp [List.append_assoc]
        obtain ⟨k₁, k₂, k₃, L', s', hsum, h1, h2, h3⟩ := ih hzw (hw₁ ▸ hrest)
        exact ⟨k₁, k₂ + 1, k₃, L', s', by omega, h1, h2.head _ _ _ _ hstepR, h3⟩
    rcases hd with hdR | rfl | rfl | rfl
    · exact hside (append_singleton_eq_append_split heq (hzR d hdR))
    · exact hside (append_singleton_eq_append_split heq (by simp [hzu₁, hzu₂]))
    · exact hside (append_singleton_eq_append_split heq hzu₁)
    · rcases append_singleton_eq_append_cons_split heq hzu₂ with ⟨rfl, rfl⟩ | hsp
      · exact ⟨0, 0, m, p, s, by omega, .refl _, .refl _, hrest⟩
      · exact hside hsp

private theorem relatesInSteps_rewrites_append_left {R : Domino α → Prop} {u v : List α} {k : ℕ}
    (h : RelatesInSteps (Rewrites R) u v k) (w : List α) :
    RelatesInSteps (Rewrites R) (w ++ u) (w ++ v) k := by
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hstep ih => exact ih.tail _ _ _ _ (hstep.append_left w)

private theorem relatesInSteps_rewrites_append_right {R : Domino α → Prop} {u v : List α} {k : ℕ}
    (h : RelatesInSteps (Rewrites R) u v k) (w : List α) :
    RelatesInSteps (Rewrites R) (u ++ w) (v ++ w) k := by
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hstep ih => exact ih.tail _ _ _ _ (hstep.append_right w)

/-- **Barrier fusion lemma.** Replacing a rule `u₁ ++ u₂ → v₁ ++ v₂` by two rules
`u₁ → v₁ ++ [z]` and `z :: u₂ → v₂`, where the separator symbol `z` does not appear in any rule of
`R` or in `u₁, v₁, u₂, v₂`, preserves derivability between `z`-free words. -/
theorem reflTransGen_rewrites_barrier_iff {R : Domino α → Prop} {z : α} {u₁ v₁ u₂ v₂ : List α}
    (hzR : ∀ d, R d → z ∉ d.top ∧ z ∉ d.bottom)
    (hzu₁ : z ∉ u₁) (hzv₁ : z ∉ v₁) (hzu₂ : z ∉ u₂) (hzv₂ : z ∉ v₂)
    {w₁ w₂ : List α} (hzw₁ : z ∉ w₁) (hzw₂ : z ∉ w₂) :
    ReflTransGen (Rewrites fun d => R d ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩) w₁ w₂ ↔
      ReflTransGen (Rewrites fun d => R d ∨ d = ⟨u₁ ++ u₂, v₁ ++ v₂⟩) w₁ w₂ := by
  let Rsplit : Domino α → Prop := fun d => R d ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩
  let Rfused : Domino α → Prop := fun d => R d ∨ d = ⟨u₁ ++ u₂, v₁ ++ v₂⟩
  let Rboth : Domino α → Prop := fun d =>
    R d ∨ d = ⟨u₁ ++ u₂, v₁ ++ v₂⟩ ∨ d = ⟨u₁, v₁ ++ [z]⟩ ∨ d = ⟨z :: u₂, v₂⟩
  constructor
  · intro h
    have hboth : ReflTransGen (Rewrites Rboth) w₁ w₂ :=
      reflTransGen_rewrites_mono (fun d hd => by rcases hd with h | h | h <;> simp [Rboth, h]) h
    obtain ⟨n, hn⟩ := hboth.relatesInSteps
    suffices ∀ m a b, z ∉ a → z ∉ b → RelatesInSteps (Rewrites Rboth) a b m →
        ReflTransGen (Rewrites Rfused) a b from this n w₁ w₂ hzw₁ hzw₂ hn
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro a b hza hzb hab
    cases m with
    | zero =>
      cases hab
      exact .refl
    | succ m' =>
      obtain ⟨c, ⟨p, d, s, hd, rfl, rfl⟩, hrest⟩ := hab.succ'
      rcases hd with hdR | rfl | rfl | rfl
      · have hzc : z ∉ p ++ d.bottom ++ s := by
          simp only [List.mem_append, not_or] at hza ⊢
          exact ⟨⟨hza.1.1, (hzR d hdR).2⟩, hza.2⟩
        exact ReflTransGen.head ⟨p, d, s, .inl hdR, rfl, rfl⟩
          (ih m' (Nat.lt_succ_self _) _ _ hzc hzb hrest)
      · have hzc : z ∉ p ++ (v₁ ++ v₂) ++ s := by
          simp only [List.mem_append, not_or] at hza ⊢
          exact ⟨⟨hza.1.1, hzv₁, hzv₂⟩, hza.2⟩
        exact ReflTransGen.head ⟨p, ⟨u₁ ++ u₂, v₁ ++ v₂⟩, s, .inr rfl, rfl, rfl⟩
          (ih m' (Nat.lt_succ_self _) _ _ hzc hzb hrest)
      · have hrest' : RelatesInSteps (Rewrites Rboth) ((p ++ v₁) ++ [z] ++ s) b m' := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, k₃, L', s', hsum, h1, h2, h3⟩ :=
          barrier_decompose (fun d hd => (hzR d hd).1) hzu₁ hzu₂ hzb hrest'
        have stepA := relatesInSteps_rewrites_append_left h2 (p ++ u₁)
        have stepB : Rewrites Rboth (p ++ u₁ ++ (u₂ ++ s')) (p ++ v₁ ++ (v₂ ++ s')) :=
          ⟨p, ⟨u₁ ++ u₂, v₁ ++ v₂⟩, s', .inr (.inl rfl),
            by simp [List.append_assoc], by simp [List.append_assoc]⟩
        have stepC := relatesInSteps_rewrites_append_right h1 (v₂ ++ s')
        have h3' : RelatesInSteps (Rewrites Rboth) (L' ++ (v₂ ++ s')) b k₃ := by
          simpa [List.append_assoc] using h3
        exact ih (k₂ + 1 + k₁ + k₃) (by omega) _ _ hza hzb
          (((stepA.tail _ _ _ _ stepB).trans stepC).trans h3')
      · simp at hza
  · intro h
    clear hzw₁ hzw₂
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      rcases hd with hdR | rfl
      · exact ih.tail ⟨p, d, s, .inl hdR, rfl, rfl⟩
      · have s1 : Rewrites Rsplit (p ++ (u₁ ++ u₂) ++ s) (p ++ (v₁ ++ [z]) ++ (u₂ ++ s)) :=
          ⟨p, ⟨u₁, v₁ ++ [z]⟩, u₂ ++ s, .inr (.inl rfl),
            by simp [List.append_assoc], by simp [List.append_assoc]⟩
        have s2 : Rewrites Rsplit (p ++ (v₁ ++ [z]) ++ (u₂ ++ s)) (p ++ (v₁ ++ v₂) ++ s) :=
          ⟨p ++ v₁, ⟨z :: u₂, v₂⟩, s, .inr (.inr rfl),
            by simp [List.append_assoc], by simp [List.append_assoc]⟩
        exact (ih.tail s1).tail s2

/-! ### Four-step context-sensitive pair-swap simulation -/

section PairSwap

variable [DecidableEq α]

/-- One-pass context projection mapping adjacent `Z₁ Z₂` to `C D`, isolated `Z₁` to `A`, and
isolated `Z₂` to `D`. -/
private def pairProj (A C D Z₁ Z₂ : α) : List α → List α
  | [] => []
  | [x] => [if x = Z₁ then A else if x = Z₂ then D else x]
  | x :: y :: rest =>
    if x = Z₁ ∧ y = Z₂ then C :: D :: pairProj A C D Z₁ Z₂ rest
    else (if x = Z₁ then A else if x = Z₂ then D else x) :: pairProj A C D Z₁ Z₂ (y :: rest)

private theorem pairProj_eq_self {A C D Z₁ Z₂ : α} :
    ∀ {w : List α}, Z₁ ∉ w → Z₂ ∉ w → pairProj A C D Z₁ Z₂ w = w
  | [], _, _ => rfl
  | [x], h1, h2 => by
    simp only [pairProj, List.mem_singleton] at h1 h2 ⊢
    simp [Ne.symm h1, Ne.symm h2]
  | x :: y :: rest, h1, h2 => by
    have hx1 : x ≠ Z₁ := fun h => h1 (by simp [h])
    have hx2 : x ≠ Z₂ := fun h => h2 (by simp [h])
    simp only [pairProj, hx1, hx2, false_and, ↓reduceIte]
    rw [pairProj_eq_self (fun h => h1 (List.mem_cons_of_mem _ h))
      (fun h => h2 (List.mem_cons_of_mem _ h))]

private theorem pairProj_append_of_head_ne {A C D Z₁ Z₂ : α} :
    ∀ (p : List α) {t : List α} (ht : t ≠ []), t.head ht ≠ Z₂ →
      pairProj A C D Z₁ Z₂ (p ++ t) = pairProj A C D Z₁ Z₂ p ++ pairProj A C D Z₁ Z₂ t
  | [], _, _, _ => rfl
  | [x], y :: rest, _, hne => by
    simp only [List.head_cons] at hne
    simp [pairProj, hne]
  | x :: y :: p, t, ht, hne => by
    simp only [List.cons_append, pairProj]
    split_ifs with h
    · rw [pairProj_append_of_head_ne p ht hne]
      simp
    · rw [← List.cons_append, pairProj_append_of_head_ne (y :: p) ht hne]
      simp
    · rw [← List.cons_append, pairProj_append_of_head_ne (y :: p) ht hne]
      simp
    · rw [← List.cons_append, pairProj_append_of_head_ne (y :: p) ht hne]
      simp

private theorem pairProj_cons_append_of_ne {A C D Z₁ Z₂ : α} (x : α) (hx : x ≠ Z₁)
    (s : List α) :
    pairProj A C D Z₁ Z₂ (x :: s) =
      (if x = Z₂ then D else x) :: pairProj A C D Z₁ Z₂ s := by
  cases s <;> simp [pairProj, hx]

private theorem pairProj_append_word {A C D Z₁ Z₂ : α} (p w s : List α)
    (hw : w ≠ []) (h1 : Z₁ ∉ w) (h2 : Z₂ ∉ w) :
    pairProj A C D Z₁ Z₂ (p ++ w ++ s) =
      pairProj A C D Z₁ Z₂ p ++ w ++ pairProj A C D Z₁ Z₂ s := by
  have hhead : (w ++ s).head (by simp [hw]) ≠ Z₂ := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons a w' => exact fun h => h2 (by simp_all)
  rw [List.append_assoc, pairProj_append_of_head_ne p _ hhead]
  clear hhead
  suffices pairProj A C D Z₁ Z₂ (w ++ s) = w ++ pairProj A C D Z₁ Z₂ s by
    rw [this, List.append_assoc]
  induction w with
  | nil => exact (hw rfl).elim
  | cons a w' ih =>
    have ha1 : a ≠ Z₁ := fun h => h1 (by simp [h])
    have ha2 : a ≠ Z₂ := fun h => h2 (by simp [h])
    rw [List.cons_append, pairProj_cons_append_of_ne a ha1, ite_eq_right ha2]
    cases w' with
    | nil => simp
    | cons b w'' =>
      simpa using congrArg (a :: ·)
        (ih (List.cons_ne_nil _ _) (fun h => h1 (List.mem_cons_of_mem _ h))
          (fun h => h2 (List.mem_cons_of_mem _ h)))

end PairSwap

/-- **Four-step context-sensitive pair-swap simulation.** Replacing a binary rule `A B → C D` by
the four context-sensitive rules `A B → Z₁ B`, `Z₁ B → Z₁ Z₂`, `Z₁ Z₂ → C Z₂`, `C Z₂ → C D`
with fresh nonterminals `Z₁ ≠ Z₂` preserves derivability between `{Z₁, Z₂}`-free words, provided
every rule of `R` has nonempty top and bottom words avoiding `Z₁` and `Z₂`. -/
theorem reflTransGen_rewrites_pairSwap_iff {R : Domino α → Prop} {A B C D Z₁ Z₂ : α}
    (hne : Z₁ ≠ Z₂)
    (hfresh : Z₁ ≠ A ∧ Z₁ ≠ B ∧ Z₁ ≠ C ∧ Z₁ ≠ D ∧ Z₂ ≠ A ∧ Z₂ ≠ B ∧ Z₂ ≠ C ∧ Z₂ ≠ D)
    (hR : ∀ d, R d → d.top ≠ [] ∧ d.bottom ≠ [] ∧
      Z₁ ∉ d.top ∧ Z₂ ∉ d.top ∧ Z₁ ∉ d.bottom ∧ Z₂ ∉ d.bottom)
    {w₁ w₂ : List α} (hw₁ : Z₁ ∉ w₁ ∧ Z₂ ∉ w₁) (hw₂ : Z₁ ∉ w₂ ∧ Z₂ ∉ w₂) :
    ReflTransGen (Rewrites fun d =>
      R d ∨ d = ⟨[A, B], [Z₁, B]⟩ ∨ d = ⟨[Z₁, B], [Z₁, Z₂]⟩ ∨
        d = ⟨[Z₁, Z₂], [C, Z₂]⟩ ∨ d = ⟨[C, Z₂], [C, D]⟩) w₁ w₂ ↔
      ReflTransGen (Rewrites fun d => R d ∨ d = ⟨[A, B], [C, D]⟩) w₁ w₂ := by
  classical
  let Rpair : Domino α → Prop := fun d => R d ∨ d = ⟨[A, B], [C, D]⟩
  obtain ⟨h1A, h1B, h1C, h1D, h2A, h2B, h2C, h2D⟩ := hfresh
  constructor
  · intro h
    have hZ1B (p s : List α) : pairProj A C D Z₁ Z₂ (p ++ [Z₁, B] ++ s) =
        pairProj A C D Z₁ Z₂ p ++ [A, B] ++ pairProj A C D Z₁ Z₂ s := by
      rw [List.append_assoc, pairProj_append_of_head_ne p (by simp) (by simpa using hne)]
      simp only [List.cons_append, List.nil_append, pairProj, h2B.symm, and_false, ↓reduceIte,
        pairProj_cons_append_of_ne B h1B.symm, List.append_assoc]
    have hZ1Z2 (p s : List α) : pairProj A C D Z₁ Z₂ (p ++ [Z₁, Z₂] ++ s) =
        pairProj A C D Z₁ Z₂ p ++ [C, D] ++ pairProj A C D Z₁ Z₂ s := by
      rw [List.append_assoc, pairProj_append_of_head_ne p (by simp) (by simpa using hne)]
      simp only [List.cons_append, List.nil_append, pairProj, and_self, ↓reduceIte,
        List.append_assoc]
    have hCZ2 (p s : List α) : pairProj A C D Z₁ Z₂ (p ++ [C, Z₂] ++ s) =
        pairProj A C D Z₁ Z₂ p ++ [C, D] ++ pairProj A C D Z₁ Z₂ s := by
      rw [List.append_assoc, pairProj_append_of_head_ne p (by simp) (by simpa using h2C.symm)]
      simp only [List.cons_append, List.nil_append, pairProj_cons_append_of_ne C h1C.symm,
        h2C.symm, ↓reduceIte, pairProj_cons_append_of_ne Z₂ hne.symm, List.append_assoc]
    have hproj : ReflTransGen (Rewrites Rpair)
        (pairProj A C D Z₁ Z₂ w₁) (pairProj A C D Z₁ Z₂ w₂) := by
      clear hw₁ hw₂
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        rcases hd with hdR | rfl | rfl | rfl | rfl
        · obtain ⟨ht, hb, h1t, h2t, h1b, h2b⟩ := hR d hdR
          rw [pairProj_append_word p d.top s ht h1t h2t] at ih
          rw [pairProj_append_word p d.bottom s hb h1b h2b]
          exact ih.tail ⟨pairProj A C D Z₁ Z₂ p, d, pairProj A C D Z₁ Z₂ s, .inl hdR, rfl, rfl⟩
        · rw [pairProj_append_word p [A, B] s (by simp) (by simp [h1A, h1B]) (by simp [h2A, h2B])]
            at ih
          rwa [hZ1B]
        · rw [hZ1B] at ih
          rw [hZ1Z2]
          exact ih.tail ⟨pairProj A C D Z₁ Z₂ p, ⟨[A, B], [C, D]⟩,
            pairProj A C D Z₁ Z₂ s, .inr rfl, rfl, rfl⟩
        · rw [hZ1Z2] at ih
          rwa [hCZ2]
        · rw [hCZ2] at ih
          rwa [pairProj_append_word p [C, D] s (by simp) (by simp [h1C, h1D]) (by simp [h2C, h2D])]
    rwa [pairProj_eq_self hw₁.1 hw₁.2, pairProj_eq_self hw₂.1 hw₂.2] at hproj
  · intro h
    clear hw₁ hw₂
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      rcases hd with hdR | rfl
      · exact ih.tail ⟨p, d, s, .inl hdR, rfl, rfl⟩
      · exact (((ih.tail ⟨p, ⟨[A, B], [Z₁, B]⟩, s, .inr (.inl rfl), rfl, rfl⟩).tail
            ⟨p, ⟨[Z₁, B], [Z₁, Z₂]⟩, s, .inr (.inr (.inl rfl)), rfl, rfl⟩).tail
            ⟨p, ⟨[Z₁, Z₂], [C, Z₂]⟩, s, .inr (.inr (.inr (.inl rfl))), rfl, rfl⟩).tail
            ⟨p, ⟨[C, Z₂], [C, D]⟩, s, .inr (.inr (.inr (.inr rfl))), rfl, rfl⟩

end Cslib.PostCorrespondence
