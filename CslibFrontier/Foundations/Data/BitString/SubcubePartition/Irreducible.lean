/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Seed
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Select
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tight irreducible partitions with logarithmic codimension

Choose a partition of a cube of selector bits and give each of its cells one private data
bit. Replace one bit of a starting partition by the data bit chosen by the selectors.
A cell that leaves the replaced bit free still has a single copy. Every other cell has one
copy per selector cell. A subcube closed under taking intersecting cells can constrain at
most one data bit, and constraining even one determines the corresponding selector cell.

## Main definitions

* `Irreducible` means that every subcube which is a union of cells is the whole cube or a cell.

## Main results

* `IsPartition.irreducible_iff` characterizes irreducibility by the unions of subfamilies.
* `exists_irreducible` gives, on any cube of at least three coordinates, a tight irreducible
  partition with exactly `2 * n - 1` cells, each of codimension at most `Nat.clog 2 n + 3`.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι κ : Type*}

/-- In a partition, a subcube is a union of cells exactly when every cell it meets is
contained in it. Irreducibility requires every such subcube to be the whole cube or one cell. -/
@[expose] def Irreducible (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ σ : PartialAssignment ι, (∀ ρ ∈ P, ∀ x, ρ.Agrees x → σ.Agrees x → ρ.Extends σ) →
    σ = PartialAssignment.empty ∨ σ ∈ P

private theorem extends_of_agrees {ρ σ : PartialAssignment ι}
    (h : ∀ x, ρ.Agrees x → σ.Agrees x) : ρ.Extends σ := by
  intro i b hi
  have hc := h _ (ρ.agrees_fill (fun _ => !b)) i b hi
  cases he : ρ i with
  | none => simp [fill, he] at hc
  | some c => exact congrArg some (by simpa [fill, he] using hc)

private theorem eq_of_extends_agrees {ρ σ : PartialAssignment ι} (h : ρ.Extends σ)
    (ha : ∀ x, σ.Agrees x → ρ.Agrees x) : σ = ρ := by
  have h' := extends_of_agrees ha
  funext i
  cases he : σ i with
  | some b => exact (h i b he).symm
  | none =>
    cases hf : ρ i with
    | none => rfl
    | some b => exact he.symm.trans (h' i b hf)

/-- Irreducibility is equivalent to forbidding a proper union of two or more cells from
being a subcube. The partial assignment fixing nothing represents the whole cube. -/
theorem IsPartition.irreducible_iff {P : Finset (PartialAssignment ι)} (hp : IsPartition P) :
    Irreducible P ↔ ∀ U ⊆ P, 2 ≤ U.card → ∀ σ : PartialAssignment ι,
      (∀ x, σ.Agrees x ↔ ∃ ρ ∈ U, ρ.Agrees x) → σ = PartialAssignment.empty := by
  classical
  constructor
  · intro hi U hu hn σ he
    have hc : ∀ ρ ∈ P, ∀ x, ρ.Agrees x → σ.Agrees x → ρ ∈ U := by
      intro ρ hρ x hx hs
      obtain ⟨τ, ht, hy⟩ := (he x).mp hs
      rwa [(hp x).unique ⟨hρ, hx⟩ ⟨hu ht, hy⟩]
    have hd := hi σ fun ρ hρ x hx hs =>
      extends_of_agrees fun y hy => (he y).mpr ⟨ρ, hc _ hρ x hx hs, hy⟩
    refine hd.resolve_right fun hm => ?_
    have hsub : U ⊆ {σ} := by
      intro ρ hρ
      have hy := ρ.agrees_fill (fun _ => false)
      exact mem_singleton.mpr ((hp _).unique ⟨hu hρ, hy⟩ ⟨hm, (he _).mpr ⟨ρ, hρ, hy⟩⟩)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  · intro h σ hσ
    let U := P.filter (fun ρ => ρ.Extends σ)
    have he : ∀ x, σ.Agrees x ↔ ∃ ρ ∈ U, ρ.Agrees x := by
      intro x
      constructor
      · intro hx
        obtain ⟨ρ, ⟨hρ, hy⟩, _⟩ := hp x
        exact ⟨ρ, mem_filter.mpr ⟨hρ, hσ ρ hρ x hy hx⟩, hy⟩
      · rintro ⟨ρ, hρ, hx⟩
        exact (mem_filter.mp hρ).2.agrees hx
    by_cases hn : 2 ≤ U.card
    · exact .inl (h U (filter_subset _ _) hn σ he)
    obtain ⟨ρ, hρ, _⟩ := (he _).mp (σ.agrees_fill (fun _ => false))
    have hs : U.card ≤ 1 := by omega
    have heq : σ = ρ := eq_of_extends_agrees (mem_filter.mp hρ).2 fun x hx => by
      obtain ⟨τ, ht, hy⟩ := (he _).mp hx
      rwa [card_le_one.mp hs ρ hρ τ ht]
    rw [heq]
    exact .inr (mem_filter.mp hρ).1

-- The two points on a side of the square can be merged into one cell.
private example : ¬Irreducible seedTwo := by
  intro h
  have hs := h ![some false, none] (by decide)
  revert hs
  decide

private theorem irreducible_reindex {P : Finset (PartialAssignment ι)} (h : Irreducible P)
    (e : ι ≃ κ) : Irreducible (reindex e P) := by
  intro σ hσ
  have hf : ∀ ρ ∈ P, ∀ x, ρ.Agrees x → Agrees (σ ∘ e) x → ρ.Extends (σ ∘ e) := by
    intro ρ hρ x hx hs i b hi
    have hm : ρ ∘ e.symm ∈ reindex e P := by simp [Function.comp_assoc, hρ]
    have hc := hσ _ hm (x ∘ e.symm)
      (fun j => hx (e.symm j)) (fun j => by simpa using hs (e.symm j))
    simpa using hc (e i) b hi
  rw [mem_reindex]
  exact (h _ hf).imp_left fun he => funext fun j => by
    simpa using congrFun he (e.symm j)

namespace Selector

variable {P : Finset (PartialAssignment (Option ι))} {S : Finset (PartialAssignment κ)}

/-- Project a word or subcube onto the original coordinates using data bit `l`. -/
private def project {α : Type*} (l : ↥S) (x : ι ⊕ κ ⊕ ↥S → α) : Option ι → α
  | some i => x (.inl i)
  | none => x (.inr (.inr l))

open Classical in
/-- One copy of an old cell. If the old bit is free, all copies coincide. -/
private noncomputable def copy (ρ : PartialAssignment (Option ι)) (l : ↥S) :
    PartialAssignment (ι ⊕ κ ⊕ ↥S)
  | .inl i => ρ (some i)
  | .inr (.inl j) => if ρ none = none then none else l.val j
  | .inr (.inr k) => if k = l then ρ none else none

open Classical in
private noncomputable def expand (P : Finset (PartialAssignment (Option ι)))
    (S : Finset (PartialAssignment κ)) : Finset (PartialAssignment (ι ⊕ κ ⊕ ↥S)) :=
  P.biUnion fun ρ => univ.image (copy (S := S) ρ)

private theorem mem_expand {τ : PartialAssignment (ι ⊕ κ ⊕ ↥S)} :
    τ ∈ expand P S ↔ ∃ ρ ∈ P, ∃ l : ↥S, copy ρ l = τ := by
  simp [expand]

private theorem copy_eq_of_free {ρ : PartialAssignment (Option ι)} (h : ρ none = none)
    (k l : ↥S) : copy ρ k = copy ρ l := by
  funext j
  rcases j with i | j | m <;> simp [copy, h]

private theorem copy_agrees {ρ : PartialAssignment (Option ι)} {l : ↥S}
    {y : ι ⊕ κ ⊕ ↥S → Bool} :
    (copy ρ l).Agrees y ↔ ρ.Agrees (project l y) ∧
      (ρ none ≠ none → l.val.Agrees (fun j => y (.inr (.inl j)))) := by
  constructor
  · intro h
    refine ⟨?_, fun hn j b hj => h _ b (by simp [copy, hn, hj])⟩
    rintro (_ | i) b hi
    · exact h _ b (by simp [copy, hi])
    · exact h _ b hi
  · rintro ⟨hρ, hl⟩ (i | j | k) b hi
    · exact hρ (some i) b hi
    · by_cases hn : ρ none = none
      · simp [copy, hn] at hi
      exact hl hn j b (by simpa [copy, hn] using hi)
    · by_cases he : k = l
      · subst k
        exact hρ none b (by simpa [copy] using hi)
      simp [copy, he] at hi

private theorem isPartition_expand (hP : IsPartition P) (hS : IsPartition S) :
    IsPartition (expand P S) := by
  intro y
  obtain ⟨s, ⟨hs, hsy⟩, hu⟩ := hS (fun j => y (.inr (.inl j)))
  let l : ↥S := ⟨s, hs⟩
  obtain ⟨ρ, ⟨hρ, hρy⟩, hv⟩ := hP (project l y)
  refine ⟨copy ρ l, ⟨mem_expand.mpr ⟨ρ, hρ, l, rfl⟩,
    copy_agrees.mpr ⟨hρy, fun _ => hsy⟩⟩, ?_⟩
  rintro τ ⟨hτ, hτy⟩
  obtain ⟨σ, hσ, k, rfl⟩ := mem_expand.mp hτ
  have hk : copy σ k = copy σ l := by
    by_cases hn : σ none = none
    · exact copy_eq_of_free hn _ _
    have he : k = l := Subtype.ext (hu _ ⟨k.property, (copy_agrees.mp hτy).2 hn⟩)
    rw [he]
  rw [hk] at hτy ⊢
  exact congrArg (fun δ => copy δ l) (hv _ ⟨hσ, (copy_agrees.mp hτy).1⟩)

private theorem tight_expand (hP : Tight P) (hS : Tight S) (hne : S.Nonempty) :
    Tight (expand P S) := by
  obtain ⟨ρ, hρ, hn⟩ := hP none
  rintro (i | j | k)
  · obtain ⟨σ, hσ, hi⟩ := hP (some i)
    obtain ⟨s, hs⟩ := hne
    exact ⟨_, mem_expand.mpr ⟨σ, hσ, ⟨s, hs⟩, rfl⟩, hi⟩
  · obtain ⟨s, hs, hj⟩ := hS j
    exact ⟨_, mem_expand.mpr ⟨ρ, hρ, ⟨s, hs⟩, rfl⟩, by simp [copy, hn, hj]⟩
  · exact ⟨_, mem_expand.mpr ⟨ρ, hρ, k, rfl⟩, by simp [copy, hn]⟩

private theorem project_copy (ρ : PartialAssignment (Option ι)) (l : ↥S) :
    project l (copy ρ l) = ρ := by
  funext i
  cases i <;> simp [project, copy]

private theorem project_extends {l : ↥S} {ρ : PartialAssignment (Option ι)}
    {σ : PartialAssignment (ι ⊕ κ ⊕ ↥S)} (h : (copy ρ l).Extends σ) :
    ρ.Extends (project l σ) := by
  rintro (_ | i) b hb
  · simpa [copy] using h (.inr (.inr l)) b hb
  · exact h (.inl i) b hb

/-- Once a union contains one copy at label `l`, every old cell meeting its projection
has its copy at `l` contained in the union. -/
private theorem copies_over_projection {σ : PartialAssignment (ι ⊕ κ ⊕ ↥S)}
    (hσ : ∀ δ ∈ expand P S, ∀ y, δ.Agrees y → σ.Agrees y → δ.Extends σ)
    {τ : PartialAssignment (Option ι)} {l : ↥S} (ht : (copy τ l).Extends σ)
    (ρ : PartialAssignment (Option ι)) (hρ : ρ ∈ P) (x : Option ι → Bool) (hx : ρ.Agrees x)
    (hp : Agrees (project l σ) x) : (copy ρ l).Extends σ := by
  let s := l.val.fill (fun _ => false)
  let y := Sum.elim (x ∘ some) (Sum.elim s (fun _ : ↥S => x none))
  have he : project l y = x := by
    funext i
    cases i <;> rfl
  refine hσ _ (mem_expand.mpr ⟨ρ, hρ, l, rfl⟩) y
    (copy_agrees.mpr ⟨by rw [he]; exact hx, fun _ => l.val.agrees_fill _⟩) ?_
  rintro (i | j | k) b hb
  · exact hp (some i) b hb
  · have hj := ht _ b hb
    by_cases hn : τ none = none
    · simp [copy, hn] at hj
    exact l.val.agrees_fill (fun _ => false) j b (by simpa [copy, hn] using hj)
  · have hk := ht _ b hb
    by_cases he : k = l
    · subst k
      exact hp none b hb
    simp [copy, he] at hk

/-- A constrained data bit forces the selector part of the union to use its label. -/
private theorem selector_of_fixed {σ : PartialAssignment (ι ⊕ κ ⊕ ↥S)} {l : ↥S}
    (h : IsPartition (expand P S))
    (hσ : ∀ δ ∈ expand P S, ∀ y, δ.Agrees y → σ.Agrees y → δ.Extends σ)
    (hn : project l σ none ≠ none) {y : ι ⊕ κ ⊕ ↥S → Bool} (hy : σ.Agrees y) :
    l.val.Agrees (fun j => y (.inr (.inl j))) := by
  obtain ⟨δ, ⟨hd, hdy⟩, _⟩ := h y
  obtain ⟨ρ, hρ, k, rfl⟩ := mem_expand.mp hd
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
  have he := hσ _ hd y hdy hy (.inr (.inr l)) b hb
  by_cases hl : l = k
  · subst k
    have hn : ρ none = some b := by simpa [copy] using he
    exact (copy_agrees.mp hdy).2 (by simp [hn])
  simp [copy, hl] at he

private theorem irreducible_expand (hp : IsPartition P) (hs : IsPartition S)
    (hi : Irreducible P) (hstar : ∃ γ ∈ P, γ none = none) :
    Irreducible (expand P S) := by
  intro σ hσ
  have h := isPartition_expand hp hs
  obtain ⟨δ, ⟨hd, ha⟩, _⟩ := h (σ.fill (fun _ => false))
  obtain ⟨τ, ht, l, rfl⟩ := mem_expand.mp hd
  have hf := copies_over_projection hσ (hσ _ hd _ ha (σ.agrees_fill _))
  have hc := hi (project l σ) fun ρ hρ x hx hx' => project_extends (hf ρ hρ x hx hx')
  rcases hc with he | hm
  · left
    obtain ⟨γ, hg, hn⟩ := hstar
    have hext := hf _ hg _ (γ.agrees_fill (fun _ => false))
      (by rw [he]; exact agrees_empty _)
    funext j
    rcases j with i | j
    · exact congrFun he (some i)
    change σ (.inr j) = none
    by_contra hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    have := hext _ b hb
    cases j <;> simp [copy, hn] at this
  · right
    have hext := hf _ hm _ (agrees_fill (project l σ) (fun _ => false))
      (agrees_fill (project l σ) _)
    refine mem_expand.mpr ⟨_, hm, l, (eq_of_extends_agrees hext ?_).symm⟩
    intro y hy
    refine copy_agrees.mpr ⟨?_, fun hn => selector_of_fixed h hσ hn hy⟩
    rintro (_ | i) b hb
    · exact hy (.inr (.inr l)) b hb
    · exact hy (.inl i) b hb

private theorem copy_eq_iff {ρ τ : PartialAssignment (Option ι)} {l k : ↥S} :
    copy ρ l = copy τ k ↔ ρ = τ ∧ (ρ none = none ∨ l = k) := by
  by_cases he : l = k
  · subst k
    simp only [eq_self, or_true, and_true]
    exact ⟨fun h => by simpa [project_copy] using congrArg (project l) h, fun h => by rw [h]⟩
  constructor
  · intro h
    have hf : ρ none = none := by simpa [copy, he] using congrFun h (.inr (.inr l))
    rw [copy_eq_of_free hf l k] at h
    exact ⟨by simpa [project_copy] using congrArg (project k) h, .inl hf⟩
  · rintro ⟨rfl, h | hk⟩
    · exact copy_eq_of_free h _ _
    · contradiction

private theorem card_expand (P : Finset (PartialAssignment (Option ι))) (hne : S.Nonempty) :
    (expand P S).card = (P.filter fun ρ => ρ none = none).card +
      (P.filter fun ρ => ρ none ≠ none).card * S.card := by
  classical
  have hd : (P : Set (PartialAssignment (Option ι))).PairwiseDisjoint
      (fun ρ => univ.image (copy (S := S) ρ)) := by
    intro ρ _ τ _ hn
    apply disjoint_left.mpr
    intro δ hρ ht
    obtain ⟨l, _, rfl⟩ := mem_image.mp hρ
    obtain ⟨k, _, hk⟩ := mem_image.mp ht
    exact hn (copy_eq_iff.mp hk).1.symm
  rw [expand, card_biUnion hd, ← sum_filter_add_sum_filter_not _ (fun ρ => ρ none = none)]
  congr 1
  · trans ∑ _ρ ∈ P.filter (fun ρ => ρ none = none), (1 : ℕ)
    · refine sum_congr rfl fun ρ h => ?_
      obtain ⟨s, hs⟩ := hne
      let l : ↥S := ⟨s, hs⟩
      have he : copy (S := S) ρ = fun _ => copy ρ l :=
        funext fun k => copy_eq_of_free (mem_filter.mp h).2 k l
      rw [he, image_const ⟨l, mem_univ _⟩, card_singleton]
    · simp
  · trans ∑ _ρ ∈ P.filter (fun ρ => ρ none ≠ none), S.card
    · refine sum_congr rfl fun ρ h => ?_
      have hn := (mem_filter.mp h).2
      rw [card_image_of_injective _ (fun _ _ h => (copy_eq_iff.mp h).2.resolve_left hn)]
      simp
    · simp

private theorem support_card_copy [Fintype ι] [Fintype κ]
    (ρ : PartialAssignment (Option ι)) (l : ↥S) :
    (copy ρ l).support.card ≤ Fintype.card ι + (l.val.support.card + 1) := by
  have he : (copy ρ l).support ⊆ univ.disjSum (l.val.support.disjSum {l}) := by
    rintro (i | j | k) h
    · simp
    · by_cases hn : ρ none = none
      · simp [copy, hn] at h
      simpa [copy, hn] using h
    · by_cases hk : k = l
      · simp [hk]
      simp [copy, hk] at h
  simpa using card_le_card he

end Selector

private theorem support_card_comp [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (σ : PartialAssignment κ) : (support (σ ∘ e)).card = σ.support.card :=
  card_equiv e (fun _ => by simp)

/-- A balanced binary tree with `m` leaves partitions its `m - 1` selector bits into
`m` subcubes. Every leaf is reached after at most `d` decisions when `m ≤ 2 ^ d`. -/
private theorem balanced (m d : ℕ) (hm : 1 ≤ m) (hd : m ≤ 2 ^ d) :
    ∃ S : Finset (PartialAssignment (Fin (m - 1))), IsPartition S ∧ Tight S ∧ S.card = m ∧
      ∀ ρ ∈ S, ρ.support.card ≤ d := by
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    by_cases h1 : m = 1
    · subst m
      refine ⟨{PartialAssignment.empty}, fun x => ?_, fun i => Fin.elim0 i, by simp, ?_⟩
      · exact ⟨_, ⟨mem_singleton_self _, agrees_empty _⟩, fun _ h => mem_singleton.mp h.1⟩
      · simp
    cases d with
    | zero => simp at hd; omega
    | succ d =>
      rw [pow_succ] at hd
      obtain ⟨L, hL, tL, cL, dL⟩ := ih (m / 2) (by omega) d (by omega) (by omega)
      obtain ⟨R, hR, tR, cR, dR⟩ := ih (m - m / 2) (by omega) d (by omega) (by omega)
      let e : Option (Fin (m / 2 - 1) ⊕ Fin (m - m / 2 - 1)) ≃ Fin (m - 1) :=
        Fintype.equivOfCardEq (by simp; omega)
      have hne : L.Nonempty := card_pos.mp (by omega)
      refine ⟨reindex e (select L R), (hL.select hR).reindex e, (tL.select tR hne).reindex e,
        by simp [cL, cR]; omega, fun ρ hρ => ?_⟩
      rw [← support_card_comp e]
      exact support_card_le_of_mem_select (mem_reindex.mp hρ) dL dR

/-- To disprove closure it suffices to test the point obtained by filling first from
the proposed union, then from the intersecting cell. -/
private theorem irreducible_of_fill {P : Finset (PartialAssignment ι)}
    (h : ∀ σ : PartialAssignment ι,
      (∀ ρ ∈ P, σ.Agrees (ρ.fill (σ.fill (fun _ => false))) → ρ.Extends σ) →
        σ = PartialAssignment.empty ∨ σ ∈ P) : Irreducible P :=
  fun σ hs => h σ fun ρ hρ hx => hs ρ hρ _ (ρ.agrees_fill _) hx

private theorem seed (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∃ P : Finset (PartialAssignment (Option (Fin k))),
      IsPartition P ∧ Tight P ∧ Irreducible P ∧ P.card = 2 * k + 1 ∧
      (P.filter fun ρ => ρ none ≠ none).card = 4 := by
  suffices ∃ P : Finset (PartialAssignment (Fin (k + 1))),
      IsPartition P ∧ Tight P ∧ Irreducible P ∧ P.card = 2 * k + 1 ∧
      (P.filter fun ρ => ρ (Fin.last k) ≠ none).card = 4 by
    obtain ⟨P, hp, ht, hi, hc, hf⟩ := this
    let e : Fin (k + 1) ≃ Option (Fin k) := finSuccEquivLast
    refine ⟨reindex e P, hp.reindex e, ht.reindex e, irreducible_reindex hi e,
      by rw [card_reindex, hc], ?_⟩
    rw [filter_reindex, card_reindex]
    simpa [e] using hf
  rcases hk with rfl | rfl
  · refine ⟨seedThree, isPartition_seedThree, nonsingular_seedThree.tight, ?_, card_seedThree,
      by decide⟩
    exact irreducible_of_fill (ι := Fin 3) (P := seedThree) (by decide +kernel)
  · refine ⟨seedFour, isPartition_seedFour, nonsingular_seedFour.tight, ?_, card_seedFour,
      by decide⟩
    exact irreducible_of_fill (ι := Fin 4) (P := seedFour) (by decide +kernel)

open Selector

/-- The unchanged coordinates number two or three. The remaining block consists of
`m - 1` selector bits and `m` data bits. -/
private theorem exists_of_block [Fintype ι] {m k d : ℕ} (hk : k = 2 ∨ k = 3)
    (hm : 1 ≤ m) (hd : m ≤ 2 ^ d) (hn : Fintype.card ι = k + (m - 1 + m)) :
    ∃ Q : Finset (PartialAssignment ι), IsPartition Q ∧ Tight Q ∧ Irreducible Q ∧
      Q.card = 2 * Fintype.card ι - 1 ∧ ∀ σ ∈ Q, σ.support.card ≤ k + (d + 1) := by
  obtain ⟨P, hp, ht, hi, hc, hf⟩ := seed k hk
  obtain ⟨S, hs, ts, cs, ds⟩ := balanced m d hm hd
  have hne : S.Nonempty := card_pos.mp (by omega)
  have ha : (P.filter fun ρ => ρ none = none).card + 4 = 2 * k + 1 := by
    rw [← hf, ← hc]
    exact card_filter_add_card_filter_not (s := P) (fun ρ => ρ none = none)
  have hstar : ∃ γ ∈ P, γ none = none := by
    have : 0 < (P.filter fun ρ => ρ none = none).card := by omega
    obtain ⟨γ, hγ⟩ := card_pos.mp this
    exact ⟨γ, mem_filter.mp hγ⟩
  let e : (Fin k ⊕ Fin (m - 1) ⊕ ↥S) ≃ ι := Fintype.equivOfCardEq (by simp [cs, hn])
  refine ⟨reindex e (expand P S), (isPartition_expand hp hs).reindex e,
    (tight_expand ht ts hne).reindex e, irreducible_reindex (irreducible_expand hp hs hi hstar) e,
    ?_, fun σ hσ => ?_⟩
  · rw [card_reindex, card_expand P hne, hf, cs]
    omega
  · rw [← support_card_comp e]
    obtain ⟨ρ, _, l, he⟩ := mem_expand.mp (mem_reindex.mp hσ)
    rw [← he]
    simpa using (support_card_copy ρ l).trans
      (Nat.add_le_add_left (Nat.succ_le_succ (ds _ l.property)) (Fintype.card (Fin k)))

/-- Every cube of dimension `n ≥ 3` has a tight irreducible partition into `2 * n - 1` cells,
all of dimension at least `n - ⌈log₂ n⌉ - 3`. -/
theorem exists_irreducible [Fintype ι] (hn : 3 ≤ Fintype.card ι) :
    ∃ Q : Finset (PartialAssignment ι), IsPartition Q ∧ Tight Q ∧ Irreducible Q ∧
      Q.card = 2 * Fintype.card ι - 1 ∧
      ∀ σ ∈ Q, σ.support.card ≤ Nat.clog 2 (Fintype.card ι) + 3 := by
  let n := Fintype.card ι
  let m := (n - 1) / 2
  let k := n - (m - 1 + m)
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hd : m ≤ 2 ^ (Nat.clog 2 n - 1) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [← Nat.sub_add_cancel hpos, pow_succ] at h
    omega
  obtain ⟨Q, hp, ht, hi, hc, hs⟩ := exists_of_block (ι := ι) (k := k)
    (by omega) (by omega) hd (by omega)
  have hbound : k + (Nat.clog 2 n - 1 + 1) ≤ Nat.clog 2 n + 3 := by omega
  exact ⟨Q, hp, ht, hi, hc, fun σ hσ => (hs σ hσ).trans hbound⟩

-- At dimension seventeen the chosen depth-three selector gives dimension at least eleven.
private example : ∃ Q : Finset (PartialAssignment (Fin 17)),
    IsPartition Q ∧ Tight Q ∧ Irreducible Q ∧ Q.card = 33 ∧
    ∀ σ ∈ Q, 11 ≤ σ.free.card := by
  obtain ⟨Q, hp, ht, hi, hc, hs⟩ := exists_of_block (ι := Fin 17) (k := 2) (m := 8) (d := 3)
    (.inl rfl) (by decide) (by decide) (by simp)
  refine ⟨Q, hp, ht, hi, by simpa using hc, fun σ hσ => ?_⟩
  rw [← compl_support, card_compl, Fintype.card_fin]
  have := hs σ hσ
  omega

end Cslib.BitString.SubcubePartition
