/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Crossing
public import Mathlib.Data.Set.Card
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Isolated coordinates and repeated patterns

After retaining a nonempty set of coordinates, take the two sides of each isolated
coordinate in the induced crossing graph, together with the whole family of rows.
These regions form a laminar family. In each region containing a column support, choose
a largest such support. Its connected component cannot occur as the choice for another
region. In each remaining region all rows have the same retained pattern, so we can
discard at least one row while keeping a representative of every pattern.

## Main results

* `Nonsingular.isolates_le` bounds the number of isolated coordinates using connected
  components and the loss in row count upon restriction.
* `IsPartition.exists_selector` extracts a splitting coordinate when this bound is
  tight on the full set of coordinates and the graph has an isolated vertex.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {U : Set ι}

/-- Restricting to the full vertex set leaves the number of isolated vertices unchanged. -/
public theorem ncard_isolated_univ (G : SimpleGraph ι) :
    {i | (G.induce Set.univ).IsIsolated i}.ncard = {i | G.IsIsolated i}.ncard := by
  apply Set.ncard_congr (fun i _ => i.val)
  · exact fun i hi j => hi ⟨j, trivial⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun i hi => ⟨⟨i, trivial⟩, fun j => hi j, rfl⟩

/-- The support of a column, indexed by the rows that fix it. -/
private def column (P : Finset (PartialAssignment ι)) (i : ι) :=
  P.filter fun ρ => ρ i ≠ none

/-- One of the two sides of a column. -/
private def side (P : Finset (PartialAssignment ι)) (i : ι) (b : Bool) :=
  P.filter fun ρ => ρ i = some b

private theorem side_subset (P : Finset (PartialAssignment ι)) (i : ι) (b : Bool) :
    side P i b ⊆ column P i :=
  monotone_filter_right P fun _ _ hb => by simp [hb]

private theorem side_strict (h : Nonsingular P) (i : ι) (b : Bool) :
    side P i b ⊂ column P i := by
  obtain ⟨ρ, hρ⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h i (!b)))
  refine ⟨side_subset P i b, fun hsub => ?_⟩
  have := (mem_filter.mp (hsub (side_subset P i (!b) hρ))).2
  simp [(mem_filter.mp hρ).2] at this

/-- A common row pins down the side of the larger column containing the smaller. -/
private theorem nested_of_not_adj {ρ : PartialAssignment ι} {i j : ι} {b c : Bool}
    (hne : i ≠ j) (hna : ¬ (crossingGraph P).Adj i j) (hρ : ρ ∈ P)
    (hi : ρ i = some b) (hj : ρ j = some c) :
    column P i ⊆ side P j c ∨ column P j ⊆ side P i b := by
  have sub {u v : ι} {d e : Bool} (hu : ρ u = some d) (hv : ρ v = some e)
      (h : ∃ a, ∀ σ ∈ P, σ u ≠ none → σ v = some a) : column P u ⊆ side P v e := by
    obtain ⟨a, ha⟩ := h
    have : a = e := Option.some.inj ((ha ρ hρ (by simp [hu])).symm.trans hv)
    subst a
    exact monotone_filter_right P ha
  by_contra h
  exact hna ⟨hne, ⟨ρ, hρ, by simp [hi], by simp [hj]⟩,
    fun hij => h (.inl (sub hi hj hij)), fun hji => h (.inr (sub hj hi hji))⟩

/-- The root and the two sides of each isolated retained coordinate. -/
private abbrev Region (P : Finset (PartialAssignment ι)) (U : Set ι) :=
  Option ({i : U // ((crossingGraph P).induce U).IsIsolated i} × Bool)

private theorem card_region [Finite ι] (P : Finset (PartialAssignment ι)) (U : Set ι) :
    Nat.card (Region P U) =
      2 * {i : U | ((crossingGraph P).induce U).IsIsolated i}.ncard + 1 := by
  rw [Finite.card_option, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.mul_comm]
  rfl

private def rows (P : Finset (PartialAssignment ι)) {U : Set ι} :
    Region P U → Finset (PartialAssignment ι)
  | none => P
  | some (i, b) => side P i.val b

/-- Two intersecting regions have a column support strictly above the smaller one and
contained in the larger one. -/
private theorem nested_regions (h : Nonsingular P) {s t : Region P U} (hne : s ≠ t)
    {ρ : PartialAssignment ι} (hs : ρ ∈ rows P s) (ht : ρ ∈ rows P t) :
    (∃ i : U, rows P s ⊂ column P i ∧ column P i ⊆ rows P t) ∨
    (∃ j : U, rows P t ⊂ column P j ∧ column P j ⊆ rows P s) := by
  rcases s with _ | ⟨i, b⟩ <;> rcases t with _ | ⟨j, c⟩
  · exact (hne rfl).elim
  · exact .inr ⟨j.val, side_strict h j.val c, filter_subset _ _⟩
  · exact .inl ⟨i.val, side_strict h i.val b, filter_subset _ _⟩
  · obtain ⟨hρ, hi⟩ := mem_filter.mp hs
    obtain ⟨_, hj⟩ := mem_filter.mp ht
    have hij : (i.val : ι) ≠ j.val := by
      intro heq
      have : i = j := Subtype.ext (Subtype.ext heq)
      subst j
      exact hne (by rw [Option.some.inj (hi.symm.trans hj)])
    exact (nested_of_not_adj hij (i.property j.val) hρ hi hj).imp
      (fun hi => ⟨i.val, side_strict h i.val b, hi⟩)
      (fun hj => ⟨j.val, side_strict h j.val c, hj⟩)

/-- Every column that does not lie in a region is constant there. -/
private theorem constant_on_region (s : Region P U) (j : U)
    (h : ¬ column P j ⊆ rows P s) :
    ∀ ρ ∈ rows P s, ∀ σ ∈ rows P s, ρ j = σ j := by
  rcases s with _ | ⟨i, b⟩
  · exact (h (filter_subset _ _)).elim
  by_cases heq : (i.val : ι) = j
  · intro ρ hρ σ hσ
    rw [← heq]
    exact (mem_filter.mp hρ).2.trans (mem_filter.mp hσ).2.symm
  by_cases hex : ∃ τ ∈ side P i.val b, τ j ≠ none
  · obtain ⟨τ, ht, htj⟩ := hex
    obtain ⟨hτ, hti⟩ := mem_filter.mp ht
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp htj
    have hsub := (nested_of_not_adj heq (i.property j) hτ hti hc).resolve_right h
    have hfix (ρ) (hρ : ρ ∈ side P i.val b) : ρ j = some c :=
      (mem_filter.mp (hsub (side_subset P i.val b hρ))).2
    exact fun ρ hρ σ hσ => (hfix ρ hρ).trans (hfix σ hσ).symm
  push Not at hex
  exact fun ρ hρ σ hσ => (hex ρ hρ).trans (hex σ hσ).symm

/-- Containment in a region propagates along edges, hence along walks. -/
private theorem column_subset_of_reachable {s : Region P U} {i j : U}
    (hr : ((crossingGraph P).induce U).Reachable i j) (hi : column P i ⊆ rows P s) :
    column P j ⊆ rows P s := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | @tail k l _ hkl hk =>
    obtain ⟨_, ⟨ρ, hρ, hρk, hρl⟩, hnc, _⟩ := hkl
    by_contra hl
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hρl
    apply hnc
    refine ⟨b, fun σ hσ hσk => ?_⟩
    exact (constant_on_region s l hl _ (hk (mem_filter.mpr ⟨hσ, hσk⟩))
      _ (hk (mem_filter.mpr ⟨hρ, hρk⟩))).trans hb

/-- A region selects the component of a largest support inside it. A region with
no such support selects a row among the discarded duplicates `D`. -/
private def Selects (s : Region P U) {D : Finset (PartialAssignment ι)} :
    ((crossingGraph P).induce U).ConnectedComponent ⊕ D → Prop
  | .inl C => ∃ i : U, ((crossingGraph P).induce U).connectedComponentMk i = C ∧
      column P i ⊆ rows P s ∧
      ∀ j : U, column P j ⊆ rows P s → (column P j).card ≤ (column P i).card
  | .inr ρ => ρ.val ∈ rows P s ∧ ∀ i : U, ¬ column P i ⊆ rows P s

private theorem selects_unique (h : Nonsingular P) {s t : Region P U}
    {D : Finset (PartialAssignment ι)} {x : ((crossingGraph P).induce U).ConnectedComponent ⊕ D}
    (hs : Selects s x) (ht : Selects t x) : s = t := by
  by_contra hne
  cases x with
  | inl C =>
    obtain ⟨i, rfl, hi, hmax⟩ := hs
    obtain ⟨j, hjc, hj, hmax'⟩ := ht
    have hji := SimpleGraph.ConnectedComponent.exact hjc
    have hit := column_subset_of_reachable hji hj
    have hjs := column_subset_of_reachable hji.symm hi
    obtain ⟨ρ, hρ, hρi⟩ := h.tight i
    have hmem : ρ ∈ column P i := mem_filter.mpr ⟨hρ, hρi⟩
    rcases nested_regions h hne (hi hmem) (hit hmem) with ⟨k, hsk, hkt⟩ | ⟨k, htk, hks⟩
    · exact (lt_of_le_of_lt (card_le_card hjs) (card_lt_card hsk)).not_ge (hmax' k hkt)
    · exact (lt_of_le_of_lt (card_le_card hit) (card_lt_card htk)).not_ge (hmax k hks)
  | inr ρ =>
    obtain ⟨hρ, hs⟩ := hs
    obtain ⟨hρ', ht⟩ := ht
    rcases nested_regions h hne hρ hρ' with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
    · exact ht i hi
    · exact hs i hi

open Classical in
private theorem exists_selection [Finite ι] (h : Nonsingular P) (hu : U.Nonempty)
    {R : Finset (PartialAssignment ι)}
    (hinj : Set.InjOn (fun ρ : PartialAssignment ι => fun i : U => ρ i) R)
    (s : Region P U) :
    ∃ x : ((crossingGraph P).induce U).ConnectedComponent ⊕ ↥(P \ R), Selects s x := by
  let A := {i : U | column P i ⊆ rows P s}
  by_cases ha : A.Nonempty
  · obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun i => (column P i).card) A.toFinite ha
    exact ⟨.inl _, i, rfl, hi, hmax⟩
  have hn (i : U) : ¬ column P i ⊆ rows P s := fun hi => ha ⟨i, hi⟩
  have hcard : 1 < (rows P s).card := by
    rcases s with _ | ⟨i, b⟩
    · obtain ⟨u, hu⟩ := hu
      exact (hn ⟨u, hu⟩ (filter_subset _ _)).elim
    · exact h i.val b
  have hsub : rows P s ⊆ P := by
    rcases s with _ | ⟨i, b⟩
    · exact Subset.rfl
    · exact filter_subset _ _
  have hex : ∃ ρ ∈ rows P s, ρ ∉ R := by
    by_contra! hR
    obtain ⟨ρ, hρ, σ, hσ, hne⟩ := one_lt_card.mp hcard
    exact hne (hinj (hR ρ hρ) (hR σ hσ) (funext fun i =>
      constant_on_region s i (hn i) ρ hρ σ hσ))
  obtain ⟨ρ, hρ, hρR⟩ := hex
  exact ⟨.inr ⟨ρ, mem_sdiff.mpr ⟨hsub hρ, hρR⟩⟩, hρ, hn⟩

open Classical in
private theorem exists_injection [Finite ι] (h : Nonsingular P) (hu : U.Nonempty)
    {R : Finset (PartialAssignment ι)}
    (hinj : Set.InjOn (fun ρ : PartialAssignment ι => fun i : U => ρ i) R) :
    ∃ g : Region P U → ((crossingGraph P).induce U).ConnectedComponent ⊕ ↥(P \ R),
      Function.Injective g ∧ ∀ s, Selects s (g s) := by
  choose g hg using exists_selection h hu hinj
  refine ⟨g, ?_, hg⟩
  intro s t heq
  exact selects_unique h (heq ▸ hg s) (hg t)

/-- Twice the number of isolates, plus one for the root, is at most the number of
connected components plus the number of rows lost on retaining `U`. -/
public theorem Nonsingular.isolates_le [Finite ι] (h : Nonsingular P) (U : Set ι)
    (hu : U.Nonempty) :
    2 * {i : U | ((crossingGraph P).induce U).IsIsolated i}.ncard + 1 +
      (patterns P U).card ≤ P.card + Nat.card ((crossingGraph P).induce U).ConnectedComponent := by
  classical
  let f := fun ρ : PartialAssignment ι => fun i : U => ρ i
  have hsurj : Set.SurjOn f P (patterns P U) := by
    simpa only [patterns, f, coe_image] using Set.surjOn_image f (P : Set (PartialAssignment ι))
  obtain ⟨R, hR, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  obtain ⟨g, hg, _⟩ := exists_injection h hu hinj
  have hcount := Nat.card_le_card_of_injective g hg
  rw [card_region, Nat.card_sum, Nat.card_eq_finsetCard] at hcount
  have hcard := card_sdiff_add_card_eq_card (coe_subset.mp hR)
  rw [← himg, card_image_of_injOn hinj]
  omega

/-- With no slack every component is selected. An isolated coordinate maximizing
support among the isolates must be selected at the root. -/
private theorem exists_largest_isolate [Finite ι] (h : Nonsingular P)
    (hiso : ∃ i, (crossingGraph P).IsIsolated i)
    (heq : 2 * {i | (crossingGraph P).IsIsolated i}.ncard + 1 =
      Nat.card (crossingGraph P).ConnectedComponent) :
    ∃ i, (crossingGraph P).IsIsolated i ∧ ∀ j, (column P j).card ≤ (column P i).card := by
  classical
  let U : Set ι := Set.univ
  let G := (crossingGraph P).induce U
  let A := {i : U | G.IsIsolated i}
  obtain ⟨u, hu⟩ := hiso
  have hU : U.Nonempty := ⟨u, Set.mem_univ _⟩
  have hinj : Set.InjOn (fun ρ : PartialAssignment ι => fun i : U => ρ i) P :=
    fun _ _ _ _ he => funext fun i => congrFun he ⟨i, Set.mem_univ _⟩
  obtain ⟨g, hg, hsel⟩ := exists_injection h hU hinj
  have hc : Nat.card (Region P U) = Nat.card (G.ConnectedComponent ⊕ ↥(P \ P)) := by
    dsimp only [G, U]
    rw [card_region, Nat.card_sum, Nat.card_eq_finsetCard, Finset.sdiff_self, card_empty,
      ncard_isolated_univ, Nat.card_congr (SimpleGraph.induceUnivIso _).connectedComponentEquiv,
      heq, Nat.add_zero]
  have hA : A.Nonempty := ⟨⟨u, Set.mem_univ _⟩, fun j => hu j⟩
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun i => (column P i).card) A.toFinite hA
  obtain ⟨s, hs⟩ := (hg.bijective_of_nat_card_le hc.ge).surjective (.inl (G.connectedComponentMk i))
  have hchosen := hsel s
  rw [hs] at hchosen
  obtain ⟨j, hji, hsub, hlarge⟩ := hchosen
  have hij : i = j := by
    by_contra hne
    obtain ⟨k, hk⟩ := (SimpleGraph.ConnectedComponent.exact hji.symm).nonempty_neighborSet_left hne
    exact hi k hk
  subst j
  rcases s with _ | ⟨k, b⟩
  · exact ⟨i, fun j => hi ⟨j, Set.mem_univ _⟩,
      fun j => hlarge ⟨j, Set.mem_univ _⟩ (filter_subset _ _)⟩
  · have hlt := lt_of_le_of_lt (card_le_card hsub) (card_lt_card (side_strict h k.val b))
    exact (hlt.not_ge (hmax k.val k.property)).elim

/-- When the isolate bound is tight on the full coordinate set and an isolate exists,
one coordinate is fixed in every row and separates all other coordinates into two sides. -/
public theorem IsPartition.exists_selector [Finite ι] (hp : IsPartition P) (h : Nonsingular P)
    (hiso : ∃ i, (crossingGraph P).IsIsolated i)
    (heq : 2 * {i | (crossingGraph P).IsIsolated i}.ncard + 1 =
      Nat.card (crossingGraph P).ConnectedComponent) :
    ∃ i, (∀ ρ ∈ P, ρ i ≠ none) ∧ ∀ j ≠ i, ∃ b, ∀ ρ ∈ P, ρ j ≠ none → ρ i = some b := by
  obtain ⟨i, hi, hmax⟩ := exists_largest_isolate h hiso heq
  have nested (j : ι) (hne : j ≠ i) (hj : ∃ ρ ∈ P, ρ i ≠ none ∧ ρ j ≠ none) :
      ∃ b, ∀ ρ ∈ P, ρ j ≠ none → ρ i = some b := by
    by_contra hji
    apply hi j
    refine ⟨hne.symm, hj, ?_, hji⟩
    rintro ⟨b, hb⟩
    have hsub : column P i ⊆ side P j b := monotone_filter_right P hb
    exact (lt_of_le_of_lt (card_le_card hsub) (card_lt_card (side_strict h j b))).not_ge (hmax j)
  have hfull (ρ) (hρ : ρ ∈ P) : ρ i ≠ none := by
    intro hr
    obtain ⟨σ, hσ, hσi⟩ := h.tight i
    have hne : ρ ≠ σ := fun he => hσi (he ▸ hr)
    obtain ⟨j, hρj, hσj, _⟩ := hp.conflict hρ hσ hne
    obtain ⟨b, hb⟩ := nested j (fun he => hρj (he ▸ hr)) ⟨σ, hσ, hσi, hσj⟩
    exact Option.some_ne_none b ((hb ρ hρ hρj).symm.trans hr)
  refine ⟨i, hfull, fun j hji => ?_⟩
  obtain ⟨ρ, hρ, hj⟩ := h.tight j
  exact nested j hji ⟨ρ, hρ, hfull ρ hρ, hj⟩

end Cslib.BitString.SubcubePartition
