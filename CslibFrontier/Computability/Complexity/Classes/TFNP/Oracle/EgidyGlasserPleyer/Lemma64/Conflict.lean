/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PartialOracle
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndependentTransversal
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Set.Card

/-!
# Conflict graphs of partial oracles

In the proof of Lemma 64 of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026], every word `q` of a
set `Q̂` comes with many candidate assurances `T_q`, partial oracles with small domains. Of the
candidates for one word, at most one disagrees with a fixed oracle `A` at any given word (Claim 75).
Claims 76 and 77 select one candidate per word so that the selected candidates pairwise agree: an
independent transversal of the *conflict graph*, in which two partial oracles are adjacent when they
disagree at a word where both are defined (Definition 56).

The source applies the theorem of Glock and Sudakov [EgidyGlasserPleyer2026, Lemma 57], which needs
parts of size `6 M` for an average degree `M`. Here the independent transversal comes from
`Cslib.Combinatorics.SimpleGraph.exists_independent_transversal_of_sum_cross_degree_le`, which needs
parts of size `22 M`; the parts have `44 N R` elements instead of the source's
`12 p_j(d) r_{i+1}(d)`.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.Lemma64.conflictGraph`: Definition 56, on all partial
  oracles.

## Main results

* `Lemma64.card_le_card_filter_eqOn_add`: Claim 76, the pruning step.
* `Lemma64.sum_card_conflict_le`: the bound of Claim 77 on the conflicts between two parts.
* `Lemma64.exists_pairwise_eqOn`: Claim 77.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer.Lemma64

open PartialOracle Finset

/-- The *conflict graph* [EgidyGlasserPleyer2026, Definition 56]: two partial oracles are adjacent
when they disagree at a word on which both are defined. The source restricts it to a set of
assurances; here it is a graph on all partial oracles. -/
def conflictGraph : SimpleGraph PartialOracle where
  Adj τ τ' := ¬Set.EqOn τ τ' (τ.dom ∩ τ'.dom)
  symm := ⟨fun _ _ h h' => h fun _ hv => (h' ⟨hv.2, hv.1⟩).symm⟩
  loopless := ⟨fun _ h => h fun _ _ => rfl⟩

theorem conflictGraph_adj {τ τ' : PartialOracle} :
    conflictGraph.Adj τ τ' ↔ ¬Set.EqOn τ τ' (τ.dom ∩ τ'.dom) := Iff.rfl

variable {B : PartialOracle} {N : ℕ}

open Classical in
/-- Of a family in which at most one member disagrees with `B` at each word, at most `|D|` members
disagree with `B` somewhere on a finite set `D`. -/
private theorem card_le_ncard_of_exists (S : Finset PartialOracle)
    (hS : ∀ u, (S.filter fun τ => u ∈ τ.dom ∧ τ u ≠ B u).card ≤ 1) {D : Set (List Bool)}
    (hD : D.Finite) {S' : Finset PartialOracle} (hS' : S' ⊆ S)
    (h : ∀ τ ∈ S', ∃ u ∈ D, u ∈ τ.dom ∧ τ u ≠ B u) : S'.card ≤ D.ncard := by
  rw [Set.ncard_eq_toFinset_card D hD]
  calc _ ≤ (hD.toFinset.biUnion fun u => S.filter fun τ => u ∈ τ.dom ∧ τ u ≠ B u).card := by
        refine card_le_card fun τ hτ => ?_
        obtain ⟨u, hu, hbad⟩ := h τ hτ
        exact mem_biUnion.2 ⟨u, hD.mem_toFinset.2 hu, mem_filter.2 ⟨hS' hτ, hbad⟩⟩
    _ ≤ ∑ u ∈ hD.toFinset, 1 := card_biUnion_le.trans (sum_le_sum fun u _ => hS u)
    _ = _ := by simp

open Classical in
/-- **Claim 76** [EgidyGlasserPleyer2026]: if at most one member of `T` disagrees with `B` at each
word, all but at most `|W|` members of `T` agree with `B` on `W`. -/
theorem card_le_card_filter_eqOn_add (T : Finset PartialOracle)
    (hT : ∀ u, (T.filter fun τ => u ∈ τ.dom ∧ τ u ≠ B u).card ≤ 1) (W : Finset (List Bool)) :
    T.card ≤ (T.filter fun τ => ∀ v ∈ W, v ∈ τ.dom → τ v = B v).card + W.card := by
  rw [← card_filter_add_card_filter_not (fun τ : PartialOracle =>
    ∀ v ∈ W, v ∈ τ.dom → τ v = B v)]
  refine Nat.add_le_add_left ((card_le_ncard_of_exists T hT W.finite_toSet (filter_subset _ _)
    fun τ hτ => ?_).trans (Set.ncard_coe_finset W).le) _
  have hτ := (mem_filter.1 hτ).2
  simp only [not_forall] at hτ
  obtain ⟨v, hv, hvτ, hne⟩ := hτ
  exact ⟨v, hv, hvτ, hne⟩

open Classical in
/-- **The conflicts between two parts** [EgidyGlasserPleyer2026, proof of Claim 77]: if in each of
two families at most one member disagrees with `B` at each word, and all members have at most `N`
words in their domains, then there are at most `(|S₁| + |S₂|) N` conflicting pairs between them.
A conflict at `u` makes one of the two members disagree with `B` at `u`, a word of the other's
domain. -/
theorem sum_card_conflict_le {S₁ S₂ : Finset PartialOracle}
    (hfin₁ : ∀ τ ∈ S₁, τ.dom.Finite ∧ τ.dom.ncard ≤ N)
    (hfin₂ : ∀ τ ∈ S₂, τ.dom.Finite ∧ τ.dom.ncard ≤ N)
    (hbad₁ : ∀ u, (S₁.filter fun τ => u ∈ τ.dom ∧ τ u ≠ B u).card ≤ 1)
    (hbad₂ : ∀ u, (S₂.filter fun τ => u ∈ τ.dom ∧ τ u ≠ B u).card ≤ 1) :
    ∑ a ∈ S₁, (S₂.filter fun b => conflictGraph.Adj a b).card ≤ (S₁.card + S₂.card) * N := by
  let R (a b : PartialOracle) : Prop := ∃ u ∈ b.dom, u ∈ a.dom ∧ a u ≠ B u
  have hsplit (a : PartialOracle) : (S₂.filter fun b => conflictGraph.Adj a b).card ≤
      (S₂.filter fun b => ∃ u ∈ a.dom, u ∈ b.dom ∧ b u ≠ B u).card +
        (S₂.filter fun b => R a b).card := by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    obtain ⟨hbS, hab⟩ := mem_filter.1 hb
    rw [mem_union, mem_filter, mem_filter]
    by_contra h
    refine hab fun v hv => ?_
    have ha : a v = B v := by_contra fun hne => h (Or.inr ⟨hbS, v, hv.2, hv.1, hne⟩)
    have hb' : b v = B v := by_contra fun hne => h (Or.inl ⟨hbS, v, hv.1, hv.2, hne⟩)
    rw [ha, hb']
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S₁) (t := S₂) (r := R)
  simp only [bipartiteAbove, bipartiteBelow] at hsum
  calc _ ≤ ∑ a ∈ S₁, ((S₂.filter fun b => ∃ u ∈ a.dom, u ∈ b.dom ∧ b u ≠ B u).card +
          (S₂.filter fun b => R a b).card) := sum_le_sum fun a _ => hsplit a
    _ = ∑ a ∈ S₁, (S₂.filter fun b => ∃ u ∈ a.dom, u ∈ b.dom ∧ b u ≠ B u).card +
          ∑ b ∈ S₂, (S₁.filter fun a => R a b).card := by rw [sum_add_distrib, hsum]
    _ ≤ ∑ _a ∈ S₁, N + ∑ _b ∈ S₂, N := by
        gcongr with a ha b hb
        · exact (card_le_ncard_of_exists S₂ hbad₂ (hfin₁ a ha).1 (filter_subset _ _)
            fun b hb => (mem_filter.1 hb).2).trans (hfin₁ a ha).2
        · exact (card_le_ncard_of_exists S₁ hbad₁ (hfin₂ b hb).1 (filter_subset _ _)
            fun a ha => (mem_filter.1 ha).2).trans (hfin₂ b hb).2
    _ = (S₁.card + S₂.card) * N := by simp [add_mul]

open Classical in
/-- **Claim 77** [EgidyGlasserPleyer2026], with the constant `22` of
`exists_independent_transversal_of_sum_cross_degree_le` in place of the source's `6`: let there be
at most `R` parts `V q`, each with `44 N R > 0` members, all members with at most `N` words in their
domains, and in each part at most one member disagreeing with `B` at each word. Then one member
`f q ∈ V q` can be chosen from each part so that the chosen members pairwise agree. -/
theorem exists_pairwise_eqOn {ι : Type} [Fintype ι] {R : ℕ} (V : ι → Finset PartialOracle)
    (hcard : ∀ q, (V q).card = 44 * N * R) (hpos : 0 < N * R) (hι : Fintype.card ι ≤ R)
    (hfin : ∀ q, ∀ τ ∈ V q, τ.dom.Finite ∧ τ.dom.ncard ≤ N)
    (hbad : ∀ q u, ((V q).filter fun τ => u ∈ τ.dom ∧ τ u ≠ B u).card ≤ 1) :
    ∃ f : ι → PartialOracle, (∀ q, f q ∈ V q) ∧
      ∀ q g, Set.EqOn (f q) (f g) ((f q).dom ∩ (f g).dom) := by
  have hdeg (q : ι) : ∑ a ∈ V q, ∑ g ∈ univ.erase q,
      ((V g).filter fun b => conflictGraph.Adj a b).card ≤ 2 * N * R * (V q).card := by
    rw [sum_comm]
    calc _ ≤ ∑ g ∈ univ.erase q, ((V q).card + (V g).card) * N :=
          sum_le_sum fun g _ => sum_card_conflict_le (hfin q) (hfin g) (hbad q) (hbad g)
      _ ≤ ∑ _g ∈ (univ : Finset ι), 2 * N * (V q).card := by
          refine (sum_le_sum fun g _ => ?_).trans (sum_le_sum_of_subset (erase_subset _ _))
          rw [hcard, hcard]
          exact le_of_eq (by ring)
      _ ≤ 2 * N * R * (V q).card := by
          rw [sum_const, card_univ, smul_eq_mul]
          calc _ ≤ R * (2 * N * (V q).card) := Nat.mul_le_mul_right _ hι
            _ = _ := by ring
  obtain ⟨f, hf, hind⟩ :=
    Cslib.Combinatorics.SimpleGraph.exists_independent_transversal_of_sum_cross_degree_le
      (G := conflictGraph) (V := V) (M := 2 * N * R)
      (fun q => card_pos.1 (by rw [hcard, mul_assoc]; exact Nat.mul_pos (by norm_num) hpos))
      hdeg (fun q => le_of_eq (by rw [hcard]; ring))
  refine ⟨f, hf, fun q g => ?_⟩
  by_cases hqg : q = g
  · subst hqg
    exact fun _ _ => rfl
  · exact not_not.1 (hind hqg)

end Cslib.Complexity.EgidyGlasserPleyer.Lemma64
