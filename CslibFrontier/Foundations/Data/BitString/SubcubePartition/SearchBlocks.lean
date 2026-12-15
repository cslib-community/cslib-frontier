/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Crossing
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.EndComponent

/-!
# Splitting a family of cells on a face of the cube

Given a face, keep the cells meeting the face and the coordinates still free on the
face. If the free coordinates are contained in a set with search blocks, then either
some free coordinate is fixed by all surviving cells or at most three free coordinates
still suffice to distinguish them. Coverage is unnecessary for this dichotomy.

## Main definitions

* `HasSearchBlocks` splits retained coordinates into closed blocks of size at most three.
* `SeparatesOn` requires every pair of distinct rows to conflict on `W`.

## Main results

* `HasSearchBlocks.split_or_three` finds a query without duplication or a final
  set of at most three queries.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} {P Q : Finset (PartialAssignment ι)} {U W : Finset ι}

/-- The retained coordinates split into closed sets of at most three coordinates.
For a triple, all rows fixing any of its coordinates agree outside it on `U`. -/
@[expose] public def HasSearchBlocks (P : Finset (PartialAssignment ι)) (U : Finset ι) : Prop :=
  ∀ i ∈ U, ∃ T : Finset ι, T ⊆ U ∧ i ∈ T ∧ T.card ≤ 3 ∧
    (∀ j ∈ T, ∀ k ∈ U, (crossingGraph P).Adj j k → k ∈ T) ∧
    (T.card = 3 → ∀ ρ ∈ P, ∀ σ ∈ P, (∃ u ∈ T, ρ u ≠ none) →
      (∃ v ∈ T, σ v ≠ none) → ∀ x ∈ U, x ∉ T → ρ x = σ x)

/-- Any two different rows conflict on a coordinate in `W`. -/
@[expose] public def SeparatesOn (Q : Finset (PartialAssignment ι)) (W : Finset ι) : Prop :=
  ∀ ρ ∈ Q, ∀ σ ∈ Q, ρ ≠ σ → ∃ j ∈ W, ρ j ≠ none ∧ σ j ≠ none ∧ ρ j ≠ σ j

/-- A maximum support cannot lie in a single side of a column that also
meets a row missing from that support. -/
private theorem not_in_side {i j : ι} {ρ : PartialAssignment ι}
    (hmax : (columnSupport Q j).card ≤ (columnSupport Q i).card)
    (hr : ρ ∈ Q) (hi : ρ i = none) (hj : ρ j ≠ none)
    (b : Bool) : ¬ ∀ σ ∈ Q, σ i ≠ none → σ j = some b := by
  intro h
  apply (card_lt_card (s := columnSupport Q i) (t := columnSupport Q j) ?_).not_ge hmax
  refine ⟨monotone_filter_right Q fun σ hs hsi => by simp [h σ hs hsi], ?_⟩
  intro hsub
  exact (mem_filter.mp (hsub (mem_filter.mpr ⟨hr, hj⟩))).2 hi

/-- A conflict across the boundary of a largest support gives a crossing. -/
private theorem crossing_witness (hsub : Q ⊆ P) (hQ : SeparatesOn Q W) {i : ι}
    (hmax : ∀ j ∈ W, (columnSupport Q j).card ≤ (columnSupport Q i).card)
    {ρ σ : PartialAssignment ι} (hr : ρ ∈ Q) (hi : ρ i = none)
    (hs : σ ∈ Q) (hsi : σ i ≠ none) :
    ∃ j ∈ W, (crossingGraph P).Adj i j ∧ ρ j ≠ none ∧ σ j ≠ none ∧ ρ j ≠ σ j := by
  obtain ⟨j, hj, hrj, hsj, hne⟩ := hQ ρ hr σ hs (fun e => hsi (e ▸ hi))
  refine ⟨j, hj, ⟨fun e => hrj (e ▸ hi), ⟨σ, hsub hs, hsi, hsj⟩, ?_, ?_⟩, hrj, hsj, hne⟩
  · rintro ⟨b, hb⟩
    exact not_in_side (hmax j hj) hr hi hrj b fun τ ht => hb τ (hsub ht)
  · rintro ⟨b, hb⟩
    exact Option.some_ne_none b ((hb ρ (hsub hr) hrj).symm.trans hi)

/-- A missing row forces two distinct neighbors. A unique witness would have to
take the bit opposite to that row everywhere on the largest support. -/
private theorem two_neighbors (hsub : Q ⊆ P) (hQ : SeparatesOn Q W) {i : ι}
    (hmax : ∀ j ∈ W, (columnSupport Q j).card ≤ (columnSupport Q i).card)
    {ρ σ : PartialAssignment ι} (hr : ρ ∈ Q) (hi : ρ i = none)
    (hs : σ ∈ Q) (hsi : σ i ≠ none) :
    ∃ j ∈ W, ∃ k ∈ W, (crossingGraph P).Adj i j ∧ (crossingGraph P).Adj i k ∧ j ≠ k := by
  obtain ⟨j, hj, hij, hrj, hsj, hne⟩ := crossing_witness hsub hQ hmax hr hi hs hsi
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hsj
  by_contra! h
  apply not_in_side (hmax j hj) hr hi hrj b
  intro τ ht hti
  obtain ⟨k, hk, hik, _, htk, hne'⟩ := crossing_witness hsub hQ hmax hr hi ht hti
  have he := h j hj k hk hij hik
  subst k
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hrj
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp htk
  cases a <;> cases b <;> cases c <;> simp [ha, hb, hc] at hne hne' ⊢

/-- When no free coordinate splits without duplication, at most three of them
suffice to distinguish all surviving cells. -/
public theorem HasSearchBlocks.split_or_three (h : HasSearchBlocks P U) (hsub : Q ⊆ P)
    (hW : W ⊆ U) (hQ : SeparatesOn Q W) :
    (∃ i ∈ W, ∀ ρ ∈ Q, ρ i ≠ none) ∨
    ∃ T : Finset ι, T ⊆ W ∧ T.card ≤ 3 ∧ SeparatesOn Q T := by
  classical
  by_cases hsmall : W.card ≤ 3
  · exact .inr ⟨W, Subset.rfl, hsmall, hQ⟩
  obtain ⟨i, hi, hmax⟩ := W.exists_max_image (fun i => (columnSupport Q i).card)
    (card_pos.mp (by omega))
  by_cases he : (columnSupport Q i).Nonempty
  case neg =>
    right
    refine ⟨∅, empty_subset _, by simp, fun ρ hr σ hs hne => ?_⟩
    obtain ⟨j, hj, hrj, -⟩ := hQ ρ hr σ hs hne
    have hj' : (columnSupport Q j).Nonempty := ⟨ρ, mem_filter.mpr ⟨hr, hrj⟩⟩
    exact (he (card_pos.mp ((card_pos.mpr hj').trans_le (hmax j hj)))).elim
  obtain ⟨σ, hs⟩ := he
  obtain ⟨hs, hsi⟩ := mem_filter.mp hs
  by_cases hall : ∀ ρ ∈ Q, ρ i ≠ none
  · exact .inl ⟨i, hi, hall⟩
  push Not at hall
  obtain ⟨ρ, hr, hri⟩ := hall
  obtain ⟨T, _, hit, hcard, hclosed, hend⟩ := h i (hW hi)
  have hthree : T.card = 3 := by
    obtain ⟨j, hj, k, hk, hij, hik, hjk⟩ := two_neighbors hsub hQ hmax hr hri hs hsi
    have htr : ({i, j, k} : Finset ι) ⊆ T := by
      simpa only [insert_subset_iff, singleton_subset_iff] using
        And.intro hit ⟨hclosed i hit j (hW hj) hij, hclosed i hit k (hW hk) hik⟩
    have := card_le_card htr
    simp [hij.ne, hik.ne, hjk] at this
    omega
  have htouch (τ) (ht : τ ∈ Q) : ∃ j ∈ T, τ j ≠ none := by
    by_cases hti : τ i = none
    · obtain ⟨j, hj, hij, htj, -⟩ := crossing_witness hsub hQ hmax ht hti hs hsi
      exact ⟨j, hclosed i hit j (hW hj) hij, htj⟩
    exact ⟨i, hit, hti⟩
  right
  refine ⟨T ∩ W, inter_subset_right, (card_le_card inter_subset_left).trans hcard, ?_⟩
  intro τ ht υ hu hne
  obtain ⟨j, hj, htj, huj, hdiff⟩ := hQ τ ht υ hu hne
  have hjt : j ∈ T := by
    by_contra hout
    exact hdiff (hend hthree τ (hsub ht) υ (hsub hu) (htouch τ ht) (htouch υ hu) j (hW hj) hout)
  exact ⟨j, mem_inter.mpr ⟨hjt, hj⟩, htj, huj, hdiff⟩

end Cslib.BitString.SubcubePartition
