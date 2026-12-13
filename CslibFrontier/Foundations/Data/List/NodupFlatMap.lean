/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Nodup.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sigma

/-!
# Distinct items of mapped lists

The items `f i k` for the distinct indices `i` of a list and the distinct entries `k` of lists
`ks i` are distinct when `f` determines both `i` and `k` (`List.nodup_flatMap_map`).

## Main results

* `List.nodup_flatMap_map`: the flat map of the mapped lists has no duplicates.
* `List.nodup_flatMap_zipIdx_map`: an outer index separates each duplicate-free list.
* `List.nodup_flatMap_zipIdx`: numbering both levels distinguishes every occurrence.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the keys of the units that
the evaluator of the proof of Theorem J.3 writes (p. 54); source module `Nc.Grp.StepBase`.
-/

public section

namespace List

/-- The items `f i k` of several lists `ks i`, for the indices `i` of a list without duplicates,
are distinct if the lists have no duplicates and `f i k` determines `i` and `k`. -/
theorem nodup_flatMap_map {ι κ β : Type*} {l : List ι} (hl : l.Nodup) {ks : ι → List κ}
    (hks : ∀ i, (ks i).Nodup) {f : ι → κ → β}
    (hf : ∀ i k i' k', f i k = f i' k' → i = i' ∧ k = k') :
    (l.flatMap fun i => (ks i).map (f i)).Nodup :=
  nodup_flatMap.2 ⟨fun i _ => (hks i).map fun k k' h => (hf i k i k' h).2,
    hl.imp fun hii' => disjoint_left.2 fun a h h' => by
      obtain ⟨k, -, rfl⟩ := mem_map.1 h
      obtain ⟨k', -, h'⟩ := mem_map.1 h'
      exact hii' (hf _ _ _ _ h'.symm).1⟩

/-- Tagging every entry with its outer list index preserves distinctness within each list
and separates the entries of different lists. -/
theorem nodup_flatMap_zipIdx_map {α β : Type*} {l : List α} {f : α → List β}
    (hf : ∀ a ∈ l, (f a).Nodup) :
    (l.zipIdx.flatMap fun i => (f i.1).map fun b => (i.2, b)).Nodup := by
  refine nodup_flatMap.2 ⟨?_, (pairwise_map.mp (nodup_zipIdx_map_snd l)).imp ?_⟩
  · intro i hi
    exact (hf i.1 (fst_mem_of_mem_zipIdx hi)).map fun _ _ h => congrArg Prod.snd h
  · intro i j hij
    refine disjoint_left.2 fun b hi hj => ?_
    obtain ⟨a, -, rfl⟩ := mem_map.mp hi
    obtain ⟨a', -, h⟩ := mem_map.mp hj
    exact hij (congrArg Prod.fst h.symm)

/-- A flattened enumeration has distinct entries if each output identifies its two indices. -/
theorem nodup_flatMap_zipIdx {α β γ : Type*} (l : List α) (ks : α → List β)
    {f : α × ℕ → β × ℕ → γ} (key : γ → ℕ × ℕ)
    (hkey : ∀ i k, key (f i k) = (i.2, k.2)) :
    (l.zipIdx.flatMap fun i => (ks i.1).zipIdx.map (f i)).Nodup := by
  refine nodup_flatMap.2 ⟨fun i _ => Nodup.of_map (fun a => (key a).2) ?_,
    (pairwise_map.mp (nodup_zipIdx_map_snd l)).imp fun hij => disjoint_left.2 ?_⟩
  · simpa only [map_map, Function.comp_def, hkey] using nodup_zipIdx_map_snd (ks i.1)
  · intro a ha hb
    obtain ⟨k, -, rfl⟩ := mem_map.mp ha
    obtain ⟨k', -, h⟩ := mem_map.mp hb
    have hidx := congrArg key h
    rw [hkey, hkey] at hidx
    exact hij (congrArg Prod.fst hidx).symm

end List
