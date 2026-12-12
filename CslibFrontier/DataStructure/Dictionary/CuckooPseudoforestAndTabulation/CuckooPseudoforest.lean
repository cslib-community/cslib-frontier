/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Capacitated `(d, b)`-Cuckoo Hypergraph and `(2, 1)`-Cuckoo Pseudoforest Equivalences

Zero-`Real`, computable finite combinatorial characterizations for cuckoo hashing:

1. **Capacitated `(d, b)`-cuckoo hypergraphs** ([Hakimi1965], [FotakisPaghSandersSpirakis2005],
   [DietzfelbingerWeidling2007]): exact 3-way equivalence between load-`≤ b` placement, key-side
   Hall expansion, and bucket-side Hakimi density (`isCapacitatedPlaceable_tfae`).
2. **`(2, 1)`-cuckoo multigraphs** ([PaghRodler2004]): exact 4-way equivalence between cuckoo
   placeability, key-side Hall expansion, bucket-side induced-edge density, and the computable
   connected-component pseudoforest condition (`isCuckooPlaceable_iff_pseudoforest`), together with
   the dynamic single-key insertion dichotomy (`isCuckooPlaceable_insert_iff`) and bipartite
   two-table specialization (`twoTableCuckoo_iff_card_le_add`).

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCapacitatedPlaceable`,
  `SatisfiesKeyHall`, `SatisfiesBucketDensity`: `(d, b)`-cuckoo placement, key-side Hall expansion,
  and bucket-side Hakimi density predicates.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCuckooPlaceable`,
  `cuckooStep`, `cuckooComponent`, `inducedEdgeCount`, `IsCuckooPseudoforest`:
  `(2, 1)`-cuckoo multigraph placement and computable connected-component pseudoforest predicate.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.CuckooPlaceableEquiv`: named 4-way
  characterization structure for `(2, 1)`-cuckoo multigraphs.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCapacitatedPlaceable_tfae`: exact 3-way
  Hall–Hakimi equivalence for capacitated `(d, b)`-cuckoo hashing.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation`:
  `card_cuckooComponent_le_inducedEdgeCount_add_one` — every connected component `C` satisfies
  `|C| ≤ |E[C]| + 1`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCuckooPlaceable_iff_pseudoforest`: exact
  4-way `(2, 1)`-cuckoo pseudoforest characterization.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCuckooPlaceable_insert_iff`: dynamic
  single-key insertion dichotomy in terms of component saturation.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.twoTableCuckoo_iff_card_le_add`: bipartite
  two-table cuckoo specialization.

## Implementation notes

* Capacitated `(d, b)`-placement is reduced to Mathlib's finite Hall marriage theorem by expanding
  each bucket `v : V` into `b` distinct slots `V × Fin b` and assigning keys per bucket via
  `Finset.equivFin`.
* Connected components of the `(2, 1)`-cuckoo multigraph are computed constructively by iterating
  `cuckooStep` `Fintype.card V` times (`cuckooComponent`), while `inducedEdgeCount` counts keys in
  `K` with full multiplicity so self-loops and parallel edges are faithfully accounted for.
* The monotone potential `|E[S]| - |S|` under `cuckooStep` drives both the component tree/unicyclic
  bound (`card_cuckooComponent_le_inducedEdgeCount_add_one`) and the reduction from arbitrary vertex
  subsets `U` to connected components in `isCuckooPlaceable_iff_pseudoforest` and
  `isCuckooPlaceable_insert_iff`.

## References

* [Hakimi1965]
* [PaghRodler2004]
* [FotakisPaghSandersSpirakis2005]
* [DietzfelbingerWeidling2007]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-! ### 1. Capacitated `(d, b)`-Cuckoo Hall–Hakimi Equivalence -/

section Capacitated

variable {K V : Type*} [DecidableEq V]

/-- Key-side Hall expansion for capacity `b`: every key subset `T` satisfies
`T.card ≤ b * (T.biUnion choices).card`. -/
@[expose] def SatisfiesKeyHall (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ T : Finset K, T.card ≤ b * (T.biUnion choices).card

variable [Fintype K]

/-- Valid load-`≤ b` placement assigning each key `x : K` to one of `choices x` so every bucket
`v : V` receives at most `b` keys. -/
@[expose] def IsCapacitatedPlaceable (b : ℕ) (choices : K → Finset V) : Prop :=
  ∃ place : K → V,
    (∀ x : K, place x ∈ choices x) ∧
    ∀ v : V, (Finset.univ.filter fun x : K => place x = v).card ≤ b

/-- Bucket-side Hakimi density for capacity `b`: every bucket subset `U` wholly contains the choice
set of at most `b * U.card` keys. -/
@[expose] def SatisfiesBucketDensity (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ U : Finset V, (Finset.univ.filter fun x : K => choices x ⊆ U).card ≤ b * U.card

private lemma isCapacitatedPlaceable_iff_satisfiesKeyHall
    (b : ℕ) (choices : K → Finset V) :
    IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices := by
  classical
  -- Expand each bucket `v : V` into `b` distinct slots `V × Fin b` and apply Hall's theorem.
  let slots : K → Finset (V × Fin b) := fun x => choices x ×ˢ (Finset.univ : Finset (Fin b))
  have hbiUnion : ∀ T : Finset K,
      T.biUnion slots = T.biUnion choices ×ˢ (Finset.univ : Finset (Fin b)) := by
    intro T
    ext ⟨v, j⟩
    simp [slots]
  have hhall : SatisfiesKeyHall b choices ↔
      ∃ f : K → V × Fin b, Function.Injective f ∧ ∀ x, f x ∈ slots x := by
    rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' slots]
    refine forall_congr' fun T => ?_
    rw [hbiUnion T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [hhall]
  constructor
  · -- Forward: index keys mapped to each bucket `v` into `Fin b` via `Finset.equivFin`.
    rintro ⟨place, hmem, hcap⟩
    let idx : ∀ v : V, {x : K // place x = v} ≃
        Fin (Finset.univ.filter fun x : K => place x = v).card := fun v =>
      (Equiv.subtypeEquivRight fun x => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]).trans
        (Finset.equivFin _)
    refine ⟨fun x => (place x, Fin.castLE (hcap (place x)) (idx (place x) ⟨x, rfl⟩)), ?_, ?_⟩
    · intro x y hxy
      have haux : ∀ (v₁ v₂ : V) (hx : place x = v₁) (hy : place y = v₂),
          v₁ = v₂ →
          Fin.castLE (hcap v₁) (idx v₁ ⟨x, hx⟩) = Fin.castLE (hcap v₂) (idx v₂ ⟨y, hy⟩) →
          x = y := by
        rintro v _ hx hy rfl hEq
        exact congrArg Subtype.val ((idx v).injective (Fin.castLE_injective (hcap v) hEq))
      exact haux (place x) (place y) rfl rfl (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    · intro x
      simpa [slots] using hmem x
  · -- Backward: project injective slot assignment to buckets; slot indices bound each fiber.
    rintro ⟨f, hinj, hmem⟩
    refine ⟨fun x => (f x).1, fun x => (Finset.mem_product.mp (hmem x)).1, fun v => ?_⟩
    let S := Finset.univ.filter fun x : K => (f x).1 = v
    have hinjS : Set.InjOn (fun x : K => (f x).2) (S : Set K) := by
      intro x hx y hy h2
      have hx' : (f x).1 = v := (Finset.mem_filter.mp hx).2
      have hy' : (f y).1 = v := (Finset.mem_filter.mp hy).2
      exact hinj (Prod.ext (hx'.trans hy'.symm) h2)
    calc
      S.card = (S.image fun x : K => (f x).2).card :=
        (Finset.card_image_of_injOn hinjS).symm
      _ ≤ (Finset.univ : Finset (Fin b)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = b := by simp

private lemma satisfiesKeyHall_iff_satisfiesBucketDensity
    (b : ℕ) (choices : K → Finset V) :
    SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices := by
  constructor
  · intro hhall U
    let T := Finset.univ.filter fun x : K => choices x ⊆ U
    have hsub : T.biUnion choices ⊆ U := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
      exact (Finset.mem_filter.mp hx).2 hvx
    exact (hhall T).trans (Nat.mul_le_mul_left b (Finset.card_le_card hsub))
  · intro hdens T
    have hsub : T ⊆ Finset.univ.filter fun x : K => choices x ⊆ T.biUnion choices := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun v hv => ?_⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
    exact (Finset.card_le_card hsub).trans (hdens (T.biUnion choices))

/-- **Exact 3-Way `(d, b)`-Cuckoo Hypergraph Placement Characterization** ([Hakimi1965],
[FotakisPaghSandersSpirakis2005], [DietzfelbingerWeidling2007]): load-`≤ b` placement, key-side
Hall expansion, and bucket-side Hakimi density are pairwise equivalent for all `b : ℕ`. -/
theorem isCapacitatedPlaceable_tfae (b : ℕ) (choices : K → Finset V) :
    (IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices) ∧
    (SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices) :=
  ⟨isCapacitatedPlaceable_iff_satisfiesKeyHall b choices,
   satisfiesKeyHall_iff_satisfiesBucketDensity b choices⟩

end Capacitated

/-! ### 2. `(2, 1)`-Cuckoo Multigraph Connected Components and Pseudoforests -/

/-- Standard `2`-choice `1`-slot cuckoo placeability under endpoint maps `h₀ h₁ : K → V` (allowing
self-loops and parallel edges). -/
@[expose] def IsCuckooPlaceable {K V : Type*} (h₀ h₁ : K → V) : Prop :=
  ∃ place : K → V, (∀ x : K, place x = h₀ x ∨ place x = h₁ x) ∧ Function.Injective place

/-- Underlying loopless adjacency of the cuckoo multigraph generated by `h₀ h₁ : K → V`. -/
private def cuckooSimpleGraph {K V : Type*} (h₀ h₁ : K → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : K, (h₀ x = u ∧ h₁ x = v) ∨ (h₀ x = v ∧ h₁ x = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hx => hx.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma reach_symm {K V : Type*} (h₀ h₁ : K → V) {u v : V}
    (h : Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u v) :
    Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj v u := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head hadj.symm ih

section CuckooComponents

variable {K V : Type*} [Fintype K] [DecidableEq V]

/-- Computable one-step edge-neighborhood expansion of `S` in the cuckoo multigraph `(h₀, h₁)`. -/
@[expose] def cuckooStep (h₀ h₁ : K → V) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.biUnion fun x : K =>
    if h₀ x ∈ S ∨ h₁ x ∈ S then {h₀ x, h₁ x} else ∅

/-- Computable connected-component vertex set of `v : V` in `cuckooSimpleGraph h₀ h₁`. -/
@[expose] def cuckooComponent [Fintype V] (h₀ h₁ : K → V) (v : V) : Finset V :=
  (cuckooStep h₀ h₁)^[Fintype.card V] {v}

/-- Number of cuckoo edges (keys in `K`, counted with multiplicity including self-loops and
parallel edges) completely contained inside `U : Finset V`. -/
@[expose] def inducedEdgeCount (h₀ h₁ : K → V) (U : Finset V) : ℕ :=
  (Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U).card

/-- A cuckoo multigraph `(h₀, h₁)` is a pseudoforest when every connected component spans at most
as many edges (with multiplicity) as vertices. -/
@[expose] def IsCuckooPseudoforest [Fintype V] (h₀ h₁ : K → V) : Prop :=
  ∀ v : V, inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) ≤ (cuckooComponent h₀ h₁ v).card

/-- Four-way equivalence characterizing `(2, 1)`-cuckoo placeability of `(h₀, h₁)` via key-side
Hall expansion, bucket-side edge density, and the component pseudoforest condition. -/
structure CuckooPlaceableEquiv [Fintype V] (h₀ h₁ : K → V) : Prop where
  /-- Placeability is equivalent to key-side Hall expansion. -/
  iff_keyHall :
    IsCuckooPlaceable h₀ h₁ ↔ ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card
  /-- Placeability is equivalent to bucket-side induced-edge density. -/
  iff_bucketDensity :
    IsCuckooPlaceable h₀ h₁ ↔ ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card
  /-- Placeability is equivalent to every connected component being a pseudoforest. -/
  iff_pseudoforest :
    IsCuckooPlaceable h₀ h₁ ↔ IsCuckooPseudoforest h₀ h₁

section StepLemmas

variable (h₀ h₁ : K → V)

private lemma subset_cuckooStep (S : Finset V) : S ⊆ cuckooStep h₀ h₁ S :=
  Finset.subset_union_left

private lemma left_mem_cuckooStep {S : Finset V} {x : K} (hx : h₀ x ∈ S ∨ h₁ x ∈ S) :
    h₀ x ∈ cuckooStep h₀ h₁ S := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
  simp [hx]

private lemma right_mem_cuckooStep {S : Finset V} {x : K} (hx : h₀ x ∈ S ∨ h₁ x ∈ S) :
    h₁ x ∈ cuckooStep h₀ h₁ S := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
  simp [hx]

private lemma mem_cuckooStep_iff (S : Finset V) (w : V) :
    w ∈ cuckooStep h₀ h₁ S ↔ w ∈ S ∨ ∃ u ∈ S, (cuckooSimpleGraph h₀ h₁).Adj u w := by
  constructor
  · intro hw
    rcases Finset.mem_union.mp hw with hwS | hwU
    · exact Or.inl hwS
    · by_cases hwS : w ∈ S
      · exact Or.inl hwS
      · right
        rcases Finset.mem_biUnion.mp hwU with ⟨x, _, hwx⟩
        by_cases hx : h₀ x ∈ S ∨ h₁ x ∈ S
        · simp only [hx, ↓reduceIte] at hwx
          rcases hx with hx0 | hx1
          · refine ⟨h₀ x, hx0, fun h => hwS (h ▸ hx0), x, Or.inl ⟨rfl, ?_⟩⟩
            rcases Finset.mem_insert.mp hwx with rfl | hwx'
            · exact (hwS hx0).elim
            · exact (Finset.mem_singleton.mp hwx').symm
          · refine ⟨h₁ x, hx1, fun h => hwS (h ▸ hx1), x, Or.inr ⟨?_, rfl⟩⟩
            rcases Finset.mem_insert.mp hwx with hwx' | hwx'
            · exact hwx'.symm
            · exact (hwS ((Finset.mem_singleton.mp hwx') ▸ hx1)).elim
        · simp only [hx, ↓reduceIte] at hwx
          exact (Finset.notMem_empty w hwx).elim
  · rintro (hwS | ⟨u, huS, _, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Finset.mem_union_left _ hwS
    · exact right_mem_cuckooStep h₀ h₁ (Or.inl huS)
    · exact left_mem_cuckooStep h₀ h₁ (Or.inr huS)

private lemma cuckooStep_iter_subset (S : Finset V) {m n : ℕ} (hmn : m ≤ n) :
    (cuckooStep h₀ h₁)^[m] S ⊆ (cuckooStep h₀ h₁)^[n] S := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_cuckooStep h₀ h₁ _)

private lemma cuckooStep_iter_fixed_of_eq (S : Finset V) {k n : ℕ}
    (hfix : cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) = (cuckooStep h₀ h₁)^[k] S)
    (hkn : k ≤ n) :
    (cuckooStep h₀ h₁)^[n] S = (cuckooStep h₀ h₁)^[k] S := by
  induction hkn with
  | refl => rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply', ih, hfix]

private lemma cuckooStep_iter_card_stabilizes [Fintype V] (S : Finset V) :
    cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S) =
      (cuckooStep h₀ h₁)^[Fintype.card V] S := by
  by_contra hne
  have hstep : ∀ k ≤ Fintype.card V,
      cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) ≠ (cuckooStep h₀ h₁)^[k] S := by
    intro k hk heq
    have hEq := cuckooStep_iter_fixed_of_eq h₀ h₁ S heq hk
    exact hne (by rw [hEq, heq])
  -- Each unstabilized iterate strictly grows by at least one vertex, contradicting `|V|`.
  have hgrow : ∀ k ≤ Fintype.card V, k ≤ ((cuckooStep h₀ h₁)^[k] S).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k ≤ Fintype.card V := Nat.le_of_succ_le hk
      have hsub : (cuckooStep h₀ h₁)^[k] S ⊆ cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) :=
        subset_cuckooStep h₀ h₁ _
      have hssub : (cuckooStep h₀ h₁)^[k] S ⊂ cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (hstep k hk').symm⟩
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk') (Finset.card_lt_card hssub))
  have hsubF : (cuckooStep h₀ h₁)^[Fintype.card V] S ⊂
      cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_cuckooStep h₀ h₁ _, Ne.symm hne⟩
  have hlt : Fintype.card V < (cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S)).card :=
    Nat.lt_of_le_of_lt (hgrow (Fintype.card V) le_rfl) (Finset.card_lt_card hsubF)
  have hle : (cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

private lemma mem_cuckooStep_iter_imp_reach (S : Finset V) (n : ℕ) {w : V}
    (hw : w ∈ (cuckooStep h₀ h₁)^[n] S) :
    ∃ u ∈ S, Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u w := by
  induction n generalizing w with
  | zero => exact ⟨w, hw, .refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_cuckooStep_iff] at hw
    rcases hw with hw' | ⟨z, hz, hadj⟩
    · exact ih hw'
    · rcases ih hz with ⟨u, huS, hreach⟩
      exact ⟨u, huS, hreach.tail hadj⟩

private lemma mem_cuckooStep_iter_card_iff [Fintype V] (S : Finset V) (w : V) :
    w ∈ (cuckooStep h₀ h₁)^[Fintype.card V] S ↔
      ∃ u ∈ S, Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u w := by
  constructor
  · exact mem_cuckooStep_iter_imp_reach h₀ h₁ S (Fintype.card V)
  · rintro ⟨u, huS, hreach⟩
    induction hreach with
    | refl =>
      exact cuckooStep_iter_subset h₀ h₁ S (Nat.zero_le (Fintype.card V)) huS
    | tail _ hadj ih =>
      rw [← cuckooStep_iter_card_stabilizes h₀ h₁ S, mem_cuckooStep_iff]
      exact Or.inr ⟨_, ih, hadj⟩

private lemma mem_cuckooComponent_iff [Fintype V] (v w : V) :
    w ∈ cuckooComponent h₀ h₁ v ↔ Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj v w := by
  rw [cuckooComponent, mem_cuckooStep_iter_card_iff]
  simp

private lemma cuckooComponent_eq_of_mem [Fintype V] {u v : V}
    (h : u ∈ cuckooComponent h₀ h₁ v) :
    cuckooComponent h₀ h₁ u = cuckooComponent h₀ h₁ v := by
  have huv := (mem_cuckooComponent_iff h₀ h₁ v u).mp h
  ext w
  rw [mem_cuckooComponent_iff, mem_cuckooComponent_iff]
  exact ⟨fun huw => huv.trans huw, fun hvw => (reach_symm h₀ h₁ huv).trans hvw⟩

private lemma cuckooComponent_disjoint_of_ne [Fintype V] {u v : V}
    (hne : cuckooComponent h₀ h₁ u ≠ cuckooComponent h₀ h₁ v) :
    Disjoint (cuckooComponent h₀ h₁ u) (cuckooComponent h₀ h₁ v) := by
  refine Finset.disjoint_left.mpr fun w hwu hwv => hne ?_
  rw [← cuckooComponent_eq_of_mem h₀ h₁ hwu, cuckooComponent_eq_of_mem h₀ h₁ hwv]

private lemma cuckooComponent_edge_iff [Fintype V] (v : V) (x : K) :
    h₀ x ∈ cuckooComponent h₀ h₁ v ↔ h₁ x ∈ cuckooComponent h₀ h₁ v := by
  have hfix : cuckooStep h₀ h₁ (cuckooComponent h₀ h₁ v) = cuckooComponent h₀ h₁ v :=
    cuckooStep_iter_card_stabilizes h₀ h₁ {v}
  constructor
  · intro h0
    rw [← hfix]
    exact right_mem_cuckooStep h₀ h₁ (Or.inl h0)
  · intro h1
    rw [← hfix]
    exact left_mem_cuckooStep h₀ h₁ (Or.inr h1)

private lemma inducedEdgeCount_add_cuckooStep_card_le (S : Finset V) :
    inducedEdgeCount h₀ h₁ S + (cuckooStep h₀ h₁ S).card ≤
      inducedEdgeCount h₀ h₁ (cuckooStep h₀ h₁ S) + S.card := by
  classical
  let S' := cuckooStep h₀ h₁ S
  let E := Finset.univ.filter fun x : K => h₀ x ∈ S ∧ h₁ x ∈ S
  let E' := Finset.univ.filter fun x : K => h₀ x ∈ S' ∧ h₁ x ∈ S'
  have hSsub : S ⊆ S' := subset_cuckooStep h₀ h₁ S
  have hEsub : E ⊆ E' := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, h0, h1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hSsub h0, hSsub h1⟩
  -- Every newly discovered vertex in `S' \ S` is hit by at least one new edge in `E' \ E`.
  let pick : K → V := fun x => if h₀ x ∈ S then h₁ x else h₀ x
  have hcover : S' \ S ⊆ (E' \ E).image pick := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwS', hwS⟩
    rcases (mem_cuckooStep_iff h₀ h₁ S w).mp hwS' with hwS0 | ⟨u, huS, _, x, hx⟩
    · exact (hwS hwS0).elim
    · have hinc : h₀ x ∈ S ∨ h₁ x ∈ S := by
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl huS
        · exact Or.inr huS
      refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, left_mem_cuckooStep h₀ h₁ hinc, right_mem_cuckooStep h₀ h₁ hinc⟩
      · intro hxE
        rcases Finset.mem_filter.mp hxE with ⟨_, h0, h1⟩
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwS h1
        · exact hwS h0
      · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [pick, huS]
        · simp [pick, hwS]
  change E.card + S'.card ≤ E'.card + S.card
  finset_card

private lemma inducedEdgeCount_add_iter_card_le (S : Finset V) (n : ℕ) :
    inducedEdgeCount h₀ h₁ S + ((cuckooStep h₀ h₁)^[n] S).card ≤
      inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[n] S) + S.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := inducedEdgeCount_add_cuckooStep_card_le h₀ h₁ ((cuckooStep h₀ h₁)^[n] S)
    omega

/-- Every connected component `C` satisfies `|C| ≤ |E[C]| + 1`, so each component of a cuckoo
pseudoforest is either a tree (`|E[C]| + 1 = |C|`) or unicyclic (`|E[C]| = |C|`). -/
theorem card_cuckooComponent_le_inducedEdgeCount_add_one [Fintype V] (v : V) :
    (cuckooComponent h₀ h₁ v).card ≤
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 := by
  have h := inducedEdgeCount_add_iter_card_le h₀ h₁ {v} (Fintype.card V)
  rw [Finset.card_singleton] at h
  change inducedEdgeCount h₀ h₁ {v} + (cuckooComponent h₀ h₁ v).card ≤
    inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 at h
  omega

private lemma cuckooStep_iter_card_eq_biUnion_components [Fintype V] (U : Finset V) :
    (cuckooStep h₀ h₁)^[Fintype.card V] U = (U.image (cuckooComponent h₀ h₁)).biUnion id := by
  ext w
  rw [mem_cuckooStep_iter_card_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, huU, hreach⟩
    exact ⟨cuckooComponent h₀ h₁ u, Finset.mem_image_of_mem _ huU,
      (mem_cuckooComponent_iff h₀ h₁ u w).mpr hreach⟩
  · rintro ⟨C, hC, hwC⟩
    rcases Finset.mem_image.mp hC with ⟨u, huU, rfl⟩
    exact ⟨u, huU, (mem_cuckooComponent_iff h₀ h₁ u w).mp hwC⟩

private lemma card_and_edgeCount_closure [Fintype V] (U : Finset V) :
    ((cuckooStep h₀ h₁)^[Fintype.card V] U).card =
      ∑ C ∈ U.image (cuckooComponent h₀ h₁), C.card ∧
    inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) =
      ∑ C ∈ U.image (cuckooComponent h₀ h₁), inducedEdgeCount h₀ h₁ C := by
  classical
  let comps := U.image (cuckooComponent h₀ h₁)
  have hdisj : (comps : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
    exact cuckooComponent_disjoint_of_ne h₀ h₁ hne
  have hVcard : ((cuckooStep h₀ h₁)^[Fintype.card V] U).card = ∑ C ∈ comps, C.card := by
    rw [cuckooStep_iter_card_eq_biUnion_components, Finset.card_biUnion hdisj]
    rfl
  -- Induced edges of the component closure partition across the disjoint components.
  let E : Finset V → Finset K := fun A => Finset.univ.filter fun x : K => h₀ x ∈ A ∧ h₁ x ∈ A
  have hEeq : E ((cuckooStep h₀ h₁)^[Fintype.card V] U) = comps.biUnion E := by
    ext x
    rw [cuckooStep_iter_card_eq_biUnion_components, Finset.mem_biUnion]
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨C, hC, h0C⟩, _⟩
      rcases Finset.mem_image.mp hC with ⟨u, huU, rfl⟩
      exact ⟨cuckooComponent h₀ h₁ u, Finset.mem_image_of_mem _ huU, h0C,
        (cuckooComponent_edge_iff h₀ h₁ u x).mp h0C⟩
    · rintro ⟨C, hC, h0C, h1C⟩
      exact ⟨⟨C, hC, h0C⟩, ⟨C, hC, h1C⟩⟩
  have hEdisj : (comps : Set (Finset V)).PairwiseDisjoint E := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rcases Finset.mem_filter.mp hx₁ with ⟨_, h0₁, _⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, h0₂, _⟩
    exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) h0₁ h0₂
  have hEcard : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) =
      ∑ C ∈ comps, inducedEdgeCount h₀ h₁ C := by
    change (E ((cuckooStep h₀ h₁)^[Fintype.card V] U)).card = ∑ C ∈ comps, (E C).card
    rw [hEeq, Finset.card_biUnion hEdisj]
  exact ⟨hVcard, hEcard⟩

private lemma isCuckooPlaceable_iff_capacitated_one :
    IsCuckooPlaceable h₀ h₁ ↔ IsCapacitatedPlaceable 1 (fun x => ({h₀ x, h₁ x} : Finset V)) := by
  constructor
  · rintro ⟨place, hmem, hinj⟩
    refine ⟨place, fun x => by simpa using hmem x, fun v => ?_⟩
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    exact hinj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · rintro ⟨place, hmem, hcard⟩
    refine ⟨place, fun x => by simpa using hmem x, fun x y hxy => ?_⟩
    exact Finset.card_le_one.mp (hcard (place x))
      x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
      y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm⟩)

private lemma forall_inducedEdgeCount_le_card_iff_pseudoforest [Fintype V] :
    (∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card) ↔ IsCuckooPseudoforest h₀ h₁ := by
  constructor
  · intro hU v
    exact hU (cuckooComponent h₀ h₁ v)
  · intro hp U
    have hmono := inducedEdgeCount_add_iter_card_le h₀ h₁ U (Fintype.card V)
    rcases card_and_edgeCount_closure h₀ h₁ U with ⟨hVcard, hEcard⟩
    have hsum : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) ≤
        ((cuckooStep h₀ h₁)^[Fintype.card V] U).card := by
      rw [hVcard, hEcard]
      refine Finset.sum_le_sum fun C hC => ?_
      rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
      exact hp u
    omega

/-- **Exact 4-Way Cuckoo Multigraph Pseudoforest Theorem:** `IsCuckooPlaceable h₀ h₁` holds iff
key-side Hall holds iff every `U` has `|E[U]| ≤ |U|` iff `(h₀, h₁)` is a pseudoforest. -/
theorem isCuckooPlaceable_iff_pseudoforest [Fintype V] :
    CuckooPlaceableEquiv h₀ h₁ := by
  classical
  let choices : K → Finset V := fun x => {h₀ x, h₁ x}
  have hcap := isCuckooPlaceable_iff_capacitated_one h₀ h₁
  have htfae := isCapacitatedPlaceable_tfae 1 choices
  have hkey : SatisfiesKeyHall 1 choices ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card := by
    refine forall_congr' fun T => ?_
    have hbi : T.biUnion choices = T.image h₀ ∪ T.image h₁ := by
      ext v
      simp only [choices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl | rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, hx, Or.inl rfl⟩
        · exact ⟨x, hx, Or.inr rfl⟩
    rw [hbi, Nat.one_mul]
  have hdens : SatisfiesBucketDensity 1 choices ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card := by
    refine forall_congr' fun U => ?_
    have hflt : (Finset.univ.filter fun x : K => choices x ⊆ U) =
        Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U := by
      ext x
      simp [choices, Finset.insert_subset_iff]
    rw [inducedEdgeCount, hflt, Nat.one_mul]
  have h1 : IsCuckooPlaceable h₀ h₁ ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card :=
    hcap.trans (htfae.1.trans hkey)
  have h2 : IsCuckooPlaceable h₀ h₁ ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    hcap.trans (htfae.1.trans (htfae.2.trans hdens))
  exact ⟨h1, h2, h2.trans (forall_inducedEdgeCount_le_card_iff_pseudoforest h₀ h₁)⟩

end StepLemmas

/-- **Exact Dynamic Cuckoo Insertion Dichotomy:** inserting one fresh key with endpoints `(u, v)`
into a placeable cuckoo multigraph preserves placeability iff at least one of the components of `u`
and `v` is strictly unsaturated (`|E[C]| < |C|`). -/
theorem isCuckooPlaceable_insert_iff [Fintype V]
    {h₀ h₁ : K → V} (hplace : IsCuckooPlaceable h₀ h₁) (u v : V) :
    IsCuckooPlaceable (fun o : Option K => o.elim u h₀) (fun o : Option K => o.elim v h₁) ↔
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ u) < (cuckooComponent h₀ h₁ u).card ∨
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) < (cuckooComponent h₀ h₁ v).card := by
  classical
  let h₀' : Option K → V := fun o => o.elim u h₀
  let h₁' : Option K → V := fun o => o.elim v h₁
  have hdens : ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    (isCuckooPlaceable_iff_pseudoforest h₀ h₁).iff_bucketDensity.mp hplace
  have hedge_ins : ∀ U : Finset V,
      inducedEdgeCount h₀' h₁' U =
        inducedEdgeCount h₀ h₁ U + if u ∈ U ∧ v ∈ U then 1 else 0 := by
    intro U
    simp only [inducedEdgeCount, Finset.card_filter, Fintype.sum_option, h₀', h₁',
      Option.elim_none, Option.elim_some]
    exact Nat.add_comm _ _
  rw [(isCuckooPlaceable_iff_pseudoforest h₀' h₁').iff_bucketDensity]
  constructor
  · -- Forward: test density on the component closure of `{u, v}` to find an unsaturated component.
    intro hU
    let W := (cuckooStep h₀ h₁)^[Fintype.card V] ({u, v} : Finset V)
    have hsub : ({u, v} : Finset V) ⊆ W := cuckooStep_iter_subset h₀ h₁ {u, v} (Nat.zero_le _)
    have huvMem : u ∈ W ∧ v ∈ W :=
      ⟨hsub (Finset.mem_insert_self u {v}),
       hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    have hW := hU W
    rw [hedge_ins] at hW
    simp only [huvMem, and_self, ↓reduceIte] at hW
    rcases card_and_edgeCount_closure h₀ h₁ {u, v} with ⟨hVcard, hEcard⟩
    have hlt_sum :
        ∑ C ∈ ({u, v} : Finset V).image (cuckooComponent h₀ h₁), inducedEdgeCount h₀ h₁ C <
          ∑ C ∈ ({u, v} : Finset V).image (cuckooComponent h₀ h₁), C.card := by
      rw [← hVcard, ← hEcard]
      exact Nat.lt_of_succ_le hW
    obtain ⟨C, hC, hClt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    rcases Finset.mem_image.mp hC with ⟨w, hw, rfl⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Or.inl hClt
    · rw [Finset.mem_singleton.mp hw] at hClt
      exact Or.inr hClt
  · -- Backward: any `U` containing both `u` and `v` inherits strict slack from its closure.
    intro hlt U
    rw [hedge_ins]
    by_cases huv : u ∈ U ∧ v ∈ U
    · simp only [huv, and_self, ↓reduceIte]
      have hmono := inducedEdgeCount_add_iter_card_le h₀ h₁ U (Fintype.card V)
      rcases card_and_edgeCount_closure h₀ h₁ U with ⟨hVcard, hEcard⟩
      have hstrict : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) <
          ((cuckooStep h₀ h₁)^[Fintype.card V] U).card := by
        rw [hVcard, hEcard]
        rcases hlt with hltu | hltv
        · exact Finset.sum_lt_sum (fun C _ => hdens C)
            ⟨cuckooComponent h₀ h₁ u, Finset.mem_image_of_mem _ huv.1, hltu⟩
        · exact Finset.sum_lt_sum (fun C _ => hdens C)
            ⟨cuckooComponent h₀ h₁ v, Finset.mem_image_of_mem _ huv.2, hltv⟩
      omega
    · simp only [huv, ↓reduceIte, Nat.add_zero]
      exact hdens U

end CuckooComponents

/-- **Bipartite Two-Table Specialization** ([PaghRodler2004]): two-table cuckoo placement holds iff
`∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card`. -/
theorem twoTableCuckoo_iff_card_le_add {K : Type*}
    {m₀ m₁ : ℕ} (h₀ : K → Fin m₀) (h₁ : K → Fin m₁) :
    IsCuckooPlaceable (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
        (fun x : K => Sum.inr (h₁ x)) ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card := by
  by_cases hfin : Finite K
  · -- Finite key universe: reduce directly to key-side Hall on the disjoint sum `Fin m₀ ⊕ Fin m₁`.
    have : Fintype K := Fintype.ofFinite K
    rw [(isCuckooPlaceable_iff_pseudoforest
      (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
      (fun x : K => Sum.inr (h₁ x))).iff_keyHall]
    refine forall_congr' fun T => ?_
    have hdisj : Disjoint
        (T.image fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
        (T.image fun x : K => Sum.inr (h₁ x)) := by
      refine Finset.disjoint_left.mpr fun z hz0 hz1 => ?_
      rcases Finset.mem_image.mp hz0 with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hz1 with ⟨y, _, hy⟩
      exact Sum.inl_ne_inr hy.symm
    have hcard_comp : ∀ {α : Type} [DecidableEq α] (f : K → α) (g : α → Fin m₀ ⊕ Fin m₁),
        Function.Injective g →
        (T.image fun x : K => g (f x)).card = (T.image f).card := by
      intro α _ f g hg
      have hcomp : (T.image fun x : K => g (f x)) = (T.image f).image g := by
        rw [Finset.image_image]
        rfl
      rw [hcomp, Finset.card_image_of_injective _ hg]
    rw [Finset.card_union_of_disjoint hdisj,
      hcard_comp h₀ Sum.inl Sum.inl_injective,
      hcard_comp h₁ Sum.inr Sum.inr_injective]
  · -- Infinite key universe: both sides fail (by injectivity vs a subset of size `m₀ + m₁ + 1`).
    constructor
    · rintro ⟨place, _, hinj⟩
      exact (hfin (Finite.of_injective place hinj)).elim
    · intro hhall
      have : Infinite K := not_finite_iff_infinite.mp hfin
      let T : Finset K := (Finset.range (m₀ + m₁ + 1)).map (Infinite.natEmbedding K)
      have hTcard : T.card = m₀ + m₁ + 1 := by
        rw [Finset.card_map, Finset.card_range]
      have h0 : (T.image h₀).card ≤ m₀ := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (T.image h₀)
      have h1 : (T.image h₁).card ≤ m₁ := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (T.image h₁)
      have hTle := hhall T
      omega

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
