/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Cuckoo Pseudoforest Characterizations, Simple Tabulation Dichotomy, and `3`-Wise Linear Probing

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` characterizations in dictionary hashing,
complementing `CuckooHashing` ([PaghRodler2004]), `DoubleTabulation` ([Thorup2013]), and
`LinearProbing.FiveWise` ([PaghPaghRuzic2009]):

1. **Exact `(d, b)`-Cuckoo Hypergraph and `(2, 1)`-Cuckoo Pseudoforest Equivalences**
   ([Hakimi1965], [FotakisPaghSandersSpirakis2005], [DietzfelbingerWeidling2007]): 3-way
   Hall–Hakimi characterization, computable `cuckooComponent` pseudoforest `iff` (self-loops and
   parallel edges included), dynamic single-key insertion dichotomy, and two-table specialization.
2. **Simple Tabulation Exact `3`-Wise Independence and `4`-Tuple Dichotomy**
   ([PatrascuThorup2012]): downward-closed exact `k`-wise independence for `k ≤ 3` and `1 ≤ c` over
   every finite `AddCommGroup`, exact `IsEvenQuad` 4-tuple dichotomy over elementary abelian
   `2`-groups, and general `4`-wise classification `1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)` over
   every nontrivial finite `AddCommGroup`.
3. **Linear Probing Failure under Exact `3`-Wise Independence** (cf. [PatrascuThorup2010]):
   insertion-order invariance, cyclic overflow pigeonhole, and exact `1 + (b - 3) / 256` average
   probe lower bound (`Ω(log₂ m)`) for Boolean affine hashing at constant load `3 / 4`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCapacitatedPlaceable`,
  `SatisfiesKeyHall`, `SatisfiesBucketDensity`: `(d, b)`-cuckoo placement, key-side Hall expansion,
  and bucket-side Hakimi density predicates.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCuckooPlaceable`,
  `cuckooStep`, `cuckooComponent`, `inducedEdgeCount`,
  `IsCuckooPseudoforest`: `(2, 1)`-cuckoo multigraph placement and computable connected-component
  pseudoforest predicate.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTabEvalGroup`,
  `IsExactKWiseSimpleTab`, `IsEvenQuad`: additive-group simple tabulation, zero-`Real` exact
  `k`-wise uniformity, and `4`-tuple XOR-rectangle predicate.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.cyclicSlot`, `skipOccupiedAux`,
  `linearProbeInsertSlot`, `linearProbeOccupiedList`, `linearProbingProbes`: open-addressed linear
  probing occupancy and unsuccessful probe count.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.AffineSeed`, `boolDot`, `ofBits`,
  `affineBitHash`, `threeQuarterKeyList`, `zeroKey`: Boolean affine hash family and explicit
  `3 / 4`-load key set.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCapacitatedPlaceable_tfae`: exact 3-way
  Hall–Hakimi equivalence for capacitated `(d, b)`-cuckoo hashing.
* `card_cuckooComponent_le_inducedEdgeCount_add_one`, `isCuckooPlaceable_iff_pseudoforest`,
  `isCuckooPlaceable_insert_iff`, `twoTableCuckoo_iff_card_le_add`: exact 4-way `(2, 1)`-cuckoo
  pseudoforest characterization, dynamic insertion dichotomy, and two-table specialization
  ([PaghRodler2004]).
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactKWiseSimpleTab_of_le_three`,
  `simpleTab_fourTuple_dichotomy`, `isExactFourWiseSimpleTab_iff`: exact `3`-wise independence,
  `4`-tuple `IsEvenQuad` dichotomy, and `4`-wise classification for simple tabulation.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeOccupiedList_perm`,
  `mem_linearProbeOccupiedList_of_overflow`, `threeQuarterKeyList_spec`,
  `affineBitHash_threeWise`, `affineBitHash_linearProbing_omega_log`: Knuth insertion-order
  invariance, cyclic overflow pigeonhole, exact `3`-wise independence of Boolean affine hashing,
  and `1 + (b - 3) / 256` average linear-probing probe lower bound.

## References

* [Hakimi1965]
* [PaghRodler2004]
* [FotakisPaghSandersSpirakis2005]
* [DietzfelbingerWeidling2007]
* [PaghPaghRuzic2009]
* [PatrascuThorup2010]
* [PatrascuThorup2012]
* [Thorup2013]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-! ### 1. Capacitated `(d, b)`-Cuckoo Hypergraph and Pseudoforest Equivalences -/

/-- Valid load-`≤ b` placement assigning each key `x : K` to one of `choices x` so every bucket
`v : V` receives at most `b` keys. -/
@[expose] def IsCapacitatedPlaceable {K V : Type*} [Fintype K] [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) : Prop :=
  ∃ place : K → V,
    (∀ x : K, place x ∈ choices x) ∧
    ∀ v : V, (Finset.univ.filter fun x : K => place x = v).card ≤ b

/-- Key-side Hall expansion for capacity `b`: every key subset `T` satisfies
`T.card ≤ b * (T.biUnion choices).card`. -/
@[expose] def SatisfiesKeyHall {K V : Type*} [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ T : Finset K, T.card ≤ b * (T.biUnion choices).card

/-- Bucket-side Hakimi density for capacity `b`: every bucket subset `U` wholly contains the choice
set of at most `b * U.card` keys. -/
@[expose] def SatisfiesBucketDensity {K V : Type*} [Fintype K] [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ U : Finset V, (Finset.univ.filter fun x : K => choices x ⊆ U).card ≤ b * U.card

/-- **Exact 3-Way `(d, b)`-Cuckoo Hypergraph Placement Characterization** ([Hakimi1965],
[FotakisPaghSandersSpirakis2005], [DietzfelbingerWeidling2007]): load-`≤ b` placement, key-side
Hall expansion, and bucket-side Hakimi density are pairwise equivalent for all `b : ℕ`. -/
theorem isCapacitatedPlaceable_tfae {K V : Type*} [Fintype K] [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) :
    (IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices) ∧
    (SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices) := by
  classical
  have h1 : IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices := by
    let slots : K → Finset (V × Fin b) := fun x => choices x ×ˢ (Finset.univ : Finset (Fin b))
    have hbiUnion : ∀ T : Finset K,
        T.biUnion slots = T.biUnion choices ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro T
      ext ⟨v, j⟩
      simp only [slots, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true]
    have hhall : SatisfiesKeyHall b choices ↔
        ∃ f : K → V × Fin b, Function.Injective f ∧ ∀ x, f x ∈ slots x := by
      rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' slots]
      refine forall_congr' fun T => ?_
      rw [hbiUnion T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    rw [hhall]
    constructor
    · rintro ⟨place, hmem, hcap⟩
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
        simp only [slots, Finset.mem_product, Finset.mem_univ, and_true]
        exact hmem x
    · rintro ⟨f, hinj, hmem⟩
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
        _ = b := by simp only [Finset.card_univ, Fintype.card_fin]
  have h2 : SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices := by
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
  exact ⟨h1, h2⟩

/-- Standard `2`-choice `1`-slot cuckoo placeability under endpoint maps `h₀ h₁ : K → V` (allowing
self-loops and parallel edges). -/
@[expose] def IsCuckooPlaceable {K V : Type*} (h₀ h₁ : K → V) : Prop :=
  ∃ place : K → V, (∀ x : K, place x = h₀ x ∨ place x = h₁ x) ∧ Function.Injective place

/-- Underlying loopless adjacency of the cuckoo multigraph generated by `h₀ h₁ : K → V`. -/
private def cuckooSimpleGraph {K V : Type*} (h₀ h₁ : K → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : K, (h₀ x = u ∧ h₁ x = v) ∨ (h₀ x = v ∧ h₁ x = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hx => hx.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Computable one-step edge-neighborhood expansion of `S` in the cuckoo multigraph `(h₀, h₁)`. -/
@[expose] def cuckooStep {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.biUnion fun x : K =>
    if h₀ x ∈ S ∨ h₁ x ∈ S then {h₀ x, h₁ x} else ∅

/-- Computable connected-component vertex set of `v : V` in `cuckooSimpleGraph h₀ h₁`. -/
@[expose] def cuckooComponent {K V : Type*} [Fintype K] [Fintype V] [DecidableEq V]
    (h₀ h₁ : K → V) (v : V) : Finset V :=
  (cuckooStep h₀ h₁)^[Fintype.card V] {v}

/-- Number of cuckoo edges (keys in `K`, counted with multiplicity including self-loops and
parallel edges) completely contained inside `U : Finset V`. -/
@[expose] def inducedEdgeCount {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (U : Finset V) : ℕ :=
  (Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U).card

/-- A cuckoo multigraph `(h₀, h₁)` is a pseudoforest when every connected component spans at most
as many edges (with multiplicity) as vertices. -/
@[expose] def IsCuckooPseudoforest {K V : Type*} [Fintype K] [Fintype V] [DecidableEq V]
    (h₀ h₁ : K → V) : Prop :=
  ∀ v : V, inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) ≤ (cuckooComponent h₀ h₁ v).card

private lemma subset_cuckooStep {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) : S ⊆ cuckooStep h₀ h₁ S :=
  Finset.subset_union_left

private lemma mem_cuckooStep_iff {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) (w : V) :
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
  · rintro (hwS | ⟨u, huS, hne, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Finset.mem_union_left _ hwS
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
      simp only [huS, true_or, ↓reduceIte]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
      simp only [huS, or_true, ↓reduceIte]
      exact Finset.mem_insert_self _ _

private lemma cuckooStep_iter_subset {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) {m n : ℕ} (hmn : m ≤ n) :
    (cuckooStep h₀ h₁)^[m] S ⊆ (cuckooStep h₀ h₁)^[n] S := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_cuckooStep h₀ h₁ _)

private lemma cuckooStep_iter_fixed_of_eq {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) {k n : ℕ}
    (hfix : cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) = (cuckooStep h₀ h₁)^[k] S)
    (hkn : k ≤ n) :
    (cuckooStep h₀ h₁)^[n] S = (cuckooStep h₀ h₁)^[k] S := by
  induction hkn with
  | refl => rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply', ih, hfix]

private lemma cuckooStep_iter_card_stabilizes {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) :
    cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S) =
      (cuckooStep h₀ h₁)^[Fintype.card V] S := by
  by_contra hne
  have hstep : ∀ k ≤ Fintype.card V,
      cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) ≠ (cuckooStep h₀ h₁)^[k] S := by
    intro k hk heq
    have hEq := cuckooStep_iter_fixed_of_eq h₀ h₁ S heq hk
    exact hne (by rw [hEq, heq])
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

private lemma mem_cuckooStep_iter_imp_reach {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) (n : ℕ) {w : V} (hw : w ∈ (cuckooStep h₀ h₁)^[n] S) :
    ∃ u ∈ S, Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u w := by
  induction n generalizing w with
  | zero => exact ⟨w, hw, .refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_cuckooStep_iff] at hw
    rcases hw with hw' | ⟨z, hz, hadj⟩
    · exact ih hw'
    · rcases ih hz with ⟨u, huS, hreach⟩
      exact ⟨u, huS, hreach.tail hadj⟩

private lemma mem_cuckooStep_iter_card_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) (w : V) :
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

private lemma mem_cuckooComponent_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v w : V) :
    w ∈ cuckooComponent h₀ h₁ v ↔ Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj v w := by
  rw [cuckooComponent, mem_cuckooStep_iter_card_iff]
  simp only [Finset.mem_singleton, exists_eq_left]

private lemma reach_symm {K V : Type*} (h₀ h₁ : K → V) {u v : V}
    (h : Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u v) :
    Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj v u := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head hadj.symm ih

private lemma cuckooComponent_eq_of_mem {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) {u v : V}
    (h : u ∈ cuckooComponent h₀ h₁ v) :
    cuckooComponent h₀ h₁ u = cuckooComponent h₀ h₁ v := by
  have huv := (mem_cuckooComponent_iff h₀ h₁ v u).mp h
  ext w
  rw [mem_cuckooComponent_iff, mem_cuckooComponent_iff]
  exact ⟨fun huw => huv.trans huw, fun hvw => (reach_symm h₀ h₁ huv).trans hvw⟩

private lemma cuckooComponent_disjoint_of_ne {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) {u v : V}
    (hne : cuckooComponent h₀ h₁ u ≠ cuckooComponent h₀ h₁ v) :
    Disjoint (cuckooComponent h₀ h₁ u) (cuckooComponent h₀ h₁ v) := by
  refine Finset.disjoint_left.mpr fun w hwu hwv => hne ?_
  rw [← cuckooComponent_eq_of_mem h₀ h₁ hwu, cuckooComponent_eq_of_mem h₀ h₁ hwv]

private lemma cuckooComponent_edge_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v : V) (x : K) :
    h₀ x ∈ cuckooComponent h₀ h₁ v ↔ h₁ x ∈ cuckooComponent h₀ h₁ v := by
  have hfix : cuckooStep h₀ h₁ (cuckooComponent h₀ h₁ v) = cuckooComponent h₀ h₁ v :=
    cuckooStep_iter_card_stabilizes h₀ h₁ {v}
  constructor
  · intro h0
    rw [← hfix]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
    simp only [h0, true_or, ↓reduceIte]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro h1
    rw [← hfix]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
    simp only [h1, or_true, ↓reduceIte]
    exact Finset.mem_insert_self _ _

private lemma inducedEdgeCount_add_cuckooStep_card_le {K V : Type*}
    [Fintype K] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) :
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
  let pick : K → V := fun x => if h₀ x ∈ S then h₁ x else h₀ x
  have hcover : S' \ S ⊆ (E' \ E).image pick := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwS', hwS⟩
    have hstep := (mem_cuckooStep_iff h₀ h₁ S w).mp hwS'
    rcases hstep with hwS0 | ⟨u, huS, hne, x, hx⟩
    · exact (hwS hwS0).elim
    · have h0S' : h₀ x ∈ S' := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [huS, true_or, ↓reduceIte]
          exact Finset.mem_insert_self _ _
        · simp only [huS, or_true, ↓reduceIte]
          exact Finset.mem_insert_self _ _
      have h1S' : h₁ x ∈ S' := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [huS, true_or, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · simp only [huS, or_true, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0S', h1S'⟩
      · intro hxE
        rcases Finset.mem_filter.mp hxE with ⟨_, h0, h1⟩
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwS h1
        · exact hwS h0
      · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [pick, huS, ↓reduceIte]
        · simp only [pick, hwS, ↓reduceIte]
  change E.card + S'.card ≤ E'.card + S.card
  finset_card

private lemma inducedEdgeCount_add_iter_card_le {K V : Type*}
    [Fintype K] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) (n : ℕ) :
    inducedEdgeCount h₀ h₁ S + ((cuckooStep h₀ h₁)^[n] S).card ≤
      inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[n] S) + S.card := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, le_refl]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := inducedEdgeCount_add_cuckooStep_card_le h₀ h₁ ((cuckooStep h₀ h₁)^[n] S)
    omega

/-- Every connected component `C` satisfies `|C| ≤ |E[C]| + 1`, so each component of a cuckoo
pseudoforest is either a tree (`|E[C]| + 1 = |C|`) or unicyclic (`|E[C]| = |C|`). -/
theorem card_cuckooComponent_le_inducedEdgeCount_add_one {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v : V) :
    (cuckooComponent h₀ h₁ v).card ≤
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 := by
  have h := inducedEdgeCount_add_iter_card_le h₀ h₁ {v} (Fintype.card V)
  rw [Finset.card_singleton] at h
  change inducedEdgeCount h₀ h₁ {v} + (cuckooComponent h₀ h₁ v).card ≤
    inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 at h
  omega

private lemma cuckooStep_iter_card_eq_biUnion_components {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (U : Finset V) :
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

private lemma card_and_edgeCount_closure {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (U : Finset V) :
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
    have h0₁ : h₀ x ∈ C₁ := (Finset.mem_filter.mp hx₁).2.1
    have h0₂ : h₀ x ∈ C₂ := (Finset.mem_filter.mp hx₂).2.1
    exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) h0₁ h0₂
  have hEcard : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) =
      ∑ C ∈ comps, inducedEdgeCount h₀ h₁ C := by
    change (E ((cuckooStep h₀ h₁)^[Fintype.card V] U)).card = ∑ C ∈ comps, (E C).card
    rw [hEeq, Finset.card_biUnion hEdisj]
  exact ⟨hVcard, hEcard⟩

/-- **Exact 4-Way Cuckoo Multigraph Pseudoforest Theorem:** `IsCuckooPlaceable h₀ h₁` holds iff
key-side Hall holds iff every `U` has `|E[U]| ≤ |U|` iff `(h₀, h₁)` is a pseudoforest. -/
theorem isCuckooPlaceable_iff_pseudoforest {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) :
    (IsCuckooPlaceable h₀ h₁ ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card) ∧
    (IsCuckooPlaceable h₀ h₁ ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card) ∧
    (IsCuckooPlaceable h₀ h₁ ↔ IsCuckooPseudoforest h₀ h₁) := by
  classical
  let choices : K → Finset V := fun x => {h₀ x, h₁ x}
  have hcap : IsCuckooPlaceable h₀ h₁ ↔ IsCapacitatedPlaceable 1 choices := by
    constructor
    · rintro ⟨place, hmem, hinj⟩
      refine ⟨place, fun x => ?_, fun v => ?_⟩
      · simp only [choices, Finset.mem_insert, Finset.mem_singleton]
        exact hmem x
      · refine Finset.card_le_one.mpr fun x hx y hy => ?_
        exact hinj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · rintro ⟨place, hmem, hcard⟩
      refine ⟨place, fun x => ?_, fun x y hxy => ?_⟩
      · have hx := hmem x
        simp only [choices, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx
      · exact Finset.card_le_one.mp (hcard (place x))
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
          y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm⟩)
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
      simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [inducedEdgeCount, hflt, Nat.one_mul]
  have h1 : IsCuckooPlaceable h₀ h₁ ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card :=
    hcap.trans (htfae.1.trans hkey)
  have h2 : IsCuckooPlaceable h₀ h₁ ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    hcap.trans (htfae.1.trans (htfae.2.trans hdens))
  have h3 : (∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card) ↔ IsCuckooPseudoforest h₀ h₁ := by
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
  exact ⟨h1, h2, h2.trans h3⟩

/-- **Exact Dynamic Cuckoo Insertion Dichotomy:** inserting one fresh key with endpoints `(u, v)`
into a placeable cuckoo multigraph preserves placeability iff at least one of the components of `u`
and `v` is strictly unsaturated (`|E[C]| < |C|`). -/
theorem isCuckooPlaceable_insert_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V]
    {h₀ h₁ : K → V} (hplace : IsCuckooPlaceable h₀ h₁) (u v : V) :
    IsCuckooPlaceable (fun o : Option K => o.elim u h₀) (fun o : Option K => o.elim v h₁) ↔
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ u) < (cuckooComponent h₀ h₁ u).card ∨
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) < (cuckooComponent h₀ h₁ v).card := by
  classical
  let h₀' : Option K → V := fun o => o.elim u h₀
  let h₁' : Option K → V := fun o => o.elim v h₁
  have hdens : ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    (isCuckooPlaceable_iff_pseudoforest h₀ h₁).2.1.mp hplace
  have hedge_ins : ∀ U : Finset V,
      inducedEdgeCount h₀' h₁' U =
        inducedEdgeCount h₀ h₁ U + if u ∈ U ∧ v ∈ U then 1 else 0 := by
    intro U
    simp only [inducedEdgeCount, Finset.card_filter, Fintype.sum_option, h₀', h₁',
      Option.elim_none, Option.elim_some]
    exact Nat.add_comm _ _
  rw [(isCuckooPlaceable_iff_pseudoforest h₀' h₁').2.1]
  constructor
  · intro hU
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
  · intro hlt U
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

/-- **Bipartite Two-Table Specialization** ([PaghRodler2004]): two-table cuckoo placement holds iff
`∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card`. -/
theorem twoTableCuckoo_iff_card_le_add {K : Type*}
    {m₀ m₁ : ℕ} (h₀ : K → Fin m₀) (h₁ : K → Fin m₁) :
    IsCuckooPlaceable (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
        (fun x : K => Sum.inr (h₁ x)) ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card := by
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    rw [(isCuckooPlaceable_iff_pseudoforest
      (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
      (fun x : K => Sum.inr (h₁ x))).1]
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
  · constructor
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

/-! ### 2. Simple Tabulation Exact `3`-Wise Independence and `4`-Tuple Dichotomy -/

/-- Simple tabulation evaluation summing character-table lookups across `Fin c` in `G`. -/
@[expose] def simpleTabEvalGroup {c : ℕ} {α G : Type*} [AddCommGroup G]
    (T : Fin c → α → G) (x : Fin c → α) : G :=
  ∑ i : Fin c, T i (x i)

/-- Exact uniform `k`-wise independence expressed via zero-`Real` fiber cardinalities across all
tuple sizes `j ≤ k` (downward-closed so small key spaces cannot satisfy `k`-wise independence
vacuously when a smaller arity fails, e.g., the constant-`0` hash at `c = 0`). -/
@[expose] def IsExactKWiseSimpleTab (k c : ℕ) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ j ≤ k, ∀ (x : Fin j → (Fin c → α)), Function.Injective x → ∀ y : Fin j → G,
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin j, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ j =
      Fintype.card (Fin c → α → G)

/-- Even-multiplicity (`XOR`-rectangle) predicate on four keys `x : Fin 4 → (Fin c → α)`. -/
@[expose] def IsEvenQuad {c : ℕ} {α : Type*} [DecidableEq α] (x : Fin 4 → (Fin c → α)) : Prop :=
  ∀ (i : Fin c) (a : α), Even (Finset.univ.filter fun r : Fin 4 => x r i = a).card

private def simpleTabHom {k c : ℕ} {α G : Type*} [AddCommGroup G]
    (x : Fin k → (Fin c → α)) : (Fin c → α → G) →+ (Fin k → G) where
  toFun T r := simpleTabEvalGroup T (x r)
  map_zero' := by
    ext r
    simp only [simpleTabEvalGroup, Pi.zero_apply, Finset.sum_const_zero]
  map_add' T₁ T₂ := by
    ext r
    simp only [simpleTabEvalGroup, Pi.add_apply, Finset.sum_add_distrib]

private lemma exists_simpleTab_of_peeling {k c : ℕ} {α G : Type*}
    [AddCommGroup G] (x : Fin k → (Fin c → α))
    (S : Finset (Fin k))
    (hpeel : ∀ R ⊆ S, R.Nonempty →
      ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀)
    (y : Fin k → G) :
    ∃ T : Fin c → α → G, ∀ r ∈ S, simpleTabEvalGroup T (x r) = y r := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hn
    exact ⟨0, fun _ hr => (Finset.notMem_empty _ hr).elim⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hr₀, i₀, huniq⟩ := hpeel S Finset.Subset.rfl hne
    have hcard : (S.erase r₀).card = n := by
      rw [Finset.card_erase_of_mem hr₀, hn, Nat.add_sub_cancel]
    obtain ⟨T', hT'⟩ := ih (S.erase r₀)
      (fun R hR => hpeel R (hR.trans (Finset.erase_subset r₀ S))) hcard
    let δ : G := y r₀ - simpleTabEvalGroup T' (x r₀)
    let T : Fin c → α → G := fun i a =>
      if i = i₀ ∧ a = x r₀ i₀ then T' i a + δ else T' i a
    refine ⟨T, fun r hr => ?_⟩
    by_cases hrr : r = r₀
    · subst hrr
      have hsum : simpleTabEvalGroup T (x r) = simpleTabEvalGroup T' (x r) + δ := by
        unfold simpleTabEvalGroup
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, T i (x r i) =
            ∑ i ∈ Finset.univ.erase i₀, T' i (x r i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp only [T, hne_i, false_and, ↓reduceIte]
        rw [hrest]
        simp only [T, and_self, ↓reduceIte]
        rw [add_right_comm]
      rw [hsum]
      simp only [δ, add_sub_cancel]
    · have hneq : x r i₀ ≠ x r₀ i₀ := huniq r hr hrr
      have hsame : simpleTabEvalGroup T (x r) = simpleTabEvalGroup T' (x r) := by
        unfold simpleTabEvalGroup
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = i₀
        · subst hi
          simp only [T, true_and, hneq, ↓reduceIte]
        · simp only [T, hi, false_and, ↓reduceIte]
      rw [hsame]
      exact hT' r (Finset.mem_erase.mpr ⟨hrr, hr⟩)

private lemma exists_unique_coord_of_card_le_three {k c : ℕ} {α : Type*}
    (hc : 1 ≤ c) {x : Fin k → (Fin c → α)} (hinj : Function.Injective x)
    {R : Finset (Fin k)} (hne : R.Nonempty) (hcard : R.card ≤ 3) :
    ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
  have h1le : 1 ≤ R.card := Finset.card_pos.mpr hne
  by_cases h1 : R.card = 1
  · obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨r₀, Finset.mem_singleton_self r₀, ⟨0, hc⟩, fun r hr hne' => ?_⟩
    exact (hne' (Finset.mem_singleton.mp hr)).elim
  · by_cases h2 : R.card = 2
    · obtain ⟨r₀, r₁, hne01, rfl⟩ := Finset.card_eq_two.mp h2
      have hne_x : x r₀ ≠ x r₁ := fun h => hne01 (hinj h)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_x
      refine ⟨r₀, Finset.mem_insert_self _ _, i₀, fun r hr hne' => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · exact (hne' rfl).elim
      · rw [Finset.mem_singleton.mp hr1]
        exact hi₀.symm
    · have h3 : R.card = 3 := by omega
      obtain ⟨r₀, r₁, r₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp h3
      have hne_x : x r₀ ≠ x r₁ := fun h => h01 (hinj h)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_x
      by_cases h20 : x r₂ i₀ = x r₀ i₀
      · refine ⟨r₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), i₀,
          fun r hr hne' => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hi₀
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact (hne' rfl).elim
          · rw [Finset.mem_singleton.mp hr'', h20]
            exact hi₀
      · refine ⟨r₀, Finset.mem_insert_self _ _, i₀, fun r hr hne' => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact (hne' rfl).elim
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact hi₀.symm
          · rw [Finset.mem_singleton.mp hr'']
            exact h20

private lemma filter_simpleTabHom_eq {k c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : Fin k → (Fin c → α)) (y : Fin k → G) :
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin k, simpleTabEvalGroup T (x r) = y r) =
    (Finset.univ.filter fun T : Fin c → α → G => simpleTabHom (G := G) x T = y) := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, simpleTabHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, funext_iff]

/-- **Exact `k`-Wise Independence of Simple Tabulation for `k ≤ 3` and `1 ≤ c`**
([PatrascuThorup2012]) over every finite additive commutative group `G` (`hc : 1 ≤ c` excludes the
empty-sum failure at `k = 1, c = 0`). -/
theorem isExactKWiseSimpleTab_of_le_three {k c : ℕ} (hk : k ≤ 3) (hc : 1 ≤ c) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsExactKWiseSimpleTab k c α G := by
  intro j hj x hinj y
  have hsurj : Function.Surjective (simpleTabHom (G := G) x) := by
    intro target
    obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ
      (fun R _ hne => exists_unique_coord_of_card_le_three hc hinj hne (by finset_card))
      target
    exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
  rw [filter_simpleTabHom_eq]
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) hsurj y

private lemma nsmul_eq_zero_of_even_of_add_self {G : Type*} [AddCommGroup G]
    (hchar2 : ∀ g : G, g + g = 0) {n : ℕ} (hn : Even n) (g : G) : n • g = 0 := by
  rcases hn with ⟨m, rfl⟩
  rw [add_nsmul, hchar2]

/-- **Exact `4`-Tuple Independence Dichotomy for Simple Tabulation** ([PatrascuThorup2012]):
over any finite elementary abelian `2`-group `G`, an injective `4`-tuple `x` has exact uniform
fiber `|Tables| / |G| ^ 4` when `¬ IsEvenQuad x`, and collapses onto `∑ r, y r = 0` with exact
fiber `|Tables| / |G| ^ 3` when `IsEvenQuad x`. -/
theorem simpleTab_fourTuple_dichotomy {c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hchar2 : ∀ g : G, g + g = 0)
    {x : Fin 4 → (Fin c → α)} (hinj : Function.Injective x) :
    (¬ IsEvenQuad x → ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 4 =
        Fintype.card (Fin c → α → G)) ∧
    (IsEvenQuad x →
      (∀ T : Fin c → α → G, ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0) ∧
      ∀ y : Fin 4 → G,
        (Finset.univ.filter fun T : Fin c → α → G =>
          ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 3 =
          if ∑ r : Fin 4, y r = 0 then Fintype.card (Fin c → α → G) else 0) := by
  have hc : 1 ≤ c := by
    by_contra h0
    exact (by decide : (0 : Fin 4) ≠ 1) (hinj (funext fun i => absurd i.isLt (by omega)))
  constructor
  · intro hnotEven y
    have hpeel : ∀ R ⊆ (Finset.univ : Finset (Fin 4)), R.Nonempty →
        ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
      intro R _ hne
      by_cases hle3 : R.card ≤ 3
      · exact exists_unique_coord_of_card_le_three hc hinj hne hle3
      · have hRuniv : R = Finset.univ := by finset_card
        subst hRuniv
        unfold IsEvenQuad at hnotEven
        push Not at hnotEven
        rcases hnotEven with ⟨i₀, a, ⟨m, hm⟩⟩
        let F := Finset.univ.filter fun r : Fin 4 => x r i₀ = a
        have hFcases : F.card = 1 ∨ (Finset.univ \ F).card = 1 := by
          change F.card = 2 * m + 1 at hm
          by_cases hF1 : F.card = 1
          · exact Or.inl hF1
          · exact Or.inr (by finset_card)
        rcases hFcases with hF1 | hFc
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hF1
          have hr₀F : r₀ ∈ F := hr₀ ▸ Finset.mem_singleton_self r₀
          have hxr₀ : x r₀ i₀ = a := (Finset.mem_filter.mp hr₀F).2
          refine ⟨r₀, Finset.mem_univ r₀, i₀, fun r _ hne' heq => hne' ?_⟩
          have hrF : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq.trans hxr₀⟩
          exact Finset.mem_singleton.mp (hr₀ ▸ hrF)
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hFc
          have hr₀c : r₀ ∈ Finset.univ \ F := hr₀ ▸ Finset.mem_singleton_self r₀
          have hr₀notF : r₀ ∉ F := (Finset.mem_sdiff.mp hr₀c).2
          refine ⟨r₀, Finset.mem_univ r₀, i₀, fun r _ hne' heq => hr₀notF ?_⟩
          have hrF : r ∈ F := by
            by_contra hrnotF
            exact hne' (Finset.mem_singleton.mp
              (hr₀ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrnotF⟩))
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ r₀, heq.symm.trans (Finset.mem_filter.mp hrF).2⟩
    have hsurj : Function.Surjective (simpleTabHom (G := G) x) := fun target => by
      obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ hpeel target
      exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
    rw [filter_simpleTabHom_eq]
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) hsurj y
  · intro heven
    have hsumZero : ∀ T : Fin c → α → G, ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0 := by
      intro T
      unfold simpleTabEvalGroup
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := fun r => x r i)]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hconst : ∑ r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i (x r i) =
          ∑ _r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i a :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hconst, Finset.sum_const]
      exact nsmul_eq_zero_of_even_of_add_self hchar2 (heven i a) (T i a)
    refine ⟨hsumZero, fun y => ?_⟩
    by_cases hsumy : ∑ r : Fin 4, y r = 0
    · rw [ite_eq_left hsumy]
      have hflt :
          (Finset.univ.filter fun T : Fin c → α → G =>
            ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) =
          (Finset.univ.filter fun T : Fin c → α → G =>
            ∀ r : Fin 3, simpleTabEvalGroup T (x r.castSucc) = y r.castSucc) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h r => h r.castSucc, fun h r => Fin.lastCases ?_ h r⟩
        have hT := hsumZero T
        rw [Fin.sum_univ_castSucc] at hT hsumy
        rw [Finset.sum_congr rfl fun i _ => h i] at hT
        exact add_left_cancel (hT.trans hsumy.symm)
      rw [hflt]
      exact isExactKWiseSimpleTab_of_le_three le_rfl hc α G 3 le_rfl
        (fun r => x r.castSucc) (hinj.comp (Fin.castSucc_injective 3)) (fun r => y r.castSucc)
    · rw [ite_eq_right hsumy]
      have hemp : (Finset.univ.filter fun T : Fin c → α → G =>
          ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T _ hT
        exact hsumy ((Finset.sum_congr rfl fun r _ => (hT r).symm).trans (hsumZero T))
      rw [hemp, Finset.card_empty, Nat.zero_mul]

/-- **Exact `4`-Wise Classification** ([PatrascuThorup2012]): for any finite additive commutative
group `G` with `2 ≤ Fintype.card G`, simple tabulation on `Fin c → α` is `4`-wise independent iff
`1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`. In particular, `c = 0` fails (`1`-wise independence fails
since the empty sum is constantly `0`). -/
theorem isExactFourWiseSimpleTab_iff {c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    IsExactKWiseSimpleTab 4 c α G ↔ 1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1) := by
  constructor
  · intro h4
    obtain ⟨g₁, g₂, hne_g⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card G)
    have hdom_pos : 0 < Fintype.card (Fin c → α → G) := by
      rw [Fintype.card_fun, Fintype.card_fun]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    have hc1 : 1 ≤ c := by
      by_contra hc0
      obtain rfl : c = 0 := by omega
      have h1 := h4 1 (by decide) (fun _ => Fin.elim0) (fun r s _ => Subsingleton.elim r s)
        (fun _ => g₁ - g₂)
      have hemp : (Finset.univ.filter fun T : Fin 0 → α → G =>
          ∀ r : Fin 1, simpleTabEvalGroup T Fin.elim0 = g₁ - g₂) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun T _ hT =>
          sub_ne_zero.mpr hne_g (by simpa [simpleTabEvalGroup] using (hT 0).symm)
      rw [hemp, Finset.card_empty, Nat.zero_mul] at h1
      omega
    refine ⟨hc1, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨hc_ne1, hα2⟩
    obtain ⟨a₀, a₁, hne_a⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    let x : Fin 4 → (Fin c → α) := fun r i =>
      match r.val with
      | 0 => a₀
      | 1 => if i.val = 0 then a₁ else a₀
      | 2 => if i.val = 1 then a₁ else a₀
      | _ => if i.val = 0 ∨ i.val = 1 then a₁ else a₀
    have hinj : Function.Injective x := fun r s hrs => by
      have h0 : x r ⟨0, by omega⟩ = x s ⟨0, by omega⟩ := congrFun hrs ⟨0, by omega⟩
      have h1 : x r ⟨1, by omega⟩ = x s ⟨1, by omega⟩ := congrFun hrs ⟨1, by omega⟩
      fin_cases r <;> fin_cases s <;> simp only [x, ↓reduceIte, or_false, or_true,
        Nat.one_ne_zero, Nat.zero_ne_one] at h0 h1 <;>
        first | rfl | exact (hne_a h0).elim | exact (hne_a h0.symm).elim |
          exact (hne_a h1).elim | exact (hne_a h1.symm).elim
    have hrect : ∀ T : Fin c → α → G,
        simpleTabEvalGroup T (x 0) + simpleTabEvalGroup T (x 3) =
          simpleTabEvalGroup T (x 1) + simpleTabEvalGroup T (x 2) := fun T => by
      simp only [simpleTabEvalGroup, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change T i a₀ + T i (if i.val = 0 ∨ i.val = 1 then a₁ else a₀) =
        T i (if i.val = 0 then a₁ else a₀) + T i (if i.val = 1 then a₁ else a₀)
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, Nat.zero_ne_one, true_or, add_comm]
      · by_cases h1 : i.val = 1
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte, or_true]
        · simp only [h0, h1, ↓reduceIte, or_self]
    let y : Fin 4 → G := fun r => if r = 0 then g₁ - g₂ else 0
    have hemp : (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun T _ hT => by
        have hr := hrect T
        rw [hT 0, hT 1, hT 2, hT 3] at hr
        simp only [y, ↓reduceIte, Fin.reduceEq, add_zero] at hr
        exact sub_ne_zero.mpr hne_g hr
    have h4y := h4 4 le_rfl x hinj y
    rw [hemp, Finset.card_empty, Nat.zero_mul] at h4y
    omega
  · rintro ⟨hc, rfl | hα1⟩ j hj x hinj y
    · have hsurj : Function.Surjective (simpleTabHom (G := G) x) := fun target => by
        obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ
          (fun R _ ⟨r₀, hr₀⟩ => ⟨r₀, hr₀, 0, fun r _ hne hEq =>
            hne (hinj (funext fun i => Subsingleton.elim i 0 ▸ hEq))⟩)
          target
        exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
      rw [filter_simpleTabHom_eq]
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) hsurj y
    · have hj1 : j ≤ 1 := by
        have hle : j ≤ Fintype.card α ^ c := by
          simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective x hinj
        exact hle.trans ((Nat.pow_le_pow_left hα1 c).trans_eq (one_pow c))
      exact isExactKWiseSimpleTab_of_le_three (by omega) hc α G j le_rfl x hinj y

/-! ### 3. Open-Addressed Linear Probing and `3`-Wise Independent `Ω(log₂ m)` Failure -/

/-- Cyclic slot offset `(start + off) mod m` in a table of size `m` (`[NeZero m]`). -/
@[expose] def cyclicSlot (m : ℕ) [NeZero m] (start : Fin m) (off : ℕ) : Fin m :=
  ⟨(start.val + off) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

/-- Bounded forward scan counting consecutive occupied slots starting at `start`. -/
@[expose] def skipOccupiedAux (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if cyclicSlot m start acc ∈ occ then skipOccupiedAux m occ start fuel (acc + 1) else acc

/-- Insert one raw hash slot `h : Fin m` into `occ` at the first unoccupied cyclic slot. -/
@[expose] def linearProbeInsertSlot (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (h : Fin m) : Finset (Fin m) :=
  insert (cyclicSlot m h (skipOccupiedAux m occ h m 0)) occ

/-- Sequentially insert a list of raw hash values into an empty table of size `m`. -/
@[expose] def linearProbeOccupiedList (m : ℕ) [NeZero m] (hs : List (Fin m)) : Finset (Fin m) :=
  hs.foldl (linearProbeInsertSlot m) ∅

private lemma cyclicSlot_add (m : ℕ) [NeZero m] (start : Fin m) (a b : ℕ) :
    cyclicSlot m start (a + b) = cyclicSlot m (cyclicSlot m start a) b := by
  ext
  simp only [cyclicSlot, Nat.mod_add_mod, Nat.add_assoc]

private lemma cyclicSlot_add_right_mod (m : ℕ) [NeZero m] (start : Fin m) (a : ℕ) :
    cyclicSlot m start (a + m) = cyclicSlot m start a := by
  ext
  simp only [cyclicSlot, ← Nat.add_assoc, Nat.add_mod_right]

private lemma cyclicSlot_surj (m : ℕ) [NeZero m] (start s : Fin m) :
    ∃ j < m, cyclicSlot m start j = s := by
  have hs := start.isLt
  have hss := s.isLt
  by_cases h : start.val ≤ s.val
  · refine ⟨s.val - start.val, by omega, ?_⟩
    ext
    simp only [cyclicSlot]
    have hsum : start.val + (s.val - start.val) = s.val := by omega
    rw [hsum, Nat.mod_eq_of_lt s.isLt]
  · refine ⟨m + s.val - start.val, by omega, ?_⟩
    ext
    simp only [cyclicSlot]
    have hsum : start.val + (m + s.val - start.val) = s.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

private lemma skipOccupiedAux_spec (m : ℕ) [NeZero m] (occ : Finset (Fin m)) (start : Fin m)
    (fuel acc : ℕ) :
    let k := skipOccupiedAux m occ start fuel acc
    acc ≤ k ∧ k ≤ acc + fuel ∧
    (∀ j, acc ≤ j → j < k → cyclicSlot m start j ∈ occ) ∧
    (k < acc + fuel → cyclicSlot m start k ∉ occ) := by
  induction fuel generalizing acc with
  | zero =>
    refine ⟨le_rfl, Nat.le_add_right acc 0, fun j hj1 hj2 => ?_, fun h => ?_⟩
    · change j < acc at hj2; omega
    · change acc < acc + 0 at h; omega
  | succ fuel ih =>
    by_cases hmem : cyclicSlot m start acc ∈ occ
    · have hrec : skipOccupiedAux m occ start (fuel + 1) acc =
          skipOccupiedAux m occ start fuel (acc + 1) := by
        simp only [skipOccupiedAux, hmem, ↓reduceIte]
      rcases ih (acc + 1) with ⟨h1, h2, h3, h4⟩
      rw [hrec]
      refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, fun hlt => h4 (by omega)⟩
      by_cases hja : j = acc
      · exact hja ▸ hmem
      · exact h3 j (by omega) hj2
    · have hrec : skipOccupiedAux m occ start (fuel + 1) acc = acc := by
        simp only [skipOccupiedAux, hmem, ↓reduceIte]
      rw [hrec]
      exact ⟨le_rfl, by omega, fun j hj1 hj2 => by omega, fun _ => hmem⟩

private lemma skipOccupiedAux_eq_of_first_free (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) {d : ℕ} (hd : d < m) (hfree : cyclicSlot m start d ∉ occ)
    (hprev : ∀ j < d, cyclicSlot m start j ∈ occ) :
    skipOccupiedAux m occ start m 0 = d := by
  rcases skipOccupiedAux_spec m occ start m 0 with ⟨_, hle, hocc, hnot⟩
  by_contra hne
  by_cases hlt : skipOccupiedAux m occ start m 0 < d
  · exact hnot (by omega) (hprev _ hlt)
  · exact hfree (hocc d (Nat.zero_le d) (by omega))

private lemma skipOccupiedAux_lt_of_card_lt (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) (hcard : occ.card < m) :
    let d := skipOccupiedAux m occ start m 0
    d < m ∧ cyclicSlot m start d ∉ occ ∧ ∀ j < d, cyclicSlot m start j ∈ occ := by
  have hex : ∃ s : Fin m, s ∉ occ := by
    by_contra hall
    push Not at hall
    have huniv : occ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨s, hs⟩ := hex
  obtain ⟨j₀, hj₀, rfl⟩ := cyclicSlot_surj m start s
  rcases skipOccupiedAux_spec m occ start m 0 with ⟨_, hle, hocc, hnot⟩
  have hlt : skipOccupiedAux m occ start m 0 < m := by
    by_contra hge
    have heq : skipOccupiedAux m occ start m 0 = m := by omega
    exact hs (hocc j₀ (Nat.zero_le j₀) (by omega))
  exact ⟨hlt, hnot (by omega), fun j hj => hocc j (Nat.zero_le j) hj⟩

private lemma le_skipOccupiedAux_of_forall_mem (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) {t : ℕ} (ht : t ≤ m) (hmem : ∀ j < t, cyclicSlot m start j ∈ occ) :
    t ≤ skipOccupiedAux m occ start m 0 := by
  rcases skipOccupiedAux_spec m occ start m 0 with ⟨_, hle, _, hnot⟩
  by_contra hlt
  have hltm : skipOccupiedAux m occ start m 0 < m := by omega
  exact hnot (by omega) (hmem _ (by omega))

private lemma linearProbeInsertSlot_comm (m : ℕ) [NeZero m] (occ : Finset (Fin m)) (a b : Fin m) :
    linearProbeInsertSlot m (linearProbeInsertSlot m occ a) b =
      linearProbeInsertSlot m (linearProbeInsertSlot m occ b) a := by
  by_cases hcard : occ.card + 2 ≤ m
  · have hcard1 : occ.card < m := by omega
    rcases skipOccupiedAux_lt_of_card_lt m occ a hcard1 with ⟨da_lt, ha_free, ha_prev⟩
    rcases skipOccupiedAux_lt_of_card_lt m occ b hcard1 with ⟨db_lt, hb_free, hb_prev⟩
    set da := skipOccupiedAux m occ a m 0
    set db := skipOccupiedAux m occ b m 0
    set sa := cyclicSlot m a da
    set sb := cyclicSlot m b db
    by_cases hs : sa = sb
    · have hocc1_card : (insert sa occ).card < m := by
        rw [Finset.card_insert_of_notMem ha_free]
        omega
      rcases skipOccupiedAux_lt_of_card_lt m (insert sa occ) sa hocc1_card with
        ⟨ds_lt, hs_free, hs_prev⟩
      set ds := skipOccupiedAux m (insert sa occ) sa m 0
      have hstep_from : ∀ (x : Fin m) (dx : ℕ), dx < m → cyclicSlot m x dx = sa →
          (∀ j < dx, cyclicSlot m x j ∈ occ) →
          cyclicSlot m x (skipOccupiedAux m (insert sa occ) x m 0) = cyclicSlot m sa ds := by
        intro x dx hdx hxeq hxprev
        have hsum_lt : dx + ds < m := by
          by_contra hge
          have hr_lt : dx + ds - m < dx := by omega
          have heq_r : cyclicSlot m sa ds = cyclicSlot m x (dx + ds - m) := by
            rw [← hxeq, ← cyclicSlot_add]
            have hadd : dx + ds = (dx + ds - m) + m := by omega
            conv_lhs => rw [hadd, cyclicSlot_add_right_mod]
          exact hs_free (heq_r.symm ▸ Finset.mem_insert_of_mem (hxprev _ hr_lt))
        have hskip : skipOccupiedAux m (insert sa occ) x m 0 = dx + ds := by
          refine skipOccupiedAux_eq_of_first_free m (insert sa occ) x hsum_lt ?_ ?_
          · rw [cyclicSlot_add, hxeq]
            exact hs_free
          · intro j hj
            by_cases hjx : j < dx
            · exact Finset.mem_insert_of_mem (hxprev j hjx)
            · have hj' : j = dx + (j - dx) := by omega
              rw [hj', cyclicSlot_add, hxeq]
              exact hs_prev (j - dx) (by omega)
        rw [hskip, cyclicSlot_add, hxeq]
      have hba := hstep_from b db db_lt hs.symm hb_prev
      have hab := hstep_from a da da_lt rfl ha_prev
      unfold linearProbeInsertSlot
      change insert (cyclicSlot m b (skipOccupiedAux m (insert sa occ) b m 0)) (insert sa occ) =
        insert (cyclicSlot m a (skipOccupiedAux m (insert sb occ) a m 0)) (insert sb occ)
      rw [← hs, hba, hab]
    · have hb_skip : skipOccupiedAux m (insert sa occ) b m 0 = db := by
        refine skipOccupiedAux_eq_of_first_free m (insert sa occ) b db_lt ?_ ?_
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hEq | hocc'
          · exact hs hEq.symm
          · exact hb_free hocc'
        · intro j hj
          exact Finset.mem_insert_of_mem (hb_prev j hj)
      have ha_skip : skipOccupiedAux m (insert sb occ) a m 0 = da := by
        refine skipOccupiedAux_eq_of_first_free m (insert sb occ) a da_lt ?_ ?_
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hEq | hocc'
          · exact hs hEq
          · exact ha_free hocc'
        · intro j hj
          exact Finset.mem_insert_of_mem (ha_prev j hj)
      unfold linearProbeInsertSlot
      change insert (cyclicSlot m b (skipOccupiedAux m (insert sa occ) b m 0)) (insert sa occ) =
        insert (cyclicSlot m a (skipOccupiedAux m (insert sb occ) a m 0)) (insert sb occ)
      rw [hb_skip, ha_skip]
      exact Finset.insert_comm sb sa occ
  · by_cases hlt : occ.card < m
    · have hstep : ∀ x : Fin m, linearProbeInsertSlot m occ x = Finset.univ := fun x => by
        have hfree := (skipOccupiedAux_lt_of_card_lt m occ x hlt).2.1
        refine Finset.eq_univ_of_card _ ?_
        rw [linearProbeInsertSlot, Finset.card_insert_of_notMem hfree, Fintype.card_fin]
        omega
      rw [hstep a, hstep b, linearProbeInsertSlot, linearProbeInsertSlot,
        Finset.insert_eq_of_mem (Finset.mem_univ _), Finset.insert_eq_of_mem (Finset.mem_univ _)]
    · have huniv : occ = Finset.univ := by finset_card
      simp only [huniv, linearProbeInsertSlot, Finset.insert_eq_of_mem (Finset.mem_univ _)]

/-- **Knuth Insertion-Order Invariance:** permuting `hs` preserves `linearProbeOccupiedList`. -/
theorem linearProbeOccupiedList_perm (m : ℕ) [NeZero m] {hs₁ hs₂ : List (Fin m)}
    (hp : hs₁.Perm hs₂) :
    linearProbeOccupiedList m hs₁ = linearProbeOccupiedList m hs₂ :=
  letI : RightCommutative (linearProbeInsertSlot m) := ⟨linearProbeInsertSlot_comm m⟩
  hp.foldl_eq ∅

private lemma subset_foldl_linearProbeInsertSlot (m : ℕ) [NeZero m]
    (hs : List (Fin m)) (occ : Finset (Fin m)) :
    occ ⊆ hs.foldl (linearProbeInsertSlot m) occ := by
  induction hs generalizing occ with
  | nil => exact Finset.Subset.rfl
  | cons h rest ih =>
    simp only [List.foldl_cons]
    exact (Finset.subset_insert _ _).trans (ih _)

private lemma card_foldl_linearProbeInsertSlot (m : ℕ) [NeZero m]
    (hs : List (Fin m)) (occ : Finset (Fin m)) :
    (hs.foldl (linearProbeInsertSlot m) occ).card = min m (occ.card + hs.length) := by
  induction hs generalizing occ with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    have hle : occ.card ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ occ
    omega
  | cons h rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hlt : occ.card < m
    · have hfree := (skipOccupiedAux_lt_of_card_lt m occ h hlt).2.1
      rw [linearProbeInsertSlot, Finset.card_insert_of_notMem hfree]
      omega
    · have huniv : occ = Finset.univ := by finset_card
      rw [huniv, linearProbeInsertSlot, Finset.insert_eq_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega

/-- **Cyclic-Interval Overflow Pigeonhole Lemma:** if at least `a + extra` hashes land in the
cyclic interval of length `a` at `start`, then every overflow slot `cyclicSlot m start (a + j)`
(`j < extra`) is occupied in `linearProbeOccupiedList m hs`. -/
theorem mem_linearProbeOccupiedList_of_overflow (m : ℕ) [NeZero m]
    (hs : List (Fin m)) (start : Fin m) {a extra : ℕ}
    (hover : a + extra ≤
      (hs.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length)
    {j : ℕ} (hj : j < extra) :
    cyclicSlot m start (a + j) ∈ linearProbeOccupiedList m hs := by
  by_cases hlen : hs.length < m
  · have hcap : a + extra ≤ m := hover.trans ((List.length_filter_le _ _).trans (le_of_lt hlen))
    by_contra hnot
    let I := (Finset.range a).image (cyclicSlot m start)
    let W := (Finset.range (a + j)).image (cyclicSlot m start)
    let slot := cyclicSlot m start (a + j)
    have hinv : ∀ (l : List (Fin m)) (occ : Finset (Fin m)),
        occ.card + l.length ≤ m → slot ∉ l.foldl (linearProbeInsertSlot m) occ →
        (occ ∩ W).card + (l.filter fun h => decide (h ∈ I)).length ≤
          (l.foldl (linearProbeInsertSlot m) occ ∩ W).card := by
      intro l
      induction l with
      | nil =>
        intro occ _ _
        simp only [List.filter_nil, List.length_nil, Nat.add_zero, List.foldl_nil, le_refl]
      | cons h rest ih =>
        intro occ hlen' hslot
        simp only [List.foldl_cons] at hslot ⊢
        simp only [List.length_cons] at hlen'
        have hcard_lt : occ.card < m := by omega
        rcases skipOccupiedAux_lt_of_card_lt m occ h hcard_lt with ⟨dh_lt, hh_free, _⟩
        set dh := skipOccupiedAux m occ h m 0
        set sh := cyclicSlot m h dh
        have hocc'_card : (linearProbeInsertSlot m occ h).card = occ.card + 1 :=
          Finset.card_insert_of_notMem hh_free
        have hih := ih (linearProbeInsertSlot m occ h) (by omega) hslot
        have hslot_not_occ' : slot ∉ linearProbeInsertSlot m occ h := fun hm =>
          hslot (subset_foldl_linearProbeInsertSlot m rest _ hm)
        by_cases hhI : h ∈ I
        · rcases Finset.mem_image.mp hhI with ⟨t, ht, rfl⟩
          have ht_lt : t < a := Finset.mem_range.mp ht
          have hslot_not_occ : slot ∉ occ := fun hm =>
            hslot_not_occ' (Finset.mem_insert_of_mem hm)
          have hdh_le : dh ≤ a + j - t := by
            by_contra hgt
            have hmem_δ : cyclicSlot m (cyclicSlot m start t) (a + j - t) ∈ occ :=
              (skipOccupiedAux_lt_of_card_lt m occ (cyclicSlot m start t) hcard_lt).2.2
                (a + j - t) (by omega)
            rw [← cyclicSlot_add, show t + (a + j - t) = a + j by omega] at hmem_δ
            exact hslot_not_occ hmem_δ
          have hdh_ne : dh ≠ a + j - t := by
            intro heq
            have hsh_eq : sh = slot := by
              simp only [sh, heq, ← cyclicSlot_add, slot, show t + (a + j - t) = a + j by omega]
            exact hslot_not_occ' (hsh_eq ▸ Finset.mem_insert_self sh occ)
          have hsh_W : sh ∈ W := Finset.mem_image.mpr
            ⟨t + dh, Finset.mem_range.mpr (by omega), cyclicSlot_add m start t dh⟩
          have hinc : (linearProbeInsertSlot m occ (cyclicSlot m start t) ∩ W).card =
              (occ ∩ W).card + 1 := by
            change (insert sh occ ∩ W).card = (occ ∩ W).card + 1
            rw [Finset.insert_inter_of_mem hsh_W,
              Finset.card_insert_of_notMem fun hm => hh_free (Finset.mem_inter.mp hm).1]
          rw [List.filter_cons]
          simp only [hhI, decide_true, ↓reduceIte, List.length_cons]
          omega
        · have hmono : (occ ∩ W).card ≤ (linearProbeInsertSlot m occ h ∩ W).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
          rw [List.filter_cons]
          simp only [hhI, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
    have hbound := hinv hs ∅ (by rw [Finset.card_empty, Nat.zero_add]; omega) hnot
    have hWcard : W.card ≤ a + j := Finset.card_image_le.trans (by rw [Finset.card_range])
    have hleW : (linearProbeOccupiedList m hs ∩ W).card ≤ W.card :=
      Finset.card_le_card Finset.inter_subset_right
    simp only [Finset.empty_inter, Finset.card_empty, Nat.zero_add] at hbound
    change (hs.filter fun h => decide (h ∈ I)).length ≤
      (linearProbeOccupiedList m hs ∩ W).card at hbound
    change a + extra ≤ (hs.filter fun h => decide (h ∈ I)).length at hover
    omega
  · have huniv : linearProbeOccupiedList m hs = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [linearProbeOccupiedList, card_foldl_linearProbeInsertSlot, Finset.card_empty,
        Nat.zero_add, Fintype.card_fin]
      omega
    rw [huniv]
    exact Finset.mem_univ _

/-- Unsuccessful probe count (`1` plus skipped occupied slots) for query `q` after `keys`. -/
@[expose] def linearProbingProbes {K : Type*} (m : ℕ) [NeZero m]
    (h : K → Fin m) (keys : List K) (q : K) : ℕ :=
  skipOccupiedAux m (linearProbeOccupiedList m (keys.map h)) (h q) m 0 + 1

/-- Seed `(matrix, shift)` of the Boolean affine hash `(Fin b → Bool) → Fin (2 ^ b)`. -/
@[ext] structure AffineSeed (b : ℕ) where
  /-- `b × b` Boolean matrix whose `j`-th row defines the linear part of output bit `j`. -/
  matrix : Fin b → Fin b → Bool
  /-- `b`-bit affine shift vector XORed onto the matrix-vector product. -/
  shift : Fin b → Bool
  deriving DecidableEq

instance (b : ℕ) : Fintype (AffineSeed b) :=
  Fintype.ofEquiv ((Fin b → Fin b → Bool) × (Fin b → Bool))
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.matrix, s.shift), fun _ => rfl, fun _ => rfl⟩

/-- Cardinality of the Boolean affine seed space `AffineSeed b`. -/
@[simp] theorem card_affineSeed (b : ℕ) :
    Fintype.card (AffineSeed b) = (2 ^ b) ^ b * 2 ^ b := by
  let e : AffineSeed b ≃ (Fin b → Fin b → Bool) × (Fin b → Bool) :=
    ⟨fun s => (s.matrix, s.shift), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Standard Boolean inner product `⨁_i (a i ∧ x i)` over `Fin b`. -/
@[expose] def boolDot {b : ℕ} (a x : Fin b → Bool) : Bool :=
  (List.finRange b).foldl (fun acc i => xor acc (a i && x i)) false

/-- Binary decoding of `b` bits into `Fin (2 ^ b)`. -/
@[expose] def ofBits {b : ℕ} (f : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨∑ i : Fin b, if f i then 2 ^ i.val else 0, by
    have hbd : ∀ (n : ℕ) (g : Fin n → Bool),
        (∑ i : Fin n, if g i then 2 ^ i.val else 0) < 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.pow_zero]; omega
      | succ n ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hlt := ih (fun i => g i.castSucc)
        simp only [Fin.val_castSucc, Fin.val_last]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        cases g (Fin.last n) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    exact hbd b f⟩

/-- Boolean affine hash `x ↦ ofBits (fun j => xor (boolDot (s.matrix j) x) (s.shift j))`. -/
@[expose] def affineBitHash (b : ℕ) (s : AffineSeed b) (x : Fin b → Bool) : Fin (2 ^ b) :=
  ofBits fun j : Fin b => xor (boolDot (s.matrix j) x) (s.shift j)

/-- Explicit duplicate-free key list of size `3 * 2 ^ (b - 2)` (load factor `3 / 4 < 1`),
excluding `zeroKey b`. -/
@[expose] def threeQuarterKeyList (b : ℕ) (hb : 2 ≤ b) : List (Fin b → Bool) :=
  (List.finRange (2 ^ b)).filterMap fun idx : Fin (2 ^ b) =>
    let x : Fin b → Bool := fun i => idx.val.testBit i.val
    if x ⟨0, by omega⟩ || x ⟨1, by omega⟩ then some x else none

/-- All-false query key `0 : Fin b → Bool` (absent from `threeQuarterKeyList b hb`). -/
@[expose] def zeroKey (b : ℕ) : Fin b → Bool := fun _ => false

private lemma ofBits_eq_equivFin {b : ℕ} (f : Fin b → Bool) :
    ofBits f = BitString.equivFin b f := by
  apply Fin.ext
  simp only [ofBits, BitString.val_equivFin_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by cases f i <;> simp

private lemma mem_threeQuarterKeyList_iff {b : ℕ} (hb : 2 ≤ b) (x : Fin b → Bool) :
    x ∈ threeQuarterKeyList b hb ↔ (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) = true := by
  simp only [threeQuarterKeyList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨idx, hsome⟩
    split_ifs at hsome with hc
    · obtain rfl := Option.some.inj hsome
      exact hc
  · intro hx
    refine ⟨BitString.equivFin b x, ?_⟩
    have h0 : (BitString.equivFin b x : ℕ).testBit 0 = x ⟨0, by omega⟩ :=
      BitString.testBit_equivFin x ⟨0, by omega⟩
    have h1 : (BitString.equivFin b x : ℕ).testBit 1 = x ⟨1, by omega⟩ :=
      BitString.testBit_equivFin x ⟨1, by omega⟩
    simp only [h0, h1, hx, ↓reduceIte, Option.some.injEq]
    exact funext (BitString.testBit_equivFin x)

/-- `threeQuarterKeyList b hb` is duplicate-free, has length `3 * 2 ^ (b - 2)`, and omits `0`. -/
theorem threeQuarterKeyList_spec (b : ℕ) (hb : 2 ≤ b) :
    (threeQuarterKeyList b hb).Nodup ∧
    (threeQuarterKeyList b hb).length = 3 * 2 ^ (b - 2) ∧
    zeroKey b ∉ threeQuarterKeyList b hb := by
  have hnodup : (threeQuarterKeyList b hb).Nodup := by
    unfold threeQuarterKeyList
    refine List.Nodup.filterMap ?_ (List.nodup_finRange (2 ^ b))
    intro idx₁ idx₂ x h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ h₂ <;>
      simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
    refine (BitString.equivFin b).symm.injective (funext fun i => ?_)
    simp only [BitString.equivFin_symm_apply]
    exact congrFun (h₁.trans h₂.symm) i
  have hnot0 : zeroKey b ∉ threeQuarterKeyList b hb := by
    rw [mem_threeQuarterKeyList_iff]
    simp only [zeroKey, Bool.or_self, Bool.false_eq_true, not_false_eq_true]
  have hlen : (threeQuarterKeyList b hb).length = 3 * 2 ^ (b - 2) := by
    rw [← List.toFinset_card_of_nodup hnodup]
    let A := (threeQuarterKeyList b hb).toFinset
    let S2 : Finset (Fin b) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let B := Finset.univ.filter fun x : Fin b → Bool => ∀ i ∈ S2, x i = false
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
      have hx1 : (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) = true :=
        (mem_threeQuarterKeyList_iff hb x).mp (List.mem_toFinset.mp hxA)
      have hxB' := (Finset.mem_filter.mp hxB).2
      have h0 : x ⟨0, by omega⟩ = false := hxB' _ (Finset.mem_insert_self _ _)
      have h1 : x ⟨1, by omega⟩ = false :=
        hxB' _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [h0, h1] at hx1
      cases hx1
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, S2, Finset.mem_union, List.mem_toFinset, mem_threeQuarterKeyList_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        iff_true]
      cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩
      · right
        rintro i (rfl | rfl)
        · exact h0
        · exact h1
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hS2 : S2.card = 2 :=
      Finset.card_pair (Fin.ne_of_val_ne Nat.zero_ne_one)
    have hBcard : B.card = 2 ^ (b - 2) := by
      simpa only [B, Fintype.card_bool, Finset.card_compl, Fintype.card_fin, hS2] using
        Fintype.card_filter_forall_mem_eq S2 (fun _ => false)
    have htot : A.card + B.card = 2 ^ b := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hb]
    change A.card = 3 * 2 ^ (b - 2)
    omega
  exact ⟨hnodup, hlen, hnot0⟩

private def boolToZMod2 : Bool ≃+* ZMod 2 where
  toFun c := if c then 1 else 0
  invFun z := decide (z = 1)
  left_inv c := by cases c <;> decide
  right_inv z := by fin_cases z <;> rfl
  map_mul' c d := by cases c <;> cases d <;> decide
  map_add' c d := by cases c <;> cases d <;> decide

private def vecEquiv (b : ℕ) : (Fin b → Bool) ≃+* (Fin b → ZMod 2) :=
  RingEquiv.piCongrRight fun _ => boolToZMod2

private lemma boolDot_eq_dotProduct {b : ℕ} (a x : Fin b → Bool) :
    boolDot a x = a ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
  rfl

private lemma boolToZMod2_boolDot {b : ℕ} (a x : Fin b → Bool) :
    boolToZMod2 (boolDot a x) = vecEquiv b a ⬝ᵥ vecEquiv b x := by
  rw [boolDot_eq_dotProduct, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_mul boolToZMod2 (a i) (x i)

private lemma vecEquiv_affineBitHash {b : ℕ} (s : AffineSeed b) (x : Fin b → Bool) (j : Fin b) :
    vecEquiv b ((BitString.equivFin b).symm (affineBitHash b s x)) j =
      vecEquiv b (s.matrix j) ⬝ᵥ vecEquiv b x + boolToZMod2 (s.shift j) := by
  simp only [affineBitHash, ofBits_eq_equivFin, Equiv.symm_apply_apply]
  change boolToZMod2 (boolDot (s.matrix j) x + s.shift j) = _
  rw [map_add, boolToZMod2_boolDot]

private lemma affineRowHom_surjective {b : ℕ} {v : Fin 3 → (Fin b → ZMod 2)}
    (hinj : Function.Injective v) :
    Function.Surjective (fun ac : (Fin b → ZMod 2) × ZMod 2 =>
      fun r : Fin 3 => ac.1 ⬝ᵥ v r + ac.2) := by
  intro t
  have hli : LinearIndependent (ZMod 2) ![v 1 - v 0, v 2 - v 0] := by
    refine (LinearIndependent.pair_iff' (sub_ne_zero.mpr (hinj.ne (by decide)))).mpr fun a ha => ?_
    rcases ZMod.eq_zero_or_one a with rfl | rfl
    · rw [zero_smul] at ha
      exact hinj.ne (by decide : (2 : Fin 3) ≠ 0) (sub_eq_zero.mp ha.symm)
    · rw [one_smul] at ha
      exact hinj.ne (by decide : (1 : Fin 3) ≠ 2) (sub_left_inj.mp ha)
  obtain ⟨a, ha⟩ :=
    (LinearIndependent.mulVec_surjective (M := Matrix.of ![v 1 - v 0, v 2 - v 0]) hli)
      ![t 1 - t 0, t 2 - t 0]
  have h1 : a ⬝ᵥ v 1 - a ⬝ᵥ v 0 = t 1 - t 0 := by
    simpa only [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, dotProduct_comm,
      dotProduct_sub] using congrFun ha 0
  have h2 : a ⬝ᵥ v 2 - a ⬝ᵥ v 0 = t 2 - t 0 := by
    simpa only [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      dotProduct_comm, dotProduct_sub] using congrFun ha 1
  refine ⟨(a, t 0 - a ⬝ᵥ v 0), funext fun r => ?_⟩
  fin_cases r
  · exact add_sub_cancel (a ⬝ᵥ v 0) (t 0)
  · change a ⬝ᵥ v 1 + (t 0 - a ⬝ᵥ v 0) = t 1
    rw [eq_add_of_sub_eq h1]
    ring
  · change a ⬝ᵥ v 2 + (t 0 - a ⬝ᵥ v 0) = t 2
    rw [eq_add_of_sub_eq h2]
    ring

/-- **Exact `3`-Wise Independence of `affineBitHash b`** (uniform fiber equation). -/
theorem affineBitHash_threeWise (b : ℕ) {x : Fin 3 → (Fin b → Bool)} (hinj : Function.Injective x)
    (y : Fin 3 → Fin (2 ^ b)) :
    (Finset.univ.filter fun s : AffineSeed b =>
      ∀ r : Fin 3, affineBitHash b s (x r) = y r).card * (2 ^ b) ^ 3 =
      Fintype.card (AffineSeed b) := by
  let v : Fin 3 → (Fin b → ZMod 2) := fun r => vecEquiv b (x r)
  have hvinj : Function.Injective v := (vecEquiv b).injective.comp hinj
  let φ : ((Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2)) →+ (Fin 3 → Fin b → ZMod 2) :=
    { toFun := fun s r j => s.1 j ⬝ᵥ v r + s.2 j
      map_zero' := by
        ext r j
        simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_dotProduct, add_zero]
      map_add' := fun s₁ s₂ => by
        ext r j
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]
        ring }
  have hsurj : Function.Surjective φ := fun target => by
    choose f hf using fun j : Fin b => affineRowHom_surjective hvinj (fun r => target r j)
    exact ⟨(fun j => (f j).1, fun j => (f j).2), funext fun r => funext fun j => congrFun (hf j) r⟩
  let target : Fin 3 → Fin b → ZMod 2 := fun r => vecEquiv b ((BitString.equivFin b).symm (y r))
  let seedEquiv : AffineSeed b ≃ (Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2) :=
    { toFun s := (fun j => vecEquiv b (s.matrix j), vecEquiv b s.shift)
      invFun p := ⟨fun j => (vecEquiv b).symm (p.1 j), (vecEquiv b).symm p.2⟩
      left_inv s := AffineSeed.ext (funext fun j => (vecEquiv b).symm_apply_apply _)
        ((vecEquiv b).symm_apply_apply _)
      right_inv p := Prod.ext (funext fun j => (vecEquiv b).apply_symm_apply _)
        ((vecEquiv b).apply_symm_apply _) }
  have hbij : (Finset.univ.filter fun s : AffineSeed b =>
      ∀ r : Fin 3, affineBitHash b s (x r) = y r).card =
      (Finset.univ.filter fun s => φ s = target).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv seedEquiv fun s => ?_)
    rw [funext_iff]
    refine forall_congr' fun r => ?_
    rw [← (BitString.equivFin b).symm.injective.eq_iff, ← (vecEquiv b).injective.eq_iff]
    simp only [funext_iff]
    exact forall_congr' fun j => by
      rw [vecEquiv_affineBitHash]
      rfl
  rw [hbij]
  simpa only [card_affineSeed, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    using AddMonoidHom.card_filter_eq_mul_card_of_surjective φ hsurj target

open Classical in
private lemma card_linearIndependent_append {b d : ℕ} (W₀ : Fin d → (Fin b → ZMod 2))
    (hW₀ : LinearIndependent (ZMod 2) W₀) (r : ℕ) :
    (Finset.univ.filter fun U : Fin r → (Fin b → ZMod 2) =>
      LinearIndependent (ZMod 2) (Fin.append W₀ U)).card =
      ∏ i : Fin r, (2 ^ b - 2 ^ (d + i.val)) := by
  induction r with
  | zero =>
    have heq : ∀ U : Fin 0 → (Fin b → ZMod 2), Fin.append W₀ U = W₀ := fun U =>
      funext fun i => by
        simpa only [Fin.castAdd_zero, Fin.cast_refl, id_eq] using Fin.append_left W₀ U i
    simp only [heq, hW₀, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_zero, Finset.univ_eq_empty, Finset.prod_empty]
  | succ r ih =>
    let e : { U : Fin (r + 1) → (Fin b → ZMod 2) //
        LinearIndependent (ZMod 2) (Fin.append W₀ U) } ≃
      Σ U : { U : Fin r → (Fin b → ZMod 2) //
          LinearIndependent (ZMod 2) (Fin.append W₀ U) },
        { w : Fin b → ZMod 2 //
          w ∉ Submodule.span (ZMod 2) (Set.range (Fin.append W₀ U.val)) } :=
      { toFun U :=
          have h := linearIndependent_finSnoc.mp (by
            have hU := U.property
            rwa [← Fin.snoc_init_self U.val, Fin.append_snoc] at hU)
          ⟨⟨Fin.init U.val, h.1⟩, ⟨U.val (Fin.last r), h.2⟩⟩
        invFun p := ⟨Fin.snoc p.fst.val p.snd.val, by
          rw [Fin.append_snoc]
          exact linearIndependent_finSnoc.mpr ⟨p.fst.property, p.snd.property⟩⟩
        left_inv U := Subtype.ext (Fin.snoc_init_self U.val)
        right_inv p := by
          rcases p with ⟨⟨U, hU⟩, ⟨w, hw⟩⟩
          exact Sigma.subtype_ext (Subtype.ext (by simp only [Fin.init_snoc]))
            (by simp only [Fin.snoc_last]) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ U : { U : Fin r → (Fin b → ZMod 2) //
        LinearIndependent (ZMod 2) (Fin.append W₀ U) },
        Fintype.card { w : Fin b → ZMod 2 //
          w ∉ Submodule.span (ZMod 2) (Set.range (Fin.append W₀ U.val)) } =
          2 ^ b - 2 ^ (d + r) := fun U => by
      rw [Fintype.card_subtype_compl,
        Module.card_eq_pow_finrank (K := ZMod 2)
          (V := Submodule.span (ZMod 2) (Set.range (Fin.append W₀ U.val))),
        finrank_span_eq_card U.property, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Fintype.card_fin]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype, ih,
      Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma two_mul_prod_pow_sub_one_ge (a : ℕ) (ha : 2 ≤ a) :
    ∀ n : ℕ, a ≤ n + 1 →
      (2 ^ (n - 1) + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t ≤
        2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hle
    by_cases hbase : a = n + 2
    · subst hbase
      have hemp : Finset.Icc (n + 2) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty, Finset.prod_empty, Nat.mul_one, Nat.mul_one]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      simp only [Nat.add_sub_cancel]
      omega
    · have han : a ≤ n + 1 := by omega
      have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc a n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
      have hih := ih han
      have hn1 : 1 ≤ n := by omega
      have hstep : (2 ^ n + 1) * 2 ^ n ≤ (2 ^ (n - 1) + 1) * (2 ^ (n + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by omega)
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have hne : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hne, Nat.pow_succ]
          ring
        have h2n1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
          rw [Nat.pow_succ, h2n]; ring
        have hsub : 1 ≤ 2 ^ (n + 1) := by omega
        rw [h2n, h2n1]
        have hsub' : 1 ≤ 4 * 2 ^ (n - 1) := by omega
        zify [hsub']
        nlinarith
      have hprod_le :
          (2 ^ n + 1) * (2 ^ (n + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t) =
            2 * ((2 ^ n + 1) * 2 ^ n) * ∏ t ∈ Finset.Icc a n, 2 ^ t := by
        rw [Nat.pow_succ]; ring
      have hprod_rhs :
          2 ^ (n + 1) * ((2 ^ (n + 1) - 1) * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) =
            2 * (2 ^ (n + 1) - 1) * (2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) := by
        rw [Nat.pow_succ]; ring
      simp only [Nat.add_sub_cancel]
      rw [hprod_le, hprod_rhs]
      calc
        2 * ((2 ^ n + 1) * 2 ^ n) * ∏ t ∈ Finset.Icc a n, 2 ^ t
            ≤ 2 * ((2 ^ (n - 1) + 1) * (2 ^ (n + 1) - 1)) * ∏ t ∈ Finset.Icc a n, 2 ^ t := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hstep)
        _ = 2 * (2 ^ (n + 1) - 1) * ((2 ^ (n - 1) + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t) := by
          ring
        _ ≤ 2 * (2 ^ (n + 1) - 1) * (2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) :=
          Nat.mul_le_mul_left _ hih

private lemma prod_indep_ge_half {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (2 ^ b) ^ (b - k + 1) ≤ 2 * ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) := by
  have hfactor : ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) =
      (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
        ∏ i : Fin (b - k + 1), (2 ^ (b - 2 - i.val) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : 2 + i.val ≤ b := by omega
    have hexp : 2 ^ b = 2 ^ (2 + i.val) * 2 ^ (b - 2 - i.val) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hexp, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hreidx : ∀ f : ℕ → ℕ,
      ∏ i : Fin (b - k + 1), f (b - 2 - i.val) = ∏ t ∈ Finset.Icc (k - 2) (b - 2), f t := by
    intro f
    refine Finset.prod_bij (fun (i : Fin (b - k + 1)) _ => b - 2 - i.val) ?_ ?_ ?_ ?_
    · intro i _
      have := i.isLt
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ heq
      have := i₁.isLt
      have := i₂.isLt
      ext
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨⟨b - 2 - t, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro _ _
      rfl
  have hhalf : ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t ≤
      2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1) := by
    have hmain := two_mul_prod_pow_sub_one_ge (k - 2) (by omega) (b - 2) (by omega)
    have h2 : 2 ^ (b - 2) ≤ 2 * (2 ^ (b - 2 - 1) + 1) := by
      have hbe : b - 2 = (b - 2 - 1) + 1 := by omega
      conv_lhs => rw [hbe, Nat.pow_succ]
      omega
    have hmul : 2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t ≤
        2 ^ (b - 2) * (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by
      calc
        2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t
            ≤ 2 * (2 ^ (b - 2 - 1) + 1) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t :=
          Nat.mul_le_mul_right _ h2
        _ = 2 * ((2 ^ (b - 2 - 1) + 1) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t) := by ring
        _ ≤ 2 * (2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) :=
          Nat.mul_le_mul_left 2 hmain
        _ = 2 ^ (b - 2) * (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  have hpow_prod : (2 ^ b) ^ (b - k + 1) =
      (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
        ∏ i : Fin (b - k + 1), 2 ^ (b - 2 - i.val) := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : ∏ i : Fin (b - k + 1), 2 ^ (2 + i.val) * 2 ^ (b - 2 - i.val) =
        ∏ _i : Fin (b - k + 1), 2 ^ b := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have := i.isLt
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow_prod, hfactor, hreidx (fun t => 2 ^ t), hreidx (fun t => 2 ^ t - 1)]
  calc
    (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t
        ≤ (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
            (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) :=
      Nat.mul_le_mul_left _ hhalf
    _ = 2 * ((∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
          ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by ring

private def e01 (b : ℕ) (hb : 2 ≤ b) : Fin 2 → (Fin b → ZMod 2) :=
  fun i => Pi.single (i.castLE hb) 1

private lemma linearIndependent_e01 (b : ℕ) (hb : 2 ≤ b) :
    LinearIndependent (ZMod 2) (e01 b hb) := by
  unfold e01
  simpa only [Function.comp_def, Pi.basisFun_apply] using
    (Pi.basisFun (ZMod 2) (Fin b)).linearIndependent.comp _ (Fin.castLE_injective hb)

private def highRows (b k : ℕ) (hkb : k ≤ b)
    (A : Fin b → Fin b → Bool) : Fin (b - k) → (Fin b → ZMod 2) :=
  fun t => vecEquiv b (A ⟨k + t.val, by omega⟩)

private def badRows (b k : ℕ) (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (A : Fin b → Fin b → Bool) : Fin (b - k + 1) → (Fin b → ZMod 2) :=
  Fin.snoc (highRows b k hkb A) (vecEquiv b (A ⟨k - 2, by omega⟩))

private abbrev InBadEvent (b : ℕ) (k : ℕ) (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (s : AffineSeed b) : Prop :=
  LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb s.matrix)) ∧
  vecEquiv b (s.matrix ⟨k - 1, by omega⟩) ∈
    Submodule.span (ZMod 2) (Set.range (highRows b k hkb s.matrix)) ∧
  s.shift ⟨k - 2, by omega⟩ = true ∧
  s.shift ⟨k - 3, by omega⟩ = false ∧
  s.shift ⟨k - 4, by omega⟩ = false

private lemma inBadEvent_disjoint {b : ℕ} {k₁ k₂ : ℕ}
    (hk₁4 : 4 ≤ k₁) (hk₁b : k₁ ≤ b) (hk₂4 : 4 ≤ k₂) (hk₂b : k₂ ≤ b)
    (hlt : k₁ < k₂) (s : AffineSeed b) :
    ¬ (InBadEvent b k₁ hk₁4 hk₁b s ∧ InBadEvent b k₂ hk₂4 hk₂b s) := by
  rintro ⟨h1, h2⟩
  have hbad1 : LinearIndependent (ZMod 2) (badRows b k₁ hk₁4 hk₁b s.matrix) := by
    have hcomp := h1.1.comp (Fin.natAdd 2) (Fin.natAdd_injective _ 2)
    simpa only [Function.comp_def, Fin.append_right] using hcomp
  have hhigh1 : LinearIndependent (ZMod 2) (highRows b k₁ hk₁b s.matrix) :=
    (linearIndependent_finSnoc.mp hbad1).1
  let idx : Fin (b - k₂ + 1) → Fin (b - k₁) := fun t => ⟨k₂ - 1 - k₁ + t.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hcons : highRows b k₁ hk₁b s.matrix ∘ idx =
      Fin.cons (vecEquiv b (s.matrix ⟨k₂ - 1, by omega⟩)) (highRows b k₂ hk₂b s.matrix) := by
    funext t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp only [Function.comp_apply, idx, Fin.val_zero, Nat.add_zero, highRows, Fin.cons_zero]
      exact congrArg (fun m => vecEquiv b (s.matrix m))
        (Fin.ext (show k₁ + (k₂ - 1 - k₁) = k₂ - 1 by omega))
    · simp only [Function.comp_apply, idx, Fin.val_succ, highRows, Fin.cons_succ]
      exact congrArg (fun m => vecEquiv b (s.matrix m))
        (Fin.ext (show k₁ + (k₂ - 1 - k₁ + (j.val + 1)) = k₂ + j.val by omega))
  have hli2 : LinearIndependent (ZMod 2)
      (Fin.cons (vecEquiv b (s.matrix ⟨k₂ - 1, by omega⟩)) (highRows b k₂ hk₂b s.matrix)) :=
    hcons ▸ hhigh1.comp idx hidx_inj
  exact (linearIndependent_finCons.mp hli2).2 h2.2.1

open Classical in
private lemma card_badMatrix_eq {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (Finset.univ.filter fun A : Fin b → Fin b → Bool =>
      LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb A)) ∧
      vecEquiv b (A ⟨k - 1, by omega⟩) ∈
        Submodule.span (ZMod 2) (Set.range (highRows b k hkb A))).card =
    (Finset.univ.filter fun U : Fin (b - k + 1) → (Fin b → ZMod 2) =>
      LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)).card *
        (2 ^ (b - k) * (2 ^ b) ^ (k - 2)) := by
  let Row := Fin b → ZMod 2
  let M := Finset.univ.filter fun A : Fin b → Fin b → Bool =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb A)) ∧
    vecEquiv b (A ⟨k - 1, by omega⟩) ∈ Submodule.span (ZMod 2) (Set.range (highRows b k hkb A))
  let GoodU := Finset.univ.filter fun U : Fin (b - k + 1) → Row =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)
  let Sig := GoodU.sigma fun U =>
    (Finset.univ.filter fun w : Row =>
      w ∈ Submodule.span (ZMod 2) (Set.range (Fin.init U))) ×ˢ
      (Finset.univ : Finset (Fin (k - 2) → Row))
  let toFun : (Fin b → Fin b → Bool) →
      Σ _ : Fin (b - k + 1) → Row, Row × (Fin (k - 2) → Row) := fun A =>
    ⟨badRows b k hk4 hkb A,
      (vecEquiv b (A ⟨k - 1, by omega⟩), fun t => vecEquiv b (A ⟨t.val, by omega⟩))⟩
  let invFun : (Σ _ : Fin (b - k + 1) → Row, Row × (Fin (k - 2) → Row)) →
      (Fin b → Fin b → Bool) := fun p j =>
    if h1 : j.val < k - 2 then (vecEquiv b).symm (p.2.2 ⟨j.val, h1⟩)
    else if h2 : j.val = k - 2 then (vecEquiv b).symm (p.1 (Fin.last (b - k)))
    else if h3 : j.val = k - 1 then (vecEquiv b).symm p.2.1
    else (vecEquiv b).symm (p.1 ⟨j.val - k, by omega⟩)
  have hbad_inv : ∀ p, badRows b k hk4 hkb (invFun p) = p.1 := fun p => by
    funext t
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simp only [badRows, Fin.snoc_last, invFun, dite_eq_right (lt_irrefl (k - 2)), ↓reduceDIte,
        RingEquiv.apply_symm_apply]
    · simp only [badRows, Fin.snoc_castSucc, highRows, invFun,
        dite_eq_right (show ¬ (k + j.val < k - 2) by omega),
        dite_eq_right (show ¬ (k + j.val = k - 2) by omega),
        dite_eq_right (show ¬ (k + j.val = k - 1) by omega), RingEquiv.apply_symm_apply]
      exact congrArg p.1 (Fin.ext (show k + j.val - k = j.val by omega))
  have hw_inv : ∀ p, vecEquiv b (invFun p ⟨k - 1, by omega⟩) = p.2.1 := fun p => by
    simp only [invFun, dite_eq_right (show ¬ (k - 1 < k - 2) by omega),
      dite_eq_right (show ¬ (k - 1 = k - 2) by omega), ↓reduceDIte, RingEquiv.apply_symm_apply]
  have hMbij : M.card = Sig.card := by
    refine Finset.card_nbij' toFun invFun ?_ ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hind, hspan⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩⟩
      simpa only [toFun, badRows, Fin.init_snoc] using hspan
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hpU, hpRest⟩
      rcases Finset.mem_product.mp hpRest with ⟨hpw, _⟩
      have hhigh : highRows b k hkb (invFun p) = Fin.init p.1 := by
        simpa only [badRows, Fin.init_snoc] using congrArg Fin.init (hbad_inv p)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hbad_inv p ▸ (Finset.mem_filter.mp hpU).2,
          (hw_inv p).symm ▸ hhigh.symm ▸ (Finset.mem_filter.mp hpw).2⟩
    · intro A _
      funext j
      by_cases h1 : j.val < k - 2
      · simp only [invFun, toFun, dite_eq_left h1, RingEquiv.symm_apply_apply]
      · by_cases h2 : j.val = k - 2
        · simp only [invFun, toFun, dite_eq_right h1, dite_eq_left h2, badRows, Fin.snoc_last,
            RingEquiv.symm_apply_apply]
          exact congrArg A (Fin.ext h2.symm)
        · by_cases h3 : j.val = k - 1
          · simp only [invFun, toFun, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
              RingEquiv.symm_apply_apply]
            exact congrArg A (Fin.ext h3.symm)
          · simp only [invFun, toFun, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
            have hj : (⟨j.val - k, by omega⟩ : Fin (b - k + 1)) =
                (⟨j.val - k, by omega⟩ : Fin (b - k)).castSucc := rfl
            rw [hj]
            simp only [badRows, Fin.snoc_castSucc, highRows, RingEquiv.symm_apply_apply]
            exact congrArg A (Fin.ext (show k + (j.val - k) = j.val by omega))
    · intro p _
      have hrest : (fun t : Fin (k - 2) => vecEquiv b (invFun p ⟨t.val, by omega⟩)) = p.2.2 :=
        funext fun t => by simp only [invFun, dite_eq_left t.isLt, RingEquiv.apply_symm_apply]
      exact Sigma.ext (hbad_inv p)
        (by simp only [toFun, hw_inv p, hrest, heq_eq_eq, Prod.mk.eta])
  have hSigCard : Sig.card = GoodU.card * (2 ^ (b - k) * (2 ^ b) ^ (k - 2)) := by
    rw [Finset.card_sigma]
    have hterm : ∀ U ∈ GoodU,
        ((Finset.univ.filter fun w : Row =>
            w ∈ Submodule.span (ZMod 2) (Set.range (Fin.init U))) ×ˢ
          (Finset.univ : Finset (Fin (k - 2) → Row))).card =
          2 ^ (b - k) * (2 ^ b) ^ (k - 2) := by
      intro U hU
      have hUli : LinearIndependent (ZMod 2) U := by
        simpa only [Function.comp_def, Fin.append_right] using
          (Finset.mem_filter.mp hU).2.comp (Fin.natAdd 2) (Fin.natAdd_injective _ 2)
      have hinitLi : LinearIndependent (ZMod 2) (Fin.init U) :=
        hUli.comp Fin.castSucc (Fin.castSucc_injective (b - k))
      rw [Finset.card_product, ← Fintype.card_subtype,
        Module.card_eq_pow_finrank (K := ZMod 2)
          (V := Submodule.span (ZMod 2) (Set.range (Fin.init U))),
        finrank_span_eq_card hinitLi]
      simp only [Row, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  exact hMbij.trans hSigCard

open Classical in
private lemma card_badEvent_ge {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    Fintype.card (AffineSeed b) ≤
      2 ^ (k + 4) * (Finset.univ.filter fun s : AffineSeed b =>
        InBadEvent b k hk4 hkb s).card := by
  let M := Finset.univ.filter fun A : Fin b → Fin b → Bool =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb A)) ∧
    vecEquiv b (A ⟨k - 1, by omega⟩) ∈ Submodule.span (ZMod 2) (Set.range (highRows b k hkb A))
  let C := Finset.univ.filter fun c : Fin b → Bool =>
    c ⟨k - 2, by omega⟩ = true ∧ c ⟨k - 3, by omega⟩ = false ∧ c ⟨k - 4, by omega⟩ = false
  have hprod : (Finset.univ.filter fun s : AffineSeed b => InBadEvent b k hk4 hkb s).card =
      (M ×ˢ C).card := by
    refine Finset.card_nbij' (fun s => (s.matrix, s.shift)) (fun p => ⟨p.1, p.2⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro s hs
      simp only [M, C, InBadEvent, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_assoc] at hs ⊢
      exact hs
    · intro p hp
      simp only [M, C, InBadEvent, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_assoc] at hp ⊢
      exact hp
  have hCcard : C.card * 8 = 2 ^ b := by
    let S3 : Finset (Fin b) := {⟨k - 2, by omega⟩, ⟨k - 3, by omega⟩, ⟨k - 4, by omega⟩}
    let vals : Fin b → Bool := fun i => decide (i.val = k - 2)
    have hCeq : C = Finset.univ.filter fun c : Fin b → Bool => ∀ i ∈ S3, c i = vals i := by
      have hne32 : k - 3 ≠ k - 2 := by omega
      have hne42 : k - 4 ≠ k - 2 := by omega
      ext c
      simp only [C, S3, vals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, decide_true, hne32, hne42, decide_false]
    have hS3card : S3.card = 3 := by
      have hne1 : (⟨k - 2, by omega⟩ : Fin b) ≠ ⟨k - 3, by omega⟩ :=
        Fin.ne_of_val_ne (show k - 2 ≠ k - 3 by omega)
      have hne2 : (⟨k - 2, by omega⟩ : Fin b) ≠ ⟨k - 4, by omega⟩ :=
        Fin.ne_of_val_ne (show k - 2 ≠ k - 4 by omega)
      have hne3 : (⟨k - 3, by omega⟩ : Fin b) ≠ ⟨k - 4, by omega⟩ :=
        Fin.ne_of_val_ne (show k - 3 ≠ k - 4 by omega)
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
      simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, or_self, not_false_eq_true]
    rw [hCeq, Fintype.card_filter_forall_mem_eq S3 vals, Fintype.card_bool, Finset.card_compl,
      Fintype.card_fin, hS3card, show (8 : ℕ) = 2 ^ 3 from rfl, ← Nat.pow_add,
      Nat.sub_add_cancel (by omega)]
  let GoodU := Finset.univ.filter fun U : Fin (b - k + 1) → (Fin b → ZMod 2) =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)
  have hGoodU : (2 ^ b) ^ (b - k + 1) ≤ 2 * GoodU.card := by
    have hcardU := card_linearIndependent_append (e01 b (by omega))
      (linearIndependent_e01 b (by omega)) (b - k + 1)
    change GoodU.card = ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) at hcardU
    rw [hcardU]
    exact prod_indep_ge_half hk4 hkb
  have hMge : (2 ^ b) ^ b ≤ 2 ^ (k + 1) * M.card := by
    rw [card_badMatrix_eq hk4 hkb]
    have h2kb : 2 ^ k * 2 ^ (b - k) = 2 ^ b := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hkb]
    have hpowb : (2 ^ b) ^ b = (2 ^ b) ^ (b - k + 1) * (2 ^ b * (2 ^ b) ^ (k - 2)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1
      omega
    calc
      (2 ^ b) ^ b = (2 ^ b) ^ (b - k + 1) * (2 ^ b * (2 ^ b) ^ (k - 2)) := hpowb
      _ ≤ (2 * GoodU.card) * (2 ^ b * (2 ^ b) ^ (k - 2)) := Nat.mul_le_mul_right _ hGoodU
      _ = (2 * GoodU.card) * ((2 ^ k * 2 ^ (b - k)) * (2 ^ b) ^ (k - 2)) := by rw [h2kb]
      _ = 2 ^ (k + 1) * (GoodU.card * (2 ^ (b - k) * (2 ^ b) ^ (k - 2))) := by
        rw [Nat.pow_succ]
        ring
  rw [hprod, Finset.card_product, card_affineSeed]
  calc
    (2 ^ b) ^ b * 2 ^ b = (2 ^ b) ^ b * (C.card * 8) := by rw [hCcard]
    _ ≤ (2 ^ (k + 1) * M.card) * (C.card * 8) := Nat.mul_le_mul_right _ hMge
    _ = 2 ^ (k + 4) * (M.card * C.card) := by
      have hpow4 : 2 ^ (k + 4) = 2 ^ (k + 1) * 8 := by
        rw [show k + 4 = (k + 1) + 3 by omega, Nat.pow_add]
      rw [hpow4]
      ring

private def highBitsSum {b : ℕ} (f : Fin b → Bool) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin b => t ≤ j.val, if f j then 2 ^ j.val else 0

private def lowBitsSum {b : ℕ} (f : Fin b → Bool) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < t, if f j then 2 ^ j.val else 0

private lemma ofBits_val_eq_high_add_low {b : ℕ} (f : Fin b → Bool) (t : ℕ) :
    (ofBits f).val = highBitsSum f t + lowBitsSum f t := by
  unfold ofBits highBitsSum lowBitsSum
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b => t ≤ j.val)]
  congr 1
  have hnot : (Finset.univ.filter fun j : Fin b => ¬ (t ≤ j.val)) =
      (Finset.univ.filter fun j : Fin b => j.val < t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hnot]

private lemma lowBitsSum_lt {b : ℕ} (f : Fin b → Bool) {t : ℕ} (ht : t ≤ b) :
    lowBitsSum f t < 2 ^ t := by
  let g : Fin t → Bool := fun i => f ⟨i.val, by omega⟩
  have heq : lowBitsSum f t = (ofBits g).val := by
    unfold lowBitsSum ofBits
    dsimp only
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [heq]
  exact (ofBits g).isLt

private lemma lowBitsSum_succ {b : ℕ} (f : Fin b → Bool) {t : ℕ} (ht : t < b) :
    lowBitsSum f (t + 1) = (if f ⟨t, ht⟩ then 2 ^ t else 0) + lowBitsSum f t := by
  unfold lowBitsSum
  have hset : (Finset.univ.filter fun j : Fin b => j.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter fun j : Fin b => j.val < t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨t, ht⟩ : Fin b) ∉ Finset.univ.filter fun j : Fin b => j.val < t := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hset, Finset.sum_insert hnot]

private lemma lowBitsSum_true_add_one {b : ℕ} :
    ∀ {t : ℕ}, t ≤ b → lowBitsSum (b := b) (fun _ => true) t + 1 = 2 ^ t
  | 0, _ => by
    have hemp : (Finset.univ.filter fun j : Fin b => j.val < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      omega
    simp only [lowBitsSum, hemp, Finset.sum_empty, Nat.zero_add, pow_zero]
  | t + 1, ht => by
    rw [lowBitsSum_succ (fun _ => true) (by omega)]
    simp only [↓reduceIte]
    have ih := lowBitsSum_true_add_one (b := b) (t := t) (by omega)
    rw [Nat.pow_succ]
    omega

private lemma highBitsSum_add_pow_le {b : ℕ} (f : Fin b → Bool) {t : ℕ} (ht : t ≤ b) :
    highBitsSum f t + 2 ^ t ≤ 2 ^ b := by
  let fmax : Fin b → Bool := fun j => if t ≤ j.val then f j else true
  have hsplit := ofBits_val_eq_high_add_low fmax t
  have hhi : highBitsSum fmax t = highBitsSum f t :=
    Finset.sum_congr rfl fun j hj => by
      simp only [fmax, (Finset.mem_filter.mp hj).2, ↓reduceIte]
  have hlo : lowBitsSum fmax t = lowBitsSum (b := b) (fun _ => true) t :=
    Finset.sum_congr rfl fun j hj => by
      have hlt : ¬ (t ≤ j.val) := by
        have := (Finset.mem_filter.mp hj).2
        omega
      simp only [fmax, hlt, ↓reduceIte]
  have hgeom := lowBitsSum_true_add_one (b := b) ht
  have hlt := (ofBits fmax).isLt
  omega

private def badTarget (b k : ℕ) (t0 t1 : ZMod 2) : Fin (2 + (b - k + 1)) → ZMod 2 :=
  Fin.append ![t0, t1] (Fin.snoc 0 1)

private lemma badEvent_vector_in_interval {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s)
    {v : Fin b → ZMod 2} {t0 t1 : ZMod 2} (ht : t0 = 1 ∨ t1 = 1)
    (hdot : ∀ i, Fin.append (e01 b (by omega)) (badRows b k hk4 hkb s.matrix) i ⬝ᵥ v =
      badTarget b k t0 t1 i) :
    (vecEquiv b).symm v ∈ threeQuarterKeyList b (by omega) ∧
    affineBitHash b s ((vecEquiv b).symm v) ∈
      (Finset.range (2 ^ (k - 2))).image
        (cyclicSlot (2 ^ b) ⟨highBitsSum s.shift (k - 1), by
          have hbd := highBitsSum_add_pow_le s.shift (t := k - 1) (by omega)
          have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
          omega⟩) := by
  have hmem_keys : (vecEquiv b).symm v ∈ threeQuarterKeyList b (by omega) := by
    rw [mem_threeQuarterKeyList_iff]
    rcases ht with rfl | rfl
    · have hv0 : v ⟨0, by omega⟩ = 1 := by
        have h := hdot (Fin.castAdd (b - k + 1) 0)
        simp only [Fin.append_left, e01, single_dotProduct, one_mul, badTarget,
          Matrix.cons_val_zero] at h
        exact h
      change (boolToZMod2.symm (v ⟨0, by omega⟩) || _) = true
      rw [hv0, map_one]
      exact Bool.true_or _
    · have hv1 : v ⟨1, by omega⟩ = 1 := by
        have h := hdot (Fin.castAdd (b - k + 1) 1)
        simp only [Fin.append_left, e01, single_dotProduct, one_mul, badTarget,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h
        exact h
      change (_ || boolToZMod2.symm (v ⟨1, by omega⟩)) = true
      rw [hv1, map_one]
      exact Bool.or_true _
  have hdot_high : ∀ j : Fin b, k ≤ j.val → vecEquiv b (s.matrix j) ⬝ᵥ v = 0 := by
    intro j hj
    have h := hdot (Fin.natAdd 2 (⟨j.val - k, by omega⟩ : Fin (b - k)).castSucc)
    simp only [Fin.append_right, badRows, Fin.snoc_castSucc, highRows, badTarget,
      Pi.zero_apply] at h
    rwa [show (⟨k + (j.val - k), by omega⟩ : Fin b) = j from
      Fin.ext (Nat.add_sub_cancel' hj)] at h
  have hdot_km1 : vecEquiv b (s.matrix ⟨k - 1, by omega⟩) ⬝ᵥ v = 0 := by
    refine Submodule.span_induction ?_ (zero_dotProduct v)
      (fun x y _ _ hx hy => by rw [add_dotProduct, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_dotProduct, hx, smul_zero]) hs.2.1
    rintro _ ⟨i, rfl⟩
    exact hdot_high ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val)
  have hdot_km2 : vecEquiv b (s.matrix ⟨k - 2, by omega⟩) ⬝ᵥ v = 1 := by
    simpa only [Fin.append_right, badRows, Fin.snoc_last, badTarget] using
      hdot (Fin.natAdd 2 (Fin.last (b - k)))
  let f : Fin b → Bool := fun j => xor (boolDot (s.matrix j) ((vecEquiv b).symm v)) (s.shift j)
  have hf_high : ∀ j : Fin b, k - 1 ≤ j.val → f j = s.shift j := by
    intro j hj
    refine boolToZMod2.injective ?_
    change boolToZMod2 (boolDot (s.matrix j) ((vecEquiv b).symm v) + s.shift j) = _
    rw [map_add, boolToZMod2_boolDot, RingEquiv.apply_symm_apply]
    by_cases hjk : k ≤ j.val
    · rw [hdot_high j hjk, zero_add]
    · rw [show j = ⟨k - 1, by omega⟩ from Fin.ext (show j.val = k - 1 by omega), hdot_km1,
        zero_add]
  have hf_km2 : f ⟨k - 2, by omega⟩ = false := by
    refine boolToZMod2.injective ?_
    change boolToZMod2 (boolDot (s.matrix ⟨k - 2, by omega⟩) ((vecEquiv b).symm v) +
      s.shift ⟨k - 2, by omega⟩) = boolToZMod2 false
    rw [map_add, boolToZMod2_boolDot, RingEquiv.apply_symm_apply, hdot_km2, hs.2.2.1]
    decide
  have hval_eq : (affineBitHash b s ((vecEquiv b).symm v)).val =
      highBitsSum s.shift (k - 1) + lowBitsSum f (k - 2) := by
    change (ofBits f).val = highBitsSum s.shift (k - 1) + lowBitsSum f (k - 2)
    rw [ofBits_val_eq_high_add_low f (k - 1)]
    have hhi : highBitsSum f (k - 1) = highBitsSum s.shift (k - 1) :=
      Finset.sum_congr rfl fun j hj => by rw [hf_high j (Finset.mem_filter.mp hj).2]
    have hlo : lowBitsSum f (k - 1) = lowBitsSum f (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, lowBitsSum_succ f (by omega), hf_km2]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hhi, hlo]
  have hrem_lt : lowBitsSum f (k - 2) < 2 ^ (k - 2) := lowBitsSum_lt f (by omega)
  refine ⟨hmem_keys, Finset.mem_image.mpr ⟨lowBitsSum f (k - 2), Finset.mem_range.mpr hrem_lt, ?_⟩⟩
  ext
  simp only [cyclicSlot, hval_eq]
  have hbd := highBitsSum_add_pow_le s.shift (t := k - 1) (by omega)
  have hpow : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

private lemma badEvent_overflow_count {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s) :
    let start : Fin (2 ^ b) := ⟨highBitsSum s.shift (k - 1), by
      have hbd := highBitsSum_add_pow_le s.shift (t := k - 1) (by omega)
      have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
      omega⟩
    let I := (Finset.range (2 ^ (k - 2))).image (cyclicSlot (2 ^ b) start)
    2 ^ (k - 2) + 2 ^ (k - 3) ≤
      (((threeQuarterKeyList b (by omega)).map (affineBitHash b s)).filter
        fun h => decide (h ∈ I)).length := by
  classical
  let rows := Fin.append (e01 b (by omega)) (badRows b k hk4 hkb s.matrix)
  let φ := (Matrix.of rows).mulVecLin
  have hsurj : Function.Surjective φ :=
    LinearIndependent.mulVec_surjective (M := Matrix.of rows) hs.1
  have hfib_card : ∀ target : Fin (2 + (b - k + 1)) → ZMod 2,
      (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = target).card = 2 ^ (k - 3) := by
    intro target
    have h := AddMonoidHom.card_filter_eq_mul_card_of_surjective φ hsurj target
    have hdom : Fintype.card (Fin b → ZMod 2) = 2 ^ b := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcod : Fintype.card (Fin (2 + (b - k + 1)) → ZMod 2) = 2 ^ (b - k + 3) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      congr 1
      omega
    rw [hdom, hcod] at h
    have hmul : 2 ^ (k - 3) * 2 ^ (b - k + 3) = 2 ^ b := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [← hmul] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h
  let F1 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k 1 0
  let F2 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k 0 1
  let F3 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k 1 1
  have hdisj : ∀ {a₁ b₁ a₂ b₂ : ZMod 2}, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      Disjoint (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k a₁ b₁)
        (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    have heq := (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
    rcases hne with ha | hb'
    · exact ha (by
        simpa only [badTarget, Fin.append_left, Matrix.cons_val_zero] using
          congrFun heq (Fin.castAdd (b - k + 1) 0))
    · exact hb' (by
        simpa only [badTarget, Fin.append_left, Matrix.cons_val_one, Matrix.cons_val_zero] using
          congrFun heq (Fin.castAdd (b - k + 1) 1))
  have hdisj12 : Disjoint F1 F2 := hdisj (Or.inl one_ne_zero)
  have hdisj13 : Disjoint F1 F3 := hdisj (Or.inr zero_ne_one)
  have hdisj23 : Disjoint F2 F3 := hdisj (Or.inl zero_ne_one)
  let GoodV := F1 ∪ F2 ∪ F3
  have hGoodV_card : GoodV.card = 3 * 2 ^ (k - 3) := by
    have h1 : F1.card = 2 ^ (k - 3) := hfib_card (badTarget b k 1 0)
    have h2 : F2.card = 2 ^ (k - 3) := hfib_card (badTarget b k 0 1)
    have h3 : F3.card = 2 ^ (k - 3) := hfib_card (badTarget b k 1 1)
    finset_card
  intro start I
  let keys := threeQuarterKeyList b (by omega)
  have hflt_map : ((keys.map (affineBitHash b s)).filter fun h => decide (h ∈ I)).length =
      (keys.filter fun x => decide (affineBitHash b s x ∈ I)).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [hflt_map, ← List.toFinset_card_of_nodup ((threeQuarterKeyList_spec b (by omega)).1.filter _)]
  have hsub : GoodV.image (vecEquiv b).symm ⊆
      (keys.filter fun x => decide (affineBitHash b s x ∈ I)).toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rcases Finset.mem_union.mp hv with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact badEvent_vector_in_interval hb hk4 hkb hs (Or.inl rfl)
          (fun i => congrFun (Finset.mem_filter.mp hv1).2 i)
      · exact badEvent_vector_in_interval hb hk4 hkb hs (Or.inr rfl)
          (fun i => congrFun (Finset.mem_filter.mp hv2).2 i)
    · exact badEvent_vector_in_interval hb hk4 hkb hs (Or.inl rfl)
        (fun i => congrFun (Finset.mem_filter.mp hv3).2 i)
  have hcard_img : (GoodV.image (vecEquiv b).symm).card = 3 * 2 ^ (k - 3) := by
    rw [Finset.card_image_of_injective GoodV (vecEquiv b).symm.injective, hGoodV_card]
  have h3 : 2 ^ (k - 2) + 2 ^ (k - 3) = 3 * 2 ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ]
    ring
  rw [h3, ← hcard_img]
  exact Finset.card_le_card hsub

private lemma probes_ge_on_badEvent {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s) :
    2 ^ (k - 4) + 1 ≤
      linearProbingProbes (2 ^ b) (affineBitHash b s)
        (threeQuarterKeyList b (by omega)) (zeroKey b) := by
  let L : ℕ := highBitsSum s.shift (k - 1)
  have hL_bound : L + 2 ^ (k - 1) ≤ 2 ^ b := highBitsSum_add_pow_le s.shift (by omega)
  let start : Fin (2 ^ b) := ⟨L, by
    have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
    omega⟩
  have hzero_hash : affineBitHash b s (zeroKey b) = ofBits s.shift := by
    unfold affineBitHash
    congr 1
    ext j
    have hdot0 : boolDot (s.matrix j) (zeroKey b) = false := by
      rw [boolDot_eq_dotProduct]
      exact dotProduct_zero (s.matrix j)
    rw [hdot0, Bool.false_xor]
  let r0 := lowBitsSum s.shift (k - 4)
  have hr0_lt : r0 < 2 ^ (k - 4) := lowBitsSum_lt s.shift (by omega)
  have hzero_val : (affineBitHash b s (zeroKey b)).val = L + 2 ^ (k - 2) + r0 := by
    rw [hzero_hash, ofBits_val_eq_high_add_low s.shift (k - 1)]
    have hlo : lowBitsSum s.shift (k - 1) = 2 ^ (k - 2) + r0 := by
      rw [show k - 1 = (k - 2) + 1 by omega, lowBitsSum_succ s.shift (by omega), hs.2.2.1,
        show k - 2 = (k - 3) + 1 by omega, lowBitsSum_succ s.shift (by omega), hs.2.2.2.1,
        show k - 3 = (k - 4) + 1 by omega, lowBitsSum_succ s.shift (by omega), hs.2.2.2.2]
      simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      rfl
    rw [hlo, Nat.add_assoc]
  have hzero_slot :
      affineBitHash b s (zeroKey b) = cyclicSlot (2 ^ b) start (2 ^ (k - 2) + r0) := by
    ext
    simp only [cyclicSlot, start, hzero_val, ← Nat.add_assoc]
    have h1 : 2 ^ (k - 2) + 2 ^ (k - 4) ≤ 2 ^ (k - 1) := by
      rw [show k - 1 = (k - 4) + 3 by omega, show k - 2 = (k - 4) + 2 by omega,
        Nat.pow_add, Nat.pow_add]
      omega
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hover := badEvent_overflow_count hb hk4 hkb hs
  have hocc_run : ∀ t < 2 ^ (k - 4),
      cyclicSlot (2 ^ b) (affineBitHash b s (zeroKey b)) t ∈
        linearProbeOccupiedList (2 ^ b)
          ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)) := by
    intro t ht
    rw [hzero_slot, ← cyclicSlot_add, Nat.add_assoc]
    have hrt : r0 + t < 2 ^ (k - 3) := by
      rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ]
      omega
    exact mem_linearProbeOccupiedList_of_overflow (2 ^ b) _ start hover hrt
  have hskip : 2 ^ (k - 4) ≤ skipOccupiedAux (2 ^ b)
      (linearProbeOccupiedList (2 ^ b)
        ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)))
      (affineBitHash b s (zeroKey b)) (2 ^ b) 0 :=
    le_skipOccupiedAux_of_forall_mem (2 ^ b) _ _
      (Nat.pow_le_pow_right (by omega) (by omega)) hocc_run
  unfold linearProbingProbes
  exact Nat.add_le_add_right hskip 1

/-- **`3`-Wise Independent Linear Probing `Ω(log₂ m)` Lower Bound** (cf. [PatrascuThorup2010],
sharpness counterpart to [PaghPaghRuzic2009]): for every `b ≥ 4` (`m = 2 ^ b`,
`n = 3 * 2 ^ (b - 2)`), the average unsuccessful probe count of `zeroKey b` under
`affineBitHash b` is at least `1 + (b - 3) / 256`. -/
theorem affineBitHash_linearProbing_omega_log (b : ℕ) (hb : 4 ≤ b) :
    (256 + (b - 3)) * Fintype.card (AffineSeed b) ≤
      256 * ∑ s : AffineSeed b,
        linearProbingProbes (2 ^ b) (affineBitHash b s)
          (threeQuarterKeyList b (by omega)) (zeroKey b) := by
  classical
  let probes : AffineSeed b → ℕ := fun s =>
    linearProbingProbes (2 ^ b) (affineBitHash b s)
      (threeQuarterKeyList b (by omega)) (zeroKey b)
  let extra : AffineSeed b → ℕ := fun s =>
    skipOccupiedAux (2 ^ b)
      (linearProbeOccupiedList (2 ^ b)
        ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)))
      (affineBitHash b s (zeroKey b)) (2 ^ b) 0
  have hsplit : ∑ s : AffineSeed b, probes s =
      Fintype.card (AffineSeed b) + ∑ s : AffineSeed b, extra s := by
    have heq : ∀ s : AffineSeed b, probes s = 1 + extra s := fun s => by
      simp only [probes, extra, linearProbingProbes]; omega
    rw [Finset.sum_congr rfl (fun s _ => heq s), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.mul_one]
  let F : ℕ → Finset (AffineSeed b) := fun k =>
    if h : 4 ≤ k ∧ k ≤ b then
      Finset.univ.filter fun s : AffineSeed b => InBadEvent b k h.1 h.2 s
    else ∅
  have hdisj : (Finset.Icc 4 b : Set ℕ).PairwiseDisjoint F := by
    intro k₁ hk₁ k₂ hk₂ hne
    have h1 : 4 ≤ k₁ ∧ k₁ ≤ b := Finset.mem_Icc.mp hk₁
    have h2 : 4 ≤ k₂ ∧ k₂ ≤ b := Finset.mem_Icc.mp hk₂
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
    simp only [F, h1, h2, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      at hs₁ hs₂
    by_cases hlt : k₁ < k₂
    · exact inBadEvent_disjoint h1.1 h1.2 h2.1 h2.2 hlt s ⟨hs₁, hs₂⟩
    · exact inBadEvent_disjoint h2.1 h2.2 h1.1 h1.2 (by omega) s ⟨hs₂, hs₁⟩
  have hsum_extra : ∑ k ∈ Finset.Icc 4 b, ∑ s ∈ F k, extra s ≤ ∑ s : AffineSeed b, extra s := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hterm : ∀ k ∈ Finset.Icc 4 b,
      Fintype.card (AffineSeed b) ≤ 256 * ∑ s ∈ F k, extra s := by
    intro k hk
    have hk' : 4 ≤ k ∧ k ≤ b := Finset.mem_Icc.mp hk
    have hle_each : ∀ s ∈ F k, 2 ^ (k - 4) ≤ extra s := by
      intro s hs
      simp only [F, hk', and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hp := probes_ge_on_badEvent hb hk'.1 hk'.2 hs
      unfold linearProbingProbes at hp
      exact Nat.le_of_add_le_add_right hp
    have hsum_k : (F k).card * 2 ^ (k - 4) ≤ ∑ s ∈ F k, extra s := by
      calc
        (F k).card * 2 ^ (k - 4) = ∑ _s ∈ F k, 2 ^ (k - 4) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ F k, extra s := Finset.sum_le_sum hle_each
    have hcard_k : Fintype.card (AffineSeed b) ≤ 2 ^ (k + 4) * (F k).card := by
      simpa only [F, hk', and_self, ↓reduceDIte] using card_badEvent_ge hb hk'.1 hk'.2
    have hpow8 : 256 * 2 ^ (k - 4) = 2 ^ (k + 4) := by
      have h256 : 256 = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_add]
      congr 1; omega
    calc
      Fintype.card (AffineSeed b) ≤ 2 ^ (k + 4) * (F k).card := hcard_k
      _ = 256 * ((F k).card * 2 ^ (k - 4)) := by rw [← hpow8]; ring
      _ ≤ 256 * ∑ s ∈ F k, extra s := Nat.mul_le_mul_left 256 hsum_k
  have hsum_all : (b - 3) * Fintype.card (AffineSeed b) ≤ 256 * ∑ s : AffineSeed b, extra s := by
    calc
      (b - 3) * Fintype.card (AffineSeed b) =
          ∑ _k ∈ Finset.Icc 4 b, Fintype.card (AffineSeed b) := by
        have hIcc_card : (Finset.Icc 4 b).card = b - 3 := by
          rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, hIcc_card, smul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 4 b, 256 * ∑ s ∈ F k, extra s := Finset.sum_le_sum hterm
      _ = 256 * ∑ k ∈ Finset.Icc 4 b, ∑ s ∈ F k, extra s := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * ∑ s : AffineSeed b, extra s := Nat.mul_le_mul_left 256 hsum_extra
  rw [hsplit, Nat.mul_add]
  linarith

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
