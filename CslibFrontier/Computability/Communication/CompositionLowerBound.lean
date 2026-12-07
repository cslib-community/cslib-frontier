/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Partition
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Foundations.Data.Hamming
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Search-Relation Rectangle Tiling, Khrapchenko Tiling Bounds, and Sequential Composition

This file provides reusable search-relation communication infrastructure:

1. **Sequential protocol composition (`relCompose`, `Protocol.relCompose`)**: composes protocols
   for an outer search relation `R` and inner search relation `S` sequentially via `Protocol.bind`
   and `Protocol.comap`, giving the additive depth upper bound `ecomplexity_relCompose_le` and the
   multiplicative leaf-count bound `Protocol.leafCount_relCompose_le`.
   Because `relCompose` omits any cross-level Karchmer–Raz–Wigderson (KRW) consistency promise,
   it serves here as a sequential upper-bound combinator.
2. **Search-relation rectangle tiling (`RectanglePartition.Solves`, `relTilingNumber`)**: lifts
   canonical `Communication.Solves` to `RectanglePartition`s and relates minimum tiling size to
   protocol depth (`clog_le_ecomplexity_of_relTilingNumber`).
3. **Khrapchenko rectangle-tiling lower bound (`khrapchenko_le_size_of_solves_differsAt`,
   `khrapchenko_mul_le_size_of_solves_differsAt`)** [Khrapchenko1971b]: Cauchy–Schwarz bound
   `#(hammingEdges U V) ^ 2 ≤ #U * #V * P.size` for any rectangle partition solving `DiffersAt`.

> **Scope note:** Despite the module name, this file proves the sequential *upper* bound
> (`ecomplexity_relCompose_le`) for `relCompose` together with Khrapchenko rectangle-tiling *lower*
> bounds for `DiffersAt`; it does not prove a KRW composition lower bound (cf.
> `CslibFrontier.Computability.Circuit.Boolean.Formula.KRW`,
> `CslibFrontier.Computability.Circuit.KarchmerWigdersonComposition`, and
> `CslibFrontier.Computability.Circuit.Boolean.Khrapchenko`).

## Main definitions

* `Cslib.Communication.relCompose`: sequential product-relation composition (without cross-level
  KRW consistency).
* `Cslib.Communication.Protocol.relCompose`: sequential composition of protocols for `R` and `S`.
* `Cslib.Communication.RectanglePartition.Solves` and `Cslib.Communication.relTilingNumber`:
  soundness of a rectangle partition for a search relation `R` on `A × B` (via canonical
  `Communication.Solves`) and the minimum partition size.

## Main results

* `Cslib.Communication.ecomplexity_relCompose_le`: constructive additive upper bound
  `ecomplexity (relCompose R S) ≤ ecomplexity R + ecomplexity S`.
* `Cslib.Communication.clog_le_ecomplexity_of_relTilingNumber`: logarithmic tiling lower bound on
  deterministic communication complexity.
* `Cslib.Communication.khrapchenko_le_size_of_solves_differsAt` and
  `Cslib.Communication.khrapchenko_mul_le_size_of_solves_differsAt`: Khrapchenko's lower bound
  for arbitrary rectangle partitions solving `DiffersAt` [Khrapchenko1971b].

## References

* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Finset
open Cslib.BitString

section RelCompose

variable {X₀ Y₀ X₁ Y₁ ι κ : Type*}

/-- Product-relation composition of two communication search relations `R` and `S` (without any
cross-level KRW consistency promise): Alice receives `(u, x) : X₀ × (ι → X₁)`, Bob receives
`(v, y) : Y₀ × (ι → Y₁)`, and a valid output `(i, j) : ι × κ` must satisfy both `R u v i` and
`S (x i) (y i) j`. -/
def relCompose (R : X₀ → Y₀ → ι → Prop) (S : X₁ → Y₁ → κ → Prop) :
    (X₀ × (ι → X₁)) → (Y₀ × (ι → Y₁)) → (ι × κ) → Prop :=
  fun u v ans => R u.1 v.1 ans.1 ∧ S (u.2 ans.1) (v.2 ans.1) ans.2

@[simp] theorem relCompose_iff {R : X₀ → Y₀ → ι → Prop} {S : X₁ → Y₁ → κ → Prop}
    {u : X₀ × (ι → X₁)} {v : Y₀ × (ι → Y₁)} {ans : ι × κ} :
    relCompose R S u v ans ↔ R u.1 v.1 ans.1 ∧ S (u.2 ans.1) (v.2 ans.1) ans.2 :=
  Iff.rfl

/-- Composes a protocol `p` for `R` with a protocol `q` for `S` sequentially using `Protocol.bind`
and `Protocol.comap`. -/
def Protocol.relCompose (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ) :
    Protocol (X₀ × (ι → X₁)) (Y₀ × (ι → Y₁)) (ι × κ) :=
  (p.comap Prod.fst Prod.fst).bind fun i =>
    (q.comap (fun u => u.2 i) (fun v => v.2 i)).map (i, ·)

@[simp] theorem Protocol.run_relCompose (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ)
    (u : X₀ × (ι → X₁)) (v : Y₀ × (ι → Y₁)) :
    (p.relCompose q).run u v =
      (p.run u.1 v.1, q.run (u.2 (p.run u.1 v.1)) (v.2 (p.run u.1 v.1))) := by
  simp only [Protocol.relCompose, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]

theorem Protocol.depth_relCompose_le (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ) :
    (p.relCompose q).depth ≤ p.depth + q.depth := by
  have h1 : (p.relCompose q).depth ≤ (p.comap Prod.fst Prod.fst).depth + q.depth :=
    Protocol.depth_bind_le fun _ => by rw [Protocol.depth_map, Protocol.depth_comap]
  simpa only [Protocol.depth_comap] using h1

/-- Sequential protocol composition multiplies the leaf count by at most `q.leafCount`. -/
theorem Protocol.leafCount_relCompose_le (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ) :
    (p.relCompose q).leafCount ≤ p.leafCount * q.leafCount := by
  induction p with
  | output i =>
    simp only [Protocol.relCompose, Protocol.comap, Protocol.bind, Protocol.leafCount_map,
      Protocol.leafCount_comap, Protocol.leafCount_output, one_mul, le_rfl]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.relCompose, Protocol.comap, Protocol.bind, Protocol.leafCount_alice,
      Protocol.leafCount_bob, Nat.add_mul] at ih₀ ih₁ ⊢
    exact Nat.add_le_add ih₀ ih₁

theorem Protocol.Solves.relCompose {R : X₀ → Y₀ → ι → Prop} {S : X₁ → Y₁ → κ → Prop}
    {A : Set X₀} {B : Set Y₀} {C : Set X₁} {D : Set Y₁}
    {p : Protocol X₀ Y₀ ι} {q : Protocol X₁ Y₁ κ}
    (hp : p.Solves R A B) (hq : q.Solves S C D) :
    (p.relCompose q).Solves (Cslib.Communication.relCompose R S)
      (A ×ˢ {x | ∀ i, x i ∈ C}) (B ×ˢ {y | ∀ i, y i ∈ D}) := by
  intro u hu v hv
  simp only [Protocol.relCompose, Protocol.run_bind, Protocol.run_map, Protocol.run_comap,
    relCompose_iff]
  exact ⟨hp u.1 hu.1 v.1 hv.1, hq (u.2 _) (hu.2 _) (v.2 _) (hv.2 _)⟩

theorem Protocol.Solves.relCompose_univ {R : X₀ → Y₀ → ι → Prop} {S : X₁ → Y₁ → κ → Prop}
    {A : Set X₀} {B : Set Y₀} {p : Protocol X₀ Y₀ ι} {q : Protocol X₁ Y₁ κ}
    (hp : p.Solves R A B) (hq : q.Solves S Set.univ Set.univ) :
    (p.relCompose q).Solves (Cslib.Communication.relCompose R S)
      (A ×ˢ Set.univ) (B ×ˢ Set.univ) := by
  have h := hp.relCompose hq
  have hu : {x : ι → X₁ | ∀ i, x i ∈ (Set.univ : Set X₁)} = Set.univ := by
    ext x; simp
  have hv : {y : ι → Y₁ | ∀ i, y i ∈ (Set.univ : Set Y₁)} = Set.univ := by
    ext y; simp
  simpa only [hu, hv] using h

/-- **Additive Composition Upper Bound**: deterministic communication complexity is at most
additive under sequential protocol composition `relCompose`. -/
theorem ecomplexity_relCompose_le (R : X₀ → Y₀ → ι → Prop) (S : X₁ → Y₁ → κ → Prop)
    (A : Set X₀) (B : Set Y₀) (C : Set X₁) (D : Set Y₁) :
    Protocol.ecomplexity (relCompose R S) (A ×ˢ {x | ∀ i, x i ∈ C}) (B ×ˢ {y | ∀ i, y i ∈ D}) ≤
      Protocol.ecomplexity R A B + Protocol.ecomplexity S C D := by
  conv_rhs => rw [Protocol.ecomplexity, Protocol.ecomplexity]
  rw [ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun ⟨q, hq⟩ => ?_
  refine (Protocol.ecomplexity_le_depth (hp.relCompose hq)).trans ?_
  exact_mod_cast p.depth_relCompose_le q

end RelCompose

section Tiling

/-- Soundness of a `RectanglePartition` for a search relation `R` on `A × B`, defined via
canonical `Communication.Solves P.run R A B` (matching `Protocol.Solves`). -/
def RectanglePartition.Solves {X Y Z : Type*} (P : RectanglePartition X Y Z)
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : Prop :=
  Communication.Solves P.run R A B

/-- Piece-wise characterization of `RectanglePartition.Solves`: each piece's label is a valid
answer on every pair `(x, y) ∈ (A ∩ P.alice i) × (B ∩ P.bob i)`. -/
theorem RectanglePartition.solves_iff {X Y Z : Type*} {P : RectanglePartition X Y Z}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    P.Solves R A B ↔
      ∀ i, ∀ x ∈ A, ∀ y ∈ B, x ∈ P.alice i → y ∈ P.bob i → R x y (P.output i) := by
  refine ⟨fun h i x hx y hy hA hB => ?_, fun h x hx y hy => ?_⟩
  · simpa only [P.run_eq_output hA hB] using h x hx y hy
  · exact P.run_eq_output_part x y ▸
      h (P.part x y) x hx y hy (P.part_mem x y).1 (P.part_mem x y).2

theorem Protocol.Solves.toRectanglePartition {X Y Z : Type*} {p : Protocol X Y Z}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (hp : p.Solves R A B) :
    p.toRectanglePartition.Solves R A B := by
  simpa only [RectanglePartition.Solves, Protocol.Solves, Protocol.run_toRectanglePartition]
    using hp

/-- Minimum number of disjoint monochromatic rectangles partitioning `X × Y` needed to solve
search relation `R` on `A × B`. -/
noncomputable def relTilingNumber {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ P : {P : RectanglePartition X Y Z // P.Solves R A B}, (P.val.size : ℕ∞)

/-- Lower bounds on `relTilingNumber` are exactly lower bounds on the size of every solving
rectangle partition. -/
theorem le_relTilingNumber_iff {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {c : ℕ∞} :
    c ≤ relTilingNumber R A B ↔
      ∀ P : RectanglePartition X Y Z, P.Solves R A B → c ≤ P.size := by
  simp only [relTilingNumber, le_iInf_iff, Subtype.forall]

/-- Any solving rectangle partition bounds `relTilingNumber` from above by its size. -/
theorem RectanglePartition.relTilingNumber_le {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {P : RectanglePartition X Y Z} (hP : P.Solves R A B) :
    relTilingNumber R A B ≤ P.size :=
  iInf_le (fun Q : {Q : RectanglePartition X Y Z // Q.Solves R A B} => (Q.val.size : ℕ∞)) ⟨P, hP⟩

theorem relTilingNumber_le_leafCount {X Y Z : Type*} {p : Protocol X Y Z}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (hp : p.Solves R A B) :
    relTilingNumber R A B ≤ p.leafCount :=
  iInf_le_of_le ⟨p.toRectanglePartition, hp.toRectanglePartition⟩
    (by simp only [Protocol.toRectanglePartition, le_rfl])

theorem clog_le_ecomplexity_of_relTilingNumber {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {k : ℕ} (hk : (k : ℕ∞) ≤ relTilingNumber R A B) :
    (Nat.clog 2 k : ℕ∞) ≤ Protocol.ecomplexity R A B := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => Nat.cast_le.mpr ?_
  have hk_le : k ≤ p.leafCount :=
    Nat.cast_le.mp (hk.trans (relTilingNumber_le_leafCount hp))
  exact Nat.clog_le_of_le_pow (hk_le.trans p.leafCount_le_two_pow_depth)

end Tiling

section KhrapchenkoTiling

/-- Within a monochromatic rectangle solving `DiffersAt` at coordinate `k`, each left endpoint in
`U ∩ P` determines at most one Hamming-distance-1 partner in `V ∩ Q`. -/
private theorem card_filter_hammingEdges_le_fst {m : ℕ}
    {U V : Finset (BitString m)} {P Q : Set (BitString m)} {k : Fin m}
    [DecidablePred (· ∈ P)] [DecidablePred (· ∈ Q)]
    (hdiff : ∀ u ∈ U, ∀ v ∈ V, u ∈ P → v ∈ Q → u k ≠ v k) :
    ((hammingEdges U V).filter fun e => e.1 ∈ P ∧ e.2 ∈ Q).card ≤
      (U.filter fun u => u ∈ P).card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun e he => by
    simp only [Finset.mem_filter, Finset.mem_coe] at he ⊢
    exact ⟨(mem_hammingEdges.mp he.1).1, he.2.1⟩) ?_
  rintro ⟨u₁, v₁⟩ he₁ ⟨u₂, v₂⟩ he₂ (rfl : u₁ = u₂)
  simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
  obtain ⟨hu1, hv1, hd1⟩ := mem_hammingEdges.mp he₁.1
  obtain ⟨-, hv2, hd2⟩ := mem_hammingEdges.mp he₂.1
  exact Prod.ext rfl
    ((update_not_eq_of_hammingDist_le_one hd1.le (hdiff u₁ hu1 v₁ hv1 he₁.2.1 he₁.2.2)).symm.trans
      (update_not_eq_of_hammingDist_le_one hd2.le (hdiff u₁ hu1 v₂ hv2 he₂.2.1 he₂.2.2)))

/-- Core Khrapchenko Cauchy–Schwarz edge-counting step over any active piece family `S`, using
canonical `hammingEdges U V` from `Foundations.Data.Hamming`. -/
private theorem khrapchenko_slice_bound {m : ℕ}
    {A B U V : Finset (BitString m)}
    (hUA : U ⊆ A) (hVB : V ⊆ B)
    {ι : Type*} (S : Finset ι)
    (alice : ι → Set (BitString m)) (bob : ι → Set (BitString m)) (out : ι → Fin m)
    (hpart : ∀ u ∈ U, ∀ v ∈ V, ∃ r ∈ S, (u ∈ alice r ∧ v ∈ bob r) ∧
      ∀ r' ∈ S, u ∈ alice r' ∧ v ∈ bob r' → r' = r)
    (hsol : ∀ r ∈ S, ∀ u ∈ (A : Set (BitString m)), ∀ v ∈ (B : Set (BitString m)),
      u ∈ alice r → v ∈ bob r → u (out r) ≠ v (out r)) :
    #(hammingEdges U V) ^ 2 ≤ U.card * V.card * S.card := by
  classical
  let E := hammingEdges U V
  let Er (r : ι) : Finset (BitString m × BitString m) :=
    E.filter fun e => e.1 ∈ alice r ∧ e.2 ∈ bob r
  let Ur (r : ι) : Finset (BitString m) := U.filter fun u => u ∈ alice r
  let Vr (r : ι) : Finset (BitString m) := V.filter fun v => v ∈ bob r
  have hE_sum : E.card = ∑ r ∈ S, (Er r).card := by
    rw [Finset.card_eq_sum_ones]
    simp only [Er, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨heU, heV, -⟩ := mem_hammingEdges.mp he
    obtain ⟨r₀, hr₀S, hr₀, huniq⟩ := hpart e.1 heU e.2 heV
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀]
    · intro r hr hne
      have hnot : ¬ (e.1 ∈ alice r ∧ e.2 ∈ bob r) := fun h => hne (huniq r hr h)
      simp [hnot]
    · intro hnot
      exact absurd hr₀S hnot
  have hEr_le_U : ∀ r ∈ S, (Er r).card ≤ (Ur r).card := fun r hrS =>
    card_filter_hammingEdges_le_fst fun u hu v hv => hsol r hrS u (hUA hu) v (hVB hv)
  have hEr_le_V : ∀ r ∈ S, (Er r).card ≤ (Vr r).card := fun r hrS => by
    have hswap : (Er r).card =
        ((hammingEdges V U).filter fun e => e.1 ∈ bob r ∧ e.2 ∈ alice r).card :=
      Finset.card_bij (fun e _ => e.swap)
        (fun e he => by
          simp only [Er, Finset.mem_filter] at he ⊢
          obtain ⟨hu, hv, hd⟩ := mem_hammingEdges.mp he.1
          exact ⟨mem_hammingEdges.mpr ⟨hv, hu, by rwa [hammingDist_comm]⟩, he.2.2, he.2.1⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun e he => by
          simp only [Finset.mem_filter] at he
          obtain ⟨hv, hu, hd⟩ := mem_hammingEdges.mp he.1
          exact ⟨e.swap, Finset.mem_filter.mpr
            ⟨mem_hammingEdges.mpr ⟨hu, hv, by rwa [hammingDist_comm]⟩, he.2.2, he.2.1⟩,
            Prod.swap_swap e⟩)
    rw [hswap]
    exact card_filter_hammingEdges_le_fst fun v hv u hu hvb hua =>
      (hsol r hrS u (hUA hu) v (hVB hv) hua hvb).symm
  have hdisj : ∑ r ∈ S, (Ur r).card * (Vr r).card ≤ U.card * V.card := by
    have hprod_sum : ∑ r ∈ S, (Ur r).card * (Vr r).card = ∑ r ∈ S, (Ur r ×ˢ Vr r).card :=
      Finset.sum_congr rfl fun r _ => (Finset.card_product _ _).symm
    rw [hprod_sum, ← Finset.card_product U V]
    have hdisj_sub : S.biUnion (fun r => Ur r ×ˢ Vr r) ⊆ U ×ˢ V :=
      Finset.biUnion_subset.mpr fun r _ =>
        Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hpairwise : Set.PairwiseDisjoint (S : Set ι) (fun r => Ur r ×ˢ Vr r) := by
      intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ hp₁ hp₂
      simp only [Finset.mem_product, Ur, Vr, Finset.mem_filter] at hp₁ hp₂
      obtain ⟨_, _, _, huniq⟩ := hpart u hp₁.1.1 v hp₁.2.1
      exact hne ((huniq r₁ hr₁ ⟨hp₁.1.2, hp₁.2.2⟩).trans (huniq r₂ hr₂ ⟨hp₂.1.2, hp₂.2.2⟩).symm)
    rw [← Finset.card_biUnion hpairwise]
    exact Finset.card_le_card hdisj_sub
  have hcs : ((∑ r ∈ S, ((Er r).card : ℤ)) ^ 2) ≤
      (S.card : ℤ) * ∑ r ∈ S, ((Er r).card : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := S) (f := fun r => ((Er r).card : ℤ))
  have hnat_cs : E.card ^ 2 ≤ S.card * ∑ r ∈ S, (Er r).card ^ 2 := by
    zify
    rw [hE_sum]
    simpa only [Nat.cast_sum] using hcs
  calc E.card ^ 2
      ≤ S.card * ∑ r ∈ S, (Er r).card ^ 2 := hnat_cs
    _ ≤ S.card * ∑ r ∈ S, (Ur r).card * (Vr r).card := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun r hr => ?_)
        rw [sq]
        exact Nat.mul_le_mul (hEr_le_U r hr) (hEr_le_V r hr)
    _ ≤ S.card * (U.card * V.card) := Nat.mul_le_mul_left _ hdisj
    _ = U.card * V.card * S.card := by ring

/-- **Khrapchenko Rectangle-Tiling Bound** [Khrapchenko1971b]: for any `U ⊆ A`, `V ⊆ B` in
`BitString m`, any `RectanglePartition` solving `DiffersAt` on `A × B` satisfies
`#(hammingEdges U V) ^ 2 ≤ #U * #V * P.size`. -/
theorem khrapchenko_le_size_of_solves_differsAt {m : ℕ}
    {A B U V : Finset (BitString m)} (hUA : U ⊆ A) (hVB : V ⊆ B)
    (P : RectanglePartition (BitString m) (BitString m) (Fin m))
    (hP : P.Solves DiffersAt (A : Set (BitString m)) (B : Set (BitString m))) :
    #(hammingEdges U V) ^ 2 ≤ U.card * V.card * P.size := by
  have hP' := RectanglePartition.solves_iff.mp hP
  simpa only [Finset.card_univ, Fintype.card_fin] using
    khrapchenko_slice_bound hUA hVB (Finset.univ : Finset (Fin P.size))
      P.alice P.bob P.output
      (fun u _ v _ => by
        obtain ⟨r, hr, huniq⟩ := P.partition u v
        exact ⟨r, Finset.mem_univ r, hr, fun r' _ h => huniq r' h⟩)
      (fun r _ => hP' r)

/-- Degree-based Khrapchenko bound for arbitrary `RectanglePartition`s solving `DiffersAt` on
`A × B` (counterpart to `Formula.mul_le_leafSize`) [Khrapchenko1971b]. -/
theorem khrapchenko_mul_le_size_of_solves_differsAt {m s₀ s₁ : ℕ}
    {A B U V : Finset (BitString m)} (hUA : U ⊆ A) (hVB : V ⊆ B)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (h₁ : ∀ u ∈ U, s₁ ≤ #{v ∈ V | hammingDist u v = 1})
    (h₀ : ∀ v ∈ V, s₀ ≤ #{u ∈ U | hammingDist v u = 1})
    (P : RectanglePartition (BitString m) (BitString m) (Fin m))
    (hP : P.Solves DiffersAt (A : Set (BitString m)) (B : Set (BitString m))) :
    s₀ * s₁ ≤ P.size := by
  have e₁ : U.card * s₁ ≤ #(hammingEdges U V) := by
    simpa [card_hammingEdges_eq_sum_card_filter] using Finset.card_nsmul_le_sum U _ s₁ h₁
  have e₀ : V.card * s₀ ≤ #(hammingEdges U V) := by
    rw [card_hammingEdges_comm]
    simpa only [smul_eq_mul, card_hammingEdges_eq_sum_card_filter] using
      Finset.card_nsmul_le_sum V _ s₀ h₀
  refine Nat.le_of_mul_le_mul_left ?_
    (Nat.mul_pos (Finset.card_pos.2 hUne) (Finset.card_pos.2 hVne))
  calc U.card * V.card * (s₀ * s₁) = (V.card * s₀) * (U.card * s₁) := by ring
    _ ≤ #(hammingEdges U V) * #(hammingEdges U V) := Nat.mul_le_mul e₀ e₁
    _ = #(hammingEdges U V) ^ 2 := (sq _).symm
    _ ≤ U.card * V.card * P.size := khrapchenko_le_size_of_solves_differsAt hUA hVB P hP

end KhrapchenkoTiling

end Cslib.Communication
