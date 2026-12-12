/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Partition rank and slice-zero analytic rank of multilinear forms

This module defines partition rank (`Cslib.Tensor.HasPartitionRank`) and the mode-`j` slice-zero
finset (`Cslib.Tensor.sliceZeroFinset`) for arbitrary-order multilinear forms
`T : (∀ k : Fin d, V k) →ₘₗ[F] F` over finite-dimensional vector spaces, establishes invariance
of analytic-rank density under surjective linear pullbacks and mode changes, and proves the exact
order-`2` partition-rank bound.

In the division-free integer formulation of [Lovett2019] (equation (1)), a `d`-linear form `T`
over a finite field `F` has analytic rank at most `A` when
`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (V k.val)`.
Together with the large-field theorem of [MoshkovitzZhu2022] (arXiv:2211.05780v2, Theorem 1.6)
and finite-field base change (see issue #15021 for the full all-finite-fields Theorem 2
objective), this forms the base layer for partition-rank vs. analytic-rank bounds.

## Main definitions

* `Cslib.Tensor.HasPartitionRank`: partition rank at most `r` via proper nonempty bipartitions
  of `Fin d` into `MultilinearMap` factors.
* `Cslib.Tensor.sliceZeroFinset`: mode-`j` slice-zero finset
  `{y | ∀ v, T ((Equiv.piSplitAt j V).symm (v, y)) = 0}`.
* `Cslib.Tensor.extendTensor`: base-change extension of a coordinate multilinear form
  `T : (Fin d → Fin N → F) →ₘₗ[F] F` to any `F`-algebra `R`.

## Main results

* `Cslib.Tensor.card_sliceZeroFinset_compLinearMap_ge`,
  `Cslib.Tensor.card_sliceZeroFinset_compLinearMap_eq`,
  `Cslib.Tensor.prod_card_le_mul_card_sliceZeroFinset_compLinearMap`: behavior of slice-zero
  density under surjective linear pullbacks.
* `Cslib.Tensor.card_sliceZeroFinset_mode_symm`: analytic-rank density is independent of the
  chosen mode `j` (`Fintype.card (V j) * |Z_j(T)| = Fintype.card (V k) * |Z_k(T)|`).
* `Cslib.Tensor.hasPartitionRank_two_of_sliceZero`: exact order-`2` equivalence between
  slice-zero density and partition rank (`d = 2`, arbitrary finite field `F`).

## References

* [Lovett2019], equation (1) (analytic rank as mode slice-zero density).
* [MoshkovitzZhu2022], arXiv:2211.05780v2 (partition-rank vs. analytic-rank program; see #15021).
-/

public section

namespace Cslib.Tensor

open scoped BigOperators

/-- Partition rank at most `r` for a `d`-linear form `T : (∀ k : Fin d, V k) →ₘₗ[R] R`: `T`
decomposes as a sum of at most `r` products `A i (x|_{I i}) * B i (x|_{univ \ I i})` where each
`I i` is a nonempty proper subset of `Fin d`. -/
@[expose] def HasPartitionRank {R : Type*} [CommSemiring R] {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)]
    (r : ℕ) (T : (∀ k : Fin d, V k) →ₘₗ[R] R) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ r) (I : Fin k → Finset (Fin d))
    (A : ∀ i, (∀ j : ↥(I i), V j.val) →ₘₗ[R] R)
    (B : ∀ i, (∀ j : ↥(Finset.univ \ I i), V j.val) →ₘₗ[R] R),
    (∀ i, (I i).Nonempty ∧ (Finset.univ \ I i).Nonempty) ∧
    ∀ x, T x = ∑ i : Fin k, A i (fun j => x j.val) * B i (fun j => x j.val)

/-- Mode-`j` slice-zero finset `{y | ∀ v : V j, T ((Equiv.piSplitAt j V).symm (v, y)) = 0}`. -/
@[expose] noncomputable def sliceZeroFinset {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommMonoid (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (j : Fin d) (T : (∀ k : Fin d, V k) →ₘₗ[F] F) :
    Finset (∀ k : {k : Fin d // k ≠ j}, V k.val) :=
  open Classical in
  Finset.univ.filter fun y => ∀ v : V j, T ((Equiv.piSplitAt j V).symm (v, y)) = 0

/-- Membership characterization of `sliceZeroFinset j T`. -/
theorem mem_sliceZeroFinset_iff {F : Type*} [CommSemiring F] {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {j : Fin d} {T : (∀ k : Fin d, V k) →ₘₗ[F] F} {y : ∀ k : {k : Fin d // k ≠ j}, V k.val} :
    y ∈ sliceZeroFinset j T ↔ ∀ v : V j, T ((Equiv.piSplitAt j V).symm (v, y)) = 0 := by
  simp only [sliceZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Monotonicity of `HasPartitionRank` in the rank bound. -/
theorem HasPartitionRank.mono {R : Type*} [CommSemiring R] {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] {r₁ r₂ : ℕ}
    {T : (∀ k : Fin d, V k) →ₘₗ[R] R}
    (h : r₁ ≤ r₂) (hT : HasPartitionRank r₁ T) : HasPartitionRank r₂ T := by
  rcases hT with ⟨k, hk, I, A, B, hI, heq⟩
  exact ⟨k, hk.trans h, I, A, B, hI, heq⟩

/-- The zero multilinear form has partition rank `0`. -/
theorem HasPartitionRank.zero {R : Type*} [CommSemiring R] {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] :
    HasPartitionRank 0 (0 : (∀ k : Fin d, V k) →ₘₗ[R] R) :=
  ⟨0, le_rfl, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => by
    simp only [zero_apply, Finset.univ_eq_empty, Finset.sum_empty]⟩

/-- Pulling back a multilinear form along linear maps does not increase partition rank. -/
theorem HasPartitionRank.compLinearMap {R : Type*} [CommSemiring R] {d : ℕ}
    {V W : Fin d → Type*} [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)]
    [∀ k, AddCommMonoid (W k)] [∀ k, Module R (W k)] {r : ℕ}
    {T : (∀ k : Fin d, V k) →ₘₗ[R] R}
    (hT : HasPartitionRank r T) (f : ∀ k, W k →ₗ[R] V k) :
    HasPartitionRank r (T.compLinearMap f) := by
  rcases hT with ⟨k, hk, I, A, B, hI, heq⟩
  refine ⟨k, hk, I,
    fun i => (A i).compLinearMap fun j => f j.val,
    fun i => (B i).compLinearMap fun j => f j.val,
    hI, fun x => ?_⟩
  simpa only [MultilinearMap.compLinearMap_apply] using heq (fun j => f j (x j))

/-- For `d ≥ 2`, the zero off-`j` tuple lies in `sliceZeroFinset j T`. -/
theorem zero_mem_sliceZeroFinset {F : Type*} [CommSemiring F] {d : ℕ} (hd : 2 ≤ d)
    {V : Fin d → Type*} [∀ k, AddCommMonoid (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (j : Fin d) (T : (∀ k : Fin d, V k) →ₘₗ[F] F) :
    (0 : ∀ k : {k : Fin d // k ≠ j}, V k.val) ∈ sliceZeroFinset j T := by
  rw [mem_sliceZeroFinset_iff]
  intro v
  obtain ⟨k, hkj⟩ : ∃ k : Fin d, k ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  exact T.map_coord_zero k
    (by simp only [Equiv.piSplitAt_symm_apply, hkj, ↓reduceDIte, Pi.zero_apply])

/-- A form whose mode-`j` slice-zero finset covers all off-`j` inputs vanishes identically and
therefore has partition rank `0`. -/
theorem hasPartitionRank_zero_of_sliceZero_ge {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommMonoid (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (j : Fin d) {T : (∀ k : Fin d, V k) →ₘₗ[F] F}
    (hark : (∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) ≤ (sliceZeroFinset j T).card) :
    HasPartitionRank 0 T := by
  have huniv : sliceZeroFinset j T = Finset.univ := Finset.eq_univ_of_card _
    (le_antisymm (Finset.card_le_univ _) (by simpa only [Fintype.card_pi] using hark))
  have hT0 : T = 0 := by
    ext x
    have hy : (fun k : {k : Fin d // k ≠ j} => x k.val) ∈ sliceZeroFinset j T := by
      rw [huniv]; exact Finset.mem_univ _
    have h0 := mem_sliceZeroFinset_iff.mp hy (x j)
    have hinv : (Equiv.piSplitAt j V).symm (x j, fun k : {k : Fin d // k ≠ j} => x k.val) = x :=
      (Equiv.piSplitAt j V).left_inv x
    simpa only [hinv, zero_apply] using h0
  rw [hT0]
  exact HasPartitionRank.zero

private lemma map_piSplitAt_symm {d : ℕ} {V W : Fin d → Type*} (j : Fin d)
    (f : ∀ k, W k → V k) (w : W j) (y : ∀ k : {k : Fin d // k ≠ j}, W k.val) :
    (fun k => f k ((Equiv.piSplitAt j W).symm (w, y) k)) =
      (Equiv.piSplitAt j V).symm (f j w, fun k => f k.val (y k)) := by
  funext k
  simp only [Equiv.piSplitAt_symm_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma card_fiber_linearMap_surjective {F U U' : Type*} [CommSemiring F]
    [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup U'] [Module F U'] [Fintype U']
    (f : U →ₗ[F] U') (hf : Function.Surjective f) (y : U') :
    letI := Classical.decEq U'
    (Finset.univ.filter fun x : U => f x = y).card * Fintype.card U' = Fintype.card U := by
  classical
  have hcard_eq : ∀ z : U',
      (Finset.univ.filter fun x : U => f x = z).card =
        (Finset.univ.filter fun x : U => f x = 0).card := fun z => by
    obtain ⟨x₀, rfl⟩ := hf z
    refine Finset.card_bij (fun x _ => x - x₀) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => sub_left_inj.mp h) (fun w hw => ⟨w + x₀, ?_, add_sub_cancel_right w x₀⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub] at hx ⊢
      rw [hx, sub_self]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add] at hw ⊢
      rw [hw, zero_add]
  rw [hcard_eq y]
  have hsum : Fintype.card U = ∑ z : U', (Finset.univ.filter fun x : U => f x = z).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun z _ => (Finset.card_eq_sum_ones _).symm
  rw [hsum, Finset.sum_congr rfl fun z _ => hcard_eq z, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

private lemma card_preimage_pi_surjective {F ι : Type*} [CommSemiring F] [Fintype ι] [DecidableEq ι]
    {V W : ι → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] [∀ k, Fintype (W k)]
    (f : ∀ k, W k →ₗ[F] V k) (hf : ∀ k, Function.Surjective (f k))
    (S : Finset (∀ k, V k)) [DecidablePred (fun y : ∀ k, W k => (fun k => f k (y k)) ∈ S)] :
    (Finset.univ.filter fun y : ∀ k, W k => (fun k => f k (y k)) ∈ S).card *
        ∏ k : ι, Fintype.card (V k) =
      S.card * ∏ k : ι, Fintype.card (W k) := by
  classical
  let π : (∀ k, W k) → (∀ k, V k) := fun y k => f k (y k)
  have hfib : ∀ v : ∀ k, V k,
      (Finset.univ.filter fun y : ∀ k, W k => π y = v).card * ∏ k : ι, Fintype.card (V k) =
        ∏ k : ι, Fintype.card (W k) := fun v => by
    have hprod : (Finset.univ.filter fun y : ∀ k, W k => π y = v).card =
        ∏ k : ι, (Finset.univ.filter fun w : W k => f k w = v k).card := by
      have heq : (Finset.univ.filter fun y : ∀ k, W k => π y = v) =
          Fintype.piFinset fun k => Finset.univ.filter fun w : W k => f k w = v k := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          funext_iff, π]
      rw [heq, Fintype.card_piFinset]
    rw [hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => card_fiber_linearMap_surjective (f k) (hf k) (v k)
  change (Finset.univ.filter fun y : ∀ k, W k => π y ∈ S).card * _ = _
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := π) (t := S) (fun _ hy => (Finset.mem_filter.mp hy).2),
    Finset.sum_mul]
  have hterm : ∀ v ∈ S,
      (∑ y ∈ (Finset.univ.filter fun y => π y ∈ S) with π y = v, 1) *
          ∏ k : ι, Fintype.card (V k) =
        ∏ k : ι, Fintype.card (W k) := fun v hv => by
    have hfilt : ((Finset.univ.filter fun y => π y ∈ S).filter fun y => π y = v) =
        Finset.univ.filter fun y => π y = v := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; exact h ▸ hv
    rw [← Finset.card_eq_sum_ones, hfilt]
    exact hfib v
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Pulling back a multilinear form along linear maps surjective on all modes `k ≠ j` does not
decrease mode-`j` slice-zero density. -/
theorem card_sliceZeroFinset_compLinearMap_ge {F : Type*} [CommSemiring F] {d : ℕ}
    {V W : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] [∀ k, Fintype (W k)]
    (j : Fin d) (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (f : ∀ k, W k →ₗ[F] V k)
    (hf : ∀ k ≠ j, Function.Surjective (f k)) :
    (sliceZeroFinset j T).card * ∏ k : {k : Fin d // k ≠ j}, Fintype.card (W k.val) ≤
      (sliceZeroFinset j (T.compLinearMap f)).card *
        ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val) := by
  classical
  rw [← card_preimage_pi_surjective (fun k : {k : Fin d // k ≠ j} => f k.val)
    (fun k => hf k.val k.property) (sliceZeroFinset j T)]
  refine Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_)
  have hy' := mem_sliceZeroFinset_iff.mp (Finset.mem_filter.mp hy).2
  rw [mem_sliceZeroFinset_iff]
  intro w
  simp only [MultilinearMap.compLinearMap_apply]
  rw [map_piSplitAt_symm j (fun k => f k) w y]
  exact hy' (f j w)

/-- Pulling back a multilinear form along surjective linear maps on all modes preserves mode-`j`
slice-zero density exactly. -/
theorem card_sliceZeroFinset_compLinearMap_eq {F : Type*} [CommSemiring F] {d : ℕ}
    {V W : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] [∀ k, Fintype (W k)]
    (j : Fin d) (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (f : ∀ k, W k →ₗ[F] V k)
    (hf : ∀ k, Function.Surjective (f k)) :
    (sliceZeroFinset j (T.compLinearMap f)).card *
        ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val) =
      (sliceZeroFinset j T).card *
        ∏ k : {k : Fin d // k ≠ j}, Fintype.card (W k.val) := by
  classical
  rw [← card_preimage_pi_surjective (fun k : {k : Fin d // k ≠ j} => f k.val)
    (fun k => hf k.val) (sliceZeroFinset j T)]
  congr 2
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sliceZeroFinset_iff,
    MultilinearMap.compLinearMap_apply]
  constructor
  · intro h v
    obtain ⟨w, rfl⟩ := hf j v
    simpa only [map_piSplitAt_symm j (fun k => f k) w y] using h w
  · intro h w
    rw [map_piSplitAt_symm j (fun k => f k) w y]
    exact h (f j w)

/-- If mode-`j` slice-zero density of `T` satisfies
`∏ k ≠ j, Fintype.card (V k.val) ≤ M * (sliceZeroFinset j T).card`, then pulling back along
linear maps surjective on all modes `k ≠ j` preserves this upper bound. -/
theorem prod_card_le_mul_card_sliceZeroFinset_compLinearMap {F : Type*} [CommSemiring F] {d : ℕ}
    {V W : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] [∀ k, Fintype (W k)]
    (j : Fin d) (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (f : ∀ k, W k →ₗ[F] V k)
    (hf : ∀ k ≠ j, Function.Surjective (f k)) {M : ℕ}
    (hark : ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val) ≤
      M * (sliceZeroFinset j T).card) :
    ∏ k : {k : Fin d // k ≠ j}, Fintype.card (W k.val) ≤
      M * (sliceZeroFinset j (T.compLinearMap f)).card := by
  have hVpos : 0 < ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Fintype.card_ne_zero)
  refine Nat.le_of_mul_le_mul_left ?_ hVpos
  calc (∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
          ∏ k : {k : Fin d // k ≠ j}, Fintype.card (W k.val)
      ≤ (M * (sliceZeroFinset j T).card) *
          ∏ k : {k : Fin d // k ≠ j}, Fintype.card (W k.val) :=
        Nat.mul_le_mul_right _ hark
    _ = M * ((sliceZeroFinset j T).card *
          ∏ k : {k : Fin d // k ≠ j}, Fintype.card (W k.val)) := mul_assoc _ _ _
    _ ≤ M * ((sliceZeroFinset j (T.compLinearMap f)).card *
          ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :=
        Nat.mul_le_mul_left _ (card_sliceZeroFinset_compLinearMap_ge j T f hf)
    _ = (∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
          (M * (sliceZeroFinset j (T.compLinearMap f)).card) := by ac_rfl

private lemma prod_update_apply {R : Type*} [CommMonoid R] {d N : ℕ} [DecidableEq (Fin d)]
    (Y : Fin d → Fin N → R) (k : Fin d) (w : Fin N → R) (idx : Fin d → Fin N) :
    ∏ m : Fin d, Function.update Y k w m (idx m) =
      w (idx k) * ∏ m ∈ Finset.univ.erase k, Y m (idx m) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun m hm => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)])

/-- Scalar extension of a coordinate multilinear form `T : (Fin d → Fin N → F) →ₘₗ[F] F` to any
commutative `F`-algebra `R`, defined by expanding `T` in the standard coordinate basis. -/
def extendTensor {F R : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    {d N : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) : (Fin d → Fin N → R) →ₘₗ[R] R where
  toFun Y := ∑ idx : Fin d → Fin N,
    algebraMap F R (T fun k => Pi.single (idx k) 1) * ∏ k : Fin d, Y k (idx k)
  map_update_add' Y k u v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [prod_update_apply, prod_update_apply, prod_update_apply, Pi.add_apply, add_mul, mul_add]
  map_update_smul' Y k c u := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [prod_update_apply, prod_update_apply, Pi.smul_apply, smul_eq_mul, mul_assoc c,
      mul_left_comm]

/-- Evaluation formula for `extendTensor`. -/
theorem extendTensor_apply {F R : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    {d N : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) (Y : Fin d → Fin N → R) :
    extendTensor (R := R) T Y =
      ∑ idx : Fin d → Fin N,
        algebraMap F R (T fun k => Pi.single (idx k) 1) * ∏ k : Fin d, Y k (idx k) := by
  rfl

/-- `extendTensor` commutes with `F`-algebra homomorphisms. -/
theorem extendTensor_map {F R S : Type*} [CommSemiring F] [CommSemiring R] [CommSemiring S]
    [Algebra F R] [Algebra F S] {d N : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) (φ : R →ₐ[F] S)
    (Y : Fin d → Fin N → R) :
    φ (extendTensor T Y) = extendTensor T (fun k i => φ (Y k i)) := by
  simp only [extendTensor_apply, map_sum, map_mul, map_prod, AlgHom.commutes]

/-- Extending a coordinate multilinear form to its own base ring recovers the original form. -/
theorem extendTensor_self {F : Type*} [CommSemiring F] {d N : ℕ}
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (x : Fin d → Fin N → F) :
    extendTensor (R := F) T x = T x := by
  have hx : x = fun k => ∑ i : Fin N, x k i • Pi.single i (1 : F) :=
    funext fun k => pi_eq_sum_univ' (x k)
  conv_rhs => rw [hx, T.map_sum_finset]
  simp only [extendTensor_apply, Algebra.algebraMap_self, RingHom.id_apply, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [T.map_smul_univ, smul_eq_mul, mul_comm]
  simp only [RingHom.id_apply]

/-- Every finite family of finite-dimensional `F`-vector spaces `V : Fin d → Type*` is a direct
summand of a uniform coordinate space `Fin N → F`, via surjective linear projections admitting
linear right inverses. -/
theorem exists_fin_surjective_section {F : Type*} [Field F] {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Module.Finite F (V k)] :
    ∃ (N : ℕ) (proj : ∀ k, (Fin N → F) →ₗ[F] V k) (incl : ∀ k, V k →ₗ[F] (Fin N → F)),
      ∀ k, Function.RightInverse (incl k) (proj k) := by
  let N : ℕ := Finset.univ.sup fun k : Fin d => Module.finrank F (V k)
  have hle : ∀ k : Fin d, Module.finrank F (V k) ≤ N := fun k =>
    Finset.le_sup (f := fun k : Fin d => Module.finrank F (V k)) (Finset.mem_univ k)
  let b : ∀ k, Module.Basis (Fin (Module.finrank F (V k))) F (V k) := fun k =>
    Module.finBasis F (V k)
  let proj : ∀ k, (Fin N → F) →ₗ[F] V k := fun k =>
    (b k).equivFun.symm.toLinearMap.comp
      ({ toFun := fun u i => u (Fin.castLE (hle k) i)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        (Fin N → F) →ₗ[F] (Fin (Module.finrank F (V k)) → F))
  let incl : ∀ k, V k →ₗ[F] (Fin N → F) := fun k =>
    { toFun := fun v j =>
        if hj : j.val < Module.finrank F (V k) then (b k).equivFun v ⟨j.val, hj⟩ else 0
      map_add' := fun v₁ v₂ => funext fun j => by
        simp only [Pi.add_apply]
        split_ifs with hj
        · simp only [map_add, Pi.add_apply]
        · simp only [add_zero]
      map_smul' := fun c v => funext fun j => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with hj
        · simp only [map_smul, Pi.smul_apply]
        · simp only [smul_zero] }
  refine ⟨N, proj, incl, fun k v => ?_⟩
  change (b k).equivFun.symm (fun i =>
    if hj : i.val < Module.finrank F (V k) then (b k).equivFun v ⟨i.val, hj⟩ else 0) = v
  have hfun : (fun i : Fin (Module.finrank F (V k)) =>
      if hj : i.val < Module.finrank F (V k) then (b k).equivFun v ⟨i.val, hj⟩ else 0) =
      (b k).equivFun v := funext fun i => by simp only [i.isLt, ↓reduceDIte]
  rw [hfun, LinearEquiv.symm_apply_apply]

private def twoModeInsert {d : ℕ} {V : Fin d → Type*} {a b : Fin d}
    (u : ∀ m : {m : Fin d // m ≠ a ∧ m ≠ b}, V m.val) (va : V a) (vb : V b) :
    ∀ m : Fin d, V m := fun m =>
  if h1 : m = a then h1 ▸ va
  else if h2 : m = b then h2 ▸ vb
  else u ⟨m, h1, h2⟩

private def twoModeLinear {F : Type*} [CommSemiring F] {d : ℕ} {V : Fin d → Type*}
    [∀ m, AddCommMonoid (V m)] [∀ m, Module F (V m)] {a b : Fin d} (hab : a ≠ b)
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (u : ∀ m : {m : Fin d // m ≠ a ∧ m ≠ b}, V m.val) :
    V b →ₗ[F] Module.Dual F (V a) where
  toFun vb :=
    { toFun := fun va => T (twoModeInsert u va vb)
      map_add' := fun x y => by
        have h : ∀ w, twoModeInsert u w vb = Function.update (twoModeInsert u 0 vb) a w := fun w =>
          funext fun m => by
            by_cases h1 : m = a
            · subst h1; simp only [twoModeInsert, ↓reduceDIte, Function.update_self]
            · simp only [Function.update_of_ne h1, twoModeInsert, h1, ↓reduceDIte]
        rw [h (x + y), h x, h y, T.map_update_add]
      map_smul' := fun c x => by
        have h : ∀ w, twoModeInsert u w vb = Function.update (twoModeInsert u 0 vb) a w := fun w =>
          funext fun m => by
            by_cases h1 : m = a
            · subst h1; simp only [twoModeInsert, ↓reduceDIte, Function.update_self]
            · simp only [Function.update_of_ne h1, twoModeInsert, h1, ↓reduceDIte]
        rw [h (c • x), h x, T.map_update_smul, RingHom.id_apply, smul_eq_mul] }
  map_add' x y := LinearMap.ext fun va => by
    have h : ∀ w, twoModeInsert u va w = Function.update (twoModeInsert u va 0) b w := fun w =>
      funext fun m => by
        by_cases h2 : m = b
        · subst h2; simp only [twoModeInsert, Ne.symm hab, ↓reduceDIte, Function.update_self]
        · simp only [Function.update_of_ne h2, twoModeInsert, h2, ↓reduceDIte]
    change T (twoModeInsert u va (x + y)) = T (twoModeInsert u va x) + T (twoModeInsert u va y)
    rw [h (x + y), h x, h y, T.map_update_add]
  map_smul' c x := LinearMap.ext fun va => by
    have h : ∀ w, twoModeInsert u va w = Function.update (twoModeInsert u va 0) b w := fun w =>
      funext fun m => by
        by_cases h2 : m = b
        · subst h2; simp only [twoModeInsert, Ne.symm hab, ↓reduceDIte, Function.update_self]
        · simp only [Function.update_of_ne h2, twoModeInsert, h2, ↓reduceDIte]
    change T (twoModeInsert u va (c • x)) = c * T (twoModeInsert u va x)
    rw [h (c • x), h x, T.map_update_smul, RingHom.id_apply, smul_eq_mul]

private lemma card_sliceZeroFinset_eq_sum_ker {F : Type*} [CommSemiring F] {d : ℕ}
    {V : Fin d → Type*} [∀ m, AddCommMonoid (V m)] [∀ m, Module F (V m)] [∀ m, Fintype (V m)]
    {a b : Fin d} (hab : a ≠ b) (T : (∀ k : Fin d, V k) →ₘₗ[F] F) :
    (sliceZeroFinset a T).card =
      ∑ u : ∀ m : {m : Fin d // m ≠ a ∧ m ≠ b}, V m.val,
        Nat.card (LinearMap.ker (twoModeLinear hab T u)) := by
  classical
  let Rest := ∀ m : {m : Fin d // m ≠ a ∧ m ≠ b}, V m.val
  let e : (∀ m : {m : Fin d // m ≠ a}, V m.val) ≃ Rest × V b :=
    { toFun := fun y => (fun m => y ⟨m.val, m.property.1⟩, y ⟨b, Ne.symm hab⟩)
      invFun := fun p m => if h : m.val = b then h ▸ p.2 else p.1 ⟨m.val, m.property, h⟩
      left_inv := fun y => funext fun ⟨m, hm⟩ => by
        by_cases h : m = b
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]
      right_inv := fun p => Prod.ext
        (funext fun m => by simp only [m.property.2, ↓reduceDIte])
        (by simp only [↓reduceDIte]) }
  have hsplit : ∀ (p : Rest × V b) (va : V a),
      (Equiv.piSplitAt a V).symm (va, e.symm p) = twoModeInsert p.1 va p.2 := fun p va => by
    funext m
    simp only [Equiv.piSplitAt_symm_apply, twoModeInsert]
    by_cases h1 : m = a
    · subst h1; simp only [↓reduceDIte]
    · by_cases h2 : m = b
      · subst h2; simp only [h1, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
      · simp only [h1, h2, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
  have hbij : (sliceZeroFinset a T).card =
      (Finset.univ.filter fun p : Rest × V b =>
        p.2 ∈ LinearMap.ker (twoModeLinear hab T p.1)).card := by
    refine Finset.card_bij (fun y _ => e y) (fun y hy => ?_) (fun _ _ _ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
    · refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, LinearMap.mem_ker.mpr (LinearMap.ext fun va => ?_)⟩
      change T (twoModeInsert (e y).1 va (e y).2) = 0
      have h0 := mem_sliceZeroFinset_iff.mp hy va
      simpa only [← hsplit (e y) va, Equiv.symm_apply_apply] using h0
    · rw [mem_sliceZeroFinset_iff]
      intro va
      rw [hsplit p va]
      exact congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp (Finset.mem_filter.mp hp).2)) va
  rw [hbij, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.card_eq_sum_ones, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun p => ⟨p.val.2, by
        obtain ⟨hp1, hpu⟩ := Finset.mem_filter.mp p.property
        have hmem := (Finset.mem_filter.mp hp1).2
        rwa [hpu] at hmem⟩
      invFun := fun v => ⟨(u, v.val), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩, rfl⟩⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Finset.mem_filter.mp p.property).2.symm rfl)
      right_inv := fun _ => rfl }

private lemma card_ker_flip_eq {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup W] [Module F W] [Fintype W]
    (L : W →ₗ[F] Module.Dual F U) :
    Fintype.card U * Nat.card (LinearMap.ker L) =
      Fintype.card W * Nat.card (LinearMap.ker L.flip) := by
  classical
  by_cases hU : ∃ u : U, u ≠ 0
  · obtain ⟨u₀, hu₀⟩ := hU
    have : Finite F := Finite.of_injective (fun c : F => c • u₀) fun c₁ c₂ h => by
      dsimp only at h
      have h0 : (c₁ - c₂) • u₀ = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu₀)
    let _ : Fintype F := Fintype.ofFinite F
    have hflip : L.flip = L.dualMap.comp (Module.evalEquiv F U).toLinearMap := by
      ext u w; rfl
    have hrange : Module.finrank F (LinearMap.range L.flip) =
        Module.finrank F (LinearMap.range L) := by
      rw [hflip, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (Module.evalEquiv F U).surjective, Submodule.map_top,
        LinearMap.finrank_range_dualMap_eq_finrank_range]
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := LinearMap.finrank_range_add_finrank_ker L.flip
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := U),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L),
      Module.card_eq_pow_finrank (K := F) (V := W),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L.flip), ← pow_add, ← pow_add]
    congr 1
    omega
  · push Not at hU
    have : Subsingleton U := subsingleton_of_forall_eq 0 hU
    have hL0 : L = 0 := LinearMap.ext fun w => LinearMap.ext fun u => by
      rw [hU u, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    have hkerL : LinearMap.ker L = ⊤ := by rw [hL0, LinearMap.ker_zero]
    have hkerF : LinearMap.ker L.flip = ⊤ := by
      rw [hL0]; ext u; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      ext w; rfl
    rw [hkerL, hkerF, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (Submodule.topEquiv.toEquiv),
      Fintype.card_congr (Submodule.topEquiv.toEquiv), mul_comm]

/-- Analytic-rank density is independent of the slice mode ([Lovett2019], equation (1)):
`Fintype.card (V j) * |sliceZeroFinset j T| = Fintype.card (V k) * |sliceZeroFinset k T|`. -/
theorem card_sliceZeroFinset_mode_symm {F : Type*} [Field F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j k : Fin d) :
    Fintype.card (V j) * (sliceZeroFinset j T).card =
      Fintype.card (V k) * (sliceZeroFinset k T).card := by
  classical
  by_cases hjk : j = k
  · subst hjk; rfl
  rw [card_sliceZeroFinset_eq_sum_ker hjk T, card_sliceZeroFinset_eq_sum_ker (Ne.symm hjk) T,
    Finset.mul_sum, Finset.mul_sum]
  let eRest : (∀ m : {m : Fin d // m ≠ j ∧ m ≠ k}, V m.val) ≃
      (∀ m : {m : Fin d // m ≠ k ∧ m ≠ j}, V m.val) :=
    { toFun := fun u m => u ⟨m.val, m.property.2, m.property.1⟩
      invFun := fun u m => u ⟨m.val, m.property.2, m.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv eRest _ _ fun u => ?_
  have hflip : twoModeLinear (Ne.symm hjk) T (eRest u) = (twoModeLinear hjk T u).flip := by
    ext vj vk
    change T (twoModeInsert (eRest u) vk vj) = T (twoModeInsert u vj vk)
    congr 1
    funext m
    simp only [twoModeInsert]
    by_cases hm1 : m = j
    · subst hm1; simp only [hjk, ↓reduceDIte]
    · by_cases hm2 : m = k
      · subst hm2; simp only [hm1, ↓reduceDIte]
      · simp only [hm1, hm2, ↓reduceDIte, eRest, Equiv.coe_fn_mk]
  rw [hflip]
  exact card_ker_flip_eq (twoModeLinear hjk T u)

private def singletonMultilinear {R : Type*} [CommSemiring R] {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] {S : Finset (Fin d)} {k₀ : Fin d}
    (hS : S = {k₀}) (φ : V k₀ →ₗ[R] R) : (∀ j : ↥S, V j.val) →ₘₗ[R] R where
  toFun x := φ (x ⟨k₀, hS.symm ▸ Finset.mem_singleton_self k₀⟩)
  map_update_add' _ m _ _ := by
    obtain rfl : m = ⟨k₀, hS.symm ▸ Finset.mem_singleton_self k₀⟩ :=
      Subtype.ext (Finset.mem_singleton.mp (hS ▸ m.property))
    simp only [Function.update_self, map_add]
  map_update_smul' _ m _ _ := by
    obtain rfl : m = ⟨k₀, hS.symm ▸ Finset.mem_singleton_self k₀⟩ :=
      Subtype.ext (Finset.mem_singleton.mp (hS ▸ m.property))
    simp only [Function.update_self, map_smul, RingHom.id_apply, smul_eq_mul]

/-- Exact order-`2` partition-rank bound: over any finite field `F`, any bilinear form
`T : (∀ k : Fin 2, V k) →ₘₗ[F] F` (`d = 2`) satisfying
`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (V k.val)` has
partition rank at most `A`. -/
theorem hasPartitionRank_two_of_sliceZero {F : Type*} [Field F] [Fintype F]
    {V : Fin 2 → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {A : ℕ} (T : (∀ k : Fin 2, V k) →ₘₗ[F] F) (j : Fin 2)
    (hark : Fintype.card F ^ A * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin 2 // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank A T := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hempty : ∀ m : {m : Fin 2 // m ≠ 0 ∧ m ≠ 1}, False := fun ⟨⟨m, hm⟩, h0, h1⟩ => by
    have : m ≠ 0 := fun h => h0 (Fin.ext h)
    have : m ≠ 1 := fun h => h1 (Fin.ext h)
    omega
  let u₀ : ∀ m : {m : Fin 2 // m ≠ 0 ∧ m ≠ 1}, V m.val := fun m => (hempty m).elim
  let _ : Unique (∀ m : {m : Fin 2 // m ≠ 0 ∧ m ≠ 1}, V m.val) :=
    ⟨⟨u₀⟩, fun _ => funext fun m => (hempty m).elim⟩
  let L : V 1 →ₗ[F] Module.Dual F (V 0) := twoModeLinear h01 T u₀
  have hcardZ : (sliceZeroFinset 0 T).card = Fintype.card (LinearMap.ker L) := by
    rw [card_sliceZeroFinset_eq_sum_ker h01 T, Fintype.sum_unique, Nat.card_eq_fintype_card,
      Subsingleton.elim default u₀]
  have hark0 : Fintype.card F ^ A * (sliceZeroFinset 0 T).card ≥ Fintype.card (V 1) := by
    have huniv : (Finset.univ : Finset {k : Fin 2 // k ≠ 0}) = {⟨1, by decide⟩} := by
      ext ⟨⟨k, hk⟩, hne⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Fin.ext_iff, true_iff]
      have : k ≠ 0 := fun h => hne (Fin.ext h)
      omega
    have hmul : Fintype.card (V 0) * Fintype.card (V 1) ≤
        Fintype.card (V 0) * (Fintype.card F ^ A * (sliceZeroFinset 0 T).card) := by
      calc Fintype.card (V 0) * Fintype.card (V 1)
          = ∏ k : Fin 2, Fintype.card (V k) := by
            rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) 0, huniv,
              Finset.prod_singleton]
        _ = Fintype.card (V j) * ∏ k : {k : Fin 2 // k ≠ j}, Fintype.card (V k.val) :=
            Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) j
        _ ≤ Fintype.card (V j) * (Fintype.card F ^ A * (sliceZeroFinset j T).card) :=
            Nat.mul_le_mul_left _ hark
        _ = Fintype.card (V 0) * (Fintype.card F ^ A * (sliceZeroFinset 0 T).card) := by
            rw [mul_left_comm, card_sliceZeroFinset_mode_symm T j 0, mul_left_comm]
    exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos
  set r := Module.finrank F (LinearMap.range L)
  have hrle : r ≤ A := by
    rw [hcardZ, Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L),
      Module.card_eq_pow_finrank (K := F) (V := V 1), ← pow_add,
      ← LinearMap.finrank_range_add_finrank_ker L] at hark0
    have hpow := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hark0
    omega
  have : Module.Free F ↥(LinearMap.range L) := Module.Free.of_divisionRing F ↥(LinearMap.range L)
  let b := Module.finBasis F ↥(LinearMap.range L)
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  refine ⟨r, hrle, fun _ => {0},
    fun α => singletonMultilinear rfl (b α).val,
    fun α => singletonMultilinear hsdiff ((b.coord α).comp L.rangeRestrict),
    fun _ => ⟨⟨0, Finset.mem_singleton_self 0⟩, hsdiff.symm ▸ ⟨1, Finset.mem_singleton_self 1⟩⟩,
    fun x => ?_⟩
  have hx : twoModeInsert u₀ (x 0) (x 1) = x := funext fun m => by
    fin_cases m <;> simp [twoModeInsert]
  have hrep : L (x 1) = ∑ α : Fin r, (b.coord α (L.rangeRestrict (x 1))) • (b α).val := by
    have h := congrArg Subtype.val (b.sum_repr (L.rangeRestrict (x 1)))
    rw [Submodule.coe_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun α _ => by
      simp only [SetLike.val_smul, Module.Basis.coord_apply])
  calc T x = L (x 1) (x 0) := by rw [← hx]; rfl
    _ = (∑ α : Fin r, (b.coord α (L.rangeRestrict (x 1))) • (b α).val) (x 0) := by rw [hrep]
    _ = ∑ α : Fin r, (b α).val (x 0) * b.coord α (L.rangeRestrict (x 1)) := by
        rw [LinearMap.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun α _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-! ### Boundary non-vacuity check -/

private example :
    ∃ T : (∀ _ : Fin 2, ZMod 2) →ₘₗ[ZMod 2] ZMod 2,
      (sliceZeroFinset 0 T).card = 1 ∧ HasPartitionRank 1 T ∧ ¬ HasPartitionRank 0 T := by
  let T : (∀ _ : Fin 2, ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x 0 * x 1
      map_update_add' := fun x i u v => by
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne, add_mul, mul_add]
      map_update_smul' := fun x i c u => by
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne] <;> ring }
  have hcard : (sliceZeroFinset 0 T).card = 1 := by
    have hset : sliceZeroFinset 0 T = {0} := by
      ext y
      simp only [mem_sliceZeroFinset_iff, Finset.mem_singleton, funext_iff]
      constructor
      · intro h ⟨⟨k, hk⟩, hne⟩
        have hk1 : k = 1 := by
          have : k ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        subst hk1
        have h1 := h 1
        change ((Equiv.piSplitAt 0 (fun _ : Fin 2 => ZMod 2)).symm (1, y) 0) *
            ((Equiv.piSplitAt 0 (fun _ : Fin 2 => ZMod 2)).symm (1, y) 1) = 0 at h1
        simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide,
          one_mul] at h1
        exact h1
      · intro h v
        change ((Equiv.piSplitAt 0 (fun _ : Fin 2 => ZMod 2)).symm (v, y) 0) *
            ((Equiv.piSplitAt 0 (fun _ : Fin 2 => ZMod 2)).symm (v, y) 1) = 0
        simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide,
          h ⟨1, by decide⟩, Pi.zero_apply, mul_zero]
    rw [hset, Finset.card_singleton]
  have hpr1 : HasPartitionRank 1 T :=
    hasPartitionRank_two_of_sliceZero T 0 (by
      have huniv : (Finset.univ : Finset {k : Fin 2 // k ≠ 0}) = {⟨1, by decide⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        fin_cases k
        · exact absurd rfl hk
        · rfl
      rw [hcard, huniv, Finset.prod_singleton, ZMod.card]
      norm_num)
  have hpr0 : ¬ HasPartitionRank 0 T := by
    rintro ⟨k, hk, _, _, _, _, heq⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have h1 := heq (fun _ => 1)
    change (1 : ZMod 2) * 1 = ∑ i : Fin 0, _ at h1
    simp only [mul_one, Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact one_ne_zero h1
  exact ⟨T, hcard, hpr1, hpr0⟩

end Cslib.Tensor

end
