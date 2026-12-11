/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Effective partition-rank vs. analytic-rank bounds over finite fields

This module proves explicit, closed-form partition-rank upper bounds in terms of slice-zero
density (analytic rank) for multilinear forms of every order `d ≥ 2`, using purely algebraic
and integer-arithmetic arguments (no `Real`, `Complex`, `MeasureTheory`, algebraic closure,
or localization).

The proof streamlines the local-rank Gibbs-walk and differential Schur-complement framework of
Moshkovitz–Zhu ([MoshkovitzZhu2022]; exact internal theorem/page locators not verified
offline) together with the linear large-field constant `(2 ^ (d - 1) - 1) * A` of
Cohen–Moshkovitz (2023, *Duke Math. J.* 172(11):2033–2068; exact theorem/page locators not
verified offline) and the multilinear decoupling / analytic-rank subadditivity method of
Kazhdan–Ziegler (2018) and Lovett (2019, *Discrete Analysis* 2019:7; exact theorem/page
locators not verified offline).

## Main definitions

* `Cslib.Tensor.IsMultilinearOn`: subset-multilinearity of a map on `∀ k : Fin d, Fin (n k) → R`.
* `Cslib.Tensor.HasPartitionRank`: partition rank at most `r` via proper nonempty bipartitions.
* `Cslib.Tensor.sliceZeroFinset`: mode-`j` slice-zero finset `{y | ∀ v, T (ext_j y v) = 0}`.
* `Cslib.Tensor.prkFieldThreshold`: explicit polynomial field-size threshold `Q_d(A)`.
* `Cslib.Tensor.moshkovitzZhuBound`: explicit monotone all-order bound `P_d(a)` over `ZMod 2`.
* `Cslib.Tensor.moshkovitzZhuBoundFour`: sharpened monotone order-`4` bound over `ZMod 2`.

## Main results

* `Cslib.Tensor.hasPartitionRank_of_large_field`: over any finite field `F` with
  `prkFieldThreshold d A ≤ Fintype.card F` (`d ≥ 2`, arbitrary characteristic), analytic rank
  at most `A` implies `HasPartitionRank ((2 ^ (d - 1) - 1) * A) T`.
* `Cslib.Tensor.card_sliceZeroFinset_mul_le_zmod_two`: pure-integer analytic-rank
  subadditivity over `ZMod 2`.
* `Cslib.Tensor.prkFieldThreshold_le_q_pow_general`: explicit extension-degree threshold bound
  `prkFieldThreshold d (m ^ (d - 2) * a) ≤ q ^ m` for arbitrary base `q ≥ 2`, `d ≥ 3`, `a ≥ 1`.
* `Cslib.Tensor.hasPartitionRank_of_field_ext_degree`: general finite-field `GaloisField`
  base-change theorem reducing partition rank over any finite field `F` to analytic-rank
  subadditivity on `F`.
* `Cslib.Tensor.hasPartitionRank_moshkovitzZhuBound_zmod_two`: unconditional all-order
  quasi-linear partition-rank bound `HasPartitionRank (moshkovitzZhuBound d a) T` over
  `ZMod 2` for all `d ≥ 2`.
* `Cslib.Tensor.hasPartitionRank_moshkovitzZhuBoundFour_zmod_two`: sharpened unconditional
  order-`4` bound `HasPartitionRank (moshkovitzZhuBoundFour a) T` over `ZMod 2`.
* `Cslib.Tensor.monotone_moshkovitzZhuBound`: monotonicity of `moshkovitzZhuBound d`.
* `Cslib.Tensor.monotone_moshkovitzZhuBoundFour`: monotonicity of `moshkovitzZhuBoundFour`.

## Interface helpers

* Coordinate insertion and slice-zero characterization: `Cslib.Tensor.extCoord`,
  `Cslib.Tensor.extCoord_self`, `Cslib.Tensor.extCoord_ne`, `Cslib.Tensor.update_extCoord`,
  `Cslib.Tensor.extCoordEquiv`, `Cslib.Tensor.mem_sliceZeroFinset_iff`.
* Multilinear manipulation and expansion laws: `Cslib.Tensor.isMultilinearOn_map_zero`,
  `Cslib.Tensor.isMultilinearOn_map_smul`, `Cslib.Tensor.isMultilinearOn_map_add`,
  `Cslib.Tensor.isMultilinearOn_map_sum`, `Cslib.Tensor.isMultilinearOn_eq_sum_coords`,
  `Cslib.Tensor.isMultilinearOn_add_expand`.

## Relation to existing tensor/rank definitions

`IsMultilinearOn` tracks multilinearity restricted to arbitrary coordinate subsets `I : Finset
(Fin d)` over arbitrary per-mode dimensions `n : Fin d → ℕ` (needed directly in the dual-ring
induction and multilinear decoupling steps, where bundled `MultilinearMap` would require fixing
`I = univ`). `HasPartitionRank` formalizes partition rank for arbitrary-order multilinear forms
`d ≥ 2` (complementing the order-3 structure-constant tensor rank in
`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`) while keeping this module's public import
closure lightweight (`CslibFrontier.Init` plus basic Mathlib algebraic modules).
-/

public section

namespace Cslib.Tensor

open scoped BigOperators Matrix

/-! ### Public definitions -/

/-- Subset-multilinearity of `Φ : (∀ k : Fin d, Fin (n k) → R) → R` on modes `S : Finset (Fin d)`:
depends only on coordinates in `S` and is `R`-linear in each mode `k ∈ S`. -/
@[expose] def IsMultilinearOn {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    (S : Finset (Fin d)) (Φ : (∀ k : Fin d, Fin (n k) → R) → R) : Prop :=
  (∀ x y, (∀ k ∈ S, x k = y k) → Φ x = Φ y) ∧
  (∀ k ∈ S, ∀ x (u v : Fin (n k) → R) (a b : R),
    Φ (Function.update x k (a • u + b • v)) =
      a * Φ (Function.update x k u) + b * Φ (Function.update x k v))

/-- Partition rank at most `r`: `T x = ∑ i : Fin k, A i x * B i x` with `k ≤ r` and each pair
`(A i, B i)` multilinear on a proper nonempty bipartition `(I i, Finset.univ \ I i)` of
`Fin d`. -/
@[expose] def HasPartitionRank {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    (r : ℕ) (T : (∀ k : Fin d, Fin (n k) → R) → R) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ r) (I : Fin k → Finset (Fin d))
    (A B : Fin k → (∀ j : Fin d, Fin (n j) → R) → R),
    (∀ i, (I i).Nonempty ∧ (Finset.univ \ I i).Nonempty ∧
      IsMultilinearOn (I i) (A i) ∧ IsMultilinearOn (Finset.univ \ I i) (B i)) ∧
    ∀ x, T x = ∑ i : Fin k, A i x * B i x

/-- Mode-`j` slice-zero finset `{y | ∀ v, T (ext_j y v) = 0}`, indexed on
`∀ k : {k : Fin d // k ≠ j}, Fin (n k.1) → F`. -/
@[expose] noncomputable def sliceZeroFinset {F : Type*} [CommSemiring F] [Fintype F]
    {d : ℕ} {n : Fin d → ℕ} (j : Fin d) (T : (∀ k : Fin d, Fin (n k) → F) → F) :
    Finset (∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → F) :=
  open Classical in
  Finset.univ.filter fun y => ∀ v : Fin (n j) → F,
    T (fun k => if h : k = j then h ▸ v else y ⟨k, h⟩) = 0

/-- Explicit polynomial field-size threshold `Q_d(A)` for `hasPartitionRank_of_large_field`:
`Q_2(A) = 2`, and for `d ≥ 3`,
`Q_d(A) = max (2 * d - 2) (2 * ((A + 2) * ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j - (d - 2)))`. -/
@[expose] def prkFieldThreshold (d A : ℕ) : ℕ :=
  if d ≤ 2 then 2
  else
    let μ := ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j
    max (2 * d - 2) (2 * ((A + 2) * μ - (d - 2)))

/-- Explicit monotone all-order quasi-linear partition-rank bound `P_d(a)` over `ZMod 2`:
`P_d(0) = 0`, `P_d(a) = a` for `d ≤ 2` and `a ≥ 1`, and
`(2 ^ (d - 1) - 1) * a * m ^ (d - 1)` for `d ≥ 3` and `a ≥ 1`, where
`m = (d - 2) * ⌊log₂ a⌋ + (d - 2)^2 * (⌊log₂ (⌊log₂ a⌋ + 1)⌋ + 3 * (d - 2) + 2) + 2 * d - 2`. -/
@[expose] def moshkovitzZhuBound (d a : ℕ) : ℕ :=
  if a = 0 then 0
  else if d ≤ 2 then a
  else
    let k := d - 2
    let L := Nat.log 2 a
    let s := Nat.log 2 (L + 1) + 3 * k + 2
    let m := k * L + k ^ 2 * s + 2 * d - 2
    (2 ^ (d - 1) - 1) * a * m ^ (d - 1)

/-- Sharpened monotone order-`4` quasi-linear partition-rank bound over `ZMod 2`:
`0` at `a = 0`, and `7 * a * (2 * ⌊log₂ a⌋ + 4 * ⌊log₂ (⌊log₂ a⌋ + 8)⌋ + 15)^3` for `a ≥ 1`. -/
@[expose] def moshkovitzZhuBoundFour (a : ℕ) : ℕ :=
  if a = 0 then 0
  else
    let L := Nat.log 2 a
    7 * a * (2 * L + 4 * Nat.log 2 (L + 8) + 15) ^ 3

/-! ### Multilinear helpers and base change -/

section MultilinearHelpers

/-- Insert `v` at mode `j` into a tuple `y` indexed by modes `k ≠ j`. -/
@[expose] def extCoord {R : Type*} {d : ℕ} {n : Fin d → ℕ} (j : Fin d)
    (y : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → R) (v : Fin (n j) → R) :
    ∀ k : Fin d, Fin (n k) → R :=
  fun k => if h : k = j then h ▸ v else y ⟨k, h⟩

/-- Evaluating `extCoord j y v` at mode `j` returns `v`. -/
theorem extCoord_self {R : Type*} {d : ℕ} {n : Fin d → ℕ} (j : Fin d)
    (y : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → R) (v : Fin (n j) → R) :
    extCoord j y v j = v := by
  simp only [extCoord, dite_true]

/-- Evaluating `extCoord j y v` at any mode `k ≠ j` returns `y ⟨k, h⟩`. -/
theorem extCoord_ne {R : Type*} {d : ℕ} {n : Fin d → ℕ} {j k : Fin d} (h : k ≠ j)
    (y : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → R) (v : Fin (n j) → R) :
    extCoord j y v k = y ⟨k, h⟩ := by
  simp only [extCoord, h, ↓reduceDIte]

/-- Updating `extCoord j y v` at mode `j` to `w` yields `extCoord j y w`. -/
theorem update_extCoord {R : Type*} {d : ℕ} {n : Fin d → ℕ} (j : Fin d)
    (y : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → R) (v w : Fin (n j) → R) :
    Function.update (extCoord j y v) j w = extCoord j y w := by
  funext k
  by_cases h : k = j
  · subst h
    simp only [Function.update_self, extCoord_self]
  · simp only [Function.update_of_ne h, extCoord_ne h]

/-- Equivalence splitting a `d`-tuple of vectors into modes `≠ j` and mode `j`. -/
@[expose] def extCoordEquiv {R : Type*} {d : ℕ} {n : Fin d → ℕ} (j : Fin d) :
    (∀ k : Fin d, Fin (n k) → R) ≃
      (∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → R) × (Fin (n j) → R) where
  toFun x := (fun k => x k.val, x j)
  invFun p := extCoord j p.1 p.2
  left_inv x := by
    funext k
    by_cases h : k = j
    · subst h
      simp only [extCoord_self]
    · simp only [extCoord_ne h]
  right_inv p := by
    ext k i
    · simp only [extCoord_ne k.property]
    · simp only [extCoord_self]

/-- Membership characterization of `sliceZeroFinset j T` via `extCoord`. -/
theorem mem_sliceZeroFinset_iff {F : Type*} [CommSemiring F] [Fintype F]
    {d : ℕ} {n : Fin d → ℕ} {j : Fin d} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    {y : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → F} :
    y ∈ sliceZeroFinset j T ↔ ∀ v : Fin (n j) → F, T (extCoord j y v) = 0 := by
  simp only [sliceZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- A form multilinear on `S` vanishes when a mode `k ∈ S` is set to `0`. -/
theorem isMultilinearOn_map_zero {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    {S : Finset (Fin d)} {Φ : (∀ k : Fin d, Fin (n k) → R) → R}
    (hΦ : IsMultilinearOn S Φ) {k : Fin d} (hk : k ∈ S) (x : ∀ m : Fin d, Fin (n m) → R) :
    Φ (Function.update x k 0) = 0 := by
  have h := hΦ.2 k hk x 0 0 0 0
  simpa only [zero_smul, add_zero, zero_mul] using h

/-- Scalar multiplication homogeneity of `IsMultilinearOn` in a mode `k ∈ S`. -/
theorem isMultilinearOn_map_smul {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    {S : Finset (Fin d)} {Φ : (∀ k : Fin d, Fin (n k) → R) → R}
    (hΦ : IsMultilinearOn S Φ) {k : Fin d} (hk : k ∈ S) (x : ∀ m : Fin d, Fin (n m) → R)
    (a : R) (u : Fin (n k) → R) :
    Φ (Function.update x k (a • u)) = a * Φ (Function.update x k u) := by
  have h := hΦ.2 k hk x u 0 a 0
  simpa only [zero_smul, add_zero, zero_mul] using h

/-- Additivity of `IsMultilinearOn` in a mode `k ∈ S`. -/
theorem isMultilinearOn_map_add {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    {S : Finset (Fin d)} {Φ : (∀ k : Fin d, Fin (n k) → R) → R}
    (hΦ : IsMultilinearOn S Φ) {k : Fin d} (hk : k ∈ S) (x : ∀ m : Fin d, Fin (n m) → R)
    (u v : Fin (n k) → R) :
    Φ (Function.update x k (u + v)) =
      Φ (Function.update x k u) + Φ (Function.update x k v) := by
  have h := hΦ.2 k hk x u v 1 1
  simpa only [one_smul, one_mul] using h

/-- Finite-sum linearity of `IsMultilinearOn` in a mode `k ∈ S`. -/
theorem isMultilinearOn_map_sum {R ι : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    {S : Finset (Fin d)} {Φ : (∀ k : Fin d, Fin (n k) → R) → R}
    (hΦ : IsMultilinearOn S Φ) {k : Fin d} (hk : k ∈ S) (x : ∀ m : Fin d, Fin (n m) → R)
    (t : Finset ι) (f : ι → Fin (n k) → R) :
    Φ (Function.update x k (∑ i ∈ t, f i)) = ∑ i ∈ t, Φ (Function.update x k (f i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isMultilinearOn_map_zero hΦ hk x
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, isMultilinearOn_map_add hΦ hk, ih, Finset.sum_insert ha]

private lemma pi_eq_sum_single {R : Type*} [CommSemiring R] {m : ℕ} (v : Fin m → R) :
    v = ∑ i : Fin m, (v i) • Pi.single i (1 : R) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[to_additive]
private lemma fin_prod_eq_mul_subtype_ne {M : Type*} [CommMonoid M] {d : ℕ} (j : Fin d)
    (f : Fin d → M) :
    ∏ k : Fin d, f k = f j * ∏ k : {k : Fin d // k ≠ j}, f k.val := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  congr 1
  refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun k _ => ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma card_filter_prod_fst_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] (u : α) :
    ((Finset.univ.filter fun p : α × β => P p.1 p.2).filter fun p => p.1 = u).card =
      (Finset.univ.filter fun v : β => P u v).card := by
  refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) h)
    (fun v hv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩)
  have hp' := Finset.mem_filter.mp hp
  have hp1 := (Finset.mem_filter.mp hp'.1).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hp'.2] at hp1⟩

private lemma sum_fin_succ_eq_Ico {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → M) :
    ∑ j : Fin (m - 1), f (j.val + 1) = ∑ t ∈ Finset.Ico 1 m, f t := by
  refine Finset.sum_bij (fun j _ => j.val + 1)
    (fun j _ => Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (by omega))
    (fun t ht => ⟨⟨t - 1, by have := Finset.mem_Ico.mp ht; omega⟩,
      Finset.mem_univ _, by dsimp only; have := Finset.mem_Ico.mp ht; omega⟩)
    (fun _ _ => rfl)

private def extendTensor {F R : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    {d : ℕ} {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F)
    (Y : ∀ k : Fin d, Fin (n k) → R) : R :=
  ∑ idx : ∀ k : Fin d, Fin (n k),
    algebraMap F R (T (fun k => Pi.single (idx k) 1)) * ∏ k : Fin d, Y k (idx k)

private lemma extendTensor_isMultilinearOn {F R : Type*} [CommSemiring F] [CommSemiring R]
    [Algebra F R] {d : ℕ} {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) :
    IsMultilinearOn Finset.univ (extendTensor (R := R) T) := by
  refine ⟨fun x y hxy => ?_, fun k _ x u v a b => ?_⟩
  · have : x = y := funext fun k => hxy k (Finset.mem_univ k)
    rw [this]
  · simp only [extendTensor, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hsplit : ∀ (w : Fin (n k) → R),
        ∏ m : Fin d, Function.update x k w m (idx m) =
          w (idx k) * ∏ m ∈ Finset.univ.erase k, x m (idx m) := fun w => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hsplit (a • u + b • v), hsplit u, hsplit v, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

private lemma extendTensor_map {F R S : Type*} [CommSemiring F] [CommSemiring R] [CommSemiring S]
    [Algebra F R] [Algebra F S] {d : ℕ} {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (φ : R →ₐ[F] S)
    (Y : ∀ k : Fin d, Fin (n k) → R) :
    φ (extendTensor T Y) = extendTensor T (fun k i => φ (Y k i)) := by
  simp only [extendTensor, map_sum, map_mul, map_prod, AlgHom.commutes]

private def insertCoordEquiv {d : ℕ} {n : Fin d → ℕ} {a : Fin d} {s : Finset (Fin d)}
    (ha : a ∉ s) :
    (Fin (n a) × ((k : ↥s) → Fin (n k.val))) ≃ ((k : ↥(insert a s)) → Fin (n k.val)) where
  toFun p k := if h : k.val = a then cast (congrArg (fun m => Fin (n m)) h.symm) p.1
    else p.2 ⟨k.val, (Finset.mem_insert.mp k.property).resolve_left h⟩
  invFun f :=
    (f ⟨a, Finset.mem_insert_self a s⟩, fun k => f ⟨k.val, Finset.mem_insert_of_mem k.property⟩)
  left_inv p := Prod.ext (by simp only [↓reduceDIte, cast_eq]) (funext fun k => by
    have hne : k.val ≠ a := fun h => ha (h ▸ k.property); simp only [hne, ↓reduceDIte])
  right_inv f := funext fun ⟨k, hk⟩ => by
    by_cases h : k = a
    · subst h; simp only [↓reduceDIte, cast_eq]
    · simp only [h, ↓reduceDIte]

private lemma insertCoordEquiv_prod {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    {a : Fin d} {s : Finset (Fin d)} (ha : a ∉ s)
    (x : ∀ k : Fin d, Fin (n k) → F) (i : Fin (n a)) (f : (k : ↥s) → Fin (n k.val)) :
    ∏ k : ↥(insert a s), x k.val (insertCoordEquiv ha (i, f) k) =
      x a i * ∏ k : ↥s, x k.val (f k) := by
  have ha_mem : (⟨a, Finset.mem_insert_self a s⟩ : ↥(insert a s)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ ha_mem]
  refine congrArg₂ (· * ·)
    (by simp only [insertCoordEquiv, Equiv.coe_fn_mk, ↓reduceDIte, cast_eq]) ?_
  refine Finset.prod_bij (fun (k : ↥(insert a s)) hk => ⟨k.val,
        (Finset.mem_insert.mp k.property).resolve_left fun h =>
          (Finset.ne_of_mem_erase hk) (Subtype.ext h)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Subtype.ext (congrArg (Subtype.val : ↥s → Fin d) heq))
      (fun k _ => ⟨⟨k.val, Finset.mem_insert_of_mem k.property⟩,
        Finset.mem_erase.mpr ⟨fun h => by
          have hv : k.val = a := congrArg Subtype.val h; exact ha (hv ▸ k.property),
          Finset.mem_univ _⟩, rfl⟩)
      (fun k hk => by
        have hne : k.val ≠ a := fun h => (Finset.ne_of_mem_erase hk) (Subtype.ext h)
        simp only [insertCoordEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte])

private lemma isMultilinearOn_eq_sum_coords_aux {F : Type*} [CommSemiring F] {d : ℕ}
    {n : Fin d → ℕ} {S : Finset (Fin d)} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn S T) (x : ∀ k : Fin d, Fin (n k) → F) :
    ∀ (U : Finset (Fin d)), U ⊆ S → ∀ z : ∀ k : Fin d, Fin (n k) → F,
      T (fun k => if k ∈ U then x k else z k) =
        ∑ f : (k : ↥U) → Fin (n k.val),
          (∏ k : ↥U, x k.val (f k)) *
            T (fun k => if h : k ∈ U then Pi.single (f ⟨k, h⟩) 1 else z k) := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ z
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.notMem_empty,
      ↓reduceIte, ↓reduceDIte]
  | @insert a s ha ih =>
    intro hUS z
    have haS : a ∈ S := hUS (Finset.mem_insert_self a s)
    have hsS : s ⊆ S := fun k hk => hUS (Finset.mem_insert_of_mem hk)
    have hupd : (fun k => if k ∈ insert a s then x k else z k) =
        Function.update (fun k => if k ∈ s then x k else z k) a
          (∑ i : Fin (n a), (x a i) • Pi.single i (1 : F)) := by
      rw [← pi_eq_sum_single (x a)]
      funext k
      by_cases hk : k = a
      · subst hk
        simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self]
      · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
    rw [hupd, isMultilinearOn_map_sum hT haS]
    simp_rw [isMultilinearOn_map_smul hT haS]
    have harg_i : ∀ i : Fin (n a),
        Function.update (fun k => if k ∈ s then x k else z k) a (Pi.single i 1) =
          fun k => if k ∈ s then x k else Function.update z a (Pi.single i 1) k := fun i => by
      funext k
      by_cases hk : k = a
      · subst hk
        simp only [Function.update_self, ha, ↓reduceIte]
      · simp only [Function.update_of_ne hk]
    simp_rw [harg_i]
    conv_lhs =>
      arg 2
      ext i
      rw [ih hsS (Function.update z a (Pi.single i 1))]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (insertCoordEquiv ha) _ _ fun ⟨i, f⟩ => ?_
    have harg2 : (fun k : Fin d =>
        if h : k ∈ s then Pi.single (f ⟨k, h⟩) 1
        else Function.update z a (Pi.single i 1) k) =
      (fun k : Fin d =>
        if h : k ∈ insert a s then Pi.single (insertCoordEquiv ha (i, f) ⟨k, h⟩) 1 else z k) := by
      funext k
      by_cases hka : k = a
      · subst hka
        simp only [ha, ↓reduceDIte, Function.update_self, Finset.mem_insert_self,
          insertCoordEquiv, Equiv.coe_fn_mk, cast_eq]
      · by_cases hks : k ∈ s
        · simp only [hks, ↓reduceDIte, Finset.mem_insert_of_mem hks, insertCoordEquiv,
            Equiv.coe_fn_mk, hka]
        · have hkmem : k ∉ insert a s := by
            simp only [Finset.mem_insert, hka, hks, or_self, not_false_eq_true]
          simp only [hks, ↓reduceDIte, Function.update_of_ne hka, hkmem]
    rw [insertCoordEquiv_prod ha x i f, harg2, mul_assoc]

/-- Coordinate expansion of a form `T` multilinear on `S : Finset (Fin d)` in the standard basis. -/
theorem isMultilinearOn_eq_sum_coords {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    {S : Finset (Fin d)} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn S T) (x : ∀ k : Fin d, Fin (n k) → F) :
    T x = ∑ f : (k : ↥S) → Fin (n k.val),
      (∏ k : ↥S, x k.val (f k)) *
        T (fun k => if h : k ∈ S then Pi.single (f ⟨k, h⟩) 1 else 0) := by
  rw [hT.1 x (fun k => if k ∈ S then x k else 0) (fun k hk => by simp only [hk, ↓reduceIte])]
  exact isMultilinearOn_eq_sum_coords_aux hT x S (Finset.Subset.refl _) 0

private lemma extendTensor_algebraMap {F R : Type*} [CommSemiring F] [CommSemiring R]
    [Algebra F R] {d : ℕ} {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (x : ∀ k : Fin d, Fin (n k) → F) :
    extendTensor (R := R) T (fun k i => algebraMap F R (x k i)) = algebraMap F R (T x) := by
  have hexp := isMultilinearOn_eq_sum_coords hT x
  let e : ((k : ↥(Finset.univ : Finset (Fin d))) → Fin (n k.val)) ≃
      ((k : Fin d) → Fin (n k)) :=
    { toFun := fun f k => f ⟨k, Finset.mem_univ k⟩
      invFun := fun g k => g k.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTx : T x = ∑ idx : ∀ k : Fin d, Fin (n k),
      T (fun k => Pi.single (idx k) 1) * ∏ k : Fin d, x k (idx k) := by
    rw [hexp]
    refine Fintype.sum_equiv e _ _ fun f => ?_
    rw [mul_comm]
    congr 1
    · congr 1
      funext k
      simp only [Finset.mem_univ, ↓reduceDIte, e, Equiv.coe_fn_mk]
    · let e' : ↥(Finset.univ : Finset (Fin d)) ≃ Fin d :=
        { toFun := Subtype.val
          invFun := fun k => ⟨k, Finset.mem_univ k⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.prod_equiv e' _ _ fun _ => rfl
  rw [hTx, map_sum]
  simp only [extendTensor, map_mul, map_prod]

private lemma extendTensor_self {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T)
    (x : ∀ k : Fin d, Fin (n k) → F) :
    extendTensor (R := F) T x = T x := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
    extendTensor_algebraMap (R := F) hT x

private lemma hasPartitionRank_zero_of_eq_zero {R : Type*} [CommSemiring R]
    {d : ℕ} {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → R) → R}
    (hT : ∀ x, T x = 0) : HasPartitionRank 0 T :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => by
    simp only [hT x, Finset.univ_eq_empty, Finset.sum_empty]⟩

private def castBasisVec {R : Type*} [CommSemiring R] {a b : ℕ} (h : a = b) (i : Fin a) :
    Fin b → R :=
  Pi.single (h ▸ i) 1

private lemma castBasisVec_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {a b : ℕ} (h : a = b) (i : Fin a) (j : Fin b) :
    φ (castBasisVec h i j) = castBasisVec h i j := by
  simp only [castBasisVec, Pi.single_apply]
  split_ifs <;> simp only [map_one, map_zero]

end MultilinearHelpers

/-! ### Module 1: Determinantal rank, adjugate Schur identity, equal fibers, and mode symmetry -/

section DeterminantalRank

private noncomputable def detRankFinset {D : Type*} [CommRing D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) : Finset ℕ :=
  open Classical in
  (Finset.range (min m n + 1)).filter fun r =>
    ∃ (I : Fin r → Fin m) (J : Fin r → Fin n), (M.submatrix I J).det ≠ 0

private lemma zero_mem_detRankFinset {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) : 0 ∈ detRankFinset M := by
  simp only [detRankFinset, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
  exact ⟨Fin.elim0, Fin.elim0, by
    simp only [Matrix.det_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]⟩

private noncomputable def detRank {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) : ℕ :=
  (detRankFinset M).max' ⟨0, zero_mem_detRankFinset M⟩

private lemma detRank_le_min {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) : detRank M ≤ min m n := by
  have hmem : detRank M ∈ detRankFinset M :=
    Finset.max'_mem (detRankFinset M) ⟨0, zero_mem_detRankFinset M⟩
  simp only [detRankFinset, Finset.mem_filter, Finset.mem_range] at hmem
  exact Nat.lt_succ_iff.mp hmem.1

private lemma detRank_witness {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) :
    ∃ (I : Fin (detRank M) → Fin m) (J : Fin (detRank M) → Fin n),
      (M.submatrix I J).det ≠ 0 := by
  have hmem : detRank M ∈ detRankFinset M :=
    Finset.max'_mem (detRankFinset M) ⟨0, zero_mem_detRankFinset M⟩
  simp only [detRankFinset, Finset.mem_filter] at hmem
  exact hmem.2

private structure DetMinorProps {D : Type*} [CommRing D] [IsDomain D]
    {m n s : ℕ} (M : Matrix (Fin m) (Fin n) D) (I : Fin s → Fin m) (J : Fin s → Fin n) : Prop where
  rowInj : Function.Injective I
  colInj : Function.Injective J
  size_le : s ≤ detRank M

private lemma detMinorProps_of_det_ne_zero {D : Type*} [CommRing D] [IsDomain D]
    {m n s : ℕ} {M : Matrix (Fin m) (Fin n) D} {I : Fin s → Fin m} {J : Fin s → Fin n}
    (hdet : (M.submatrix I J).det ≠ 0) :
    DetMinorProps M I J := by
  have hI : Function.Injective I := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (funext fun c => by
      simp only [Matrix.submatrix_apply, hab]))
  have hJ : Function.Injective J := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun c => by
      simp only [Matrix.submatrix_apply, hab])
  have hsm : s ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I hI
  have hsn : s ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective J hJ
  have hmem : s ∈ detRankFinset M := by
    simp only [detRankFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, I, J, hdet⟩
  exact ⟨hI, hJ, Finset.le_max' _ _ hmem⟩

private lemma det_fromBlocks_bordered_eq_zero {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) (I : Fin (detRank M) → Fin m)
    (J : Fin (detRank M) → Fin n) (i₀ : Fin m) (j₀ : Fin n) :
    (Matrix.fromBlocks (M.submatrix I J) (fun β (_ : Fin 1) => M (I β) j₀)
      (fun (_ : Fin 1) α => M i₀ (J α)) (fun (_ : Fin 1) (_ : Fin 1) => M i₀ j₀)).det = 0 := by
  let I' : Fin (detRank M) ⊕ Fin 1 → Fin m := Sum.elim I (fun _ => i₀)
  let J' : Fin (detRank M) ⊕ Fin 1 → Fin n := Sum.elim J (fun _ => j₀)
  have hblock : Matrix.fromBlocks (M.submatrix I J) (fun β (_ : Fin 1) => M (I β) j₀)
      (fun (_ : Fin 1) α => M i₀ (J α)) (fun (_ : Fin 1) (_ : Fin 1) => M i₀ j₀) =
      M.submatrix I' J' := by
    ext a b
    cases a <;> cases b <;> rfl
  rw [hblock]
  by_contra hne
  have hre : (M.submatrix (I' ∘ finSumFinEquiv.symm) (J' ∘ finSumFinEquiv.symm)).det ≠ 0 := by
    have heq : M.submatrix (I' ∘ finSumFinEquiv.symm) (J' ∘ finSumFinEquiv.symm) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (M.submatrix I' J') := by
      ext a b
      rfl
    rw [heq, Matrix.det_reindex_self]
    exact hne
  have hle := (detMinorProps_of_det_ne_zero hre).size_le
  omega

private lemma adjugate_schur_identity {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) {I : Fin (detRank M) → Fin m}
    {J : Fin (detRank M) → Fin n} (hP : (M.submatrix I J).det ≠ 0)
    (i₀ : Fin m) (j₀ : Fin n) :
    (M.submatrix I J).det * M i₀ j₀ =
      ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀ := by
  set B := M.submatrix I J
  set P := B.det
  let b : Matrix (Fin (detRank M)) (Fin 1) D := fun β _ => M (I β) j₀
  let c : Matrix (Fin 1) (Fin (detRank M)) D := fun _ α => M i₀ (J α)
  let d : Matrix (Fin 1) (Fin 1) D := fun _ _ => M i₀ j₀
  let N := Matrix.fromBlocks B b c d
  let L := Matrix.fromBlocks (1 : Matrix (Fin (detRank M)) (Fin (detRank M)) D) 0
    (-(c * B.adjugate)) (P • (1 : Matrix (Fin 1) (Fin 1) D))
  have hdetN : N.det = 0 := det_fromBlocks_bordered_eq_zero M I J i₀ j₀
  have hLN : L * N = Matrix.fromBlocks B b 0
      (-(c * B.adjugate) * b + (P • (1 : Matrix (Fin 1) (Fin 1) D)) * d) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
  have hdetL : L.det = P := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have h22 : (-(c * B.adjugate) * b + (P • (1 : Matrix (Fin 1) (Fin 1) D)) * d) 0 0 =
      P * M i₀ j₀ - ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * B.adjugate α β * M (I β) j₀ := by
    rw [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, sub_eq_neg_add]
    congr 1
    rw [neg_inj, Matrix.mul_apply]
    trans ∑ β : Fin (detRank M), (∑ α : Fin (detRank M), M i₀ (J α) * B.adjugate α β) * M (I β) j₀
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.mul_apply]
    · simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
  have hdetLN : (L * N).det =
      P * (P * M i₀ j₀ - ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * B.adjugate α β * M (I β) j₀) := by
    rw [hLN, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, h22]
  have hzero : P * (P * M i₀ j₀ - ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
      M i₀ (J α) * B.adjugate α β * M (I β) j₀) = 0 := by
    rw [← hdetLN, Matrix.det_mul, hdetL, hdetN, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hP)

private lemma exists_submatrix_det_ne_zero_of_le {D : Type*} [CommRing D] [IsDomain D]
    {m n s : ℕ} (M : Matrix (Fin m) (Fin n) D) (hs : s ≤ detRank M) :
    ∃ (I : Fin s → Fin m) (J : Fin s → Fin n), (M.submatrix I J).det ≠ 0 := by
  suffices hstep : ∀ (t : ℕ),
      (∃ (I : Fin (t + 1) → Fin m) (J : Fin (t + 1) → Fin n), (M.submatrix I J).det ≠ 0) →
      (∃ (I : Fin t → Fin m) (J : Fin t → Fin n), (M.submatrix I J).det ≠ 0) by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
    induction k generalizing s with
    | zero =>
      have : s = detRank M := by omega
      subst this
      exact detRank_witness M
    | succ k ih =>
      exact hstep s (ih (s := s + 1) (by omega) (by omega))
  intro t ⟨I, J, hne⟩
  rw [Matrix.det_succ_row_zero] at hne
  have hex : ∃ j : Fin (t + 1),
      (-1 : D) ^ (j : ℕ) * M (I 0) (J j) *
        ((M.submatrix I J).submatrix Fin.succ j.succAbove).det ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun j _ => hall j)
  rcases hex with ⟨j, hj⟩
  refine ⟨I ∘ Fin.succ, J ∘ j.succAbove, fun h0 => hj ?_⟩
  have hsub : (M.submatrix I J).submatrix Fin.succ j.succAbove =
      M.submatrix (I ∘ Fin.succ) (J ∘ j.succAbove) := rfl
  rw [hsub, h0, mul_zero]

private def adjProj {D : Type*} [CommRing D] {m n r : ℕ} (M : Matrix (Fin m) (Fin n) D)
    (I : Fin r → Fin m) (J : Fin r → Fin n) : (Fin n → D) →ₗ[D] (Fin n → D) where
  toFun v :=
    (M.submatrix I J).det • v -
      ∑ α : Fin r,
        (∑ β : Fin r, (M.submatrix I J).adjugate α β * M.mulVec v (I β)) •
          Pi.single (J α) (1 : D)
  map_add' u v := by
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.mulVec_add, mul_add, Finset.sum_add_distrib, add_mul]
    ring
  map_smul' c v := by
    ext k
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
      Matrix.mulVec_smul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      ring

private lemma mulVec_single_one_apply {D : Type*} [CommRing D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) (j : Fin n) (i : Fin m) :
    M.mulVec (Pi.single j (1 : D)) i = M i j := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mulVec_adjProj_eq_zero {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) {I : Fin (detRank M) → Fin m}
    {J : Fin (detRank M) → Fin n} (hP : (M.submatrix I J).det ≠ 0) (v : Fin n → D) :
    M.mulVec (adjProj M I J v) = 0 := by
  funext i₀
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [sub_eq_zero, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mulVec_single_one_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have h1 : ∑ j₀ : Fin n, (M.submatrix I J).det * (M i₀ j₀ * v j₀) =
      ∑ j₀ : Fin n, (∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀) * v j₀ := by
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [← mul_assoc, adjugate_schur_identity M hP i₀ j₀]
  rw [h1]
  have h2 : ∑ j₀ : Fin n, (∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
      M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀) * v j₀ =
      ∑ α : Fin (detRank M), ∑ β : Fin (detRank M), ∑ j₀ : Fin n,
        M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀ * v j₀ := by
    trans ∑ j₀ : Fin n, ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀ * v j₀
    · refine Finset.sum_congr rfl fun j₀ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_mul _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  ring

private lemma adjProj_map {D F : Type*} [CommRing D] [CommRing F] (φ : D →+* F)
    {m n r : ℕ} (M : Matrix (Fin m) (Fin n) D) (I : Fin r → Fin m) (J : Fin r → Fin n)
    (v : Fin n → D) (k : Fin n) :
    φ (adjProj M I J v k) = adjProj (M.map φ) I J (fun j => φ (v j)) k := by
  have hsub : (M.map φ).submatrix I J = φ.mapMatrix (M.submatrix I J) := rfl
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, map_sub, map_mul, map_sum, hsub,
    RingHom.map_det, ← RingHom.map_adjugate]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun β _ => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
      map_sum, map_mul]
  · simp only [Pi.single_apply]
    split_ifs <;> simp only [map_one, map_zero]

private lemma detRank_map_eq {D F : Type*} [CommRing D] [IsDomain D] [Field F]
    (φ : D →+* F) {m n : ℕ} (M : Matrix (Fin m) (Fin n) D)
    {I : Fin (detRank M) → Fin m} {J : Fin (detRank M) → Fin n}
    (hφP : φ (M.submatrix I J).det ≠ 0) :
    detRank (M.map φ) = detRank M := by
  apply le_antisymm
  · obtain ⟨I', J', hne⟩ := detRank_witness (M.map φ)
    have hdet' : φ (M.submatrix I' J').det ≠ 0 := by
      have : (M.map φ).submatrix I' J' = φ.mapMatrix (M.submatrix I' J') := rfl
      rwa [this, ← RingHom.map_det] at hne
    have hD : (M.submatrix I' J').det ≠ 0 := fun h0 => hdet' (by rw [h0, map_zero])
    exact (detMinorProps_of_det_ne_zero hD).size_le
  · have hdet : ((M.map φ).submatrix I J).det ≠ 0 := by
      have : (M.map φ).submatrix I J = φ.mapMatrix (M.submatrix I J) := rfl
      rw [this, ← RingHom.map_det]
      exact hφP
    exact (detMinorProps_of_det_ne_zero hdet).size_le

private lemma detRank_transpose {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D) : detRank Mᵀ = detRank M := by
  have hle : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) D), detRank Aᵀ ≤ detRank A := fun A => by
    obtain ⟨I, J, hne⟩ := detRank_witness Aᵀ
    have hne' : (A.submatrix J I).det ≠ 0 := by
      have : (Aᵀ.submatrix I J) = (A.submatrix J I)ᵀ := rfl
      rwa [this, Matrix.det_transpose] at hne
    exact (detMinorProps_of_det_ne_zero hne').size_le
  exact le_antisymm (hle M) (by simpa only [Matrix.transpose_transpose] using hle Mᵀ)

private lemma adjProj_range_ker_finrank {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) {I : Fin (detRank M) → Fin m}
    {J : Fin (detRank M) → Fin n} (hP : (M.submatrix I J).det ≠ 0) :
    LinearMap.range (adjProj M I J) = LinearMap.ker M.mulVecLin ∧
      Module.finrank F (LinearMap.ker (adjProj M I J)) = detRank M ∧
      Module.finrank F (LinearMap.ker M.mulVecLin) + detRank M = n := by
  set B := M.submatrix I J with hBdef
  set P := B.det with hPdef
  have hrange : LinearMap.range (adjProj M I J) = LinearMap.ker M.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact mulVec_adjProj_eq_zero M hP v
    · intro y hy
      refine ⟨P⁻¹ • y, ?_⟩
      have hMy : M.mulVec (P⁻¹ • y) = 0 := by
        rw [Matrix.mulVec_smul, show M.mulVec y = 0 from hy, smul_zero]
      simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, ← hBdef, ← hPdef, hMy,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_smul, sub_zero, smul_smul,
        mul_inv_cancel₀ hP, one_smul]
  have hker : LinearMap.ker (adjProj M I J) =
      Submodule.span F (Set.range fun α : Fin (detRank M) => Pi.single (J α) (1 : F)) := by
    apply le_antisymm
    · intro v hv
      have hv0 : adjProj M I J v = 0 := hv
      have hveq : P • v = ∑ α : Fin (detRank M),
          (∑ β : Fin (detRank M), B.adjugate α β * M.mulVec v (I β)) •
            Pi.single (J α) (1 : F) := sub_eq_zero.mp hv0
      have hv' : v = ∑ α : Fin (detRank M),
          (P⁻¹ * ∑ β : Fin (detRank M), B.adjugate α β * M.mulVec v (I β)) •
            Pi.single (J α) (1 : F) := by
        calc v = P⁻¹ • (P • v) := by rw [smul_smul, inv_mul_cancel₀ hP, one_smul]
          _ = P⁻¹ • ∑ α, (∑ β, B.adjugate α β * M.mulVec v (I β)) • Pi.single (J α) (1 : F) := by
              rw [hveq]
          _ = _ := by simp only [Finset.smul_sum, smul_smul]
      rw [hv']
      exact Submodule.sum_mem _ fun α _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      change adjProj M I J (Pi.single (J γ) (1 : F)) = 0
      simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, ← hBdef, ← hPdef,
        mulVec_single_one_apply]
      have hsum : ∀ α : Fin (detRank M),
          ∑ β : Fin (detRank M), B.adjugate α β * M (I β) (J γ) =
            if α = γ then P else 0 := fun α => by
        have h := congrFun (congrFun (Matrix.adjugate_mul B) α) γ
        simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, hBdef, Matrix.submatrix_apply] using h
      have hsum' : ∑ α : Fin (detRank M),
          (∑ β : Fin (detRank M), B.adjugate α β * M (I β) (J γ)) • Pi.single (J α) (1 : F) =
          P • Pi.single (J γ) (1 : F) := by
        trans ∑ α : Fin (detRank M),
          (if α = γ then P else 0) • Pi.single (J α) (1 : F)
        · exact Finset.sum_congr rfl fun α _ => by rw [hsum α]
        · simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum', sub_self]
  have hJ_inj : Function.Injective J := (detMinorProps_of_det_ne_zero hP).colInj
  have hli : LinearIndependent F
      (fun α : Fin (detRank M) => (Pi.single (J α) (1 : F) : Fin n → F)) := by
    rw [linearIndependent_iff']
    intro s g hsum α hα
    have h0 := congrFun hsum (J α)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply,
      mul_ite, mul_one, mul_zero] at h0
    have hfilt : ∑ x ∈ s, (if J α = J x then g x else 0) = g α := by
      have : ∀ x ∈ s, (if J α = J x then g x else 0) = if x = α then g x else 0 := fun x _ => by
        by_cases h : x = α
        · subst h
          simp only [↓reduceIte]
        · have hne : J α ≠ J x := fun heq => h (hJ_inj heq).symm
          simp only [h, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' s α g]
      simp only [hα, ↓reduceIte]
    rwa [hfilt] at h0
  have hfinKer : Module.finrank F (LinearMap.ker (adjProj M I J)) = detRank M := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hfinAdd : Module.finrank F (LinearMap.ker M.mulVecLin) + detRank M = n := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker (adjProj M I J))
    rw [LinearEquiv.finrank_eq (adjProj M I J).quotKerEquivRange, hrange, hfinKer,
      Module.finrank_fin_fun] at hq
    exact hq
  exact ⟨hrange, hfinKer, hfinAdd⟩

private lemma card_ker_mulVec_eq {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) :
    letI := Classical.decEq F
    (Finset.univ.filter fun v : Fin n → F => M.mulVec v = 0).card =
      Fintype.card F ^ (n - detRank M) := by
  classical
  obtain ⟨I, J, hP⟩ := detRank_witness M
  obtain ⟨_, _, hfinAdd⟩ := adjProj_range_ker_finrank M hP
  have hcard : Fintype.card (LinearMap.ker M.mulVecLin) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker M.mulVecLin) :=
    Module.card_eq_pow_finrank
  have hdim : Module.finrank F (LinearMap.ker M.mulVecLin) = n - detRank M := by omega
  have hfilt : (Finset.univ.filter fun v : Fin n → F => M.mulVec v = 0).card =
      Fintype.card (LinearMap.ker M.mulVecLin) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun v => ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
        invFun := fun v => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hfilt, hcard, hdim]

private lemma adjProj_avg_eq {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) {I : Fin (detRank M) → Fin m}
    {J : Fin (detRank M) → Fin n} (hP : (M.submatrix I J).det ≠ 0)
    (g : (Fin n → F) → ℚ) :
    letI := Classical.decEq F
    (((Finset.univ.filter fun v : Fin n → F => M.mulVec v = 0).card : ℚ)⁻¹ *
      ∑ y ∈ Finset.univ.filter fun v : Fin n → F => M.mulVec v = 0, g y) =
    ((Fintype.card F ^ n : ℕ) : ℚ)⁻¹ * ∑ w : Fin n → F, g (adjProj M I J w) := by
  classical
  obtain ⟨hrange, hfinKer, _⟩ := adjProj_range_ker_finrank M hP
  set K := Finset.univ.filter fun v : Fin n → F => M.mulVec v = 0
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin n → F)), adjProj M I J w ∈ K := fun w _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mulVec_adjProj_eq_zero M hP w⟩
  have hfiber_card : ∀ y ∈ K,
      (Finset.univ.filter fun w : Fin n → F => adjProj M I J w = y).card =
        Fintype.card F ^ detRank M := fun y hy => by
    have hy' : y ∈ LinearMap.range (adjProj M I J) := by
      rw [hrange]
      exact (Finset.mem_filter.mp hy).2
    rcases hy' with ⟨w₀, hw₀⟩
    have hcardKer : Fintype.card (LinearMap.ker (adjProj M I J)) =
        Fintype.card F ^ detRank M := by
      rw [Module.card_eq_pow_finrank (K := F), hfinKer]
    rw [← hcardKer]
    have hcoe : (Finset.univ.filter fun w : Fin n → F => adjProj M I J w = y).card =
        Fintype.card ↥(Finset.univ.filter fun w : Fin n → F => adjProj M I J w = y) :=
      (Fintype.card_coe _).symm
    rw [hcoe]
    refine Fintype.card_congr
      { toFun := fun w => ⟨w.val - w₀, by
          change adjProj M I J (w.val - w₀) = 0
          rw [map_sub, (Finset.mem_filter.mp w.property).2, hw₀, sub_self]⟩
        invFun := fun z => ⟨z.val + w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, show adjProj M I J z.val = 0 from z.property, zero_add, hw₀]⟩⟩
        left_inv := fun w => Subtype.ext (sub_add_cancel w.val w₀)
        right_inv := fun z => Subtype.ext (add_sub_cancel_right z.val w₀) }
  have hsum : ∑ w : Fin n → F, g (adjProj M I J w) =
      ((Fintype.card F ^ detRank M : ℕ) : ℚ) * ∑ y ∈ K, g y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun w => g (adjProj M I J w)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hcongr : ∑ w ∈ Finset.univ with adjProj M I J w = y, g (adjProj M I J w) =
        ∑ _w ∈ Finset.univ with adjProj M I J _w = y, g y :=
      Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card y hy]
  have hKcard : K.card = Fintype.card F ^ (n - detRank M) := card_ker_mulVec_eq M
  have hrle : detRank M ≤ n := (detRank_le_min M).trans (min_le_right _ _)
  have hKpos : (0 : ℚ) < (K.card : ℚ) := by
    rw [hKcard]
    exact_mod_cast pow_pos Fintype.card_pos (n - detRank M)
  have hqpos : (0 : ℚ) < ((Fintype.card F ^ n : ℕ) : ℚ) := by
    exact_mod_cast pow_pos Fintype.card_pos n
  have hpow : (K.card : ℚ) * ((Fintype.card F ^ detRank M : ℕ) : ℚ) =
      ((Fintype.card F ^ n : ℕ) : ℚ) := by
    rw [hKcard]
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hrle] :
      Fintype.card F ^ (n - detRank M) * Fintype.card F ^ detRank M = Fintype.card F ^ n)
  rw [hsum, ← mul_assoc]
  have hne1 : (K.card : ℚ) ≠ 0 := ne_of_gt hKpos
  have hne2 : ((Fintype.card F ^ n : ℕ) : ℚ) ≠ 0 := ne_of_gt hqpos
  apply mul_left_cancel₀ hne2
  rw [← mul_assoc, ← hpow]
  field_simp [hne1, hne2]

private lemma card_sliceZeroFinset_mode_symm {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (j k : Fin d) :
    Fintype.card F ^ n j * (sliceZeroFinset j T).card =
      Fintype.card F ^ n k * (sliceZeroFinset k T).card := by
  classical
  by_cases hjk : j = k
  · subst hjk
    rfl
  · let Rest := ∀ m : {m : Fin d // m ≠ j ∧ m ≠ k}, Fin (n m.val) → F
    let mkFull (u : Rest) (vj : Fin (n j) → F) (vk : Fin (n k) → F) :
        ∀ m : Fin d, Fin (n m) → F := fun m =>
      if h1 : m = j then h1 ▸ vj
      else if h2 : m = k then h2 ▸ vk
      else u ⟨m, h1, h2⟩
    let M (u : Rest) : Matrix (Fin (n j)) (Fin (n k)) F :=
      fun a b => T (mkFull u (Pi.single a 1) (Pi.single b 1))
    have hT_eq : ∀ (u : Rest) (vj : Fin (n j) → F) (vk : Fin (n k) → F),
        T (mkFull u vj vk) = ∑ a : Fin (n j), vj a * (M u).mulVec vk a := fun u vj vk => by
      have h1 : mkFull u vj vk =
          Function.update (mkFull u 0 vk) j (∑ a : Fin (n j), (vj a) • Pi.single a (1 : F)) := by
        funext m
        by_cases hm : m = j
        · subst hm
          simp only [mkFull, ↓reduceDIte, Function.update_self, ← pi_eq_sum_single]
        · simp only [Function.update_of_ne hm, mkFull, hm, ↓reduceDIte]
      rw [h1, isMultilinearOn_map_sum hT (Finset.mem_univ j)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [isMultilinearOn_map_smul hT (Finset.mem_univ j)]
      congr 1
      have h2 : Function.update (mkFull u 0 vk) j (Pi.single a 1) =
          Function.update (mkFull u (Pi.single a 1) 0) k
            (∑ b : Fin (n k), (vk b) • Pi.single b (1 : F)) := by
        funext m
        by_cases hmj : m = j
        · subst hmj
          simp only [Function.update_self, Function.update_of_ne hjk, mkFull, ↓reduceDIte]
        · by_cases hmk : m = k
          · subst hmk
            simp only [Function.update_of_ne hmj, Function.update_self, mkFull, hmj,
              ↓reduceDIte, ← pi_eq_sum_single]
          · simp only [Function.update_of_ne hmj, Function.update_of_ne hmk, mkFull,
              hmj, hmk, ↓reduceDIte]
      rw [h2, isMultilinearOn_map_sum hT (Finset.mem_univ k)]
      simp only [Matrix.mulVec, dotProduct, M]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [isMultilinearOn_map_smul hT (Finset.mem_univ k), mul_comm]
      congr 2
      funext m
      by_cases hmj : m = j
      · subst hmj
        simp only [Function.update_of_ne hjk, mkFull, ↓reduceDIte]
      · by_cases hmk : m = k
        · subst hmk
          simp only [Function.update_self, mkFull, hmj, ↓reduceDIte]
        · simp only [Function.update_of_ne hmk, mkFull, hmj, hmk, ↓reduceDIte]
    have hcard_j : (sliceZeroFinset j T).card =
        ∑ u : Rest, Fintype.card F ^ (n k - detRank (M u)) := by
      let ej : (∀ m : {m : Fin d // m ≠ j}, Fin (n m.val) → F) ≃ Rest × (Fin (n k) → F) :=
        { toFun := fun y => (fun m => y ⟨m.val, m.property.1⟩, y ⟨k, Ne.symm hjk⟩)
          invFun := fun p m => if h : m.val = k then h ▸ p.2 else p.1 ⟨m.val, m.property, h⟩
          left_inv := fun y => by
            funext m
            by_cases h : m.val = k
            · rcases m with ⟨m, hm⟩
              dsimp only at h ⊢
              subst h
              simp only [↓reduceDIte]
            · simp only [h, ↓reduceDIte]
          right_inv := fun p => by
            ext m i
            · simp only [m.property.2, ↓reduceDIte]
            · simp only [↓reduceDIte] }
      have hcard_eq : (sliceZeroFinset j T).card =
          (Finset.univ.filter fun p : Rest × (Fin (n k) → F) => (M p.1).mulVec p.2 = 0).card := by
        refine Finset.card_bij (fun y _ => ej y) (fun y hy => ?_)
          (fun y₁ _ y₂ _ h => ej.injective h) (fun p hp => ?_)
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext a
          have hy' := mem_sliceZeroFinset_iff.mp hy (Pi.single a 1)
          have harg : extCoord j y (Pi.single a 1) = mkFull (ej y).1 (Pi.single a 1) (ej y).2 := by
            funext m
            by_cases hmj : m = j
            · subst hmj
              simp only [extCoord_self, mkFull, ↓reduceDIte]
            · by_cases hmk : m = k
              · subst hmk
                simp only [extCoord_ne hmj, mkFull, hmj, ↓reduceDIte, ej, Equiv.coe_fn_mk]
              · simp only [extCoord_ne hmj, mkFull, hmj, hmk, ↓reduceDIte, ej, Equiv.coe_fn_mk]
          rw [harg, hT_eq] at hy'
          simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using hy'
        · refine ⟨ej.symm p, ?_, ej.apply_symm_apply p⟩
          rw [mem_sliceZeroFinset_iff]
          intro vj
          have harg : extCoord j (ej.symm p) vj = mkFull p.1 vj p.2 := by
            funext m
            by_cases hmj : m = j
            · subst hmj
              simp only [extCoord_self, mkFull, ↓reduceDIte]
            · by_cases hmk : m = k
              · subst hmk
                simp only [extCoord_ne hmj, mkFull, hmj, ↓reduceDIte, ej, Equiv.coe_fn_symm_mk]
              · simp only [extCoord_ne hmj, mkFull, hmj, hmk, ↓reduceDIte, ej,
                  Equiv.coe_fn_symm_mk]
          rw [harg, hT_eq, (Finset.mem_filter.mp hp).2]
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [hcard_eq, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_eq_sum_ones, ← card_ker_mulVec_eq (M u)]
      exact card_filter_prod_fst_eq (fun a v => (M a).mulVec v = 0) u
    have hcard_k : (sliceZeroFinset k T).card =
        ∑ u : Rest, Fintype.card F ^ (n j - detRank (M u)) := by
      let ek : (∀ m : {m : Fin d // m ≠ k}, Fin (n m.val) → F) ≃ Rest × (Fin (n j) → F) :=
        { toFun := fun y => (fun m => y ⟨m.val, m.property.2⟩, y ⟨j, hjk⟩)
          invFun := fun p m => if h : m.val = j then h ▸ p.2 else p.1 ⟨m.val, h, m.property⟩
          left_inv := fun y => by
            funext m
            by_cases h : m.val = j
            · rcases m with ⟨m, hm⟩
              dsimp only at h ⊢
              subst h
              simp only [↓reduceDIte]
            · simp only [h, ↓reduceDIte]
          right_inv := fun p => by
            ext m i
            · simp only [m.property.1, ↓reduceDIte]
            · simp only [↓reduceDIte] }
      have hcard_eq : (sliceZeroFinset k T).card =
          (Finset.univ.filter fun p : Rest × (Fin (n j) → F) =>
            (M p.1)ᵀ.mulVec p.2 = 0).card := by
        refine Finset.card_bij (fun y _ => ek y) (fun y hy => ?_)
          (fun y₁ _ y₂ _ h => ek.injective h) (fun p hp => ?_)
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext b
          have hy' := mem_sliceZeroFinset_iff.mp hy (Pi.single b 1)
          have harg : extCoord k y (Pi.single b 1) =
              mkFull (ek y).1 (ek y).2 (Pi.single b 1) := by
            funext m
            by_cases hmj : m = j
            · subst hmj
              simp only [extCoord_ne hjk, mkFull, ↓reduceDIte, ek, Equiv.coe_fn_mk]
            · by_cases hmk : m = k
              · subst hmk
                simp only [extCoord_self, mkFull, hmj, ↓reduceDIte]
              · simp only [extCoord_ne hmk, mkFull, hmj, hmk, ↓reduceDIte, ek, Equiv.coe_fn_mk]
          rw [harg, hT_eq] at hy'
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Pi.zero_apply] at hy' ⊢
          simpa only [mul_comm] using hy'
        · refine ⟨ek.symm p, ?_, ek.apply_symm_apply p⟩
          rw [mem_sliceZeroFinset_iff]
          intro vk
          have harg : extCoord k (ek.symm p) vk = mkFull p.1 p.2 vk := by
            funext m
            by_cases hmj : m = j
            · subst hmj
              simp only [extCoord_ne hjk, mkFull, ↓reduceDIte, ek, Equiv.coe_fn_symm_mk]
            · by_cases hmk : m = k
              · subst hmk
                simp only [extCoord_self, mkFull, hmj, ↓reduceDIte]
              · simp only [extCoord_ne hmk, mkFull, hmj, hmk, ↓reduceDIte, ek,
                  Equiv.coe_fn_symm_mk]
          rw [harg, hT_eq]
          have htr := (Finset.mem_filter.mp hp).2
          have hsum : ∑ a : Fin (n j), p.2 a * (M p.1).mulVec vk a =
              ∑ b : Fin (n k), vk b * ((M p.1)ᵀ.mulVec p.2 b) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          rw [hsum, htr]
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [hcard_eq, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_eq_sum_ones, ← detRank_transpose (M u), ← card_ker_mulVec_eq (M u)ᵀ]
      exact card_filter_prod_fst_eq (fun a v => (M a)ᵀ.mulVec v = 0) u
    rw [hcard_j, hcard_k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hle := detRank_le_min (M u)
    rw [← pow_add, ← pow_add]
    congr 1
    omega

private lemma vars_units_int_smul_subset {F σ : Type*} [CommRing F]
    (u : ℤˣ) (p : MvPolynomial σ F) : (u • p).vars ⊆ p.vars := by
  classical
  have heq : u • p = MvPolynomial.C ((u : ℤ) : F) * p := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [one_smul, Units.val_one, Int.cast_one, map_one, one_mul]
    · simp only [Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, map_neg, map_one, neg_mul, one_mul]
  rw [heq]
  exact (MvPolynomial.vars_mul _ _).trans (by simp only [MvPolynomial.vars_C, Finset.empty_union,
    Finset.Subset.refl])

private lemma vars_det_submatrix_subset {F σ : Type*} [CommRing F]
    {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (MvPolynomial σ F)} {V : Finset σ}
    (hvars : ∀ i j, (M i j).vars ⊆ V) (I : Fin s → Fin m) (J : Fin s → Fin n) :
    ((M.submatrix I J).det).vars ⊆ V := by
  classical
  rw [Matrix.det_apply]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro π _
  refine (vars_units_int_smul_subset _ _).trans ?_
  refine (MvPolynomial.vars_prod _).trans ?_
  rw [Finset.biUnion_subset]
  intro t _
  exact hvars _ _

private lemma totalDegree_adjugate_submatrix_le {F σ : Type*} [CommRing F] {m n r μ : ℕ}
    {M : Matrix (Fin m) (Fin n) (MvPolynomial σ F)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ μ) (I : Fin r → Fin m) (J : Fin r → Fin n)
    (α β : Fin r) :
    ((M.submatrix I J).adjugate α β).totalDegree ≤ (r - 1) * μ := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun π _ => ?_
  calc (Equiv.Perm.sign π • ∏ t : Fin r,
          ((M.submatrix I J).updateRow β (Pi.single α 1)) (π t) t).totalDegree
      ≤ (∏ t : Fin r,
          ((M.submatrix I J).updateRow β (Pi.single α 1)) (π t) t).totalDegree :=
        MvPolynomial.totalDegree_smul_le _ _
    _ ≤ ∑ t : Fin r,
          (((M.submatrix I J).updateRow β (Pi.single α 1)) (π t) t).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ (r - 1) * μ := by
        set t₀ := π.symm β with ht₀def
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)]
        have ht₀ : (((M.submatrix I J).updateRow β (Pi.single α 1)) (π t₀) t₀).totalDegree = 0 := by
          simp only [ht₀def, Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
          split_ifs
          · exact MvPolynomial.totalDegree_one
          · exact MvPolynomial.totalDegree_zero
        rw [ht₀, zero_add]
        calc ∑ t ∈ Finset.univ.erase t₀,
                (((M.submatrix I J).updateRow β (Pi.single α 1)) (π t) t).totalDegree
            ≤ ∑ _t ∈ Finset.univ.erase t₀, μ := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hne : π t ≠ β := fun h =>
                (Finset.ne_of_mem_erase ht) (by rw [ht₀def, ← h, Equiv.symm_apply_apply])
              simp only [Matrix.updateRow_ne hne, Matrix.submatrix_apply]
              exact hdeg _ _
          _ = (r - 1) * μ := by
              simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma vars_adjugate_submatrix_subset {F σ : Type*} [CommRing F]
    {m n r : ℕ} {M : Matrix (Fin m) (Fin n) (MvPolynomial σ F)} {V : Finset σ}
    (hvars : ∀ i j, (M i j).vars ⊆ V) (I : Fin r → Fin m) (J : Fin r → Fin n) (α β : Fin r) :
    ((M.submatrix I J).adjugate α β).vars ⊆ V := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro π _
  refine (vars_units_int_smul_subset _ _).trans ?_
  refine (MvPolynomial.vars_prod _).trans ?_
  rw [Finset.biUnion_subset]
  intro t _
  by_cases h : π t = β
  · simp only [h, Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · simp only [MvPolynomial.vars_one, Finset.empty_subset]
    · simp only [MvPolynomial.vars_0, Finset.empty_subset]
  · simp only [Matrix.updateRow_ne h, Matrix.submatrix_apply]
    exact hvars _ _

end DeterminantalRank

/-! ### Module 2: Multivariate Schwartz–Zippel lemma -/

section SchwartzZippel

private lemma schwartz_zippel_half {F σ : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ F} (hP : P ≠ 0) {D : ℕ} (hdeg : P.totalDegree ≤ D)
    (hq : 2 * D ≤ Fintype.card F) :
    letI := Classical.decEq F
    Fintype.card F ^ Fintype.card σ ≤
      2 * (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P ≠ 0).card := by
  classical
  set q := Fintype.card F
  set M := Fintype.card σ
  set Z₀ := (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P = 0).card
  set Z₁ := (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P ≠ 0).card
  have hsum : Z₀ + Z₁ = q ^ M := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (σ → F))) (p := fun u => MvPolynomial.eval u P = 0)
    simpa only [Finset.card_univ, Fintype.card_fun] using h
  have hqpos : 0 < q := Fintype.card_pos
  have hsz : q * Z₀ ≤ D * q ^ M := by
    have hrat := MvPolynomial.schwartz_zippel_totalDegree_fintype hP (Finset.univ : Finset F)
    simp only [Fintype.piFinset_univ, Finset.card_univ] at hrat
    have hq_nn : (0 : NNRat) < (q : NNRat) := by exact_mod_cast hqpos
    rw [div_le_div_iff₀ (pow_pos hq_nn M) hq_nn] at hrat
    have hnat : Z₀ * q ≤ P.totalDegree * q ^ M := by exact_mod_cast hrat
    rw [mul_comm]
    exact hnat.trans (Nat.mul_le_mul_right _ hdeg)
  have h2Z₀ : 2 * Z₀ ≤ q ^ M := by
    have hmul : q * (2 * Z₀) ≤ q * q ^ M := calc
      q * (2 * Z₀) = 2 * (q * Z₀) := by ring
      _ ≤ 2 * (D * q ^ M) := Nat.mul_le_mul_left 2 hsz
      _ = (2 * D) * q ^ M := by ring
      _ ≤ q * q ^ M := Nat.mul_le_mul_right _ hq
    exact Nat.le_of_mul_le_mul_left hmul hqpos
  omega

end SchwartzZippel

/-! ### Module 3: Iterated dual numbers and disjoint multilinearity -/

section IteratedDual

@[ext]
private structure DualPair (R : Type*) where
  fst : R
  snd : R

private instance DualPair.instZero {R : Type*} [Zero R] : Zero (DualPair R) := ⟨⟨0, 0⟩⟩
private instance DualPair.instOne {R : Type*} [Zero R] [One R] : One (DualPair R) := ⟨⟨1, 0⟩⟩
private instance DualPair.instAdd {R : Type*} [Add R] : Add (DualPair R) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance DualPair.instNeg {R : Type*} [Neg R] : Neg (DualPair R) :=
  ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance DualPair.instSub {R : Type*} [Sub R] : Sub (DualPair R) :=
  ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance DualPair.instMul {R : Type*} [Add R] [Mul R] : Mul (DualPair R) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩⟩

private instance DualPair.instCommRing {R : Type*} [CommRing R] : CommRing (DualPair R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc _ _ _ := DualPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := DualPair.ext (zero_add _) (zero_add _)
  add_zero _ := DualPair.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := DualPair.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := DualPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := DualPair.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := DualPair.ext
    (show a.fst * (b.fst + c.fst) = a.fst * b.fst + a.fst * c.fst by ring)
    (show a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
      (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst) by ring)
  right_distrib a b c := DualPair.ext
    (show (a.fst + b.fst) * c.fst = a.fst * c.fst + b.fst * c.fst by ring)
    (show (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
      (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst) by ring)
  zero_mul a := DualPair.ext
    (show 0 * a.fst = 0 by ring)
    (show 0 * a.snd + 0 * a.fst = 0 by ring)
  mul_zero a := DualPair.ext
    (show a.fst * 0 = 0 by ring)
    (show a.fst * 0 + a.snd * 0 = 0 by ring)
  mul_assoc a b c := DualPair.ext
    (show (a.fst * b.fst) * c.fst = a.fst * (b.fst * c.fst) by ring)
    (show (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
      a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst) by ring)
  one_mul a := DualPair.ext
    (show 1 * a.fst = a.fst by ring)
    (show 1 * a.snd + 0 * a.fst = a.snd by ring)
  mul_one a := DualPair.ext
    (show a.fst * 1 = a.fst by ring)
    (show a.fst * 0 + a.snd * 1 = a.snd by ring)
  mul_comm a b := DualPair.ext
    (show a.fst * b.fst = b.fst * a.fst by ring)
    (show a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst by ring)
  natCast_zero := DualPair.ext Nat.cast_zero rfl
  natCast_succ n := DualPair.ext (Nat.cast_succ n) (add_zero (0 : R)).symm
  intCast_ofNat n := DualPair.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := DualPair.ext (Int.cast_negSucc n) neg_zero.symm

private def DualPair.inl {R : Type*} [Zero R] (r : R) : DualPair R := ⟨r, 0⟩

private def DualPair.inr {R : Type*} [Zero R] (r : R) : DualPair R := ⟨0, r⟩

private def DualPair.inlHom {R : Type*} [CommRing R] : R →+* DualPair R where
  toFun := DualPair.inl
  map_one' := rfl
  map_mul' a b := DualPair.ext rfl (show (0 : R) = a * 0 + 0 * b by ring)
  map_zero' := rfl
  map_add' _ _ := DualPair.ext rfl (show (0 : R) = 0 + 0 by ring)

private def DualPair.fstHom {R : Type*} [CommRing R] : DualPair R →+* R where
  toFun := DualPair.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private instance DualPair.instAlgebra {F R : Type*} [CommRing F] [CommRing R] [Algebra F R] :
    Algebra F (DualPair R) :=
  ((DualPair.inlHom (R := R)).comp (algebraMap F R)).toAlgebra

private def DualPair.inlAlgHom {F R : Type*} [CommRing F] [CommRing R] [Algebra F R] :
    R →ₐ[F] DualPair R where
  toRingHom := DualPair.inlHom
  commutes' _ := rfl

private lemma DualPair.fst_sub {R : Type*} [Sub R] (x y : DualPair R) :
    (x - y).fst = x.fst - y.fst := rfl

private lemma DualPair.snd_sub {R : Type*} [Sub R] (x y : DualPair R) :
    (x - y).snd = x.snd - y.snd := rfl

private lemma DualPair.snd_add {R : Type*} [Add R] (x y : DualPair R) :
    (x + y).snd = x.snd + y.snd := rfl

private lemma DualPair.fst_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → DualPair R) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum DualPair.fstHom f s

private lemma DualPair.snd_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → DualPair R) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, DualPair.snd_add, ih, Finset.sum_insert ha]

private abbrev IterDual (F : Type*) : ℕ → Type _
  | 0 => F
  | lv + 1 => DualPair (IterDual F lv)

private instance iterDualCommRing (F : Type*) [CommRing F] :
    (lv : ℕ) → CommRing (IterDual F lv)
  | 0 => inferInstance
  | lv + 1 =>
    letI := iterDualCommRing F lv
    DualPair.instCommRing

private instance iterDualAlgebra (F : Type*) [CommRing F] :
    (lv : ℕ) → Algebra F (IterDual F lv)
  | 0 => Algebra.id F
  | lv + 1 =>
    letI := iterDualCommRing F lv
    letI := iterDualAlgebra F lv
    DualPair.instAlgebra

private def constCoeff (F : Type*) [CommRing F] : (lv : ℕ) → IterDual F lv →ₐ[F] F
  | 0 => AlgHom.id F F
  | lv + 1 =>
    { toRingHom := (constCoeff F lv).toRingHom.comp DualPair.fstHom
      commutes' := fun c => (constCoeff F lv).commutes c }

private noncomputable def dualInv (F : Type*) [Field F] :
    (lv : ℕ) → IterDual F lv → IterDual F lv
  | 0, a => a⁻¹
  | lv + 1, x =>
    let ai := dualInv F lv x.fst
    DualPair.inl ai - DualPair.inr (ai * x.snd * ai)

private lemma mul_dualInv_of_constCoeff_ne_zero {F : Type*} [Field F] :
    ∀ {lv : ℕ} {x : IterDual F lv}, constCoeff F lv x ≠ 0 → x * dualInv F lv x = 1
  | 0, x, hx => mul_inv_cancel₀ hx
  | lv + 1, x, hx => by
    have ih : x.fst * dualInv F lv x.fst = 1 :=
      mul_dualInv_of_constCoeff_ne_zero (lv := lv) hx
    apply DualPair.ext
    · change x.fst * (dualInv F lv x.fst - 0) = 1
      rw [sub_zero]
      exact ih
    · change x.fst * (0 - dualInv F lv x.fst * x.snd * dualInv F lv x.fst) +
          x.snd * (dualInv F lv x.fst - 0) = 0
      calc x.fst * (0 - dualInv F lv x.fst * x.snd * dualInv F lv x.fst) +
              x.snd * (dualInv F lv x.fst - 0)
          = -((x.fst * dualInv F lv x.fst) * (x.snd * dualInv F lv x.fst)) +
              x.snd * dualInv F lv x.fst := by ring
        _ = -(1 * (x.snd * dualInv F lv x.fst)) + x.snd * dualInv F lv x.fst := by rw [ih]
        _ = 0 := by ring

private def liftDual (F : Type*) [CommRing F] :
    {lv₁ lv₂ : ℕ} → lv₁ ≤ lv₂ → IterDual F lv₁ →ₐ[F] IterDual F lv₂
  | lv₁, 0, h =>
    have h0 : 0 = lv₁ := (Nat.eq_zero_of_le_zero h).symm
    Eq.rec (motive := fun k _ => IterDual F k →ₐ[F] IterDual F 0) (AlgHom.id F _) h0
  | lv₁, lv₂ + 1, h =>
    if hlt : lv₁ ≤ lv₂ then
      (DualPair.inlAlgHom (F := F) (R := IterDual F lv₂)).comp (liftDual F hlt)
    else
      have heq : lv₂ + 1 = lv₁ := by omega
      Eq.rec (motive := fun k _ => IterDual F k →ₐ[F] IterDual F (lv₂ + 1)) (AlgHom.id F _) heq

private lemma liftDual_refl {F : Type*} [CommRing F] {lv : ℕ} (x : IterDual F lv) :
    liftDual F (le_refl lv) x = x := by
  cases lv with
  | zero => rfl
  | succ lv =>
    simp only [liftDual, show ¬ (lv + 1 ≤ lv) by omega, ↓reduceDIte, AlgHom.id_apply]

private lemma liftDual_succ {F : Type*} [CommRing F] {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂)
    (x : IterDual F lv₁) :
    liftDual F (Nat.le_succ_of_le h) x = DualPair.inl (liftDual F h x) := by
  simp only [liftDual, h, ↓reduceDIte]
  rfl

private lemma liftDual_trans {F : Type*} [CommRing F] {lv₁ lv₂ lv₃ : ℕ}
    (h₁ : lv₁ ≤ lv₂) (h₂ : lv₂ ≤ lv₃) (x : IterDual F lv₁) :
    liftDual F h₂ (liftDual F h₁ x) = liftDual F (le_trans h₁ h₂) x := by
  induction lv₃ with
  | zero =>
    have h20 : lv₂ = 0 := Nat.eq_zero_of_le_zero h₂
    have h10 : lv₁ = 0 := Nat.eq_zero_of_le_zero (h₁.trans h₂)
    subst h20; subst h10
    rfl
  | succ lv₃ ih =>
    by_cases hlt : lv₂ ≤ lv₃
    · rw [liftDual_succ hlt, liftDual_succ (h₁.trans hlt), ih hlt]
    · have heq : lv₂ = lv₃ + 1 := by omega
      subst heq
      rw [liftDual_refl]

private lemma constCoeff_liftDual {F : Type*} [CommRing F] {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂)
    (x : IterDual F lv₁) :
    constCoeff F lv₂ (liftDual F h x) = constCoeff F lv₁ x := by
  induction lv₂ with
  | zero =>
    have h0 : lv₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    rfl
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · rw [liftDual_succ hlt]
      exact ih hlt
    · have heq : lv₁ = lv₂ + 1 := by omega
      subst heq
      rw [liftDual_refl]

private def freeModes (d lv : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun k : Fin d => k.val = 0 ∨ lv < k.val

private lemma succ_mem_freeModes {d lv : ℕ} (hlv : lv + 1 < d) :
    (⟨lv + 1, hlv⟩ : Fin d) ∈ freeModes d lv :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩

private def IsDualMultilinear {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    (lv : ℕ) → (hlv : lv ≤ d - 2) → Finset (Fin d) →
    ((∀ k : Fin d, Fin (n k) → F) → IterDual F lv) → Prop
  | 0, _, S, Φ => IsMultilinearOn S Φ
  | lv + 1, hlv, S, Φ =>
    let mStar : Fin d := ⟨lv + 1, by omega⟩
    mStar ∉ S ∧
      IsDualMultilinear lv (by omega) S (fun x => (Φ x).fst) ∧
      IsDualMultilinear lv (by omega) (insert mStar S) (fun x => (Φ x).snd)

private def HasDualPrk {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    (lv : ℕ) (hlv : lv ≤ d - 2) (E : Finset (Fin d)) (r : ℕ)
    (Φ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ r) (I : Fin k → Finset (Fin d))
    (A B : Fin k → (∀ j : Fin d, Fin (n j) → F) → IterDual F lv),
    (∀ i, I i ⊆ E ∧ (I i).Nonempty ∧ (E \ I i).Nonempty ∧
      IsDualMultilinear lv hlv (I i) (A i) ∧
      IsDualMultilinear lv hlv (E \ I i) (B i)) ∧
    ∀ x, Φ x = ∑ i : Fin k, A i x * B i x

private lemma isDualMultilinear_zero {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) {S : Finset (Fin d)},
      S ⊆ freeModes d lv →
      IsDualMultilinear lv hlv S (fun (_ : ∀ k : Fin d, Fin (n k) → F) => (0 : IterDual F lv))
  | 0, _, _, _ =>
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp only [mul_zero, add_zero]⟩
  | lv + 1, hlv, S, hS => by
    have hm : (⟨lv + 1, by omega⟩ : Fin d) ∉ S := fun hmem => by
      have h := (Finset.mem_filter.mp (hS hmem)).2
      dsimp only at h
      omega
    have hS' : S ⊆ freeModes d lv := fun k hk => by
      have h := (Finset.mem_filter.mp (hS hk)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hS'' : insert ⟨lv + 1, by omega⟩ S ⊆ freeModes d lv := by
      rw [Finset.insert_subset_iff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩, hS'⟩
    exact ⟨hm, isDualMultilinear_zero (lv := lv) (by omega) hS',
      isDualMultilinear_zero (lv := lv) (by omega) hS''⟩

private lemma isDualMultilinear_const {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) (c : F),
      IsDualMultilinear lv hlv ∅
        (fun (_ : ∀ k : Fin d, Fin (n k) → F) => algebraMap F (IterDual F lv) c)
  | 0, _, _ => ⟨fun _ _ _ => rfl, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | lv + 1, hlv, c => by
    refine ⟨Finset.notMem_empty _, isDualMultilinear_const (lv := lv) (by omega) c, ?_⟩
    exact isDualMultilinear_zero (lv := lv) (by omega) (by
      rw [Finset.insert_subset_iff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩,
        Finset.empty_subset _⟩)

private lemma isDualMultilinear_add {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
      {Φ Ψ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv},
      IsDualMultilinear lv hlv S Φ → IsDualMultilinear lv hlv S Ψ →
      IsDualMultilinear lv hlv S (fun x => Φ x + Ψ x)
  | 0, _, _, _, _, hΦ, hΨ =>
    ⟨fun x y hxy => by
      dsimp only
      rw [hΦ.1 x y hxy, hΨ.1 x y hxy],
     fun k hk x u v a b => by
      dsimp only
      rw [hΦ.2 k hk x u v a b, hΨ.2 k hk x u v a b]
      ring⟩
  | lv + 1, _, _, _, _, ⟨hm, hΦ1, hΦ2⟩, ⟨_, hΨ1, hΨ2⟩ =>
    ⟨hm, isDualMultilinear_add hΦ1 hΨ1, isDualMultilinear_add hΦ2 hΨ2⟩

private lemma isDualMultilinear_neg {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
      {Φ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv},
      IsDualMultilinear lv hlv S Φ →
      IsDualMultilinear lv hlv S (fun x => -Φ x)
  | 0, _, _, _, hΦ =>
    ⟨fun x y hxy => by
      dsimp only
      rw [hΦ.1 x y hxy],
     fun k hk x u v a b => by
      dsimp only
      rw [hΦ.2 k hk x u v a b]
      ring⟩
  | lv + 1, _, _, _, ⟨hm, hΦ1, hΦ2⟩ =>
    ⟨hm, isDualMultilinear_neg hΦ1, isDualMultilinear_neg hΦ2⟩

private lemma isDualMultilinear_sub {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv S Φ) (hΨ : IsDualMultilinear lv hlv S Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x - Ψ x) := by
  simpa only [sub_eq_add_neg] using isDualMultilinear_add hΦ (isDualMultilinear_neg hΨ)

private lemma isDualMultilinear_sum {F ι : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)} (hS : S ⊆ freeModes d lv)
    (t : Finset ι) (Φ : ι → (∀ k : Fin d, Fin (n k) → F) → IterDual F lv)
    (hΦ : ∀ i ∈ t, IsDualMultilinear lv hlv S (Φ i)) :
    IsDualMultilinear lv hlv S (fun x => ∑ i ∈ t, Φ i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isDualMultilinear_zero hlv hS
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualMultilinear_add (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

private lemma isDualMultilinear_coord {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) {k : Fin d} (_hk : k ∈ freeModes d lv) (i : Fin (n k)),
      IsDualMultilinear lv hlv {k}
        (fun x : ∀ m : Fin d, Fin (n m) → F => algebraMap F (IterDual F lv) (x k i))
  | 0, _, k, _, i =>
    ⟨fun x y hxy => by
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      exact congrFun (hxy k (Finset.mem_singleton_self k)) i,
     fun m hm x u v a b => by
      have hmk : m = k := Finset.mem_singleton.mp hm
      subst hmk
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Function.update_self,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
  | lv + 1, hlv, k, hk, i => by
    have hk' := (Finset.mem_filter.mp hk).2
    have hne : (⟨lv + 1, by omega⟩ : Fin d) ≠ k := fun h => by
      have : lv + 1 = k.val := congrArg Fin.val h
      omega
    have hk_free : k ∈ freeModes d lv :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    refine ⟨by rwa [Finset.mem_singleton],
      isDualMultilinear_coord (lv := lv) (by omega) hk_free i, ?_⟩
    exact isDualMultilinear_zero (lv := lv) (by omega) (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩, hk_free⟩)

private lemma isDualMultilinear_pair {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {S : Finset (Fin d)} (hS : S ⊆ freeModes d (lv + 1))
    {Φ Ψ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv (by omega) S Φ)
    (hΨ : IsDualMultilinear lv (by omega) (insert ⟨lv + 1, by omega⟩ S) Ψ) :
    IsDualMultilinear (lv + 1) hlv S (fun x => DualPair.mk (Φ x) (Ψ x)) := by
  have hm : (⟨lv + 1, by omega⟩ : Fin d) ∉ S := fun hmem => by
    have h := (Finset.mem_filter.mp (hS hmem)).2
    dsimp only at h
    omega
  exact ⟨hm, hΦ, hΨ⟩

private lemma isDualMultilinear_inl {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {S : Finset (Fin d)} (hS : S ⊆ freeModes d (lv + 1))
    {Φ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv (by omega) S Φ) :
    IsDualMultilinear (lv + 1) hlv S (fun x => DualPair.inl (Φ x)) := by
  have hS' : insert ⟨lv + 1, by omega⟩ S ⊆ freeModes d lv := by
    rw [Finset.insert_subset_iff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩,
      fun k hk => ?_⟩
    have h := (Finset.mem_filter.mp (hS hk)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  exact isDualMultilinear_pair hlv hS hΦ (isDualMultilinear_zero (lv := lv) (by omega) hS')

private lemma isDualMultilinear_liftDual {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂) (hlv₂ : lv₂ ≤ d - 2) {S : Finset (Fin d)}
    (hS : S ⊆ freeModes d lv₂)
    {Φ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv₁}
    (hΦ : IsDualMultilinear lv₁ (by omega) S Φ) :
    IsDualMultilinear lv₂ hlv₂ S (fun x => liftDual F h (Φ x)) := by
  induction lv₂ with
  | zero =>
    have h0 : lv₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    have heq : (fun x => liftDual F h (Φ x)) = Φ := funext fun x => liftDual_refl (Φ x)
    rwa [heq]
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · simp_rw [liftDual_succ hlt]
      have hS' : S ⊆ freeModes d lv₂ := fun k hk => by
        have hk' := (Finset.mem_filter.mp (hS hk)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact isDualMultilinear_inl hlv₂ hS (ih hlt (by omega) hS' hΦ)
    · have heq : lv₁ = lv₂ + 1 := by omega
      subst heq
      have hfun : (fun x => liftDual F h (Φ x)) = Φ := funext fun x => liftDual_refl (Φ x)
      rwa [hfun]

private lemma isDualMultilinear_mul {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S₁ S₂ : Finset (Fin d)} (_hdisj : Disjoint S₁ S₂)
      {Φ Ψ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv},
      IsDualMultilinear lv hlv S₁ Φ → IsDualMultilinear lv hlv S₂ Ψ →
      IsDualMultilinear lv hlv (S₁ ∪ S₂) (fun x => Φ x * Ψ x)
  | 0, _, S₁, S₂, hdisj, Φ, Ψ, hΦ, hΨ => by
    refine ⟨fun x y hxy => ?_, fun k hk x u v a b => ?_⟩
    · dsimp only
      rw [hΦ.1 x y (fun m hm => hxy m (Finset.mem_union_left S₂ hm)),
        hΨ.1 x y (fun m hm => hxy m (Finset.mem_union_right S₁ hm))]
    · dsimp only
      rcases Finset.mem_union.mp hk with hk1 | hk2
      · have hk2 : k ∉ S₂ := Finset.disjoint_left.mp hdisj hk1
        have hΨeq : ∀ w, Ψ (Function.update x k w) = Ψ x := fun w =>
          hΨ.1 _ _ fun m hm => Function.update_of_ne (fun (h : m = k) => hk2 (h ▸ hm)) _ _
        rw [hΦ.2 k hk1 x u v a b, hΨeq, hΨeq, hΨeq]
        ring
      · have hk1 : k ∉ S₁ := Finset.disjoint_right.mp hdisj hk2
        have hΦeq : ∀ w, Φ (Function.update x k w) = Φ x := fun w =>
          hΦ.1 _ _ fun m hm => Function.update_of_ne (fun (h : m = k) => hk1 (h ▸ hm)) _ _
        rw [hΨ.2 k hk2 x u v a b, hΦeq, hΦeq, hΦeq]
        ring
  | lv + 1, hlv, S₁, S₂, hdisj, Φ, Ψ, ⟨hm1, hΦ1, hΦ2⟩, ⟨hm2, hΨ1, hΨ2⟩ => by
    have hm : (⟨lv + 1, by omega⟩ : Fin d) ∉ S₁ ∪ S₂ := by
      rw [Finset.mem_union]
      push Not
      exact ⟨hm1, hm2⟩
    have hdisj1 : Disjoint S₁ (insert ⟨lv + 1, by omega⟩ S₂) :=
      Finset.disjoint_insert_right.mpr ⟨hm1, hdisj⟩
    have hdisj2 : Disjoint (insert ⟨lv + 1, by omega⟩ S₁) S₂ :=
      Finset.disjoint_insert_left.mpr ⟨hm2, hdisj⟩
    have hun1 : S₁ ∪ insert ⟨lv + 1, by omega⟩ S₂ = insert ⟨lv + 1, by omega⟩ (S₁ ∪ S₂) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hun2 : insert ⟨lv + 1, by omega⟩ S₁ ∪ S₂ = insert ⟨lv + 1, by omega⟩ (S₁ ∪ S₂) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    refine ⟨hm, isDualMultilinear_mul hdisj hΦ1 hΨ1, ?_⟩
    exact isDualMultilinear_add
      (hun1 ▸ isDualMultilinear_mul hdisj1 hΦ1 hΨ2)
      (hun2 ▸ isDualMultilinear_mul hdisj2 hΦ2 hΨ1)

private lemma isDualMultilinear_mul_empty_left {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv ∅ Φ) (hΨ : IsDualMultilinear lv hlv S Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x * Ψ x) := by
  simpa only [Finset.empty_union] using
    isDualMultilinear_mul (Finset.disjoint_empty_left S) hΦ hΨ

private lemma isDualMultilinear_mul_empty_right {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv S Φ) (hΨ : IsDualMultilinear lv hlv ∅ Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x * Ψ x) := by
  simpa only [Finset.union_empty] using
    isDualMultilinear_mul (Finset.disjoint_empty_right S) hΦ hΨ

private lemma isDualMultilinear_dualInv {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2}
      {Φ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv},
      IsDualMultilinear lv hlv ∅ Φ →
      IsDualMultilinear lv hlv ∅ (fun x => dualInv F lv (Φ x))
  | 0, _, Φ, hΦ =>
    ⟨fun x y _ => by
      dsimp only [dualInv]
      rw [hΦ.1 x y (fun _ h => absurd h (Finset.notMem_empty _))],
     fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | lv + 1, hlv, Φ, ⟨hm, hΦ1, hΦ2⟩ => by
    have hai := isDualMultilinear_dualInv hΦ1
    have hprod : IsDualMultilinear lv (by omega) (insert ⟨lv + 1, by omega⟩ ∅)
        (fun x => -(dualInv F lv (Φ x).fst * (Φ x).snd * dualInv F lv (Φ x).fst)) :=
      isDualMultilinear_neg (isDualMultilinear_mul_empty_right
        (isDualMultilinear_mul_empty_left hai hΦ2) hai)
    refine ⟨hm, ?_, ?_⟩
    · simpa only [dualInv, DualPair.fst_sub, DualPair.inl, DualPair.inr, sub_zero] using hai
    · simpa only [dualInv, DualPair.snd_sub, DualPair.inl, DualPair.inr, zero_sub] using hprod

private lemma hasDualPrk_add {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {E : Finset (Fin d)} {r₁ r₂ : ℕ}
    {Φ₁ Φ₂ : (∀ k : Fin d, Fin (n k) → F) → IterDual F lv}
    (h₁ : HasDualPrk lv hlv E r₁ Φ₁) (h₂ : HasDualPrk lv hlv E r₂ Φ₂) :
    HasDualPrk lv hlv E (r₁ + r₂) (fun x => Φ₁ x + Φ₂ x) := by
  rcases h₁ with ⟨k₁, hk₁, I₁, A₁, B₁, hAB₁, heq₁⟩
  rcases h₂ with ⟨k₂, hk₂, I₂, A₂, B₂, hAB₂, heq₂⟩
  let e := finSumFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂,
    Sum.elim I₁ I₂ ∘ e.symm, Sum.elim A₁ A₂ ∘ e.symm, Sum.elim B₁ B₂ ∘ e.symm, ?_, ?_⟩
  · intro i
    rcases hi : e.symm i with i₁ | i₂
    · simpa only [Function.comp_apply, hi, Sum.elim_inl] using hAB₁ i₁
    · simpa only [Function.comp_apply, hi, Sum.elim_inr] using hAB₂ i₂
  · intro x
    dsimp only
    rw [heq₁ x, heq₂ x]
    rw [← Fintype.sum_equiv e (fun s => Sum.elim A₁ A₂ s x * Sum.elim B₁ B₂ s x)
      (fun i => (Sum.elim A₁ A₂ ∘ e.symm) i x * (Sum.elim B₁ B₂ ∘ e.symm) i x)
      (fun s => by simp only [Function.comp_apply, Equiv.symm_apply_apply]),
      Fintype.sum_sum_type]
    rfl

private lemma hasDualPrk_snd {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {E : Finset (Fin d)} (hE : E ⊆ freeModes d (lv + 1))
    {r : ℕ} {Φ : (∀ k : Fin d, Fin (n k) → F) → IterDual F (lv + 1)}
    (hΦ : HasDualPrk (lv + 1) hlv E r Φ) :
    HasDualPrk lv (by omega) (insert ⟨lv + 1, by omega⟩ E) (2 * r) (fun x => (Φ x).snd) := by
  set mStar : Fin d := ⟨lv + 1, by omega⟩
  have hmE : mStar ∉ E := fun hmem => by
    have h := (Finset.mem_filter.mp (hE hmem)).2
    dsimp only [mStar] at h
    omega
  rcases hΦ with ⟨k, hk, I, A, B, hAB, heq⟩
  let e := finSumFinEquiv (m := k) (n := k)
  let I' : Fin k ⊕ Fin k → Finset (Fin d) :=
    Sum.elim I (fun i => insert mStar (I i))
  let A' : Fin k ⊕ Fin k → (∀ j : Fin d, Fin (n j) → F) → IterDual F lv :=
    Sum.elim (fun i x => (A i x).fst) (fun i x => (A i x).snd)
  let B' : Fin k ⊕ Fin k → (∀ j : Fin d, Fin (n j) → F) → IterDual F lv :=
    Sum.elim (fun i x => (B i x).snd) (fun i x => (B i x).fst)
  refine ⟨k + k, by omega, I' ∘ e.symm, A' ∘ e.symm, B' ∘ e.symm, ?_, ?_⟩
  · intro idx
    rcases hidx : e.symm idx with i | i
    · obtain ⟨hIE, hIne, _, ⟨_, hAf, _⟩, ⟨_, _, hBs⟩⟩ := hAB i
      have hmI : mStar ∉ I i := fun h => hmE (hIE h)
      have hsdiff : insert mStar E \ I i = insert mStar (E \ I i) := by
        ext m
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hm', hmn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hm', hmn⟩
        · rintro (rfl | ⟨hm', hmn⟩)
          · exact ⟨Or.inl rfl, hmI⟩
          · exact ⟨Or.inr hm', hmn⟩
      simp only [Function.comp_apply, hidx, I', A', B', Sum.elim_inl, hsdiff]
      exact ⟨hIE.trans (Finset.subset_insert mStar E), hIne,
        ⟨mStar, Finset.mem_insert_self _ _⟩, hAf, hBs⟩
    · obtain ⟨hIE, _, hEne, ⟨_, _, hAs⟩, ⟨_, hBf, _⟩⟩ := hAB i
      have hsdiff : insert mStar E \ insert mStar (I i) = E \ I i := by
        ext m
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hm', hmn⟩
          · exact absurd (Or.inl rfl) hmn
          · exact ⟨hm', fun h => hmn (Or.inr h)⟩
        · rintro ⟨hm', hmn⟩
          exact ⟨Or.inr hm', by
            push Not
            exact ⟨fun h => hmE (h ▸ hm'), hmn⟩⟩
      simp only [Function.comp_apply, hidx, I', A', B', Sum.elim_inr, hsdiff]
      exact ⟨Finset.insert_subset_insert mStar hIE, ⟨mStar, Finset.mem_insert_self _ _⟩,
        hEne, hAs, hBf⟩
  · intro x
    dsimp only
    rw [heq x, DualPair.snd_sum]
    rw [← Fintype.sum_equiv e (fun s => A' s x * B' s x)
      (fun idx => (A' ∘ e.symm) idx x * (B' ∘ e.symm) idx x)
      (fun s => by simp only [Function.comp_apply, Equiv.symm_apply_apply]),
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => rfl

end IteratedDual

/-! ### Module 4: Large-field linear partition-rank theorem -/

section LargeFieldBound

private lemma hasPartitionRank_two_of_sliceZero {F : Type*} [Field F] [Fintype F]
    {n : Fin 2 → ℕ} {A : ℕ} {T : (∀ k : Fin 2, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T)
    (hark : Fintype.card F ^ A * (sliceZeroFinset 0 T).card ≥
      ∏ k : {k : Fin 2 // k ≠ 0}, Fintype.card F ^ n k.val) :
    HasPartitionRank A T := by
  classical
  let mk2 (v₀ : Fin (n 0) → F) (v₁ : Fin (n 1) → F) : ∀ k : Fin 2, Fin (n k) → F :=
    fun k => match k with
      | ⟨0, _⟩ => v₀
      | ⟨1, _⟩ => v₁
  have hmk2_eq : ∀ x : ∀ k : Fin 2, Fin (n k) → F, mk2 (x 0) (x 1) = x := fun x => by
    funext k
    fin_cases k <;> rfl
  let M : Matrix (Fin (n 0)) (Fin (n 1)) F :=
    fun i j => T (mk2 (Pi.single i 1) (Pi.single j 1))
  have hT_bilin : ∀ (v₀ : Fin (n 0) → F) (v₁ : Fin (n 1) → F),
      T (mk2 v₀ v₁) = ∑ i : Fin (n 0), v₀ i * M.mulVec v₁ i := fun v₀ v₁ => by
    have h1 : mk2 v₀ v₁ = Function.update (mk2 0 v₁) 0
        (∑ i : Fin (n 0), (v₀ i) • Pi.single i (1 : F)) := by
      funext k
      fin_cases k
      · simp only [Fin.zero_eta, Function.update_self, mk2, ← pi_eq_sum_single]
      · simp only [Fin.mk_one, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), mk2]
    rw [h1, isMultilinearOn_map_sum hT (Finset.mem_univ 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [isMultilinearOn_map_smul hT (Finset.mem_univ 0)]
    congr 1
    have h2 : Function.update (mk2 0 v₁) 0 (Pi.single i 1) =
        Function.update (mk2 (Pi.single i 1) 0) 1
          (∑ j : Fin (n 1), (v₁ j) • Pi.single j (1 : F)) := by
      funext k
      fin_cases k
      · simp only [Fin.zero_eta, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), mk2]
      · simp only [Fin.mk_one, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Function.update_self, mk2, ← pi_eq_sum_single]
    rw [h2, isMultilinearOn_map_sum hT (Finset.mem_univ 1)]
    simp only [Matrix.mulVec, dotProduct, M]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [isMultilinearOn_map_smul hT (Finset.mem_univ 1), mul_comm]
    congr 2
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), mk2]
    · simp only [Fin.mk_one, Function.update_self, mk2]
  have hcardZ : (sliceZeroFinset 0 T).card = Fintype.card F ^ (n 1 - detRank M) := by
    have harg_ext : ∀ (y : ∀ k : {k : Fin 2 // k ≠ 0}, Fin (n k.val) → F) (v₀ : Fin (n 0) → F),
        extCoord 0 y v₀ = mk2 v₀ (y ⟨1, by decide⟩) := fun y v₀ => by
      funext k
      fin_cases k
      · simp only [Fin.zero_eta, extCoord_self, mk2]
      · simp only [Fin.mk_one, extCoord_ne (by decide : (1 : Fin 2) ≠ 0), mk2]
    rw [← card_ker_mulVec_eq M]
    refine Finset.card_bij (fun y _ => y ⟨1, by decide⟩) (fun y hy => ?_)
      (fun y₁ _ y₂ _ heq => by
        funext ⟨k, hk⟩
        fin_cases k
        · exact absurd rfl hk
        · exact heq)
      (fun v₁ hv₁ => ⟨fun ⟨k, hk⟩ => match k, hk with
          | ⟨0, _⟩, hk => absurd rfl hk
          | ⟨1, _⟩, _ => v₁,
        by
          rw [mem_sliceZeroFinset_iff]
          intro v₀
          rw [harg_ext, hT_bilin, (Finset.mem_filter.mp hv₁).2]
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero],
        rfl⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
    have hy' := mem_sliceZeroFinset_iff.mp hy (Pi.single i 1)
    rw [harg_ext, hT_bilin] at hy'
    simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using hy'
  have hprod1 : (∏ k : {k : Fin 2 // k ≠ 0}, Fintype.card F ^ n k.val) = Fintype.card F ^ n 1 := by
    have huniv : (Finset.univ : Finset {k : Fin 2 // k ≠ 0}) = {⟨1, by decide⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      fin_cases k
      · exact absurd rfl hk
      · rfl
    rw [huniv, Finset.prod_singleton]
  have hrle : detRank M ≤ A := by
    have hle1 : Fintype.card F ^ n 1 ≤ Fintype.card F ^ A * Fintype.card F ^ (n 1 - detRank M) := by
      simpa only [hprod1, hcardZ] using hark
    have hrn : detRank M ≤ n 1 := (detRank_le_min M).trans (min_le_right _ _)
    have hmul : Fintype.card F ^ (n 1 + detRank M) ≤ Fintype.card F ^ (n 1 + A) := by
      rw [pow_add, pow_add, mul_comm (Fintype.card F ^ n 1) (Fintype.card F ^ A)]
      refine (Nat.mul_le_mul_right _ hle1).trans_eq ?_
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrn]
    exact Nat.le_of_add_le_add_left ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hmul)
  obtain ⟨I, J, hP⟩ := detRank_witness M
  set B := M.submatrix I J
  set P := B.det
  refine ⟨detRank M, hrle, fun _ => {0},
    fun α x => T (mk2 (x 0) (Pi.single (J α) 1)),
    fun α x => P⁻¹ * ∑ β : Fin (detRank M), B.adjugate α β * T (mk2 (Pi.single (I β) 1) (x 1)),
    ?_, ?_⟩
  · intro α
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    refine ⟨⟨0, Finset.mem_singleton_self 0⟩,
      hsdiff.symm ▸ ⟨1, Finset.mem_singleton_self 1⟩, ?_, ?_⟩
    · refine ⟨fun x y hxy => by dsimp only; rw [hxy 0 (Finset.mem_singleton_self 0)],
        fun k hk x u v a b => ?_⟩
      obtain rfl : k = 0 := Finset.mem_singleton.mp hk
      have hupd : ∀ w, mk2 (Function.update x 0 w 0) (Pi.single (J α) 1) =
          Function.update (mk2 (x 0) (Pi.single (J α) 1)) 0 w := fun w => by
        funext m
        fin_cases m
        · simp only [Fin.zero_eta, Function.update_self, mk2]
        · simp only [Fin.mk_one, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), mk2]
      simp only [hupd]
      exact hT.2 0 (Finset.mem_univ 0) _ u v a b
    · rw [hsdiff]
      refine ⟨fun x y hxy => by dsimp only; rw [hxy 1 (Finset.mem_singleton_self 1)],
        fun k hk x u v a b => ?_⟩
      obtain rfl : k = 1 := Finset.mem_singleton.mp hk
      have hupd : ∀ β w, mk2 (Pi.single (I β) 1) (Function.update x 1 w 1) =
          Function.update (mk2 (Pi.single (I β) 1) (x 1)) 1 w := fun β w => by
        funext m
        fin_cases m
        · simp only [Fin.zero_eta, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), mk2]
        · simp only [Fin.mk_one, Function.update_self, mk2]
      dsimp only
      simp_rw [hupd, hT.2 1 (Finset.mem_univ 1), mul_add, Finset.sum_add_distrib, mul_add,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun β _ => by ring
  · intro x
    dsimp only
    rw [← hmk2_eq x, hT_bilin]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
    have hPmul : P * ∑ i : Fin (n 0), ∑ j : Fin (n 1), x 0 i * (M i j * x 1 j) =
        P * ∑ α : Fin (detRank M),
          T (mk2 (x 0) (Pi.single (J α) 1)) *
            (P⁻¹ * ∑ β : Fin (detRank M), B.adjugate α β * T (mk2 (Pi.single (I β) 1) (x 1))) := by
      have hLHS : P * ∑ i : Fin (n 0), ∑ j : Fin (n 1), x 0 i * (M i j * x 1 j) =
          ∑ i : Fin (n 0), ∑ j : Fin (n 1), ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
            x 0 i * M i (J α) * B.adjugate α β * M (I β) j * x 1 j := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hschur := adjugate_schur_identity M hP i j
        rw [show P * (x 0 i * (M i j * x 1 j)) = x 0 i * (P * M i j) * x 1 j by ring, hschur]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      have hRHS : P * ∑ α : Fin (detRank M),
          T (mk2 (x 0) (Pi.single (J α) 1)) *
            (P⁻¹ * ∑ β : Fin (detRank M), B.adjugate α β * T (mk2 (Pi.single (I β) 1) (x 1))) =
          ∑ α : Fin (detRank M), ∑ β : Fin (detRank M), ∑ i : Fin (n 0), ∑ j : Fin (n 1),
            x 0 i * M i (J α) * B.adjugate α β * M (I β) j * x 1 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hA : T (mk2 (x 0) (Pi.single (J α) 1)) = ∑ i : Fin (n 0), x 0 i * M i (J α) := by
          rw [hT_bilin]
          exact Finset.sum_congr rfl fun i _ => by rw [mulVec_single_one_apply]
        have hB : ∀ β, T (mk2 (Pi.single (I β) 1) (x 1)) = ∑ j : Fin (n 1), M (I β) j * x 1 j :=
          fun β => by
            rw [hT_bilin]
            simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
        have hcancel : ∀ a b : F, P * (a * (P⁻¹ * b)) = a * b := fun a b => by
          rw [mul_left_comm, mul_inv_cancel_left₀ hP]
        rw [hcancel, hA]
        simp_rw [hB, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [hLHS, hRHS]
      calc ∑ i, ∑ j, ∑ α, ∑ β, x 0 i * M i (J α) * B.adjugate α β * M (I β) j * x 1 j
          = ∑ i, ∑ α, ∑ j, ∑ β, x 0 i * M i (J α) * B.adjugate α β * M (I β) j * x 1 j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ i, ∑ β, ∑ j, x 0 i * M i (J α) * B.adjugate α β * M (I β) j * x 1 j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact mul_left_cancel₀ hP (by simpa only [Finset.mul_sum] using hPmul)

private def muSeq (A s : ℕ) : ℕ :=
  if s ≤ 1 then 0 else ∑ j ∈ Finset.range (s - 1), (A + 1) ^ j

private lemma muSeq_one (A : ℕ) : muSeq A 1 = 0 := rfl

private lemma muSeq_succ (A : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    muSeq A (s + 1) = (A + 1) * muSeq A s + 1 := by
  by_cases hs1 : s = 1
  · subst hs1
    simp only [muSeq, show ¬ (1 + 1 ≤ 1) by omega, show (1 ≤ 1) by omega, ↓reduceIte,
      show 1 + 1 - 1 = 1 by omega, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_zero, zero_add]
  · have hs2 : ¬ (s ≤ 1) := by omega
    have hs3 : ¬ (s + 1 ≤ 1) := by omega
    simp only [muSeq, hs2, hs3, ↓reduceIte]
    have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
    rw [hsub, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma sub_one_le_muSeq (A : ℕ) : ∀ {s : ℕ}, 1 ≤ s → s - 1 ≤ muSeq A s
  | 0, hs => absurd hs (by omega)
  | 1, _ => le_rfl
  | s + 2, _ => by
    rw [muSeq_succ A (s := s + 1) (by omega)]
    have ih := sub_one_le_muSeq A (s := s + 1) (by omega)
    have h1 : s ≤ muSeq A (s + 1) := by omega
    have h2 : muSeq A (s + 1) ≤ (A + 1) * muSeq A (s + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma sum_Ico_A_mul_muSeq_add_one (A : ℕ) :
    ∀ {s : ℕ}, 1 ≤ s → ∑ t ∈ Finset.Ico 1 s, (A * muSeq A t + 1) = muSeq A s
  | 0, hs => absurd hs (by omega)
  | 1, _ => by simp only [Finset.Ico_self, Finset.sum_empty, muSeq_one]
  | s + 2, _ => by
    have hIco : Finset.Ico 1 (s + 2) = insert (s + 1) (Finset.Ico 1 (s + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
      sum_Ico_A_mul_muSeq_add_one A (s := s + 1) (by omega),
      muSeq_succ A (s := s + 1) (by omega)]
    ring

private lemma sum_Ico_A_mul_muSeq_add_sub (A : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ Finset.Ico 1 s, A * muSeq A t + (s - 1) = muSeq A s := by
  have h := sum_Ico_A_mul_muSeq_add_one A hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h
  exact h

private lemma delta_eq_sum_deg (A : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    (A + 1) * muSeq A s + ∑ t ∈ Finset.Ico 1 s, A * muSeq A t =
      (A + 2) * muSeq A s - (s - 1) := by
  have hsum := sum_Ico_A_mul_muSeq_add_sub A (by omega : 1 ≤ s)
  have hle := sub_one_le_muSeq A (by omega : 1 ≤ s)
  have hmul : (A + 2) * muSeq A s = (A + 1) * muSeq A s + muSeq A s := by ring
  omega

private lemma delta_mono (A : ℕ) {s₁ s₂ : ℕ} (hs1 : 2 ≤ s₁) (h : s₁ ≤ s₂) :
    (A + 2) * muSeq A s₁ - (s₁ - 1) ≤ (A + 2) * muSeq A s₂ - (s₂ - 1) := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine ih.trans ?_
    have hle_m : s₁ ≤ m := hm
    have hm1 : 1 ≤ m := by omega
    have hle1 := sub_one_le_muSeq A hm1
    have hsucc := muSeq_succ A hm1
    have hstep : (A + 2) * muSeq A m + 1 ≤ (A + 2) * muSeq A (m + 1) := by
      rw [hsucc]
      nlinarith
    have hge : m - 1 ≤ (A + 2) * muSeq A m :=
      hle1.trans (Nat.le_mul_of_pos_left _ (by omega))
    change (A + 2) * muSeq A m - (m - 1) ≤ (A + 2) * muSeq A (m + 1) - ((m + 1) - 1)
    omega

private lemma sum_Ico_A_mul_muSeq_lt_delta (A : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    ∑ t ∈ Finset.Ico 1 d, A * muSeq A t < (A + 2) * muSeq A (d - 1) - (d - 2) := by
  have hsum := sum_Ico_A_mul_muSeq_add_sub A (s := d) (by omega)
  have hsucc : muSeq A d = (A + 1) * muSeq A (d - 1) + 1 := by
    have hd' : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd']
    exact muSeq_succ A (by omega)
  have hmu_pos : 1 ≤ muSeq A (d - 1) := by
    have := sub_one_le_muSeq A (s := d - 1) (by omega)
    omega
  have hmul : (A + 2) * muSeq A (d - 1) = (A + 1) * muSeq A (d - 1) + muSeq A (d - 1) := by ring
  omega

/-! #### Unified polynomial tower (`d ≥ 3`) -/

private abbrev TowerVar (d : ℕ) (n : Fin d → ℕ) :=
  Σ t : Fin (d - 2), Fin (n ⟨t.val + 1, by omega⟩)

private abbrev Anchor (d : ℕ) (n : Fin d → ℕ) (F : Type*) :=
  ∀ m : {m : Fin d // 2 ≤ m.val}, Fin (n m.val) → F

private def varLt (d : ℕ) (n : Fin d → ℕ) (s : ℕ) : Finset (TowerVar d n) :=
  Finset.univ.filter fun v => v.1.val + 1 < s

private noncomputable def towerSliceArgs {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (ω : Anchor d n F)
    (Y : ∀ t : Fin (d - 2), Fin (n ⟨t.val + 1, by omega⟩) → MvPolynomial (TowerVar d n) F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1)
    (i : Fin (n ⟨0, by omega⟩)) (j : Fin (n ⟨s, by omega⟩)) :
    ∀ m : Fin d, Fin (n m) → MvPolynomial (TowerVar d n) F := fun m =>
  if hm0 : m.val = 0 then castBasisVec (congrArg n (Fin.ext hm0.symm)) i
  else if hms : m.val = s then castBasisVec (congrArg n (Fin.ext hms.symm)) j
  else if hlt : m.val < s then
    cast (congrArg (fun k => Fin (n k) → MvPolynomial (TowerVar d n) F)
      (Fin.ext (show m.val - 1 + 1 = m.val by omega))) (Y ⟨m.val - 1, by omega⟩)
  else fun ν => MvPolynomial.C (ω ⟨m, by omega⟩ ν)

private noncomputable def towerSliceMat {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (Y : ∀ t : Fin (d - 2), Fin (n ⟨t.val + 1, by omega⟩) → MvPolynomial (TowerVar d n) F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    Matrix (Fin (n ⟨0, by omega⟩)) (Fin (n ⟨s, by omega⟩)) (MvPolynomial (TowerVar d n) F) :=
  fun i j => extendTensor T (towerSliceArgs hd ω Y s hs1 hs2 i j)

private lemma towerSliceMat_congr {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    {Y₁ Y₂ : ∀ t : Fin (d - 2), Fin (n ⟨t.val + 1, by omega⟩) → MvPolynomial (TowerVar d n) F}
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1)
    (hY : ∀ t : Fin (d - 2), t.val + 1 < s → Y₁ t = Y₂ t) :
    towerSliceMat hd T ω Y₁ s hs1 hs2 = towerSliceMat hd T ω Y₂ s hs1 hs2 := by
  funext i j
  simp only [towerSliceMat]
  congr 1
  funext m
  simp only [towerSliceArgs]
  split_ifs with hm0 hms hlt
  · rfl
  · rfl
  · rw [hY ⟨m.val - 1, by omega⟩ (by dsimp only; omega)]
  · rfl

private noncomputable def towerPrefix {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) :
    ℕ → ∀ t : Fin (d - 2), Fin (n ⟨t.val + 1, by omega⟩) → MvPolynomial (TowerVar d n) F
  | 0 => fun _ _ => 0
  | k + 1 =>
    let prev := towerPrefix hd T ω k
    if hk : k < d - 2 then
      let M := towerSliceMat hd T ω prev (k + 1) (by omega) (by omega)
      let I := Classical.choose (detRank_witness M)
      let J := Classical.choose (Classical.choose_spec (detRank_witness M))
      let U : Fin (n ⟨k + 1, by omega⟩) → MvPolynomial (TowerVar d n) F :=
        fun ν => MvPolynomial.X ⟨⟨k, hk⟩, ν⟩
      Function.update prev ⟨k, hk⟩ (adjProj M I J U)
    else prev

private lemma towerPrefix_eq_of_lt {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : Fin (d - 2)) (ht : t.val < k₁) :
    towerPrefix hd T ω k₂ t = towerPrefix hd T ω k₁ t := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    dsimp only [towerPrefix]
    split_ifs with hlt
    · exact Function.update_of_ne (fun heq => by
        have : t.val = m := congrArg Fin.val heq
        have htm : t.val < m := lt_of_lt_of_le ht hm
        omega) _ _
    · rfl

private noncomputable def towerY {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) :
    ∀ t : Fin (d - 2), Fin (n ⟨t.val + 1, by omega⟩) → MvPolynomial (TowerVar d n) F :=
  towerPrefix hd T ω (d - 2)

private noncomputable def towerMat {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    Matrix (Fin (n ⟨0, by omega⟩)) (Fin (n ⟨s, by omega⟩)) (MvPolynomial (TowerVar d n) F) :=
  towerSliceMat hd T ω (towerY hd T ω) s hs1 hs2

private noncomputable def towerRank {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) : ℕ :=
  detRank (towerMat hd T ω s hs1 hs2)

private noncomputable def towerI {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    Fin (towerRank hd T ω s hs1 hs2) → Fin (n ⟨0, by omega⟩) :=
  Classical.choose (detRank_witness (towerMat hd T ω s hs1 hs2))

private noncomputable def towerJ {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    Fin (towerRank hd T ω s hs1 hs2) → Fin (n ⟨s, by omega⟩) :=
  Classical.choose (Classical.choose_spec (detRank_witness (towerMat hd T ω s hs1 hs2)))

private noncomputable def towerDet {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) : MvPolynomial (TowerVar d n) F :=
  ((towerMat hd T ω s hs1 hs2).submatrix
    (towerI hd T ω s hs1 hs2) (towerJ hd T ω s hs1 hs2)).det

private lemma towerDet_ne_zero {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    towerDet hd T ω s hs1 hs2 ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec (detRank_witness (towerMat hd T ω s hs1 hs2)))

private lemma adjProj_choose_congr {D : Type*} [CommRing D] [IsDomain D] {m n : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin n) D} (hM : M₁ = M₂) (U : Fin n → D) :
    adjProj M₁ (Classical.choose (detRank_witness M₁))
      (Classical.choose (Classical.choose_spec (detRank_witness M₁))) U =
    adjProj M₂ (Classical.choose (detRank_witness M₂))
      (Classical.choose (Classical.choose_spec (detRank_witness M₂))) U := by
  subst hM
  rfl

private lemma towerY_eq_adjProj {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (t : Fin (d - 2)) :
    towerY hd T ω t = adjProj (towerMat hd T ω (t.val + 1) (by omega) (by omega))
      (towerI hd T ω (t.val + 1) (by omega) (by omega))
      (towerJ hd T ω (t.val + 1) (by omega) (by omega))
      (fun ν => MvPolynomial.X ⟨t, ν⟩) := by
  have hpref : towerY hd T ω t = towerPrefix hd T ω (t.val + 1) t :=
    towerPrefix_eq_of_lt hd T ω (by omega) t (Nat.lt_succ_self t.val)
  have hmat : towerSliceMat hd T ω (towerPrefix hd T ω t.val) (t.val + 1) (by omega) (by omega) =
      towerMat hd T ω (t.val + 1) (by omega) (by omega) :=
    towerSliceMat_congr hd T ω (by omega) (by omega) fun t' ht' =>
      (towerPrefix_eq_of_lt hd T ω (by omega) t' (by omega)).symm
  rw [hpref]
  dsimp only [towerPrefix]
  simp only [t.isLt, ↓reduceDIte, Function.update_self]
  exact adjProj_choose_congr hmat _

private lemma towerMat_and_Y_vars_subset {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) :
    ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1),
      (∀ i j, (towerMat hd T ω s hs1 hs2 i j).vars ⊆ varLt d n s) ∧
      (∀ (ht : s - 1 < d - 2) (ν : Fin (n ⟨s - 1 + 1, by omega⟩)),
        (towerY hd T ω ⟨s - 1, ht⟩ ν).vars ⊆ varLt d n (s + 1)) := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hs2
    have hmat_vars : ∀ i j, (towerMat hd T ω s hs1 hs2 i j).vars ⊆ varLt d n s := fun i j => by
      simp only [towerMat, towerSliceMat, extendTensor]
      refine (MvPolynomial.vars_sum_subset _ _).trans ?_
      rw [Finset.biUnion_subset]
      intro idx _
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C, Finset.empty_subset]
      · refine (MvPolynomial.vars_prod _).trans ?_
        rw [Finset.biUnion_subset]
        intro m _
        simp only [towerSliceArgs]
        split_ifs with hm0 hms hlt
        · simp only [castBasisVec, Pi.single_apply]
          split_ifs
          · simp only [MvPolynomial.vars_one, Finset.empty_subset]
          · simp only [MvPolynomial.vars_0, Finset.empty_subset]
        · simp only [castBasisVec, Pi.single_apply]
          split_ifs
          · simp only [MvPolynomial.vars_one, Finset.empty_subset]
          · simp only [MvPolynomial.vars_0, Finset.empty_subset]
        · have hm1 : 1 ≤ m.val := by omega
          have hm2 : m.val ≤ d - 1 := by omega
          have hsub := (ih m.val hlt hm1 hm2).2 (by omega)
          have hcast_vars : ∀ (k : Fin d) (hk : m.val - 1 + 1 = k.val)
              (v : Fin (n ⟨m.val - 1 + 1, by omega⟩) → MvPolynomial (TowerVar d n) F)
              (_hv : ∀ ν', (v ν').vars ⊆ varLt d n (m.val + 1)) (ν : Fin (n k)),
              (cast (congrArg (fun x => Fin (n x) → MvPolynomial (TowerVar d n) F)
                (Fin.ext hk)) v ν).vars ⊆ varLt d n (m.val + 1) := by
            intro k hk v hv ν
            rcases k with ⟨kv, hkv⟩
            dsimp only at hk
            subst hk
            exact hv ν
          refine (hcast_vars m (by omega) _ hsub (idx m)).trans ?_
          intro v hv
          simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          omega
        · simp only [MvPolynomial.vars_C, Finset.empty_subset]
    refine ⟨hmat_vars, fun ht ν => ?_⟩
    have hY := congrFun (towerY_eq_adjProj hd T ω ⟨s - 1, ht⟩) ν
    have hs_eq : s - 1 + 1 = s := by omega
    have hmat_vars' : ∀ (i : Fin (n ⟨0, by omega⟩)) (j : Fin (n ⟨s - 1 + 1, by omega⟩)),
        (towerMat hd T ω (s - 1 + 1) (by omega) (by omega) i j).vars ⊆ varLt d n s := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1)
          (hb1 : 1 ≤ b) (hb2 : b ≤ d - 1)
          (i : Fin (n ⟨0, by omega⟩)) (j : Fin (n ⟨a, by omega⟩)),
          (∀ i' j', (towerMat hd T ω b hb1 hb2 i' j').vars ⊆ varLt d n b) →
          (towerMat hd T ω a ha1 ha2 i j).vars ⊆ varLt d n b := by
        intro a b hab ha1 ha2 hb1 hb2 i j h; subst hab; exact h i j
      intro i j
      exact hgen (s - 1 + 1) s hs_eq (by omega) (by omega) hs1 hs2 i j hmat_vars
    rw [hY]
    have hsub_lt : varLt d n s ⊆ varLt d n (s + 1) := fun v hv => by
      simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    have hX_mem : (⟨⟨s - 1, ht⟩, ν⟩ : TowerVar d n) ∈ varLt d n (s + 1) := by
      simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
    refine (MvPolynomial.vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · exact (vars_det_submatrix_subset hmat_vars' _ _).trans hsub_lt
      · rw [MvPolynomial.vars_X, Finset.singleton_subset_iff]
        exact hX_mem
    · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
      rw [Finset.biUnion_subset]
      intro α _
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
        rw [Finset.biUnion_subset]
        intro β _
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
        · exact (vars_adjugate_submatrix_subset hmat_vars' _ _ α β).trans hsub_lt
        · simp only [Matrix.mulVec, dotProduct]
          refine (MvPolynomial.vars_sum_subset _ _).trans ?_
          rw [Finset.biUnion_subset]
          intro j _
          refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
          · exact (hmat_vars' _ j).trans hsub_lt
          · rw [MvPolynomial.vars_X, Finset.singleton_subset_iff]
            simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
      · simp only [Pi.single_apply]
        split_ifs
        · simp only [MvPolynomial.vars_one, Finset.empty_subset]
        · simp only [MvPolynomial.vars_0, Finset.empty_subset]

private lemma totalDegree_castBasisVec {F σ : Type*} [CommRing F] {a b : ℕ} (h : a = b)
    (i : Fin a) (j : Fin b) :
    (castBasisVec (R := MvPolynomial σ F) h i j).totalDegree = 0 := by
  subst h
  simp only [castBasisVec, Pi.single_apply]
  split_ifs
  · exact MvPolynomial.totalDegree_one
  · exact MvPolynomial.totalDegree_zero

private lemma towerMat_and_Y_totalDegree_le {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (A : ℕ) :
    ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1),
      (∀ t (ht2 : 2 ≤ t) (htlt : t < s), towerRank hd T ω t (by omega) (by omega) ≤ A) →
      (∀ i j, (towerMat hd T ω s hs1 hs2 i j).totalDegree ≤ muSeq A s) ∧
      ((s = 1 ∨ towerRank hd T ω s hs1 hs2 ≤ A) →
        ∀ (ht : s - 1 < d - 2) (ν : Fin (n ⟨s - 1 + 1, by omega⟩)),
          (towerY hd T ω ⟨s - 1, ht⟩ ν).totalDegree ≤ A * muSeq A s + 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hs2 hrprev
    have hmat_deg : ∀ i j, (towerMat hd T ω s hs1 hs2 i j).totalDegree ≤ muSeq A s := fun i j => by
      simp only [towerMat, towerSliceMat, extendTensor]
      refine MvPolynomial.totalDegree_finsetSum_le fun idx _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have hterm : ∀ m : Fin d,
          (towerSliceArgs hd ω (towerY hd T ω) s hs1 hs2 i j m (idx m)).totalDegree ≤
          if 1 ≤ m.val ∧ m.val < s then A * muSeq A m.val + 1 else 0 := fun m => by
        dsimp only [towerSliceArgs]
        by_cases hm0 : m.val = 0
        · have hnot : ¬ (1 ≤ m.val ∧ m.val < s) := by omega
          conv_lhs => simp only [hm0, ↓reduceDIte]
          conv_rhs => simp only [hnot, ↓reduceIte]
          exact (totalDegree_castBasisVec (F := F) (σ := TowerVar d n) _ i (idx m)).le
        · by_cases hms : m.val = s
          · have hnot : ¬ (1 ≤ m.val ∧ m.val < s) := by omega
            conv_lhs => simp only [hm0, ↓reduceDIte]; simp only [hms, ↓reduceDIte]
            conv_rhs => simp only [hnot, ↓reduceIte]
            exact (totalDegree_castBasisVec (F := F) (σ := TowerVar d n) _ j (idx m)).le
          · by_cases hlt : m.val < s
            · have hcond : 1 ≤ m.val ∧ m.val < s := by omega
              conv_lhs => simp only [hm0, hms, hlt, ↓reduceDIte]
              conv_rhs => simp only [hcond, ↓reduceIte]
              have hih := (ih m.val hlt (by omega) (by omega)
                (fun t ht2 htlt => hrprev t ht2 (htlt.trans hlt))).2
                (by
                  by_cases hm1 : m.val = 1
                  · exact Or.inl hm1
                  · exact Or.inr (hrprev m.val (by omega) hlt))
                (by omega)
              have hcast_deg : ∀ (k : Fin d) (hk : m.val - 1 + 1 = k.val)
                  (v : Fin (n ⟨m.val - 1 + 1, by omega⟩) → MvPolynomial (TowerVar d n) F)
                  (ν : Fin (n k)),
                  (∀ ν', (v ν').totalDegree ≤ A * muSeq A m.val + 1) →
                  (cast (congrArg (fun x => Fin (n x) → MvPolynomial (TowerVar d n) F)
                    (Fin.ext hk)) v ν).totalDegree ≤ A * muSeq A m.val + 1 := by
                intro k hk v ν hv
                rcases k with ⟨kv, hkv⟩
                dsimp only at hk
                subst hk
                exact hv ν
              exact hcast_deg m (by omega) _ (idx m) hih
            · have hnot : ¬ (1 ≤ m.val ∧ m.val < s) := by omega
              conv_lhs => simp only [hm0, hms, hlt, ↓reduceDIte]
              conv_rhs => simp only [hnot, ↓reduceIte]
              exact (MvPolynomial.totalDegree_C _).le
      calc ∑ m : Fin d, (towerSliceArgs hd ω (towerY hd T ω) s hs1 hs2 i j m (idx m)).totalDegree
          ≤ ∑ m : Fin d, (if 1 ≤ m.val ∧ m.val < s then A * muSeq A m.val + 1 else 0) :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = ∑ t ∈ Finset.Ico 1 s, (A * muSeq A t + 1) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun m _ => m.val)
              (fun m hm => Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2)
              (fun m₁ _ m₂ _ heq => Fin.ext heq)
              (fun t ht => ⟨⟨t, by have := (Finset.mem_Ico.mp ht).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ht⟩, rfl⟩)
              (fun _ _ => rfl)
        _ = muSeq A s := sum_Ico_A_mul_muSeq_add_one A hs1
    refine ⟨hmat_deg, fun hrs ht ν => ?_⟩
    have hY := congrFun (towerY_eq_adjProj hd T ω ⟨s - 1, ht⟩) ν
    rw [hY]
    have hs'_eq : s - 1 + 1 = s := by omega
    have hmat_deg' : ∀ (i : Fin (n ⟨0, by omega⟩)) (j : Fin (n ⟨s - 1 + 1, by omega⟩)),
        (towerMat hd T ω (s - 1 + 1) (by omega) (by omega) i j).totalDegree ≤ muSeq A s := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1)
          (hb1 : 1 ≤ b) (hb2 : b ≤ d - 1)
          (i : Fin (n ⟨0, by omega⟩)) (j : Fin (n ⟨a, by omega⟩)),
          (∀ i' j', (towerMat hd T ω b hb1 hb2 i' j').totalDegree ≤ muSeq A b) →
          (towerMat hd T ω a ha1 ha2 i j).totalDegree ≤ muSeq A b := by
        intro a b hab ha1 ha2 hb1 hb2 i j h; subst hab; exact h i j
      intro i j
      exact hgen (s - 1 + 1) s hs'_eq (by omega) (by omega) hs1 hs2 i j hmat_deg
    have hr_eq : towerRank hd T ω (s - 1 + 1) (by omega) (by omega) =
        towerRank hd T ω s hs1 hs2 := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1)
          (hb1 : 1 ≤ b) (hb2 : b ≤ d - 1),
          towerRank hd T ω a ha1 ha2 = towerRank hd T ω b hb1 hb2 := by
        intro a b hab ha1 ha2 hb1 hb2; subst hab; rfl
      exact hgen (s - 1 + 1) s hs'_eq (by omega) (by omega) hs1 hs2
    set r := towerRank hd T ω (s - 1 + 1) (by omega) (by omega)
    have hr_mul : r * muSeq A s ≤ A * muSeq A s := by
      rcases hrs with rfl | hle
      · simp only [muSeq_one, mul_zero, le_rfl]
      · rw [show r = towerRank hd T ω s hs1 hs2 from hr_eq]
        exact Nat.mul_le_mul_right _ hle
    simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      have hdet_deg := MvPolynomial.totalDegree_det_le
        ((towerMat hd T ω (s - 1 + 1) (by omega) (by omega)).submatrix
          (towerI hd T ω (s - 1 + 1) (by omega) (by omega))
          (towerJ hd T ω (s - 1 + 1) (by omega) (by omega)))
        (muSeq A s) (fun _ _ => hmat_deg' _ _)
      rw [Fintype.card_fin] at hdet_deg
      exact Nat.add_le_add_right (hdet_deg.trans hr_mul) 1
    · refine MvPolynomial.totalDegree_finsetSum_le fun α _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hsingle_deg : MvPolynomial.totalDegree ((Pi.single
          (towerJ hd T ω (s - 1 + 1) (by omega) (by omega) α)
          (1 : MvPolynomial (TowerVar d n) F) :
            Fin (n ⟨s - 1 + 1, by omega⟩) → MvPolynomial (TowerVar d n) F) ν) = 0 := by
        simp only [Pi.single_apply]
        split_ifs
        · exact MvPolynomial.totalDegree_one
        · exact MvPolynomial.totalDegree_zero
      rw [hsingle_deg, add_zero]
      refine MvPolynomial.totalDegree_finsetSum_le fun β _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hrpos : 1 ≤ r := Nat.pos_of_ne_zero (Fin.pos α).ne'
      have hadj := totalDegree_adjugate_submatrix_le hmat_deg'
        (towerI hd T ω (s - 1 + 1) (by omega) (by omega))
        (towerJ hd T ω (s - 1 + 1) (by omega) (by omega)) α β
      have hmv : ((towerMat hd T ω (s - 1 + 1) (by omega) (by omega)).mulVec
          (fun ν' => MvPolynomial.X ⟨⟨s - 1, ht⟩, ν'⟩)
          (towerI hd T ω (s - 1 + 1) (by omega) (by omega) β)).totalDegree ≤ muSeq A s + 1 := by
        simp only [Matrix.mulVec, dotProduct]
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]
        exact Nat.add_le_add_right
          (hmat_deg' (towerI hd T ω (s - 1 + 1) (by omega) (by omega) β) j) 1
      calc (((towerMat hd T ω (s - 1 + 1) (by omega) (by omega)).submatrix
              (towerI hd T ω (s - 1 + 1) (by omega) (by omega))
              (towerJ hd T ω (s - 1 + 1) (by omega) (by omega))).adjugate α β).totalDegree +
            ((towerMat hd T ω (s - 1 + 1) (by omega) (by omega)).mulVec _ _).totalDegree
          ≤ (r - 1) * muSeq A s + (muSeq A s + 1) := Nat.add_le_add hadj hmv
        _ = r * muSeq A s + 1 := by
            have : (r - 1) * muSeq A s + muSeq A s = r * muSeq A s := by
              conv_rhs => rw [show r = (r - 1) + 1 by omega]
              ring
            omega
        _ ≤ A * muSeq A s + 1 := Nat.add_le_add_right hr_mul 1

/-! #### Gibbs walk existence of a good anchor and evaluation witness -/

private abbrev modeZero {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩

private abbrev modeNeZero {d : ℕ} (hd : 3 ≤ d) (s : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d - 1) :
    {m : Fin d // m ≠ modeZero hd} :=
  ⟨⟨s, by omega⟩, fun h => Nat.ne_of_gt hs1 (congrArg Fin.val h)⟩

private abbrev SliceTuple (d : ℕ) (n : Fin d → ℕ) (F : Type*) (hd : 3 ≤ d) :=
  ∀ m : {m : Fin d // m ≠ modeZero hd}, Fin (n m.val) → F

private def concreteSliceMat {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (s : ℕ) (_hs1 : 1 ≤ s) (hs2 : s ≤ d - 1)
    (z : SliceTuple d n F hd) : Matrix (Fin (n (modeZero hd))) (Fin (n ⟨s, by omega⟩)) F :=
  fun i j => T fun m =>
    if hm0 : m.val = 0 then castBasisVec (congrArg n (Fin.ext hm0.symm)) i
    else if hms : m.val = s then castBasisVec (congrArg n (Fin.ext hms.symm)) j
    else z ⟨m, fun heq => hm0 (congrArg Fin.val heq)⟩

private lemma concreteSliceMat_update_self {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : s ≤ d - 1) (z : SliceTuple d n F hd) (v : Fin (n ⟨s, by omega⟩) → F) :
    concreteSliceMat hd T s hs1 hs2
      (Function.update z ⟨⟨s, by omega⟩, fun h => by
        have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩ v) =
      concreteSliceMat hd T s hs1 hs2 z := by
  ext i j
  simp only [concreteSliceMat]
  congr 1
  funext m
  split_ifs with hm0 hms
  · rfl
  · rfl
  · exact Function.update_of_ne (fun heq => hms (congrArg (fun x => x.val.val) heq)) _ _

private lemma mem_sliceZeroFinset_iff_concreteSliceMat {F : Type*} [CommRing F] [Fintype F]
    {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1)
    (z : SliceTuple d n F hd) :
    z ∈ sliceZeroFinset (modeZero hd) T ↔
      (concreteSliceMat hd T s hs1 hs2 z).mulVec
        (z ⟨⟨s, by omega⟩, fun h => by
          have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩) = 0 := by
  have hT_eq : ∀ v₀ : Fin (n (modeZero hd)) → F,
      T (extCoord (modeZero hd) z v₀) =
        ∑ i : Fin (n (modeZero hd)), v₀ i *
          (concreteSliceMat hd T s hs1 hs2 z).mulVec
            (z ⟨⟨s, by omega⟩, fun h => by
              have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩) i := fun v₀ => by
    have h1 : extCoord (modeZero hd) z v₀ =
        Function.update (extCoord (modeZero hd) z 0) (modeZero hd)
          (∑ i : Fin (n (modeZero hd)), (v₀ i) • Pi.single i (1 : F)) := by
      rw [← pi_eq_sum_single v₀, update_extCoord]
    rw [h1, isMultilinearOn_map_sum hT (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [isMultilinearOn_map_smul hT (Finset.mem_univ _)]
    congr 1
    set sFin : Fin d := ⟨s, by omega⟩
    have hsne0 : sFin ≠ modeZero hd := fun h => by
      have := congrArg Fin.val h; dsimp only [sFin, modeZero] at this; omega
    have h2 : Function.update (extCoord (modeZero hd) z 0) (modeZero hd) (Pi.single i 1) =
        Function.update (extCoord (modeZero hd) z (Pi.single i 1)) sFin
          (∑ j : Fin (n sFin), (z ⟨sFin, hsne0⟩ j) • Pi.single j (1 : F)) := by
      rw [update_extCoord, ← pi_eq_sum_single (z ⟨sFin, hsne0⟩)]
      funext m
      by_cases hms : m = sFin
      · subst hms
        rw [Function.update_self, extCoord_ne hsne0]
      · rw [Function.update_of_ne hms]
    rw [h2, isMultilinearOn_map_sum hT (Finset.mem_univ sFin)]
    simp only [Matrix.mulVec, dotProduct, concreteSliceMat]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [isMultilinearOn_map_smul hT (Finset.mem_univ sFin), mul_comm]
    congr 2
    funext m
    by_cases hm0 : m = modeZero hd
    · subst hm0
      rw [Function.update_of_ne hsne0.symm, extCoord_self]
      simp only [modeZero, ↓reduceDIte, castBasisVec]
    · by_cases hms : m = sFin
      · subst hms
        have hs0 : sFin.val ≠ 0 := by dsimp only [sFin]; omega
        rw [Function.update_self]
        simp only [hs0, ↓reduceDIte, castBasisVec, sFin]
      · have hm0v : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
        have hmsv : m.val ≠ s := fun h => hms (Fin.ext h)
        rw [Function.update_of_ne hms, extCoord_ne hm0]
        simp only [hm0v, hmsv, ↓reduceDIte]
  rw [mem_sliceZeroFinset_iff]
  constructor
  · intro hz
    funext i
    have hi := hz (Pi.single i 1)
    rw [hT_eq] at hi
    simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using hi
  · intro hmv v₀
    rw [hT_eq, hmv]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma zero_mem_sliceZeroFinset {F : Type*} [CommRing F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (j : Fin d) :
    (0 : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → F) ∈ sliceZeroFinset j T := by
  rw [mem_sliceZeroFinset_iff]
  intro v
  obtain ⟨k, hkj⟩ : ∃ k : Fin d, k ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  have hupd : extCoord j 0 v = Function.update (extCoord j 0 v) k 0 := by
    funext m
    by_cases hm : m = k
    · subst hm
      rw [Function.update_self, extCoord_ne hkj]
      rfl
    · rw [Function.update_of_ne hm]
  rw [hupd]
  exact isMultilinearOn_map_zero hT (Finset.mem_univ k) _

private noncomputable def rankIndicator {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (A s : ℕ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) (z : SliceTuple d n F hd) : ℚ :=
  open Classical in
  if A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z) then 1 else 0

private abbrev sliceModeSub {d : ℕ} (hd : 3 ≤ d) (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    {m : Fin d // m ≠ modeZero hd} :=
  ⟨⟨s, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩

private abbrev mkSliceRest {F : Type*} {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (sSub : {m : Fin d // m ≠ modeZero hd})
    (u : ∀ m : {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub}, Fin (n m.val.val) → F)
    (v : Fin (n sSub.val) → F) : SliceTuple d n F hd :=
  fun m => if h : m = sSub then h ▸ v else u ⟨m, h⟩

private lemma sum_rankIndicator_le {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {A : ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) :
    (Fintype.card F : ℚ) *
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s hs1 hs2 z ≤
        ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  let sSub := sliceModeSub hd s hs1 hs2
  let Rest := ∀ m : {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub}, Fin (n m.val.val) → F
  let mkZ := mkSliceRest (F := F) (n := n) hd sSub
  let e : SliceTuple d n F hd ≃ Rest × (Fin (n sSub.val) → F) :=
    { toFun := fun z => (fun m => z m.val, z sSub)
      invFun := fun p => mkZ p.1 p.2
      left_inv := fun z => by
        funext m
        by_cases h : m = sSub
        · subst h; simp only [mkZ, mkSliceRest, ↓reduceDIte]
        · simp only [mkZ, mkSliceRest, h, ↓reduceDIte]
      right_inv := fun p => by
        apply Prod.ext
        · funext m; simp only [mkZ, mkSliceRest, m.property, ↓reduceDIte]
        · simp only [mkZ, mkSliceRest, ↓reduceDIte] }
  have hmk_upd : ∀ u v, mkZ u v = Function.update (mkZ u 0) sSub v := fun u v => by
    funext m
    by_cases h : m = sSub
    · subst h; simp only [mkZ, mkSliceRest, ↓reduceDIte, Function.update_self]
    · simp only [mkZ, mkSliceRest, h, ↓reduceDIte, Function.update_of_ne h]
  have hnat : Fintype.card F ^ (A + 1) *
      (Finset.univ.filter fun z : SliceTuple d n F hd =>
        z ∈ sliceZeroFinset (modeZero hd) T ∧
          A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z)).card ≤
      ∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val := by
    have hcard_eq : (Finset.univ.filter fun z : SliceTuple d n F hd =>
        z ∈ sliceZeroFinset (modeZero hd) T ∧
          A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z)).card =
        ∑ u : Rest,
          if A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 (mkZ u 0)) then
            Fintype.card F ^ (n sSub.val - detRank (concreteSliceMat hd T s hs1 hs2 (mkZ u 0)))
          else 0 := by
      have hbij : (Finset.univ.filter fun z : SliceTuple d n F hd =>
          z ∈ sliceZeroFinset (modeZero hd) T ∧
            A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z)).card =
          (Finset.univ.filter fun p : Rest × (Fin (n sSub.val) → F) =>
            (concreteSliceMat hd T s hs1 hs2 (mkZ p.1 0)).mulVec p.2 = 0 ∧
              A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 (mkZ p.1 0))).card := by
        refine Finset.card_bij (fun z _ => e z) (fun z hz => ?_)
          (fun z₁ _ z₂ _ h => e.injective h) (fun p hp => ?_)
        · have hz' := (Finset.mem_filter.mp hz).2
          have hzeq : z = Function.update (mkZ (e z).1 0) sSub (e z).2 := by
            rw [← hmk_upd]; exact (e.left_inv z).symm
          have hmat_eq : concreteSliceMat hd T s hs1 hs2 z =
              concreteSliceMat hd T s hs1 hs2 (mkZ (e z).1 0) := by
            conv_lhs => rw [hzeq]
            exact concreteSliceMat_update_self hd T s hs1 hs2 _ _
          have hmv := (mem_sliceZeroFinset_iff_concreteSliceMat hd hT s hs1 hs2 z).mp hz'.1
          rw [hmat_eq] at hmv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv, hmat_eq ▸ hz'.2⟩
        · have hp' := (Finset.mem_filter.mp hp).2
          refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
          · rw [mem_sliceZeroFinset_iff_concreteSliceMat hd hT s hs1 hs2]
            have hmat_eq : concreteSliceMat hd T s hs1 hs2 (e.symm p) =
                concreteSliceMat hd T s hs1 hs2 (mkZ p.1 0) := by
              change concreteSliceMat hd T s hs1 hs2 (mkZ p.1 p.2) = _
              rw [hmk_upd]
              exact concreteSliceMat_update_self hd T s hs1 hs2 _ _
            rw [hmat_eq]
            have hval : e.symm p sSub = p.2 := by
              simp only [e, Equiv.coe_fn_symm_mk, mkZ, mkSliceRest, ↓reduceDIte]
            rw [hval]
            exact hp'.1
          · have hmat_eq : concreteSliceMat hd T s hs1 hs2 (e.symm p) =
                concreteSliceMat hd T s hs1 hs2 (mkZ p.1 0) := by
              change concreteSliceMat hd T s hs1 hs2 (mkZ p.1 p.2) = _
              rw [hmk_upd]
              exact concreteSliceMat_update_self hd T s hs1 hs2 _ _
            rw [hmat_eq]
            exact hp'.2
      rw [hbij, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_eq_sum_ones]
      split_ifs with hr
      · rw [← card_ker_mulVec_eq (concreteSliceMat hd T s hs1 hs2 (mkZ u 0))]
        refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (by
            rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) h)
          (fun v hv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2, hr⟩, rfl⟩, rfl⟩)
        obtain ⟨hp_in, hpu⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hp1, _⟩ := Finset.mem_filter.mp hp_in
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpu] at hp1⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpu
        obtain ⟨_, _, hp2⟩ := Finset.mem_filter.mp hp
        exact hr (hpu ▸ hp2)
    rw [hcard_eq, Finset.mul_sum]
    have hprod_split : (∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val) =
        Fintype.card Rest * Fintype.card F ^ n sSub.val := by
      have hcard_rest : Fintype.card Rest =
          ∏ m : {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub},
            Fintype.card F ^ n m.val.val := by
        simp only [Rest, Fintype.card_pi]
        refine Finset.prod_congr rfl fun m _ => ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcard_rest, mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sSub)]
      congr 1
      refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun m _ => ⟨m.val, Finset.mem_erase.mpr ⟨m.property, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_split]
    calc ∑ u : Rest, Fintype.card F ^ (A + 1) *
            (if A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 (mkZ u 0)) then
              Fintype.card F ^ (n sSub.val - detRank (concreteSliceMat hd T s hs1 hs2 (mkZ u 0)))
            else 0)
        ≤ ∑ _u : Rest, Fintype.card F ^ n sSub.val := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with hr
          · rw [← pow_add]
            have hle : detRank (concreteSliceMat hd T s hs1 hs2 (mkZ u 0)) ≤ n sSub.val :=
              (detRank_le_min (concreteSliceMat hd T s hs1 hs2 (mkZ u 0))).trans (min_le_right _ _)
            exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
          · simp only [mul_zero, Nat.zero_le]
      _ = Fintype.card Rest * Fintype.card F ^ n sSub.val := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hle_nat : Fintype.card F *
      (Finset.univ.filter fun z : SliceTuple d n F hd =>
        z ∈ sliceZeroFinset (modeZero hd) T ∧
          A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z)).card ≤
      (sliceZeroFinset (modeZero hd) T).card := by
    have hmul : Fintype.card F ^ A * (Fintype.card F *
        (Finset.univ.filter fun z : SliceTuple d n F hd =>
          z ∈ sliceZeroFinset (modeZero hd) T ∧
            A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z)).card) ≤
        Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card := by
      calc Fintype.card F ^ A * (Fintype.card F * _)
          = Fintype.card F ^ (A + 1) * _ := by rw [pow_succ, mul_assoc]
        _ ≤ ∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val := hnat
        _ ≤ Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card := hark
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos Fintype.card_pos A)
  have hsum_eq : ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s hs1 hs2 z =
      ((Finset.univ.filter fun z : SliceTuple d n F hd =>
        z ∈ sliceZeroFinset (modeZero hd) T ∧
          A + 1 ≤ detRank (concreteSliceMat hd T s hs1 hs2 z)).card : ℚ) := by
    simp only [rankIndicator, Finset.sum_boole]
    exact congrArg (fun S : Finset (SliceTuple d n F hd) => (S.card : ℚ)) (by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [hsum_eq]
  exact_mod_cast hle_nat

private noncomputable def gibbsStep {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : s ≤ d - 1) (f : SliceTuple d n F hd → ℚ) (z : SliceTuple d n F hd) : ℚ :=
  open Classical in
  let sSub : {m : Fin d // m ≠ modeZero hd} :=
    ⟨⟨s, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩
  let K := Finset.univ.filter fun v : Fin (n sSub.val) → F =>
    Function.update z sSub v ∈ sliceZeroFinset (modeZero hd) T
  (K.card : ℚ)⁻¹ * ∑ v ∈ K, f (Function.update z sSub v)

private lemma gibbsStep_nonneg {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : s ≤ d - 1) {f : SliceTuple d n F hd → ℚ} (hf : ∀ z, 0 ≤ f z)
    (z : SliceTuple d n F hd) : 0 ≤ gibbsStep hd T s hs1 hs2 f z := by
  classical
  simp only [gibbsStep]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun v _ => hf _)

private lemma gibbsStep_update_self {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : s ≤ d - 1) (f : SliceTuple d n F hd → ℚ) (z : SliceTuple d n F hd)
    (w : Fin (n ⟨s, by omega⟩) → F) :
    gibbsStep hd T s hs1 hs2 f
      (Function.update z ⟨⟨s, by omega⟩, fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega⟩ w) =
      gibbsStep hd T s hs1 hs2 f z := by
  classical
  simp only [gibbsStep, Function.update_idem]

private lemma gibbsStep_sum_eq {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1)
    (f : SliceTuple d n F hd → ℚ) :
    ∑ z ∈ sliceZeroFinset (modeZero hd) T, gibbsStep hd T s hs1 hs2 f z =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, f z := by
  classical
  let sSub := sliceModeSub hd s hs1 hs2
  let Rest := ∀ m : {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub}, Fin (n m.val.val) → F
  let mkZ := mkSliceRest (F := F) (n := n) hd sSub
  let proj (z : SliceTuple d n F hd) : Rest := fun m => z m.val
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) f]
  refine Finset.sum_congr rfl fun u _ => ?_
  set Z_u := (sliceZeroFinset (modeZero hd) T).filter fun z => proj z = u
  set K_u := Finset.univ.filter fun v : Fin (n sSub.val) → F =>
    Function.update (mkZ u 0) sSub v ∈ sliceZeroFinset (modeZero hd) T
  have hbij : ∀ (g : SliceTuple d n F hd → ℚ),
      ∑ z ∈ Z_u, g z = ∑ v ∈ K_u, g (Function.update (mkZ u 0) sSub v) := fun g => by
    refine Finset.sum_bij (fun z _ => z sSub) (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ hv => ?_)
      (fun v hv => ⟨Function.update (mkZ u 0) sSub v, ?_, Function.update_self _ _ _⟩)
      (fun z hz => ?_)
    · have hz' := Finset.mem_filter.mp hz
      have hupd : Function.update (mkZ u 0) sSub (z sSub) = z := by
        funext m
        by_cases h : m = sSub
        · subst h; rw [Function.update_self]
        · rw [Function.update_of_ne h]
          simp only [mkZ, mkSliceRest, h, ↓reduceDIte, ← hz'.2, proj]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupd.symm ▸ hz'.1⟩
    · have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      funext m
      by_cases h : m = sSub
      · subst h; exact hv
      · exact (congrFun h1 ⟨m, h⟩).trans (congrFun h2 ⟨m, h⟩).symm
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, ?_⟩
      funext m
      simp only [proj, Function.update_of_ne m.property, mkZ, mkSliceRest, m.property, ↓reduceDIte]
    · have hz' := Finset.mem_filter.mp hz
      have hupd : Function.update (mkZ u 0) sSub (z sSub) = z := by
        funext m
        by_cases h : m = sSub
        · subst h; rw [Function.update_self]
        · rw [Function.update_of_ne h]
          simp only [mkZ, mkSliceRest, h, ↓reduceDIte, ← hz'.2, proj]
      rw [hupd]
  rw [hbij (gibbsStep hd T s hs1 hs2 f), hbij f]
  have hconst : ∀ v ∈ K_u, gibbsStep hd T s hs1 hs2 f (Function.update (mkZ u 0) sSub v) =
      (K_u.card : ℚ)⁻¹ * ∑ w ∈ K_u, f (Function.update (mkZ u 0) sSub w) := fun v _ => by
    rw [gibbsStep_update_self]
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have h0mem : (0 : Fin (n sSub.val) → F) ∈ K_u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mem_sliceZeroFinset_iff_concreteSliceMat hd hT s hs1 hs2]
    rw [Function.update_self, Matrix.mulVec_zero]
  have hKpos : (K_u.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩).ne'
  rw [mul_inv_cancel₀ hKpos, one_mul]

private noncomputable def gibbsChain {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) :
    (k s : ℕ) → (hks : k < s) → (hs2 : s ≤ d - 1) →
    (SliceTuple d n F hd → ℚ) → SliceTuple d n F hd → ℚ
  | 0, _, _, _, f => f
  | k + 1, s, hks, hs2, f =>
    gibbsStep hd T (s - (k + 1)) (by omega) (by omega)
      (gibbsChain hd T k s (by omega) hs2 f)

private lemma gibbsChain_nonneg {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) :
    ∀ (k s : ℕ) (hks : k < s) (hs2 : s ≤ d - 1) {f : SliceTuple d n F hd → ℚ}
      (_hf : ∀ z, 0 ≤ f z) (z : SliceTuple d n F hd),
      0 ≤ gibbsChain hd T k s hks hs2 f z
  | 0, _, _, _, _, hf, z => hf z
  | k + 1, s, hks, hs2, f, hf, z =>
    gibbsStep_nonneg hd T _ (by omega) (by omega)
      (gibbsChain_nonneg hd T k s (by omega) hs2 hf) z

private lemma gibbsChain_sum_eq {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) :
    ∀ (k s : ℕ) (hks : k < s) (hs2 : s ≤ d - 1) (f : SliceTuple d n F hd → ℚ),
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, gibbsChain hd T k s hks hs2 f z =
        ∑ z ∈ sliceZeroFinset (modeZero hd) T, f z
  | 0, _, _, _, _ => rfl
  | k + 1, s, hks, hs2, f => by
    rw [gibbsChain, gibbsStep_sum_eq hd hT, gibbsChain_sum_eq hd hT k s (by omega) hs2 f]

private def mkSliceTuple {F : Type*} {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (v₁ : Fin (n ⟨1, by omega⟩) → F) (ω : Anchor d n F) : SliceTuple d n F hd :=
  fun m => if h1 : m.val.val = 1 then cast (congrArg (fun k => Fin (n k) → F) (Fin.ext h1.symm)) v₁
    else ω ⟨m.val, by
      have hm0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
      omega⟩

private noncomputable def anchorWeight {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) : ℕ :=
  open Classical in
  (Finset.univ.filter fun v₁ : Fin (n ⟨1, by omega⟩) → F =>
    mkSliceTuple hd v₁ ω ∈ sliceZeroFinset (modeZero hd) T).card

private lemma sum_anchorWeight_mul_eq {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F)
    (g : SliceTuple d n F hd → ℚ)
    (hg : ∀ (z : SliceTuple d n F hd) (w : Fin (n ⟨1, by omega⟩) → F),
      g (Function.update z (modeNeZero hd 1 (by omega) (by omega)) w) = g z) :
    ∑ ω : Anchor d n F, (anchorWeight hd T ω : ℚ) * g (mkSliceTuple hd 0 ω) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, g z := by
  classical
  let m1 := modeNeZero hd 1 (by omega) (by omega)
  let proj (z : SliceTuple d n F hd) : Anchor d n F :=
    fun m => z ⟨m.val, fun h => Nat.ne_of_gt (by omega : 0 < m.val.val) (congrArg Fin.val h)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hfiber : ∑ z ∈ sliceZeroFinset (modeZero hd) T with proj z = ω, g z =
      ∑ _z ∈ sliceZeroFinset (modeZero hd) T with proj _z = ω, g (mkSliceTuple hd 0 ω) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hp := (Finset.mem_filter.mp hz).2
    have hupd : Function.update z m1 0 = mkSliceTuple hd 0 ω := by
      funext m
      by_cases hm : m = m1
      · subst hm
        rw [Function.update_self]
        simp only [mkSliceTuple, m1, modeNeZero, ↓reduceDIte, cast_eq]
      · have h1 : m.val.val ≠ 1 := fun h => hm (Subtype.ext (Fin.ext h))
        rw [Function.update_of_ne hm]
        simp only [mkSliceTuple, h1, ↓reduceDIte, ← hp, proj]
    rw [← hg z 0, hupd]
  rw [hfiber, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  symm
  refine Finset.card_bij (fun z _ => z m1)
    (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ h1 => ?_) (fun v₁ hv₁ => ?_)
  · have hz' := Finset.mem_filter.mp hz
    have heq : mkSliceTuple hd (z m1) ω = z := by
      funext m
      by_cases hm : m = m1
      · subst hm
        simp only [mkSliceTuple, m1, modeNeZero, ↓reduceDIte, cast_eq]
      · have hm1 : m.val.val ≠ 1 := fun h => hm (Subtype.ext (Fin.ext h))
        simp only [mkSliceTuple, hm1, ↓reduceDIte, ← hz'.2, proj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hz'.1⟩
  · have h1' := (Finset.mem_filter.mp hz₁).2
    have h2' := (Finset.mem_filter.mp hz₂).2
    funext m
    by_cases hm : m = m1
    · subst hm
      exact h1
    · have hm1 : m.val.val ≠ 1 := fun h => hm (Subtype.ext (Fin.ext h))
      have hm2 : 2 ≤ m.val.val := by
        have hm0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
        omega
      exact (congrFun h1' ⟨m.val, hm2⟩).trans (congrFun h2' ⟨m.val, hm2⟩).symm
  · refine ⟨mkSliceTuple hd v₁ ω, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv₁).2, ?_⟩, ?_⟩
    · funext m
      have hm1 : m.val.val ≠ 1 := by omega
      simp only [proj, mkSliceTuple, hm1, ↓reduceDIte]
    · simp only [mkSliceTuple, m1, modeNeZero, ↓reduceDIte, cast_eq]

private lemma sum_anchorWeight_eq_card {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) :
    ∑ ω : Anchor d n F, (anchorWeight hd T ω : ℚ) =
      ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  have h := sum_anchorWeight_mul_eq hd T (fun _ => (1 : ℚ)) (fun _ _ => rfl)
  simpa only [mul_one, Finset.sum_const, nsmul_eq_mul] using h

private noncomputable def evalTowerTuple {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (t : ℕ) (u : TowerVar d n → F) : SliceTuple d n F hd := fun m =>
  if hlt : m.val.val < t then
    if hlt2 : m.val.val - 1 < d - 2 then
      cast (congrArg (fun k => Fin (n k) → F) (Fin.ext (show m.val.val - 1 + 1 = m.val.val by
        have hm0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
        omega)))
        (fun ν => MvPolynomial.eval u (towerY hd T ω ⟨m.val.val - 1, hlt2⟩ ν))
    else 0
  else if h1 : m.val.val = 1 then 0
  else ω ⟨m.val, by
    have hm0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
    omega⟩

private lemma evalTowerTuple_one {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (u : TowerVar d n → F) :
    evalTowerTuple hd T ω 1 u = mkSliceTuple hd 0 ω := by
  funext m
  have hm0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
  have hnotlt : ¬ (m.val.val < 1) := by omega
  simp only [evalTowerTuple, hnotlt, ↓reduceDIte, mkSliceTuple]
  split_ifs with h1
  · funext i
    rcases m with ⟨⟨mv, hmv⟩, hne⟩
    dsimp only at h1 ⊢
    subst h1
    rfl
  · rfl

private lemma towerMat_map_eval_eq {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (ω : Anchor d n F)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 1) (u : TowerVar d n → F) :
    (towerMat hd T ω t ht1 ht2).map (MvPolynomial.eval u) =
      concreteSliceMat hd T t ht1 ht2 (evalTowerTuple hd T ω t u) := by
  ext i j
  simp only [Matrix.map_apply, towerMat, towerSliceMat, concreteSliceMat]
  have hev : (MvPolynomial.eval u : MvPolynomial (TowerVar d n) F →+* F) =
      (MvPolynomial.aeval u : MvPolynomial (TowerVar d n) F →ₐ[F] F).toRingHom := rfl
  rw [hev]
  change (MvPolynomial.aeval u)
      (extendTensor T (towerSliceArgs hd ω (towerY hd T ω) t ht1 ht2 i j)) = _
  rw [extendTensor_map, extendTensor_self hT]
  congr 1
  funext m
  dsimp only [towerSliceArgs]
  split_ifs with hm0 hms hlt
  · funext ν
    exact castBasisVec_map (MvPolynomial.eval u) _ i ν
  · funext ν
    exact castBasisVec_map (MvPolynomial.eval u) _ j ν
  · have hlt2 : m.val - 1 < d - 2 := by have := m.isLt; omega
    dsimp only [evalTowerTuple]
    simp only [hlt, hlt2, ↓reduceDIte]
    rcases m with ⟨mv, hmv⟩
    dsimp only at hm0 hms hlt hlt2 ⊢
    have hmv_eq : mv - 1 + 1 = mv := by omega
    have heq : (⟨mv - 1 + 1, by omega⟩ : Fin d) = ⟨mv, hmv⟩ := Fin.ext hmv_eq
    have hcast_apply : ∀ (k : Fin d) (hk : (⟨mv - 1 + 1, by omega⟩ : Fin d) = k)
        (v : Fin (n ⟨mv - 1 + 1, by omega⟩) → MvPolynomial (TowerVar d n) F),
        (fun ν => (MvPolynomial.aeval u)
          (cast (congrArg (fun x => Fin (n x) → MvPolynomial (TowerVar d n) F) hk) v ν)) =
        cast (congrArg (fun x => Fin (n x) → F) hk)
          (fun ν => MvPolynomial.eval u (v ν)) := by
      intro k hk v
      subst hk
      rfl
    exact hcast_apply ⟨mv, hmv⟩ heq _
  · have hnotlt : ¬ (m.val < t) := hlt
    have hnot1 : m.val ≠ 1 := by omega
    dsimp only [evalTowerTuple]
    simp only [hnotlt, hnot1, ↓reduceDIte]
    funext ν
    exact MvPolynomial.aeval_C u _

private def patchBlock {F : Type*} {d : ℕ} {n : Fin d → ℕ} (t : Fin (d - 2))
    (u : TowerVar d n → F) (v : Fin (n ⟨t.val + 1, by omega⟩) → F) : TowerVar d n → F :=
  fun x => if h : x.1 = t then v (cast (congrArg (fun k => Fin (n ⟨k.val + 1, by omega⟩)) h) x.2)
    else u x

private lemma eval_patchBlock_of_vars_subset {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    {t : Fin (d - 2)} {p : MvPolynomial (TowerVar d n) F}
    (hvars : p.vars ⊆ varLt d n (t.val + 1)) (u : TowerVar d n → F)
    (v : Fin (n ⟨t.val + 1, by omega⟩) → F) :
    MvPolynomial.eval (patchBlock t u v) p = MvPolynomial.eval u p := by
  refine MvPolynomial.eval₂Hom_congr' rfl (fun x hx _ => ?_) rfl
  have hlt := (Finset.mem_filter.mp (hvars hx)).2
  have hne : x.1 ≠ t := fun h => by
    have : x.1.val = t.val := congrArg Fin.val h
    omega
  simp only [patchBlock, hne, ↓reduceDIte]

private lemma evalTowerTuple_patchBlock_succ {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (ω : Anchor d n F)
    (t : Fin (d - 2)) (u : TowerVar d n → F) (v : Fin (n ⟨t.val + 1, by omega⟩) → F) :
    evalTowerTuple hd T ω (t.val + 2) (patchBlock t u v) =
      Function.update (evalTowerTuple hd T ω (t.val + 1) u)
        ⟨⟨t.val + 1, by omega⟩, fun h => by
          have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩
        (adjProj (concreteSliceMat hd T (t.val + 1) (by omega) (by omega)
            (evalTowerTuple hd T ω (t.val + 1) u))
          (towerI hd T ω (t.val + 1) (by omega) (by omega))
          (towerJ hd T ω (t.val + 1) (by omega) (by omega)) v) := by
  funext m
  by_cases hm : m = ⟨⟨t.val + 1, by omega⟩, fun h => by
      have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩
  · subst hm
    rw [Function.update_self]
    have ht_lt : t.val + 1 - 1 < d - 2 := by have := t.isLt; omega
    simp only [evalTowerTuple, show t.val + 1 < t.val + 2 by omega, ht_lt, ↓reduceDIte]
    have hfin : (⟨t.val + 1 - 1, ht_lt⟩ : Fin (d - 2)) = t := Fin.ext (by dsimp only; omega)
    have ht2 : t.val < d - 2 := t.isLt
    have hcast_eq : ∀ (a : Fin (d - 2)) (ha : a = t)
        (h1 : (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin d) = ⟨t.val + 1, by omega⟩),
        cast (congrArg (fun k => Fin (n k) → F) h1)
          (fun ν => MvPolynomial.eval (patchBlock t u v) (towerY hd T ω a ν)) =
        fun ν => MvPolynomial.eval (patchBlock t u v) (towerY hd T ω t ν) := by
      intro a ha h1; subst ha; rfl
    rw [hcast_eq ⟨t.val + 1 - 1, ht_lt⟩ hfin (Fin.ext (by dsimp only; omega))]
    funext ν
    rw [congrFun (towerY_eq_adjProj hd T ω t) ν, adjProj_map]
    have hmat_eq : (towerMat hd T ω (t.val + 1) (by omega) (by omega)).map
        (MvPolynomial.eval (patchBlock t u v)) =
        concreteSliceMat hd T (t.val + 1) (by omega) (by omega)
          (evalTowerTuple hd T ω (t.val + 1) u) := by
      rw [← towerMat_map_eval_eq hd hT ω (t.val + 1) (by omega) (by omega) u]
      ext i j
      simp only [Matrix.map_apply]
      exact eval_patchBlock_of_vars_subset
        ((towerMat_and_Y_vars_subset hd T ω (t.val + 1) (by omega) (by omega)).1 i j) u v
    rw [hmat_eq]
    refine congrFun (congrArg (adjProj _ _ _) ?_) ν
    funext ν'
    simp only [MvPolynomial.eval_X, patchBlock, ↓reduceDIte, cast_eq]
  · rw [Function.update_of_ne hm]
    have hm_ne : m.val.val ≠ t.val + 1 := fun h => hm (Subtype.ext (Fin.ext h))
    have hm_lt : m.val.val < d := m.val.isLt
    simp only [evalTowerTuple]
    by_cases hlt : m.val.val < t.val + 1
    · have hlt' : m.val.val < t.val + 2 := by omega
      have hlt2 : m.val.val - 1 < d - 2 := by omega
      simp only [hlt, hlt', hlt2, ↓reduceDIte]
      congr 1
      funext ν
      have hvars := (towerMat_and_Y_vars_subset hd T ω m.val.val (by
        have hm0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
        omega) (by omega)).2 hlt2 ν
      have hvars' : (towerY hd T ω ⟨m.val.val - 1, hlt2⟩ ν).vars ⊆ varLt d n (t.val + 1) :=
        hvars.trans fun x hx => by
          simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
      exact eval_patchBlock_of_vars_subset hvars' u v
    · have hnotlt' : ¬ (m.val.val < t.val + 2) := by omega
      simp only [hlt, hnotlt', ↓reduceDIte]

private lemma adjProj_cast_fin {D : Type*} [CommRing D] {m n r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (M : Matrix (Fin m) (Fin n) D) (I : Fin r₂ → Fin m) (J : Fin r₂ → Fin n) (w : Fin n → D) :
    adjProj M (I ∘ Fin.cast hr) (J ∘ Fin.cast hr) w = adjProj M I J w := by
  subst hr
  rfl

private lemma gibbsChain_ge_avg_of_bad {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {A : ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (ω : Anchor d n F)
    (s : ℕ) (hs2 : 2 ≤ s) (hsd : s ≤ d - 1)
    (I' : Fin (A + 1) → Fin (n (modeZero hd)))
    (J' : Fin (A + 1) → Fin (n ⟨s, by omega⟩)) :
    letI := Classical.decEq F
    let Pprod : MvPolynomial (TowerVar d n) F :=
      ((towerMat hd T ω s (by omega) hsd).submatrix I' J').det *
        ∏ j : Fin (s - 1), towerDet hd T ω (j.val + 1) (by omega) (by omega)
    ∀ (k : ℕ) (hks : k < s) (u : TowerVar d n → F),
      let t := s - k
      gibbsChain hd T k s hks hsd (rankIndicator hd T A s (by omega) hsd)
        (evalTowerTuple hd T ω t u) ≥
      ((∏ j : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s},
          Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩ : ℕ) : ℚ)⁻¹ *
        ∑ v : ∀ j : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s},
            Fin (n ⟨j.val.val + 1, by omega⟩) → F,
          if MvPolynomial.eval
            (fun x : TowerVar d n =>
              if hx : t ≤ x.1.val + 1 ∧ x.1.val + 1 < s then v ⟨x.1, hx⟩ x.2 else u x) Pprod ≠ 0
          then (1 : ℚ) else 0 := by
  classical
  intro Pprod k
  induction k with
  | zero =>
    intro hks u
    dsimp only
    have hcard_empty : ∀ (j : {j : Fin (d - 2) // s - 0 ≤ j.val + 1 ∧ j.val + 1 < s}), False :=
      fun j => by
        have := j.property
        omega
    let _ : IsEmpty {j : Fin (d - 2) // s - 0 ≤ j.val + 1 ∧ j.val + 1 < s} := ⟨hcard_empty⟩
    have hprod1 : (∏ j : {j : Fin (d - 2) // s - 0 ≤ j.val + 1 ∧ j.val + 1 < s},
        Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩) = 1 := Fintype.prod_empty _
    rw [hprod1, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
    have hu_eq : (fun x : TowerVar d n =>
        if hx : s - 0 ≤ x.1.val + 1 ∧ x.1.val + 1 < s then
          (default : ∀ j : {j : Fin (d - 2) // s - 0 ≤ j.val + 1 ∧ j.val + 1 < s},
            Fin (n ⟨j.val.val + 1, by omega⟩) → F) ⟨x.1, hx⟩ x.2
        else u x) = u := by
      funext x
      have hnot : ¬ (s - 0 ≤ x.1.val + 1 ∧ x.1.val + 1 < s) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hu_eq, gibbsChain]
    split_ifs with hPprod
    · simp only [rankIndicator]
      have hQne :
          MvPolynomial.eval u (((towerMat hd T ω s (by omega) hsd).submatrix I' J').det) ≠ 0 := by
        intro h0
        apply hPprod
        simp only [Pprod, map_mul, h0, zero_mul]
      have hdet_ne : ((concreteSliceMat hd T s (by omega) hsd
          (evalTowerTuple hd T ω (s - 0) u)).submatrix I' J').det ≠ 0 := by
        have hmap := towerMat_map_eval_eq hd hT ω s (by omega) hsd u
        have hsub : ((concreteSliceMat hd T s (by omega) hsd
            (evalTowerTuple hd T ω (s - 0) u)).submatrix I' J') =
            (MvPolynomial.eval u).mapMatrix
              ((towerMat hd T ω s (by omega) hsd).submatrix I' J') := by
          simp only [Nat.sub_zero]
          rw [← hmap]
          rfl
        rw [hsub, ← RingHom.map_det]
        exact hQne
      have hrge : A + 1 ≤ detRank (concreteSliceMat hd T s (by omega) hsd
          (evalTowerTuple hd T ω (s - 0) u)) :=
        (detMinorProps_of_det_ne_zero hdet_ne).size_le
      simp only [hrge, ↓reduceIte, le_rfl]
    · simp only [rankIndicator]
      split_ifs <;> norm_num
  | succ k ih =>
    intro hks u
    dsimp only
    set t := s - (k + 1)
    have ht1 : 1 ≤ t := by omega
    have hts : t < s := by omega
    have ht_lt : t - 1 < d - 2 := by omega
    set tFin : Fin (d - 2) := ⟨t - 1, ht_lt⟩
    have htFin_val : tFin.val + 1 = t := by
      dsimp only [tFin]
      omega
    by_cases hPt : MvPolynomial.eval u (towerDet hd T ω t ht1 (by omega)) = 0
    · have hzero : ∀ v : ∀ j : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s},
          Fin (n ⟨j.val.val + 1, by omega⟩) → F,
          MvPolynomial.eval (fun x : TowerVar d n =>
            if hx : t ≤ x.1.val + 1 ∧ x.1.val + 1 < s then v ⟨x.1, hx⟩ x.2 else u x) Pprod = 0 := by
        intro v
        simp only [Pprod, map_mul, map_prod]
        apply mul_eq_zero_of_right
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨t - 1, by omega⟩ : Fin (s - 1))) ?_
        have hvars_Pt : (towerDet hd T ω t ht1 (by omega)).vars ⊆ varLt d n t :=
          vars_det_submatrix_subset
            (towerMat_and_Y_vars_subset hd T ω t ht1 (by omega)).1 _ _
        have heq_Pt : MvPolynomial.eval (fun x : TowerVar d n =>
            if hx : t ≤ x.1.val + 1 ∧ x.1.val + 1 < s then v ⟨x.1, hx⟩ x.2 else u x)
            (towerDet hd T ω ((⟨t - 1, by omega⟩ : Fin (s - 1)).val + 1) (by omega) (by omega)) =
            MvPolynomial.eval u (towerDet hd T ω t ht1 (by omega)) := by
          have hdet_eq : towerDet hd T ω ((⟨t - 1, by omega⟩ : Fin (s - 1)).val + 1)
              (by omega) (by omega) = towerDet hd T ω t ht1 (by omega) := by
            congr 1
          rw [hdet_eq]
          refine MvPolynomial.eval₂Hom_congr' rfl (fun x hx _ => ?_) rfl
          have hlt := (Finset.mem_filter.mp (hvars_Pt hx)).2
          have hnot : ¬ (t ≤ x.1.val + 1 ∧ x.1.val + 1 < s) := by omega
          simp only [hnot, ↓reduceDIte]
        rw [heq_Pt, hPt]
      have hsum0 : (∑ v : ∀ j : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s},
            Fin (n ⟨j.val.val + 1, by omega⟩) → F,
          if MvPolynomial.eval (fun x : TowerVar d n =>
            if hx : t ≤ x.1.val + 1 ∧ x.1.val + 1 < s then v ⟨x.1, hx⟩ x.2 else u x) Pprod ≠ 0
          then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        simp only [hzero v, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hsum0, mul_zero]
      exact gibbsChain_nonneg hd T (k + 1) s hks hsd (fun z => by
        simp only [rankIndicator]; split_ifs <;> norm_num) _
    · set M := concreteSliceMat hd T t ht1 (by omega) (evalTowerTuple hd T ω t u)
      have hmapM : (towerMat hd T ω t ht1 (by omega)).map (MvPolynomial.eval u) = M :=
        towerMat_map_eval_eq hd hT ω t ht1 (by omega) u
      have hrM : detRank M = towerRank hd T ω t ht1 (by omega) := by
        rw [← hmapM]
        exact detRank_map_eq (MvPolynomial.eval u) (towerMat hd T ω t ht1 (by omega)) hPt
      have hdetM : (M.submatrix (towerI hd T ω t ht1 (by omega) ∘ Fin.cast hrM)
          (towerJ hd T ω t ht1 (by omega) ∘ Fin.cast hrM)).det ≠ 0 := by
        have hre : M.submatrix (towerI hd T ω t ht1 (by omega) ∘ Fin.cast hrM)
            (towerJ hd T ω t ht1 (by omega) ∘ Fin.cast hrM) =
            Matrix.reindex (finCongr hrM.symm) (finCongr hrM.symm)
              ((MvPolynomial.eval u).mapMatrix ((towerMat hd T ω t ht1 (by omega)).submatrix
                (towerI hd T ω t ht1 (by omega)) (towerJ hd T ω t ht1 (by omega)))) := by
          ext a b
          simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.reindex_apply,
            finCongr_symm, finCongr_apply, RingHom.mapMatrix_apply, ← hmapM, Matrix.map_apply]
        rw [hre, Matrix.det_reindex_self, ← RingHom.map_det]
        exact hPt
      have hadj_cast : ∀ w : Fin (n ⟨t, by omega⟩) → F,
          adjProj M (towerI hd T ω t ht1 (by omega) ∘ Fin.cast hrM)
            (towerJ hd T ω t ht1 (by omega) ∘ Fin.cast hrM) w =
          adjProj M (towerI hd T ω t ht1 (by omega)) (towerJ hd T ω t ht1 (by omega)) w :=
        fun w => adjProj_cast_fin hrM M _ _ w
      set f_next := gibbsChain hd T k s (by omega) hsd (rankIndicator hd T A s (by omega) hsd)
      have hKeq : (Finset.univ.filter fun w : Fin (n ⟨t, by omega⟩) → F =>
          Function.update (evalTowerTuple hd T ω t u)
            (modeNeZero hd t ht1 (by omega)) w ∈ sliceZeroFinset (modeZero hd) T) =
          Finset.univ.filter fun w : Fin (n ⟨t, by omega⟩) → F => M.mulVec w = 0 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_sliceZeroFinset_iff_concreteSliceMat hd hT t ht1 (by omega),
          concreteSliceMat_update_self, Function.update_self]
      have hstep_avg : gibbsChain hd T (k + 1) s hks hsd (rankIndicator hd T A s (by omega) hsd)
            (evalTowerTuple hd T ω t u) =
          ((Fintype.card F ^ n ⟨t, by omega⟩ : ℕ) : ℚ)⁻¹ *
            ∑ w : Fin (n ⟨t, by omega⟩) → F,
              f_next (evalTowerTuple hd T ω (s - k) (patchBlock tFin u
                (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext htFin_val.symm)) w))) := by
        change gibbsStep hd T t ht1 (by omega) f_next (evalTowerTuple hd T ω t u) = _
        simp only [gibbsStep, hKeq]
        rw [adjProj_avg_eq M hdetM (fun w => f_next (Function.update (evalTowerTuple hd T ω t u)
          (modeNeZero hd t ht1 (by omega)) w))]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hadj_cast w]
        have hs_sub : s - k = tFin.val + 2 := by
          dsimp only [tFin, t]
          omega
        have heval_eq := evalTowerTuple_patchBlock_succ hd hT ω tFin u
          (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext htFin_val.symm)) w)
        congr 1
        symm
        rw [hs_sub, heval_eq]
        have hgeneral : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1)
            (hb1 : 1 ≤ b) (hb2 : b ≤ d - 1) (v : Fin (n ⟨b, by omega⟩) → F),
            Function.update (evalTowerTuple hd T ω a u) (modeNeZero hd a ha1 ha2)
              (adjProj (concreteSliceMat hd T a ha1 ha2 (evalTowerTuple hd T ω a u))
                (towerI hd T ω a ha1 ha2) (towerJ hd T ω a ha1 ha2)
                (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext hab.symm)) v)) =
            Function.update (evalTowerTuple hd T ω b u) (modeNeZero hd b hb1 hb2)
              (adjProj (concreteSliceMat hd T b hb1 hb2 (evalTowerTuple hd T ω b u))
                (towerI hd T ω b hb1 hb2) (towerJ hd T ω b hb1 hb2) v) := by
          intro a b hab ha1 ha2 hb1 hb2 v
          subst hab
          rfl
        exact hgeneral (tFin.val + 1) t htFin_val (by omega) (by omega) ht1 (by omega) w
      rw [hstep_avg]
      have hge_ih : ((Fintype.card F ^ n ⟨t, by omega⟩ : ℕ) : ℚ)⁻¹ *
            ∑ w : Fin (n ⟨t, by omega⟩) → F,
              f_next (evalTowerTuple hd T ω (s - k) (patchBlock tFin u
                (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext htFin_val.symm)) w))) ≥
          ((Fintype.card F ^ n ⟨t, by omega⟩ : ℕ) : ℚ)⁻¹ *
            ∑ w : Fin (n ⟨t, by omega⟩) → F,
              (((∏ j : {j : Fin (d - 2) // s - k ≤ j.val + 1 ∧ j.val + 1 < s},
                  Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩ : ℕ) : ℚ)⁻¹ *
                ∑ v' : ∀ j : {j : Fin (d - 2) // s - k ≤ j.val + 1 ∧ j.val + 1 < s},
                    Fin (n ⟨j.val.val + 1, by omega⟩) → F,
                  if MvPolynomial.eval (fun x : TowerVar d n =>
                    if hx : s - k ≤ x.1.val + 1 ∧ x.1.val + 1 < s then v' ⟨x.1, hx⟩ x.2
                    else patchBlock tFin u
                      (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext htFin_val.symm)) w) x)
                    Pprod ≠ 0
                  then (1 : ℚ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ih (by omega) _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      refine le_trans ?_ hge_ih
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← Nat.cast_mul]
      have hprod_eq : (∏ j : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s},
            Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩) =
          Fintype.card F ^ n ⟨t, by omega⟩ *
            ∏ j : {j : Fin (d - 2) // s - k ≤ j.val + 1 ∧ j.val + 1 < s},
              Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩ := by
        let tEl : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s} := ⟨tFin, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ tEl)]
        congr 1
        · congr 2
          exact Fin.ext htFin_val
        · refine Finset.prod_bij (fun j hj => ⟨j.val, by
              have hne : j.val ≠ tFin := fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h)
              have hne' : j.val.val ≠ tFin.val := fun h => hne (Fin.ext h)
              have hj2 := j.property
              dsimp only [tFin, t] at hne' hj2 ⊢
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg
              (Subtype.val : {j : Fin (d - 2) // s - k ≤ j.val + 1 ∧
                  j.val + 1 < s} → Fin (d - 2)) h))
            (fun j _ => ⟨⟨j.val, by
                have := j.property
                dsimp only [t]
                omega⟩,
              Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg (fun x => x.val.val) h
                have := j.property
                dsimp only [tEl, tFin, t] at *
                omega, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
      rw [hprod_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [← Fintype.sum_prod_type']
      let eV : (∀ j : {j : Fin (d - 2) // t ≤ j.val + 1 ∧ j.val + 1 < s},
            Fin (n ⟨j.val.val + 1, by omega⟩) → F) ≃
          (Fin (n ⟨t, by omega⟩) → F) ×
          (∀ j : {j : Fin (d - 2) // s - k ≤ j.val + 1 ∧ j.val + 1 < s},
            Fin (n ⟨j.val.val + 1, by omega⟩) → F) :=
        { toFun := fun v =>
            (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext htFin_val)) (v ⟨tFin, by omega⟩),
              fun j => v ⟨j.val, by
                have := j.property
                dsimp only [t]
                omega⟩)
          invFun := fun p j =>
            if hj : j.val = tFin then
              cast (congrArg (fun x => Fin (n ⟨x.val + 1, by omega⟩) → F) hj.symm)
                (cast (congrArg (fun x => Fin (n x) → F) (Fin.ext htFin_val.symm)) p.1)
            else p.2 ⟨j.val, by
              have hne : j.val.val ≠ tFin.val := fun h => hj (Fin.ext h)
              have hj2 := j.property
              dsimp only [tFin, t] at hne hj2 ⊢
              omega⟩
          left_inv := fun v => by
            funext j
            by_cases hj : j.val = tFin
            · rcases j with ⟨j, hj2⟩
              dsimp only at hj ⊢
              subst hj
              simp only [↓reduceDIte, cast_cast, cast_eq]
            · simp only [hj, ↓reduceDIte]
          right_inv := fun p => by
            apply Prod.ext
            · simp only [↓reduceDIte, cast_cast, cast_eq]
            · funext j
              have hne : j.val ≠ tFin := fun h => by
                have := congrArg Fin.val h
                have := j.property
                dsimp only [tFin, t] at *
                omega
              simp only [hne, ↓reduceDIte] }
      refine le_of_eq (Fintype.sum_equiv eV _ _ fun v => ?_)
      congr 1
      refine congrArg (fun f => MvPolynomial.eval f Pprod ≠ 0) ?_
      funext x
      by_cases hx2 : s - k ≤ x.1.val + 1 ∧ x.1.val + 1 < s
      · have hx1 : s - (k + 1) ≤ x.1.val + 1 ∧ x.1.val + 1 < s := by omega
        simp only [hx1, hx2, and_self, ↓reduceDIte]
        rfl
      · by_cases hx1 : s - (k + 1) ≤ x.1.val + 1 ∧ x.1.val + 1 < s
        · have hxt : x.1 = tFin := Fin.ext (by
            dsimp only [tFin, t]
            omega)
          rcases x with ⟨x1, x2⟩
          dsimp only at hxt hx1 hx2 ⊢
          subst hxt
          have hnot2 : ¬ (s - k ≤ tFin.val + 1) := by
            dsimp only [tFin, t]
            omega
          have hv_eq : cast (congrArg (fun k => Fin (n k) → F)
                (Fin.ext htFin_val.symm : (⟨t, by omega⟩ : Fin d) = ⟨tFin.val + 1, by omega⟩))
              (cast (congrArg (fun k => Fin (n k) → F)
                (Fin.ext htFin_val : (⟨tFin.val + 1, by omega⟩ : Fin d) = ⟨t, by omega⟩))
                (v ⟨tFin, hx1⟩)) = v ⟨tFin, hx1⟩ := by
            rw [cast_cast, cast_eq]
          simp only [hx1, hnot2, false_and, and_self, ↓reduceDIte, patchBlock, eV, Equiv.coe_fn_mk,
            hv_eq, cast_eq]
        · have hne : x.1 ≠ tFin := fun h => hx1 (by
            have := congrArg Fin.val h; dsimp only [tFin, t] at *; omega)
          simp only [hx1, hx2, ↓reduceDIte, patchBlock, hne]

private lemma detRank_towerMat_map_eq {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1) (u : TowerVar d n → F)
    (hdet : MvPolynomial.eval u (towerDet hd T ω s hs1 hs2) ≠ 0) :
    detRank ((towerMat hd T ω s hs1 hs2).map (MvPolynomial.eval u)) =
      towerRank hd T ω s hs1 hs2 :=
  detRank_map_eq (MvPolynomial.eval u) (towerMat hd T ω s hs1 hs2) hdet

private lemma bad_anchor_weight_le_one {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {A : ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val) :
    open Classical in
    (Fintype.card F : ℚ) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d n F =>
        A + 1 ≤ towerRank hd T ω 1 (by omega) (by omega)), (anchorWeight hd T ω : ℚ) ≤
      ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d n F =>
      A + 1 ≤ towerRank hd T ω 1 (by omega) (by omega)), (anchorWeight hd T ω : ℚ) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A 1 (by omega) (by omega) z := by
    rw [← sum_anchorWeight_mul_eq hd T (rankIndicator hd T A 1 (by omega) (by omega)) (fun z w => by
      simp only [rankIndicator, concreteSliceMat_update_self])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hmat1 : concreteSliceMat hd T 1 (by omega) (by omega) (mkSliceTuple hd 0 ω) =
        (towerMat hd T ω 1 (by omega) (by omega)).map (MvPolynomial.eval 0) := by
      rw [towerMat_map_eval_eq hd hT ω 1 (by omega) (by omega) 0, evalTowerTuple_one]
    have hr1 : detRank (concreteSliceMat hd T 1 (by omega) (by omega) (mkSliceTuple hd 0 ω)) =
        towerRank hd T ω 1 (by omega) (by omega) := by
      rw [hmat1]
      have hdet0 : MvPolynomial.eval 0 (towerDet hd T ω 1 (by omega) (by omega)) ≠ 0 := by
        have hvars : (towerDet hd T ω 1 (by omega) (by omega)).vars ⊆ varLt d n 1 :=
          vars_det_submatrix_subset
            (towerMat_and_Y_vars_subset hd T ω 1 (by omega) (by omega)).1
            (towerI hd T ω 1 (by omega) (by omega))
            (towerJ hd T ω 1 (by omega) (by omega))
        have hemp : (towerDet hd T ω 1 (by omega) (by omega)).vars = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have := (Finset.mem_filter.mp (hvars hv)).2
          omega
        have hC := MvPolynomial.vars_eq_empty_iff_eq_C.mp hemp
        intro h0
        apply towerDet_ne_zero hd T ω 1 (by omega) (by omega)
        rw [hC]
        rw [hC, MvPolynomial.eval_C] at h0
        rw [h0, map_zero]
      exact detRank_towerMat_map_eq hd T ω 1 (by omega) (by omega) 0 hdet0
    dsimp only [rankIndicator]
    rw [hr1]
    by_cases hA : A + 1 ≤ towerRank hd T ω 1 (by omega) (by omega)
    · simp only [hA, ↓reduceIte, mul_one]
    · simp only [hA, ↓reduceIte, mul_zero]
  rw [h1]
  exact sum_rankIndicator_le hd hT hark 1 (by omega) (by omega)

private lemma totalDegree_prod_towerDet_le {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (A m : ℕ)
    (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (hrank : ∀ t (ht2 : 2 ≤ t) (htlt : t < m), towerRank hd T ω t (by omega) (by omega) ≤ A) :
    (∏ j : Fin (m - 1), towerDet hd T ω (j.val + 1) (by omega) (by omega)).totalDegree ≤
      ∑ t ∈ Finset.Ico 1 m, A * muSeq A t := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin (m - 1), (towerDet hd T ω (j.val + 1) (by omega) (by omega)).totalDegree
      ≤ ∑ j : Fin (m - 1), A * muSeq A (j.val + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hjlt : j.val + 1 < m := by have := j.isLt; omega
        have hjle : j.val + 1 ≤ d - 1 := by omega
        have hmat_j := (towerMat_and_Y_totalDegree_le hd T ω A (j.val + 1) (by omega)
          hjle (fun t ht2 htlt => hrank t ht2 (htlt.trans hjlt))).1
        have hd_j := MvPolynomial.totalDegree_det_le
          ((towerMat hd T ω (j.val + 1) (by omega) hjle).submatrix
            (towerI hd T ω (j.val + 1) (by omega) hjle)
            (towerJ hd T ω (j.val + 1) (by omega) hjle))
          (muSeq A (j.val + 1)) (fun _ _ => hmat_j _ _)
        rw [Fintype.card_fin] at hd_j
        refine hd_j.trans ?_
        by_cases hj0 : j.val = 0
        · simp only [hj0, zero_add, muSeq_one, mul_zero, le_rfl]
        · exact Nat.mul_le_mul_right _ (hrank (j.val + 1) (by omega) hjlt)
    _ = ∑ t ∈ Finset.Ico 1 m, A * muSeq A t := sum_fin_succ_eq_Ico hm1 (fun t => A * muSeq A t)

private lemma bad_anchor_weight_le_step {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {A : ℕ}
    (hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val)
    (s : ℕ) (hs2 : 2 ≤ s) (hsd : s ≤ d - 1) :
    open Classical in
    (Fintype.card F : ℚ) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d n F =>
        (∀ t (ht2 : 2 ≤ t) (htlt : t < s), towerRank hd T ω t (by omega) (by omega) ≤ A) ∧
          A + 1 ≤ towerRank hd T ω s (by omega) hsd), (anchorWeight hd T ω : ℚ) ≤
      2 * ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  set Es : Finset (Anchor d n F) := Finset.univ.filter fun ω =>
    (∀ t (ht2 : 2 ≤ t) (htlt : t < s), towerRank hd T ω t (by omega) (by omega) ≤ A) ∧
      A + 1 ≤ towerRank hd T ω s (by omega) hsd
  have hhalf : ∀ ω ∈ Es,
      (1 : ℚ) / 2 ≤ gibbsChain hd T (s - 1) s (by omega) hsd
        (rankIndicator hd T A s (by omega) hsd) (mkSliceTuple hd 0 ω) := fun ω hω => by
    have hω' := (Finset.mem_filter.mp hω).2
    obtain ⟨I', J', hQne⟩ := exists_submatrix_det_ne_zero_of_le
      (towerMat hd T ω s (by omega) hsd) hω'.2
    set Pprod : MvPolynomial (TowerVar d n) F :=
      ((towerMat hd T ω s (by omega) hsd).submatrix I' J').det *
        ∏ j : Fin (s - 1), towerDet hd T ω (j.val + 1) (by omega) (by omega)
    have hPne : Pprod ≠ 0 := by
      refine mul_ne_zero hQne ?_
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact towerDet_ne_zero hd T ω (j.val + 1) (by omega) (by omega)
    have hPdeg : Pprod.totalDegree ≤ (A + 2) * muSeq A (d - 1) - (d - 2) := by
      have hmat_s := (towerMat_and_Y_totalDegree_le hd T ω A s (by omega) hsd hω'.1).1
      have hQdeg : (((towerMat hd T ω s (by omega) hsd).submatrix I' J').det).totalDegree ≤
          (A + 1) * muSeq A s := by
        simpa only [Fintype.card_fin] using
          MvPolynomial.totalDegree_det_le ((towerMat hd T ω s (by omega) hsd).submatrix I' J')
            (muSeq A s) (fun _ _ => hmat_s _ _)
      have hPdeg1 := totalDegree_prod_towerDet_le hd T ω A s (by omega) (by omega) hω'.1
      calc Pprod.totalDegree
          ≤ (((towerMat hd T ω s (by omega) hsd).submatrix I' J').det).totalDegree +
              (∏ j : Fin (s - 1), towerDet hd T ω (j.val + 1) (by omega) (by omega)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ (A + 1) * muSeq A s + ∑ t ∈ Finset.Ico 1 s, A * muSeq A t :=
            Nat.add_le_add hQdeg hPdeg1
        _ = (A + 2) * muSeq A s - (s - 1) := delta_eq_sum_deg A hs2
        _ ≤ (A + 2) * muSeq A (d - 1) - (d - 2) := delta_mono A hs2 hsd
    let innerSum (u : TowerVar d n → F) : ℚ :=
      ∑ v : ∀ j : {j : Fin (d - 2) // s - (s - 1) ≤ j.val + 1 ∧ j.val + 1 < s},
          Fin (n ⟨j.val.val + 1, by omega⟩) → F,
        if MvPolynomial.eval
          (fun x : TowerVar d n =>
            if hx : s - (s - 1) ≤ x.1.val + 1 ∧ x.1.val + 1 < s then v ⟨x.1, hx⟩ x.2 else u x)
          Pprod ≠ 0
        then (1 : ℚ) else 0
    have hge_u : ∀ u : TowerVar d n → F,
        gibbsChain hd T (s - 1) s (by omega) hsd
          (rankIndicator hd T A s (by omega) hsd) (mkSliceTuple hd 0 ω) ≥
        ((∏ j : {j : Fin (d - 2) // s - (s - 1) ≤ j.val + 1 ∧ j.val + 1 < s},
            Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩ : ℕ) : ℚ)⁻¹ * innerSum u := fun u => by
      have h := gibbsChain_ge_avg_of_bad hd hT ω s hs2 hsd I' J' (s - 1) (by omega) u
      dsimp only at h
      have hev1 : evalTowerTuple hd T ω (s - (s - 1)) u = mkSliceTuple hd 0 ω := by
        have hs1 : s - (s - 1) = 1 := by omega
        rw [hs1, evalTowerTuple_one]
      rwa [hev1] at h
    set LHS := gibbsChain hd T (s - 1) s (by omega) hsd
      (rankIndicator hd T A s (by omega) hsd) (mkSliceTuple hd 0 ω)
    set N_in := ∏ j : {j : Fin (d - 2) // s - (s - 1) ≤ j.val + 1 ∧ j.val + 1 < s},
      Fintype.card F ^ n ⟨j.val.val + 1, by omega⟩
    have hNin_pos : (0 : ℚ) < (N_in : ℚ) := by
      exact_mod_cast Finset.prod_pos fun j _ => pow_pos Fintype.card_pos _
    set N_all := Fintype.card (TowerVar d n → F)
    have hNall_pos : (0 : ℚ) < (N_all : ℚ) := by exact_mod_cast Fintype.card_pos
    have hsum_all : (N_all : ℚ) * LHS ≥ (N_in : ℚ)⁻¹ * ∑ u : TowerVar d n → F, innerSum u := by
      rw [Finset.mul_sum]
      calc (N_all : ℚ) * LHS
          = ∑ _u : TowerVar d n → F, LHS := by
            simp only [N_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≥ _ := Finset.sum_le_sum fun u _ => hge_u u
    have hdouble : (∑ u : TowerVar d n → F, innerSum u) =
        (N_in : ℚ) * ((Finset.univ.filter fun u : TowerVar d n → F =>
          MvPolynomial.eval u Pprod ≠ 0).card : ℚ) := by
      let V_in := ∀ j : {j : Fin (d - 2) // s - (s - 1) ≤ j.val + 1 ∧ j.val + 1 < s},
        Fin (n ⟨j.val.val + 1, by omega⟩) → F
      let swapFn (p : (TowerVar d n → F) × V_in) : (TowerVar d n → F) × V_in :=
        (fun x => if hx : s - (s - 1) ≤ x.1.val + 1 ∧ x.1.val + 1 < s then p.2 ⟨x.1, hx⟩ x.2
          else p.1 x,
         fun j i => p.1 ⟨j.val, i⟩)
      have hswap_inv : Function.Involutive swapFn := fun ⟨u0, v0⟩ => by
        apply Prod.ext
        · funext x
          dsimp only [swapFn]
          by_cases hx : s - (s - 1) ≤ x.1.val + 1 ∧ x.1.val + 1 < s
          · simp only [hx, and_self, ↓reduceDIte]
          · simp only [hx, ↓reduceDIte]
        · funext j i
          dsimp only [swapFn]
          have hj := j.property
          simp only [hj, and_self, ↓reduceDIte]
      let swapUV : ((TowerVar d n → F) × V_in) ≃ ((TowerVar d n → F) × V_in) :=
        hswap_inv.toPerm
      rw [← Fintype.sum_prod_type']
      have hswap : (∑ p : (TowerVar d n → F) × V_in,
            if MvPolynomial.eval (swapUV p).1 Pprod ≠ 0 then (1 : ℚ) else 0) =
          ∑ p : (TowerVar d n → F) × V_in,
            if MvPolynomial.eval p.1 Pprod ≠ 0 then (1 : ℚ) else 0 :=
        Fintype.sum_equiv swapUV _ _ fun _ => rfl
      change (∑ p : (TowerVar d n → F) × V_in,
          if MvPolynomial.eval (swapUV p).1 Pprod ≠ 0 then (1 : ℚ) else 0) = _
      rw [hswap, Fintype.sum_prod_type]
      have hcard_in : Fintype.card V_in = N_in := by
        simp only [V_in, N_in, Fintype.card_pi]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      trans ∑ u : TowerVar d n → F,
          (N_in : ℚ) * (if MvPolynomial.eval u Pprod ≠ 0 then (1 : ℚ) else 0)
      · refine Finset.sum_congr rfl fun u _ => ?_
        change (∑ _y : V_in, if MvPolynomial.eval u Pprod ≠ 0 then (1 : ℚ) else 0) = _
        rw [Finset.sum_const, Finset.card_univ, hcard_in, nsmul_eq_mul]
      · rw [← Finset.mul_sum, Finset.sum_boole]
    have hsz := schwartz_zippel_half hPne hPdeg hq_2D
    have hsz_q : (N_all : ℚ) ≤
        2 * ((Finset.univ.filter fun u : TowerVar d n → F =>
          MvPolynomial.eval u Pprod ≠ 0).card : ℚ) := by
      rw [show N_all = Fintype.card F ^ Fintype.card (TowerVar d n) from Fintype.card_fun]
      exact_mod_cast hsz
    rw [hdouble, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNin_pos), one_mul] at hsum_all
    nlinarith
  have hsum_le : ((1 : ℚ) / 2) * ∑ ω ∈ Es, (anchorWeight hd T ω : ℚ) ≤
      ∑ ω : Anchor d n F, (anchorWeight hd T ω : ℚ) *
        gibbsChain hd T (s - 1) s (by omega) hsd
          (rankIndicator hd T A s (by omega) hsd) (mkSliceTuple hd 0 ω) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ Es, ((1 : ℚ) / 2) * (anchorWeight hd T ω : ℚ)
        ≤ ∑ ω ∈ Es, (anchorWeight hd T ω : ℚ) *
            gibbsChain hd T (s - 1) s (by omega) hsd
              (rankIndicator hd T A s (by omega) hsd) (mkSliceTuple hd 0 ω) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          rw [mul_comm ((1 : ℚ) / 2)]
          exact mul_le_mul_of_nonneg_left (hhalf ω hω) (Nat.cast_nonneg _)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun ω =>
          mul_nonneg (Nat.cast_nonneg _) (gibbsChain_nonneg hd T (s - 1) s (by omega) hsd
            (fun z => by
              simp only [rankIndicator]
              split_ifs <;> norm_num) _)
  have hstat : ∑ ω : Anchor d n F, (anchorWeight hd T ω : ℚ) *
        gibbsChain hd T (s - 1) s (by omega) hsd
          (rankIndicator hd T A s (by omega) hsd) (mkSliceTuple hd 0 ω) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s (by omega) hsd z := by
    have hupd1 : ∀ (z : SliceTuple d n F hd) (w : Fin (n ⟨1, by omega⟩) → F),
        gibbsChain hd T (s - 1) s (by omega) hsd (rankIndicator hd T A s (by omega) hsd)
          (Function.update z (modeNeZero hd 1 (by omega) (by omega)) w) =
        gibbsChain hd T (s - 1) s (by omega) hsd (rankIndicator hd T A s (by omega) hsd) z := by
      intro z w
      have hstep : ∀ (k : ℕ) (hk : k + 1 < s) (hsk : s - (k + 1) = 1),
          gibbsChain hd T (k + 1) s hk hsd (rankIndicator hd T A s (by omega) hsd)
            (Function.update z (modeNeZero hd 1 (by omega) (by omega)) w) =
          gibbsChain hd T (k + 1) s hk hsd (rankIndicator hd T A s (by omega) hsd) z := by
        intro k hk hsk
        dsimp only [gibbsChain]
        have hgen : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1) (ha : a = 1)
            (g : SliceTuple d n F hd → ℚ),
            gibbsStep hd T a ha1 ha2 g
              (Function.update z (modeNeZero hd 1 (by omega) (by omega)) w) =
            gibbsStep hd T a ha1 ha2 g z := by
          intro a ha1 ha2 ha g
          subst ha
          exact gibbsStep_update_self hd T 1 ha1 ha2 g z w
        exact hgen (s - (k + 1)) (by omega) (by omega) hsk _
      have hgen2 : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : m₁ < s) (h2 : m₂ < s),
          gibbsChain hd T m₁ s h1 hsd (rankIndicator hd T A s (by omega) hsd)
            (Function.update z (modeNeZero hd 1 (by omega) (by omega)) w) =
          gibbsChain hd T m₁ s h1 hsd (rankIndicator hd T A s (by omega) hsd) z →
          gibbsChain hd T m₂ s h2 hsd (rankIndicator hd T A s (by omega) hsd)
            (Function.update z (modeNeZero hd 1 (by omega) (by omega)) w) =
          gibbsChain hd T m₂ s h2 hsd (rankIndicator hd T A s (by omega) hsd) z := by
        intro m₁ m₂ hm h1 h2 hyp
        subst hm
        exact hyp
      exact hgen2 _ _ (show (s - 2) + 1 = s - 1 by omega) (by omega) (by omega)
        (hstep (s - 2) (by omega) (by omega))
    rw [sum_anchorWeight_mul_eq hd T _ hupd1, gibbsChain_sum_eq hd hT]
  have htail := sum_rankIndicator_le hd hT hark s (by omega) hsd
  rw [hstat] at hsum_le
  nlinarith [show (0 : ℚ) ≤ (Fintype.card F : ℚ) from Nat.cast_nonneg _]

private lemma exists_good_anchor_and_eval {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {A : ℕ} (hq : prkFieldThreshold d A ≤ Fintype.card F)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ n k.val) :
    ∃ (ω : Anchor d n F) (u : TowerVar d n → F),
      (∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1), towerRank hd T ω s hs1 hs2 ≤ A) ∧
      (∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1),
        MvPolynomial.eval u (towerDet hd T ω s hs1 hs2) ≠ 0) := by
  classical
  have hnot2 : ¬ (d ≤ 2) := by omega
  have hq_unfold :
      max (2 * d - 2) (2 * ((A + 2) * muSeq A (d - 1) - (d - 2))) ≤ Fintype.card F := by
    simp only [prkFieldThreshold, hnot2, ↓reduceIte] at hq
    have hmu : muSeq A (d - 1) = ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j := by
      simp only [muSeq, show ¬ (d - 1 ≤ 1) by omega, ↓reduceIte]
      rfl
    rwa [hmu]
  have hq_2d : 2 * d - 2 ≤ Fintype.card F := (le_max_left _ _).trans hq_unfold
  have hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F :=
    (le_max_right _ _).trans hq_unfold
  set Z := sliceZeroFinset (modeZero hd) T
  have hZpos : (0 : ℚ) < (Z.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_sliceZeroFinset (by omega) hT _⟩
  have hqpos : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  set E1 : Finset (Anchor d n F) :=
    Finset.univ.filter fun ω => A + 1 ≤ towerRank hd T ω 1 (by omega) (by omega)
  have hE1 := bad_anchor_weight_le_one hd hT hark
  set Good : Finset (Anchor d n F) :=
    Finset.univ.filter fun ω =>
      ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1), towerRank hd T ω s hs1 hs2 ≤ A
  have hgood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let badAt (j : Fin (d - 2)) : Finset (Anchor d n F) :=
      Finset.univ.filter fun ω =>
        (∀ t (ht2 : 2 ≤ t) (htlt : t < j.val + 2), towerRank hd T ω t (by omega) (by omega) ≤ A) ∧
          A + 1 ≤ towerRank hd T ω (j.val + 2) (by omega) (by
            have := j.isLt
            omega)
    have hcover : (Finset.univ : Finset (Anchor d n F)) ⊆ E1 ∪ Finset.univ.biUnion badAt := by
      intro ω _
      have hnot : ω ∉ Good := by
        rw [hemp]
        exact Finset.notMem_empty ω
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot
      by_cases h1 : A + 1 ≤ towerRank hd T ω 1 (by omega) (by omega)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · refine Finset.mem_union_right _ ?_
        have hex : ∃ s, ∃ (_ : 2 ≤ s) (hsd : s ≤ d - 1),
            A + 1 ≤ towerRank hd T ω s (by omega) hsd := by
          rcases hnot with ⟨s, hs1, hsd, hgt⟩
          have hs2 : 2 ≤ s := by
            by_contra hlt
            obtain rfl : s = 1 := by omega
            omega
          exact ⟨s, hs2, hsd, by omega⟩
        let s₀ := Nat.find hex
        rcases Nat.find_spec hex with ⟨hs₀2, hs₀d, hgt₀⟩
        rw [Finset.mem_biUnion]
        refine ⟨⟨s₀ - 2, by omega⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hs₀_eq : (⟨s₀ - 2, by omega⟩ : Fin (d - 2)).val + 2 = s₀ := by
          dsimp only
          omega
        refine ⟨fun t ht2 htlt => ?_, ?_⟩
        · by_contra hgt_t
          exact Nat.find_min hex (by omega) ⟨ht2, by omega, by omega⟩
        · have hgen : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1)
              (hb1 : 1 ≤ b) (hb2 : b ≤ d - 1),
              A + 1 ≤ towerRank hd T ω a ha1 ha2 → A + 1 ≤ towerRank hd T ω b hb1 hb2 := by
            intro a b hab ha1 ha2 hb1 hb2 h
            subst hab
            exact h
          exact hgen s₀ _ hs₀_eq.symm (by omega) hs₀d (by omega) (by omega) hgt₀
    have hsum_all : (Z.card : ℚ) ≤ ∑ ω ∈ E1, (anchorWeight hd T ω : ℚ) +
        ∑ j : Fin (d - 2), ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) := by
      rw [← sum_anchorWeight_eq_card hd T]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcover
        (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
      have hu := Finset.sum_union_inter (s₁ := E1) (s₂ := Finset.univ.biUnion badAt)
        (f := fun ω => (anchorWeight hd T ω : ℚ))
      have hnn : 0 ≤ ∑ ω ∈ E1 ∩ Finset.univ.biUnion badAt, (anchorWeight hd T ω : ℚ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hbi := Finset.sum_biUnion_le_of_nonneg Finset.univ badAt
        (f := fun ω => (anchorWeight hd T ω : ℚ)) (fun _ _ => Nat.cast_nonneg _)
      linarith
    have hmul_q : (Fintype.card F : ℚ) * (Z.card : ℚ) ≤
        ((2 * d - 3 : ℕ) : ℚ) * (Z.card : ℚ) := by
      have h1 : (Fintype.card F : ℚ) * (Z.card : ℚ) ≤
          (Fintype.card F : ℚ) * ∑ ω ∈ E1, (anchorWeight hd T ω : ℚ) +
          ∑ j : Fin (d - 2), (Fintype.card F : ℚ) * ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) := by
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left hsum_all hqpos.le
      refine h1.trans ?_
      have h2 : ∑ j : Fin (d - 2), (Fintype.card F : ℚ) * ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) ≤
          ∑ _j : Fin (d - 2), 2 * (Z.card : ℚ) :=
        Finset.sum_le_sum fun j _ =>
          bad_anchor_weight_le_step hd hq_2D hT hark (j.val + 2) (by omega) (by
            have := j.isLt
            omega)
      have hE1' : (Fintype.card F : ℚ) * ∑ ω ∈ E1, (anchorWeight hd T ω : ℚ) ≤ (Z.card : ℚ) := hE1
      refine (add_le_add hE1' h2).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcoeff : (1 : ℚ) + ((d - 2 : ℕ) : ℚ) * 2 = ((2 * d - 3 : ℕ) : ℚ) := by
        have : 1 + (d - 2) * 2 = 2 * d - 3 := by omega
        exact_mod_cast this
      exact le_of_eq (by
        calc (Z.card : ℚ) + ((d - 2 : ℕ) : ℚ) * (2 * (Z.card : ℚ))
            = ((1 : ℚ) + ((d - 2 : ℕ) : ℚ) * 2) * (Z.card : ℚ) := by ring
          _ = ((2 * d - 3 : ℕ) : ℚ) * (Z.card : ℚ) := by rw [hcoeff])
    have hq_le : (Fintype.card F : ℚ) ≤ ((2 * d - 3 : ℕ) : ℚ) :=
      le_of_mul_le_mul_right hmul_q hZpos
    have hq_nat : Fintype.card F ≤ 2 * d - 3 := by exact_mod_cast hq_le
    omega
  rcases hgood_ne with ⟨ω, hω⟩
  have hω_good : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1), towerRank hd T ω s hs1 hs2 ≤ A :=
    (Finset.mem_filter.mp hω).2
  set Pstar : MvPolynomial (TowerVar d n) F :=
    ∏ j : Fin (d - 1), towerDet hd T ω (j.val + 1) (by omega) (by omega)
  have hPstar_ne : Pstar ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact towerDet_ne_zero hd T ω (j.val + 1) (by omega) (by omega)
  have hPstar_deg : Pstar.totalDegree < Fintype.card F := by
    have hdeg1 : Pstar.totalDegree ≤ ∑ t ∈ Finset.Ico 1 d, A * muSeq A t :=
      totalDegree_prod_towerDet_le hd T ω A d (by omega) le_rfl
        (fun t ht2 htlt => hω_good t (by omega) (by omega))
    have hlt := sum_Ico_A_mul_muSeq_lt_delta A hd
    omega
  obtain ⟨u, _, hu⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hPstar_ne
    (S := (Finset.univ : Finset F)) (by simpa only [Finset.card_univ] using hPstar_deg)
  refine ⟨ω, u, hω_good, fun s hs1 hs2 h0 => hu ?_⟩
  simp only [Pstar, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin (d - 1))) ?_
  have hs_eq : (⟨s - 1, by omega⟩ : Fin (d - 1)).val + 1 = s := by
    dsimp only
    omega
  have heq : towerDet hd T ω ((⟨s - 1, by omega⟩ : Fin (d - 1)).val + 1) (by omega) (by omega) =
      towerDet hd T ω s hs1 hs2 := by
    have hgen : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1)
        (hb1 : 1 ≤ b) (hb2 : b ≤ d - 1),
        towerDet hd T ω a ha1 ha2 = towerDet hd T ω b hb1 hb2 := by
      intro a b hab ha1 ha2 hb1 hb2
      subst hab
      rfl
    exact hgen _ _ hs_eq _ _ hs1 hs2
  rw [heq, h0]

/-! #### Backward dual-number induction (Lemma 4.3) and Theorem A -/

private lemma extendTensor_dualPair_snd {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {d : ℕ} {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (s : Fin d)
    (Z : ∀ k : Fin d, Fin (n k) → R) (u v : Fin (n s) → R) :
    (extendTensor (R := DualPair R) T (fun k =>
      if h : k = s then
        fun i => DualPair.mk (u (cast (congrArg (fun m => Fin (n m)) h) i))
          (v (cast (congrArg (fun m => Fin (n m)) h) i))
      else fun i => DualPair.inl (Z k i))).snd =
    extendTensor (R := R) T (Function.update Z s v) := by
  simp only [extendTensor, DualPair.snd_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hprod_inl : (∏ k ∈ Finset.univ.erase s,
      (if h : k = s then
        fun i => DualPair.mk (u (cast (congrArg (fun m => Fin (n m)) h) i))
          (v (cast (congrArg (fun m => Fin (n m)) h) i))
      else fun i => DualPair.inl (Z k i)) (idx k)) =
      DualPair.inl (∏ k ∈ Finset.univ.erase s, Z k (idx k)) := by
    change _ = DualPair.inlHom (∏ k ∈ Finset.univ.erase s, Z k (idx k))
    rw [map_prod DualPair.inlHom]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ s := Finset.ne_of_mem_erase hk
    simp only [hne, ↓reduceDIte]
    rfl
  have hprod_upd : ∏ k ∈ Finset.univ.erase s, Function.update Z s v k (idx k) =
      ∏ k ∈ Finset.univ.erase s, Z k (idx k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod_inl, hprod_upd, Function.update_self]
  simp only [↓reduceDIte, cast_eq]
  change (DualPair.inl (algebraMap F R (T fun k => Pi.single (idx k) 1)) *
      (DualPair.mk (u (idx s)) (v (idx s)) *
        DualPair.inl (∏ k ∈ Finset.univ.erase s, Z k (idx k)))).snd = _
  change algebraMap F R (T fun k => Pi.single (idx k) 1) *
      (u (idx s) * 0 + v (idx s) * ∏ k ∈ Finset.univ.erase s, Z k (idx k)) +
      0 * (u (idx s) * ∏ k ∈ Finset.univ.erase s, Z k (idx k)) = _
  ring

private noncomputable def evalDual {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (u : TowerVar d n → F) (lv : ℕ) (_hlv : lv ≤ d - 2)
    (x : ∀ k : Fin d, Fin (n k) → F) :
    MvPolynomial (TowerVar d n) F →ₐ[F] IterDual F lv :=
  MvPolynomial.aeval fun v : TowerVar d n =>
    if hle : v.1.val + 1 ≤ lv then
      liftDual F hle (DualPair.mk
        (algebraMap F (IterDual F v.1.val) (u v))
        (algebraMap F (IterDual F v.1.val) (x ⟨v.1.val + 1, by omega⟩ v.2)))
    else 0

private lemma isDualMultilinear_evalDual {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (u : TowerVar d n → F) (lv : ℕ) (hlv : lv ≤ d - 2)
    (p : MvPolynomial (TowerVar d n) F) :
    IsDualMultilinear lv hlv ∅ (fun x => evalDual hd u lv hlv x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [evalDual, MvPolynomial.aeval_C] using isDualMultilinear_const hlv a
  | add p q hp hq =>
    simpa only [map_add] using isDualMultilinear_add hp hq
  | mul_X p v hp =>
    simp only [map_mul]
    refine isDualMultilinear_mul_empty_left hp ?_
    simp only [evalDual, MvPolynomial.aeval_X]
    split_ifs with hle
    · refine isDualMultilinear_liftDual hle hlv (Finset.empty_subset _) ?_
      refine isDualMultilinear_pair (by omega) (Finset.empty_subset _)
        (isDualMultilinear_const (by omega) (u v)) ?_
      have hmem : (⟨v.1.val + 1, by omega⟩ : Fin d) ∈ freeModes d v.1.val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩
      exact isDualMultilinear_coord (lv := v.1.val) (by omega) hmem v.2
    · exact isDualMultilinear_zero hlv (Finset.empty_subset _)

private lemma map_evalDual_of_vars {F R : Type*} [Field F] [CommRing R] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (u : TowerVar d n → F) {lv : ℕ} (hlv : lv ≤ d - 2)
    (x : ∀ k : Fin d, Fin (n k) → F) {p : MvPolynomial (TowerVar d n) F}
    (hvars : p.vars ⊆ varLt d n (lv + 1)) (φ : IterDual F lv →+* R) (g : F →+* R)
    (hcomp : φ.comp (algebraMap F (IterDual F lv)) = g) (val : TowerVar d n → R)
    (hval : ∀ (v : TowerVar d n) (hle : v.1.val + 1 ≤ lv),
      φ (liftDual F hle (DualPair.mk (algebraMap F (IterDual F v.1.val) (u v))
        (algebraMap F (IterDual F v.1.val) (x ⟨v.1.val + 1, by omega⟩ v.2)))) = val v) :
    φ (evalDual hd u lv hlv x p) = MvPolynomial.eval₂ g val p := by
  simp only [evalDual, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.hom_eval₂, hcomp]
  change (MvPolynomial.eval₂Hom g _) p = (MvPolynomial.eval₂Hom g val) p
  refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
  have hlt := (Finset.mem_filter.mp (hvars hv)).2
  have hle : v.1.val + 1 ≤ lv := by omega
  simp only [hle, ↓reduceDIte]
  exact hval v hle

private lemma evalDual_lift_succ {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (u : TowerVar d n → F) {lv : ℕ} (hlv : lv + 1 ≤ d - 2)
    (x : ∀ k : Fin d, Fin (n k) → F) {p : MvPolynomial (TowerVar d n) F}
    (hvars : p.vars ⊆ varLt d n (lv + 1)) :
    evalDual hd u (lv + 1) hlv x p = DualPair.inl (evalDual hd u lv (by omega) x p) := by
  symm
  change DualPair.inlHom (R := IterDual F lv) (evalDual hd u lv (by omega) x p) =
    evalDual hd u (lv + 1) hlv x p
  rw [map_evalDual_of_vars hd u (by omega) x hvars (DualPair.inlHom (R := IterDual F lv))
    (algebraMap F (IterDual F (lv + 1))) (RingHom.ext fun _ => rfl)
    (fun v => if hle : v.1.val + 1 ≤ lv + 1 then
      liftDual F hle (DualPair.mk (algebraMap F (IterDual F v.1.val) (u v))
        (algebraMap F (IterDual F v.1.val) (x ⟨v.1.val + 1, by omega⟩ v.2))) else 0)]
  · rfl
  · intro v hle
    have hle2 : v.1.val + 1 ≤ lv + 1 := by omega
    simp only [hle2, ↓reduceDIte]
    exact (liftDual_succ hle _).symm

private lemma evalDual_lift {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (u : TowerVar d n → F) {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂) (hlv₂ : lv₂ ≤ d - 2)
    (x : ∀ k : Fin d, Fin (n k) → F) {p : MvPolynomial (TowerVar d n) F}
    (hvars : p.vars ⊆ varLt d n (lv₁ + 1)) :
    evalDual hd u lv₂ hlv₂ x p = liftDual F h (evalDual hd u lv₁ (by omega) x p) := by
  induction lv₂ with
  | zero =>
    have h0 : lv₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    rw [liftDual_refl]
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · rw [liftDual_succ hlt, ← ih hlt (by omega)]
      refine evalDual_lift_succ hd u hlv₂ x (hvars.trans fun v hv => ?_)
      simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    · have heq : lv₁ = lv₂ + 1 := by omega
      subst heq
      rw [liftDual_refl]

private lemma constCoeff_evalDual {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (u : TowerVar d n → F) (lv : ℕ) (hlv : lv ≤ d - 2) (x : ∀ k : Fin d, Fin (n k) → F)
    {p : MvPolynomial (TowerVar d n) F} (hvars : p.vars ⊆ varLt d n (lv + 1)) :
    constCoeff F lv (evalDual hd u lv hlv x p) = MvPolynomial.eval u p := by
  change (constCoeff F lv).toRingHom (evalDual hd u lv hlv x p) =
    MvPolynomial.eval₂ (RingHom.id F) u p
  refine map_evalDual_of_vars hd u hlv x hvars (constCoeff F lv).toRingHom (RingHom.id F)
    (RingHom.ext fun c => (constCoeff F lv).commutes c) u fun v hle => ?_
  change constCoeff F lv (liftDual F hle _) = u v
  rw [constCoeff_liftDual]
  change constCoeff F v.1.val (algebraMap F (IterDual F v.1.val) (u v)) = u v
  exact (constCoeff F v.1.val).commutes (u v)

private noncomputable def pDual {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : ∀ k : Fin d, Fin (n k) → F) : IterDual F lv :=
  evalDual hd u lv hlv x (towerDet hd T ω (lv + 1) (by omega) (by omega))

private lemma pDual_mul_dualInv {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (lv : ℕ) (hlv : lv ≤ d - 2)
    (hu : MvPolynomial.eval u (towerDet hd T ω (lv + 1) (by omega) (by omega)) ≠ 0)
    (x : ∀ k : Fin d, Fin (n k) → F) :
    pDual hd T ω u lv hlv x * dualInv F lv (pDual hd T ω u lv hlv x) = 1 := by
  refine mul_dualInv_of_constCoeff_ne_zero ?_
  have hvars : (towerDet hd T ω (lv + 1) (by omega) (by omega)).vars ⊆ varLt d n (lv + 1) :=
    vars_det_submatrix_subset (towerMat_and_Y_vars_subset hd T ω (lv + 1) (by omega) (by omega)).1
      (towerI hd T ω (lv + 1) (by omega) (by omega))
      (towerJ hd T ω (lv + 1) (by omega) (by omega))
  rw [pDual, constCoeff_evalDual hd u lv hlv x hvars]
  exact hu

private noncomputable def betaCoeff {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)))
    (x : ∀ k : Fin d, Fin (n k) → F) (v : Fin (n ⟨lv + 1, by omega⟩) → F) : IterDual F lv :=
  dualInv F lv (pDual hd T ω u lv hlv x) *
    ∑ β : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)),
      ∑ ν : Fin (n ⟨lv + 1, by omega⟩),
        evalDual hd u lv hlv x
          (((towerMat hd T ω (lv + 1) (by omega) (by omega)).submatrix
            (towerI hd T ω (lv + 1) (by omega) (by omega))
            (towerJ hd T ω (lv + 1) (by omega) (by omega))).adjugate α β) *
        evalDual hd u lv hlv x
          (towerMat hd T ω (lv + 1) (by omega) (by omega)
            (towerI hd T ω (lv + 1) (by omega) (by omega) β) ν) *
        algebraMap F (IterDual F lv) (v ν)

private lemma isDualMultilinear_betaCoeff_const {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (u : TowerVar d n → F) (lv : ℕ) (hlv : lv ≤ d - 2)
    (α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)))
    (v : Fin (n ⟨lv + 1, by omega⟩) → F) :
    IsDualMultilinear lv hlv ∅ (fun x => betaCoeff hd T ω u lv hlv α x v) :=
  isDualMultilinear_mul_empty_left
    (isDualMultilinear_dualInv (isDualMultilinear_evalDual hd u lv hlv _))
    (isDualMultilinear_sum (Finset.empty_subset _) _ _ fun _ _ =>
      isDualMultilinear_sum (Finset.empty_subset _) _ _ fun ν _ =>
        isDualMultilinear_mul_empty_right
          (isDualMultilinear_mul_empty_left
            (isDualMultilinear_evalDual hd u lv hlv _)
            (isDualMultilinear_evalDual hd u lv hlv _))
          (isDualMultilinear_const hlv (v ν)))

private lemma isDualMultilinear_betaCoeff_x {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (u : TowerVar d n → F) (lv : ℕ) (hlv : lv ≤ d - 2)
    (α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega))) :
    IsDualMultilinear lv hlv {⟨lv + 1, by omega⟩}
      (fun x => betaCoeff hd T ω u lv hlv α x (x ⟨lv + 1, by omega⟩)) := by
  have hs_free : (⟨lv + 1, by omega⟩ : Fin d) ∈ freeModes d lv := succ_mem_freeModes (by omega)
  have hS := Finset.singleton_subset_iff.mpr hs_free
  exact isDualMultilinear_mul_empty_left
    (isDualMultilinear_dualInv (isDualMultilinear_evalDual hd u lv hlv _))
    (isDualMultilinear_sum hS _ _ fun _ _ =>
      isDualMultilinear_sum hS _ _ fun ν _ =>
        isDualMultilinear_mul_empty_left
          (isDualMultilinear_mul_empty_left
            (isDualMultilinear_evalDual hd u lv hlv _)
            (isDualMultilinear_evalDual hd u lv hlv _))
          (isDualMultilinear_coord (lv := lv) hlv hs_free ν))

private noncomputable def piDual {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : ∀ k : Fin d, Fin (n k) → F)
    (v : Fin (n ⟨lv + 1, by omega⟩) → F) : Fin (n ⟨lv + 1, by omega⟩) → IterDual F lv := fun ν =>
  algebraMap F (IterDual F lv) (v ν) -
    ∑ α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)),
      betaCoeff hd T ω u lv hlv α x v *
        ((Pi.single (towerJ hd T ω (lv + 1) (by omega) (by omega) α) (1 : IterDual F lv) :
          Fin (n ⟨lv + 1, by omega⟩) → IterDual F lv) ν)

private noncomputable def scriptY {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (t : Fin (d - 2)) (x : ∀ k : Fin d, Fin (n k) → F) :
    Fin (n ⟨t.val + 1, by omega⟩) → IterDual F (t.val + 1) := fun ν =>
  DualPair.mk
    (piDual hd T ω u t.val (by omega) x (fun i => u ⟨t, i⟩) ν)
    (piDual hd T ω u t.val (by omega) x (x ⟨t.val + 1, by omega⟩) ν)

private lemma isDualMultilinear_scriptY {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (t : Fin (d - 2)) (ν : Fin (n ⟨t.val + 1, by omega⟩)) :
    IsDualMultilinear (t.val + 1) (by omega) ∅ (fun x => scriptY hd T ω u t x ν) := by
  refine isDualMultilinear_pair (by omega) (Finset.empty_subset _) ?_ ?_
  · refine isDualMultilinear_sub (isDualMultilinear_const (by omega) _)
      (isDualMultilinear_sum (Finset.empty_subset _) _ _ fun α _ =>
        isDualMultilinear_mul_empty_right
          (isDualMultilinear_betaCoeff_const hd T ω u t.val (by omega) α _) ?_)
    simp only [Pi.single_apply]
    split_ifs
    · simpa only [map_one] using isDualMultilinear_const (lv := t.val) (by omega) (1 : F)
    · exact isDualMultilinear_zero (lv := t.val) (by omega) (Finset.empty_subset _)
  · have hs_free : (⟨t.val + 1,
      by omega⟩ : Fin d) ∈ freeModes d t.val := succ_mem_freeModes (by omega)
    have hS := Finset.singleton_subset_iff.mpr hs_free
    refine isDualMultilinear_sub (isDualMultilinear_coord (lv := t.val) (by omega) hs_free ν)
      (isDualMultilinear_sum hS _ _ fun α _ =>
        isDualMultilinear_mul_empty_right
          (isDualMultilinear_betaCoeff_x hd T ω u t.val (by omega) α) ?_)
    simp only [Pi.single_apply]
    split_ifs
    · simpa only [map_one] using isDualMultilinear_const (lv := t.val) (by omega) (1 : F)
    · exact isDualMultilinear_zero (lv := t.val) (by omega) (Finset.empty_subset _)

private lemma evalDual_towerY_eq {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (t : Fin (d - 2))
    (hu : MvPolynomial.eval u (towerDet hd T ω (t.val + 1) (by omega) (by omega)) ≠ 0)
    (x : ∀ k : Fin d, Fin (n k) → F) (ν : Fin (n ⟨t.val + 1, by omega⟩)) :
    evalDual hd u (t.val + 1) (by omega) x (towerY hd T ω t ν) =
      DualPair.inl (pDual hd T ω u t.val (by omega) x) * scriptY hd T ω u t x ν := by
  have hs1 : 1 ≤ t.val + 1 := by omega
  have hs2 : t.val + 1 ≤ d - 1 := by have := t.isLt; omega
  rw [congrFun (towerY_eq_adjProj hd T ω t) ν]
  have hvarsM : ∀ i j, (towerMat hd T ω (t.val + 1) hs1 hs2 i j).vars ⊆ varLt d n (t.val + 1) :=
    (towerMat_and_Y_vars_subset hd T ω (t.val + 1) hs1 hs2).1
  have hvarsDet : (towerDet hd T ω (t.val + 1) hs1 hs2).vars ⊆ varLt d n (t.val + 1) :=
    vars_det_submatrix_subset hvarsM (towerI hd T ω (t.val + 1) hs1 hs2)
      (towerJ hd T ω (t.val + 1) hs1 hs2)
  have hvarsAdj : ∀ α β,
      (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
        (towerI hd T ω (t.val + 1) hs1 hs2)
        (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β).vars ⊆ varLt d n (t.val + 1) :=
    fun α β => vars_adjugate_submatrix_subset hvarsM
      (towerI hd T ω (t.val + 1) hs1 hs2) (towerJ hd T ω (t.val + 1) hs1 hs2) α β
  have hevX : ∀ i : Fin (n ⟨t.val + 1, by omega⟩),
      evalDual hd u (t.val + 1) (by omega) x (MvPolynomial.X ⟨t, i⟩) =
        DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, i⟩))
          (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ i)) := fun i => by
    simp only [evalDual, MvPolynomial.aeval_X, show t.val + 1 ≤ t.val + 1 by omega, ↓reduceDIte]
    exact liftDual_refl _
  have hpinv := pDual_mul_dualInv hd T ω u t.val (by omega) hu x
  have hdet_ev : evalDual hd u (t.val + 1) (by omega) x (towerDet hd T ω (t.val + 1) hs1 hs2) =
      DualPair.inl (pDual hd T ω u t.val (by omega) x) :=
    evalDual_lift_succ hd u (by omega) x hvarsDet
  have hM_ev : ∀ i j,
      evalDual hd u (t.val + 1) (by omega) x (towerMat hd T ω (t.val + 1) hs1 hs2 i j) =
      DualPair.inl (evalDual hd u t.val (by omega) x (towerMat hd T ω (t.val + 1) hs1 hs2 i j)) :=
    fun i j => evalDual_lift_succ hd u (by omega) x (hvarsM i j)
  have hAdj_ev : ∀ α β, evalDual hd u (t.val + 1) (by omega) x
      (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
        (towerI hd T ω (t.val + 1) hs1 hs2)
        (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β) =
      DualPair.inl (evalDual hd u t.val (by omega) x
        (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
          (towerI hd T ω (t.val + 1) hs1 hs2)
          (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β)) := fun α β =>
    evalDual_lift_succ hd u (by omega) x (hvarsAdj α β)
  have hSingle_ev : ∀ α, evalDual hd u (t.val + 1) (by omega) x
      ((Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α)
        (1 : MvPolynomial (TowerVar d n) F) : Fin (n ⟨t.val + 1, by omega⟩) → _) ν) =
      DualPair.inl ((Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α)
        (1 : IterDual F t.val) : Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν) := fun α => by
    simp only [Pi.single_apply]
    split_ifs
    · simp only [map_one]; rfl
    · simp only [map_zero]; rfl
  have hp_mul_beta : ∀ (v : Fin (n ⟨t.val + 1, by omega⟩) → F) α,
      pDual hd T ω u t.val (by omega) x * betaCoeff hd T ω u t.val (by omega) α x v =
      ∑ β : Fin (towerRank hd T ω (t.val + 1) hs1 hs2), ∑ i : Fin (n ⟨t.val + 1, by omega⟩),
        evalDual hd u t.val (by omega) x
          (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
            (towerI hd T ω (t.val + 1) hs1 hs2)
            (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β) *
        evalDual hd u t.val (by omega) x
          (towerMat hd T ω (t.val + 1) hs1 hs2 (towerI hd T ω (t.val + 1) hs1 hs2 β) i) *
        algebraMap F (IterDual F t.val) (v i) := fun v α => by
    dsimp only [betaCoeff]
    rw [← mul_assoc, hpinv, one_mul]
  -- Evaluate adjProj coordinate via algebra hom properties
  have hLHS : evalDual hd u (t.val + 1) (by omega) x
      (adjProj (towerMat hd T ω (t.val + 1) hs1 hs2)
        (towerI hd T ω (t.val + 1) hs1 hs2) (towerJ hd T ω (t.val + 1) hs1 hs2)
        (fun j => MvPolynomial.X ⟨t, j⟩) ν) =
      DualPair.inl (pDual hd T ω u t.val (by omega) x) *
        DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, ν⟩))
          (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ ν)) -
      ∑ α : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
        (∑ β : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
          DualPair.inl (evalDual hd u t.val (by omega) x
            (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
              (towerI hd T ω (t.val + 1) hs1 hs2)
              (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β)) *
          ∑ i : Fin (n ⟨t.val + 1, by omega⟩),
            DualPair.inl (evalDual hd u t.val (by omega) x
              (towerMat hd T ω (t.val + 1) hs1 hs2 (towerI hd T ω (t.val + 1) hs1 hs2 β) i)) *
            DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, i⟩))
              (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ i))) *
        DualPair.inl ((Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α)
          (1 : IterDual F t.val) : Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν) := by
    dsimp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sub, map_mul,
      map_sum, Matrix.mulVec, dotProduct]
    change evalDual hd u (t.val + 1) (by omega) x (towerDet hd T ω (t.val + 1) hs1 hs2) * _ - _ = _
    rw [hdet_ev, hevX ν]
    apply congrArg (DualPair.inl (pDual hd T ω u t.val (by omega) x) *
      DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, ν⟩))
        (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ ν)) - ·)
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hSingle_ev α]
    apply congrArg (· * DualPair.inl ((Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α)
      (1 : IterDual F t.val) : Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν))
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hAdj_ev α β]
    apply congrArg (DualPair.inl (evalDual hd u t.val (by omega) x
      (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
        (towerI hd T ω (t.val + 1) hs1 hs2)
        (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β)) * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM_ev _ i, hevX i]
  rw [hLHS]
  apply DualPair.ext
  · change pDual hd T ω u t.val (by omega) x * algebraMap F (IterDual F t.val) (u ⟨t, ν⟩) -
        DualPair.fst (∑ α : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
          (∑ β : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
            DualPair.inl (evalDual hd u t.val (by omega) x
              (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
                (towerI hd T ω (t.val + 1) hs1 hs2)
                (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β)) *
            ∑ i : Fin (n ⟨t.val + 1, by omega⟩),
              DualPair.inl (evalDual hd u t.val (by omega) x
                (towerMat hd T ω (t.val + 1) hs1 hs2 (towerI hd T ω (t.val + 1) hs1 hs2 β) i)) *
              DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, i⟩))
                (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ i))) *
          DualPair.inl ((Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α)
            (1 : IterDual F t.val) : Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν)) =
      pDual hd T ω u t.val (by omega) x *
        (algebraMap F (IterDual F t.val) (u ⟨t, ν⟩) -
          ∑ α, betaCoeff hd T ω u t.val (by omega) α x (fun i => u ⟨t, i⟩) *
            (Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α) (1 : IterDual F t.val) :
              Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν)
    rw [mul_sub, Finset.mul_sum]
    congr 1
    rw [DualPair.fst_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc, hp_mul_beta]
    change DualPair.fst (∑ β : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
      DualPair.inl (evalDual hd u t.val (by omega) x
        (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
          (towerI hd T ω (t.val + 1) hs1 hs2)
          (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β)) *
      ∑ i : Fin (n ⟨t.val + 1, by omega⟩),
        DualPair.inl (evalDual hd u t.val (by omega) x
          (towerMat hd T ω (t.val + 1) hs1 hs2 (towerI hd T ω (t.val + 1) hs1 hs2 β) i)) *
        DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, i⟩))
          (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ i))) * _ = _
    congr 1
    rw [DualPair.fst_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    change _ * DualPair.fst (∑ i : Fin (n ⟨t.val + 1, by omega⟩), _) = _
    rw [DualPair.fst_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (mul_assoc _ _ _).symm
  · change (pDual hd T ω u t.val (by omega) x *
        algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ ν) +
        0 * algebraMap F (IterDual F t.val) (u ⟨t, ν⟩)) -
        DualPair.snd (∑ α : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
          (∑ β : Fin (towerRank hd T ω (t.val + 1) hs1 hs2),
            DualPair.inl (evalDual hd u t.val (by omega) x
              (((towerMat hd T ω (t.val + 1) hs1 hs2).submatrix
                (towerI hd T ω (t.val + 1) hs1 hs2)
                (towerJ hd T ω (t.val + 1) hs1 hs2)).adjugate α β)) *
            ∑ i : Fin (n ⟨t.val + 1, by omega⟩),
              DualPair.inl (evalDual hd u t.val (by omega) x
                (towerMat hd T ω (t.val + 1) hs1 hs2 (towerI hd T ω (t.val + 1) hs1 hs2 β) i)) *
              DualPair.mk (algebraMap F (IterDual F t.val) (u ⟨t, i⟩))
                (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ i))) *
          DualPair.inl ((Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α)
            (1 : IterDual F t.val) : Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν)) =
      pDual hd T ω u t.val (by omega) x *
        (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by omega⟩ ν) -
          ∑ α, betaCoeff hd T ω u t.val (by omega) α x (x ⟨t.val + 1, by omega⟩) *
            (Pi.single (towerJ hd T ω (t.val + 1) hs1 hs2 α) (1 : IterDual F t.val) :
              Fin (n ⟨t.val + 1, by omega⟩) → IterDual F t.val) ν) +
      0 * _
    rw [zero_mul, zero_mul, add_zero, add_zero, mul_sub, Finset.mul_sum]
    congr 1
    rw [DualPair.snd_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc, hp_mul_beta]
    change _ * 0 + DualPair.snd (∑ β : Fin (towerRank hd T ω (t.val + 1) hs1 hs2), _) * _ = _
    rw [mul_zero, zero_add]
    congr 1
    rw [DualPair.snd_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    change _ * DualPair.snd (∑ i : Fin (n ⟨t.val + 1, by omega⟩), _) + 0 * _ = _
    rw [zero_mul, add_zero, DualPair.snd_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * (_ * _ + 0 * _) = _ * _ * _
    simp only [DualPair.inl]
    ring

private def activeSet (d lv : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun m : Fin d => m.val = 0 ∨ lv + 1 ≤ m.val

private noncomputable def psiArgs {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : ∀ k : Fin d, Fin (n k) → F) :
    ∀ m : Fin d, Fin (n m) → IterDual F lv := fun m =>
  if hm0 : m.val = 0 then fun i => algebraMap F (IterDual F lv) (x m i)
  else if hlt : m.val ≤ lv then
    cast (congrArg (fun k => Fin (n k) → IterDual F lv)
      (Fin.ext (show m.val - 1 + 1 = m.val by omega)))
      (fun i => liftDual F (by omega : m.val - 1 + 1 ≤ lv)
        (scriptY hd T ω u ⟨m.val - 1, by omega⟩ x i))
  else fun i => algebraMap F (IterDual F lv) (x m i)

private noncomputable def psiFn {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : ∀ k : Fin d, Fin (n k) → F) : IterDual F lv :=
  extendTensor T (psiArgs hd T ω u lv hlv x)

private lemma isDualMultilinear_psiSlice {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    (u : TowerVar d n → F) (lv : ℕ) (hlv : lv ≤ d - 2)
    (j₀ : Fin (n ⟨lv + 1, by omega⟩)) :
    IsDualMultilinear lv hlv (activeSet d lv \ {⟨lv + 1, by omega⟩})
      (fun x => extendTensor T (Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
        (Pi.single j₀ 1))) := by
  have hE_free : activeSet d lv \ {⟨lv + 1, by omega⟩} ⊆ freeModes d lv := fun m hm => by
    have hm1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  simp only [extendTensor]
  refine isDualMultilinear_sum hE_free Finset.univ _ fun idx _ => ?_
  refine isDualMultilinear_mul_empty_left (isDualMultilinear_const hlv _) ?_
  set Sact := activeSet d lv \ {⟨lv + 1, by omega⟩}
  have hprod_split : ∀ x : ∀ k : Fin d, Fin (n k) → F,
      (∏ m : Fin d, Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
        (Pi.single j₀ 1) m (idx m)) =
      (∏ m ∈ Finset.univ \ Sact, Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
        (Pi.single j₀ 1) m (idx m)) *
      (∏ m ∈ Sact, Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
        (Pi.single j₀ 1) m (idx m)) := fun x => by
    have h := Finset.prod_sdiff (Finset.subset_univ Sact)
      (f := fun m => Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
        (Pi.single j₀ 1) m (idx m))
    exact h.symm
  simp_rw [hprod_split]
  refine isDualMultilinear_mul_empty_left ?_ ?_
  · have hinact : ∀ (U : Finset (Fin d)), (∀ m ∈ U, m ∉ Sact) →
        IsDualMultilinear lv hlv ∅
          (fun x => ∏ m ∈ U, Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
            (Pi.single j₀ 1) m (idx m)) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        simpa only [Finset.prod_empty, map_one] using isDualMultilinear_const (lv := lv) hlv (1 : F)
      | @insert m U' hm ih =>
        intro hU
        simp_rw [Finset.prod_insert hm]
        refine isDualMultilinear_mul_empty_left ?_
          (ih fun k hk => hU k (Finset.mem_insert_of_mem hk))
        have hmnot : m ∉ Sact := hU m (Finset.mem_insert_self m U')
        by_cases hms : m = ⟨lv + 1, by omega⟩
        · subst hms
          simp only [Function.update_self, Pi.single_apply]
          split_ifs
          · simpa only [map_one] using isDualMultilinear_const (lv := lv) hlv (1 : F)
          · exact isDualMultilinear_zero (lv := lv) hlv (Finset.empty_subset _)
        · simp_rw [Function.update_of_ne hms]
          have hm0 : m.val ≠ 0 := fun h0 => hmnot (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩, by
              rw [Finset.mem_singleton]; exact hms⟩)
          have hmlt : m.val ≤ lv := by
            by_contra hge
            exact hmnot (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩, by
                rw [Finset.mem_singleton]; exact hms⟩)
          simp only [psiArgs, hm0, hmlt, ↓reduceDIte]
          have hcast_ml : ∀ (k : Fin d) (hk : m.val - 1 + 1 = k.val) (i : Fin (n k)),
              IsDualMultilinear lv hlv ∅
                (fun x => cast (congrArg (fun a => Fin (n a) → IterDual F lv) (Fin.ext hk))
                  (fun j => liftDual F (by omega : m.val - 1 + 1 ≤ lv)
                    (scriptY hd T ω u ⟨m.val - 1, by omega⟩ x j)) i) := by
            intro k hk i
            rcases k with ⟨kv, hkv⟩
            dsimp only at hk
            subst hk
            exact isDualMultilinear_liftDual (by omega) hlv (Finset.empty_subset _)
              (isDualMultilinear_scriptY hd T ω u ⟨m.val - 1, by omega⟩ i)
          exact hcast_ml m (by omega) (idx m)
    exact hinact (Finset.univ \ Sact) fun m hm => (Finset.mem_sdiff.mp hm).2
  · have hact : ∀ (U : Finset (Fin d)), U ⊆ Sact →
        IsDualMultilinear lv hlv U
          (fun x => ∏ m ∈ U, Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
            (Pi.single j₀ 1) m (idx m)) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        simpa only [Finset.prod_empty, map_one] using isDualMultilinear_const (lv := lv) hlv (1 : F)
      | @insert m U' hm ih =>
        intro hU
        simp_rw [Finset.prod_insert hm]
        have hmS : m ∈ Sact := hU (Finset.mem_insert_self m U')
        have hms : m ≠ ⟨lv + 1, by omega⟩ := by
          have := (Finset.mem_sdiff.mp hmS).2
          rwa [Finset.mem_singleton] at this
        have hm_free : m ∈ freeModes d lv := hE_free hmS
        have hfac : IsDualMultilinear lv hlv {m}
            (fun x => Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩
              (Pi.single j₀ 1) m (idx m)) := by
          simp_rw [Function.update_of_ne hms]
          have hm_act := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmS).1).2
          have heq_f : (fun x : ∀ k : Fin d, Fin (n k) → F =>
              psiArgs hd T ω u lv hlv x m (idx m)) =
              (fun x => algebraMap F (IterDual F lv) (x m (idx m))) := by
            funext x
            simp only [psiArgs]
            split_ifs with hm0 hlt
            · rfl
            · omega
            · rfl
          rw [heq_f]
          exact isDualMultilinear_coord (lv := lv) hlv hm_free (idx m)
        have hdisj : Disjoint ({m} : Finset (Fin d)) U' :=
          Finset.disjoint_singleton_left.mpr hm
        simpa only [Finset.singleton_union] using
          isDualMultilinear_mul hdisj hfac (ih fun k hk => hU (Finset.mem_insert_of_mem hk))
    exact hact Sact (Finset.Subset.refl _)

private lemma hasDualPrk_psiFn_base {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (hu : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1),
      MvPolynomial.eval u (towerDet hd T ω s hs1 hs2) ≠ 0) :
    HasDualPrk (d - 2) le_rfl (activeSet d (d - 2))
      (towerRank hd T ω (d - 2 + 1) (by omega) (by omega))
      (psiFn hd T ω u (d - 2) le_rfl) := by
  classical
  have hd1 : 1 ≤ d - 2 + 1 := by omega
  have hd2 : d - 2 + 1 ≤ d - 1 := by omega
  set sLast : ℕ := d - 2 + 1
  set mLast : Fin d := ⟨sLast, by omega⟩
  set mZero : Fin d := ⟨0, by omega⟩
  have hne0L : mZero ≠ mLast := fun h => by
    have := congrArg Fin.val h
    dsimp only [mZero, mLast, sLast] at this
    omega
  refine ⟨towerRank hd T ω sLast hd1 hd2, le_rfl,
    fun _ => activeSet d (d - 2) \ {mLast},
    fun α x => extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
      mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1)),
    fun α x => betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast),
    ?_, ?_⟩
  · intro α
    have hne1 : (activeSet d (d - 2) \ {mLast}).Nonempty :=
      ⟨mZero, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
          Finset.notMem_singleton.mpr hne0L⟩⟩
    have hsdiff_eq : activeSet d (d - 2) \ (activeSet d (d - 2) \ {mLast}) = {mLast} := by
      ext m
      simp only [activeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hnot⟩
        by_contra hne
        exact hnot ⟨hm, hne⟩
      · rintro rfl
        exact ⟨Or.inr le_rfl, fun h => h.2 rfl⟩
    refine ⟨Finset.sdiff_subset, hne1,
      hsdiff_eq.symm ▸ ⟨mLast, Finset.mem_singleton_self _⟩,
      isDualMultilinear_psiSlice hd T ω u (d - 2) le_rfl _,
      hsdiff_eq.symm ▸ isDualMultilinear_betaCoeff_x hd T ω u (d - 2) le_rfl α⟩
  · intro x
    let Λ : IterDual F (d - 2) :=
      ∏ t : Fin (d - 2), liftDual F (by omega : t.val ≤ d - 2)
        (pDual hd T ω u t.val (by omega) x)
    have hΛ_inv : Λ * dualInv F (d - 2) Λ = 1 := by
      refine mul_dualInv_of_constCoeff_ne_zero ?_
      simp only [Λ, map_prod, constCoeff_liftDual]
      rw [Finset.prod_ne_zero_iff]
      intro t _
      have hvars : (towerDet hd T ω (t.val + 1) (by omega) (by omega)).vars ⊆ varLt d n (t.val +
          1) :=
        vars_det_submatrix_subset
          (towerMat_and_Y_vars_subset hd T ω (t.val + 1) (by omega) (by omega)).1
          (towerI hd T ω (t.val + 1) (by omega) (by omega))
          (towerJ hd T ω (t.val + 1) (by omega) (by omega))
      rw [pDual, constCoeff_evalDual hd u t.val (by omega) x hvars]
      exact hu (t.val + 1) (by omega) (by omega)
    have hM_factor : ∀ (i₀ : Fin (n mZero)) (j₀ : Fin (n mLast)),
        evalDual hd u (d - 2) le_rfl x (towerMat hd T ω sLast hd1 hd2 i₀ j₀) =
          Λ * extendTensor T (Function.update
            (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1))
            mLast (Pi.single j₀ 1)) := fun i₀ j₀ => by
      simp only [towerMat, towerSliceMat]
      rw [extendTensor_map]
      simp only [extendTensor, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← mul_assoc, mul_comm Λ, mul_assoc]
      congr 1
      have hmode : ∀ m : Fin d,
          evalDual hd u (d - 2) le_rfl x
            (towerSliceArgs hd ω (towerY hd T ω) sLast hd1 hd2 i₀ j₀ m (idx m)) =
          (if hm : 1 ≤ m.val ∧ m.val < sLast then
            liftDual F (by omega : m.val - 1 ≤ d - 2)
              (pDual hd T ω u (m.val - 1) (by omega) x)
          else 1) *
          Function.update
            (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1))
            mLast (Pi.single j₀ 1) m (idx m) := fun m => by
        by_cases hm0 : m = mZero
        · subst hm0
          simp only [towerSliceArgs, mZero, ↓reduceDIte, show ¬ (1 ≤ 0 ∧ 0 < sLast) by omega,
            one_mul, Function.update_of_ne hne0L, Function.update_self]
          exact castBasisVec_map (evalDual hd u (d - 2) le_rfl x).toRingHom rfl i₀ (idx _)
        · by_cases hmd : m = mLast
          · subst hmd
            have hs0 : sLast ≠ 0 := by
              dsimp only [sLast]
              omega
            simp only [towerSliceArgs, mLast, hs0, ↓reduceDIte,
              show ¬ (1 ≤ sLast ∧ sLast < sLast) by omega, one_mul, Function.update_self]
            exact castBasisVec_map (evalDual hd u (d - 2) le_rfl x).toRingHom rfl j₀ (idx _)
          · have hm0v : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
            have hmdv : m.val ≠ sLast := fun h => hmd (Fin.ext h)
            have hlt : m.val < sLast := by
              have := m.isLt
              dsimp only [sLast]
              omega
            have hle : m.val ≤ d - 2 := by
              dsimp only [sLast] at hlt
              omega
            have hcond : 1 ≤ m.val ∧ m.val < sLast := by omega
            simp only [towerSliceArgs, hm0v, hmdv, hlt, hcond, ↓reduceDIte,
              Function.update_of_ne hmd, Function.update_of_ne hm0, psiArgs, hle]
            rcases m with ⟨mv, hmv⟩
            dsimp only at hm0v hmdv hlt hle hcond ⊢
            have hcast_ev : ∀ (k : Fin d) (hk : (⟨mv - 1 + 1, by omega⟩ : Fin d) = k)
                (i : Fin (n k)),
                evalDual hd u (d - 2) le_rfl x
                  (cast (congrArg (fun a => Fin (n a) → MvPolynomial (TowerVar d n) F) hk)
                    (towerY hd T ω ⟨mv - 1, by omega⟩) i) =
                liftDual F (by omega : mv - 1 ≤ d - 2)
                  (pDual hd T ω u (mv - 1) (by omega) x) *
                cast (congrArg (fun a => Fin (n a) → IterDual F (d - 2)) hk)
                  (fun j => liftDual F (by omega : mv - 1 + 1 ≤ d - 2)
                    (scriptY hd T ω u ⟨mv - 1, by omega⟩ x j)) i := by
              intro k hk i
              subst hk
              simp only [cast_eq]
              have hmv1 : mv - 1 < d - 2 := by
                dsimp only [sLast] at hlt
                omega
              have hvarsY' : (towerY hd T ω ⟨mv - 1, hmv1⟩ i).vars ⊆
                  varLt d n ((mv - 1 + 1) + 1) := by
                have hgen : ∀ (a b : ℕ) (ha : a < d - 2) (hb : b < d - 2) (hab : a = b)
                    (ν₁ : Fin (n ⟨a + 1, by omega⟩)) (ν₂ : Fin (n ⟨b + 1, by omega⟩)),
                    HEq ν₁ ν₂ →
                    (towerY hd T ω ⟨a, ha⟩ ν₁).vars ⊆ varLt d n ((mv - 1 + 1) + 1) →
                    (towerY hd T ω ⟨b, hb⟩ ν₂).vars ⊆ varLt d n ((mv - 1 + 1) + 1) := by
                  intro a b ha hb hab ν₁ ν₂ hν h
                  subst hab
                  cases eq_of_heq hν
                  exact h
                have hmv1' : mv - 1 + 1 - 1 < d - 2 := by omega
                refine hgen (mv - 1 + 1 - 1) (mv - 1) hmv1' hmv1 (by omega)
                  (cast (congrArg (fun k => Fin (n k))
                    (Fin.ext (show mv - 1 + 1 = mv - 1 + 1 - 1 + 1 by omega))) i)
                  i (cast_heq _ _) ?_
                exact (towerMat_and_Y_vars_subset hd T ω (mv - 1 + 1) (by omega) (by omega)).2
                  hmv1' _
              rw [evalDual_lift hd u (lv₁ := mv - 1 + 1) (by omega) le_rfl x hvarsY']
              rw [evalDual_towerY_eq hd T ω u ⟨mv - 1, by omega⟩
                (hu (mv - 1 + 1) (by omega) (by omega)) x i, map_mul]
              congr 1
              have h1 := liftDual_succ (F := F) (le_refl (mv - 1))
                (pDual hd T ω u (mv - 1) (by omega) x)
              rw [liftDual_refl] at h1
              rw [← h1, liftDual_trans]
            exact hcast_ev ⟨mv, hmv⟩ (Fin.ext (by
              dsimp only
              omega)) (idx ⟨mv, hmv⟩)
      simp_rw [hmode, Finset.prod_mul_distrib]
      congr 1
      have hprod_dite : (∏ m : Fin d, if hm : 1 ≤ m.val ∧ m.val < sLast then
            liftDual F (by omega : m.val - 1 ≤ d - 2)
              (pDual hd T ω u (m.val - 1) (by omega) x) else 1) =
          ∏ m ∈ Finset.univ.filter (fun m : Fin d => 1 ≤ m.val ∧ m.val < sLast),
            liftDual F (by omega : m.val - 1 ≤ d - 2)
              (pDual hd T ω u (m.val - 1) (by omega) x) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun m _ => ?_
        split_ifs <;> rfl
      rw [hprod_dite]
      refine Finset.prod_bij (fun m hm => ⟨m.val - 1, by
          have := (Finset.mem_filter.mp hm).2
          dsimp only [sLast] at this
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun m₁ hm₁ m₂ hm₂ h => Fin.ext (by
          have := (Finset.mem_filter.mp hm₁).2
          have := (Finset.mem_filter.mp hm₂).2
          have := congrArg Fin.val h
          dsimp only at this
          omega))
        (fun t _ => ⟨⟨t.val + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [sLast]
            omega⟩,
          Fin.ext (by
            dsimp only
            omega)⟩)
        (fun _ _ => rfl)
    have hexpand_psi : psiFn hd T ω u (d - 2) le_rfl x =
        ∑ i₀ : Fin (n mZero), ∑ j₀ : Fin (n mLast),
          algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
            extendTensor T (Function.update
              (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1))
              mLast (Pi.single j₀ 1)) *
            algebraMap F (IterDual F (d - 2)) (x mLast j₀) := by
      have hml := extendTensor_isMultilinearOn (R := IterDual F (d - 2)) T
      have h0 : psiArgs hd T ω u (d - 2) le_rfl x =
          Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero
            (∑ i₀ : Fin (n mZero),
              algebraMap F (IterDual F (d - 2)) (x mZero i₀) • Pi.single i₀ 1) := by
        rw [← pi_eq_sum_single (fun i => algebraMap F (IterDual F (d - 2)) (x mZero i))]
        funext m
        by_cases hm0 : m = mZero
        · subst hm0
          simp only [Function.update_self, psiArgs, mZero, ↓reduceDIte]
        · rw [Function.update_of_ne hm0]
      dsimp only [psiFn]
      conv_lhs => rw [h0]
      rw [isMultilinearOn_map_sum hml (Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [isMultilinearOn_map_smul hml (Finset.mem_univ _)]
      have hd_upd : Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1) =
          Function.update (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
            mZero (Pi.single i₀ 1)) mLast
            (∑ j₀ : Fin (n mLast),
              algebraMap F (IterDual F (d - 2)) (x mLast j₀) • Pi.single j₀ 1) := by
        rw [← pi_eq_sum_single (fun j => algebraMap F (IterDual F (d - 2)) (x mLast j))]
        funext m
        by_cases hmd : m = mLast
        · subst hmd
          rw [Function.update_self, Function.update_of_ne hne0L.symm]
          simp only [psiArgs, mLast, sLast, show d - 2 + 1 ≠ 0 by omega,
            show ¬ (d - 2 + 1 ≤ d - 2) by omega, ↓reduceDIte]
        · rw [Function.update_of_ne hmd]
      conv_lhs =>
        arg 2
        rw [hd_upd]
      rw [isMultilinearOn_map_sum hml (Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      rw [isMultilinearOn_map_smul hml (Finset.mem_univ _)]
      ring
    have hpinv := pDual_mul_dualInv hd T ω u (d - 2) le_rfl (hu sLast hd1 hd2) x
    have hunit : (dualInv F (d - 2) Λ * dualInv F (d - 2) (pDual hd T ω u (d - 2) le_rfl x)) *
        (Λ * pDual hd T ω u (d - 2) le_rfl x) = 1 := by
      calc _ = (Λ * dualInv F (d - 2) Λ) *
            (pDual hd T ω u (d - 2) le_rfl x *
              dualInv F (d - 2) (pDual hd T ω u (d - 2) le_rfl x)) := by ring
        _ = 1 * 1 := by rw [hΛ_inv, hpinv]
        _ = 1 := one_mul 1
    let M_ev (i₀ : Fin (n mZero)) (j₀ : Fin (n mLast)) : IterDual F (d - 2) :=
      evalDual hd u (d - 2) le_rfl x (towerMat hd T ω sLast hd1 hd2 i₀ j₀)
    let adj_ev (α β : Fin (towerRank hd T ω sLast hd1 hd2)) : IterDual F (d - 2) :=
      evalDual hd u (d - 2) le_rfl x
        (((towerMat hd T ω sLast hd1 hd2).submatrix
          (towerI hd T ω sLast hd1 hd2) (towerJ hd T ω sLast hd1 hd2)).adjugate α β)
    have hLHS_mul : Λ * pDual hd T ω u (d - 2) le_rfl x * psiFn hd T ω u (d - 2) le_rfl x =
        Λ * pDual hd T ω u (d - 2) le_rfl x *
          ∑ α : Fin (towerRank hd T ω sLast hd1 hd2),
            extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
              mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1)) *
            betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast) := by
      have hschur : ∀ (i₀ : Fin (n mZero)) (j₀ : Fin (n mLast)),
          pDual hd T ω u (d - 2) le_rfl x * M_ev i₀ j₀ =
          ∑ α, ∑ β, M_ev i₀ (towerJ hd T ω sLast hd1 hd2 α) * adj_ev α β *
            M_ev (towerI hd T ω sLast hd1 hd2 β) j₀ := fun i₀ j₀ => by
        have h := congrArg (evalDual hd u (d - 2) le_rfl x)
          (adjugate_schur_identity (towerMat hd T ω sLast hd1 hd2)
            (towerDet_ne_zero hd T ω sLast hd1 hd2) i₀ j₀)
        simp only [map_mul, map_sum] at h
        exact h
      have hA_exp : ∀ α : Fin (towerRank hd T ω sLast hd1 hd2),
          Λ * extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
              mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1)) =
          ∑ i₀ : Fin (n mZero), algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
            M_ev i₀ (towerJ hd T ω sLast hd1 hd2 α) := fun α => by
        have hml := extendTensor_isMultilinearOn (R := IterDual F (d - 2)) T
        have h0 : Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mLast
              (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1) =
            Function.update (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
              mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1))
              mZero (∑ i₀ : Fin (n mZero),
                algebraMap F (IterDual F (d - 2)) (x mZero i₀) • Pi.single i₀ 1) := by
          rw [← pi_eq_sum_single (fun i => algebraMap F (IterDual F (d - 2)) (x mZero i))]
          funext m
          by_cases hm0 : m = mZero
          · subst hm0
            rw [Function.update_self, Function.update_of_ne hne0L]
            simp only [psiArgs, mZero, ↓reduceDIte]
          · rw [Function.update_of_ne hm0]
        conv_lhs => rw [h0]
        rw [isMultilinearOn_map_sum hml (Finset.mem_univ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        dsimp only [M_ev]
        rw [isMultilinearOn_map_smul hml (Finset.mem_univ _), hM_factor, Function.update_comm hne0L]
        ring
      rw [hexpand_psi, Finset.mul_sum, Finset.mul_sum]
      let term (i₀ : Fin (n mZero)) (j₀ : Fin (n mLast))
          (α β : Fin (towerRank hd T ω sLast hd1 hd2)) : IterDual F (d - 2) :=
        algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
          M_ev i₀ (towerJ hd T ω sLast hd1 hd2 α) * adj_ev α β *
          M_ev (towerI hd T ω sLast hd1 hd2 β) j₀ *
          algebraMap F (IterDual F (d - 2)) (x mLast j₀)
      have hL1 : ∑ i₀ : Fin (n mZero),
          Λ * pDual hd T ω u (d - 2) le_rfl x *
            ∑ j₀ : Fin (n mLast),
              algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
                extendTensor T (Function.update
                  (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1))
                  mLast (Pi.single j₀ 1)) *
                algebraMap F (IterDual F (d - 2)) (x mLast j₀) =
          ∑ i₀, ∑ j₀, ∑ α, ∑ β, term i₀ j₀ α β := by
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        have h1 : Λ * pDual hd T ω u (d - 2) le_rfl x *
            (algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
              extendTensor T (Function.update
                (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1))
                mLast (Pi.single j₀ 1)) *
              algebraMap F (IterDual F (d - 2)) (x mLast j₀)) =
            algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
              (pDual hd T ω u (d - 2) le_rfl x * M_ev i₀ j₀) *
              algebraMap F (IterDual F (d - 2)) (x mLast j₀) := by
          rw [show M_ev i₀ j₀ = _ from hM_factor i₀ j₀]
          ring
        rw [h1, hschur i₀ j₀]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        dsimp only [term]
        ring
      have hR1 : ∑ α : Fin (towerRank hd T ω sLast hd1 hd2),
          Λ * pDual hd T ω u (d - 2) le_rfl x *
            (extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
              mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1)) *
            betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast)) =
          ∑ α, ∑ i₀, ∑ β, ∑ j₀, term i₀ j₀ α β := by
        refine Finset.sum_congr rfl fun α _ => ?_
        have hrearr : Λ * pDual hd T ω u (d - 2) le_rfl x *
            (extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
              mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1)) *
            betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast)) =
            (Λ * extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
              mLast (Pi.single (towerJ hd T ω sLast hd1 hd2 α) 1))) *
            (pDual hd T ω u (d - 2) le_rfl x *
              betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast)) := by ring
        rw [hrearr, hA_exp α]
        dsimp only [betaCoeff]
        rw [← mul_assoc (pDual _ _ _ _ _ _ _), hpinv, one_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun j₀ _ => ?_
        dsimp only [term, M_ev, adj_ev]
        ring
      rw [hL1, hR1]
      calc ∑ i₀, ∑ j₀, ∑ α, ∑ β, term i₀ j₀ α β
          = ∑ i₀, ∑ α, ∑ j₀, ∑ β, term i₀ j₀ α β := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ i₀, ∑ j₀, ∑ β, term i₀ j₀ α β := Finset.sum_comm
        _ = ∑ α, ∑ i₀, ∑ β, ∑ j₀, term i₀ j₀ α β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    dsimp only
    calc psiFn hd T ω u (d - 2) le_rfl x
        = (dualInv F (d - 2) Λ * dualInv F (d - 2) (pDual hd T ω u (d - 2) le_rfl x)) *
            (Λ * pDual hd T ω u (d - 2) le_rfl x * psiFn hd T ω u (d - 2) le_rfl x) := by
          rw [← mul_assoc, hunit, one_mul]
      _ = _ := by rw [hLHS_mul, ← mul_assoc, hunit, one_mul]

private lemma psiFn_succ_snd {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) (x : ∀ k : Fin d, Fin (n k) → F) :
    (psiFn hd T ω u (lv + 1) hlv x).snd =
      extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
        ⟨lv + 1, by omega⟩ (piDual hd T ω u lv (by omega) x (x ⟨lv + 1, by omega⟩))) := by
  let u0 : Fin (n ⟨lv + 1, by omega⟩) → IterDual F lv :=
    piDual hd T ω u lv (by omega) x (fun j => u ⟨⟨lv, by omega⟩, j⟩)
  let v0 : Fin (n ⟨lv + 1, by omega⟩) → IterDual F lv :=
    piDual hd T ω u lv (by omega) x (x ⟨lv + 1, by omega⟩)
  have hargs_eq : psiArgs hd T ω u (lv + 1) hlv x =
      fun m =>
        if h : m = ⟨lv + 1, by omega⟩ then
          fun i => DualPair.mk
            (u0 (cast (congrArg (fun k => Fin (n k)) h) i))
            (v0 (cast (congrArg (fun k => Fin (n k)) h) i))
        else fun i => DualPair.inl (psiArgs hd T ω u lv (by omega) x m i) := by
    funext m
    by_cases hm : m = ⟨lv + 1, by omega⟩
    · subst hm
      simp only [psiArgs, show lv + 1 ≠ 0 by omega, show lv + 1 ≤ lv + 1 by omega,
        ↓reduceDIte]
      funext i
      simp only [cast_eq]
      have hcast_sc : ∀ (a : ℕ) (ha : a < d - 2) (heq : a = lv)
          (j : Fin (n ⟨lv + 1, by omega⟩)),
          cast (congrArg (fun k => Fin (n k) → IterDual F (lv + 1))
            (Fin.ext (show a + 1 = lv + 1 by omega)))
            (fun ν => liftDual F (by omega : a + 1 ≤ lv + 1)
              (scriptY hd T ω u ⟨a, ha⟩ x ν)) j =
          scriptY hd T ω u ⟨lv, by omega⟩ x j := by
        intro a ha heq j
        subst heq
        simp only [cast_eq]
        exact liftDual_refl _
      exact hcast_sc (lv + 1 - 1) (by omega) (by omega) i
    · have hm_val : m.val ≠ lv + 1 := fun h => hm (Fin.ext h)
      simp only [hm, ↓reduceDIte, psiArgs]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceDIte]; rfl
      · by_cases hlt : m.val ≤ lv
        · have hlt2 : m.val ≤ lv + 1 := by omega
          simp only [hm0, hlt, hlt2, ↓reduceDIte]
          rcases m with ⟨mv, hmv⟩
          dsimp only at hm0 hlt hlt2 ⊢
          have hcast_inl : ∀ (k : Fin d) (hk : (⟨mv - 1 + 1, by omega⟩ : Fin d) = k),
              cast (congrArg (fun a => Fin (n a) → IterDual F (lv + 1)) hk)
                (fun i => liftDual F (by omega : mv - 1 + 1 ≤ lv + 1)
                  (scriptY hd T ω u ⟨mv - 1, by omega⟩ x i)) =
              fun i => DualPair.inl
                (cast (congrArg (fun a => Fin (n a) → IterDual F lv) hk)
                  (fun j => liftDual F (by omega : mv - 1 + 1 ≤ lv)
                    (scriptY hd T ω u ⟨mv - 1, by omega⟩ x j)) i) := by
            intro k hk
            subst hk
            funext i
            simp only [cast_eq]
            exact liftDual_succ (by omega : mv - 1 + 1 ≤ lv) _
          exact hcast_inl ⟨mv, hmv⟩ (Fin.ext (by dsimp only; omega))
        · have hnotlt2 : ¬ (m.val ≤ lv + 1) := by omega
          simp only [hm0, hlt, hnotlt2, ↓reduceDIte]; rfl
  have h1 : (extendTensor (R := DualPair (IterDual F lv)) T (psiArgs hd T ω u (lv + 1) hlv x)).snd =
      (extendTensor (R := DualPair (IterDual F lv)) T fun m =>
        if h : m = ⟨lv + 1, by omega⟩ then
          fun i => DualPair.mk
            (u0 (cast (congrArg (fun k => Fin (n k)) h) i))
            (v0 (cast (congrArg (fun k => Fin (n k)) h) i))
        else fun i => DualPair.inl (psiArgs hd T ω u lv (by omega) x m i)).snd :=
    congrArg (fun f => (extendTensor (R := DualPair (IterDual F lv)) T f).snd) hargs_eq
  exact h1.trans (extendTensor_dualPair_snd T ⟨lv + 1, by omega⟩
    (psiArgs hd T ω u lv (by omega) x) u0 v0)

private lemma hasDualPrk_psiFn_step {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    {lv r : ℕ} (hlv : lv + 1 ≤ d - 2)
    (hnext : HasDualPrk (lv + 1) hlv (activeSet d (lv + 1)) r (psiFn hd T ω u (lv + 1) hlv)) :
    HasDualPrk lv (by omega) (activeSet d lv)
      (2 * r + towerRank hd T ω (lv + 1) (by omega) (by omega))
      (psiFn hd T ω u lv (by omega)) := by
  have hE_free : activeSet d (lv + 1) ⊆ freeModes d (lv + 1) := fun m hm => by
    have hm' := (Finset.mem_filter.mp hm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hsnd_prk := hasDualPrk_snd hlv hE_free hnext
  have hact_insert : insert (⟨lv + 1, by omega⟩ : Fin d) (activeSet d (lv + 1)) =
      activeSet d lv := by
    ext m
    simp only [activeSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  have hdecomp : ∀ x, psiFn hd T ω u lv (by omega) x =
      (psiFn hd T ω u (lv + 1) hlv x).snd +
      ∑ α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)),
        extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
          ⟨lv + 1, by omega⟩ (Pi.single (towerJ hd T ω (lv + 1) (by omega) (by omega) α) 1)) *
        betaCoeff hd T ω u lv (by omega) α x (x ⟨lv + 1, by omega⟩) := fun x => by
    rw [psiFn_succ_snd hd T ω u hlv x]
    have hlv' : lv ≤ d - 2 := by omega
    have hvec : psiArgs hd T ω u lv hlv' x _ =
        piDual hd T ω u lv hlv' x (x _) +
        ∑ α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)),
          betaCoeff hd T ω u lv hlv' α x (x _) •
            Pi.single (towerJ hd T ω (lv + 1) (by omega) (by omega) α) (1 : IterDual F lv) := by
      funext ν
      have hne0 : lv + 1 ≠ 0 := Nat.succ_ne_zero lv
      have hnotle : ¬ (lv + 1 ≤ lv) := Nat.not_succ_le_self lv
      simp only [psiArgs, hne0, hnotle, ↓reduceDIte, piDual, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, sub_add_cancel]
    have hml := extendTensor_isMultilinearOn (R := IterDual F lv) T
    dsimp only [psiFn]
    conv_lhs => rw [← Function.update_eq_self ⟨lv + 1, by omega⟩
      (psiArgs hd T ω u lv (by omega) x), hvec]
    rw [isMultilinearOn_map_add hml (Finset.mem_univ _),
      isMultilinearOn_map_sum hml (Finset.mem_univ _)]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [isMultilinearOn_map_smul hml (Finset.mem_univ _), mul_comm]
  have htail_prk : HasDualPrk lv (by omega) (activeSet d lv)
      (towerRank hd T ω (lv + 1) (by omega) (by omega))
      (fun x => ∑ α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)),
        extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
          ⟨lv + 1, by omega⟩ (Pi.single (towerJ hd T ω (lv + 1) (by omega) (by omega) α) 1)) *
        betaCoeff hd T ω u lv (by omega) α x (x ⟨lv + 1, by omega⟩)) := by
    refine ⟨towerRank hd T ω (lv + 1) (by omega) (by omega), le_rfl,
      fun _ => activeSet d lv \ {⟨lv + 1, by omega⟩},
      fun α x => extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
        ⟨lv + 1, by omega⟩ (Pi.single (towerJ hd T ω (lv + 1) (by omega) (by omega) α) 1)),
      fun α x => betaCoeff hd T ω u lv (by omega) α x (x ⟨lv + 1, by omega⟩),
      ?_, fun _ => rfl⟩
    intro α
    have hne1 : (activeSet d lv \ {⟨lv + 1, by omega⟩}).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by
          rw [Finset.mem_singleton]
          intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩⟩
    have hsdiff_eq : activeSet d lv \ (activeSet d lv \ {⟨lv + 1, by omega⟩}) =
        {⟨lv + 1, by omega⟩} := by
      ext m
      simp only [activeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hnot⟩
        by_contra hne
        exact hnot ⟨hm, hne⟩
      · rintro rfl
        exact ⟨Or.inr le_rfl, fun h => h.2 rfl⟩
    exact ⟨Finset.sdiff_subset, hne1, by rw [hsdiff_eq]; exact ⟨_, Finset.mem_singleton_self _⟩,
      isDualMultilinear_psiSlice hd T ω u lv (by omega) _,
      by rw [hsdiff_eq]; exact isDualMultilinear_betaCoeff_x hd T ω u lv (by omega) α⟩
  have hcomb := hasDualPrk_add (hact_insert ▸ hsnd_prk) htail_prk
  have hfn_eq : (fun x => (psiFn hd T ω u (lv + 1) hlv x).snd +
      ∑ α : Fin (towerRank hd T ω (lv + 1) (by omega) (by omega)),
        extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
          ⟨lv + 1, by omega⟩ (Pi.single (towerJ hd T ω (lv + 1) (by omega) (by omega) α) 1)) *
        betaCoeff hd T ω u lv (by omega) α x (x ⟨lv + 1, by omega⟩)) =
      psiFn hd T ω u lv (by omega) := funext fun x => (hdecomp x).symm
  rwa [hfn_eq] at hcomb

private noncomputable def towerRankNat {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (t : ℕ) : ℕ :=
  if h : 1 ≤ t ∧ t ≤ d - 1 then towerRank hd T ω t h.1 h.2 else 0

private lemma towerRankNat_eq {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ d - 1) :
    towerRankNat hd T ω t = towerRank hd T ω t ht1 ht2 := by
  simp only [towerRankNat, ht1, ht2, and_self, ↓reduceDIte]

private lemma hasDualPrk_psiFn_down {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ}
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (ω : Anchor d n F) (u : TowerVar d n → F)
    (hu : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1),
      MvPolynomial.eval u (towerDet hd T ω s hs1 hs2) ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ d - 2),
      let lv := (d - 2) - k
      HasDualPrk lv (by omega) (activeSet d lv)
        (∑ t ∈ Finset.Ico (lv + 1) d, 2 ^ (t - (lv + 1)) * towerRankNat hd T ω t)
        (psiFn hd T ω u lv (by omega))
  | 0, _ => by
    dsimp only
    have hIco : Finset.Ico (d - 2 - 0 + 1) d = {d - 2 + 1} := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_singleton, show d - 2 + 1 - (d - 2 - 0 + 1) = 0 by omega, pow_zero,
      one_mul, towerRankNat_eq hd T ω (by omega) (by omega)]
    exact hasDualPrk_psiFn_base hd T ω u hu
  | k + 1, hk => by
    dsimp only
    set lv := (d - 2) - (k + 1)
    have hih := hasDualPrk_psiFn_down hd T ω u hu k (by omega)
    dsimp only at hih
    have hlv_eq : (d - 2) - k = lv + 1 := by dsimp only [lv]; omega
    have hih' : HasDualPrk (lv + 1) (by omega) (activeSet d (lv + 1))
        (∑ t ∈ Finset.Ico (lv + 2) d, 2 ^ (t - (lv + 2)) * towerRankNat hd T ω t)
        (psiFn hd T ω u (lv + 1) (by omega)) := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ d - 2) (hb : b ≤ d - 2),
          HasDualPrk a ha (activeSet d a)
            (∑ t ∈ Finset.Ico (a + 1) d, 2 ^ (t - (a + 1)) * towerRankNat hd T ω t)
            (psiFn hd T ω u a ha) →
          HasDualPrk b hb (activeSet d b)
            (∑ t ∈ Finset.Ico (b + 1) d, 2 ^ (t - (b + 1)) * towerRankNat hd T ω t)
            (psiFn hd T ω u b hb) := by
        intro a b hab ha hb h; subst hab; exact h
      exact hgen _ _ hlv_eq (by omega) (by omega) hih
    have hstep := hasDualPrk_psiFn_step hd T ω u (by omega) hih'
    have hsum_eq : 2 * ∑ t ∈ Finset.Ico (lv + 2) d,
          2 ^ (t - (lv + 2)) * towerRankNat hd T ω t +
          towerRank hd T ω (lv + 1) (by omega) (by omega) =
        ∑ t ∈ Finset.Ico (lv + 1) d, 2 ^ (t - (lv + 1)) * towerRankNat hd T ω t := by
      have hIco : Finset.Ico (lv + 1) d = insert (lv + 1) (Finset.Ico (lv + 2) d) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        Nat.sub_self, pow_zero, one_mul, towerRankNat_eq hd T ω (by omega) (by omega),
        add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_Ico.mp ht
      rw [← mul_assoc, show 2 * 2 ^ (t - (lv + 2)) = 2 ^ (t - (lv + 1)) by
        rw [← pow_succ', show (t - (lv + 2)) + 1 = t - (lv + 1) by omega]]
    rwa [hsum_eq] at hstep

private lemma hasPartitionRank_of_good_anchor {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {n : Fin d → ℕ} {A : ℕ} {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hT : IsMultilinearOn Finset.univ T) (ω : Anchor d n F) (u : TowerVar d n → F)
    (hω : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1), towerRank hd T ω s hs1 hs2 ≤ A)
    (hu : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ d - 1),
      MvPolynomial.eval u (towerDet hd T ω s hs1 hs2) ≠ 0) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * A) T := by
  have h0 := hasDualPrk_psiFn_down hd T ω u hu (d - 2) le_rfl
  dsimp only at h0
  have hlv0 : (d - 2) - (d - 2) = 0 := Nat.sub_self _
  have hgen : ∀ (lv : ℕ) (hlv : lv ≤ d - 2) (hlv0' : lv = 0),
      HasDualPrk lv hlv (activeSet d lv)
        (∑ t ∈ Finset.Ico (lv + 1) d, 2 ^ (t - (lv + 1)) * towerRankNat hd T ω t)
        (psiFn hd T ω u lv hlv) →
      HasDualPrk 0 (by omega) (activeSet d 0)
        (∑ t ∈ Finset.Ico 1 d, 2 ^ (t - 1) * towerRankNat hd T ω t)
        (psiFn hd T ω u 0 (by omega)) := by
    intro lv hlv hlv0' h
    subst hlv0'
    exact h
  have h0' := hgen _ (by omega) hlv0 h0
  have hact0 : activeSet d 0 = Finset.univ := by
    ext m
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hpsi0 : psiFn hd T ω u 0 (by omega) = T := by
    funext x
    dsimp only [psiFn]
    have hargs : psiArgs hd T ω u 0 (by omega) x = x := by
      funext m
      simp only [psiArgs]
      split_ifs <;> first | rfl | omega
    rw [hargs, extendTensor_self hT]
  have hbound : ∑ t ∈ Finset.Ico 1 d, 2 ^ (t - 1) * towerRankNat hd T ω t ≤
      (2 ^ (d - 1) - 1) * A := by
    calc ∑ t ∈ Finset.Ico 1 d, 2 ^ (t - 1) * towerRankNat hd T ω t
        ≤ ∑ t ∈ Finset.Ico 1 d, 2 ^ (t - 1) * A := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht' := Finset.mem_Ico.mp ht
          rw [towerRankNat_eq hd T ω ht'.1 (by omega)]
          exact Nat.mul_le_mul_left _ (hω t ht'.1 (by omega))
      _ = (∑ t ∈ Finset.Ico 1 d, 2 ^ (t - 1)) * A := (Finset.sum_mul _ _ _).symm
      _ = (2 ^ (d - 1) - 1) * A := by
          congr 1
          have hsum2 : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := fun m => by
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              omega
          rw [← hsum2 (d - 1)]
          refine Finset.sum_nbij' (· - 1) (· + 1)
            (fun t ht => Finset.mem_range.mpr (by
              have := Finset.mem_Ico.mp ht
              omega))
            (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hj
              omega⟩)
            (fun t ht => by
              have := Finset.mem_Ico.mp ht
              omega)
            (fun _ _ => by omega)
            (fun _ _ => rfl)
  rw [hact0, hpsi0] at h0'
  rcases h0' with ⟨k, hk, I, Afn, Bfn, hAB, heq⟩
  exact ⟨k, hk.trans hbound, I, Afn, Bfn, fun i => (hAB i).2, heq⟩

/-- Over any finite field `F` of cardinality at least `prkFieldThreshold d A` (`d ≥ 2`, arbitrary
characteristic), any `d`-linear form `T` whose mode-`j` slice-zero density satisfies
`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card F ^ n k.1` has
partition rank at most `(2 ^ (d - 1) - 1) * A`. -/
theorem hasPartitionRank_of_large_field {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} {A : ℕ}
    (hq : prkFieldThreshold d A ≤ Fintype.card F)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T)
    (j : Fin d)
    (hark : Fintype.card F ^ A * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card F ^ n k.val) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * A) T := by
  have hark0 : Fintype.card F ^ A * (sliceZeroFinset ⟨0, by omega⟩ T).card ≥
      ∏ k : {k : Fin d // k ≠ ⟨0, by omega⟩}, Fintype.card F ^ n k.val := by
    have hsym := card_sliceZeroFinset_mode_symm hT j ⟨0, by omega⟩
    have hprod_j : Fintype.card F ^ n j *
        ∏ k : {k : Fin d // k ≠ j}, Fintype.card F ^ n k.val =
        ∏ k : Fin d, Fintype.card F ^ n k :=
      (fin_prod_eq_mul_subtype_ne j fun k => Fintype.card F ^ n k).symm
    have hprod_0 : Fintype.card F ^ n ⟨0, by omega⟩ *
        ∏ k : {k : Fin d // k ≠ ⟨0, by omega⟩}, Fintype.card F ^ n k.val =
        ∏ k : Fin d, Fintype.card F ^ n k :=
      (fin_prod_eq_mul_subtype_ne ⟨0, by omega⟩ fun k => Fintype.card F ^ n k).symm
    have hmul : Fintype.card F ^ n ⟨0, by omega⟩ *
        ∏ k : {k : Fin d // k ≠ ⟨0, by omega⟩}, Fintype.card F ^ n k.val ≤
        Fintype.card F ^ n ⟨0, by omega⟩ *
          (Fintype.card F ^ A * (sliceZeroFinset ⟨0, by omega⟩ T).card) := by
      calc Fintype.card F ^ n ⟨0, by omega⟩ *
            ∏ k : {k : Fin d // k ≠ ⟨0, by omega⟩}, Fintype.card F ^ n k.val
          = Fintype.card F ^ n j * ∏ k : {k : Fin d // k ≠ j}, Fintype.card F ^ n k.val := by
            rw [hprod_0, hprod_j]
        _ ≤ Fintype.card F ^ n j * (Fintype.card F ^ A * (sliceZeroFinset j T).card) :=
            Nat.mul_le_mul_left _ hark
        _ = Fintype.card F ^ A * (Fintype.card F ^ n j * (sliceZeroFinset j T).card) := by ring
        _ = Fintype.card F ^ A * (Fintype.card F ^ n ⟨0, by omega⟩ *
              (sliceZeroFinset ⟨0, by omega⟩ T).card) := by rw [hsym]
        _ = Fintype.card F ^ n ⟨0, by omega⟩ *
              (Fintype.card F ^ A * (sliceZeroFinset ⟨0, by omega⟩ T).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos Fintype.card_pos _)
  by_cases hd2 : d = 2
  · subst hd2
    simpa only [show (2 ^ (2 - 1) - 1) * A = A by omega] using
      hasPartitionRank_two_of_sliceZero hT hark0
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨ω, u, hω, hu⟩ := exists_good_anchor_and_eval hd3 hq hT hark0
    exact hasPartitionRank_of_good_anchor hd3 hT ω u hω hu

end LargeFieldBound

/-! ### Module 5: Pure-integer Lovett subadditivity and `GaloisField 2 m` base change -/

section LovettAndBaseChange

private lemma negOnePow_zmod_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  revert a b; decide

private lemma sum_negOnePow_eq_ite_of_add {N : ℕ} (ℓ : (Fin N → ZMod 2) → ZMod 2)
    (hℓ : ∀ u v, ℓ (u + v) = ℓ u + ℓ v) :
    ∑ v : Fin N → ZMod 2, (-1 : ℤ) ^ (ℓ v).val =
      if ∀ v, ℓ v = 0 then (2 ^ N : ℤ) else 0 := by
  by_cases h0 : ∀ v, ℓ v = 0
  · simp [h0, ZMod.card]
  · simp only [h0, ↓reduceIte]
    obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := not_forall.mp h0
    have hshift : ∑ v, (-1 : ℤ) ^ (ℓ (v + w)).val = ∑ v, (-1 : ℤ) ^ (ℓ v).val :=
      Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ => rfl
    have hneg_val : ∀ a b : ZMod 2, b ≠ 0 → (-1 : ℤ) ^ (a + b).val = -((-1 : ℤ) ^ a.val) := by
      decide
    have hneg : ∑ v, (-1 : ℤ) ^ (ℓ (v + w)).val = -(∑ v, (-1 : ℤ) ^ (ℓ v).val) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [hℓ v w, hneg_val (ℓ v) (ℓ w) hw]
    linarith

private lemma sum_negOnePow_eq_card_sliceZeroFinset {d : ℕ} {n : Fin d → ℕ} (j : Fin d)
    {R : (∀ k : Fin d, Fin (n k) → ZMod 2) → ZMod 2}
    (hR : IsMultilinearOn Finset.univ R) :
    ∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (R x).val =
      (2 ^ n j : ℤ) * ((sliceZeroFinset j R).card : ℤ) := by
  classical
  rw [Fintype.sum_equiv (extCoordEquiv j)
      (fun x => (-1 : ℤ) ^ (R x).val)
      (fun p => (-1 : ℤ) ^ (R (extCoord j p.1 p.2)).val)
      (fun x => congrArg (fun a => (-1 : ℤ) ^ (R a).val) ((extCoordEquiv j).left_inv x).symm),
    Fintype.sum_prod_type]
  have hinner : ∀ y : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → ZMod 2,
      ∑ v : Fin (n j) → ZMod 2, (-1 : ℤ) ^ (R (extCoord j y v)).val =
        if y ∈ sliceZeroFinset j R then (2 ^ n j : ℤ) else 0 := fun y => by
    have hadd : ∀ u v : Fin (n j) → ZMod 2,
        R (extCoord j y (u + v)) = R (extCoord j y u) + R (extCoord j y v) := fun u v => by
      have h := isMultilinearOn_map_add hR (Finset.mem_univ j) (extCoord j y 0) u v
      simpa only [update_extCoord] using h
    rw [sum_negOnePow_eq_ite_of_add (fun v => R (extCoord j y v)) hadd]
    simp only [mem_sliceZeroFinset_iff]
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_sum_negOnePow_add_lower_le {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    {R : (∀ k : Fin d, Fin (n k) → ZMod 2) → ZMod 2}
    (hR : IsMultilinearOn Finset.univ R)
    (L : Finset (Fin d) → (∀ k : Fin d, Fin (n k) → ZMod 2) → ZMod 2)
    (hL : ∀ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), IsMultilinearOn I (L I)) :
    |∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2,
      (-1 : ℤ) ^ (R x + ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), L I x).val| ≤
    ∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (R x).val := by
  classical
  let Psub : Finset (Finset (Fin d)) := Finset.univ.erase Finset.univ
  let Fset (r : ℕ) : Finset (Finset (Fin d)) :=
    Psub.filter fun I => ∀ j : Fin d, j.val < r → j ∈ I
  let Pfn (r : ℕ) (x : ∀ k : Fin d, Fin (n k) → ZMod 2) : ZMod 2 :=
    R x + ∑ I ∈ Fset r, L I x
  have hstep : ∀ (r : ℕ) (hr : r < d),
      |∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn r x).val| ≤
        ∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn (r + 1) x).val := fun r hr => by
    set k : Fin d := ⟨r, hr⟩
    have hFsplit : Fset r =
        (Fset r).filter (fun I => k ∈ I) ∪ (Fset r).filter (fun I => k ∉ I) :=
      (Finset.filter_union_filter_not_eq (fun I => k ∈ I) (Fset r)).symm
    have hFdisj : Disjoint ((Fset r).filter (fun I => k ∈ I))
        ((Fset r).filter (fun I => k ∉ I)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hFsucc : (Fset r).filter (fun I => k ∈ I) = Fset (r + 1) := by
      ext I
      simp only [Fset, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hI, hlt⟩, hkI⟩
        refine ⟨hI, fun j hj => ?_⟩
        by_cases hjr : j.val < r
        · exact hlt j hjr
        · have hjeq : j = k := Fin.ext (by dsimp only [k]; omega)
          exact hjeq ▸ hkI
      · rintro ⟨hI, hlt⟩
        exact ⟨⟨hI, fun j hj => hlt j (by omega)⟩, hlt k (by dsimp only [k]; omega)⟩
    let Afn (x : ∀ m : Fin d, Fin (n m) → ZMod 2) : ZMod 2 :=
      ∑ I ∈ (Fset r).filter (fun I => k ∉ I), L I x
    have hPsplit : ∀ x, Pfn r x = Afn x + Pfn (r + 1) x := fun x => by
      simp only [Pfn, Afn]
      conv_lhs => rw [hFsplit, Finset.sum_union hFdisj, hFsucc]
      ring
    rw [Fintype.sum_equiv (extCoordEquiv k)
        (fun x => (-1 : ℤ) ^ (Pfn r x).val)
        (fun p => (-1 : ℤ) ^ (Pfn r (extCoord k p.1 p.2)).val)
        (fun x => congrArg (fun a => (-1 : ℤ) ^ (Pfn r a).val)
          ((extCoordEquiv k).left_inv x).symm),
      Fintype.sum_prod_type]
    rw [Fintype.sum_equiv (extCoordEquiv k)
        (fun x => (-1 : ℤ) ^ (Pfn (r + 1) x).val)
        (fun p => (-1 : ℤ) ^ (Pfn (r + 1) (extCoord k p.1 p.2)).val)
        (fun x => congrArg (fun a => (-1 : ℤ) ^ (Pfn (r + 1) a).val)
          ((extCoordEquiv k).left_inv x).symm),
      Fintype.sum_prod_type]
    have hinner : ∀ y : ∀ m : {m : Fin d // m ≠ k}, Fin (n m.val) → ZMod 2,
        |∑ v : Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn r (extCoord k y v)).val| ≤
          ∑ v : Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn (r + 1) (extCoord k y v)).val := fun y => by
      have hA_indep : ∀ v : Fin (n k) → ZMod 2, Afn (extCoord k y v) = Afn (extCoord k y 0) :=
        fun v => Finset.sum_congr rfl fun I hI => by
          obtain ⟨hI_mem, hkI⟩ := Finset.mem_filter.mp hI
          have hIP : I ∈ Psub := (Finset.mem_filter.mp hI_mem).1
          exact (hL I hIP).1 _ _ fun m hm => by
            have hmk : m ≠ k := fun heq => hkI (heq ▸ hm)
            rw [extCoord_ne hmk, extCoord_ne hmk]
      have hfact : ∑ v : Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn r (extCoord k y v)).val =
          (-1 : ℤ) ^ (Afn (extCoord k y 0)).val *
            ∑ v : Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn (r + 1) (extCoord k y v)).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hPsplit, negOnePow_zmod_add, hA_indep v]
      have hP_add : ∀ u v : Fin (n k) → ZMod 2,
          Pfn (r + 1) (extCoord k y (u + v)) =
            Pfn (r + 1) (extCoord k y u) + Pfn (r + 1) (extCoord k y v) := fun u v => by
        simp only [Pfn]
        have hRadd := isMultilinearOn_map_add hR (Finset.mem_univ k) (extCoord k y 0) u v
        simp only [update_extCoord] at hRadd
        have hLadd : ∑ I ∈ Fset (r + 1), L I (extCoord k y (u + v)) =
            ∑ I ∈ Fset (r + 1), L I (extCoord k y u) +
            ∑ I ∈ Fset (r + 1), L I (extCoord k y v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I hI => ?_
          obtain ⟨hI_in, hI_lt⟩ := Finset.mem_filter.mp hI
          have hkI : k ∈ I := hI_lt k (by dsimp only [k]; omega)
          have h := isMultilinearOn_map_add (hL I hI_in) hkI (extCoord k y 0) u v
          simpa only [update_extCoord] using h
        rw [hRadd, hLadd]
        ring
      have hS_nonneg :
          0 ≤ ∑ v : Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn (r + 1) (extCoord k y v)).val := by
        rw [sum_negOnePow_eq_ite_of_add _ hP_add]
        split_ifs
        · exact pow_nonneg (by norm_num) _
        · exact le_rfl
      rw [hfact, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hS_nonneg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hinner y)
  have hchain_pos : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d),
      |∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn 0 x).val| ≤
        ∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (Pfn r x).val := by
    intro r
    induction r with
    | zero => intro hr1; omega
    | succ r ih =>
      intro _ hrd
      by_cases hr0 : r = 0
      · subst hr0
        exact hstep 0 (by omega)
      · exact (ih (by omega) (by omega)).trans
          ((le_abs_self _).trans (hstep r (by omega)))
  have hF0 : Fset 0 = Psub := by
    ext I
    simp only [Fset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ j hj
    exact absurd hj (Nat.not_lt_zero _)
  have hFd : Fset d = ∅ := by
    ext I
    simp only [Fset, Psub, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.notMem_empty, iff_false]
    rintro ⟨hne, hall⟩
    apply hne
    ext j
    simp only [Finset.mem_univ, iff_true]
    exact hall j j.isLt
  have hfinal := hchain_pos d hd le_rfl
  simpa only [Pfn, hF0, hFd, Finset.sum_empty, add_zero] using hfinal

/-- Multilinear expansion of `T (x + y)` over subsets of modes selecting `x` vs. `y`. -/
theorem isMultilinearOn_add_expand {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    {T : (∀ k : Fin d, Fin (n k) → R) → R} (hT : IsMultilinearOn Finset.univ T)
    (x y : ∀ k : Fin d, Fin (n k) → R) :
    T (x + y) = ∑ I : Finset (Fin d), T (fun k => if k ∈ I then x k else y k) := by
  classical
  have hgen : ∀ (S : Finset (Fin d)) (z : ∀ k : Fin d, Fin (n k) → R),
      T (fun k => if k ∈ S then x k + y k else z k) =
        ∑ I ∈ S.powerset, T (fun k => if k ∈ S then (if k ∈ I then x k else y k) else z k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro z
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.powerset_empty, Finset.sum_singleton]
    | @insert a s ha ih =>
      intro z
      rw [Finset.sum_powerset_insert ha]
      have hupd : (fun k => if k ∈ insert a s then x k + y k else z k) =
          Function.update (fun k => if k ∈ s then x k + y k else z k) a (x a + y a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self]
        · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
      rw [hupd, isMultilinearOn_map_add hT (Finset.mem_univ a), add_comm]
      have harg_w : ∀ w : Fin (n a) → R,
          Function.update (fun k => if k ∈ s then x k + y k else z k) a w =
            fun k => if k ∈ s then x k + y k else Function.update z a w k := fun w => by
        funext k
        by_cases hk : k = a
        · subst hk; simp only [Function.update_self, ha, ↓reduceIte]
        · simp only [Function.update_of_ne hk]
      rw [harg_w (y a), harg_w (x a), ih, ih]
      congr 1
      · refine Finset.sum_congr rfl fun I hI => ?_
        have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
        congr 1
        funext k
        by_cases hk : k = a
        · subst hk
          simp only [ha, Finset.mem_insert_self, haI, ↓reduceIte, Function.update_self]
        · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
      · refine Finset.sum_congr rfl fun I _ => ?_
        congr 1
        funext k
        by_cases hk : k = a
        · subst hk
          simp only [ha, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
        · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
  have h1 := hgen Finset.univ y
  change T (fun k => x k + y k) = _
  simpa only [Finset.mem_univ, ↓reduceIte, Finset.powerset_univ] using h1

/-- Pure-integer analytic-rank subadditivity over `ZMod 2` (following Kazhdan–Ziegler 2018 and
Lovett 2019, *Discrete Analysis* 2019:7; exact internal theorem/page locators not verified
offline): for any `d`-linear forms `S, T` over `ZMod 2` and any mode `j : Fin d`,
`|Z_j(S)| * |Z_j(T)| ≤ 2^(∑ k ≠ j, n k) * |Z_j(S + T)|`. -/
theorem card_sliceZeroFinset_mul_le_zmod_two {d : ℕ} {n : Fin d → ℕ} (j : Fin d)
    {S T : (∀ k : Fin d, Fin (n k) → ZMod 2) → ZMod 2}
    (hS : IsMultilinearOn Finset.univ S) (hT : IsMultilinearOn Finset.univ T) :
    (sliceZeroFinset j S).card * (sliceZeroFinset j T).card ≤
      (2 ^ ∑ k : {k : Fin d // k ≠ j}, n k.val) * (sliceZeroFinset j (S + T)).card := by
  classical
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hST : IsMultilinearOn Finset.univ (S + T) :=
    ⟨fun x y hxy => by
      simp only [Pi.add_apply, hS.1 x y hxy, hT.1 x y hxy],
     fun k hk x u v a b => by
       simp only [Pi.add_apply, hS.2 k hk x u v a b, hT.2 k hk x u v a b]
       ring⟩
  have hSsum := sum_negOnePow_eq_card_sliceZeroFinset j hS
  have hTsum := sum_negOnePow_eq_card_sliceZeroFinset j hT
  have hSTsum := sum_negOnePow_eq_card_sliceZeroFinset j hST
  have hdecouple : ∀ y : ∀ k : Fin d, Fin (n k) → ZMod 2,
      ∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (S x + T (x + y)).val ≤
        ∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ ((S + T) x).val := fun y => by
    let L (I : Finset (Fin d)) (x : ∀ k : Fin d, Fin (n k) → ZMod 2) : ZMod 2 :=
      T (fun k => if k ∈ I then x k else y k)
    have hL : ∀ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), IsMultilinearOn I (L I) :=
      fun I _ =>
        ⟨fun x₁ x₂ h12 => by
          dsimp only [L]
          congr 1
          funext k
          by_cases hk : k ∈ I
          · simp only [hk, ↓reduceIte, h12 k hk]
          · simp only [hk, ↓reduceIte],
         fun k hk x u v a b => by
          dsimp only [L]
          have hupd : ∀ w : Fin (n k) → ZMod 2,
              (fun m => if m ∈ I then Function.update x k w m else y m) =
                Function.update (fun m => if m ∈ I then x m else y m) k w := fun w => by
            funext m
            by_cases hm : m = k
            · subst hm; simp only [hk, ↓reduceIte, Function.update_self]
            · simp only [Function.update_of_ne hm]
          rw [hupd, hupd, hupd]
          exact hT.2 k (Finset.mem_univ k) _ u v a b⟩
    have heq : ∀ x, S x + T (x + y) =
        (S + T) x + ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), L I x := fun x => by
      rw [isMultilinearOn_add_expand hT x y,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
      simp only [Pi.add_apply, Finset.mem_univ, ↓reduceIte, L]
      ring
    simp_rw [heq]
    exact (le_abs_self _).trans (abs_sum_negOnePow_add_lower_le hd1 hST L hL)
  have hprod_int : (∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (S x).val) *
        (∑ z : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ (T z).val) ≤
      ((2 ^ ∑ k : Fin d, n k : ℕ) : ℤ) *
        (∑ x : ∀ k : Fin d, Fin (n k) → ZMod 2, (-1 : ℤ) ^ ((S + T) x).val) := by
    calc (∑ x, (-1 : ℤ) ^ (S x).val) * (∑ z, (-1 : ℤ) ^ (T z).val)
        = ∑ x, ∑ z, (-1 : ℤ) ^ (S x + T z).val := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => (negOnePow_zmod_add _ _).symm
      _ = ∑ x, ∑ y, (-1 : ℤ) ^ (S x + T (x + y)).val :=
          Finset.sum_congr rfl fun x _ =>
            (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
      _ = ∑ y, ∑ x, (-1 : ℤ) ^ (S x + T (x + y)).val := Finset.sum_comm
      _ ≤ ∑ _y : ∀ k : Fin d, Fin (n k) → ZMod 2,
            ∑ x, (-1 : ℤ) ^ ((S + T) x).val := Finset.sum_le_sum fun y _ => hdecouple y
      _ = ((2 ^ ∑ k : Fin d, n k : ℕ) : ℤ) * ∑ x, (-1 : ℤ) ^ ((S + T) x).val := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          have hcard : Fintype.card (∀ k : Fin d, Fin (n k) → ZMod 2) = 2 ^ ∑ k : Fin d, n k := by
            simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ZMod.card, Finset.prod_pow_eq_pow_sum]
          rw [hcard]
  have hsum_split : ∑ k : Fin d, n k = n j + ∑ k : {k : Fin d // k ≠ j}, n k.val :=
    fin_sum_eq_add_subtype_ne j n
  rw [hSsum, hTsum, hSTsum, hsum_split, pow_add] at hprod_int
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hprod_int
  have hmul_int : ((2 ^ (2 * n j) : ℕ) : ℤ) *
        (((sliceZeroFinset j S).card * (sliceZeroFinset j T).card : ℕ) : ℤ) ≤
      ((2 ^ (2 * n j) : ℕ) : ℤ) *
        (((2 ^ ∑ k : {k : Fin d // k ≠ j},
            n k.val) * (sliceZeroFinset j (S + T)).card : ℕ) : ℤ) := by
    push_cast at hprod_int ⊢
    have h2 : (2 : ℤ) ^ (2 * n j) = (2 : ℤ) ^ n j * (2 : ℤ) ^ n j := by
      rw [two_mul, pow_add]
    rw [h2]
    linarith
  have hpos : (0 : ℤ) < ((2 ^ (2 * n j) : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by norm_num : 0 < 2) (2 * n j)
  exact_mod_cast le_of_mul_le_mul_left hmul_int hpos

private lemma isMultilinearOn_comp_linear {R : Type*} [CommSemiring R] {d : ℕ}
    {m n : Fin d → ℕ} {S : Finset (Fin d)} {Φ : (∀ k : Fin d, Fin (n k) → R) → R}
    (hΦ : IsMultilinearOn S Φ) (f : ∀ k : Fin d, (Fin (m k) → R) →ₗ[R] (Fin (n k) → R)) :
    IsMultilinearOn S (fun x => Φ (fun k => f k (x k))) := by
  refine ⟨fun x y hxy => hΦ.1 _ _ fun k hk => congrArg (f k) (hxy k hk),
    fun k hk x u v a b => ?_⟩
  have hupd : ∀ w, (fun r => f r (Function.update x k w r)) =
      Function.update (fun r => f r (x r)) k (f k w) := fun w => funext fun r => by
    by_cases hr : r = k
    · subst hr; simp only [Function.update_self]
    · simp only [Function.update_of_ne hr]
  dsimp only; rw [hupd, hupd, hupd, map_add, map_smul, map_smul]; exact hΦ.2 k hk _ _ _ a b

private lemma isMultilinearOn_restrictScalars_linear {F E : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {Φ : (∀ k : Fin d, Fin (n k) → E) → E} (hΦ : IsMultilinearOn S Φ) (g : E →ₗ[F] F) :
    IsMultilinearOn S (fun x : ∀ k : Fin d, Fin (n k) → F =>
      g (Φ (fun k i => algebraMap F E (x k i)))) := by
  refine ⟨fun x y hxy => congrArg g (hΦ.1 _ _ fun k hk =>
      funext fun i => congrArg (algebraMap F E) (congrFun (hxy k hk) i)),
    fun k hk x u v a b => ?_⟩
  let ι (z : ∀ r : Fin d, Fin (n r) → F) : ∀ r : Fin d, Fin (n r) → E :=
    fun r i => algebraMap F E (z r i)
  have hupd : ∀ w, ι (Function.update x k w) =
      Function.update (ι x) k (fun i => algebraMap F E (w i)) := fun w => funext fun r => by
    by_cases hr : r = k
    · subst hr; simp only [ι, Function.update_self]
    · simp only [ι, Function.update_of_ne hr]
  have hlin : (fun i => algebraMap F E ((a • u + b • v) i)) =
      algebraMap F E a • (fun i => algebraMap F E (u i)) +
        algebraMap F E b • (fun i => algebraMap F E (v i)) :=
    funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  change g (Φ (ι (Function.update x k (a • u + b • v)))) =
    a * g (Φ (ι (Function.update x k u))) + b * g (Φ (ι (Function.update x k v)))
  rw [hupd, hlin, hΦ.2 k hk, ← hupd, ← hupd, ← Algebra.smul_def, ← Algebra.smul_def,
    map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]

private lemma card_sliceZeroFinset_sum_ge_of_subadd {F ι : Type*} [Field F] [Fintype F]
    {d : ℕ} {n : Fin d → ℕ} (j : Fin d) {a : ℕ} (s : Finset ι)
    (T : ι → (∀ k : Fin d, Fin (n k) → F) → F)
    (hml : ∀ i ∈ s, IsMultilinearOn Finset.univ (T i))
    (hark : ∀ i ∈ s,
      Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val ≤
        Fintype.card F ^ a * (sliceZeroFinset j (T i)).card)
    (hsub : ∀ {S₁ S₂ : (∀ k : Fin d, Fin (n k) → F) → F},
      IsMultilinearOn Finset.univ S₁ → IsMultilinearOn Finset.univ S₂ →
      (sliceZeroFinset j S₁).card * (sliceZeroFinset j S₂).card ≤
        (Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val) *
          (sliceZeroFinset j (S₁ + S₂)).card) :
    Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val ≤
      Fintype.card F ^ (s.card * a) * (sliceZeroFinset j (∑ i ∈ s, T i)).card := by
  classical
  set q := Fintype.card F
  set M' := ∑ k : {k : Fin d // k ≠ j}, n k.val
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, pow_zero, one_mul, Finset.sum_empty]
    have huniv :
        sliceZeroFinset j (0 : (∀ k : Fin d, Fin (n k) → F) → F) = Finset.univ := by
      ext y; simp only [mem_sliceZeroFinset_iff, Pi.zero_apply, implies_true, Finset.mem_univ]
    rw [huniv, Finset.card_univ]
    simp only [q, M', Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, le_rfl]
  | @insert i₀ s' hi₀ ih =>
    have hml₀ := hml i₀ (Finset.mem_insert_self i₀ s')
    have hml_s' : IsMultilinearOn Finset.univ (∑ i ∈ s', T i) :=
      ⟨fun x y hxy => by
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl fun i hi => (hml i (Finset.mem_insert_of_mem hi)).1 x y hxy,
       fun k hk x u v c₁ c₂ => by
        simp only [Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi =>
          (hml i (Finset.mem_insert_of_mem hi)).2 k hk x u v c₁ c₂⟩
    have h0 := hark i₀ (Finset.mem_insert_self i₀ s')
    have hs' := ih (fun i hi => hml i (Finset.mem_insert_of_mem hi))
      (fun i hi => hark i (Finset.mem_insert_of_mem hi))
    have hsub' := hsub hml₀ hml_s'
    have hmul : q ^ M' * q ^ M' ≤
        q ^ M' * (q ^ ((insert i₀ s').card * a) *
          (sliceZeroFinset j (∑ i ∈ insert i₀ s', T i)).card) := by
      rw [Finset.sum_insert hi₀, Finset.card_insert_of_notMem hi₀]
      calc q ^ M' * q ^ M'
          ≤ (q ^ a * (sliceZeroFinset j (T i₀)).card) *
              (q ^ (s'.card * a) * (sliceZeroFinset j (∑ i ∈ s', T i)).card) :=
            Nat.mul_le_mul h0 hs'
        _ = q ^ ((s'.card + 1) * a) *
              ((sliceZeroFinset j (T i₀)).card * (sliceZeroFinset j (∑ i ∈ s', T i)).card) := by
            rw [Nat.add_mul, one_mul, pow_add]; ring
        _ ≤ q ^ ((s'.card + 1) * a) *
              (q ^ M' * (sliceZeroFinset j (T i₀ + ∑ i ∈ s', T i)).card) :=
            Nat.mul_le_mul_left _ hsub'
        _ = q ^ M' * (q ^ ((s'.card + 1) * a) *
              (sliceZeroFinset j (T i₀ + ∑ i ∈ s', T i)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos Fintype.card_pos M')

private noncomputable def basisVecEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (ω : Module.Basis (Fin m) F E) (r : ℕ) : (Fin (m * r) → F) ≃ (Fin r → E) where
  toFun v i := ∑ u : Fin m, (v (finProdFinEquiv (u, i))) • ω u
  invFun v p := ω.repr (v (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm p).1
  left_inv v := by
    funext p
    change ω.coord (finProdFinEquiv.symm p).1
        (∑ u : Fin m, v (finProdFinEquiv (u, (finProdFinEquiv.symm p).2)) • ω u) = v p
    rw [map_sum]
    simp only [LinearMap.map_smul, Module.Basis.coord_apply, ω.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv v := by
    funext i
    simp only [Equiv.symm_apply_apply]
    exact ω.sum_repr (v i)

private lemma analyticRank_lift_card_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d : ℕ} {n : Fin d → ℕ} {m : ℕ}
    (ω : Module.Basis (Fin m) F E) (i₀ : Fin m) (hω1 : ω i₀ = 1)
    (T : (∀ k : Fin d, Fin (n k) → F) → F) (j : Fin d) :
    (sliceZeroFinset j (extendTensor (R := E) T)).card =
      (sliceZeroFinset j (fun X : ∀ k : Fin d, Fin (m * n k) → F =>
        ω.coord i₀ (extendTensor (R := E) T (fun k => basisVecEquiv ω (n k) (X k))))).card := by
  classical
  have hπ1 : ω.coord i₀ 1 = 1 := by
    simp only [Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  let eSlice : (∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → E) ≃
      (∀ k : {k : Fin d // k ≠ j}, Fin (m * n k.val) → F) :=
    Equiv.piCongrRight fun k => (basisVecEquiv ω (n k.val)).symm
  refine Finset.card_bij (fun y _ => eSlice y) (fun y hy => ?_)
    (fun _ _ _ _ h => eSlice.injective h) (fun y' hy' => ?_)
  · rw [mem_sliceZeroFinset_iff] at hy ⊢
    intro v'
    have harg : (fun k => basisVecEquiv ω (n k)
          (extCoord (n := fun a => m * n a) j (eSlice y) v' k)) =
        extCoord j y (basisVecEquiv ω (n j) v') := by
      funext k
      by_cases hk : k = j
      · subst hk; simp only [extCoord_self]
      · simp only [extCoord_ne hk, eSlice, Equiv.piCongrRight_apply]
        exact (basisVecEquiv ω (n k)).apply_symm_apply _
    simp only [harg, hy (basisVecEquiv ω (n j) v'), map_zero]
  · refine ⟨eSlice.symm y', ?_, eSlice.apply_symm_apply y'⟩
    rw [mem_sliceZeroFinset_iff] at hy' ⊢
    intro v
    by_contra hne
    set γ : E := extendTensor (R := E) T (extCoord j (eSlice.symm y') v)
    have hγ_inv : extendTensor (R := E) T (extCoord j (eSlice.symm y') (γ⁻¹ • v)) = 1 := by
      have h1 := isMultilinearOn_map_smul (extendTensor_isMultilinearOn (R := E) T)
        (Finset.mem_univ j) (extCoord j (eSlice.symm y') 0) γ⁻¹ v
      simp only [update_extCoord] at h1
      rw [h1]
      exact inv_mul_cancel₀ hne
    have harg : (fun k => basisVecEquiv ω (n k)
          (extCoord (n := fun a => m * n a) j y' ((basisVecEquiv ω (n j)).symm (γ⁻¹ • v)) k)) =
        extCoord j (eSlice.symm y') (γ⁻¹ • v) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp only [extCoord_self]; exact (basisVecEquiv ω (n k)).apply_symm_apply _
      · simp only [extCoord_ne hk]; rfl
    have h0 := hy' ((basisVecEquiv ω (n j)).symm (γ⁻¹ • v))
    simp only [harg, hγ_inv, hπ1] at h0
    exact one_ne_zero h0

private lemma analyticRank_lift_coeff_expand {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d : ℕ} {n : Fin d → ℕ} {m : ℕ}
    (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (T : (∀ k : Fin d, Fin (n k) → F) → F)
    (X : ∀ k : Fin d, Fin (m * n k) → F) (idx : ∀ k : Fin d, Fin (n k)) :
    π (algebraMap F E (T fun k => Pi.single (idx k) 1) *
        ∏ k : Fin d, basisVecEquiv ω (n k) (X k) (idx k)) =
      ∑ α : {k : Fin d // k ≠ j} → Fin m,
        (T fun k => Pi.single (idx k) 1) *
          ((∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
            X j (finProdFinEquiv (u, idx j))) *
          ∏ k' : {k' : Fin d // k' ≠ j},
            X k'.val (finProdFinEquiv (α k', idx k'.val))) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => basisVecEquiv ω (n k) (X k) (idx k)) j]
  change π (algebraMap F E (T fun k => Pi.single (idx k) 1) *
      ((∑ u : Fin m, X j (finProdFinEquiv (u, idx j)) • ω u) *
        ∏ k' : {k' : Fin d // k' ≠ j},
          ∑ u : Fin m, X k'.val (finProdFinEquiv (u, idx k'.val)) • ω u)) = _
  rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hprod_smul : (∏ k' : {k' : Fin d // k' ≠ j},
        (X k'.val (finProdFinEquiv (α k', idx k'.val))) • ω (α k')) =
      (∏ k' : {k' : Fin d // k' ≠ j}, X k'.val (finProdFinEquiv (α k', idx k'.val))) •
        (∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) := by
    simp_rw [Algebra.smul_def]
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod_smul, ← Algebra.smul_def, Algebra.smul_def (X j _), Algebra.smul_def (∏ k', _)]
  have hrearr : (T fun k => Pi.single (idx k) 1) •
      ((algebraMap F E (X j (finProdFinEquiv (u, idx j))) * ω u) *
        (algebraMap F E (∏ k', X k'.val (finProdFinEquiv (α k', idx k'.val))) *
          ∏ k', ω (α k'))) =
      ((T fun k => Pi.single (idx k) 1) * X j (finProdFinEquiv (u, idx j)) *
        ∏ k', X k'.val (finProdFinEquiv (α k', idx k'.val))) •
        (ω u * ∏ k', ω (α k')) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [hrearr, LinearMap.map_smul, smul_eq_mul]; ring

private noncomputable def liftSummand {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (T : (∀ k : Fin d, Fin (n k) → F) → F)
    (α : {k : Fin d // k ≠ j} → Fin m) (X : ∀ k : Fin d, Fin (m * n k) → F) : F :=
  T fun k =>
    if h : k = j then fun idx =>
      ∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
        X j (finProdFinEquiv (u, cast (congrArg (fun a => Fin (n a)) h) idx))
    else fun idx => X k (finProdFinEquiv (α ⟨k, h⟩, idx))

private lemma analyticRank_lift_eq_sum {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T) :
    (fun X : ∀ k : Fin d, Fin (m * n k) → F =>
      π (extendTensor (R := E) T (fun k => basisVecEquiv ω (n k) (X k)))) =
      ∑ α : {k : Fin d // k ≠ j} → Fin m, liftSummand ω π j T α := by
  funext X
  simp only [Finset.sum_apply, extendTensor, map_sum, liftSummand]
  simp_rw [analyticRank_lift_coeff_expand ω π j T X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← extendTensor_self hT]
  simp only [extendTensor, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp only [↓reduceDIte, cast_eq]
  · refine Finset.prod_bij (fun k _ => k.val)
      (fun k _ => Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ => by simp only [k.property, ↓reduceDIte])

private lemma liftSummand_isMultilinearOn {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T)
    (α : {k : Fin d // k ≠ j} → Fin m) :
    IsMultilinearOn Finset.univ (liftSummand ω π j T α) := by
  let linMap (k : Fin d) : (Fin (m * n k) → F) →ₗ[F] (Fin (n k) → F) :=
    if h : k = j then
      { toFun := fun w idx =>
          ∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
            w (finProdFinEquiv (u, idx))
        map_add' := fun w₁ w₂ => funext fun idx => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w => funext fun idx => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    else
      { toFun := fun w idx => w (finProdFinEquiv (α ⟨k, h⟩, idx))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have heq : liftSummand ω π j T α = fun X => T (fun k => linMap k (X k)) := by
    funext X
    dsimp only [liftSummand]
    congr 1; funext k
    by_cases hk : k = j
    · subst hk; simp only [linMap, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, cast_eq]
    · simp only [linMap, hk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  rw [heq]
  exact isMultilinearOn_comp_linear hT linMap

private lemma liftSummand_ark_ge {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {d : ℕ} {n : Fin d → ℕ} {a m : ℕ} (hm : 1 ≤ m)
    (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (T : (∀ k : Fin d, Fin (n k) → F) → F)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val)
    (α : {k : Fin d // k ≠ j} → Fin m) :
    Fintype.card F ^ (∑ k : {k : Fin d // k ≠ j}, m * n k.val) ≤
      Fintype.card F ^ a * (sliceZeroFinset j (liftSummand ω π j T α)).card := by
  classical
  set q := Fintype.card F
  set N' := ∑ k : {k : Fin d // k ≠ j}, n k.val
  let Free := ∀ k : {k : Fin d // k ≠ j}, ∀ u : {u : Fin m // u ≠ α k}, Fin (n k.val) → F
  let emb (p : (∀ k : {k : Fin d // k ≠ j}, Fin (n k.val) → F) × Free) :
      ∀ k : {k : Fin d // k ≠ j}, Fin (m * n k.val) → F := fun k idx =>
    let z := finProdFinEquiv.symm idx
    if h : z.1 = α k then p.1 k z.2 else p.2 k ⟨z.1, h⟩ z.2
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ h
    apply Prod.ext
    · funext k i
      simpa only [emb, Equiv.symm_apply_apply, ↓reduceDIte] using
        congrFun (congrFun h k) (finProdFinEquiv (α k, i))
    · funext k u i
      simpa only [emb, Equiv.symm_apply_apply, u.property, ↓reduceDIte] using
        congrFun (congrFun h k) (finProdFinEquiv (u.val, i))
  have hcard_le : (sliceZeroFinset j T).card * Fintype.card Free ≤
      (sliceZeroFinset j (liftSummand ω π j T α)).card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn emb (fun p hp => ?_) (fun _ _ _ _ h => hemb_inj h)
    rw [Finset.mem_coe, Finset.mem_product] at hp
    have hp1 := mem_sliceZeroFinset_iff.mp hp.1
    rw [Finset.mem_coe, mem_sliceZeroFinset_iff]
    intro v'
    dsimp only [liftSummand]
    have harg : (fun k => if h : k = j then fun idx =>
          ∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
            extCoord (n := fun a => m * n a) j (emb p) v' j
              (finProdFinEquiv (u, cast (congrArg (fun a => Fin (n a)) h) idx))
        else fun idx =>
          extCoord (n := fun a => m * n a) j (emb p) v' k (finProdFinEquiv (α ⟨k, h⟩, idx))) =
        extCoord j p.1 (fun idx =>
          ∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
            v' (finProdFinEquiv (u, idx))) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp only [↓reduceDIte, extCoord_self, cast_eq]
      · simp only [hk, ↓reduceDIte, extCoord_ne hk, emb, Equiv.symm_apply_apply]
    rw [harg]; exact hp1 _
  have hcard_free : Fintype.card Free = q ^ ((m - 1) * N') := by
    have h1 : Fintype.card Free = ∏ k : {k : Fin d // k ≠ j}, q ^ ((m - 1) * n k.val) := by
      simp only [Free, Fintype.card_pi]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hcard_u : Fintype.card {u : Fin m // u ≠ α k} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp only [q, Fintype.card_fin, Finset.prod_const, Finset.card_univ, hcard_u, ← pow_mul,
        mul_comm]
    rw [h1, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  rw [(Finset.mul_sum _ _ _).symm]
  calc q ^ (m * N')
      = q ^ ((m - 1) * N') * q ^ N' := by
        rw [← pow_add, show (m - 1) * N' + N' = m * N' by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]]
    _ ≤ q ^ ((m - 1) * N') * (q ^ a * (sliceZeroFinset j T).card) := Nat.mul_le_mul_left _ hark
    _ = q ^ a * ((sliceZeroFinset j T).card * Fintype.card Free) := by rw [hcard_free]; ring
    _ ≤ q ^ a * (sliceZeroFinset j (liftSummand ω π j T α)).card := Nat.mul_le_mul_left _ hcard_le

private lemma analyticRank_lift_extension {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} {a m : ℕ}
    (ω : Module.Basis (Fin m) F E) (i₀ : Fin m) (hω1 : ω i₀ = 1)
    (hcardE : Fintype.card E = Fintype.card F ^ m)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val)
    (hsub : ∀ {S₁ S₂ : (∀ k : Fin d, Fin (m * n k) → F) → F},
      IsMultilinearOn Finset.univ S₁ → IsMultilinearOn Finset.univ S₂ →
      (sliceZeroFinset j S₁).card * (sliceZeroFinset j S₂).card ≤
        (Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, m * n k.val) *
          (sliceZeroFinset j (S₁ + S₂)).card) :
    Fintype.card E ^ (m ^ (d - 2) * a) *
      (sliceZeroFinset j (extendTensor (R := E) T)).card ≥
    ∏ k : {k : Fin d // k ≠ j}, Fintype.card E ^ n k.val := by
  classical
  let π : E →ₗ[F] F := ω.coord i₀
  have hlov := card_sliceZeroFinset_sum_ge_of_subadd j
    (Finset.univ : Finset ({k : Fin d // k ≠ j} → Fin m)) (liftSummand ω π j T)
    (fun α _ => liftSummand_isMultilinearOn ω π j hT α)
    (fun α _ => liftSummand_ark_ge (Fin.pos i₀) ω π j T hark α) hsub
  have hcard_α : (Finset.univ : Finset ({k : Fin d // k ≠ j} → Fin m)).card = m ^ (d - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  rw [← analyticRank_lift_eq_sum ω π j hT, ← analyticRank_lift_card_eq ω i₀ hω1 T j, hcard_α]
    at hlov
  change ∏ k : {k : Fin d // k ≠ j}, Fintype.card E ^ n k.val ≤ _
  rwa [Finset.prod_pow_eq_pow_sum, hcardE, ← pow_mul, Finset.mul_sum, ← pow_mul, ← mul_assoc,
    ← pow_succ', show (d - 2) + 1 = d - 1 by omega]

private lemma hasPartitionRank_descent_extension {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d : ℕ} {n : Fin d → ℕ} {m r : ℕ}
    (ω : Module.Basis (Fin m) F E) (i₀ : Fin m) (hω1 : ω i₀ = 1)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T)
    (hprk : HasPartitionRank r (extendTensor (R := E) T)) :
    HasPartitionRank (m * r) T := by
  classical
  let π : E →ₗ[F] F := ω.coord i₀
  have hπ1 : π 1 = 1 := by
    simp only [π, Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  have hπ_alg : ∀ c : F, π (algebraMap F E c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, hπ1, smul_eq_mul, mul_one]
  let ι (x : ∀ k : Fin d, Fin (n k) → F) : ∀ k : Fin d, Fin (n k) → E :=
    fun k i => algebraMap F E (x k i)
  rcases hprk with ⟨k, hk, I, A, B, hAB, heq⟩
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  refine ⟨k * m, by rw [mul_comm k m]; exact Nat.mul_le_mul_left m hk,
    fun p => I (e.symm p).1, fun p x => ω.coord (e.symm p).2 (A (e.symm p).1 (ι x)),
    fun p x => π (ω (e.symm p).2 * B (e.symm p).1 (ι x)), fun p => ?_, fun x => ?_⟩
  · obtain ⟨hIne, hIcne, hAml, hBml⟩ := hAB (e.symm p).1
    exact ⟨hIne, hIcne, isMultilinearOn_restrictScalars_linear hAml (ω.coord (e.symm p).2),
      isMultilinearOn_restrictScalars_linear hBml (π.comp (LinearMap.mulLeft F (ω (e.symm p).2)))⟩
  · simp only [Module.Basis.coord_apply]
    have hsum_eq : ∑ p : Fin (k * m), ω.repr (A (e.symm p).1 (ι x)) (e.symm p).2 *
        π (ω (e.symm p).2 * B (e.symm p).1 (ι x)) =
      ∑ i : Fin k, ∑ u : Fin m, ω.repr (A i (ι x)) u * π (ω u * B i (ι x)) := by
      rw [(Fintype.sum_prod_type
        (fun q : Fin k × Fin m => ω.repr (A q.1 (ι x)) q.2 * π (ω q.2 * B q.1 (ι x)))).symm]
      exact (Fintype.sum_equiv e _ _ fun q => by simp only [Equiv.symm_apply_apply]).symm
    rw [hsum_eq]
    have hinner : ∀ i : Fin k, ∑ u : Fin m, ω.repr (A i (ι x)) u * π (ω u * B i (ι x)) =
        π (A i (ι x) * B i (ι x)) := fun i => by
      have h1 : ∑ u : Fin m, ω.repr (A i (ι x)) u * π (ω u * B i (ι x)) =
          π (∑ u : Fin m, (ω.repr (A i (ι x)) u) • (ω u * B i (ι x))) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun u _ => by rw [LinearMap.map_smul, smul_eq_mul]
      rw [h1]; congr 1; simp_rw [← smul_mul_assoc]; rw [← Finset.sum_mul, ω.sum_repr]
    simp_rw [hinner]; rw [← map_sum, ← heq (ι x), extendTensor_algebraMap hT x, hπ_alg]

end LovettAndBaseChange

/-! ### Module 6: Closed-form arithmetic thresholds, monotonicity, and Theorems B / B₄ -/

section ArithmeticBoundsAndMain

private lemma poly_le_q_pow_three_mul {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    k * q + (3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2) ≤ q ^ (3 * k + 2) := by
  have h2 : 3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2 ≤ 2 ^ (3 * k + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 3 * (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 2 * (k + 1) + 2 ≤
          8 * (3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2) := by nlinarith
      rw [show 3 * (k + 1) + 1 = 3 + (3 * k + 1) by omega, pow_add]; nlinarith
  have hk_q : k * q ≤ q ^ (3 * k + 1) := by
    have hk2 : k ≤ 2 ^ (3 * k) :=
      (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ]; exact Nat.mul_le_mul_right q (hk2.trans (Nat.pow_le_pow_left hq _))
  have hc_q := h2.trans (Nat.pow_le_pow_left hq (3 * k + 1))
  have hsum : k * q + (3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2) ≤ 2 * q ^ (3 * k + 1) := by omega
  exact hsum.trans ((Nat.mul_le_mul_right _ hq).trans (pow_succ' q (3 * k + 1)).symm.le)

private lemma geom_sum_le_two_mul_pow {A : ℕ} (hA : 1 ≤ A) :
    ∀ p : ℕ, ∑ j ∈ Finset.range (p + 1), (A + 1) ^ j ≤ 2 * (A + 1) ^ p
  | 0 => by simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]; omega
  | p + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := geom_sum_le_two_mul_pow hA p
    have hmul := Nat.mul_le_mul_right ((A + 1) ^ p) (by omega : 2 ≤ A + 1)
    omega

private lemma extDeg_le_q_pow_s {q d a : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) :
    let k := d - 2; let L := Nat.log q a; let s := Nat.log q (L + 1) + 3 * k + 2
    k * L + k ^ 2 * s + 2 * d - 2 ≤ q ^ s := by
  intro k L s; set r := Nat.log q (L + 1)
  have hL_lt : L + 1 < q ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) (L + 1)
  have hL_le : L ≤ q * q ^ r := by rw [pow_succ'] at hL_lt; omega
  have hr_le : r ≤ q ^ r := (Nat.lt_two_pow_self (n := r)).le.trans (Nat.pow_le_pow_left hq r)
  have h1_le : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
  have hm_eq : k * L + k ^ 2 * s + 2 * d - 2 =
      k * L + k ^ 2 * r + (3 * k ^ 3 + 2 * k ^ 2 + 2 * k + 2) := by
    have hsub : k * L + k ^ 2 * (r + 3 * k + 2) + 2 * d - 2 =
        k * L + k ^ 2 * (r + 3 * k + 2) + (2 * k + 2) := by omega
    dsimp only [s]; rw [hsub]; ring
  have hpoly := Nat.mul_le_mul_right (q ^ r) (poly_le_q_pow_three_mul hq k)
  rw [show q ^ s = q ^ (3 * k + 2) * q ^ r by rw [← pow_add]; congr 1; dsimp only [s]; omega]
  have h1 := Nat.mul_le_mul_left k hL_le
  have h2 := Nat.mul_le_mul_left (k ^ 2) hr_le
  have h3 := Nat.mul_le_mul_left (3 * k ^ 3 + 2 * k ^ 2 + 2 * k + 2) h1_le
  linarith

/-- For any base `q ≥ 2`, order `d ≥ 3`, and `a ≥ 1`, the explicit extension degree
`m = (d - 2) * ⌊log_q a⌋ + (d - 2)^2 * (⌊log_q (⌊log_q a⌋ + 1)⌋ + 3*(d - 2) + 2) + 2*d - 2`
satisfies `1 ≤ m` and `prkFieldThreshold d (m ^ (d - 2) * a) ≤ q ^ m`. -/
theorem prkFieldThreshold_le_q_pow_general {q d a : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) (ha : 1 ≤ a) :
    let k := d - 2
    let L := Nat.log q a
    let s := Nat.log q (L + 1) + 3 * k + 2
    let m := k * L + k ^ 2 * s + 2 * d - 2
    1 ≤ m ∧ prkFieldThreshold d (m ^ k * a) ≤ q ^ m := by
  intro k L s m
  have hk1 : 1 ≤ k := by omega
  have hm_ge : 2 * k + 2 ≤ m := by dsimp only [m, k]; omega
  refine ⟨by omega, ?_⟩
  have hnot2 : ¬ (d ≤ 2) := by omega
  simp only [prkFieldThreshold, hnot2, ↓reduceIte]
  refine max_le ?_ ?_
  · calc 2 * d - 2 ≤ m := by dsimp only [m, k]; omega
      _ ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
      _ ≤ q ^ m := Nat.pow_le_pow_left hq m
  · set A := m ^ k * a
    have hmk_ge : 2 ≤ m ^ k :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ m ^ 1 := Nat.pow_le_pow_left (by omega) 1
        _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk1
    have hA1 : 1 ≤ A := by have := Nat.mul_le_mul hmk_ge ha; omega
    have hmu : ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j ≤ 2 * (A + 2) ^ (k - 1) := by
      rw [show d - 2 = (k - 1) + 1 by omega]
      exact (geom_sum_le_two_mul_pow hA1 (k - 1)).trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
    have h2delta : 2 * ((A + 2) * (∑ j ∈ Finset.range (d - 2), (A + 1) ^ j) - (d - 2)) ≤
        4 * (A + 2) ^ k := by
      have h1 := Nat.mul_le_mul_left (A + 2) hmu
      have h2 : (A + 2) * (2 * (A + 2) ^ (k - 1)) = 2 * (A + 2) ^ k := by
        rw [← mul_assoc, mul_comm (A + 2) 2, mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
      omega
    have ha_lt : a < q ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have hA2 : A + 2 ≤ m ^ k * q ^ (L + 1) := by
      have h1 : a ≤ q ^ (L + 1) - 1 := by omega
      calc A + 2 = m ^ k * a + 2 := rfl
        _ ≤ m ^ k * (q ^ (L + 1) - 1) + m ^ k := Nat.add_le_add (Nat.mul_le_mul_left _ h1) hmk_ge
        _ = m ^ k * q ^ (L + 1) := by
            have hq_pos : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
            conv_rhs => rw [show q ^ (L + 1) = (q ^ (L + 1) - 1) + 1 by omega]
            ring
    have hpow_m : (m ^ k) ^ k ≤ q ^ (k ^ 2 * s) :=
      calc (m ^ k) ^ k = m ^ (k ^ 2) := by rw [← pow_mul, sq]
        _ ≤ (q ^ s) ^ (k ^ 2) := Nat.pow_le_pow_left (extDeg_le_q_pow_s hq hd) _
        _ = q ^ (k ^ 2 * s) := by rw [← pow_mul, mul_comm]
    have h4_le_q2 : 4 ≤ q ^ 2 := by nlinarith
    calc 2 * ((A + 2) * (∑ j ∈ Finset.range (d - 2), (A + 1) ^ j) - (d - 2))
        ≤ 4 * (A + 2) ^ k := h2delta
      _ ≤ q ^ 2 * (m ^ k * q ^ (L + 1)) ^ k := Nat.mul_le_mul h4_le_q2 (Nat.pow_le_pow_left hA2 k)
      _ = q ^ (k * L + k + 2) * (m ^ k) ^ k := by
          rw [mul_pow, ← pow_mul q]
          calc q ^ 2 * ((m ^ k) ^ k * q ^ ((L + 1) * k))
              = (q ^ 2 * q ^ ((L + 1) * k)) * (m ^ k) ^ k := by ring
            _ = q ^ (k * L + k + 2) * (m ^ k) ^ k := by rw [← pow_add]; congr 2; ring
      _ ≤ q ^ (k * L + 2 * k + 2) * q ^ (k ^ 2 * s) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hpow_m
      _ = q ^ m := by rw [← pow_add]; congr 1; dsimp only [m, k]; omega

private lemma two_mul_le_two_pow_add_one (r : ℕ) : 2 * r ≤ 2 ^ r + 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    cases r with
    | zero => norm_num
    | succ r' =>
      have hpos : 2 ≤ 2 ^ (r' + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (r' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']
      omega

private lemma prkFieldThreshold_four_le_two_pow_sharp (a : ℕ) :
    let L := Nat.log 2 a
    let m := 2 * L + 4 * Nat.log 2 (L + 8) + 15
    1 ≤ m ∧ prkFieldThreshold 4 (m ^ 2 * a) ≤ 2 ^ m := by
  intro L m
  set r := Nat.log 2 (L + 8)
  have hm15 : 15 ≤ m := by
    dsimp only [m]
    omega
  refine ⟨by omega, ?_⟩
  simp only [prkFieldThreshold, show ¬ (4 ≤ 2) by omega, ↓reduceIte]
  refine max_le ?_ ?_
  · calc 2 * 4 - 2 = 6 := by norm_num
      _ ≤ m := by omega
      _ ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  · set A := m ^ 2 * a
    have hm2 : 2 ≤ m ^ 2 := by nlinarith
    have hmu4 : ∑ j ∈ Finset.range (4 - 2), (A + 1) ^ j = A + 2 := by
      have : 4 - 2 = 2 := rfl
      rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      omega
    have ha_lt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hA2 : A + 2 ≤ m ^ 2 * 2 ^ (L + 1) := by
      have h1 : a ≤ 2 ^ (L + 1) - 1 := by omega
      have hpow_pos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      calc A + 2 = m ^ 2 * a + 2 := rfl
        _ ≤ m ^ 2 * (2 ^ (L + 1) - 1) + m ^ 2 := Nat.add_le_add (Nat.mul_le_mul_left _ h1) hm2
        _ = m ^ 2 * 2 ^ (L + 1) := by
            conv_rhs => rw [show 2 ^ (L + 1) = (2 ^ (L + 1) - 1) + 1 by omega]
            ring
    have hr_le : 2 ^ r ≤ L + 8 := Nat.pow_log_le_self 2 (by omega)
    have hr_lt : L + 8 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L + 8)
    have hm_le : m ≤ 2 ^ (r + 3) := by
      have h2r := two_mul_le_two_pow_add_one r
      have h4r : 4 * r ≤ 2 * L + 18 := by omega
      have hpow3 : 2 ^ (r + 3) = 4 * 2 ^ (r + 1) := by
        rw [show r + 3 = 2 + (r + 1) by omega, pow_add]
        norm_num
      dsimp only [m]
      omega
    have hm4 : m ^ 4 ≤ 2 ^ (4 * r + 12) := by
      calc m ^ 4 ≤ (2 ^ (r + 3)) ^ 4 := Nat.pow_le_pow_left hm_le 4
        _ = 2 ^ (4 * r + 12) := by
            rw [← pow_mul]
            congr 1
            ring
    calc 2 * ((A + 2) * (∑ j ∈ Finset.range (4 - 2), (A + 1) ^ j) - (4 - 2))
        ≤ 2 * ((A + 2) * (A + 2)) := by
            rw [hmu4]
            omega
      _ = 2 * (A + 2) ^ 2 := by ring
      _ ≤ 2 * (m ^ 2 * 2 ^ (L + 1)) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hA2 2)
      _ = 2 ^ (2 * L + 3) * m ^ 4 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          calc 2 * (m ^ (2 * 2) * 2 ^ ((L + 1) * 2))
              = (2 ^ 1 * 2 ^ ((L + 1) * 2)) * m ^ 4 := by ring
            _ = 2 ^ (2 * L + 3) * m ^ 4 := by
                rw [← pow_add]
                congr 2
                ring
      _ ≤ 2 ^ (2 * L + 3) * 2 ^ (4 * r + 12) := Nat.mul_le_mul_left _ hm4
      _ = 2 ^ m := by
          rw [← pow_add]
          congr 1
          dsimp only [m, r]
          omega

/-- Monotonicity of the all-order quasi-linear partition-rank bound `moshkovitzZhuBound d`. -/
theorem monotone_moshkovitzZhuBound (d : ℕ) : Monotone (moshkovitzZhuBound d) := by
  intro a₁ a₂ hle
  by_cases ha1 : a₁ = 0
  · subst ha1
    simp only [moshkovitzZhuBound, ↓reduceIte, Nat.zero_le]
  · have ha2 : a₂ ≠ 0 := by omega
    simp only [moshkovitzZhuBound, ha1, ha2, ↓reduceIte]
    split_ifs with hd2
    · exact hle
    · have hL : Nat.log 2 a₁ ≤ Nat.log 2 a₂ := Nat.log_mono_right hle
      have hlogL : Nat.log 2 (Nat.log 2 a₁ + 1) ≤ Nat.log 2 (Nat.log 2 a₂ + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hL 1)
      have hm : (d - 2) * Nat.log 2 a₁ +
            (d - 2) ^ 2 * (Nat.log 2 (Nat.log 2 a₁ + 1) + 3 * (d - 2) + 2) + 2 * d - 2 ≤
          (d - 2) * Nat.log 2 a₂ +
            (d - 2) ^ 2 * (Nat.log 2 (Nat.log 2 a₂ + 1) + 3 * (d - 2) + 2) + 2 * d - 2 := by
        apply Nat.sub_le_sub_right
        apply Nat.add_le_add_right
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hL)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hlogL _) _))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.pow_le_pow_left hm _)

/-- Monotonicity of the sharpened order-`4` bound `moshkovitzZhuBoundFour`. -/
theorem monotone_moshkovitzZhuBoundFour : Monotone moshkovitzZhuBoundFour := by
  intro a₁ a₂ hle
  by_cases ha1 : a₁ = 0
  · subst ha1
    simp only [moshkovitzZhuBoundFour, ↓reduceIte, Nat.zero_le]
  · have ha2 : a₂ ≠ 0 := by omega
    simp only [moshkovitzZhuBoundFour, ha1, ha2, ↓reduceIte]
    have hL : Nat.log 2 a₁ ≤ Nat.log 2 a₂ := Nat.log_mono_right hle
    have hlogL : Nat.log 2 (Nat.log 2 a₁ + 8) ≤ Nat.log 2 (Nat.log 2 a₂ + 8) :=
      Nat.log_mono_right (Nat.add_le_add_right hL 8)
    have hm : 2 * Nat.log 2 a₁ + 4 * Nat.log 2 (Nat.log 2 a₁ + 8) + 15 ≤
        2 * Nat.log 2 a₂ + 4 * Nat.log 2 (Nat.log 2 a₂ + 8) + 15 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 7 hle) (Nat.pow_le_pow_left hm 3)

/-- A form whose mode-`j` slice-zero finset covers all off-`j` inputs vanishes identically and
therefore has partition rank `0`. -/
private lemma hasPartitionRank_zero_of_sliceZero_ge {F : Type*} [CommSemiring F] [Fintype F]
    {d : ℕ} {n : Fin d → ℕ} (j : Fin d) {T : (∀ k : Fin d, Fin (n k) → F) → F}
    (hark : Fintype.card F ^ 0 * (sliceZeroFinset j T).card ≥
      Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val) :
    HasPartitionRank 0 T := by
  apply hasPartitionRank_zero_of_eq_zero
  have huniv : sliceZeroFinset j T = Finset.univ := Finset.eq_univ_of_card _
    (le_antisymm (Finset.card_le_univ _) (by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      simpa only [pow_zero, one_mul] using hark))
  intro x
  have h0 := mem_sliceZeroFinset_iff.mp
    (show (fun k : {k : Fin d // k ≠ j} => x k.val) ∈ sliceZeroFinset j T by
      rw [huniv]; exact Finset.mem_univ _) (x j)
  exact ((extCoordEquiv j).left_inv x : extCoord j (fun k => x k.val) (x j) = x) ▸ h0

/-- Base-change extension theorem for partition rank over any finite field `F` (uses `GaloisField`
internally only). -/
theorem hasPartitionRank_of_field_ext_degree {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 3 ≤ d) {n : Fin d → ℕ} {a m : ℕ} (hm : 1 ≤ m)
    (hq : prkFieldThreshold d (m ^ (d - 2) * a) ≤ Fintype.card F ^ m)
    {T : (∀ k : Fin d, Fin (n k) → F) → F} (hT : IsMultilinearOn Finset.univ T) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, n k.val)
    (hsub : ∀ {S₁ S₂ : (∀ k : Fin d, Fin (m * n k) → F) → F},
      IsMultilinearOn Finset.univ S₁ → IsMultilinearOn Finset.univ S₂ →
      (sliceZeroFinset j S₁).card * (sliceZeroFinset j S₂).card ≤
        (Fintype.card F ^ ∑ k : {k : Fin d // k ≠ j}, m * n k.val) *
          (sliceZeroFinset j (S₁ + S₂)).card) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * a * m ^ (d - 1)) T := by
  classical
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨r, hp_prime, hcardF⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let E := GaloisField p (r.val * m)
  let _ : Fintype E := Fintype.ofFinite E
  have hrm0 : r.val * m ≠ 0 := Nat.mul_ne_zero r.ne_zero (by omega)
  have hfinF : Module.finrank (ZMod p) F = r.val :=
    Nat.pow_right_injective hp_prime.one_lt
      (by dsimp only; rw [FiniteField.pow_finrank_eq_card p F, hcardF])
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E)
    (by rw [hfinF, GaloisField.finrank p hrm0]; exact dvd_mul_right r.val m)
  let _ : Algebra F E := ι.toRingHom.toAlgebra
  have hcardE : Fintype.card E = Fintype.card F ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (r.val * m) hrm0, hcardF, pow_mul]
  have hfinFE : Module.finrank F E = m :=
    (Nat.pow_right_injective (Fintype.one_lt_card (α := F))
      (by dsimp only; rw [← hcardE, Module.card_eq_pow_finrank (K := F) (V := E)])).symm
  have hli : LinearIndepOn F id ({(1 : E)} : Set E) := LinearIndepOn.singleton one_ne_zero
  let b0 := Module.Basis.extend hli
  let _ : Fintype ↥(hli.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let eIdx : ↥(hli.extend (Set.subset_univ _)) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b0, hfinFE])
  let ω : Module.Basis (Fin m) F E := b0.reindex eIdx
  have h1mem : (1 : E) ∈ hli.extend (Set.subset_univ _) :=
    hli.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
  have hω1 : ω (eIdx ⟨1, h1mem⟩) = 1 := by
    simp only [ω, Module.Basis.reindex_apply, Equiv.symm_apply_apply, b0,
      Module.Basis.extend_apply_self]
  have harkE := analyticRank_lift_extension (by omega : 2 ≤ d) ω (eIdx ⟨1, h1mem⟩) hω1 hcardE
    hT j hark hsub
  have hprkE := hasPartitionRank_of_large_field (by omega : 2 ≤ d) (hcardE ▸ hq)
    (extendTensor_isMultilinearOn (R := E) T) j harkE
  have hdesc := hasPartitionRank_descent_extension ω (eIdx ⟨1, h1mem⟩) hω1 hT hprkE
  have hr_eq : m * ((2 ^ (d - 1) - 1) * (m ^ (d - 2) * a)) =
      (2 ^ (d - 1) - 1) * a * m ^ (d - 1) := by
    rw [show m ^ (d - 1) = m * m ^ (d - 2) by rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]]
    ring
  rwa [hr_eq] at hdesc

/-- Unconditional all-order quasi-linear partition-rank vs. analytic-rank theorem over `ZMod 2`
for all `d ≥ 2`, proved with explicit closed-form integer constants and zero `Real` imports
(effective form of [MoshkovitzZhu2022]; exact internal theorem/page locators not verified
offline). -/
theorem hasPartitionRank_moshkovitzZhuBound_zmod_two {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    {a : ℕ} {T : (∀ k : Fin d, Fin (n k) → ZMod 2) → ZMod 2}
    (hT : IsMultilinearOn Finset.univ T) (j : Fin d)
    (hark : 2 ^ a * (sliceZeroFinset j T).card ≥ 2 ^ ∑ k : {k : Fin d // k ≠ j}, n k.val) :
    HasPartitionRank (moshkovitzZhuBound d a) T := by
  by_cases ha : a = 0
  · subst ha
    simpa only [moshkovitzZhuBound, ↓reduceIte] using
      hasPartitionRank_zero_of_sliceZero_ge j (by simpa only [ZMod.card] using hark)
  · by_cases hd2 : d ≤ 2
    · have hdeq : d = 2 := by omega
      subst hdeq
      simp only [moshkovitzZhuBound, ha, le_rfl, ↓reduceIte]
      have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
      have hq : prkFieldThreshold 2 a ≤ Fintype.card (ZMod 2) := by
        simp only [prkFieldThreshold, le_rfl, ↓reduceIte, hcard2]
      have hark' : Fintype.card (ZMod 2) ^ a * (sliceZeroFinset j T).card ≥
          ∏ k : {k : Fin 2 // k ≠ j}, Fintype.card (ZMod 2) ^ n k.val := by
        simpa only [hcard2, Finset.prod_pow_eq_pow_sum] using hark
      simpa only [show (2 ^ (2 - 1) - 1) * a = a by omega] using
        hasPartitionRank_of_large_field (le_rfl : 2 ≤ 2) hq hT j hark'
    · have hd3 : 3 ≤ d := by omega
      have ha1 : 1 ≤ a := by omega
      obtain ⟨hm1, hq⟩ := prkFieldThreshold_le_q_pow_general (by norm_num : 2 ≤ 2) hd3 ha1
      simp only [moshkovitzZhuBound, ha, hd2, ↓reduceIte]
      exact hasPartitionRank_of_field_ext_degree hd3 hm1 (by simpa only [ZMod.card] using hq) hT j
        (by simpa only [ZMod.card] using hark)
        (fun hS₁ hS₂ => by
          simpa only [ZMod.card] using card_sliceZeroFinset_mul_le_zmod_two j hS₁ hS₂)

/-- Sharpened unconditional order-`4` quasi-linear partition-rank bound over `ZMod 2`,
yielding `HasPartitionRank (moshkovitzZhuBoundFour a) T` (`(56 + o(1)) a (log₂ a)³`, zero `Real`
imports; effective order-`4` specialization of [MoshkovitzZhu2022], exact internal locators not
verified offline). -/
theorem hasPartitionRank_moshkovitzZhuBoundFour_zmod_two {n : Fin 4 → ℕ} {a : ℕ}
    {T : (∀ k : Fin 4, Fin (n k) → ZMod 2) → ZMod 2}
    (hT : IsMultilinearOn Finset.univ T) (j : Fin 4)
    (hark : 2 ^ a * (sliceZeroFinset j T).card ≥ 2 ^ ∑ k : {k : Fin 4 // k ≠ j}, n k.val) :
    HasPartitionRank (moshkovitzZhuBoundFour a) T := by
  by_cases ha : a = 0
  · subst ha
    simpa only [moshkovitzZhuBoundFour, ↓reduceIte] using
      hasPartitionRank_zero_of_sliceZero_ge j (by simpa only [ZMod.card] using hark)
  · obtain ⟨hm1, hq⟩ := prkFieldThreshold_four_le_two_pow_sharp a
    simp only [moshkovitzZhuBoundFour, ha, ↓reduceIte]
    simpa only [show 2 ^ (4 - 1) - 1 = 7 by norm_num] using
      hasPartitionRank_of_field_ext_degree (by omega : 3 ≤ 4) hm1
        (by simpa only [ZMod.card] using hq) hT j (by simpa only [ZMod.card] using hark)
        (fun hS₁ hS₂ => by
          simpa only [ZMod.card] using card_sliceZeroFinset_mul_le_zmod_two j hS₁ hS₂)

end ArithmeticBoundsAndMain

end Cslib.Tensor

end
