/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.MatrixRank
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# General-Width Adjugate Bounds, Block Normalization, and Schur Factorization

This module provides general-width (`w ≥ 1`), all-characteristic matrix-factorization foundations
over arbitrary fields `K` (including finite fields and imperfect positive-characteristic fields),
building on `MatrixRank`, `Matrix.exists_submatrix_det_ne_zero`, and
`rank_list_prod_eq_of_adjacent`:

1. **General-width adjugate, outer-product, and Markov lemmas**: `adjugate_ne_zero_and_rank_one`,
   `pred_le_rank_of_adjugate_ne_zero`, `exists_outer_of_rank_one`, and the trailing-factor
   extension `rank_list_prod_mul_eq_of_adjacent` of the equal-rank Markov lemma.
2. **Sequential block basis normalization** (`exists_sequential_block_normalization`): for any
   chain `B₀, …, B_{s-1} ∈ K^{w × w}` with every `B_j` and the full product of rank `r ≤ w`,
   there exist invertible `P₀, …, P_s ∈ GL_w(K)` with `P_j⁻¹ B_j P_{j+1} = diag(I_r, 0_{w-r})`.
3. **Division-free Schur-complement identity and chain telescoping** (`schur_poly_identity`,
   `schur_chain_prod`): proves `det(I_r + E) • H = G * adj(I_r + E) * F` directly over
   `MvPolynomial (Fin n) K`, and telescopes any Schur-factored matrix chain over any commutative
   ring into `U₀ * (∏ K_j) * V_{s-1}` with adjacent coupling `K_j = I_r + E_j + F_j A_{j+1}`.
4. **Greedy rank-`r` interval decomposition** (`exists_greedy_rank_decomp`): decomposes any
   interval of generic rank `r` into minimal rank-`r` blocks `L_j * M_{q_j}` plus a higher-rank
   tail `R`.

## Main results

* `exists_sequential_block_normalization`: sequential `GL_w(K)` basis normalization transforming
  an equal-rank chain into constant `diagBlock w r` at every factor.
* `schur_poly_identity`: division-free polynomial Schur-complement vanishing
  `det(I_r + E) • H = G * adjugate (I_r + E) * F` for rank-`r` normalized polynomial matrices.
* `schur_chain_prod`: ring-generic telescoping of a normalized rank-`r` chain into adjacent-coupled
  factors `I_r + E_j + F_j * A_{j+1}`.
* `exists_greedy_rank_decomp`: greedy decomposition of any rank-`r` interval into minimal rank-`r`
  blocks `L_j * M_{q_j}` with `genericRank L_j ≥ r + 1` and tail `genericRank R ≥ r + 1`.
-/

public section

open scoped BigOperators Matrix

namespace Cslib.Circuits.Arithmetic.SumROABPPit
open Finset MvPolynomial

/-! ### §1. General-Width Adjugate, Rank-1 Outer Product, and Markov Extension -/

/-- Any matrix with nonzero adjugate has rank at least `w - 1`. -/
theorem pred_le_rank_of_adjugate_ne_zero {K : Type*} [Field K] {w : ℕ}
    {A : Matrix (Fin w) (Fin w) K} (hadj : A.adjugate ≠ 0) : w - 1 ≤ A.rank := by
  by_contra hlt
  have hle : A.rank + 2 ≤ w := by omega
  apply hadj
  refine Matrix.ext fun i j => ?_
  rw [Matrix.adjugate_apply, Matrix.zero_apply]
  let B : Matrix (Fin w) (Fin w) K := A.updateRow j (Pi.single i (1 : K))
  let D : Matrix (Fin w) (Fin w) K :=
    Matrix.of fun r c => if r = j then Pi.single (M := fun _ => K) i (1 : K) c - A j c else 0
  have hdecomp : B = A + D := Matrix.ext fun r c => by
    simp only [B, D, Matrix.add_apply, Matrix.of_apply, Matrix.updateRow_apply]
    split_ifs with hr
    · subst hr
      simp only [add_sub_cancel]
    · simp only [add_zero]
  have hDrk : D.rank ≤ 1 := by
    have hD : D = Matrix.of (fun r (_ : Fin 1) => if r = j then (1 : K) else 0) *
        Matrix.of (fun (_ : Fin 1) c => Pi.single (M := fun _ => K) i (1 : K) c - A j c) :=
      Matrix.ext fun r c => by
        simp only [D, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
        split_ifs <;> simp
    rw [hD]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  have hBrk : B.rank ≤ A.rank + D.rank := hdecomp ▸ Cslib.ForMathlib.Matrix.rank_add_le A D
  by_contra hd
  have hfull : B.rank = w := (rank_eq_full_iff_det_ne_zero B).mpr hd
  omega

/-- If `A ∈ K^{w × w}` has rank `w - 1` (`1 ≤ w`), then `A.adjugate ≠ 0` and
`A.adjugate.rank = 1`. -/
theorem adjugate_ne_zero_and_rank_one {K : Type*} [Field K] {w : ℕ} (hw : 1 ≤ w)
    {A : Matrix (Fin w) (Fin w) K} (hr : A.rank = w - 1) :
    A.adjugate ≠ 0 ∧ A.adjugate.rank = 1 := by
  classical
  have hne : A.adjugate ≠ 0 := by
    obtain ⟨r, c, hrinj, hcinj, hdet⟩ := Matrix.exists_submatrix_det_ne_zero A
    have hmiss : ∀ (f : Fin A.rank → Fin w), Function.Injective f →
        ∃ i₀ : Fin w, i₀ ∉ Finset.univ.image f := fun f hfinj => by
      by_contra hall
      push Not at hall
      have hcard := Finset.card_image_of_injective Finset.univ hfinj
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin] at hcard
      omega
    obtain ⟨i₀, hi₀⟩ := hmiss r hrinj
    obtain ⟨j₀, hj₀⟩ := hmiss c hcinj
    let m := A.rank
    have hmw : m + 1 = w := by omega
    have hcons_equiv : ∀ (f : Fin m → Fin w) (x : Fin w), Function.Injective f →
        x ∉ Finset.univ.image f →
        ∃ e : Fin (m + 1) ≃ Fin w, e 0 = x ∧ ∀ a : Fin m, e a.succ = f a := fun f x hfinj hx => by
      have hinj : Function.Injective (Fin.cons x f) := fun a b => by
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · intro _
          rfl
        · intro h
          exact absurd (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, h.symm⟩) hx
        · intro h
          exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, h⟩) hx
        · intro h
          exact congrArg Fin.succ (hfinj h)
      exact ⟨Equiv.ofBijective (Fin.cons x f)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hmw]⟩), rfl, fun _ => rfl⟩
    obtain ⟨er, her0, herS⟩ := hcons_equiv r i₀ hrinj hi₀
    obtain ⟨ec, hec0, hecS⟩ := hcons_equiv c j₀ hcinj hj₀
    let B : Matrix (Fin w) (Fin w) K := A.updateRow i₀ (Pi.single j₀ 1)
    have hBsub_det : (B.submatrix er ec).det = (A.submatrix r c).det := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
      · have h00 : B (er 0) (ec 0) = 1 := by
          simp only [B, her0, hec0, Matrix.updateRow_self, Pi.single_eq_same]
        have hminor : (B.submatrix er ec).submatrix Fin.succ (Fin.succAbove (0 : Fin (m + 1))) =
            A.submatrix r c := by
          ext a b
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, B, herS, hecS,
            Matrix.updateRow_apply]
          exact ite_eq_right fun h => hi₀ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
        rw [Matrix.submatrix_apply, h00, hminor]
        simp
      · intro j _ hj0
        have hnej : ec j ≠ j₀ := fun h => hj0 (ec.injective (h.trans hec0.symm))
        simp only [Matrix.submatrix_apply, B, her0, Matrix.updateRow_self,
          Pi.single_eq_of_ne hnej 1, mul_zero, zero_mul]
      · intro habs
        exact absurd (Finset.mem_univ 0) habs
    intro hz
    have hBdet : B.det = 0 := by
      simpa only [Matrix.adjugate_apply, Matrix.zero_apply] using congrFun (congrFun hz j₀) i₀
    have hBrk : (B.submatrix er ec).rank = m + 1 := by
      rw [Matrix.rank_of_det_ne_zero (hBsub_det.symm ▸ hdet), Fintype.card_fin]
    rw [Matrix.rank_submatrix] at hBrk
    exact ((rank_eq_full_iff_det_ne_zero B).mp (hBrk.trans hmw)) hBdet
  refine ⟨hne, ?_⟩
  have hdet0 : A.det = 0 := by_contra fun hd => by
    have := (rank_eq_full_iff_det_ne_zero A).mpr hd
    omega
  have hmul0 : A * A.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet0, zero_smul]
  have hle_ker : LinearMap.range A.adjugate.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hmul0]
    simp
  have hker_dim : Module.finrank K (LinearMap.ker A.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [A.finrank_range_mulVecLin, hr, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hle1 : A.adjugate.rank ≤ 1 := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hle_ker).trans_eq hker_dim
  have hpos : A.adjugate.rank ≠ 0 := fun h => hne (Matrix.rank_eq_zero_iff.mp h)
  omega

/-- Every nonzero matrix of rank `1` factors as an outer product `p * qᵀ`. -/
theorem exists_outer_of_rank_one {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hr : A.rank = 1) :
    ∃ (p : Fin m → K) (q : Fin n → K), A = Matrix.of fun i j => p i * q j := by
  have hfr : Module.finrank K A.mulVecLin.range = 1 := A.finrank_range_mulVecLin.trans hr
  let b := Module.finBasisOfFinrankEq K (LinearMap.range A.mulVecLin) hfr
  refine ⟨fun i => (b 0).val i,
    fun j => b.repr ⟨A.col j, ⟨Pi.single j 1, by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul]⟩⟩ 0,
    Matrix.ext fun i j => ?_⟩
  simp only [Matrix.of_apply]
  have hrep := b.sum_repr ⟨A.col j, ⟨Pi.single j 1, by
    ext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul]⟩⟩
  have hi := congrFun (congrArg Subtype.val hrep) i
  simp only [Fin.sum_univ_one, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply] at hi
  rw [mul_comm]
  exact hi.symm

/-- Trailing-factor extension of the equal-rank Markov lemma (`rank_list_prod_eq_of_adjacent`):
if `L` is nonempty with every entry and adjacent pair of rank `r`, and `(L.getLast * R).rank = r`,
then `(L.prod * R).rank = r`. -/
theorem rank_list_prod_mul_eq_of_adjacent {K : Type*} [Field K] {w r : ℕ}
    (L : List (Matrix (Fin w) (Fin w) K)) (hne : L ≠ []) (R : Matrix (Fin w) (Fin w) K)
    (hsingle : ∀ A ∈ L, A.rank = r)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < L.length), (L[j] * L[j + 1]).rank = r)
    (htail : (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) * R).rank =
      r) :
    (L.prod * R).rank = r := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlast_idx : L.length - 1 < L.length := Nat.sub_lt hpos Nat.one_pos
  set Xm := L[L.length - 1]'hlast_idx
  have hXm_rk : Xm.rank = r := hsingle Xm (List.getElem_mem hlast_idx)
  obtain ⟨hP_rk, _, hP_ker⟩ := rank_list_prod_eq_of_adjacent L hne hsingle hadj
  have hcalc : ∀ A : Matrix (Fin w) (Fin w) K,
      (A * R).rank + Module.finrank K
        (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range R.mulVecLin))) = R.rank := by
    intro A
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (A.mulVecLin.domRestrict (LinearMap.range R.mulVecLin))
    have hrange : LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range R.mulVecLin)) =
        LinearMap.range (A * R).mulVecLin := by
      ext v
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
        Matrix.mulVecLin_mul, LinearMap.comp_apply]
      exact ⟨fun ⟨_, ⟨u, hu⟩, hv⟩ => ⟨u, hu.symm ▸ hv⟩,
        fun ⟨u, hu⟩ => ⟨R.mulVecLin u, ⟨u, rfl⟩, hu⟩⟩
    rw [← (A * R).finrank_range_mulVecLin, ← R.finrank_range_mulVecLin, ← hrange]
    exact hrn
  have hkd : LinearMap.ker (L.prod.mulVecLin.domRestrict (LinearMap.range R.mulVecLin)) =
      LinearMap.ker (Xm.mulVecLin.domRestrict (LinearMap.range R.mulVecLin)) := by
    ext ⟨v, _⟩
    change v ∈ LinearMap.ker L.prod.mulVecLin ↔ v ∈ LinearMap.ker Xm.mulVecLin
    rw [hP_ker]
  have h1 := hcalc L.prod
  have h2 := hcalc Xm
  rw [hkd] at h1
  omega

/-! ### §2. Block Matrix Slices and Sequential Basis Normalization (Lemma 5(1)) -/

/-- The `w × w` block-identity matrix `diag(I_r, 0_{w - r})`. -/
@[expose] def diagBlock {R : Type*} [Zero R] [One R] (w r : ℕ) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j => if i = j ∧ i.val < r then 1 else 0

/-- Top-left `r × r` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def topLeftBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt hrw⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrw⟩

/-- Top-right `r × (w - r)` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def topRightBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin r) (Fin (w - r)) R :=
  Matrix.of fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt hrw⟩ ⟨r + j.val, by omega⟩

/-- Bottom-left `(w - r) × r` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def botLeftBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin (w - r)) (Fin r) R :=
  Matrix.of fun i j => A ⟨r + i.val, by omega⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrw⟩

/-- Bottom-right `(w - r) × (w - r)` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def botRightBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin (w - r)) (Fin (w - r)) R :=
  Matrix.of fun i j => A ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩

/-- Vertical block matrix stacking `U : r × k` over `L : (w - r) × k` into `w × k`. -/
@[expose] def colBlock {R : Type*} {w r k : ℕ} (U : Matrix (Fin r) (Fin k) R)
    (L : Matrix (Fin (w - r)) (Fin k) R) : Matrix (Fin w) (Fin k) R :=
  Matrix.of fun i j =>
    if hi : i.val < r then U ⟨i.val, hi⟩ j else L ⟨i.val - r, by omega⟩ j

/-- Horizontal block matrix placing `L : k × r` beside `R' : k × (w - r)` into `k × w`. -/
@[expose] def rowBlock {R : Type*} {w r k : ℕ} (L : Matrix (Fin k) (Fin r) R)
    (R' : Matrix (Fin k) (Fin (w - r)) R) : Matrix (Fin k) (Fin w) R :=
  Matrix.of fun i j =>
    if hj : j.val < r then L i ⟨j.val, hj⟩ else R' i ⟨j.val - r, by omega⟩

private theorem topLeftBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    topLeftBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 1 := by
  ext a b
  simp [topLeftBlock, diagBlock, Matrix.one_apply, Fin.ext_iff]

private theorem topRightBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    topRightBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 0 := by
  ext a b
  simp only [topRightBlock, diagBlock, Matrix.of_apply, Matrix.zero_apply, Fin.mk.injEq]
  exact ite_eq_right fun h => by have := a.isLt; omega

private theorem botLeftBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    botLeftBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 0 := by
  ext a b
  simp only [botLeftBlock, diagBlock, Matrix.of_apply, Matrix.zero_apply, Fin.mk.injEq]
  exact ite_eq_right fun h => by have := b.isLt; omega

private theorem botRightBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    botRightBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 0 := by
  ext a b
  simp only [botRightBlock, diagBlock, Matrix.of_apply, Matrix.zero_apply, Fin.mk.injEq]
  exact ite_eq_right fun h => by omega

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {w r : ℕ} (hrw : r ≤ w)
    (f : Fin w → M) :
    ∑ i : Fin w, f i =
      ∑ t : Fin r, f ⟨t.val, lt_of_lt_of_le t.isLt hrw⟩ +
        ∑ t : Fin (w - r), f ⟨r + t.val, by omega⟩ := by
  let e : Fin r ⊕ Fin (w - r) ≃ Fin w :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hrw))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg f (Fin.ext (by simp [e])))
    (Finset.sum_congr rfl fun t _ => congrArg f (Fin.ext (by simp [e])))

private theorem rowBlock_mul_colBlock {R : Type*} [Semiring R] {w r k₁ k₂ : ℕ} (hrw : r ≤ w)
    (A : Matrix (Fin k₁) (Fin r) R) (B : Matrix (Fin k₁) (Fin (w - r)) R)
    (C : Matrix (Fin r) (Fin k₂) R) (D : Matrix (Fin (w - r)) (Fin k₂) R) :
    rowBlock A B * colBlock C D = A * C + B * D := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, rowBlock, colBlock, Matrix.of_apply]
  rw [sum_fin_split hrw]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  · refine Finset.sum_congr rfl fun t _ => by
      have hnot : ¬ (r + t.val) < r := by omega
      simp [hnot]

private theorem colBlock_mul_rowBlock_eq {R : Type*} [Semiring R] {w r : ℕ} (hrw : r ≤ w)
    {M : Matrix (Fin w) (Fin w) R} {U : Matrix (Fin r) (Fin r) R}
    {L : Matrix (Fin (w - r)) (Fin r) R} {P : Matrix (Fin r) (Fin r) R}
    {Q : Matrix (Fin r) (Fin (w - r)) R}
    (h11 : U * P = topLeftBlock hrw M) (h12 : U * Q = topRightBlock hrw M)
    (h21 : L * P = botLeftBlock hrw M) (h22 : L * Q = botRightBlock hrw M) :
    colBlock U L * rowBlock P Q = M := by
  ext i j
  simp only [Matrix.mul_apply, colBlock, rowBlock, Matrix.of_apply]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [dite_eq_left hi, dite_eq_left hj]
    exact congrFun (congrFun h11 ⟨i.val, hi⟩) ⟨j.val, hj⟩
  · simp only [dite_eq_left hi, dite_eq_right hj]
    have h := congrFun (congrFun h12 ⟨i.val, hi⟩) ⟨j.val - r, by omega⟩
    have hj' : (⟨r + (j.val - r), by omega⟩ : Fin w) = j :=
      Fin.ext (Nat.add_sub_cancel' (not_lt.mp hj))
    simpa only [Matrix.mul_apply, topRightBlock, Matrix.of_apply, hj', Fin.eta] using h
  · simp only [dite_eq_right hi, dite_eq_left hj]
    have h := congrFun (congrFun h21 ⟨i.val - r, by omega⟩) ⟨j.val, hj⟩
    have hi' : (⟨r + (i.val - r), by omega⟩ : Fin w) = i :=
      Fin.ext (Nat.add_sub_cancel' (not_lt.mp hi))
    simpa only [Matrix.mul_apply, botLeftBlock, Matrix.of_apply, hi', Fin.eta] using h
  · simp only [dite_eq_right hi, dite_eq_right hj]
    have h := congrFun (congrFun h22 ⟨i.val - r, by omega⟩) ⟨j.val - r, by omega⟩
    have hi' : (⟨r + (i.val - r), by omega⟩ : Fin w) = i :=
      Fin.ext (Nat.add_sub_cancel' (not_lt.mp hi))
    have hj' : (⟨r + (j.val - r), by omega⟩ : Fin w) = j :=
      Fin.ext (Nat.add_sub_cancel' (not_lt.mp hj))
    simpa only [Matrix.mul_apply, botRightBlock, Matrix.of_apply, hi', hj'] using h

private theorem exists_rank_factorization {K : Type*} [Field K] {w r : ℕ}
    (A : Matrix (Fin w) (Fin w) K) (hr : A.rank = r) :
    ∃ (U : Matrix (Fin w) (Fin r) K) (V : Matrix (Fin r) (Fin w) K),
      U * V = A ∧ U.rank = r ∧ V.rank = r := by
  subst hr
  obtain ⟨U, V, hA⟩ := A.exists_eq_mul_rank
  have hrl := (congrArg Matrix.rank hA).trans_le (Matrix.rank_mul_le_left U V)
  have hrr := (congrArg Matrix.rank hA).trans_le (Matrix.rank_mul_le_right U V)
  exact ⟨U, V, hA.symm, le_antisymm (Matrix.rank_le_width U) hrl,
    le_antisymm (Matrix.rank_le_height V) hrr⟩

private theorem exists_right_inv_of_rank_eq {K : Type*} [Field K] {w r : ℕ}
    (V : Matrix (Fin r) (Fin w) K) (hr : V.rank = r) :
    ∃ U : Matrix (Fin w) (Fin r) K, V * U = 1 :=
  Matrix.exists_mul_eq_one_of_rank_eq_card (hr.trans (Fintype.card_fin r).symm)

private theorem exists_left_inv_of_rank_eq {K : Type*} [Field K] {w r : ℕ}
    (U : Matrix (Fin w) (Fin r) K) (hr : U.rank = r) :
    ∃ V : Matrix (Fin r) (Fin w) K, V * U = 1 := by
  obtain ⟨W, hW⟩ := exists_right_inv_of_rank_eq Uᵀ (by rwa [Matrix.rank_transpose])
  exact ⟨Wᵀ, by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one] using congrArg Matrix.transpose hW⟩

private theorem exists_unit_of_left_inv {K : Type*} [Field K] {w r : ℕ} (hrw : r ≤ w)
    (U : Matrix (Fin w) (Fin r) K) (V : Matrix (Fin r) (Fin w) K) (hVU : V * U = 1) :
    ∃ P : (Matrix (Fin w) (Fin w) K)ˣ,
      P.val * colBlock (1 : Matrix (Fin r) (Fin r) K) 0 = U ∧
      V * P.val = rowBlock (1 : Matrix (Fin r) (Fin r) K) 0 := by
  have hVrk : V.rank = r := by
    refine le_antisymm (Matrix.rank_le_height V) ?_
    calc
      r = (1 : Matrix (Fin r) (Fin r) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (V * U).rank := by rw [hVU]
      _ ≤ V.rank := Matrix.rank_mul_le_left V U
  have hker_dim : Module.finrank K (LinearMap.ker V.mulVecLin) = w - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
    rw [V.finrank_range_mulVecLin, hVrk, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker V.mulVecLin) hker_dim
  let Q : Matrix (Fin w) (Fin (w - r)) K := Matrix.of fun i k => (b k).val i
  let Pmat : Matrix (Fin w) (Fin w) K := rowBlock U Q
  have hVP : V * Pmat = rowBlock (1 : Matrix (Fin r) (Fin r) K) 0 := by
    ext i j
    simp only [Matrix.mul_apply, Pmat, rowBlock, Matrix.of_apply]
    by_cases hj : j.val < r
    · simp only [dite_eq_left hj]
      exact congrFun (congrFun hVU i) ⟨j.val, hj⟩
    · simp only [dite_eq_right hj, Q, Matrix.of_apply, Matrix.zero_apply]
      exact congrFun (b ⟨j.val - r, by omega⟩).property i
  have hPU : Pmat * colBlock (1 : Matrix (Fin r) (Fin r) K) 0 = U := by
    rw [show Pmat = rowBlock U Q from rfl, rowBlock_mul_colBlock hrw, Matrix.mul_one,
      Matrix.mul_zero, add_zero]
  have hPinj : Function.Injective Pmat.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hVx : (V * Pmat).mulVec x = 0 := by
      rw [← Matrix.mulVec_mulVec]
      change V.mulVec (Pmat.mulVecLin x) = 0
      rw [hx, Matrix.mulVec_zero]
    have hx1 : ∀ k : Fin r, x ⟨k.val, lt_of_lt_of_le k.isLt hrw⟩ = 0 := fun k => by
      have hk := congrFun hVx k
      rw [hVP] at hk
      simp only [Matrix.mulVec, dotProduct, rowBlock, Matrix.of_apply, Matrix.zero_apply,
        Pi.zero_apply] at hk
      rw [sum_fin_split hrw] at hk
      have hzero_r : ∑ t : Fin (w - r), (if hj : r + t.val < r then
          (1 : Matrix (Fin r) (Fin r) K) k ⟨r + t.val, hj⟩ else 0) * x ⟨r + t.val, by omega⟩ =
          0 := Finset.sum_eq_zero fun t _ => by
        have hnot : ¬ r + t.val < r := by omega
        simp [hnot]
      rw [hzero_r, add_zero, Finset.sum_eq_single k] at hk
      · simpa only [dite_eq_left k.isLt, Matrix.one_apply_eq, one_mul] using hk
      · intro j _ hjk
        simp [j.isLt, Matrix.one_apply_ne hjk.symm]
      · intro habs
        exact absurd (Finset.mem_univ k) habs
    have hsum : (∑ k : Fin (w - r), x ⟨r + k.val, by omega⟩ • b k).val = 0 := by
      ext i
      have hi := congrFun hx i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pmat, rowBlock, Q,
        Matrix.of_apply, Pi.zero_apply] at hi
      rw [sum_fin_split hrw] at hi
      have hleft : ∑ t : Fin r, (if ht : t.val < r then U i ⟨t.val, ht⟩ else
          (b ⟨t.val - r, by omega⟩).val i) * x ⟨t.val, lt_of_lt_of_le t.isLt hrw⟩ = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hx1 t, mul_zero]
      rw [hleft, zero_add] at hi
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      refine Finset.sum_congr rfl fun t _ => by
        have hnot : ¬ (r + t.val) < r := by omega
        simp [hnot, mul_comm]
    have hx2 : ∀ k : Fin (w - r), x ⟨r + k.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent _ (Subtype.ext hsum)
    ext i
    by_cases hi : i.val < r
    · exact hx1 ⟨i.val, hi⟩
    · have h := hx2 ⟨i.val - r, by omega⟩
      have hi' : (⟨r + (i.val - r), by omega⟩ : Fin w) = i :=
        Fin.ext (Nat.add_sub_cancel' (not_lt.mp hi))
      rwa [hi'] at h
  have hPrk : Pmat.rank = w := by
    have hker : LinearMap.ker Pmat.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hPinj
    have hrn := LinearMap.finrank_range_add_finrank_ker Pmat.mulVecLin
    rw [Pmat.finrank_range_mulVecLin, hker, finrank_bot, add_zero, Module.finrank_pi,
      Fintype.card_fin] at hrn
    exact hrn
  obtain ⟨P, hP⟩ := (isUnit_iff_rank_eq Pmat).mpr hPrk
  exact ⟨P, hP.symm ▸ hPU, hP.symm ▸ hVP⟩


private theorem exists_coupled_rank_factorization {K : Type*} [Field K] {w r : ℕ} :
    ∀ (k : ℕ) (B : Fin (k + 1) → Matrix (Fin w) (Fin w) K),
      (∀ j, (B j).rank = r) → (∀ j : Fin k, (B j.castSucc * B j.succ).rank = r) →
      ∃ (U : Fin (k + 1) → Matrix (Fin w) (Fin r) K)
        (V : Fin (k + 1) → Matrix (Fin r) (Fin w) K),
        (∀ j, U j * V j = B j) ∧ (∀ j, (U j).rank = r) ∧ (∀ j, (V j).rank = r) ∧
        (∀ j : Fin k, V j.castSucc * U j.succ = 1)
  | 0, B, hsingle, _ => by
    obtain ⟨U₀, V₀, hUV, hUr, hVr⟩ := exists_rank_factorization (B 0) (hsingle 0)
    exact ⟨fun _ => U₀, fun _ => V₀, fun j => by fin_cases j; exact hUV,
      fun _ => hUr, fun _ => hVr, fun j => j.elim0⟩
  | k + 1, B, hsingle, hadj => by
    obtain ⟨U', V', hUV', hUr', hVr', hcouple'⟩ :=
      exists_coupled_rank_factorization k (fun j => B j.castSucc)
        (fun j => hsingle j.castSucc)
        (fun j => hadj j.castSucc)
    obtain ⟨U_last, V_last, hUV_l, _, _⟩ :=
      exists_rank_factorization (B (Fin.last (k + 1))) (hsingle _)
    let Cmat : Matrix (Fin r) (Fin r) K := V' (Fin.last k) * U_last
    have hCrk : Cmat.rank = r := by
      refine le_antisymm (Matrix.rank_le_height Cmat) ?_
      have hlast := hadj (Fin.last k)
      have hfac : B (Fin.last k).castSucc * B (Fin.last k).succ =
          U' (Fin.last k) * Cmat * V_last := by
        rw [← hUV' (Fin.last k), show (Fin.last k).succ = Fin.last (k + 1) from rfl, ← hUV_l]
        simp only [Cmat, Matrix.mul_assoc]
      rw [hfac] at hlast
      have h1 := (Matrix.rank_mul_le_left (U' (Fin.last k) * Cmat) V_last).trans
        (Matrix.rank_mul_le_right (U' (Fin.last k)) Cmat)
      omega
    obtain ⟨C, hC⟩ := (isUnit_iff_rank_eq Cmat).mpr hCrk
    let Un : Matrix (Fin w) (Fin r) K := U_last * (C⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ).val
    let Vn : Matrix (Fin r) (Fin w) K := C.val * V_last
    have hUVn : Un * Vn = B (Fin.last (k + 1)) := by
      dsimp only [Un, Vn]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C⁻¹).val, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul, hUV_l]
    have hCn : V' (Fin.last k) * Un = 1 := by
      dsimp only [Un]
      rw [← Matrix.mul_assoc, show V' (Fin.last k) * U_last = C.val from hC.symm,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hUn_rk : Un.rank = r := by
      have h1 := Matrix.rank_mul_le_left Un Vn
      rw [hUVn, hsingle (Fin.last (k + 1))] at h1
      exact le_antisymm (Matrix.rank_le_width Un) h1
    have hVn_rk : Vn.rank = r := by
      have h1 := Matrix.rank_mul_le_right Un Vn
      rw [hUVn, hsingle (Fin.last (k + 1))] at h1
      exact le_antisymm (Matrix.rank_le_height Vn) h1
    refine ⟨Fin.snoc U' Un, Fin.snoc V' Vn, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact hUVn
      · simp only [Fin.snoc_castSucc]
        exact hUV' i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact hUn_rk
      · simp only [Fin.snoc_castSucc]
        exact hUr' i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact hVn_rk
      · simp only [Fin.snoc_castSucc]
        exact hVr' i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_castSucc, show (Fin.last k).succ = Fin.last (k + 1) from rfl,
          Fin.snoc_last]
        exact hCn
      · rw [Fin.succ_castSucc i, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hcouple' i

/-- **Lemma 5(1) (Sequential block basis normalization):** Given `B₀, …, B_{s-1} ∈ K^{w × w}` over
any field `K` and `r ≤ w` such that every `B_j` and the product `B₀ ⋯ B_{s-1}` have rank `r`,
there exist invertible matrices `P₀, …, P_s ∈ GL_w(K)` with `P_j⁻¹ B_j P_{j+1} = diagBlock w r`. -/
theorem exists_sequential_block_normalization {K : Type*} [Field K] {w r s : ℕ} (hrw : r ≤ w)
    (B : Fin s → Matrix (Fin w) (Fin w) K) (hsingle : ∀ j, (B j).rank = r)
    (hprod : (List.ofFn B).prod.rank = r) :
    ∃ P : Fin (s + 1) → (Matrix (Fin w) (Fin w) K)ˣ,
      ∀ j : Fin s, (P j.castSucc)⁻¹.val * B j * (P j.succ).val = diagBlock w r := by
  cases s with
  | zero => exact ⟨fun _ => 1, fun j => j.elim0⟩
  | succ k =>
    have hch := (rank_list_prod_eq_iff_isChain (List.ofFn B)
      (List.ofFn_succ (f := B) ▸ List.cons_ne_nil _ _)
      fun _ hA => Exists.elim (List.mem_ofFn.mp hA) fun i hi => hi ▸ hsingle i).mp hprod
    have hadj : ∀ j : Fin k, (B j.castSucc * B j.succ).rank = r := fun j => by
      have h := List.isChain_iff_getElem.mp hch j.val
        (List.length_ofFn.symm ▸ Nat.succ_lt_succ j.isLt)
      rwa [List.getElem_ofFn, List.getElem_ofFn] at h
    obtain ⟨U, V, hUV, hUr, hVr, hcouple⟩ := exists_coupled_rank_factorization k B hsingle hadj
    obtain ⟨V₀, hV₀⟩ := exists_left_inv_of_rank_eq (U 0) (hUr 0)
    obtain ⟨U_end, hU_end⟩ := exists_right_inv_of_rank_eq (V (Fin.last k)) (hVr (Fin.last k))
    let Icol : Matrix (Fin w) (Fin r) K := colBlock (1 : Matrix (Fin r) (Fin r) K) 0
    let Irow : Matrix (Fin r) (Fin w) K := rowBlock (1 : Matrix (Fin r) (Fin r) K) 0
    have hexP : ∀ t : Fin (k + 2), ∃ Pt : (Matrix (Fin w) (Fin w) K)ˣ,
        (∀ h : t.val < k + 1, Pt.val * Icol = U ⟨t.val, h⟩) ∧
        (∀ h : 0 < t.val, V ⟨t.val - 1, by omega⟩ * Pt.val = Irow) := by
      intro t
      by_cases h0 : t.val = 0
      · obtain ⟨P₀, hPU, _⟩ := exists_unit_of_left_inv hrw (U 0) V₀ hV₀
        refine ⟨P₀, fun h => ?_, fun h => by omega⟩
        rwa [show (⟨t.val, h⟩ : Fin (k + 1)) = 0 from Fin.ext h0]
      · by_cases hlt : t.val < k + 1
        · let j : Fin k := ⟨t.val - 1, by omega⟩
          obtain ⟨Pt, hPU, hVP⟩ := exists_unit_of_left_inv hrw (U j.succ) (V j.castSucc) (hcouple j)
          refine ⟨Pt, fun h => ?_, fun h => ?_⟩
          · rw [show (⟨t.val, h⟩ : Fin (k + 1)) = j.succ from Fin.ext (by simp [j]; omega)]
            exact hPU
          · rw [show (⟨t.val - 1, by omega⟩ : Fin (k + 1)) = j.castSucc from Fin.ext rfl]
            exact hVP
        · obtain ⟨Pend, _, hVP⟩ := exists_unit_of_left_inv hrw U_end (V (Fin.last k)) hU_end
          refine ⟨Pend, fun h => absurd h hlt, fun h => ?_⟩
          rw [show (⟨t.val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp; omega)]
          exact hVP
    choose P hPU hVP using hexP
    refine ⟨P, fun j => ?_⟩
    have hleft : (P j.castSucc)⁻¹.val * U j = Icol := by
      have h1 := hPU j.castSucc j.isLt
      rw [show (⟨j.castSucc.val, j.isLt⟩ : Fin (k + 1)) = j from Fin.ext rfl] at h1
      rw [← h1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hright : V j * (P j.succ).val = Irow := by
      have h2 := hVP j.succ (Nat.succ_pos j.val)
      simpa only [Fin.val_succ, Nat.add_sub_cancel] using h2
    calc
      (P j.castSucc)⁻¹.val * B j * (P j.succ).val
          = ((P j.castSucc)⁻¹.val * U j) * (V j * (P j.succ).val) := by
              rw [← hUV j, Matrix.mul_assoc, Matrix.mul_assoc,
                ← Matrix.mul_assoc (P j.castSucc)⁻¹.val]
      _ = Icol * Irow := by rw [hleft, hright]
      _ = diagBlock w r := colBlock_mul_rowBlock_eq hrw
            (by rw [Matrix.one_mul, topLeftBlock_diagBlock])
            (by rw [Matrix.mul_zero, topRightBlock_diagBlock])
            (by rw [Matrix.zero_mul, botLeftBlock_diagBlock])
            (by rw [Matrix.zero_mul, botRightBlock_diagBlock])

/-! ### §3. Division-Free Schur-Complement Identity and Chain Telescoping (Lemma 5(2)) -/

/-- Any `k × k` minor of a matrix of rank `< k` has determinant zero. -/
private theorem det_submatrix_eq_zero_of_rank_lt {K : Type*} [Field K] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hlt : A.rank < k)
    (r : Fin k → Fin m) (c : Fin k → Fin n) :
    (A.submatrix r c).det = 0 := by
  by_contra hdet
  have hk : (A.submatrix r c).rank = k := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle : (A.submatrix r c).rank ≤ A.rank := Matrix.rank_submatrix_le A r c
  omega

/-- **Lemma 5(2a) (Polynomial Schur-complement vanishing):** If a polynomial matrix
`Bhat : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)` has `genericRank Bhat = r ≤ w` and
evaluates at `0` to `diagBlock w r`, then writing `1 + E, F, G, H` for its four blocks, we have
`det (1 + E) (0) = 1` and `(1 + E).det • H = G * (1 + E).adjugate * F` identically in
`MvPolynomial (Fin n) K`. -/
theorem schur_poly_identity {K : Type*} [Field K] {n w r : ℕ} (hrw : r ≤ w)
    (Bhat : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K))
    (hrk : genericRank Bhat = r)
    (heval0 : Bhat.map (MvPolynomial.eval 0) = diagBlock w r) :
    let E := topLeftBlock hrw Bhat - 1
    let F := topRightBlock hrw Bhat
    let G := botLeftBlock hrw Bhat
    let H := botRightBlock hrw Bhat
    E.map (MvPolynomial.eval 0) = 0 ∧ F.map (MvPolynomial.eval 0) = 0 ∧
    G.map (MvPolynomial.eval 0) = 0 ∧ H.map (MvPolynomial.eval 0) = 0 ∧
    MvPolynomial.eval 0 (1 + E).det = 1 ∧
    (1 + E).det • H = G * (1 + E).adjugate * F := by
  intro E F G H
  have h1E : 1 + E = topLeftBlock hrw Bhat := add_sub_cancel 1 _
  have h1E0 : (1 + E).map (MvPolynomial.eval 0) = 1 := by
    rw [h1E]
    exact (congrArg (topLeftBlock hrw) heval0).trans (topLeftBlock_diagBlock hrw)
  have hE0 : E.map (MvPolynomial.eval 0) = 0 := by
    have hmap : E.map (MvPolynomial.eval 0) =
        (topLeftBlock hrw Bhat).map (MvPolynomial.eval 0) - 1 := by
      ext i j
      simp only [E, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
      split_ifs <;> simp only [map_one, map_zero]
    rw [hmap, ← h1E, h1E0, sub_self]
  have hF0 : F.map (MvPolynomial.eval 0) = 0 :=
    (congrArg (topRightBlock hrw) heval0).trans (topRightBlock_diagBlock hrw)
  have hG0 : G.map (MvPolynomial.eval 0) = 0 :=
    (congrArg (botLeftBlock hrw) heval0).trans (botLeftBlock_diagBlock hrw)
  have hH0 : H.map (MvPolynomial.eval 0) = 0 :=
    (congrArg (botRightBlock hrw) heval0).trans (botRightBlock_diagBlock hrw)
  have hdet0 : MvPolynomial.eval 0 (1 + E).det = 1 := by
    rw [RingHom.map_det (MvPolynomial.eval (0 : Fin n → K)), show
      (MvPolynomial.eval (0 : Fin n → K)).mapMatrix (1 + E) = (1 + E).map (MvPolynomial.eval 0)
      from rfl, h1E0, Matrix.det_one]
  refine ⟨hE0, hF0, hG0, hH0, hdet0, Matrix.ext fun a b => ?_⟩
  let ι := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K))
  apply hinj
  let rowIdx : Fin r ⊕ Fin 1 → Fin w
    | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt hrw⟩
    | Sum.inr _ => ⟨r + a.val, by omega⟩
  let colIdx : Fin r ⊕ Fin 1 → Fin w
    | Sum.inl j => ⟨j.val, lt_of_lt_of_le j.isLt hrw⟩
    | Sum.inr _ => ⟨r + b.val, by omega⟩
  let S : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (FractionRing (MvPolynomial (Fin n) K)) :=
    (Bhat.map ι).submatrix rowIdx colIdx
  have hSdet : S.det = 0 := by
    have hz : (S.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det = 0 :=
      det_submatrix_eq_zero_of_rank_lt (by change genericRank Bhat < r + 1; omega) _ _
    simpa only [Matrix.det_submatrix_equiv_self] using hz
  let A11 := (1 + E).map ι
  let B12 : Matrix (Fin r) (Fin 1) (FractionRing (MvPolynomial (Fin n) K)) :=
    Matrix.of fun i _ => ι (F i b)
  let C21 : Matrix (Fin 1) (Fin r) (FractionRing (MvPolynomial (Fin n) K)) :=
    Matrix.of fun _ j => ι (G a j)
  let D22 : Matrix (Fin 1) (Fin 1) (FractionRing (MvPolynomial (Fin n) K)) :=
    Matrix.of fun _ _ => ι (H a b)
  have hSblk : S = Matrix.fromBlocks A11 B12 C21 D22 := by
    ext i j
    cases i <;> cases j <;>
      simp [S, A11, B12, C21, D22, h1E, topLeftBlock, F, topRightBlock, G, botLeftBlock,
        H, botRightBlock, rowIdx, colIdx]
  have hdne : A11.det ≠ 0 := by
    rw [show A11.det = ι (1 + E).det from (ι.map_det _).symm]
    intro hz
    have hpoly : (1 + E).det = 0 := hinj (hz.trans (map_zero ι).symm)
    exact one_ne_zero (by rw [← hdet0, hpoly, map_zero])
  let _ : Invertible A11 := ((Matrix.isUnit_iff_isUnit_det A11).mpr
    (isUnit_iff_ne_zero.mpr hdne)).invertible
  have hschur := Matrix.det_fromBlocks₁₁ A11 B12 C21 D22
  rw [← hSblk, hSdet] at hschur
  have hschur0 : (D22 - C21 * ⅟A11 * B12).det = 0 :=
    (mul_eq_zero.mp hschur.symm).resolve_left hdne
  rw [Matrix.det_fin_one] at hschur0
  have hinv_eq : A11.det • (⅟A11) = A11.adjugate := by
    have h1 : A11 * (A11.det • (⅟A11)) = A11 * A11.adjugate := by
      rw [Matrix.mul_smul, mul_invOf_self, Matrix.mul_adjugate]
    simpa only [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul] using
      congrArg (fun X => ⅟A11 * X) h1
  have h00 : A11.det * D22 0 0 = (C21 * A11.adjugate * B12) 0 0 := by
    have hsub : D22 0 0 = (C21 * ⅟A11 * B12) 0 0 := sub_eq_zero.mp hschur0
    calc
      A11.det * D22 0 0 = (A11.det • (C21 * ⅟A11 * B12)) 0 0 := by rw [hsub]; rfl
      _ = (C21 * (A11.det • ⅟A11) * B12) 0 0 := by rw [← Matrix.smul_mul, Matrix.mul_smul]
      _ = (C21 * A11.adjugate * B12) 0 0 := by rw [hinv_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [← show A11.det = ι (1 + E).det from (ι.map_det (1 + E)).symm]
  change A11.det * D22 0 0 = ι ((G * (1 + E).adjugate * F) a b)
  rw [h00, show A11.adjugate = (1 + E).adjugate.map ι from (ι.map_adjugate (1 + E)).symm]
  simp only [Matrix.mul_apply, C21, B12, Matrix.of_apply, Matrix.map_apply, map_sum, map_mul,
    Finset.sum_mul]

/-- Abstract telescoping identity `∏ (U_j * V_j) = U_0 * (∏ (V_j * U_{j+1})) * V_k`. -/
private theorem prod_mul_telescope {R : Type*} [Semiring R] {w r : ℕ} :
    ∀ (k : ℕ) (U : Fin (k + 1) → Matrix (Fin w) (Fin r) R)
      (V : Fin (k + 1) → Matrix (Fin r) (Fin w) R),
      (List.ofFn fun j : Fin (k + 1) => U j * V j).prod =
        U 0 * (List.ofFn fun j : Fin k => V j.castSucc * U j.succ).prod * V (Fin.last k)
  | 0, U, V => by
    simp [List.ofFn_succ, Matrix.mul_one]
  | k + 1, U, V => by
    rw [List.ofFn_succ, List.prod_cons,
      prod_mul_telescope k (fun j => U j.succ) (fun j => V j.succ),
      List.ofFn_succ, List.prod_cons]
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hstep : (fun j : Fin k => V j.succ.castSucc * U j.succ.succ) =
        (fun j : Fin k => V j.castSucc.succ * U j.succ.succ) :=
      funext fun j => by rw [Fin.succ_castSucc]
    rw [h0, hlast, hstep]
    simp only [Matrix.mul_assoc]

/-- **Lemma 5(2b) (Ring-generic Schur chain telescoping):** Over any commutative ring `R`, any
nonempty sequence `Bhat : Fin (k + 1) → Matrix (Fin w) (Fin w) R` whose blocks
`(1 + E_j, F_j, G_j, H_j)` satisfy `A_j * (1 + E_j) = G_j` and `A_j * F_j = H_j` telescopes into
`U₀ * (∏_{j=0}^{k-1} (1 + E_j + F_j * A_{j+1})) * V_k`. -/
theorem schur_chain_prod {R : Type*} [CommRing R] {w r k : ℕ} (hrw : r ≤ w)
    (Bhat : Fin (k + 1) → Matrix (Fin w) (Fin w) R)
    (A : Fin (k + 1) → Matrix (Fin (w - r)) (Fin r) R)
    (hG : ∀ j, A j * topLeftBlock hrw (Bhat j) = botLeftBlock hrw (Bhat j))
    (hH : ∀ j, A j * topRightBlock hrw (Bhat j) = botRightBlock hrw (Bhat j)) :
    (List.ofFn Bhat).prod =
      colBlock (1 : Matrix (Fin r) (Fin r) R) (A 0) *
        (List.ofFn fun j : Fin k =>
          topLeftBlock hrw (Bhat j.castSucc) +
            topRightBlock hrw (Bhat j.castSucc) * A j.succ).prod *
        rowBlock (topLeftBlock hrw (Bhat (Fin.last k)))
          (topRightBlock hrw (Bhat (Fin.last k))) := by
  let U : Fin (k + 1) → Matrix (Fin w) (Fin r) R := fun j => colBlock 1 (A j)
  let V : Fin (k + 1) → Matrix (Fin r) (Fin w) R := fun j =>
    rowBlock (topLeftBlock hrw (Bhat j)) (topRightBlock hrw (Bhat j))
  have hfac : ∀ j, U j * V j = Bhat j := fun j =>
    colBlock_mul_rowBlock_eq hrw (Matrix.one_mul _) (Matrix.one_mul _) (hG j) (hH j)
  have hmid : (fun j : Fin k => V j.castSucc * U j.succ) =
      fun j : Fin k =>
        topLeftBlock hrw (Bhat j.castSucc) + topRightBlock hrw (Bhat j.castSucc) * A j.succ :=
    funext fun j => by
      dsimp only [U, V]
      rw [rowBlock_mul_colBlock hrw, Matrix.mul_one]
  conv_lhs => rw [show Bhat = fun j => U j * V j from funext fun j => (hfac j).symm]
  rw [prod_mul_telescope k U V, hmid]

/-! ### §4. Greedy Rank-`r` Interval Decomposition -/

/-- A single minimal rank-`r` block `[start, stop]` inside an interval: the strict prefix
`[start, stop)` has generic rank `≥ r + 1` (whenever nonempty), while `[start, stop]` has exact
generic rank `r`. -/
structure GreedyBlock where
  /-- Inclusive left layer index of the block. -/
  start : ℕ
  /-- Inclusive right (final) layer index `q_j` achieving rank `r`. -/
  stop : ℕ
  /-- Ordering `start ≤ stop`. -/
  start_le_stop : start ≤ stop

/-- **Greedy rank-`r` interval decomposition:** Given any half-open interval product function
`prod : ℕ → ℕ → Matrix (Fin w) (Fin w) (MvPolynomial σ F)` satisfying `prod a a = 1` and
`prod a b * prod b c = prod a c` for `a ≤ b ≤ c`, and an interval `[a, b)` with
`genericRank (prod a b) = r` and `r < w`, decomposes `[a, b)` into a nonempty list of contiguous
`GreedyBlock`s `B₀, …, B_{s-1}` with `genericRank (prod B_j.start (B_j.stop + 1)) = r`, strict
prefixes `r + 1 ≤ genericRank (prod B_j.start B_j.stop)`, and trailing remainder
`r + 1 ≤ genericRank (prod tailStart b)`. -/
theorem exists_greedy_rank_decomp {σ F : Type*} [Field F] {w r : ℕ} (hrw : r < w)
    (prod : ℕ → ℕ → Matrix (Fin w) (Fin w) (MvPolynomial σ F))
    (hempty : ∀ a, prod a a = 1)
    (hmul : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → prod a b * prod b c = prod a c)
    {a b : ℕ} (hab : a ≤ b) (hrk : genericRank (prod a b) = r) :
    ∃ (blocks : List GreedyBlock) (tailStart : ℕ),
      blocks ≠ [] ∧
      (∀ (h : 0 < blocks.length), blocks[0].start = a) ∧
      (∀ (j : ℕ) (hj : j + 1 < blocks.length), blocks[j].stop + 1 = blocks[j + 1].start) ∧
      (∀ (h : 0 < blocks.length),
        (blocks[blocks.length - 1]'(Nat.sub_lt h Nat.one_pos)).stop + 1 = tailStart) ∧
      tailStart ≤ b ∧
      (∀ blk ∈ blocks, a ≤ blk.start ∧ blk.stop < b ∧
        genericRank (prod blk.start (blk.stop + 1)) = r ∧
        r + 1 ≤ genericRank (prod blk.start blk.stop)) ∧
      r + 1 ≤ genericRank (prod tailStart b) := by
  classical
  have hmono_r : ∀ {x y z : ℕ}, x ≤ y → y ≤ z →
      genericRank (prod x z) ≤ genericRank (prod x y) := fun hxy hyz =>
    hmul hxy hyz ▸ genericRank_le_of_mul_left _ _
  have hmono_l : ∀ {x y z : ℕ}, x ≤ y → y ≤ z →
      genericRank (prod x z) ≤ genericRank (prod y z) := fun hxy hyz =>
    hmul hxy hyz ▸ genericRank_le_of_mul_right _ _
  have hone_rk : ∀ x, genericRank (prod x x) = w := fun x => by
    rw [hempty x, genericRank_one]
  have haux : ∀ d a', b - a' = d → a' ≤ b → genericRank (prod a' b) = r →
      ∃ (blocks : List GreedyBlock) (tailStart : ℕ),
        blocks ≠ [] ∧
        (∀ (h : 0 < blocks.length), blocks[0].start = a') ∧
        (∀ (j : ℕ) (hj : j + 1 < blocks.length), blocks[j].stop + 1 = blocks[j + 1].start) ∧
        (∀ (h : 0 < blocks.length),
          (blocks[blocks.length - 1]'(Nat.sub_lt h Nat.one_pos)).stop + 1 = tailStart) ∧
        tailStart ≤ b ∧
        (∀ blk ∈ blocks, a' ≤ blk.start ∧ blk.stop < b ∧
          genericRank (prod blk.start (blk.stop + 1)) = r ∧
          r + 1 ≤ genericRank (prod blk.start blk.stop)) ∧
        r + 1 ≤ genericRank (prod tailStart b) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a' hd ha'b hrka'
      obtain ⟨q, ha'q, hq_lt, hq_gt, hq1_le⟩ := Nat.exists_not_and_succ
        (P := fun k => genericRank (prod a' k) ≤ r) ha'b
        (fun h => by rw [hone_rk a'] at h; omega)
        hrka'.le
      have hblk_rk : genericRank (prod a' (q + 1)) = r :=
        le_antisymm hq1_le (hrka' ▸ hmono_r (by omega) (by omega))
      have hpref_rk : r + 1 ≤ genericRank (prod a' q) := by omega
      let blk₀ : GreedyBlock := ⟨a', q, ha'q⟩
      have hrem_ge : r ≤ genericRank (prod (q + 1) b) := by
        rw [← hrka']
        exact hmono_l (by omega) (by omega)
      by_cases hrem : genericRank (prod (q + 1) b) = r
      · obtain ⟨rest, tail, hne, hhead, hchain, hlast, htb, hmem, htail_rk⟩ :=
          ih (b - (q + 1)) (by omega) (q + 1) rfl (by omega) hrem
        refine ⟨blk₀ :: rest, tail, List.cons_ne_nil _ _, fun _ => rfl, ?_, ?_, htb, ?_, htail_rk⟩
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact (hhead (List.length_pos_of_ne_nil hne)).symm
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hchain j' (by simp only [List.length_cons] at hj; omega)
        · intro _
          have hrpos : 0 < rest.length := List.length_pos_of_ne_nil hne
          have heq : (blk₀ :: rest)[(blk₀ :: rest).length - 1]'(by simp) =
              rest[rest.length - 1]'(Nat.sub_lt hrpos Nat.one_pos) := by
            cases rest with
            | nil => exact absurd rfl hne
            | cons x xs => simp
          rw [heq]
          exact hlast hrpos
        · intro blk hblk
          rcases List.mem_cons.mp hblk with rfl | hrest
          · exact ⟨le_rfl, hq_lt, hblk_rk, hpref_rk⟩
          · obtain ⟨hs, hst, h1, h2⟩ := hmem blk hrest
            exact ⟨by omega, hst, h1, h2⟩
      · refine ⟨[blk₀], q + 1, List.cons_ne_nil _ _, fun _ => rfl,
          fun j hj => by simp at hj, fun _ => rfl, by omega, ?_, by omega⟩
        intro blk hblk
        rw [List.mem_singleton.mp hblk]
        exact ⟨le_rfl, hq_lt, hblk_rk, hpref_rk⟩
  exact haux (b - a) a rfl hab hrk

end Cslib.Circuits.Arithmetic.SumROABPPit
