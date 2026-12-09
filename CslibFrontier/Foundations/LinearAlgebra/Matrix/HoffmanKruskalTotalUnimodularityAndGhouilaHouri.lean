/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Total Unimodularity, Ghouila-Houri, Camion, and the Hoffman–Kruskal Theorem

Zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`) theory of
totally unimodular integer matrices and integral rational polyhedra, with zero `noncomputable`
public declarations (including computable `Decidable` instances); all 7 theorems depend only on
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

* Computable ordered-minor `Decidable` synthesis for `IsTotallyUnimodular`, equivalence with
  strictly monotone `Fin k ↪o` minors and Mathlib's `Matrix.IsTotallyUnimodular`, full closure
  algebra, and involutive Gaussian/Schur pivot invariance (`tuPivot`).
* A. Ghouila-Houri's (1962) row and column equitable `{±1}`-bicoloring characterizations (`iff`),
  R. E. Gomory and P. Camion's (1965) minimal non-totally-unimodular obstruction (`det = ±2`,
  `±1` adjugate cofactors, even row and column sums, total entry sum `≡ 2 (mod 4)`), and
  P. Camion's (1965) `4`-divisibility Eulerian submatrix characterization (`iff`).
* A. J. Hoffman and J. B. Kruskal's (1956) and A. F. Veinott and G. B. Dantzig's (1968) integral
  polyhedron characterizations (`iff`) over `ℚ` for both standard `{x ≥ 0 | A x ≤ b}` and
  two-sided box `{x | l ≤ x ≤ u ∧ c ≤ A x ≤ d}` systems, together with rational-to-integral box
  feasibility.
* Canonical families and sharpness witnesses: H. Poincaré's (1900) directed graph incidence
  matrices, undirected graph incidence total unimodularity `↔ SimpleGraph.IsBipartite`,
  consecutive-ones interval matrices, and the `C_3` (`det = 2`) fractional extreme-point witness
  `(1/2, 1/2, 1/2)`.

## Relationship to Mathlib and repository modules

Mathlib provides `Matrix.IsTotallyUnimodular` over commutative rings together with elementary
transpose, submatrix, reindexing, empty-dimension, and unit-row append lemmas in
`Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular`; we reuse those lemmas privately and
bridge `IsTotallyUnimodular` to `Matrix.IsTotallyUnimodular` in
`isTotallyUnimodular_iff_ordered_and_mathlib`. This module adds computable `Decidable` instances,
Gaussian/Schur pivot invariance, Ghouila-Houri equitable signings, Gomory–Camion minimal non-TU
structure, Camion's Eulerian `4`-divisibility criterion, Hoffman–Kruskal and Veinott–Dantzig
polyhedral integrality over `ℚ`, and the canonical directed, bipartite (`iff`), and interval
families. It complements Fourier–Motzkin and Farkas duality over linearly ordered fields in
`CslibFrontier/Foundations/LinearAlgebra/Matrix/Farkas.lean`, rational basic solutions in
`CslibFrontier/Foundations/LinearAlgebra/Matrix/BasicSolution.lean`, and real vertex-extreme
equivalence in `CslibFrontier/Foundations/LinearAlgebra/Matrix/VertexExtremePoints.lean`.

## Main definitions

* `Cslib.Matrix.TotalUnimodularity.IsTriSign`: predicate `z = -1 ∨ z = 0 ∨ z = 1` on `ℤ`.
* `Cslib.Matrix.TotalUnimodularity.instDecidableIsTriSign`: computable `Decidable` instance for
  `IsTriSign`.
* `Cslib.Matrix.TotalUnimodularity.IsTotallyUnimodular`: injective square-minor total
  unimodularity on `Matrix (Fin m) (Fin n) ℤ`.
* `Cslib.Matrix.TotalUnimodularity.IsOrderedTotallyUnimodular`: ordered `Finset` minor formulation
  of total unimodularity.
* `Cslib.Matrix.TotalUnimodularity.instDecidableIsOrderedTotallyUnimodular`: computable
  `Decidable` instance for `IsOrderedTotallyUnimodular`.
* `Cslib.Matrix.TotalUnimodularity.instDecidableIsTotallyUnimodular`: computable `Decidable`
  instance for `IsTotallyUnimodular`.
* `Cslib.Matrix.TotalUnimodularity.appendColVec`,
  `Cslib.Matrix.TotalUnimodularity.appendRowVec`: appending a single column or row vector.
* `Cslib.Matrix.TotalUnimodularity.tuPivot`: Gaussian/Schur pivot on entry `(i₀, j₀)`.
* `Cslib.Matrix.TotalUnimodularity.inRatPolyhedron`,
  `Cslib.Matrix.TotalUnimodularity.IsPolyhedronExtremePt`: standard rational polyhedron
  `{x ∈ ℚ^n | 0 ≤ x ∧ A x ≤ b}` and its extreme points.
* `Cslib.Matrix.TotalUnimodularity.inRatBoxPolyhedron`,
  `Cslib.Matrix.TotalUnimodularity.IsBoxPolyhedronExtremePt`,
  `Cslib.Matrix.TotalUnimodularity.IsIntegralVec`: two-sided rational box polyhedron
  `{x ∈ ℚ^n | l ≤ x ≤ u ∧ c ≤ A x ≤ d}`, its extreme points, and integer-valued rational vectors.
* `Cslib.Matrix.TotalUnimodularity.digraphIncMatrix`,
  `Cslib.Matrix.TotalUnimodularity.undirEdgeList`,
  `Cslib.Matrix.TotalUnimodularity.undirIncMatrix`,
  `Cslib.Matrix.TotalUnimodularity.c3IncMatrix`: directed vertex-arc incidence matrix, canonical
  undirected edge list and incidence matrix, and `C_3` odd-cycle incidence matrix.

## Main results

* `Cslib.Matrix.TotalUnimodularity.isTotallyUnimodular_iff_ordered_and_mathlib`: equivalences
  between `IsTotallyUnimodular`, `IsOrderedTotallyUnimodular`, monotone `Fin k ↪o` minors, and
  `Matrix.IsTotallyUnimodular`, plus boundary properties.
* `Cslib.Matrix.TotalUnimodularity.isTotallyUnimodular_closure_and_pivot`: closure under
  transpose, arbitrary submatrices, permutations, `{-1, 0, 1}` row/column scaling, zero/unit and
  duplicate row/column appends, and involutive `±1` `tuPivot` invariance (`iff`).
* `Cslib.Matrix.TotalUnimodularity.ghouila_houri_equitable_signing_iff`: A. Ghouila-Houri's (1962)
  row and column equitable `{±1}`-bicoloring characterizations (`iff`).
* `Cslib.Matrix.TotalUnimodularity.gomory_camion_minimal_nonTU_structure`: R. E. Gomory and
  P. Camion's (1965) structural theorem for minimal non-totally-unimodular matrices.
* `Cslib.Matrix.TotalUnimodularity.camion_eulerian_submatrix_iff`: P. Camion's (1965) Eulerian
  submatrix `4`-divisibility characterization (`iff`).
* `Cslib.Matrix.TotalUnimodularity.hoffman_kruskal_integral_polyhedra_iff`: A. J. Hoffman and
  J. B. Kruskal's (1956) and A. F. Veinott and G. B. Dantzig's (1968) integral polyhedra theorem
  (`iff`) and rational-to-integral box existence over `ℚ`.
* `Cslib.Matrix.TotalUnimodularity.canonical_tu_families_poincare_bipartite_interval_and_c3`:
  Poincaré directed incidence TU, undirected incidence TU `↔ SimpleGraph.IsBipartite`,
  consecutive-ones TU, and the `C_3` fractional extreme-point witness.

## References

* H. Poincaré, *Second complément à l'Analysis Situs*, *Proc. London Math. Soc.* 32 (1900),
  277–308.
* A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, in *Linear
  Inequalities and Related Systems*, *Ann. of Math. Studies* 38, Princeton Univ. Press, 1956,
  pp. 223–246.
* A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*, *C. R. Acad. Sci.
  Paris* 254 (1962), 1192–1194.
* P. Camion, *Characterization of totally unimodular matrices*, *Proc. Amer. Math. Soc.* 16(5)
  (1965), 1068–1073.
* A. F. Veinott, Jr. and G. B. Dantzig, *Integral extreme points*, *SIAM Rev.* 10(3) (1968),
  371–372.
* [Schrijver1986], Chapter 19, Theorems 19.1–19.3.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.TotalUnimodularity

open scoped BigOperators

/-! ### 1. Total unimodularity, computable decidability, closure algebra, & Gaussian pivot -/

/-- Decidable predicate asserting that an integer lies in `{-1, 0, 1}`. -/
@[expose] def IsTriSign (z : ℤ) : Prop :=
  z = -1 ∨ z = 0 ∨ z = 1

/-- Computable `Decidable` instance for `IsTriSign`. -/
instance instDecidableIsTriSign (z : ℤ) : Decidable (IsTriSign z) :=
  inferInstanceAs (Decidable (z = -1 ∨ z = 0 ∨ z = 1))

/-- An integer matrix `A : Matrix (Fin m) (Fin n) ℤ` is totally unimodular if every square
submatrix on injective row and column selections has determinant in `{-1, 0, 1}`. -/
@[expose] def IsTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n),
    Function.Injective r → Function.Injective c → IsTriSign (A.submatrix r c).det

/-- Ordered-minor formulation of total unimodularity over equicardinal `Finset` pairs. -/
@[expose] def IsOrderedTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det

private theorem isTriSign_iff_abs_le_one (z : ℤ) : IsTriSign z ↔ |z| ≤ 1 := by
  unfold IsTriSign
  rw [abs_le]
  omega

private theorem isTriSign_iff_range_signType (z : ℤ) :
    IsTriSign z ↔ z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨SignType.neg, rfl⟩
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s <;> decide

private theorem isTriSign_mul {a b : ℤ} (ha : IsTriSign a) (hb : IsTriSign b) :
    IsTriSign (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem isTriSign_prod_fin :
    ∀ {k : ℕ} (f : Fin k → ℤ), (∀ a : Fin k, IsTriSign (f a)) →
      IsTriSign (∏ a : Fin k, f a)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero]
    exact Or.inr (Or.inr rfl)
  | _ + 1, f, hf => by
    rw [Fin.prod_univ_succ]
    exact isTriSign_mul (hf 0) (isTriSign_prod_fin (fun a => f a.succ) fun a => hf a.succ)

private theorem isTriSign_det_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e₁ e₂ : α ≃ β) (M : Matrix β β ℤ) :
    IsTriSign (M.submatrix e₁ e₂).det ↔ IsTriSign M.det := by
  rw [isTriSign_iff_abs_le_one, isTriSign_iff_abs_le_one, Matrix.abs_det_submatrix_equiv_equiv]

private theorem isTotallyUnimodular_iff_mathlib_priv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsTotallyUnimodular A ↔ _root_.Matrix.IsTotallyUnimodular A := by
  unfold IsTotallyUnimodular _root_.Matrix.IsTotallyUnimodular
  constructor
  · intro h k r c hr hc
    exact (isTriSign_iff_range_signType _).mp (h k r c hr hc)
  · intro h k r c hr hc
    exact (isTriSign_iff_range_signType _).mpr (h k r c hr hc)

/-- Equivalence of `IsTotallyUnimodular A`, `IsOrderedTotallyUnimodular A`, strictly monotone
`Fin k ↪o` minors (`k ≤ min m n`), and Mathlib's `_root_.Matrix.IsTotallyUnimodular A`, together
with entrywise `{-1, 0, 1}`, empty-dimension, and zero-matrix properties. -/
theorem isTotallyUnimodular_iff_ordered_and_mathlib {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔ IsOrderedTotallyUnimodular A) ∧
    (IsTotallyUnimodular A ↔
      ∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det) ∧
    (IsTotallyUnimodular A ↔ _root_.Matrix.IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A → ∀ i : Fin m, ∀ j : Fin n, IsTriSign (A i j)) ∧
    (m = 0 ∨ n = 0 → IsTotallyUnimodular A) ∧
    IsTotallyUnimodular (0 : Matrix (Fin m) (Fin n) ℤ) := by
  have h_ord_to_tu : IsOrderedTotallyUnimodular A → IsTotallyUnimodular A := by
    intro hord k r c hr hc
    let I : Finset (Fin m) := Finset.univ.image r
    let J : Finset (Fin n) := Finset.univ.image c
    have hI : I.card = k := by
      rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
    have hJ : J.card = k := by
      rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
    have hIJ : I.card = J.card := hI.trans hJ.symm
    let eI : Fin k ≃ I :=
      (Equiv.ofInjective r hr).trans
        (Equiv.subtypeEquivRight fun x => by
          simp only [I, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])
    let eJ : Fin k ≃ J :=
      (Equiv.ofInjective c hc).trans
        (Equiv.subtypeEquivRight fun x => by
          simp only [J, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])
    let σ : Fin k ≃ Fin I.card := eI.trans (I.orderIsoOfFin rfl).toEquiv.symm
    let τ : Fin k ≃ Fin I.card := eJ.trans (J.orderIsoOfFin hIJ.symm).toEquiv.symm
    have hr_eq : r = I.orderEmbOfFin rfl ∘ σ := by
      funext a
      have hsub : (I.orderIsoOfFin rfl) (σ a) = eI a :=
        (I.orderIsoOfFin rfl).toEquiv.apply_symm_apply (eI a)
      exact (congrArg Subtype.val hsub).symm
    have hc_eq : c = J.orderEmbOfFin hIJ.symm ∘ τ := by
      funext a
      have hsub : (J.orderIsoOfFin hIJ.symm) (τ a) = eJ a :=
        (J.orderIsoOfFin hIJ.symm).toEquiv.apply_symm_apply (eJ a)
      exact (congrArg Subtype.val hsub).symm
    rw [hr_eq, hc_eq, ← Matrix.submatrix_submatrix]
    exact (isTriSign_det_submatrix_equiv σ τ _).mpr (hord I J hIJ)
  have h_tu_to_mono : IsTotallyUnimodular A →
      ∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det :=
    fun htu k _ r c => htu k r c r.injective c.injective
  have h_mono_to_ord :
      (∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det) → IsOrderedTotallyUnimodular A := by
    intro hmono I J hIJ
    have hIm : I.card ≤ m := (Finset.card_le_univ I).trans (by rw [Fintype.card_fin])
    have hJn : J.card ≤ n := (Finset.card_le_univ J).trans (by rw [Fintype.card_fin])
    exact hmono I.card (le_min hIm (hIJ.le.trans hJn))
      (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)
  refine ⟨⟨fun h => h_mono_to_ord (h_tu_to_mono h), h_ord_to_tu⟩,
    ⟨h_tu_to_mono, fun h => h_ord_to_tu (h_mono_to_ord h)⟩,
    isTotallyUnimodular_iff_mathlib_priv A, ?_, ?_, ?_⟩
  · intro h i j
    exact (isTriSign_iff_range_signType _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv A).mp h).apply i j)
  · rintro (rfl | rfl)
    · exact (isTotallyUnimodular_iff_mathlib_priv A).mpr
        (_root_.Matrix.emptyRows_isTotallyUnimodular A)
    · exact (isTotallyUnimodular_iff_mathlib_priv A).mpr
        (_root_.Matrix.emptyCols_isTotallyUnimodular A)
  · intro k r c _ _
    cases k with
    | zero =>
      rw [Matrix.det_fin_zero]
      exact Or.inr (Or.inr rfl)
    | succ k' =>
      change IsTriSign (0 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ).det
      rw [Matrix.det_zero]
      exact Or.inr (Or.inl rfl)

/-- Computable `Decidable` instance for `IsOrderedTotallyUnimodular A`. -/
instance instDecidableIsOrderedTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsOrderedTotallyUnimodular A) := by
  unfold IsOrderedTotallyUnimodular
  letI : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      Decidable (∀ (hIJ : I.card = J.card),
        IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det) :=
    fun I J =>
      if hIJ : I.card = J.card then
        decidable_of_iff
          (IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det)
          ⟨fun h _ => h, fun h => h hIJ⟩
      else
        isTrue fun h => absurd h hIJ
  infer_instance

/-- Computable `Decidable` instance for `IsTotallyUnimodular A` via ordered subset pairs. -/
instance instDecidableIsTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsTotallyUnimodular A) :=
  decidable_of_iff (IsOrderedTotallyUnimodular A)
    (isTotallyUnimodular_iff_ordered_and_mathlib A).left.symm

/-- Appends a column `v : Fin m → ℤ` to `A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose] def appendColVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n + 1)) ℤ :=
  fun i j => if h : j.val < n then A i ⟨j.val, h⟩ else v i

/-- Appends a row `w : Fin n → ℤ` to `A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose] def appendRowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (w : Fin n → ℤ) :
    Matrix (Fin (m + 1)) (Fin n) ℤ :=
  fun i j => if h : i.val < m then A ⟨i.val, h⟩ j else w j

/-- Gaussian/Schur pivot of `A` on entry `(i₀, j₀)` (involutive whenever `A i₀ j₀ = ±1`). -/
@[expose] def tuPivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i₀ : Fin m) (j₀ : Fin n) :
    Matrix (Fin m) (Fin n) ℤ :=
  let p := A i₀ j₀
  fun i j =>
    if i = i₀ ∧ j = j₀ then p
    else if i = i₀ then p * A i₀ j
    else if j = j₀ then -p * A i j₀
    else A i j - p * A i j₀ * A i₀ j

private theorem fin_cons_injective {α : Type*} {k : ℕ} {x₀ : α} {f : Fin k → α}
    (hx₀ : ∀ t : Fin k, f t ≠ x₀) (hf : Function.Injective f) :
    Function.Injective (Fin.cons x₀ f) := by
  intro x y
  refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y <;> intro hxy
  · rfl
  · simp only [Fin.cons_zero, Fin.cons_succ] at hxy
    exact absurd hxy.symm (hx₀ y')
  · simp only [Fin.cons_zero, Fin.cons_succ] at hxy
    exact absurd hxy (hx₀ x')
  · simp only [Fin.cons_succ] at hxy
    exact congrArg Fin.succ (hf hxy)

private theorem swap_zero_cons {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    (hf : Function.Injective f) (a : Fin (k + 1)) {x₀ : α} (ha : f a = x₀) :
    f ∘ Equiv.swap 0 a = Fin.cons x₀ (fun t => f (Equiv.swap 0 a t.succ)) ∧
      ∀ t : Fin k, f (Equiv.swap 0 a t.succ) ≠ x₀ := by
  have hcons : f ∘ Equiv.swap 0 a = Fin.cons x₀ (fun t => f (Equiv.swap 0 a t.succ)) := by
    refine funext (Fin.cases ?_ fun _ => rfl)
    simp only [Function.comp_apply, Equiv.swap_apply_left, ha, Fin.cons_zero]
  refine ⟨hcons, fun t ht => ?_⟩
  have hinj : Function.Injective (f ∘ Equiv.swap 0 a) := hf.comp (Equiv.swap 0 a).injective
  have heq : (f ∘ Equiv.swap 0 a) t.succ = (f ∘ Equiv.swap 0 a) 0 := by
    simpa only [hcons, Fin.cons_succ, Fin.cons_zero] using ht
  exact Fin.succ_ne_zero t (hinj heq)

private def colZeroElimMat {R : Type*} [Zero R] [One R] {k : ℕ} (d₀ : R) (v : Fin k → R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases d₀ (fun _ => 0) j)
      (fun i' => Fin.cases (v i') (fun j' => if i' = j' then 1 else 0) j) i

private theorem det_colZeroElimMat {R : Type*} [CommRing R] {k : ℕ} (d₀ : R) (v : Fin k → R) :
    (colZeroElimMat d₀ v).det = d₀ := by
  let L := colZeroElimMat d₀ v
  have hL_tri : L.IsLowerTriangular := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · rfl
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [L, colZeroElimMat, Matrix.of_apply, Fin.cases_succ, ite_eq_right_iff]
      rintro rfl
      exact absurd hij (lt_irrefl _)
  rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_succ]
  have hones : ∏ i' : Fin k, L i'.succ i'.succ = 1 := by
    refine Finset.prod_eq_one fun i' _ => ?_
    simp only [L, colZeroElimMat, Matrix.of_apply, Fin.cases_succ, ↓reduceIte]
  rw [hones, mul_one]
  rfl

private theorem det_succ_schur {R : Type*} [CommRing R] {k : ℕ}
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) R) {q : R} (hq : q * N 0 0 = 1) :
    N.det =
      N 0 0 * (Matrix.of fun i j : Fin k => N i.succ j.succ - q * N i.succ 0 * N 0 j.succ).det := by
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) R := colZeroElimMat 1 fun i' => -q * N i'.succ 0
  have hLN_det : N.det = (L * N).det := by
    rw [Matrix.det_mul, det_colZeroElimMat, one_mul]
  have hLN_00 : (L * N) 0 0 = N 0 0 := by
    simp only [L, colZeroElimMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  have hLN_succ0 : ∀ i' : Fin k, (L * N) i'.succ 0 = 0 := by
    intro i'
    simp only [L, colZeroElimMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    calc
      -q * N i'.succ 0 * N 0 0 + N i'.succ 0 = (1 - q * N 0 0) * N i'.succ 0 := by ring
      _ = 0 := by rw [hq, sub_self, zero_mul]
  have hLN_sub : (L * N).submatrix Fin.succ Fin.succ =
      Matrix.of fun i' j' : Fin k => N i'.succ j'.succ - q * N i'.succ 0 * N 0 j'.succ := by
    ext i' j'
    simp only [L, colZeroElimMat, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hLN_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    hLN_00, Fin.succAbove_zero, hLN_sub]
  have htail : ∑ i' : Fin k,
      (-1 : R) ^ (i'.succ : ℕ) * (L * N) i'.succ 0 *
        ((L * N).submatrix i'.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [hLN_succ0 i', mul_zero, zero_mul]
  rw [htail, add_zero]

private theorem tuPivot_involutive {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) :
    tuPivot (tuPivot A i₀ j₀) i₀ j₀ = A := by
  have hp2 : A i₀ j₀ * A i₀ j₀ = 1 := by
    rcases hp with h | h <;> simp only [h, mul_one, mul_neg, neg_neg]
  let B := tuPivot A i₀ j₀
  have hB0 : B i₀ j₀ = A i₀ j₀ := by
    simp only [B, tuPivot, and_self, ↓reduceIte]
  ext i j
  change
    (let p := B i₀ j₀
     if i = i₀ ∧ j = j₀ then p
     else if i = i₀ then p * B i₀ j
     else if j = j₀ then -p * B i j₀
     else B i j - p * B i j₀ * B i₀ j) = A i j
  dsimp only
  rw [hB0]
  dsimp only [B, tuPivot]
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀
  · simp only [hi, hj, and_self, ↓reduceIte]
  · simp only [hi, hj, and_false, ↓reduceIte]
    calc
      A i₀ j₀ * (A i₀ j₀ * A i₀ j) = (A i₀ j₀ * A i₀ j₀) * A i₀ j := by ring
      _ = A i₀ j := by rw [hp2, one_mul]
  · simp only [hi, hj, false_and, ↓reduceIte]
    calc
      -A i₀ j₀ * (-A i₀ j₀ * A i j₀) = (A i₀ j₀ * A i₀ j₀) * A i j₀ := by ring
      _ = A i j₀ := by rw [hp2, one_mul]
  · simp only [hi, hj, false_and, ↓reduceIte]
    calc
      A i j - A i₀ j₀ * A i j₀ * A i₀ j -
          A i₀ j₀ * (-A i₀ j₀ * A i j₀) * (A i₀ j₀ * A i₀ j) =
        A i j + A i₀ j₀ * (A i₀ j₀ * A i₀ j₀ - 1) * A i j₀ * A i₀ j := by ring
      _ = A i j := by rw [hp2, sub_self, mul_zero, zero_mul, zero_mul, add_zero]

private theorem tuPivot_row_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {j : Fin n} (hj : j ≠ j₀) :
    tuPivot A i₀ j₀ i₀ j = A i₀ j₀ * A i₀ j := by
  change
    (let p := A i₀ j₀
     if i₀ = i₀ ∧ j = j₀ then p
     else if i₀ = i₀ then p * A i₀ j
     else if j = j₀ then -p * A i₀ j₀
     else A i₀ j - p * A i₀ j₀ * A i₀ j) = A i₀ j₀ * A i₀ j
  dsimp only
  simp only [hj, and_false, ↓reduceIte]

private theorem tuPivot_col_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {i : Fin m} (hi : i ≠ i₀) :
    tuPivot A i₀ j₀ i j₀ = -A i₀ j₀ * A i j₀ := by
  change
    (let p := A i₀ j₀
     if i = i₀ ∧ j₀ = j₀ then p
     else if i = i₀ then p * A i₀ j₀
     else if j₀ = j₀ then -p * A i j₀
     else A i j₀ - p * A i j₀ * A i₀ j₀) = -A i₀ j₀ * A i j₀
  dsimp only
  simp only [hi, false_and, ↓reduceIte]

private theorem tuPivot_ne_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {i : Fin m} {j : Fin n} (hi : i ≠ i₀) (hj : j ≠ j₀) :
    tuPivot A i₀ j₀ i j = A i j - A i₀ j₀ * A i j₀ * A i₀ j := by
  change
    (let p := A i₀ j₀
     if i = i₀ ∧ j = j₀ then p
     else if i = i₀ then p * A i₀ j
     else if j = j₀ then -p * A i j₀
     else A i j - p * A i j₀ * A i₀ j) = A i j - A i₀ j₀ * A i j₀ * A i₀ j
  dsimp only
  simp only [hi, hj, false_and, ↓reduceIte]

private theorem det_cons_tuPivot {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1)
    (r' : Fin k → Fin m) (c' : Fin k → Fin n)
    (hr' : ∀ a, r' a ≠ i₀) (hc' : ∀ b, c' b ≠ j₀) :
    (A.submatrix (Fin.cons i₀ r') (Fin.cons j₀ c')).det =
      A i₀ j₀ * ((tuPivot A i₀ j₀).submatrix r' c').det := by
  have hp2 : A i₀ j₀ * A i₀ j₀ = 1 := by
    rcases hp with h | h <;> simp only [h, mul_one, mul_neg, neg_neg]
  have hschur :=
    det_succ_schur (A.submatrix (Fin.cons i₀ r') (Fin.cons j₀ c')) (q := A i₀ j₀) hp2
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ] at hschur
  rw [hschur]
  congr 2
  ext a b
  rw [Matrix.of_apply, Matrix.submatrix_apply, tuPivot_ne_ne A i₀ j₀ (hr' a) (hc' b)]

private theorem isTotallyUnimodular_tuPivot_of_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) (hTU : IsTotallyUnimodular A) :
    IsTotallyUnimodular (tuPivot A i₀ j₀) := by
  have hp_tri : IsTriSign (A i₀ j₀) := by
    rcases hp with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hnegp_tri : IsTriSign (-A i₀ j₀) := by
    rcases hp with h | h <;> simp only [h, IsTriSign, neg_neg, true_or, or_true]
  have hp2 : A i₀ j₀ * A i₀ j₀ = 1 := by
    rcases hp with h | h <;> simp only [h, mul_one, mul_neg, neg_neg]
  intro k r c hr hc
  let B := tuPivot A i₀ j₀
  by_cases hri : ∃ a : Fin k, r a = i₀ <;> by_cases hcj : ∃ b : Fin k, c b = j₀
  · obtain ⟨a, ha⟩ := hri
    obtain ⟨b, hb⟩ := hcj
    cases k with
    | zero => exact Fin.elim0 a
    | succ k' =>
      let σ := Equiv.swap (0 : Fin (k' + 1)) a
      let τ := Equiv.swap (0 : Fin (k' + 1)) b
      let r' : Fin k' → Fin m := fun t => r (σ t.succ)
      let c' : Fin k' → Fin n := fun t => c (τ t.succ)
      obtain ⟨hr0, hr'_ne⟩ := swap_zero_cons r hr a ha
      obtain ⟨hc0, hc'_ne⟩ := swap_zero_cons c hc b hb
      have hB0 : B i₀ j₀ = A i₀ j₀ := by simp only [B, tuPivot, and_self, ↓reduceIte]
      have hinv : tuPivot B i₀ j₀ = A := tuPivot_involutive A i₀ j₀ hp
      rw [← isTriSign_det_submatrix_equiv σ τ (B.submatrix r c), Matrix.submatrix_submatrix,
        hr0, hc0]
      have hdet := det_cons_tuPivot B i₀ j₀ (hB0 ▸ hp) r' c' hr'_ne hc'_ne
      rw [hB0, hinv] at hdet
      rw [hdet]
      exact isTriSign_mul hp_tri
        (hTU k' r' c' ((hr.comp σ.injective).comp Fin.strictMono_succ.injective)
          ((hc.comp τ.injective).comp Fin.strictMono_succ.injective))
  · obtain ⟨a, ha⟩ := hri
    push Not at hcj
    cases k with
    | zero => exact Fin.elim0 a
    | succ k' =>
      let σ := Equiv.swap (0 : Fin (k' + 1)) a
      let r' : Fin k' → Fin m := fun t => r (σ t.succ)
      obtain ⟨hr0, hr'_ne⟩ := swap_zero_cons r hr a ha
      rw [← isTriSign_det_submatrix_equiv σ (Equiv.refl _) (B.submatrix r c),
        Matrix.submatrix_submatrix, hr0]
      let M := A.submatrix (Fin.cons i₀ r') c
      let L3 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ :=
        colZeroElimMat (A i₀ j₀) fun x' => -A i₀ j₀ * A (r' x') j₀
      have hBM : B.submatrix (Fin.cons i₀ r') (c ∘ Equiv.refl _) = L3 * M := by
        ext x y
        refine Fin.cases ?_ (fun x' => ?_) x
        · simp only [B, M, L3, colZeroElimMat, Matrix.submatrix_apply, Fin.cons_zero,
            Equiv.refl_apply, Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_succ,
            Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero,
            add_zero]
          exact tuPivot_row_ne A i₀ j₀ (hcj y)
        · simp only [B, M, L3, colZeroElimMat, Matrix.submatrix_apply, Fin.cons_succ, Fin.cons_zero,
            Equiv.refl_apply, Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_succ,
            Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [tuPivot_ne_ne A i₀ j₀ (hr'_ne x') (hcj y)]
          ring
      rw [hBM, Matrix.det_mul, det_colZeroElimMat]
      exact isTriSign_mul hp_tri (hTU (k' + 1) (Fin.cons i₀ r') c (hr0 ▸ hr.comp σ.injective) hc)
  · push Not at hri
    obtain ⟨b, hb⟩ := hcj
    cases k with
    | zero => exact Fin.elim0 b
    | succ k' =>
      let τ := Equiv.swap (0 : Fin (k' + 1)) b
      let c' : Fin k' → Fin n := fun t => c (τ t.succ)
      obtain ⟨hc0, hc'_ne⟩ := swap_zero_cons c hc b hb
      rw [← isTriSign_det_submatrix_equiv (Equiv.refl _) τ (B.submatrix r c),
        Matrix.submatrix_submatrix, hc0]
      let M := A.submatrix r (Fin.cons j₀ c')
      let U4 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ :=
        Matrix.of fun x y =>
          Fin.cases (Fin.cases (-A i₀ j₀) (fun y' => -A i₀ j₀ * A i₀ (c' y')) y)
            (fun x' => Fin.cases 0 (fun y' => if x' = y' then 1 else 0) y) x
      have hU4_tri : U4.IsUpperTriangular := by
        intro x y
        refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y <;> intro hyx
        · exact absurd hyx (lt_irrefl _)
        · exact absurd hyx (Fin.not_lt_zero _)
        · rfl
        · simp only [U4, Matrix.of_apply, Fin.cases_succ, ite_eq_right_iff]
          rintro rfl
          exact absurd hyx (lt_irrefl _)
      have hU4_det : U4.det = -A i₀ j₀ := by
        rw [Matrix.det_of_isUpperTriangular hU4_tri, Fin.prod_univ_succ]
        have hones : ∏ x' : Fin k', U4 x'.succ x'.succ = 1 := by
          refine Finset.prod_eq_one fun x' _ => ?_
          simp only [U4, Matrix.of_apply, Fin.cases_succ, ↓reduceIte]
        rw [hones, mul_one]
        rfl
      have hBM : B.submatrix (r ∘ Equiv.refl _) (Fin.cons j₀ c') = M * U4 := by
        ext x y
        refine Fin.cases ?_ (fun y' => ?_) y
        · simp only [B, M, U4, Matrix.submatrix_apply, Fin.cons_zero, Equiv.refl_apply,
            Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
          rw [tuPivot_col_ne A i₀ j₀ (hri x)]
          ring
        · simp only [B, M, U4, Matrix.submatrix_apply, Fin.cons_succ, Fin.cons_zero,
            Equiv.refl_apply, Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_succ,
            Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [tuPivot_ne_ne A i₀ j₀ (hri x) (hc'_ne y')]
          ring
      rw [hBM, Matrix.det_mul, hU4_det]
      exact isTriSign_mul
        (hTU (k' + 1) r (Fin.cons j₀ c') hr (hc0 ▸ hc.comp τ.injective)) hnegp_tri
  · push Not at hri hcj
    have hdet := det_cons_tuPivot A i₀ j₀ hp r c hri hcj
    have heq : (B.submatrix r c).det =
        A i₀ j₀ * (A.submatrix (Fin.cons i₀ r) (Fin.cons j₀ c)).det := by
      calc
        (B.submatrix r c).det = A i₀ j₀ * (A i₀ j₀ * (B.submatrix r c).det) := by
          rw [← mul_assoc, hp2, one_mul]
        _ = A i₀ j₀ * (A.submatrix (Fin.cons i₀ r) (Fin.cons j₀ c)).det := by rw [hdet]
    rw [heq]
    exact isTriSign_mul hp_tri
      (hTU (k + 1) (Fin.cons i₀ r) (Fin.cons j₀ c)
        (fin_cons_injective hri hr) (fin_cons_injective hcj hc))

private theorem appendRowVec_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) (w : Fin n → ℤ)
    (hw : (∀ j, w j = 0) ∨ ∃ j₀ : Fin n, (w j₀ = 1 ∨ w j₀ = -1) ∧ ∀ j ≠ j₀, w j = 0) :
    IsTotallyUnimodular (appendRowVec A w) := by
  have hA : _root_.Matrix.IsTotallyUnimodular A :=
    (isTotallyUnimodular_iff_mathlib_priv A).mp hTU
  let B : Matrix (Fin 1) (Fin n) ℤ := fun _ j => w j
  have hFB : _root_.Matrix.IsTotallyUnimodular (Matrix.fromRows A B) := by
    refine hA.fromRows_unitlike fun ⟨j_def⟩ _ => ?_
    rcases hw with hz | ⟨j₀, hj₀, hrest⟩
    · refine ⟨j_def, SignType.zero, funext fun j => ?_⟩
      change w j = (Pi.single j_def (0 : ℤ) : Fin n → ℤ) j
      rw [hz j, Pi.single_zero, Pi.zero_apply]
    · rcases hj₀ with h1 | hm1
      · refine ⟨j₀, SignType.pos, funext fun j => ?_⟩
        change w j = (Pi.single j₀ (1 : ℤ) : Fin n → ℤ) j
        by_cases hj : j = j₀
        · subst hj; rw [h1, Pi.single_eq_same]
        · rw [hrest j hj, Pi.single_eq_of_ne hj]
      · refine ⟨j₀, SignType.neg, funext fun j => ?_⟩
        change w j = (Pi.single j₀ (-1 : ℤ) : Fin n → ℤ) j
        by_cases hj : j = j₀
        · subst hj; rw [hm1, Pi.single_eq_same]
        · rw [hrest j hj, Pi.single_eq_of_ne hj]
  let f : Fin (m + 1) → Fin m ⊕ Fin 1 :=
    fun i => if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr 0
  have heq : appendRowVec A w = (Matrix.fromRows A B).submatrix f id := by
    ext i j
    simp only [appendRowVec, f, Matrix.submatrix_apply, id_eq]
    split_ifs <;> rfl
  rw [heq]
  exact (isTotallyUnimodular_iff_mathlib_priv _).mpr (hFB.submatrix f id)

/-- Complete closure algebra and involutive `±1` pivot invariance (`iff`) of
`IsTotallyUnimodular`: transpose, arbitrary submatrices, row/column permutations, `{-1, 0, 1}`
row/column scaling, appending zero or `±e_k` unit columns/rows, duplicating any column/row, and
Gaussian/Schur pivoting (`tuPivot`). -/
theorem isTotallyUnimodular_closure_and_pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A.transpose ↔ IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A →
      ∀ {p q : ℕ} (r : Fin p → Fin m) (c : Fin q → Fin n),
        IsTotallyUnimodular (A.submatrix r c)) ∧
    (∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      IsTotallyUnimodular (A.submatrix σ τ) ↔ IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A →
      ∀ (sr : Fin m → ℤ) (sc : Fin n → ℤ),
        (∀ i, IsTriSign (sr i)) → (∀ j, IsTriSign (sc j)) →
        IsTotallyUnimodular (fun i j => sr i * A i j * sc j)) ∧
    (IsTotallyUnimodular A →
      ∀ v : Fin m → ℤ,
        ((∀ i, v i = 0) ∨ ∃ i₀ : Fin m, (v i₀ = 1 ∨ v i₀ = -1) ∧ ∀ i ≠ i₀, v i = 0) →
        IsTotallyUnimodular (appendColVec A v)) ∧
    (IsTotallyUnimodular A →
      ∀ w : Fin n → ℤ,
        ((∀ j, w j = 0) ∨ ∃ j₀ : Fin n, (w j₀ = 1 ∨ w j₀ = -1) ∧ ∀ j ≠ j₀, w j = 0) →
        IsTotallyUnimodular (appendRowVec A w)) ∧
    (IsTotallyUnimodular A →
      (∀ j₀ : Fin n, IsTotallyUnimodular (appendColVec A (fun i => A i j₀))) ∧
      (∀ i₀ : Fin m, IsTotallyUnimodular (appendRowVec A (fun j => A i₀ j)))) ∧
    (∀ (i₀ : Fin m) (j₀ : Fin n), A i₀ j₀ = 1 ∨ A i₀ j₀ = -1 →
      tuPivot (tuPivot A i₀ j₀) i₀ j₀ = A ∧
      (IsTotallyUnimodular (tuPivot A i₀ j₀) ↔ IsTotallyUnimodular A)) := by
  have htr : IsTotallyUnimodular A.transpose ↔ IsTotallyUnimodular A := by
    rw [isTotallyUnimodular_iff_mathlib_priv, isTotallyUnimodular_iff_mathlib_priv]
    exact _root_.Matrix.transpose_isTotallyUnimodular_iff A
  refine ⟨htr, ?_, ?_, ?_, ?_, fun hA w hw => appendRowVec_tu hA w hw, ?_, ?_⟩
  · intro hA _ _ r c
    exact (isTotallyUnimodular_iff_mathlib_priv _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv A).mp hA).submatrix r c)
  · intro σ τ
    rw [isTotallyUnimodular_iff_mathlib_priv, isTotallyUnimodular_iff_mathlib_priv]
    exact _root_.Matrix.reindex_isTotallyUnimodular A σ.symm τ.symm
  · intro hA sr sc hsr hsc k r c hr hc
    let S : Matrix (Fin m) (Fin n) ℤ := fun i j => sr i * A i j * sc j
    let M₁ : Matrix (Fin k) (Fin k) ℤ :=
      Matrix.of fun a b => sc (c b) * (A.submatrix r c) a b
    have hsub : S.submatrix r c = Matrix.of fun a b : Fin k => sr (r a) * M₁ a b := by
      ext a b
      change S (r a) (c b) = sr (r a) * M₁ a b
      dsimp only [S, M₁]
      simp only [Matrix.of_apply, Matrix.submatrix_apply]
      ring
    change IsTriSign (S.submatrix r c).det
    rw [hsub, Matrix.det_mul_column, Matrix.det_mul_row]
    exact isTriSign_mul (isTriSign_prod_fin (fun a => sr (r a)) fun a => hsr (r a))
      (isTriSign_mul (isTriSign_prod_fin (fun b => sc (c b)) fun b => hsc (c b))
        (hA k r c hr hc))
  · intro hA v hv
    have heq : appendColVec A v = (appendRowVec A.transpose v).transpose := by
      ext i j
      simp only [appendColVec, appendRowVec, Matrix.transpose_apply]
    rw [heq]
    exact (isTotallyUnimodular_iff_mathlib_priv _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv _).mp (appendRowVec_tu (htr.mpr hA) v hv)).transpose)
  · intro hA
    have hAm := (isTotallyUnimodular_iff_mathlib_priv A).mp hA
    refine ⟨fun j₀ => ?_, fun i₀ => ?_⟩
    · let fc : Fin (n + 1) → Fin n := fun j => if h : j.val < n then ⟨j.val, h⟩ else j₀
      have heq : appendColVec A (fun i => A i j₀) = A.submatrix id fc := by
        ext i j
        simp only [appendColVec, fc, Matrix.submatrix_apply, id_eq]
        split_ifs <;> rfl
      rw [heq]
      exact (isTotallyUnimodular_iff_mathlib_priv _).mpr (hAm.submatrix id fc)
    · let fr : Fin (m + 1) → Fin m := fun i => if h : i.val < m then ⟨i.val, h⟩ else i₀
      have heq : appendRowVec A (fun j => A i₀ j) = A.submatrix fr id := by
        ext i j
        simp only [appendRowVec, fr, Matrix.submatrix_apply, id_eq]
        split_ifs <;> rfl
      rw [heq]
      exact (isTotallyUnimodular_iff_mathlib_priv _).mpr (hAm.submatrix fr id)
  · intro i₀ j₀ hp
    have hinv := tuPivot_involutive A i₀ j₀ hp
    have hB0 : tuPivot A i₀ j₀ i₀ j₀ = A i₀ j₀ := by
      simp only [tuPivot, and_self, ↓reduceIte]
    refine ⟨hinv, ⟨fun hB => ?_, isTotallyUnimodular_tuPivot_of_tu A i₀ j₀ hp⟩⟩
    have hBB := isTotallyUnimodular_tuPivot_of_tu (tuPivot A i₀ j₀) i₀ j₀ (hB0 ▸ hp) hB
    rwa [hinv] at hBB

/-! ### Private rational polyhedral extreme-point and box-integrality infrastructure -/

private abbrev BoxRowIdx (m n : ℕ) : Type := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

private def inSys {m n : ℕ} (M : Matrix (BoxRowIdx m n) (Fin n) ℤ)
    (rhs : BoxRowIdx m n → ℤ) (x : Fin n → ℚ) : Prop :=
  ∀ i : BoxRowIdx m n, (M.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (rhs i : ℚ)

private def isSysExtreme {m n : ℕ} (M : Matrix (BoxRowIdx m n) (Fin n) ℤ)
    (rhs : BoxRowIdx m n → ℤ) (x : Fin n → ℚ) : Prop :=
  inSys M rhs x ∧
    ∀ y z : Fin n → ℚ, inSys M rhs y → inSys M rhs z →
      (∀ j : Fin n, x j = (1 / 2 : ℚ) * (y j + z j)) → y = x ∧ z = x

private theorem rowKer_dichotomy {m k₀ : ℕ} :
    ∀ (n : ℕ) (M : Matrix (BoxRowIdx m k₀) (Fin n) ℚ) (T : Finset (BoxRowIdx m k₀)),
      (∃ d : Fin n → ℚ, d ≠ 0 ∧ ∀ i ∈ T, M.mulVec d i = 0) ∨
        ((∀ d : Fin n → ℚ, (∀ i ∈ T, M.mulVec d i = 0) → d = 0) ∧
          ∃ r : Fin n → BoxRowIdx m k₀,
            (∀ k, r k ∈ T) ∧ Function.Injective r ∧ (M.submatrix r id).det ≠ 0)
  | 0, M, _ =>
    Or.inr ⟨fun d _ => funext fun j => Fin.elim0 j,
      Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, by
        rw [Matrix.det_fin_zero]
        exact one_ne_zero⟩
  | n + 1, M, T => by
    by_cases hpiv : ∃ i₀ ∈ T, M i₀ 0 ≠ 0
    · obtain ⟨i₀, hi₀T, hi₀0⟩ := hpiv
      let q : ℚ := (M i₀ 0)⁻¹
      have hq : q * M i₀ 0 = 1 := inv_mul_cancel₀ hi₀0
      let M' : Matrix (BoxRowIdx m k₀) (Fin n) ℚ :=
        fun i j => M i j.succ - q * M i 0 * M i₀ j.succ
      rcases rowKer_dichotomy n M' (T.erase i₀) with
          ⟨d', hd'0, hd'ker⟩ | ⟨htriv', r', hr'T, hr'inj, hdet'⟩
      · let d : Fin (n + 1) → ℚ :=
          Fin.cons (-q * ∑ j : Fin n, M i₀ j.succ * d' j) d'
        have hd_ne : d ≠ 0 := by
          intro hd0
          apply hd'0
          funext j
          exact congrFun hd0 j.succ
        refine Or.inl ⟨d, hd_ne, fun i hi => ?_⟩
        simp only [d, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        by_cases hii₀ : i = i₀
        · subst hii₀
          calc
            M i 0 * (-q * ∑ j : Fin n, M i j.succ * d' j) + ∑ j : Fin n, M i j.succ * d' j =
              (1 - q * M i 0) * ∑ j : Fin n, M i j.succ * d' j := by ring
            _ = 0 := by rw [hq, sub_self, zero_mul]
        · have hmem : i ∈ T.erase i₀ := Finset.mem_erase.mpr ⟨hii₀, hi⟩
          have hk := hd'ker i hmem
          simp only [M', Matrix.mulVec, dotProduct] at hk
          have hdist : M i 0 * (-q * ∑ j : Fin n, M i₀ j.succ * d' j) +
              ∑ j : Fin n, M i j.succ * d' j =
              ∑ j : Fin n, (M i j.succ - q * M i 0 * M i₀ j.succ) * d' j := by
            rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hdist, hk]
      · refine Or.inr ⟨fun d hd => ?_, Fin.cons i₀ r', ?_, ?_, ?_⟩
        · have hd' : d ∘ Fin.succ = 0 := by
            refine htriv' (d ∘ Fin.succ) fun i hi => ?_
            have hiT : i ∈ T := Finset.mem_of_mem_erase hi
            have hd_i := hd i hiT
            have hd_i₀ := hd i₀ hi₀T
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hd_i hd_i₀
            simp only [M', Matrix.mulVec, dotProduct, Function.comp_apply]
            have hlin : ∑ j : Fin n, (M i j.succ - q * M i 0 * M i₀ j.succ) * d j.succ =
                (M i 0 * d 0 + ∑ j : Fin n, M i j.succ * d j.succ) -
                  q * M i 0 * (M i₀ 0 * d 0 + ∑ j : Fin n, M i₀ j.succ * d j.succ) +
                  (q * M i₀ 0 - 1) * M i 0 * d 0 := by
              have h1 : ∑ j : Fin n, (M i j.succ - q * M i 0 * M i₀ j.succ) * d j.succ =
                  ∑ j : Fin n, M i j.succ * d j.succ -
                    q * M i 0 * ∑ j : Fin n, M i₀ j.succ * d j.succ := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [h1]
              ring
            rw [hlin, hd_i, hd_i₀, hq]
            ring
          have hd0_eq := hd i₀ hi₀T
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hd0_eq
          have htail0 : ∑ j : Fin n, M i₀ j.succ * d j.succ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hdj : d j.succ = 0 := congrFun hd' j
            rw [hdj, mul_zero]
          rw [htail0, add_zero] at hd0_eq
          have hd_zero : d 0 = 0 := (mul_eq_zero.mp hd0_eq).resolve_left hi₀0
          refine funext (Fin.cases hd_zero fun j => congrFun hd' j)
        · exact Fin.cases hi₀T fun k => Finset.mem_of_mem_erase (hr'T k)
        · exact fin_cons_injective (fun k => Finset.ne_of_mem_erase (hr'T k)) hr'inj
        · have hschur := det_succ_schur (M.submatrix (Fin.cons i₀ r') id) (q := q) hq
          simp only [Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ, id_eq] at hschur
          rw [hschur]
          exact mul_ne_zero hi₀0 hdet'
    · push Not at hpiv
      let e₀ : Fin (n + 1) → ℚ := Pi.single 0 1
      have he₀_ne : e₀ ≠ 0 := by
        intro h
        have h1 : e₀ 0 = 0 := congrFun h 0
        simp only [e₀, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      refine Or.inl ⟨e₀, he₀_ne, fun i hi => ?_⟩
      simp only [e₀, Matrix.mulVec_single_one]
      exact hpiv i hi

private theorem sys_extreme_integral_of_tu {m n : ℕ}
    {M : Matrix (BoxRowIdx m n) (Fin n) ℤ} (hM : _root_.Matrix.IsTotallyUnimodular M)
    {rhs : BoxRowIdx m n → ℤ} {x : Fin n → ℚ} (hext : isSysExtreme M rhs x) :
    ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℚ) := by
  let MQ : Matrix (BoxRowIdx m n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  let T : Finset (BoxRowIdx m n) := Finset.univ.filter fun i => MQ.mulVec x i = (rhs i : ℚ)
  rcases rowKer_dichotomy n MQ T with ⟨d, hd_ne, hd_ker⟩ | ⟨_, r, hrT, _, hdetQ⟩
  · exfalso
    let S : Finset (BoxRowIdx m n) := Finset.univ.filter fun i => MQ.mulVec x i < (rhs i : ℚ)
    let ε : ℚ :=
      if hS : S.Nonempty then
        S.inf' hS fun i => ((rhs i : ℚ) - MQ.mulVec x i) / (|MQ.mulVec d i| + 1)
      else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hS
      · refine (Finset.lt_inf'_iff hS).mpr fun i hi => ?_
        have hlt : MQ.mulVec x i < (rhs i : ℚ) := (Finset.mem_filter.mp hi).right
        have hden : 0 < |MQ.mulVec d i| + 1 := by linarith [abs_nonneg (MQ.mulVec d i)]
        exact div_pos (sub_pos.mpr hlt) hden
      · exact one_pos
    have hbound : ∀ i : BoxRowIdx m n, ε * |MQ.mulVec d i| ≤ (rhs i : ℚ) - MQ.mulVec x i := by
      intro i
      by_cases hiT : i ∈ T
      · have htight : MQ.mulVec x i = (rhs i : ℚ) := (Finset.mem_filter.mp hiT).right
        rw [hd_ker i hiT, abs_zero, mul_zero, htight, sub_self]
      · have hle : MQ.mulVec x i ≤ (rhs i : ℚ) := hext.left i
        have hne : MQ.mulVec x i ≠ (rhs i : ℚ) := fun h =>
          hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne hle hne⟩
        have hSne : S.Nonempty := ⟨i, hiS⟩
        have hε_le : ε ≤ ((rhs i : ℚ) - MQ.mulVec x i) / (|MQ.mulVec d i| + 1) := by
          dsimp only [ε]
          split_ifs
          exact Finset.inf'_le _ hiS
        have hden : 0 < |MQ.mulVec d i| + 1 := by linarith [abs_nonneg (MQ.mulVec d i)]
        have hmul := (le_div_iff₀ hden).mp hε_le
        linarith [hmul, hε_pos]
    have hy : inSys M rhs (x + ε • d) := fun i => by
      change MQ.mulVec (x + ε • d) i ≤ (rhs i : ℚ)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hbound i, mul_le_mul_of_nonneg_left (le_abs_self (MQ.mulVec d i)) hε_pos.le]
    have hz : inSys M rhs (x - ε • d) := fun i => by
      change MQ.mulVec (x - ε • d) i ≤ (rhs i : ℚ)
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hbound i, mul_le_mul_of_nonneg_left (neg_le_abs (MQ.mulVec d i)) hε_pos.le]
    have hmid : ∀ j : Fin n, x j = (1 / 2 : ℚ) * ((x + ε • d) j + (x - ε • d) j) := fun j => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hyx : x + ε • d = x := (hext.right _ _ hy hz hmid).left
    apply hd_ne
    funext j
    have hcj := congrFun hyx j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcj
    have hεd : ε * d j = 0 := by linarith
    exact (mul_eq_zero.mp hεd).resolve_left hε_pos.ne'
  · let B : Matrix (Fin n) (Fin n) ℤ := M.submatrix r id
    have hBQ_eq : MQ.submatrix r id = B.map (Int.castRingHom ℚ) := rfl
    have hBdet_cast : ((B.det : ℤ) : ℚ) = (MQ.submatrix r id).det := by
      rw [hBQ_eq]
      exact (Int.castRingHom ℚ).map_det B
    have hBdet_ne : B.det ≠ 0 := fun h0 => hdetQ (by rw [← hBdet_cast, h0, Int.cast_zero])
    have hB_sign : B.det ∈ Set.range (SignType.cast : SignType → ℤ) :=
      (_root_.Matrix.isTotallyUnimodular_iff M).mp hM n r id
    have hB_tri : IsTriSign B.det := (isTriSign_iff_range_signType B.det).mpr hB_sign
    have hB_sq : B.det * B.det = 1 := by
      rcases hB_tri with h | h | h
      · rw [h]; ring
      · exact absurd h hBdet_ne
      · rw [h]; ring
    have hBx : (B.map (Int.cast : ℤ → ℚ)).mulVec x = fun k => (rhs (r k) : ℚ) := by
      funext k
      exact (Finset.mem_filter.mp (hrT k)).right
    let w : Fin n → ℤ := B.det • B.adjugate.mulVec (rhs ∘ r)
    intro j
    refine ⟨w j, ?_⟩
    have hadj_Q :
        (B.adjugate.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ)) =
          (B.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      ext a b
      have hab := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ => (X a b : ℚ)) (Matrix.adjugate_mul B)
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_sum, Int.cast_mul, Int.cast_ite,
        Int.cast_zero] using hab
    have hdet_x : (B.det : ℚ) * x j = ((B.adjugate.mulVec (rhs ∘ r)) j : ℚ) := by
      have hv := congrFun (congrArg (Matrix.mulVec · x) hadj_Q) j
      rw [← Matrix.mulVec_mulVec, hBx, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul] at hv
      refine hv.symm.trans ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, Int.cast_sum,
        Int.cast_mul]
    calc
      x j = ((B.det * B.det : ℤ) : ℚ) * x j := by rw [hB_sq, Int.cast_one, one_mul]
      _ = (B.det : ℚ) * ((B.det : ℚ) * x j) := by push_cast; ring
      _ = (w j : ℚ) := by
        rw [hdet_x]
        simp only [w, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

private theorem exists_sys_extreme_of_bounded {m n : ℕ}
    (M : Matrix (BoxRowIdx m n) (Fin n) ℤ) (rhs : BoxRowIdx m n → ℤ) (u : Fin n → ℚ)
    (hbd : ∀ y : Fin n → ℚ, inSys M rhs y → ∀ j : Fin n, y j ≤ u j)
    {x : Fin n → ℚ} (hx : inSys M rhs x) :
    ∃ x' : Fin n → ℚ, isSysExtreme M rhs x' := by
  let MQ : Matrix (BoxRowIdx m n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  let T : Finset (BoxRowIdx m n) := Finset.univ.filter fun i => MQ.mulVec x i = (rhs i : ℚ)
  rcases rowKer_dichotomy n MQ T with ⟨d₀, hd₀_ne, hd₀_ker⟩ | ⟨htriv, _⟩
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd₀_ne
    obtain ⟨d, hd_ker, hdj₀⟩ :
        ∃ d : Fin n → ℚ, (∀ i ∈ T, MQ.mulVec d i = 0) ∧ 0 < d j₀ := by
      rcases lt_or_gt_of_ne hj₀ with hneg | hpos
      · refine ⟨-d₀, fun i hi => ?_, neg_pos.mpr hneg⟩
        rw [Matrix.mulVec_neg, Pi.neg_apply, hd₀_ker i hi, neg_zero]
      · exact ⟨d₀, hd₀_ker, hpos⟩
    let P : Finset (BoxRowIdx m n) := Finset.univ.filter fun i => 0 < MQ.mulVec d i
    have hP_ne : P.Nonempty := by
      by_contra hP_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hP_empty
      have hall_le : ∀ i : BoxRowIdx m n, MQ.mulVec d i ≤ 0 := by
        intro i
        by_contra hgt
        push Not at hgt
        have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        rw [hP_empty] at hiP
        exact Finset.notMem_empty i hiP
      have hx_le_u : x j₀ ≤ u j₀ := hbd x hx j₀
      let t_big : ℚ := (u j₀ - x j₀ + 1) / d j₀
      have ht_pos : 0 < t_big := div_pos (by linarith) hdj₀
      have hfeas_big : inSys M rhs (x + t_big • d) := fun i => by
        change MQ.mulVec (x + t_big • d) i ≤ (rhs i : ℚ)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hle0 : t_big * MQ.mulVec d i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hall_le i)
        linarith [hx i, hle0]
      have hub := hbd (x + t_big • d) hfeas_big j₀
      simp only [t_big, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hdj₀.ne'] at hub
      linarith
    obtain ⟨i_star, hi_starP, hi_min⟩ :=
      Finset.exists_min_image P (fun i => ((rhs i : ℚ) - MQ.mulVec x i) / MQ.mulVec d i) hP_ne
    have hdi_pos : 0 < MQ.mulVec d i_star := (Finset.mem_filter.mp hi_starP).right
    let t_star : ℚ := ((rhs i_star : ℚ) - MQ.mulVec x i_star) / MQ.mulVec d i_star
    have ht_nonneg : 0 ≤ t_star := div_nonneg (sub_nonneg.mpr (hx i_star)) hdi_pos.le
    let x₁ : Fin n → ℚ := x + t_star • d
    have hx₁ : inSys M rhs x₁ := fun i => by
      change MQ.mulVec x₁ i ≤ (rhs i : ℚ)
      simp only [x₁, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rcases le_or_gt (MQ.mulVec d i) 0 with hle | hgt
      · linarith [hx i, mul_nonpos_of_nonneg_of_nonpos ht_nonneg hle]
      · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        have hmin := (le_div_iff₀ hgt).mp (hi_min i hiP)
        linarith
    let T₁ : Finset (BoxRowIdx m n) :=
      Finset.univ.filter fun i => MQ.mulVec x₁ i = (rhs i : ℚ)
    have hT_sub : T ⊆ T₁ := by
      intro i hiT
      have htight : MQ.mulVec x i = (rhs i : ℚ) := (Finset.mem_filter.mp hiT).right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      simp only [x₁, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, htight, hd_ker i hiT, mul_zero, add_zero]
    have hi_not_T : i_star ∉ T := fun hiT => hdi_pos.ne' (hd_ker i_star hiT)
    have hi_in_T₁ : i_star ∈ T₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i_star, ?_⟩
      simp only [x₁, t_star, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, div_mul_cancel₀ _ hdi_pos.ne']
      ring
    have hcard_lt : (Finset.univ \ T₁).card < (Finset.univ \ T).card := by
      refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hT_sub, ?_⟩
      intro hsub
      have hmem : i_star ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_not_T⟩
      exact (Finset.mem_sdiff.mp (hsub hmem)).right hi_in_T₁
    exact exists_sys_extreme_of_bounded M rhs u hbd hx₁
  · refine ⟨x, hx, fun y z hy hz hmid => ?_⟩
    have hyx : y - x = 0 := by
      refine htriv (y - x) fun i hiT => ?_
      have htight : MQ.mulVec x i = (rhs i : ℚ) := (Finset.mem_filter.mp hiT).right
      have hmid_vec : MQ.mulVec x i = (1 / 2 : ℚ) * (MQ.mulVec y i + MQ.mulVec z i) := by
        have hx_eq : x = (1 / 2 : ℚ) • (y + z) := funext hmid
        rw [hx_eq, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hy_eq : MQ.mulVec y i = (rhs i : ℚ) := by linarith [hy i, hz i, htight, hmid_vec]
      rw [Matrix.mulVec_sub, Pi.sub_apply, hy_eq, htight, sub_self]
    have hy_eq_x : y = x := sub_eq_zero.mp hyx
    refine ⟨hy_eq_x, funext fun j => ?_⟩
    have hm := hmid j
    have hyj : y j = x j := congrFun hy_eq_x j
    linarith
termination_by (Finset.univ \ (Finset.univ.filter fun i =>
  (M.map (Int.cast : ℤ → ℚ)).mulVec x i = (rhs i : ℚ))).card

private def boxSysMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (BoxRowIdx m n) (Fin n) ℤ :=
  Matrix.fromRows (Matrix.fromRows A (-A)) (Matrix.fromRows 1 (-1))

private def boxSysRhs {m n : ℕ} (l u : Fin n → ℤ) (c d : Fin m → ℤ) :
    BoxRowIdx m n → ℤ :=
  Sum.elim (Sum.elim d (-c)) (Sum.elim u (-l))

private theorem boxSysMat_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) : _root_.Matrix.IsTotallyUnimodular (boxSysMat A) := by
  have hAm := (isTotallyUnimodular_iff_mathlib_priv A).mp hTU
  have hAA : _root_.Matrix.IsTotallyUnimodular (Matrix.fromRows A A) := by
    have heq : Matrix.fromRows A A = A.submatrix (Sum.elim id id) id := by
      ext (i | i) j <;> rfl
    rw [heq]
    exact hAm.submatrix _ _
  have hAA11 :
      _root_.Matrix.IsTotallyUnimodular
        (Matrix.fromRows (Matrix.fromRows (Matrix.fromRows A A) 1) 1) :=
    hAA.fromRows_one.fromRows_one
  let eRow : BoxRowIdx m n ≃ (((Fin m ⊕ Fin m) ⊕ Fin n) ⊕ Fin n) :=
    (Equiv.sumAssoc (Fin m ⊕ Fin m) (Fin n) (Fin n)).symm
  let M₀ := (Matrix.fromRows (Matrix.fromRows (Matrix.fromRows A A) 1) 1).submatrix eRow id
  have hM₀ : _root_.Matrix.IsTotallyUnimodular M₀ := hAA11.submatrix eRow id
  let sgn : BoxRowIdx m n → ℤ :=
    Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (Sum.elim (fun _ => 1) (fun _ => -1))
  have hsgn : ∀ r, IsTriSign (sgn r) := by
    rintro ((_ | _) | (_ | _)) <;> simp only [sgn, Sum.elim_inl, Sum.elim_inr, IsTriSign,
      true_or, or_true]
  have hbox_eq : boxSysMat A = fun r j => sgn r * M₀ r j := by
    ext ((i | i) | (j₁ | j₁)) j <;>
      simp only [boxSysMat, M₀, eRow, sgn, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
        Equiv.sumAssoc_symm_apply_inr_inr, Sum.elim_inl, Sum.elim_inr, id_eq, Matrix.neg_apply,
        one_mul, neg_one_mul]
  rw [hbox_eq]
  intro k r c hr hc
  refine (isTriSign_iff_range_signType _).mp ?_
  have hsub : Matrix.submatrix (fun r₀ j => sgn r₀ * M₀ r₀ j) r c =
      Matrix.of fun a b : Fin k => sgn (r a) * (M₀.submatrix r c) a b := rfl
  rw [hsub, Matrix.det_mul_column]
  exact isTriSign_mul (isTriSign_prod_fin (fun a => sgn (r a)) fun a => hsgn (r a))
    ((isTriSign_iff_range_signType _).mpr (hM₀ k r c hr hc))

private theorem inSys_boxSys_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) :
    inSys (boxSysMat A) (boxSysRhs l u c d) x ↔
      (∀ j : Fin n, (l j : ℚ) ≤ x j ∧ x j ≤ (u j : ℚ)) ∧
        ∀ i : Fin m,
          (c i : ℚ) ≤ (A.map (Int.cast : ℤ → ℚ)).mulVec x i ∧
          (A.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (d i : ℚ) := by
  have h_rr : ∀ j : Fin n,
      ((boxSysMat A).map (Int.cast : ℤ → ℚ)).mulVec x (Sum.inr (Sum.inr j)) = -x j := by
    intro j
    simp only [boxSysMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
      Matrix.neg_apply, Matrix.one_apply, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have h_rl : ∀ j : Fin n,
      ((boxSysMat A).map (Int.cast : ℤ → ℚ)).mulVec x (Sum.inr (Sum.inl j)) = x j := by
    intro j
    simp only [boxSysMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h_lr : ∀ i : Fin m,
      ((boxSysMat A).map (Int.cast : ℤ → ℚ)).mulVec x (Sum.inl (Sum.inr i)) =
        -(A.map (Int.cast : ℤ → ℚ)).mulVec x i := by
    intro i
    simp only [boxSysMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  have h_ll : ∀ i : Fin m,
      ((boxSysMat A).map (Int.cast : ℤ → ℚ)).mulVec x (Sum.inl (Sum.inl i)) =
        (A.map (Int.cast : ℤ → ℚ)).mulVec x i := by
    intro i
    rfl
  constructor
  · intro h
    refine ⟨fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · have hj := h (Sum.inr (Sum.inr j))
      rw [h_rr j] at hj
      simp only [boxSysRhs, Sum.elim_inr, Pi.neg_apply, Int.cast_neg] at hj
      linarith
    · have hj := h (Sum.inr (Sum.inl j))
      rw [h_rl j] at hj
      simpa only [boxSysRhs, Sum.elim_inr, Sum.elim_inl] using hj
    · have hi := h (Sum.inl (Sum.inr i))
      rw [h_lr i] at hi
      simp only [boxSysRhs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg] at hi
      linarith
    · have hi := h (Sum.inl (Sum.inl i))
      rw [h_ll i] at hi
      simpa only [boxSysRhs, Sum.elim_inl] using hi
  · rintro ⟨hlu, hcd⟩ ((i | i) | (j | j))
    · rw [h_ll i]
      simpa only [boxSysRhs, Sum.elim_inl] using (hcd i).right
    · rw [h_lr i]
      simp only [boxSysRhs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg]
      linarith [(hcd i).left]
    · rw [h_rl j]
      simpa only [boxSysRhs, Sum.elim_inr, Sum.elim_inl] using (hlu j).right
    · rw [h_rr j]
      simp only [boxSysRhs, Sum.elim_inr, Pi.neg_apply, Int.cast_neg]
      linarith [(hlu j).left]

private theorem exists_int_box_of_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) (l u : Fin n → ℤ) (c d : Fin m → ℤ)
    (hfeas : ∃ x : Fin n → ℚ,
      (∀ j : Fin n, (l j : ℚ) ≤ x j ∧ x j ≤ (u j : ℚ)) ∧
        ∀ i : Fin m,
          (c i : ℚ) ≤ (A.map (Int.cast : ℤ → ℚ)).mulVec x i ∧
          (A.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (d i : ℚ)) :
    ∃ z : Fin n → ℤ,
      (∀ j : Fin n, (l j : ℚ) ≤ (z j : ℚ) ∧ (z j : ℚ) ≤ (u j : ℚ)) ∧
        ∀ i : Fin m,
          (c i : ℚ) ≤ (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j => (z j : ℚ)) i ∧
          (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j => (z j : ℚ)) i ≤ (d i : ℚ) := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hx₀_sys : inSys (boxSysMat A) (boxSysRhs l u c d) x₀ :=
    (inSys_boxSys_iff A l u c d x₀).mpr hx₀
  have hbd : ∀ y : Fin n → ℚ, inSys (boxSysMat A) (boxSysRhs l u c d) y →
      ∀ j : Fin n, y j ≤ (u j : ℚ) :=
    fun y hy j => (((inSys_boxSys_iff A l u c d y).mp hy).left j).right
  obtain ⟨x_ext, hext⟩ :=
    exists_sys_extreme_of_bounded (boxSysMat A) (boxSysRhs l u c d)
      (fun j => (u j : ℚ)) hbd hx₀_sys
  have hint := sys_extreme_integral_of_tu (boxSysMat_tu hTU) hext
  choose z hz using hint
  refine ⟨z, ?_⟩
  simp_rw [← hz]
  exact (inSys_boxSys_iff A l u c d x_ext).mp hext.left

/-! ### 2. Ghouila-Houri (1962) equitable bicoloring `iff` & Camion (1965) Eulerian `iff` -/

private theorem ghouila_houri_row_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsTotallyUnimodular A ↔
      ∀ R : Finset (Fin m), ∃ s : Fin m → ℤ,
        (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
        ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j) := by
  constructor
  · intro hTU R
    let e := R.orderEmbOfFin rfl
    let o := R.orderIsoOfFin rfl
    let B : Matrix (Fin n) (Fin R.card) ℤ := fun j a => A (e a) j
    have hB_tu : IsTotallyUnimodular B := by
      have hsub := (isTotallyUnimodular_closure_and_pivot A).right.left hTU e id
      exact (isTotallyUnimodular_closure_and_pivot (A.submatrix e id)).left.mpr hsub
    let σ : Fin n → ℤ := fun j => ∑ a : Fin R.card, B j a
    let l : Fin R.card → ℤ := fun _ => 0
    let u : Fin R.card → ℤ := fun _ => 1
    let c : Fin n → ℤ := fun j => σ j / 2
    let d : Fin n → ℤ := fun j => σ j / 2 + σ j % 2
    have hfeas : ∃ y : Fin R.card → ℚ,
        (∀ a, (l a : ℚ) ≤ y a ∧ y a ≤ (u a : ℚ)) ∧
          ∀ j, (c j : ℚ) ≤ (B.map (Int.cast : ℤ → ℚ)).mulVec y j ∧
            (B.map (Int.cast : ℤ → ℚ)).mulVec y j ≤ (d j : ℚ) := by
      refine ⟨fun _ => (1 / 2 : ℚ), fun _ => ?_, fun j => ?_⟩
      · simp only [l, u, Int.cast_zero, Int.cast_one]
        constructor <;> norm_num
      · have hmv : (B.map (Int.cast : ℤ → ℚ)).mulVec (fun _ => (1 / 2 : ℚ)) j =
            (1 / 2 : ℚ) * (σ j : ℚ) := by
          simp only [σ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hmv]
        have hc_le : 2 * c j ≤ σ j := by dsimp only [c]; omega
        have hd_ge : σ j ≤ 2 * d j := by dsimp only [d]; omega
        have hc_q : (2 : ℚ) * (c j : ℚ) ≤ (σ j : ℚ) := by exact_mod_cast hc_le
        have hd_q : (σ j : ℚ) ≤ (2 : ℚ) * (d j : ℚ) := by exact_mod_cast hd_ge
        constructor <;> linarith
    obtain ⟨z, hz_lu, hz_cd⟩ := exists_int_box_of_tu hB_tu l u c d hfeas
    let s : Fin m → ℤ := fun i =>
      if hi : i ∈ R then 2 * z (o.symm ⟨i, hi⟩) - 1 else 0
    have hs_on_e : ∀ a : Fin R.card, s (e a) = 2 * z a - 1 := by
      intro a
      have hmem : e a ∈ R := Finset.orderEmbOfFin_mem R rfl a
      dsimp only [s]
      split_ifs
      have ho : (⟨e a, hmem⟩ : R) = o a := rfl
      rw [ho, o.symm_apply_apply]
    have hs_off : ∀ i ∉ R, s i = 0 := by
      intro i hiR
      dsimp only [s]
      split_ifs
      rfl
    refine ⟨s, ?_, hs_off, ?_⟩
    · intro i hiR
      dsimp only [s]
      split_ifs
      let a := o.symm ⟨i, hiR⟩
      have hz0 : 0 ≤ z a := by exact_mod_cast (hz_lu a).left
      have hz1 : z a ≤ 1 := by exact_mod_cast (hz_lu a).right
      dsimp only [a] at hz0 hz1
      omega
    · intro j
      have hsum_R : ∑ i : Fin m, s i * A i j = ∑ i ∈ R, s i * A i j :=
        (Finset.sum_subset (Finset.subset_univ R) fun i _ hiR => by
          rw [hs_off i hiR, zero_mul]).symm
      have himg : R = Finset.univ.image e := by
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Finset.range_orderEmbOfFin]
      have hsum_e : ∑ i ∈ R, s i * A i j = ∑ a : Fin R.card, (2 * z a - 1) * B j a := by
        conv_lhs => rw [himg]
        rw [Finset.sum_image fun a _ b _ hab => e.injective hab]
        exact Finset.sum_congr rfl fun a _ => by rw [hs_on_e a]
      have hsum_alg : ∑ a : Fin R.card, (2 * z a - 1) * B j a =
          2 * (∑ a : Fin R.card, B j a * z a) - σ j := by
        simp only [σ]
        calc
          ∑ a : Fin R.card, (2 * z a - 1) * B j a =
              ∑ a : Fin R.card, (2 * (B j a * z a) - B j a) :=
            Finset.sum_congr rfl fun a _ => by ring
          _ = 2 * (∑ a : Fin R.card, B j a * z a) - ∑ a : Fin R.card, B j a := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hBz_eq : ((∑ a : Fin R.card, B j a * z a : ℤ) : ℚ) =
          (B.map (Int.cast : ℤ → ℚ)).mulVec (fun a => (z a : ℚ)) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      have hcz : c j ≤ ∑ a : Fin R.card, B j a * z a := by
        exact_mod_cast (hBz_eq ▸ (hz_cd j).left)
      have hdz : ∑ a : Fin R.card, B j a * z a ≤ d j := by
        exact_mod_cast (hBz_eq ▸ (hz_cd j).right)
      rw [hsum_R, hsum_e, hsum_alg, isTriSign_iff_abs_le_one, abs_le]
      dsimp only [c, d] at hcz hdz
      omega
  · intro hGH k
    induction k with
    | zero =>
      intro r c _ _
      rw [Matrix.det_fin_zero]
      exact Or.inr (Or.inr rfl)
    | succ k ih =>
      intro r c hr hc
      let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix r c
      by_cases hd0 : M.det = 0
      · rw [hd0]
        exact Or.inr (Or.inl rfl)
      let u : Fin (k + 1) → ℤ := fun a => M.adjugate 0 a
      have hu_tri : ∀ a : Fin (k + 1), IsTriSign (u a) := by
        intro a
        dsimp only [u]
        rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
        have hpow : IsTriSign ((-1 : ℤ) ^ ((a : ℕ) + (0 : ℕ))) := by
          rw [isTriSign_iff_abs_le_one, abs_pow, abs_neg, abs_one, one_pow]
        have hmin : IsTriSign (M.submatrix a.succAbove (0 : Fin (k + 1)).succAbove).det := by
          rw [Matrix.submatrix_submatrix]
          exact ih (r ∘ a.succAbove) (c ∘ (0 : Fin (k + 1)).succAbove)
            (hr.comp Fin.succAbove_right_injective)
            (hc.comp Fin.succAbove_right_injective)
        exact isTriSign_mul hpow hmin
      have huM : ∀ b : Fin (k + 1), ∑ a : Fin (k + 1), u a * M a b =
          if (0 : Fin (k + 1)) = b then M.det else 0 := by
        intro b
        have hadj := congrArg (fun X => X 0 b) (Matrix.adjugate_mul M)
        simpa only [u, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero] using hadj
      let U : Finset (Fin (k + 1)) := Finset.univ.filter fun a => u a ≠ 0
      let R : Finset (Fin m) := U.image r
      obtain ⟨s, hs_on, hs_off, hs_tri⟩ := hGH R
      let v : Fin (k + 1) → ℤ := fun a => s (r a)
      have hv_on : ∀ a : Fin (k + 1), u a ≠ 0 → v a = 1 ∨ v a = -1 := by
        intro a hua
        exact hs_on (r a)
          (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hua⟩, rfl⟩)
      have hv_off : ∀ a : Fin (k + 1), u a = 0 → v a = 0 := by
        intro a hua
        refine hs_off (r a) fun hmem => ?_
        obtain ⟨a', ha'U, ha'eq⟩ := Finset.mem_image.mp hmem
        rw [← hr ha'eq] at hua
        exact (Finset.mem_filter.mp ha'U).right hua
      have hvM_eq : ∀ b : Fin (k + 1),
          ∑ a : Fin (k + 1), v a * M a b = ∑ i : Fin m, s i * A i (c b) := by
        intro b
        have hsub : R ⊆ Finset.univ.image r := Finset.image_subset_image (Finset.subset_univ U)
        have hsum_img :
            ∑ i : Fin m, s i * A i (c b) = ∑ i ∈ Finset.univ.image r, s i * A i (c b) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi_img => ?_).symm
          rw [hs_off i (fun hiR => hi_img (hsub hiR)), zero_mul]
        rw [hsum_img, Finset.sum_image fun a₁ _ a₂ _ h => hr h]
        rfl
      have hvM_zero : ∀ b : Fin (k + 1), b ≠ 0 → ∑ a : Fin (k + 1), v a * M a b = 0 := by
        intro b hb0
        have htri_b : IsTriSign (∑ a : Fin (k + 1), v a * M a b) := by
          rw [hvM_eq b]
          exact hs_tri (c b)
        have hdvd_diff : (2 : ℤ) ∣ ∑ a : Fin (k + 1), (v a - u a) * M a b := by
          refine Finset.dvd_sum fun a _ => ?_
          by_cases hua : u a = 0
          · rw [hua, hv_off a hua, sub_self, zero_mul]
            exact dvd_zero 2
          · have hut := hu_tri a
            have hvt := hv_on a hua
            have hdvd2 : (2 : ℤ) ∣ v a - u a := by
              rcases hut with hu1 | hu0 | hu1
              · rcases hvt with hv1 | hv1 <;> rw [hu1, hv1] <;> omega
              · exact absurd hu0 hua
              · rcases hvt with hv1 | hv1 <;> rw [hu1, hv1] <;> omega
            exact dvd_mul_of_dvd_left hdvd2 (M a b)
        have hu_zero : ∑ a : Fin (k + 1), u a * M a b = 0 := by
          rw [huM b]
          simp only [Ne.symm hb0, ↓reduceIte]
        have hdvd_v : (2 : ℤ) ∣ ∑ a : Fin (k + 1), v a * M a b := by
          have heq : ∑ a : Fin (k + 1), v a * M a b =
              ∑ a : Fin (k + 1), (v a - u a) * M a b + ∑ a : Fin (k + 1), u a * M a b := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [heq, hu_zero, add_zero]
          exact hdvd_diff
        rcases htri_b with h | h | h
        · exfalso; rw [h] at hdvd_v; omega
        · exact h
        · exfalso; rw [h] at hdvd_v; omega
      let ε : ℤ := ∑ a : Fin (k + 1), v a * M a 0
      have hε_tri : IsTriSign ε := by
        dsimp only [ε]
        rw [hvM_eq 0]
        exact hs_tri (c 0)
      have hv_vecMul : Matrix.vecMul v M = fun b => if (0 : Fin (k + 1)) = b then ε else 0 := by
        funext b
        by_cases hb0 : b = 0
        · subst hb0
          simp only [Matrix.vecMul, dotProduct, ↓reduceIte, ε]
        · have h0b : (0 : Fin (k + 1)) ≠ b := Ne.symm hb0
          simp only [Matrix.vecMul, dotProduct, h0b, ↓reduceIte]
          exact hvM_zero b hb0
      have hv_adj : ∀ a : Fin (k + 1), M.det * v a = ε * u a := by
        intro a
        have h1 : (Matrix.vecMul (Matrix.vecMul v M) M.adjugate) a = M.det * v a := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
            Pi.smul_apply, smul_eq_mul]
        rw [hv_vecMul] at h1
        simp only [Matrix.vecMul, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte] at h1
        exact h1.symm
      have hu_exists : ∃ a₀ : Fin (k + 1), u a₀ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hd_eq := huM 0
        simp only [↓reduceIte, hall0, zero_mul, Finset.sum_const_zero] at hd_eq
        exact hd0 hd_eq.symm
      obtain ⟨a₀, ha₀⟩ := hu_exists
      have hv_sq : v a₀ * v a₀ = 1 := by
        rcases hv_on a₀ ha₀ with h | h <;> rw [h] <;> ring
      have hd_prod : M.det = v a₀ * ε * u a₀ := by
        calc
          M.det = M.det * (v a₀ * v a₀) := by rw [hv_sq, mul_one]
          _ = (M.det * v a₀) * v a₀ := by ring
          _ = (ε * u a₀) * v a₀ := by rw [hv_adj a₀]
          _ = v a₀ * ε * u a₀ := by ring
      have hv_tri : IsTriSign (v a₀) := by
        rcases hv_on a₀ ha₀ with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      rw [hd_prod]
      exact isTriSign_mul (isTriSign_mul hv_tri hε_tri) (hu_tri a₀)

/-- A. Ghouila-Houri's (1962) equitable bicoloring theorem (`iff`, both row and column forms):
`A` is totally unimodular iff every subset of rows (resp. columns) admits a `{+1, -1}`-signing
whose signed sum lies in `{-1, 0, 1}` in every coordinate. -/
theorem ghouila_houri_equitable_signing_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔
      ∀ R : Finset (Fin m), ∃ s : Fin m → ℤ,
        (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
        ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j)) ∧
    (IsTotallyUnimodular A ↔
      ∀ C : Finset (Fin n), ∃ t : Fin n → ℤ,
        (∀ j ∈ C, t j = 1 ∨ t j = -1) ∧ (∀ j ∉ C, t j = 0) ∧
        ∀ i : Fin m, IsTriSign (∑ j : Fin n, A i j * t j)) := by
  refine ⟨ghouila_houri_row_iff A, ?_⟩
  rw [← (isTotallyUnimodular_closure_and_pivot A).left, ghouila_houri_row_iff A.transpose]
  constructor
  · intro h C
    obtain ⟨t, ht_on, ht_off, ht_tri⟩ := h C
    refine ⟨t, ht_on, ht_off, fun i => ?_⟩
    have heq : ∑ j : Fin n, A i j * t j = ∑ j : Fin n, t j * A.transpose j i :=
      Finset.sum_congr rfl fun j _ => mul_comm (A i j) (t j)
    rw [heq]
    exact ht_tri i
  · intro h C
    obtain ⟨t, ht_on, ht_off, ht_tri⟩ := h C
    refine ⟨t, ht_on, ht_off, fun i => ?_⟩
    have heq : ∑ j : Fin n, t j * A.transpose j i = ∑ j : Fin n, A i j * t j :=
      Finset.sum_congr rfl fun j _ => mul_comm (t j) (A i j)
    rw [heq]
    exact ht_tri i

private theorem gomory_camion_det_two :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ),
      (∀ i j : Fin k, IsTriSign (M i j)) →
      ¬ IsTriSign M.det →
      (∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
        Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det) →
      2 ≤ k ∧ (M.det = 2 ∨ M.det = -2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M hent hdet hproper
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k'
      · exfalso
        apply hdet
        rw [Matrix.det_fin_zero]
        exact Or.inr (Or.inr rfl)
      · exfalso
        apply hdet
        rw [Matrix.det_fin_one]
        exact hent 0 0
      · omega
    refine ⟨hk2, ?_⟩
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      rw [Matrix.det_fin_two] at hdet ⊢
      have hp1 := isTriSign_mul (hent 0 0) (hent 1 1)
      have hp2 := isTriSign_mul (hent 0 1) (hent 1 0)
      rw [isTriSign_iff_abs_le_one, abs_le] at hp1 hp2 hdet
      omega
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hM_nz : ∃ i₀ j₀ : Fin (k' + 1), M i₀ j₀ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hM0 : M = 0 := by ext i j; exact hall0 i j
        apply hdet
        rw [hM0, Matrix.det_zero]
        exact Or.inr (Or.inl rfl)
      obtain ⟨i₀, j₀, hij₀⟩ := hM_nz
      have hp : M i₀ j₀ = 1 ∨ M i₀ j₀ = -1 := by
        rcases hent i₀ j₀ with h | h | h
        · exact Or.inr h
        · exact absurd h hij₀
        · exact Or.inl h
      let σ := Equiv.swap (0 : Fin (k' + 1)) i₀
      let τ := Equiv.swap (0 : Fin (k' + 1)) j₀
      let r' : Fin k' → Fin (k' + 1) := fun a => σ a.succ
      let c' : Fin k' → Fin (k' + 1) := fun b => τ b.succ
      have hr'_ne : ∀ a, r' a ≠ i₀ := by
        intro a ha
        have heq : σ a.succ = σ 0 := by simpa only [r', σ, Equiv.swap_apply_left] using ha
        exact Fin.succ_ne_zero a (σ.injective heq)
      have hc'_ne : ∀ b, c' b ≠ j₀ := by
        intro b hb
        have heq : τ b.succ = τ 0 := by simpa only [c', τ, Equiv.swap_apply_left] using hb
        exact Fin.succ_ne_zero b (τ.injective heq)
      have hr_cons : (σ : Fin (k' + 1) → Fin (k' + 1)) = Fin.cons i₀ r' :=
        funext (Fin.cases (Equiv.swap_apply_left 0 i₀) fun _ => rfl)
      have hc_cons : (τ : Fin (k' + 1) → Fin (k' + 1)) = Fin.cons j₀ c' :=
        funext (Fin.cases (Equiv.swap_apply_left 0 j₀) fun _ => rfl)
      let S : Matrix (Fin k') (Fin k') ℤ := (tuPivot M i₀ j₀).submatrix r' c'
      have habs_det : |M.det| = |S.det| := by
        rw [← Matrix.abs_det_submatrix_equiv_equiv σ τ M, hr_cons, hc_cons,
          det_cons_tuPivot M i₀ j₀ hp r' c' hr'_ne hc'_ne, abs_mul]
        have hp_abs : |M i₀ j₀| = 1 := by rcases hp with h | h <;> rw [h] <;> norm_num
        rw [hp_abs, one_mul]
      have hS_not_tri : ¬ IsTriSign S.det := by
        rw [isTriSign_iff_abs_le_one, ← habs_det, ← isTriSign_iff_abs_le_one]
        exact hdet
      have hS_proper : ∀ (t : ℕ), t < k' → ∀ (ra cb : Fin t → Fin k'),
          Function.Injective ra → Function.Injective cb → IsTriSign (S.submatrix ra cb).det := by
        intro t ht ra cb hra hcb
        have hr_inj : Function.Injective (Fin.cons i₀ (r' ∘ ra)) :=
          fin_cons_injective (fun x => hr'_ne (ra x))
            ((σ.injective.comp Fin.strictMono_succ.injective).comp hra)
        have hc_inj : Function.Injective (Fin.cons j₀ (c' ∘ cb)) :=
          fin_cons_injective (fun x => hc'_ne (cb x))
            ((τ.injective.comp Fin.strictMono_succ.injective).comp hcb)
        have hrel := det_cons_tuPivot M i₀ j₀ hp (r' ∘ ra) (c' ∘ cb)
          (fun x => hr'_ne (ra x)) (fun x => hc'_ne (cb x))
        rw [Matrix.submatrix_submatrix, isTriSign_iff_abs_le_one]
        have hp_abs : |M i₀ j₀| = 1 := by rcases hp with h | h <;> rw [h] <;> norm_num
        have hbig := (isTriSign_iff_abs_le_one _).mp
          (hproper (t + 1) (Nat.add_lt_add_right ht 1) _ _ hr_inj hc_inj)
        rw [hrel, abs_mul, hp_abs, one_mul] at hbig
        exact hbig
      have hS_ent : ∀ a b : Fin k', IsTriSign (S a b) := by
        intro a b
        have h1 : S a b = (S.submatrix (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)).det := by
          rw [Matrix.det_fin_one, Matrix.submatrix_apply]
        rw [h1]
        exact hS_proper 1 (by omega) _ _
          (fun x y _ => Subsingleton.elim x y) (fun x y _ => Subsingleton.elim x y)
      have hS_two := (ih k' (Nat.lt_succ_self k') S hS_ent hS_not_tri hS_proper).right
      have habs2 : |M.det| = 2 := by
        rw [habs_det]
        rcases hS_two with h | h <;> rw [h] <;> norm_num
      exact abs_eq (by norm_num) |>.mp habs2

private def extendOrderIso {m : ℕ} (S : Finset (Fin m)) (g : Fin S.card → ℤ) (i : Fin m) : ℤ :=
  if hi : i ∈ S then g ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

private theorem extendOrderIso_on_emb {m : ℕ} (S : Finset (Fin m)) (g : Fin S.card → ℤ)
    (x : Fin S.card) :
    extendOrderIso S g (S.orderEmbOfFin rfl x) = g x := by
  have hmem : S.orderEmbOfFin rfl x ∈ S := Finset.orderEmbOfFin_mem S rfl x
  dsimp only [extendOrderIso]
  split_ifs
  have ho : (⟨S.orderEmbOfFin rfl x, hmem⟩ : S) = S.orderIsoOfFin rfl x := rfl
  rw [ho, (S.orderIsoOfFin rfl).symm_apply_apply]

private theorem extendOrderIso_off {m : ℕ} (S : Finset (Fin m)) (g : Fin S.card → ℤ)
    {i : Fin m} (hi : i ∉ S) : extendOrderIso S g i = 0 := by
  dsimp only [extendOrderIso]
  split_ifs
  rfl

private theorem sum_extendOrderIso_mul {m : ℕ} (S : Finset (Fin m)) (g : Fin S.card → ℤ)
    (w : Fin m → ℤ) :
    ∑ i : Fin m, extendOrderIso S g i * w i =
      ∑ x : Fin S.card, g x * w (S.orderEmbOfFin rfl x) := by
  let e := S.orderEmbOfFin rfl
  let s : Fin m → ℤ := extendOrderIso S g
  have hsub : ∑ i : Fin m, s i * w i = ∑ i ∈ S, s i * w i :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => by
      dsimp only [s]
      rw [extendOrderIso_off S g hiS, zero_mul]).symm
  have himg : S = Finset.univ.image e := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]
  change ∑ i : Fin m, s i * w i = _
  rw [hsub]
  conv_lhs => rw [himg]
  rw [Finset.sum_image fun x _ y _ hxy => e.injective hxy]
  exact Finset.sum_congr rfl fun x _ => by dsimp only [s, e]; rw [extendOrderIso_on_emb S g x]

private theorem even_sum_of_pm_dot_zero {k : ℕ} (u v : Fin k → ℤ)
    (hu : ∀ i : Fin k, u i = 1 ∨ u i = -1) (h0 : ∑ i : Fin k, u i * v i = 0) :
    Even (∑ i : Fin k, v i) := by
  have heq : ∑ i : Fin k, v i = ∑ i : Fin k, (1 - u i) * v i := by
    calc
      ∑ i : Fin k, v i = ∑ i : Fin k, v i - ∑ i : Fin k, u i * v i := by rw [h0, sub_zero]
      _ = ∑ i : Fin k, (1 - u i) * v i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
  rw [heq, even_iff_two_dvd]
  refine Finset.dvd_sum fun i _ => ?_
  have hd2 : (2 : ℤ) ∣ 1 - u i := by
    rcases hu i with h1 | hm1
    · rw [h1]; omega
    · rw [hm1]; omega
  exact dvd_mul_of_dvd_left hd2 (v i)

/-- R. E. Gomory and P. Camion's (1965) minimal non-totally-unimodular obstruction theorem: if
`M : Matrix (Fin k) (Fin k) ℤ` has entries in `{-1, 0, 1}`, `¬ IsTriSign M.det`, and every proper
square minor lies in `{-1, 0, 1}`, then `2 ≤ k`, `M.det = ±2`, every adjugate cofactor lies in
`{1, -1}`, all row and column sums are even, and the total entry sum satisfies `∑∑ M i j % 4 = 2`
(hence is not divisible by `4`). -/
theorem gomory_camion_minimal_nonTU_structure {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (hent : ∀ i j : Fin k, IsTriSign (M i j))
    (hdet : ¬ IsTriSign M.det)
    (hproper : ∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
      Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det) :
    2 ≤ k ∧
    (M.det = 2 ∨ M.det = -2) ∧
    (∀ i j : Fin k, M.adjugate i j = 1 ∨ M.adjugate i j = -1) ∧
    (∀ i : Fin k, Even (∑ j : Fin k, M i j)) ∧
    (∀ j : Fin k, Even (∑ i : Fin k, M i j)) ∧
    (∑ i : Fin k, ∑ j : Fin k, M i j) % 4 = 2 ∧
    ¬ ((4 : ℤ) ∣ ∑ i : Fin k, ∑ j : Fin k, M i j) := by
  obtain ⟨hk2, hdet2⟩ := gomory_camion_det_two k M hent hdet hproper
  have hadj_pm : ∀ i₀ j₀ : Fin k, M.adjugate i₀ j₀ = 1 ∨ M.adjugate i₀ j₀ = -1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hadj_tri : ∀ i₀ j₀ : Fin (k' + 1), IsTriSign (M.adjugate i₀ j₀) := by
      intro i₀ j₀
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      have hpow : IsTriSign ((-1 : ℤ) ^ ((j₀ : ℕ) + (i₀ : ℕ))) := by
        rw [isTriSign_iff_abs_le_one, abs_pow, abs_neg, abs_one, one_pow]
      exact isTriSign_mul hpow (hproper k' (Nat.lt_succ_self k') j₀.succAbove i₀.succAbove
        Fin.succAbove_right_injective Fin.succAbove_right_injective)
    intro i₀ j₀
    by_cases h0 : M.adjugate i₀ j₀ = 0
    · exfalso
      let u : Fin (k' + 1) → ℤ := fun a => M.adjugate i₀ a
      let U : Finset (Fin (k' + 1)) := Finset.univ.filter fun a => u a ≠ 0
      have hj₀_not_U : j₀ ∉ U := by
        simp only [U, u, Finset.mem_filter, Finset.mem_univ, true_and, not_not, h0]
      have hU_lt : U.card < k' + 1 := by
        calc
          U.card < (insert j₀ U).card := Finset.card_lt_card (Finset.ssubset_insert hj₀_not_U)
          _ ≤ (Finset.univ : Finset (Fin (k' + 1))).card := Finset.card_le_univ _
          _ = k' + 1 := Fintype.card_fin (k' + 1)
      let eU := U.orderEmbOfFin rfl
      let N : Matrix (Fin U.card) (Fin (k' + 1)) ℤ := M.submatrix eU id
      have hN_tu : IsTotallyUnimodular N := by
        intro t ra cb hra hcb
        have ht_le : t ≤ U.card := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ra hra
        rw [Matrix.submatrix_submatrix]
        exact hproper t (lt_of_le_of_lt ht_le hU_lt) (eU ∘ ra) cb
          (eU.injective.comp hra) hcb
      obtain ⟨sU, hsU_on, _, hsU_tri⟩ :=
        (ghouila_houri_equitable_signing_iff N).left.mp hN_tu Finset.univ
      let s : Fin (k' + 1) → ℤ := extendOrderIso U sU
      have hs_on_eU : ∀ x : Fin U.card, s (eU x) = sU x := extendOrderIso_on_emb U sU
      have hs_off_U : ∀ a ∉ U, s a = 0 := fun _ ha => extendOrderIso_off U sU ha
      have hsM_eq : ∀ b : Fin (k' + 1),
          ∑ a : Fin (k' + 1), s a * M a b = ∑ x : Fin U.card, sU x * N x b := fun b =>
        sum_extendOrderIso_mul U sU fun a => M a b
      have hsM_zero : ∀ b : Fin (k' + 1), ∑ a : Fin (k' + 1), s a * M a b = 0 := by
        intro b
        have htri : IsTriSign (∑ a : Fin (k' + 1), s a * M a b) := by
          rw [hsM_eq b]
          exact hsU_tri b
        have huM_b : ∑ a : Fin (k' + 1), u a * M a b = if i₀ = b then M.det else 0 := by
          have hadj := congrArg (fun X => X i₀ b) (Matrix.adjugate_mul M)
          simpa only [u, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero] using hadj
        have hdvd_diff : (2 : ℤ) ∣ ∑ a : Fin (k' + 1), (s a - u a) * M a b := by
          refine Finset.dvd_sum fun a _ => ?_
          by_cases haU : a ∈ U
          · obtain ⟨x, rfl⟩ : ∃ x : Fin U.card, eU x = a := by
              have hm : a ∈ Set.range eU := by rwa [Finset.range_orderEmbOfFin]
              exact hm
            rw [hs_on_eU x]
            have hux_nz : u (eU x) ≠ 0 := (Finset.mem_filter.mp haU).right
            have hux_tri : IsTriSign (u (eU x)) := hadj_tri i₀ (eU x)
            have hsx_pm := hsU_on x (Finset.mem_univ x)
            have hd2 : (2 : ℤ) ∣ sU x - u (eU x) := by
              rcases hux_tri with hu1 | hu0 | hu1
              · rcases hsx_pm with hs1 | hs1 <;> rw [hu1, hs1] <;> omega
              · exact absurd hu0 hux_nz
              · rcases hsx_pm with hs1 | hs1 <;> rw [hu1, hs1] <;> omega
            exact dvd_mul_of_dvd_left hd2 _
          · have hu0 : u a = 0 := by
              by_contra hnz
              exact haU (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnz⟩)
            rw [hs_off_U a haU, hu0, sub_self, zero_mul]
            exact dvd_zero 2
        have hdvd_uM : (2 : ℤ) ∣ ∑ a : Fin (k' + 1), u a * M a b := by
          rw [huM_b]
          split_ifs
          · omega
          · exact dvd_zero 2
        have hdvd_sM : (2 : ℤ) ∣ ∑ a : Fin (k' + 1), s a * M a b := by
          have heq : ∑ a : Fin (k' + 1), s a * M a b =
              ∑ a : Fin (k' + 1), (s a - u a) * M a b + ∑ a : Fin (k' + 1), u a * M a b := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [heq]
          exact dvd_add hdvd_diff hdvd_uM
        rcases htri with h | h | h
        · exfalso; rw [h] at hdvd_sM; omega
        · exact h
        · exfalso; rw [h] at hdvd_sM; omega
      have hs_vec : Matrix.vecMul s M = 0 := funext hsM_zero
      have hdet_s : M.det • s = 0 := by
        have h1 := congrArg (fun v => Matrix.vecMul v M.adjugate) hs_vec
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
          Matrix.zero_vecMul] at h1
        exact h1
      have hdet_ne0 : M.det ≠ 0 := by omega
      have hs_zero : ∀ a : Fin (k' + 1), s a = 0 := fun a => by
        have ha := congrFun hdet_s a
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
        exact (mul_eq_zero.mp ha).resolve_left hdet_ne0
      have hu_zero : ∀ a : Fin (k' + 1), u a = 0 := by
        intro a
        by_contra hnz
        have haU : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnz⟩
        obtain ⟨x, rfl⟩ : ∃ x : Fin U.card, eU x = a := by
          have hm : a ∈ Set.range eU := by rwa [Finset.range_orderEmbOfFin]
          exact hm
        have h0x := hs_zero (eU x)
        rw [hs_on_eU x] at h0x
        rcases hsU_on x (Finset.mem_univ x) with h1 | hm1 <;> omega
      have hdet_eq0 : M.det = 0 := by
        have hadj := congrArg (fun X => X i₀ i₀) (Matrix.adjugate_mul M)
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
          mul_one] at hadj
        rw [← hadj]
        refine Finset.sum_eq_zero fun a _ => ?_
        change u a * M a i₀ = 0
        rw [hu_zero a, zero_mul]
      exact hdet_ne0 hdet_eq0
    · rcases hadj_tri i₀ j₀ with h | h | h
      · exact Or.inr h
      · exact absurd h h0
      · exact Or.inl h
  have hex_ne : ∀ x : Fin k, ∃ y : Fin k, y ≠ x := fun x => by
    refine ⟨if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun heq => ?_⟩
    have hv := congrArg Fin.val heq
    split_ifs at hv with hx0 <;> simp only at hv <;> omega
  have hcol_even : ∀ j : Fin k, Even (∑ i : Fin k, M i j) := fun j => by
    obtain ⟨i₀, hi₀_ne⟩ := hex_ne j
    have hadj0 : ∑ i : Fin k, M.adjugate i₀ i * M i j = 0 := by
      have h := congrArg (fun X => X i₀ j) (Matrix.adjugate_mul M)
      simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hi₀_ne, ↓reduceIte,
        smul_eq_mul, mul_zero] using h
    exact even_sum_of_pm_dot_zero (fun i => M.adjugate i₀ i) (fun i => M i j)
      (fun i => hadj_pm i₀ i) hadj0
  have hrow_even : ∀ i : Fin k, Even (∑ j : Fin k, M i j) := fun i => by
    obtain ⟨j₀, hj₀_ne⟩ := hex_ne i
    have hadj0 : ∑ j : Fin k, M.adjugate j j₀ * M i j = 0 := by
      have h := congrArg (fun X => X i j₀) (Matrix.mul_adjugate M)
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Ne.symm hj₀_ne,
        ↓reduceIte, smul_eq_mul, mul_zero] at h
      calc
        ∑ j : Fin k, M.adjugate j j₀ * M i j = ∑ j : Fin k, M i j * M.adjugate j j₀ :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = 0 := h
    exact even_sum_of_pm_dot_zero (fun j => M.adjugate j j₀) (fun j => M i j)
      (fun j => hadj_pm j j₀) hadj0
  let r0 : Fin k := ⟨0, by omega⟩
  have hsum_det : ∑ i : Fin k, M.adjugate r0 i * (∑ j : Fin k, M i j) = M.det := by
    calc
      ∑ i : Fin k, M.adjugate r0 i * (∑ j : Fin k, M i j) =
          ∑ j : Fin k, ∑ i : Fin k, M.adjugate r0 i * M i j := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ j : Fin k, (if r0 = j then M.det else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (fun X => X r0 j) (Matrix.adjugate_mul M)
        simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero] using h
      _ = M.det := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdvd4_diff : (4 : ℤ) ∣ (∑ i : Fin k, ∑ j : Fin k, M i j) - M.det := by
    have heq : (∑ i : Fin k, ∑ j : Fin k, M i j) - M.det =
        ∑ i : Fin k, (1 - M.adjugate r0 i) * (∑ j : Fin k, M i j) := by
      rw [← hsum_det, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    refine Finset.dvd_sum fun i _ => ?_
    have hd2_a : (2 : ℤ) ∣ 1 - M.adjugate r0 i := by
      rcases hadj_pm r0 i with h1 | hm1
      · rw [h1]; omega
      · rw [hm1]; omega
    have hd2_r : (2 : ℤ) ∣ ∑ j : Fin k, M i j := even_iff_two_dvd.mp (hrow_even i)
    simpa only [show (2 : ℤ) * 2 = 4 by norm_num] using mul_dvd_mul hd2_a hd2_r
  have hmod4 : (∑ i : Fin k, ∑ j : Fin k, M i j) % 4 = 2 := by
    obtain ⟨q, hq⟩ := hdvd4_diff
    rcases hdet2 with hd | hd <;> omega
  refine ⟨hk2, hdet2, hadj_pm, hrow_even, hcol_even, hmod4, ?_⟩
  intro hdvd4
  omega

/-- P. Camion's (1965) Eulerian submatrix criterion (`iff`): an integer matrix `A` with entries in
`{-1, 0, 1}` is totally unimodular iff every nonempty submatrix with even row sums and even column
sums has total entry sum divisible by `4`. -/
theorem camion_eulerian_submatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hent : ∀ i : Fin m, ∀ j : Fin n, IsTriSign (A i j)) :
    IsTotallyUnimodular A ↔
      ∀ (R : Finset (Fin m)) (C : Finset (Fin n)), R.Nonempty → C.Nonempty →
        (∀ i ∈ R, Even (∑ j ∈ C, A i j)) →
        (∀ j ∈ C, Even (∑ i ∈ R, A i j)) →
        (4 : ℤ) ∣ ∑ i ∈ R, ∑ j ∈ C, A i j := by
  constructor
  · intro hTU R C _ _ hrow hcol
    obtain ⟨s, hs_on, hs_off, hs_tri⟩ :=
      (ghouila_houri_equitable_signing_iff A).left.mp hTU R
    have hs_col_zero : ∀ j ∈ C, ∑ i ∈ R, s i * A i j = 0 := by
      intro j hjC
      have htri : IsTriSign (∑ i ∈ R, s i * A i j) := by
        have heq : ∑ i ∈ R, s i * A i j = ∑ i : Fin m, s i * A i j :=
          Finset.sum_subset (Finset.subset_univ R) fun i _ hiR => by rw [hs_off i hiR, zero_mul]
        rw [heq]
        exact hs_tri j
      have hdvd_diff : (2 : ℤ) ∣ ∑ i ∈ R, (1 - s i) * A i j := by
        refine Finset.dvd_sum fun i hiR => ?_
        have hd2 : (2 : ℤ) ∣ 1 - s i := by
          rcases hs_on i hiR with h1 | hm1
          · rw [h1]; omega
          · rw [hm1]; omega
        exact dvd_mul_of_dvd_left hd2 (A i j)
      have hdvd_col : (2 : ℤ) ∣ ∑ i ∈ R, A i j := even_iff_two_dvd.mp (hcol j hjC)
      have hdvd_s : (2 : ℤ) ∣ ∑ i ∈ R, s i * A i j := by
        have heq : ∑ i ∈ R, s i * A i j =
            ∑ i ∈ R, A i j - ∑ i ∈ R, (1 - s i) * A i j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact dvd_sub hdvd_col hdvd_diff
      rcases htri with h | h | h
      · exfalso; rw [h] at hdvd_s; omega
      · exact h
      · exfalso; rw [h] at hdvd_s; omega
    have hsum_zero : ∑ i ∈ R, s i * (∑ j ∈ C, A i j) = 0 := by
      calc
        ∑ i ∈ R, s i * (∑ j ∈ C, A i j) = ∑ j ∈ C, ∑ i ∈ R, s i * A i j := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun j hjC => hs_col_zero j hjC
    have heq4 : ∑ i ∈ R, ∑ j ∈ C, A i j = ∑ i ∈ R, (1 - s i) * (∑ j ∈ C, A i j) := by
      calc
        ∑ i ∈ R, ∑ j ∈ C, A i j =
            ∑ i ∈ R, ∑ j ∈ C, A i j - ∑ i ∈ R, s i * (∑ j ∈ C, A i j) := by
          rw [hsum_zero, sub_zero]
        _ = ∑ i ∈ R, (1 - s i) * (∑ j ∈ C, A i j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq4]
    refine Finset.dvd_sum fun i hiR => ?_
    have hd2_s : (2 : ℤ) ∣ 1 - s i := by
      rcases hs_on i hiR with h1 | hm1
      · rw [h1]; omega
      · rw [hm1]; omega
    have hd2_r : (2 : ℤ) ∣ ∑ j ∈ C, A i j := even_iff_two_dvd.mp (hrow i hiR)
    simpa only [show (2 : ℤ) * 2 = 4 by norm_num] using mul_dvd_mul hd2_s hd2_r
  · intro h4 k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro r c hr hc
      by_contra hnot
      let M : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
      have hM_proper : ∀ (t : ℕ), t < k → ∀ (ra cb : Fin t → Fin k),
          Function.Injective ra → Function.Injective cb → IsTriSign (M.submatrix ra cb).det := by
        intro t ht ra cb hra hcb
        rw [Matrix.submatrix_submatrix]
        exact ih t ht (r ∘ ra) (c ∘ cb) (hr.comp hra) (hc.comp hcb)
      obtain ⟨hk2, _, _, hM_row, hM_col, _, hnot4⟩ :=
        gomory_camion_minimal_nonTU_structure M (fun a b => hent (r a) (c b)) hnot hM_proper
      let R : Finset (Fin m) := Finset.univ.image r
      let C : Finset (Fin n) := Finset.univ.image c
      let a0 : Fin k := ⟨0, by omega⟩
      have hR_ne : R.Nonempty := ⟨r a0, Finset.mem_image_of_mem r (Finset.mem_univ a0)⟩
      have hC_ne : C.Nonempty := ⟨c a0, Finset.mem_image_of_mem c (Finset.mem_univ a0)⟩
      have hR_even : ∀ i ∈ R, Even (∑ j ∈ C, A i j) := by
        intro i hiR
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiR
        rw [Finset.sum_image fun b₁ _ b₂ _ hb => hc hb]
        exact hM_row a
      have hC_even : ∀ j ∈ C, Even (∑ i ∈ R, A i j) := by
        intro j hjC
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hjC
        rw [Finset.sum_image fun a₁ _ a₂ _ ha => hr ha]
        exact hM_col b
      have hdvd := h4 R C hR_ne hC_ne hR_even hC_even
      rw [Finset.sum_image fun a₁ _ a₂ _ ha => hr ha] at hdvd
      have hsum_eq : ∑ a : Fin k, ∑ j ∈ C, A (r a) j = ∑ a : Fin k, ∑ b : Fin k, M a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_image fun b₁ _ b₂ _ hb => hc hb
      rw [hsum_eq] at hdvd
      exact hnot4 hdvd

/-! ### 3. Hoffman–Kruskal (1956) integral polyhedra (`0 Real`) & canonical TU families -/

/-- Membership in the standard rational polyhedron `P(A, b) = {x ∈ ℚ^n | 0 ≤ x ∧ A x ≤ b}`. -/
@[expose] def inRatPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, 0 ≤ x j) ∧
    ∀ i : Fin m, (A.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (b i : ℚ)

/-- Extreme point of `P(A, b)`: a feasible point not equal to the midpoint of two distinct
feasible points. -/
@[expose] def IsPolyhedronExtremePt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  inRatPolyhedron A b x ∧
    ∀ y z : Fin n → ℚ, inRatPolyhedron A b y → inRatPolyhedron A b z →
      (∀ j : Fin n, x j = (1 / 2 : ℚ) * (y j + z j)) → y = x ∧ z = x

/-- Membership in the two-sided rational box polyhedron
`{x ∈ ℚ^n | l ≤ x ≤ u ∧ c ≤ A x ≤ d}`. -/
@[expose] def inRatBoxPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, (l j : ℚ) ≤ x j ∧ x j ≤ (u j : ℚ)) ∧
    ∀ i : Fin m,
      (c i : ℚ) ≤ (A.map (Int.cast : ℤ → ℚ)).mulVec x i ∧
      (A.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (d i : ℚ)

/-- Extreme point of the two-sided rational box polyhedron `inRatBoxPolyhedron A l u c d`. -/
@[expose] def IsBoxPolyhedronExtremePt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  inRatBoxPolyhedron A l u c d x ∧
    ∀ y z : Fin n → ℚ,
      inRatBoxPolyhedron A l u c d y → inRatBoxPolyhedron A l u c d z →
      (∀ j : Fin n, x j = (1 / 2 : ℚ) * (y j + z j)) → y = x ∧ z = x

/-- Predicate asserting that every coordinate of `x : Fin n → ℚ` is the cast of an integer. -/
@[expose] def IsIntegralVec {n : ℕ} (x : Fin n → ℚ) : Prop :=
  ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℚ)

private theorem std_poly_extreme_to_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hext_int : ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x) :
    IsTotallyUnimodular A := by
  intro k r c hr hc
  let M : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  by_cases hdet0 : M.det = 0
  · rw [hdet0]
    exact Or.inr (Or.inl rfl)
  let MQ : Matrix (Fin k) (Fin k) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hMQ_det : MQ.det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
  have hMQ_unit : IsUnit MQ.det :=
    isUnit_iff_ne_zero.mpr (by rw [hMQ_det]; exact Int.cast_ne_zero.mpr hdet0)
  let R_set : Finset (Fin m) := Finset.univ.image r
  let C_set : Finset (Fin n) := Finset.univ.image c
  let eR : Fin k ≃ R_set :=
    (Equiv.ofInjective r hr).trans
      (Equiv.subtypeEquivRight fun i => by
        simp only [R_set, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])
  let eC : Fin k ≃ C_set :=
    (Equiv.ofInjective c hc).trans
      (Equiv.subtypeEquivRight fun j => by
        simp only [C_set, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])
  have hinv_int : ∀ t s : Fin k, ∃ z : ℤ, MQ⁻¹ t s = (z : ℚ) := by
    intro t₀ s₀
    let v : Fin k → ℚ := fun t => MQ⁻¹ t s₀
    let w : Fin k → ℤ := fun t => max 0 ⌈-v t⌉
    let u : Fin k → ℚ := fun t => (w t : ℚ) + v t
    have hu_nonneg : ∀ t : Fin k, 0 ≤ u t := by
      intro t
      have hceil : -v t ≤ (⌈-v t⌉ : ℚ) := Int.le_ceil (-v t)
      have hmax : (⌈-v t⌉ : ℚ) ≤ (w t : ℚ) := by
        exact_mod_cast le_max_right 0 ⌈-v t⌉
      dsimp only [u]
      linarith
    have hMv : MQ.mulVec v = Pi.single s₀ 1 := by
      have hv_eq : v = MQ⁻¹.mulVec (Pi.single s₀ 1) :=
        funext fun t => by rw [Matrix.mulVec_single_one]; rfl
      rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MQ hMQ_unit, Matrix.one_mulVec]
    let bI : Fin k → ℤ := fun a => M.mulVec w a + if a = s₀ then 1 else 0
    have hMu : ∀ a : Fin k, MQ.mulVec u a = (bI a : ℚ) := by
      intro a
      have hMw : MQ.mulVec (fun t => (w t : ℚ)) a = (M.mulVec w a : ℚ) := by
        simp only [MQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      calc
        MQ.mulVec u a = MQ.mulVec ((fun t => (w t : ℚ)) + v) a := rfl
        _ = MQ.mulVec (fun t => (w t : ℚ)) a + MQ.mulVec v a := by
          rw [Matrix.mulVec_add, Pi.add_apply]
        _ = (bI a : ℚ) := by
          rw [hMw, hMv]
          simp only [bI, Pi.single_apply, eq_comm, Int.cast_add, Int.cast_ite, Int.cast_one,
            Int.cast_zero]
    let x : Fin n → ℚ := fun j =>
      if hj : j ∈ C_set then u (eC.symm ⟨j, hj⟩) else 0
    have hx_on_c : ∀ t : Fin k, x (c t) = u t := by
      intro t
      have hmem : c t ∈ C_set := Finset.mem_image_of_mem c (Finset.mem_univ t)
      dsimp only [x]
      split_ifs
      have he : (⟨c t, hmem⟩ : C_set) = eC t := rfl
      rw [he, eC.symm_apply_apply]
    have hx_off_c : ∀ j : Fin n, j ∉ C_set → x j = 0 := by
      intro j hj
      dsimp only [x]
      split_ifs
      rfl
    have hAq_r : ∀ (q : Fin n → ℚ), (∀ j : Fin n, j ∉ C_set → q j = 0) →
        ∀ a : Fin k, (A.map (Int.cast : ℤ → ℚ)).mulVec q (r a) = MQ.mulVec (q ∘ c) a := by
      intro q hq_off a
      have hsum : (A.map (Int.cast : ℤ → ℚ)).mulVec q (r a) =
          ∑ j ∈ C_set, (A (r a) j : ℚ) * q j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        refine (Finset.sum_subset (Finset.subset_univ C_set) fun j _ hjC => ?_).symm
        rw [hq_off j hjC, mul_zero]
      rw [hsum, Finset.sum_image fun t₁ _ t₂ _ ht => hc ht]
      rfl
    have hAx_on_r : ∀ a : Fin k, (A.map (Int.cast : ℤ → ℚ)).mulVec x (r a) = (bI a : ℚ) := by
      intro a
      have hxc : x ∘ c = u := funext hx_on_c
      rw [hAq_r x hx_off_c a, hxc, hMu a]
    let b : Fin m → ℤ := fun i =>
      if hi : i ∈ R_set then bI (eR.symm ⟨i, hi⟩)
      else ⌈(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌉
    have hb_on_r : ∀ a : Fin k, b (r a) = bI a := by
      intro a
      have hmem : r a ∈ R_set := Finset.mem_image_of_mem r (Finset.mem_univ a)
      dsimp only [b]
      split_ifs
      have he : (⟨r a, hmem⟩ : R_set) = eR a := rfl
      rw [he, eR.symm_apply_apply]
    have hx_feas : inRatPolyhedron A b x := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · dsimp only [x]
        split_ifs with hj
        · exact hu_nonneg _
        · exact le_rfl
      · by_cases hi : i ∈ R_set
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
          rw [hb_on_r a, hAx_on_r a]
        · dsimp only [b]
          split_ifs
          exact Int.le_ceil _
    have hx_ext : IsPolyhedronExtremePt A b x := by
      refine ⟨hx_feas, fun y z hy hz hmid => ?_⟩
      have hy_off : ∀ j : Fin n, j ∉ C_set → y j = 0 ∧ z j = 0 := by
        intro j hj
        have hxj := hx_off_c j hj
        have hm := hmid j
        rw [hxj] at hm
        constructor <;> linarith [hy.left j, hz.left j, hm]
      have hAy_r := hAq_r y fun j hj => (hy_off j hj).left
      have hAz_r := hAq_r z fun j hj => (hy_off j hj).right
      have hMy_eq : MQ.mulVec (y ∘ c) = MQ.mulVec u := by
        funext a
        have hy_le := hy.right (r a)
        have hz_le := hz.right (r a)
        rw [hb_on_r a, hAy_r a] at hy_le
        rw [hb_on_r a, hAz_r a] at hz_le
        have hmid_a :
            MQ.mulVec u a = (1 / 2 : ℚ) * (MQ.mulVec (y ∘ c) a + MQ.mulVec (z ∘ c) a) := by
          have hu_eq : u = (1 / 2 : ℚ) • (y ∘ c + z ∘ c) := by
            funext t
            have ht := hmid (c t)
            rw [hx_on_c t] at ht
            exact ht
          rw [hu_eq, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul]
        rw [hMu a] at hmid_a ⊢
        linarith
      have hyc_eq : y ∘ c = u := by
        have h1 := congrArg (Matrix.mulVec MQ⁻¹) hMy_eq
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MQ hMQ_unit,
          Matrix.one_mulVec, Matrix.one_mulVec] at h1
      have hy_eq : y = x := by
        funext j
        by_cases hj : j ∈ C_set
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
          rw [hx_on_c t]
          exact congrFun hyc_eq t
        · rw [(hy_off j hj).left, hx_off_c j hj]
      refine ⟨hy_eq, funext fun j => ?_⟩
      have hm := hmid j
      have hyj : y j = x j := congrFun hy_eq j
      linarith
    obtain ⟨z₀, hz₀⟩ := hext_int b x hx_ext (c t₀)
    rw [hx_on_c t₀] at hz₀
    refine ⟨z₀ - w t₀, ?_⟩
    dsimp only [u, v] at hz₀
    push_cast
    linarith
  choose N₀ hN using hinv_int
  let N : Matrix (Fin k) (Fin k) ℤ := Matrix.of N₀
  have hMN_Q : (M * N).map (Int.cast : ℤ → ℚ) = (1 : Matrix (Fin k) (Fin k) ℚ) := by
    have hmul : (M * N).map (Int.cast : ℤ → ℚ) = MQ * N.map (Int.cast : ℤ → ℚ) := by
      ext a b
      simp only [MQ, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    have hN_eq : N.map (Int.cast : ℤ → ℚ) = MQ⁻¹ := by
      ext t s
      exact (hN t s).symm
    rw [hmul, hN_eq, Matrix.mul_nonsing_inv MQ hMQ_unit]
  have hMN_Z : M * N = 1 := by
    ext a b
    apply Int.cast_injective (α := ℚ)
    have hab := congrArg (fun X => X a b) hMN_Q
    simpa only [Matrix.map_apply, Matrix.one_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero] using hab
  have hdet_mul : M.det * N.det = 1 := by
    rw [← Matrix.det_mul, hMN_Z, Matrix.det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet_mul with h1 | hm1
  · exact Or.inr (Or.inr h1)
  · exact Or.inl hm1

/-- A. J. Hoffman and J. B. Kruskal's (1956) and A. F. Veinott and G. B. Dantzig's (1968) integral
polyhedra theorem (`iff`) over `ℚ`: total unimodularity of `A` is equivalent to integrality of all
extreme points of `{x ≥ 0 | A x ≤ b}` for all `b : Fin m → ℤ`, equivalent to integrality of all
extreme points of `{x | l ≤ x ≤ u ∧ c ≤ A x ≤ d}` for all `l, u, c, d`, and implies integer
feasibility whenever a bounded rational box polyhedron is nonempty. -/
theorem hoffman_kruskal_integral_polyhedra_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔
      ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x) ∧
    (IsTotallyUnimodular A ↔
      ∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ),
        IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x) ∧
    (IsTotallyUnimodular A →
      ∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ),
        (∃ x : Fin n → ℚ, inRatBoxPolyhedron A l u c d x) →
        ∃ z : Fin n → ℤ, inRatBoxPolyhedron A l u c d (fun j => (z j : ℚ))) := by
  have hbox_fwd : IsTotallyUnimodular A →
      ∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ),
        IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x := by
    intro hTU l u c d x hext
    have hsys : isSysExtreme (boxSysMat A) (boxSysRhs l u c d) x :=
      ⟨(inSys_boxSys_iff A l u c d x).mpr hext.left,
        fun y z hy hz hmid =>
          hext.right y z ((inSys_boxSys_iff A l u c d y).mp hy)
            ((inSys_boxSys_iff A l u c d z).mp hz) hmid⟩
    exact sys_extreme_integral_of_tu (boxSysMat_tu hTU) hsys
  have hstd_of_box :
      (∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ),
        IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x) →
      ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x := by
    intro hbox b x hext
    let l : Fin n → ℤ := fun _ => 0
    let u : Fin n → ℤ := fun j => ⌈x j⌉
    let c : Fin m → ℤ := fun i => ⌊(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌋
    have hx_box : inRatBoxPolyhedron A l u c b x :=
      ⟨fun j => ⟨by simp only [l, Int.cast_zero]; exact hext.left.left j, Int.le_ceil (x j)⟩,
        fun i => ⟨Int.floor_le _, hext.left.right i⟩⟩
    have hext_box : IsBoxPolyhedronExtremePt A l u c b x :=
      ⟨hx_box, fun y z hy hz hmid =>
        hext.right y z
          ⟨fun j => by simpa only [l, Int.cast_zero] using (hy.left j).left,
            fun i => (hy.right i).right⟩
          ⟨fun j => by simpa only [l, Int.cast_zero] using (hz.left j).left,
            fun i => (hz.right i).right⟩
          hmid⟩
    exact hbox l u c b x hext_box
  refine ⟨⟨fun hTU => hstd_of_box (hbox_fwd hTU), std_poly_extreme_to_tu A⟩,
    ⟨hbox_fwd, fun hbox => std_poly_extreme_to_tu A (hstd_of_box hbox)⟩,
    fun hTU l u c d hfeas => exists_int_box_of_tu hTU l u c d hfeas⟩

/-- Directed graph vertex-arc incidence matrix (`+1` at tail, `-1` at head, `0` on self-loops and
non-incident vertices). -/
@[expose] def digraphIncMatrix {m n : ℕ} (arcs : Fin n → Fin m × Fin m) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j =>
    let a := arcs j
    if a.fst = a.snd then 0
    else if i = a.fst then 1
    else if i = a.snd then -1
    else 0

/-- Canonically ordered computable list of undirected edges `{p : Fin m × Fin m | u < v ∧ Adj u v}`
of `G : SimpleGraph (Fin m)`. -/
@[expose] def undirEdgeList {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun u => (List.finRange m).map fun v => (u, v)).filter
    fun p => decide (p.fst < p.snd ∧ G.Adj p.fst p.snd)

/-- Computable `{0, 1}` vertex-edge incidence matrix of an undirected simple graph `G`. -/
@[expose] def undirIncMatrix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    Matrix (Fin m) (Fin (undirEdgeList G).length) ℤ :=
  fun i j =>
    let e := (undirEdgeList G)[j.val]
    if i = e.fst ∨ i = e.snd then 1 else 0

/-- Explicit `3 × 3` `{0, 1}` incidence matrix of the odd triangle `C_3` (`det = 2`). -/
@[expose] def c3IncMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if j.val = i.val ∨ j.val = (i.val + 1) % 3 then 1 else 0

private theorem isTriSign_alt_sum_range (p : ℕ) :
    ∀ k : ℕ,
      (∑ r ∈ Finset.range k, (-1 : ℤ) ^ (p + r) = 0 ∧ Even k) ∨
        (∑ r ∈ Finset.range k, (-1 : ℤ) ^ (p + r) = (-1 : ℤ) ^ p ∧ Odd k)
  | 0 => Or.inl ⟨Finset.sum_range_zero _, Even.zero⟩
  | k + 1 => by
    rw [Finset.sum_range_succ]
    rcases isTriSign_alt_sum_range p k with ⟨hs, ⟨t, ht⟩⟩ | ⟨hs, ⟨t, ht⟩⟩
    · refine Or.inr ⟨?_, ⟨t, by omega⟩⟩
      have hpow : (-1 : ℤ) ^ (p + k) = (-1 : ℤ) ^ p := by
        rw [ht, pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hs, zero_add, hpow]
    · refine Or.inl ⟨?_, ⟨t + 1, by omega⟩⟩
      have hpow : (-1 : ℤ) ^ (p + k) = -((-1 : ℤ) ^ p) := by
        rw [ht, ← add_assoc, pow_add _ _ 1, pow_one, pow_add, pow_mul]
        norm_num
      rw [hs, hpow, add_neg_cancel]

private theorem consecutive_ones_col_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hconsec : ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m, i₁ ≤ i₂ → i₂ ≤ i₃ →
      A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) :
    IsTotallyUnimodular A := by
  refine (ghouila_houri_equitable_signing_iff A).left.mpr fun R => ?_
  let e := R.orderEmbOfFin rfl
  let s : Fin m → ℤ := extendOrderIso R fun a => (-1 : ℤ) ^ a.val
  refine ⟨s, ?_, fun _ hiR => extendOrderIso_off R _ hiR, ?_⟩
  · intro i hiR
    dsimp only [s, extendOrderIso]
    split_ifs
    rcases Nat.even_or_odd ((R.orderIsoOfFin rfl).symm ⟨i, hiR⟩).val with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      rw [ht, ← two_mul, pow_mul]
      norm_num
    · right
      rw [ht, pow_add, pow_mul, pow_one]
      norm_num
  · intro j
    have hsum_R : ∑ i : Fin m, s i * A i j = ∑ a : Fin R.card, (-1 : ℤ) ^ a.val * A (e a) j :=
      sum_extendOrderIso_mul R (fun a => (-1 : ℤ) ^ a.val) fun i => A i j
    rw [hsum_R]
    let S : Finset (Fin R.card) := Finset.univ.filter fun a => A (e a) j = 1
    have hsum_S : ∑ a : Fin R.card, (-1 : ℤ) ^ a.val * A (e a) j = ∑ a ∈ S, (-1 : ℤ) ^ a.val := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases h01 (e a) j with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, mul_one]
    rw [hsum_S]
    by_cases hSne : S.Nonempty
    · let lo := S.min' hSne
      let hi := S.max' hSne
      have hlo_le_hi : lo.val ≤ hi.val :=
        Fin.le_def.mp (Finset.min'_le S hi (Finset.max'_mem S hSne))
      have hS_char : ∀ a : Fin R.card, a ∈ S ↔ lo ≤ a ∧ a ≤ hi := by
        intro a
        constructor
        · intro haS
          exact ⟨Finset.min'_le S a haS, Finset.le_max' S a haS⟩
        · rintro ⟨hla, hai⟩
          have hlo1 : A (e lo) j = 1 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).right
          have hhi1 : A (e hi) j = 1 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
            hconsec j (e lo) (e a) (e hi) (e.monotone hla) (e.monotone hai) hlo1 hhi1⟩
      have hbij : ∑ a ∈ S, (-1 : ℤ) ^ a.val =
          ∑ r ∈ Finset.range (hi.val - lo.val + 1), (-1 : ℤ) ^ (lo.val + r) := by
        refine Finset.sum_bij (fun a _ => a.val - lo.val) ?_ ?_ ?_ ?_
        · intro a haS
          have h := (hS_char a).mp haS
          have h1 : lo.val ≤ a.val := Fin.le_def.mp h.left
          have h2 : a.val ≤ hi.val := Fin.le_def.mp h.right
          rw [Finset.mem_range]
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : lo.val ≤ a₁.val := Fin.le_def.mp ((hS_char a₁).mp ha₁).left
          have h2 : lo.val ≤ a₂.val := Fin.le_def.mp ((hS_char a₂).mp ha₂).left
          exact Fin.ext (by omega)
        · intro r hr
          rw [Finset.mem_range] at hr
          have hlt : lo.val + r < R.card := lt_of_le_of_lt (by omega) hi.isLt
          let a : Fin R.card := ⟨lo.val + r, hlt⟩
          have haS : a ∈ S := (hS_char a).mpr ⟨Fin.le_def.mpr (by dsimp only [a]; omega),
            Fin.le_def.mpr (by dsimp only [a]; omega)⟩
          exact ⟨a, haS, by dsimp only [a]; omega⟩
        · intro a haS
          have h1 : lo.val ≤ a.val := Fin.le_def.mp ((hS_char a).mp haS).left
          rw [Nat.add_sub_of_le h1]
      rw [hbij]
      rcases isTriSign_alt_sum_range lo.val (hi.val - lo.val + 1) with ⟨h0, _⟩ | ⟨hp, _⟩
      · rw [h0]
        exact Or.inr (Or.inl rfl)
      · rw [hp, isTriSign_iff_abs_le_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      exact Or.inr (Or.inl rfl)

/-- Canonical totally unimodular matrix families and the `C_3` odd-cycle sharpness witness:
(1) H. Poincaré (1900): every directed graph incidence matrix is totally unimodular;
(2) an undirected graph incidence matrix `undirIncMatrix G` is totally unimodular iff
`G.IsBipartite`;
(3) every `{0, 1}` matrix with consecutive ones in columns or in rows is totally unimodular;
(4) `c3IncMatrix` has determinant `2`, is not totally unimodular, has entry sum `6`, admits the
non-integral extreme point `(1/2, 1/2, 1/2)` on `P(c3IncMatrix, 1)`, and bounds every integer
feasible point to coordinate sum `≤ 1`. -/
theorem canonical_tu_families_poincare_bipartite_interval_and_c3 :
    (∀ {m n : ℕ} (arcs : Fin n → Fin m × Fin m), IsTotallyUnimodular (digraphIncMatrix arcs)) ∧
    (∀ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      IsTotallyUnimodular (undirIncMatrix G) ↔ G.IsBipartite) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      ((∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m, i₁ ≤ i₂ → i₂ ≤ i₃ →
          A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) ∨
        (∀ i : Fin m, ∀ j₁ j₂ j₃ : Fin n, j₁ ≤ j₂ → j₂ ≤ j₃ →
          A i j₁ = 1 → A i j₃ = 1 → A i j₂ = 1)) →
      IsTotallyUnimodular A) ∧
    c3IncMatrix.det = 2 ∧
    ¬ IsTotallyUnimodular c3IncMatrix ∧
    (∑ i : Fin 3, ∑ j : Fin 3, c3IncMatrix i j) = 6 ∧
    IsPolyhedronExtremePt c3IncMatrix (fun _ => 1) (fun _ => (1 / 2 : ℚ)) ∧
    ¬ IsIntegralVec (fun _ : Fin 3 => (1 / 2 : ℚ)) ∧
    (∀ z : Fin 3 → ℤ, inRatPolyhedron c3IncMatrix (fun _ => 1) (fun j => (z j : ℚ)) →
      ∑ j : Fin 3, z j ≤ 1) := by
  have hc3_det : c3IncMatrix.det = 2 := by decide
  refine ⟨?_, ?_, ?_, hc3_det, ?_, by decide, ?_, ?_, ?_⟩
  · intro m n arcs
    refine (ghouila_houri_equitable_signing_iff (digraphIncMatrix arcs)).left.mpr fun R => ?_
    let s : Fin m → ℤ := fun i => if i ∈ R then 1 else 0
    refine ⟨s, fun i hi => Or.inl (ite_eq_left_iff.mpr fun h => absurd hi h),
      fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi, fun j => ?_⟩
    let a := arcs j
    by_cases hloop : a.fst = a.snd
    · have hz : ∑ i : Fin m, s i * digraphIncMatrix arcs i j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [digraphIncMatrix, a, hloop, ↓reduceIte, mul_zero]
      rw [hz]
      exact Or.inr (Or.inl rfl)
    · have hsum : ∑ i : Fin m, s i * digraphIncMatrix arcs i j = s a.fst - s a.snd := by
        have hpair : ∑ i : Fin m, s i * digraphIncMatrix arcs i j =
            ∑ i ∈ ({a.fst, a.snd} : Finset (Fin m)), s i * digraphIncMatrix arcs i j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp only [digraphIncMatrix, a, hloop, hi.left, hi.right, ↓reduceIte, mul_zero]
        rw [hpair, Finset.sum_pair hloop]
        simp only [digraphIncMatrix, a, hloop, Ne.symm hloop, ↓reduceIte, mul_one, mul_neg]
        ring
      rw [hsum, isTriSign_iff_abs_le_one, abs_le]
      dsimp only [s]
      split_ifs <;> omega
  · intro m G _
    have hedge_prop : ∀ j : Fin (undirEdgeList G).length,
        ((undirEdgeList G)[j.val]).fst < ((undirEdgeList G)[j.val]).snd ∧
          G.Adj ((undirEdgeList G)[j.val]).fst ((undirEdgeList G)[j.val]).snd := by
      intro j
      have hmem : (undirEdgeList G)[j.val] ∈ undirEdgeList G := List.getElem_mem j.isLt
      simp only [undirEdgeList, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.right
    have hmem_edge : ∀ u v : Fin m, u < v → G.Adj u v → (u, v) ∈ undirEdgeList G := by
      intro u v huv hadj
      simp only [undirEdgeList, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, huv, hadj⟩
      rw [List.mem_flatMap]
      exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
    constructor
    · intro hTU
      obtain ⟨s, hs_on, _, hs_tri⟩ :=
        (ghouila_houri_equitable_signing_iff (undirIncMatrix G)).left.mp hTU Finset.univ
      let col : Fin m → Fin 2 := fun v => if s v = 1 then 0 else 1
      have hvalid : ∀ {u v : Fin m}, G.Adj u v → col u ≠ col v := by
        have hlt_case : ∀ u v : Fin m, u < v → G.Adj u v → col u ≠ col v := by
          intro u v huv hadj hcol_eq
          obtain ⟨idx, hidx, heq_uv⟩ := List.mem_iff_getElem.mp (hmem_edge u v huv hadj)
          let j : Fin (undirEdgeList G).length := ⟨idx, hidx⟩
          have hne : u ≠ v := ne_of_lt huv
          have hsum : ∑ i : Fin m, s i * undirIncMatrix G i j = s u + s v := by
            have hsub : ∑ i : Fin m, s i * undirIncMatrix G i j =
                ∑ i ∈ ({u, v} : Finset (Fin m)), s i * undirIncMatrix G i j := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp only [undirIncMatrix, j, heq_uv, hi.left, hi.right, or_self, ↓reduceIte,
                mul_zero]
            rw [hsub, Finset.sum_pair hne]
            simp only [undirIncMatrix, j, heq_uv, true_or, or_true, ↓reduceIte, mul_one]
          have htri := hs_tri j
          rw [hsum, isTriSign_iff_abs_le_one, abs_le] at htri
          have hsu := hs_on u (Finset.mem_univ u)
          have hsv := hs_on v (Finset.mem_univ v)
          dsimp only [col] at hcol_eq
          split_ifs at hcol_eq with h1 h2 h2
          · rw [h1, h2] at htri; omega
          · exact Fin.zero_ne_one hcol_eq
          · exact Fin.zero_ne_one hcol_eq.symm
          · rcases hsu with h | h
            · exact absurd h h1
            · rcases hsv with h' | h'
              · exact absurd h' h2
              · rw [h, h'] at htri; omega
        intro u v hadj
        rcases lt_trichotomy u v with huv | rfl | hvu
        · exact hlt_case u v huv hadj
        · exact absurd rfl (G.ne_of_adj hadj)
        · exact fun h => hlt_case v u hvu hadj.symm h.symm
      exact ⟨SimpleGraph.Coloring.mk col hvalid⟩
    · rintro ⟨c⟩
      refine (ghouila_houri_equitable_signing_iff (undirIncMatrix G)).left.mpr fun R => ?_
      let s : Fin m → ℤ := fun i =>
        if i ∈ R then (if (c i).val = 0 then 1 else -1) else 0
      refine ⟨s, ?_, fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi, ?_⟩
      · intro i hi
        dsimp only [s]
        rw [ite_eq_left_iff.mpr fun h => absurd hi h]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro j
        obtain ⟨huv_lt, hadj⟩ := hedge_prop j
        let u := ((undirEdgeList G)[j.val]).fst
        let v := ((undirEdgeList G)[j.val]).snd
        have hne : u ≠ v := ne_of_lt huv_lt
        have hsum : ∑ i : Fin m, s i * undirIncMatrix G i j = s u + s v := by
          have hsub : ∑ i : Fin m, s i * undirIncMatrix G i j =
              ∑ i ∈ ({u, v} : Finset (Fin m)), s i * undirIncMatrix G i j := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp only [undirIncMatrix, u, v, hi.left, hi.right, or_self, ↓reduceIte, mul_zero]
          rw [hsub, Finset.sum_pair hne]
          simp only [undirIncMatrix, u, v, true_or, or_true, ↓reduceIte, mul_one]
        have hc_ne : c u ≠ c v := c.valid hadj
        have hval_ne : (c u).val ≠ (c v).val := fun h => hc_ne (Fin.ext h)
        have hcu_lt : (c u).val < 2 := (c u).isLt
        have hcv_lt : (c v).val < 2 := (c v).isLt
        rw [hsum, isTriSign_iff_abs_le_one, abs_le]
        dsimp only [s]
        split_ifs with huR hc0 hvR hcv0 hcv0 <;> omega
  · intro m n A h01 hconsec
    rcases hconsec with hcol | hrow
    · exact consecutive_ones_col_tu A h01 hcol
    · refine (isTotallyUnimodular_closure_and_pivot A).left.mp ?_
      exact consecutive_ones_col_tu A.transpose (fun j i => h01 i j)
        (fun i j₁ j₂ j₃ h12 h23 h1 h3 => hrow i j₁ j₂ j₃ h12 h23 h1 h3)
  · intro htu
    have hd := htu 3 id id Function.injective_id Function.injective_id
    rw [Matrix.submatrix_id_id, hc3_det] at hd
    revert hd
    decide
  · have hrow_eval : ∀ w : Fin 3 → ℚ,
        (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 0 = w 0 + w 1 ∧
        (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 1 = w 1 + w 2 ∧
        (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 2 = w 0 + w 2 := by
      intro w
      refine ⟨?_, ?_, ?_⟩ <;>
        · simp only [c3IncMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
            Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_ite, Int.cast_one, Int.cast_zero]
          norm_num
    refine ⟨⟨fun _ => by norm_num, fun i => ?_⟩, fun y z hy hz hmid => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := hrow_eval (fun _ => (1 / 2 : ℚ))
      fin_cases i
      · change (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec (fun _ => (1 / 2 : ℚ)) 0 ≤ (1 : ℤ)
        rw [h0]; norm_num
      · change (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec (fun _ => (1 / 2 : ℚ)) 1 ≤ (1 : ℤ)
        rw [h1]; norm_num
      · change (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec (fun _ => (1 / 2 : ℚ)) 2 ≤ (1 : ℤ)
        rw [h2]; norm_num
    · obtain ⟨hy0, hy1, hy2⟩ := hrow_eval y
      obtain ⟨hz0, hz1, hz2⟩ := hrow_eval z
      have hy_r0 : y 0 + y 1 ≤ 1 := by simpa only [hy0, Int.cast_one] using hy.right 0
      have hy_r1 : y 1 + y 2 ≤ 1 := by simpa only [hy1, Int.cast_one] using hy.right 1
      have hy_r2 : y 0 + y 2 ≤ 1 := by simpa only [hy2, Int.cast_one] using hy.right 2
      have hz_r0 : z 0 + z 1 ≤ 1 := by simpa only [hz0, Int.cast_one] using hz.right 0
      have hz_r1 : z 1 + z 2 ≤ 1 := by simpa only [hz1, Int.cast_one] using hz.right 1
      have hz_r2 : z 0 + z 2 ≤ 1 := by simpa only [hz2, Int.cast_one] using hz.right 2
      have hm0 : (1 / 2 : ℚ) = 1 / 2 * (y 0 + z 0) := hmid 0
      have hm1 : (1 / 2 : ℚ) = 1 / 2 * (y 1 + z 1) := hmid 1
      have hm2 : (1 / 2 : ℚ) = 1 / 2 * (y 2 + z 2) := hmid 2
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · fin_cases j
        · change y 0 = 1 / 2; linarith
        · change y 1 = 1 / 2; linarith
        · change y 2 = 1 / 2; linarith
      · fin_cases j
        · change z 0 = 1 / 2; linarith
        · change z 1 = 1 / 2; linarith
        · change z 2 = 1 / 2; linarith
  · intro hint
    obtain ⟨z₀, hz₀⟩ := hint 0
    have h2 : ((2 * z₀ : ℤ) : ℚ) = 1 := by push_cast; linarith
    have h2z : 2 * z₀ = 1 := Int.cast_injective h2
    omega
  · intro z hz
    have hr0 := hz.right 0
    have hr1 := hz.right 1
    have hr2 := hz.right 2
    simp only [c3IncMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
      Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_ite, Int.cast_one,
      Int.cast_zero] at hr0 hr1 hr2
    norm_num at hr0 hr1 hr2
    have hz01 : z 0 + z 1 ≤ 1 := by
      have hq : (z 0 : ℚ) + (z 1 : ℚ) ≤ 1 := by linarith
      exact_mod_cast hq
    have hz12 : z 1 + z 2 ≤ 1 := by
      have hq : (z 1 : ℚ) + (z 2 : ℚ) ≤ 1 := by linarith
      exact_mod_cast hq
    have hz02 : z 0 + z 2 ≤ 1 := by
      have hq : (z 0 : ℚ) + (z 2 : ℚ) ≤ 1 := by linarith
      exact_mod_cast hq
    rw [Fin.sum_univ_three]
    omega

end Cslib.Matrix.TotalUnimodularity
