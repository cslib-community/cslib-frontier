/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.TypeStar

/-!
# Birkhoff–von Neumann Polytope, Majorization, Muirhead's Theorem, and Algebraic Perron–Frobenius

Strictly zero-`Real` and zero-`Complex` linear algebra and matrix-inequality theory with
topology-free proofs over arbitrary linearly ordered fields `F` and real-closed ordered fields `R`
(`IsRealClosed R`), reusing Mathlib's zero-`Real` `PEquiv.toMatrix`, `Set.extremePoints`,
`Tuple.sortDesc`, `ConvexOn`, `Finset.all_card_le_biUnion_card_iff_exists_injective`,
`QuadraticAlgebra F (-1) 0`, and `IsRealClosed`:

1. **Birkhoff–von Neumann Doubly Stochastic Polytope:** G. Birkhoff (1946) and J. von Neumann's
   (1953) convex-hull decomposition over every linearly ordered field `F` with sharp
   Carathéodory–Marcus–Ree bound `1 ≤ k ≤ (n - 1) ^ 2 + 1`, and exact extreme-point
   characterization (`Set.extremePoints` equals the set of permutation matrices). Note: Mathlib's
   `Analysis.Convex.DoublyStochasticMatrix` and `Analysis.Convex.Birkhoff` pull in `Real` and
   `Complex` via `Matrix.Permutation`, so `IsDoublyStochasticMat` is defined here over arbitrary
   ordered semirings with zero `Real`/`Complex` dependency; König's `d`-regular `ℕ`-matrix
   decomposition is already proved in `GallaiMilgramGallaiRoyRobbinsAndKonig.lean`.
2. **Hardy–Littlewood–Pólya, Karamata, Schur, Muirhead, and AM–GM:** majorization via Mathlib's
   `Tuple.sortDesc`, G. H. Hardy, J. E. Littlewood, and G. Pólya's (1929/1934) three-way
   majorization equivalence (`VecMajorizes x y ↔` doubly stochastic action `↔` finite `T`-transform
   chain), J. Karamata's (1932) two-way convex inequality via Mathlib's `ConvexOn F Set.univ` and
   Schur convexity criterion, and R. F. Muirhead's (1903) two-way symmetric-sum theorem yielding
   the all-ordered-field `n`-variable AM–GM inequality with equality `iff`.
3. **Levy–Desplanques, Gershgorin, Fiedler–Pták `M`-Matrices, and Algebraic Perron–Frobenius:**
   square-root-free Cauchy–Schwarz inequality on `QuadraticAlgebra F (-1) 0`, Levy–Desplanques
   invertibility and positive determinant, S. A. Gershgorin's (1931) real and quadratic disc
   theorems, M. Fiedler and V. Pták's (1962) three-way nonsingular `M`-matrix characterization,
   and O. Perron (1907), G. Frobenius (1912), L. Collatz (1942), and H. Wielandt's (1950) complete
   algebraic Perron–Frobenius theorem over every real-closed ordered field `R` (`IsRealClosed R`,
   generalizing Hermitian stoquastic Perron–Frobenius in `StoquasticHamiltonian.lean` to
   non-symmetric matrices over arbitrary real-closed ordered fields with zero topology), plus
   Euler–Lagrange splitting over `QuadraticAlgebra R (-1) 0` and Artin–Schreier real-closure
   existence over every linearly ordered field.

## Computability note

Two public definitions are marked `noncomputable` solely because they rely on Mathlib's
`Matrix.charpoly` and `Polynomial.roots`: `principalMinorRootFinset` and `perronFrobeniusRoot`.
All other public definitions and instances are computable.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron

open scoped BigOperators Matrix

universe u v

/-! ### 1. Birkhoff–von Neumann doubly stochastic polytope and extreme points -/

/-- A square matrix `M` is doubly stochastic if it is entrywise nonnegative and every row sum and
every column sum equals `1` (vacuously satisfied on `Fin 0`). -/
@[expose] def IsDoublyStochasticMat {F : Type u} [Semiring F] [PartialOrder F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, 0 ≤ M i j) ∧
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
    ∀ j : Fin n, ∑ i : Fin n, M i j = 1

private theorem peqToMatrix_apply {R : Type u} [Zero R] [One R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) i j = if σ i = j then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    eq_comm]

private theorem peqToMatrix_one {R : Type u} [Zero R] [One R] {n : ℕ} :
    ((1 : Equiv.Perm (Fin n)).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rw [peqToMatrix_apply, Equiv.Perm.one_apply, Matrix.one_apply]

private theorem peqToMatrix_mul {R : Type u} [Semiring R] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) :
    ((τ * σ).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) =
      (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) *
        (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [peqToMatrix_apply, Equiv.Perm.mul_apply, Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) i k *
        (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) k j =
      if k = σ i then (if τ k = j then 1 else 0) else 0 := by
    intro k
    rw [peqToMatrix_apply, peqToMatrix_apply]
    by_cases h : k = σ i
    · subst h
      simp only [↓reduceIte, one_mul]
    · have h' : σ i ≠ k := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte, zero_mul]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem perm_apply_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ (σ⁻¹ i) = i :=
  σ.apply_symm_apply i

private theorem perm_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ⁻¹ (σ i) = i :=
  σ.symm_apply_apply i

private theorem peqToMatrix_transpose {R : Type u} [Zero R] [One R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)ᵀ =
      (σ⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [Matrix.transpose_apply, peqToMatrix_apply, peqToMatrix_apply]
  have hiff : σ j = i ↔ σ⁻¹ i = j := by
    constructor
    · intro h; rw [← h, perm_inv_apply]
    · intro h; rw [← h, perm_apply_inv]
  simp only [hiff]

private theorem peqToMatrix_mulVec {R : Type u} [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) (i : Fin n) :
    ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) *ᵥ x) i = x (σ i) := by
  simp only [Matrix.mulVec, dotProduct, peqToMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem peqToMatrix_isDoublyStochastic {F : Type u} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsDoublyStochasticMat (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [peqToMatrix_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp_rw [peqToMatrix_apply]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp_rw [peqToMatrix_apply]
    have hiff : ∀ i : Fin n, σ i = j ↔ i = σ⁻¹ j :=
      fun i => (Equiv.eq_symm_apply σ).symm
    simp_rw [hiff]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem isDoublyStochasticMat_mul {F : Type u} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsDoublyStochasticMat A) (hB : IsDoublyStochasticMat B) :
    IsDoublyStochasticMat (A * B) := by
  refine ⟨fun i j => show 0 ≤ ∑ k : Fin n, A i k * B k j from
      Finset.sum_nonneg fun k _ => mul_nonneg (hA.left i k) (hB.left k j),
    fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ k : Fin n, ∑ j : Fin n, A i k * B k j = A i k := fun k => by
      rw [← Finset.mul_sum, hB.right.left k, mul_one]
    simp_rw [hrow]
    exact hA.right.left i
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hcol : ∀ k : Fin n, ∑ i : Fin n, A i k * B k j = B k j := fun k => by
      rw [← Finset.sum_mul, hA.right.right k, one_mul]
    simp_rw [hcol]
    exact hB.right.right j

private theorem isDoublyStochasticMat_convex {F : Type u} [Ring F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsDoublyStochasticMat A) (hB : IsDoublyStochasticMat B)
    {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDoublyStochasticMat (t • A + (1 - t) • B) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨fun i j => add_nonneg (mul_nonneg ht0 (hA.left i j)) (mul_nonneg h1t (hB.left i j)),
    fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA.right.left i, hB.right.left i, mul_one, add_sub_cancel]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA.right.right j, hB.right.right j, mul_one, add_sub_cancel]

/-- Every permutation matrix `σ.toPEquiv.toMatrix` is doubly stochastic. -/
theorem isDoublyStochasticMat_permMatrix {F : Type u} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsDoublyStochasticMat (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) :=
  peqToMatrix_isDoublyStochastic σ

/-- The transpose of a doubly stochastic matrix is doubly stochastic. -/
theorem isDoublyStochasticMat_transpose {F : Type u} [Semiring F] [PartialOrder F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : IsDoublyStochasticMat A) :
    IsDoublyStochasticMat Aᵀ :=
  ⟨fun i j => hA.left j i, hA.right.right, hA.right.left⟩

/-- The product of two doubly stochastic matrices is doubly stochastic. -/
theorem isDoublyStochasticMat_mul_mem {F : Type u} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsDoublyStochasticMat A) (hB : IsDoublyStochasticMat B) :
    IsDoublyStochasticMat (A * B) :=
  isDoublyStochasticMat_mul hA hB

/-- Any convex combination of two doubly stochastic matrices is doubly stochastic. -/
theorem isDoublyStochasticMat_convex_mem {F : Type u} [Ring F] [PartialOrder F] [IsOrderedRing F]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsDoublyStochasticMat A) (hB : IsDoublyStochasticMat B)
    {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDoublyStochasticMat (t • A + (1 - t) • B) :=
  isDoublyStochasticMat_convex hA hB ht0 ht1

private theorem exists_perm_support_of_const_sums {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {s : F}
    (hs : 0 < s) (hnn : ∀ i j : Fin n, 0 ≤ M i j)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = s)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 0 < M i (σ i) := by
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => 0 < M i j
  have hhall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    have hrowS : ∀ i ∈ S, ∑ j ∈ S.biUnion t, M i j = s := by
      intro i hi
      rw [← hrow i]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot => ?_
      have hle0 : M i j ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hjnot
          (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
      exact le_antisymm hle0 (hnn i j)
    have h1 : (S.card : F) * s = ∑ i ∈ S, ∑ j ∈ S.biUnion t, M i j := by
      rw [Finset.sum_congr rfl hrowS, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ S, ∑ j ∈ S.biUnion t, M i j ≤ ((S.biUnion t).card : F) * s := by
      calc
        ∑ i ∈ S, ∑ j ∈ S.biUnion t, M i j
            = ∑ j ∈ S.biUnion t, ∑ i ∈ S, M i j := Finset.sum_comm
        _ ≤ ∑ j ∈ S.biUnion t, ∑ i : Fin n, M i j :=
          Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hnn i j
        _ = ∑ j ∈ S.biUnion t, s := Finset.sum_congr rfl fun j _ => hcol j
        _ = ((S.biUnion t).card : F) * s := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (S.card : F) * s ≤ ((S.biUnion t).card : F) * s := h1.trans_le h2
    have hcast : (S.card : F) ≤ ((S.biUnion t).card : F) := le_of_mul_le_mul_right hmul hs
    exact Nat.cast_le.mp hcast
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall with ⟨f, hfinj, hft⟩
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hfbij, fun i => ?_⟩
  exact (Finset.mem_filter.mp (hft i)).right

private theorem birkhoff_raw_decomp {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    ∀ (d : ℕ) (M : Matrix (Fin n) (Fin n) F) (s : F),
      (Finset.univ.filter fun p : Fin n × Fin n => 0 < M p.fst p.snd).card ≤ d →
      0 ≤ s →
      (∀ i j : Fin n, 0 ≤ M i j) →
      (∀ i : Fin n, ∑ j : Fin n, M i j = s) →
      (∀ j : Fin n, ∑ i : Fin n, M i j = s) →
      ∃ w : Equiv.Perm (Fin n) → F,
        (∀ σ, 0 ≤ w σ) ∧
        (1 ≤ n → ∑ σ : Equiv.Perm (Fin n), w σ = s) ∧
        M = ∑ σ : Equiv.Perm (Fin n), w σ • (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  intro d
  induction d with
  | zero =>
    intro M s hcard hs hnn hrow _
    have hzero : M = 0 := by
      ext i j
      have hnot : (i, j) ∉ Finset.univ.filter fun p : Fin n × Fin n => 0 < M p.fst p.snd := by
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
        exact Finset.notMem_empty _
      have hle : M i j ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      exact le_antisymm hle (hnn i j)
    refine ⟨fun _ => 0, fun _ => le_rfl, fun hn => ?_, ?_⟩
    · have hs0 : s = 0 := by
        rw [← hrow ⟨0, hn⟩, hzero]
        simp only [Matrix.zero_apply, Finset.sum_const_zero]
      rw [hs0, Finset.sum_const_zero]
    · simp only [zero_smul, Finset.sum_const_zero, hzero]
  | succ d ih =>
    intro M s hcard hs hnn hrow hcol
    rcases eq_or_lt_of_le hs with rfl | hspos
    · have hzero : M = 0 := by
        ext i j
        have hle : M i j ≤ ∑ k : Fin n, M i k :=
          Finset.single_le_sum (fun k _ => hnn i k) (Finset.mem_univ j)
        rw [hrow i] at hle
        exact le_antisymm hle (hnn i j)
      exact ⟨fun _ => 0, fun _ => le_rfl, fun _ => Finset.sum_const_zero,
        by simp only [zero_smul, Finset.sum_const_zero, hzero]⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨fun _ => 0, fun _ => le_rfl, fun h => by omega, ?_⟩
        ext i
        exact Fin.elim0 i
      · rcases exists_perm_support_of_const_sums hspos hnn hrow hcol with ⟨σ, hσ⟩
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        rcases Finset.exists_min_image Finset.univ (fun i : Fin n => M i (σ i)) hne with
          ⟨i₀, _, hi₀min⟩
        let α : F := M i₀ (σ i₀)
        have hαpos : 0 < α := hσ i₀
        let N : Matrix (Fin n) (Fin n) F := M - α • (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)
        have hNnn : ∀ i j : Fin n, 0 ≤ N i j := by
          intro i j
          change 0 ≤ M i j - α * (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j
          rw [peqToMatrix_apply]
          split_ifs with h
          · subst h
            rw [mul_one, sub_nonneg]
            exact hi₀min i (Finset.mem_univ i)
          · rw [mul_zero, sub_zero]
            exact hnn i j
        have hαle : α ≤ s := by
          have hle := Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ (σ i₀))
          rw [hrow i₀] at hle
          exact hle
        have hNrow : ∀ i : Fin n, ∑ j : Fin n, N i j = s - α := by
          intro i
          simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hrow i, (peqToMatrix_isDoublyStochastic σ).right.left i, mul_one]
        have hNcol : ∀ j : Fin n, ∑ i : Fin n, N i j = s - α := by
          intro j
          simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hcol j, (peqToMatrix_isDoublyStochastic σ).right.right j, mul_one]
        have hNcard : (Finset.univ.filter fun p : Fin n × Fin n => 0 < N p.fst p.snd).card ≤ d := by
          have hsub : (Finset.univ.filter fun p : Fin n × Fin n => 0 < N p.fst p.snd) ⊂
              (Finset.univ.filter fun p : Fin n × Fin n => 0 < M p.fst p.snd) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp => ?_, fun heq => ?_⟩
            · have hNp : 0 < N p.fst p.snd := (Finset.mem_filter.mp hp).right
              have hle : N p.fst p.snd ≤ M p.fst p.snd := by
                change M p.fst p.snd -
                    α * (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) p.fst p.snd ≤
                    M p.fst p.snd
                have hnonneg : 0 ≤
                    α * (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) p.fst p.snd :=
                  mul_nonneg hαpos.le ((peqToMatrix_isDoublyStochastic σ).left p.fst p.snd)
                linarith
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, lt_of_lt_of_le hNp hle⟩
            · have hmem : (i₀, σ i₀) ∈
                  Finset.univ.filter fun p : Fin n × Fin n => 0 < M p.fst p.snd :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαpos⟩
              rw [← heq] at hmem
              have hpos0 : 0 < N i₀ (σ i₀) := (Finset.mem_filter.mp hmem).right
              have hzero0 : N i₀ (σ i₀) = 0 := by
                change M i₀ (σ i₀) -
                    α * (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i₀ (σ i₀) = 0
                rw [peqToMatrix_apply]
                simp only [↓reduceIte, mul_one, α, sub_self]
              rw [hzero0] at hpos0
              exact lt_irrefl 0 hpos0
          have hlt := Finset.card_lt_card hsub
          omega
        rcases ih N (s - α) hNcard (sub_nonneg.mpr hαle) hNnn hNrow hNcol with
          ⟨w, hwnn, hwsum, hwM⟩
        let w' : Equiv.Perm (Fin n) → F := fun τ => w τ + if τ = σ then α else 0
        refine ⟨w', fun τ => ?_, fun _ => ?_, ?_⟩
        · dsimp only [w']
          split_ifs
          · exact add_nonneg (hwnn τ) hαpos.le
          · rw [add_zero]; exact hwnn τ
        · simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            hwsum hn, sub_add_cancel]
        · have hsum : ∑ τ : Equiv.Perm (Fin n),
              w' τ • (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) =
              (∑ τ : Equiv.Perm (Fin n),
                w τ • (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)) +
              α • (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
            simp only [w', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum, ← hwM]
          simp only [N, sub_add_cancel]

private theorem birkhoff_caratheodory_reduce {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) F) :
    ∀ (m : ℕ) (c : Fin m → F) (σ : Fin m → Equiv.Perm (Fin n)),
      1 ≤ m →
      Function.Injective σ →
      (∀ r : Fin m, 0 < c r) →
      (∑ r : Fin m, c r = 1) →
      M = ∑ r : Fin m, c r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) →
      ∃ (k : ℕ) (c' : Fin k → F) (σ' : Fin k → Equiv.Perm (Fin n)),
        1 ≤ k ∧ k ≤ (n - 1) ^ 2 + 1 ∧
        Function.Injective σ' ∧
        (∀ r : Fin k, 0 < c' r) ∧
        (∑ r : Fin k, c' r = 1) ∧
        M = ∑ r : Fin k, c' r • ((σ' r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c σ hm1 hσinj hcpos hcsum hM
    by_cases hle : m ≤ (n - 1) ^ 2 + 1
    · exact ⟨m, c, σ, hm1, hle, hσinj, hcpos, hcsum, hM⟩
    · have hgt : (n - 1) ^ 2 + 1 < m := Nat.lt_of_not_ge hle
      let Φ : (Fin m → F) →ₗ[F] F × (Fin (n - 1) × Fin (n - 1) → F) :=
        { toFun := fun w =>
            (∑ r : Fin m, w r,
             fun p => ∑ r : Fin m,
               w r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)
                 ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩)
          map_add' := fun u v => by
            ext
            · simp only [Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib]
            · simp only [Pi.add_apply, Prod.snd_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun a u => by
            ext
            · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, RingHom.id_apply,
                ← Finset.mul_sum]
            · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_snd, RingHom.id_apply,
                mul_assoc, ← Finset.mul_sum] }
      have hdom : Module.finrank F (Fin m → F) = m := by
        rw [Module.finrank_pi, Fintype.card_fin]
      have hcod : Module.finrank F (F × (Fin (n - 1) × Fin (n - 1) → F)) =
          1 + (n - 1) * (n - 1) := by
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_prod,
          Fintype.card_fin]
      have hfinlt : Module.finrank F (F × (Fin (n - 1) × Fin (n - 1) → F)) <
          Module.finrank F (Fin m → F) := by
        rw [hdom, hcod]
        nlinarith [sq (n - 1)]
      have hnotinj : ¬ Function.Injective Φ := fun hinj => by
        have hle_fr := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      have hker_ne : ∃ w : Fin m → F, w ≠ 0 ∧ Φ w = 0 := by
        by_contra hnone
        apply hnotinj
        intro u v huv
        have hsub : Φ (u - v) = 0 := by rw [map_sub, huv, sub_self]
        by_contra hne
        exact hnone ⟨u - v, sub_ne_zero.mpr hne, hsub⟩
      rcases hker_ne with ⟨w, hwne, hΦw⟩
      have hwsum : ∑ r : Fin m, w r = 0 := congrArg Prod.fst hΦw
      have hwblock : ∀ (i j : Fin (n - 1)),
          ∑ r : Fin m, w r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)
            ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := fun i j =>
        congrFun (congrArg Prod.snd hΦw) (i, j)
      have hDzero :
          ∑ r : Fin m, w r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) = 0 := by
        set D : Matrix (Fin n) (Fin n) F :=
          ∑ r : Fin m, w r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)
        have hDrow : ∀ i : Fin n, ∑ j : Fin n, D i j = 0 := by
          intro i
          simp only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          have hterm : ∀ r : Fin m,
              ∑ j : Fin n, w r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j = w r :=
            fun r => by
              rw [← Finset.mul_sum, (peqToMatrix_isDoublyStochastic (σ r)).right.left i, mul_one]
          simp_rw [hterm]
          exact hwsum
        have hDcol : ∀ j : Fin n, ∑ i : Fin n, D i j = 0 := by
          intro j
          simp only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          have hterm : ∀ r : Fin m,
              ∑ i : Fin n, w r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j = w r :=
            fun r => by
              rw [← Finset.mul_sum, (peqToMatrix_isDoublyStochastic (σ r)).right.right j, mul_one]
          simp_rw [hterm]
          exact hwsum
        have hDlt : ∀ (i j : Fin n), i.val < n - 1 → j.val < n - 1 → D i j = 0 := by
          intro i j hi hj
          simpa only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
            hwblock ⟨i.val, hi⟩ ⟨j.val, hj⟩
        have hDlastcol : ∀ i : Fin n, i.val < n - 1 → D i ⟨n - 1, by omega⟩ = 0 := by
          intro i hi
          have hsum := hDrow i
          have hsplit : ∑ j : Fin n, D i j = D i ⟨n - 1, by omega⟩ +
              ∑ j ∈ Finset.univ.erase ⟨n - 1, by omega⟩, D i j :=
            (Finset.add_sum_erase Finset.univ (fun j => D i j) (Finset.mem_univ _)).symm
          have herase0 : ∑ j ∈ Finset.univ.erase ⟨n - 1, by omega⟩, D i j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hjne : j.val ≠ n - 1 := fun heq =>
                (Finset.ne_of_mem_erase hj) (Fin.ext heq)
              exact hDlt i j hi (by omega)
          rw [hsplit, herase0, add_zero] at hsum
          exact hsum
        have hDlastrow : ∀ j : Fin n, D ⟨n - 1, by omega⟩ j = 0 := by
          intro j
          have hsum := hDcol j
          have hsplit : ∑ i : Fin n, D i j = D ⟨n - 1, by omega⟩ j +
              ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, D i j :=
            (Finset.add_sum_erase Finset.univ (fun i => D i j) (Finset.mem_univ _)).symm
          have herase0 : ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, D i j = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hilt := i.isLt
              have hjlt := j.isLt
              have hine : i.val ≠ n - 1 := fun heq =>
                (Finset.ne_of_mem_erase hi) (Fin.ext heq)
              by_cases hj : j.val < n - 1
              · exact hDlt i j (by omega) hj
              · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by change j.val = n - 1; omega)
                rw [hjeq]
                exact hDlastcol i (by omega)
          rw [hsplit, herase0, add_zero] at hsum
          exact hsum
        ext i j
        have hilt := i.isLt
        have hjlt := j.isLt
        by_cases hi : i.val < n - 1
        · by_cases hj : j.val < n - 1
          · exact hDlt i j hi hj
          · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by change j.val = n - 1; omega)
            rw [hjeq]
            exact hDlastcol i hi
        · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by change i.val = n - 1; omega)
          rw [hieq]
          exact hDlastrow j
      have hpos_ne : (Finset.univ.filter fun r : Fin m => 0 < w r).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle0 : ∀ r : Fin m, w r ≤ 0 := by
          intro r
          by_contra hpos
          push Not at hpos
          have hmem : r ∈ Finset.univ.filter fun r : Fin m => 0 < w r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty r hmem
        have hall0 : ∀ r : Fin m, w r = 0 := by
          intro r
          have hneg : ∑ s : Fin m, (-w s) = 0 := by
            rw [Finset.sum_neg_distrib, hwsum, neg_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => neg_nonneg.mpr (hle0 s)).mp hneg
            r (Finset.mem_univ r)
          linarith
        exact hwne (funext hall0)
      rcases Finset.exists_min_image _ (fun r : Fin m => c r / w r) hpos_ne with
        ⟨r₀, hr₀mem, hr₀min⟩
      have hwr₀ : 0 < w r₀ := (Finset.mem_filter.mp hr₀mem).right
      let t : F := c r₀ / w r₀
      have htpos : 0 < t := div_pos (hcpos r₀) hwr₀
      let c₁ : Fin m → F := fun r => c r - t * w r
      have hc₁nn : ∀ r : Fin m, 0 ≤ c₁ r := by
        intro r
        dsimp only [c₁]
        by_cases hr : 0 < w r
        · have hle_t : t ≤ c r / w r := hr₀min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
          have hmul := (le_div_iff₀ hr).mp hle_t
          linarith
        · push Not at hr
          have htw : t * w r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hr
          linarith [hcpos r]
      have hc₁r₀ : c₁ r₀ = 0 := by
        dsimp only [c₁, t]
        rw [div_mul_cancel₀ _ hwr₀.ne', sub_self]
      have hc₁sum : ∑ r : Fin m, c₁ r = 1 := by
        simp only [c₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hcsum, hwsum, mul_zero, sub_zero]
      have hc₁M : M = ∑ r : Fin m, c₁ r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
        simp only [c₁, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hDzero,
          smul_zero, sub_zero, ← hM]
      let Spos : Finset (Fin m) := Finset.univ.filter fun r => 0 < c₁ r
      have hr₀not : r₀ ∉ Spos := by
        intro hmem
        have hpos := (Finset.mem_filter.mp hmem).right
        rw [hc₁r₀] at hpos
        exact lt_irrefl 0 hpos
      have hScard_lt : Spos.card < m := by
        have hlt : Spos.card < (Finset.univ : Finset (Fin m)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq => hr₀not (heq ▸ Finset.mem_univ r₀)⟩)
        simpa only [Finset.card_fin] using hlt
      have hScard_pos : 1 ≤ Spos.card := by
        by_contra h0
        have hemp : Spos = ∅ := Finset.card_eq_zero.mp (by omega)
        have hall0 : ∀ r : Fin m, c₁ r = 0 := fun r => by
          have hle0 : c₁ r ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have hmem : r ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty r hmem
          exact le_antisymm hle0 (hc₁nn r)
        have hsum0 : ∑ r : Fin m, c₁ r = 0 := Finset.sum_eq_zero fun r _ => hall0 r
        rw [hc₁sum] at hsum0
        exact one_ne_zero hsum0
      let e := Spos.orderIsoOfFin rfl
      refine ih Spos.card hScard_lt (fun j => c₁ (e j).val) (fun j => σ (e j).val) hScard_pos
        (fun i j hij => e.injective (Subtype.ext (hσinj hij)))
        (fun j => (Finset.mem_filter.mp (e j).property).right) ?_ ?_
      · rw [← hc₁sum]
        have hsum_eq : ∑ r ∈ Spos, c₁ r = ∑ r : Fin m, c₁ r :=
          Finset.sum_subset (Finset.subset_univ _) fun r _ hrnot => by
            have hle0 : c₁ r ≤ 0 := by
              by_contra hpos
              push Not at hpos
              exact hrnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩)
            exact le_antisymm hle0 (hc₁nn r)
        rw [← hsum_eq]
        exact Finset.sum_nbij (fun j : Fin Spos.card => (e j).val)
          (fun j _ => (e j).property)
          (fun i _ j _ hij => e.injective (Subtype.ext hij))
          (fun r hr => ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, by
            simp only [OrderIso.apply_symm_apply]⟩)
          (fun _ _ => rfl)
      · rw [hc₁M]
        have hsum_eq :
            ∑ r ∈ Spos, c₁ r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) =
            ∑ r : Fin m, c₁ r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) :=
          Finset.sum_subset (Finset.subset_univ _) fun r _ hrnot => by
            have hle0 : c₁ r ≤ 0 := by
              by_contra hpos
              push Not at hpos
              exact hrnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩)
            rw [le_antisymm hle0 (hc₁nn r), zero_smul]
        rw [← hsum_eq]
        exact (Finset.sum_nbij (fun j : Fin Spos.card => (e j).val)
          (fun j _ => (e j).property)
          (fun i _ j _ hij => e.injective (Subtype.ext hij))
          (fun r hr => ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, by
            simp only [OrderIso.apply_symm_apply]⟩)
          (fun _ _ => rfl)).symm

/-- **Birkhoff–von Neumann Doubly Stochastic Convex-Hull Theorem (1946/1953, All Ordered Fields):**
over every linearly ordered field `F` and for every `n : ℕ`, `M` is doubly stochastic iff it is a
strictly positive convex combination of `k` distinct permutation matrices with sharp
Carathéodory–Marcus–Ree bound `1 ≤ k ≤ (n - 1) ^ 2 + 1`. -/
theorem birkhoff_von_neumann_iff {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsDoublyStochasticMat M ↔
      ∃ (k : ℕ) (c : Fin k → F) (σ : Fin k → Equiv.Perm (Fin n)),
        1 ≤ k ∧ k ≤ (n - 1) ^ 2 + 1 ∧
        Function.Injective σ ∧
        (∀ r : Fin k, 0 < c r) ∧
        (∑ r : Fin k, c r = 1) ∧
        M = ∑ r : Fin k, c r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  constructor
  · intro hM
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, fun _ => 1, fun _ => 1, le_rfl, by decide,
        fun i j _ => Subsingleton.elim i j, fun _ => zero_lt_one,
        by simp only [Finset.sum_const, Finset.card_fin, one_smul], ?_⟩
      ext i
      exact Fin.elim0 i
    · rcases birkhoff_raw_decomp
        (Finset.univ.filter fun p : Fin n × Fin n => 0 < M p.fst p.snd).card M 1 le_rfl
        zero_le_one hM.left hM.right.left hM.right.right with ⟨w, hwnn, hwsum, hwM⟩
      let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun τ => 0 < w τ
      have hSpos : 1 ≤ S.card := by
        by_contra h0
        have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hall0 : ∀ τ, w τ = 0 := fun τ => by
          have hle : w τ ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have hmem : τ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hpos⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty τ hmem
          exact le_antisymm hle (hwnn τ)
        have hsum0 : ∑ τ : Equiv.Perm (Fin n), w τ = 0 := Finset.sum_eq_zero fun τ _ => hall0 τ
        rw [hwsum hn] at hsum0
        exact one_ne_zero hsum0
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      refine birkhoff_caratheodory_reduce hn M S.card
        (fun r => w (e r).val) (fun r => (e r).val) hSpos
        (fun i j hij => e.injective (Subtype.ext hij))
        (fun r => (Finset.mem_filter.mp (e r).property).right) ?_ ?_
      · rw [← hwsum hn]
        have hsub : ∑ τ ∈ S, w τ = ∑ τ : Equiv.Perm (Fin n), w τ :=
          Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot => by
            have hle : w τ ≤ 0 := by
              by_contra hpos
              push Not at hpos
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hpos⟩)
            exact le_antisymm hle (hwnn τ)
        rw [← hsub]
        exact Finset.sum_nbij (fun r : Fin S.card => (e r).val)
          (fun r _ => (e r).property)
          (fun i _ j _ hij => e.injective (Subtype.ext hij))
          (fun τ hτ => ⟨e.symm ⟨τ, hτ⟩, Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]⟩)
          (fun _ _ => rfl)
      · rw [hwM]
        have hsub :
            ∑ τ ∈ S, w τ • (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) =
            ∑ τ : Equiv.Perm (Fin n), w τ • (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) :=
          Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot => by
            have hle : w τ ≤ 0 := by
              by_contra hpos
              push Not at hpos
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hpos⟩)
            rw [le_antisymm hle (hwnn τ), zero_smul]
        rw [← hsub]
        exact (Finset.sum_nbij (fun r : Fin S.card => (e r).val)
          (fun r _ => (e r).property)
          (fun i _ j _ hij => e.injective (Subtype.ext hij))
          (fun τ hτ => ⟨e.symm ⟨τ, hτ⟩, Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]⟩)
          (fun _ _ => rfl)).symm
  · rintro ⟨k, c, σ, _, _, _, hcpos, hcsum, rfl⟩
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (hcpos r).le ((peqToMatrix_isDoublyStochastic (σ r)).left i j)
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin k,
          ∑ j : Fin n, c r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j = c r :=
        fun r => by
          rw [← Finset.mul_sum, (peqToMatrix_isDoublyStochastic (σ r)).right.left i, mul_one]
      simp_rw [hterm]
      exact hcsum
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin k,
          ∑ i : Fin n, c r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j = c r :=
        fun r => by
          rw [← Finset.mul_sum, (peqToMatrix_isDoublyStochastic (σ r)).right.right j, mul_one]
      simp_rw [hterm]
      exact hcsum

/-- **Birkhoff Extreme-Point Theorem (`iff`, All Ordered Fields):** using Mathlib's
`Set.extremePoints`, the extreme points of the doubly stochastic polytope over any linearly ordered
field `F` are precisely the permutation matrices `σ.toPEquiv.toMatrix`. -/
theorem extremePoints_isDoublyStochasticMat_eq_perm {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    Set.extremePoints F {M : Matrix (Fin n) (Fin n) F | IsDoublyStochasticMat M} =
      Set.range fun σ : Equiv.Perm (Fin n) =>
        (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  ext M
  constructor
  · rintro ⟨hM, hExt⟩
    rcases (birkhoff_von_neumann_iff M).mp hM with
      ⟨k, c, σ, hk1, _, hσinj, hcpos, hcsum, hMeq⟩
    by_cases hk : k = 1
    · subst hk
      refine ⟨σ 0, ?_⟩
      have hc0 : c 0 = 1 := by
        simpa only [Fin.sum_univ_one] using hcsum
      rw [hMeq]
      simp only [Fin.sum_univ_one, hc0, one_smul]
    · have hk2 : 2 ≤ k := by omega
      let r0 : Fin k := ⟨0, by omega⟩
      have hc0pos : 0 < c r0 := hcpos r0
      have hrestpos : 0 < 1 - c r0 := by
        have hsplit : ∑ r : Fin k, c r = c r0 + ∑ r ∈ Finset.univ.erase r0, c r :=
          (Finset.add_sum_erase Finset.univ c (Finset.mem_univ r0)).symm
        have hrem_ne : (Finset.univ.erase r0).Nonempty :=
          ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have hval : (1 : ℕ) = 0 := congrArg Fin.val h
            omega,
            Finset.mem_univ _⟩⟩
        have hrem_pos : 0 < ∑ r ∈ Finset.univ.erase r0, c r :=
          Finset.sum_pos (fun r _ => hcpos r) hrem_ne
        linarith
      let P0 : Matrix (Fin n) (Fin n) F := (σ r0).toPEquiv.toMatrix
      let B : Matrix (Fin n) (Fin n) F :=
        (1 - c r0)⁻¹ • ∑ r ∈ Finset.univ.erase r0,
          c r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)
      have hP0 : IsDoublyStochasticMat P0 := peqToMatrix_isDoublyStochastic (σ r0)
      have hB : IsDoublyStochasticMat B := by
        have hsum_er : ∑ r ∈ Finset.univ.erase r0, c r = 1 - c r0 := by
          have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ r0)
          linarith
        refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
        · simp only [B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hrestpos.le)
            (Finset.sum_nonneg fun r _ =>
              mul_nonneg (hcpos r).le ((peqToMatrix_isDoublyStochastic (σ r)).left i j))
        · simp only [B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm : ∀ r ∈ Finset.univ.erase r0,
              ∑ j : Fin n, c r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j = c r :=
            fun r _ => by
              rw [← Finset.mul_sum, (peqToMatrix_isDoublyStochastic (σ r)).right.left i, mul_one]
          rw [Finset.sum_congr rfl hterm, hsum_er, inv_mul_cancel₀ hrestpos.ne']
        · simp only [B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm : ∀ r ∈ Finset.univ.erase r0,
              ∑ i : Fin n, c r * ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j = c r :=
            fun r _ => by
              rw [← Finset.mul_sum, (peqToMatrix_isDoublyStochastic (σ r)).right.right j, mul_one]
          rw [Finset.sum_congr rfl hterm, hsum_er, inv_mul_cancel₀ hrestpos.ne']
      have hseg : M ∈ openSegment F P0 B := by
        refine ⟨c r0, 1 - c r0, hc0pos, hrestpos, add_sub_cancel _ _, ?_⟩
        rw [hMeq]
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun r : Fin k => c r • ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F))
          (Finset.mem_univ r0)
        rw [← hsplit]
        simp only [P0, B, smul_smul, mul_inv_cancel₀ hrestpos.ne', one_smul]
      have hP0eq : P0 = M := hExt hP0 hB hseg
      exact ⟨σ r0, hP0eq⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨peqToMatrix_isDoublyStochastic σ, fun A hA B hB hseg => ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hoff : ∀ i j : Fin n, σ i ≠ j → A i j = 0 := by
      intro i j hne
      have hentry : a * A i j + b * B i j = 0 := by
        have h := congrFun (congrFun hcomb i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, peqToMatrix_apply,
          hne, ↓reduceIte] at h
        exact h
      have h1 : 0 ≤ a * A i j := mul_nonneg ha.le (hA.left i j)
      have h2 : 0 ≤ b * B i j := mul_nonneg hb.le (hB.left i j)
      have haA : a * A i j = 0 := by linarith
      exact (mul_eq_zero.mp haA).resolve_left ha.ne'
    ext i j
    change A i j = (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) i j
    rw [peqToMatrix_apply]
    split_ifs with h
    · subst h
      have hrow := hA.right.left i
      have hsplit := Finset.add_sum_erase Finset.univ (fun k => A i k) (Finset.mem_univ (σ i))
      have herase0 : ∑ k ∈ Finset.univ.erase (σ i), A i k = 0 :=
        Finset.sum_eq_zero fun k hk => hoff i k (Finset.ne_of_mem_erase hk).symm
      rw [herase0, add_zero] at hsplit
      exact hsplit.trans hrow
    · exact hoff i j h

/-! ### 2. Hardy–Littlewood–Pólya 3-way majorization, Karamata/Schur, Muirhead, & AM–GM -/

private abbrev vecSortDesc {α : Type v} [LinearOrder α] {n : ℕ} (x : Fin n → α) : Fin n → α :=
  x ∘ Tuple.sortDesc x

/-- `x` majorizes `y` (`VecMajorizes x y`) if every leading partial sum of `y ∘ Tuple.sortDesc y`
is at most that of `x ∘ Tuple.sortDesc x`, and the total sums coincide. -/
@[expose] def VecMajorizes {F : Type u} [AddCommMonoid F] [LinearOrder F] {n : ℕ}
    (x y : Fin n → F) : Prop :=
  (∀ k : Fin n,
    (∑ i : Fin n, if i ≤ k then (y ∘ Tuple.sortDesc y) i else 0) ≤
      ∑ i : Fin n, if i ≤ k then (x ∘ Tuple.sortDesc x) i else 0) ∧
    ∑ i : Fin n, y i = ∑ i : Fin n, x i

/-- Elementary Robin Hood / pinching `T`-transform matrix `(1 - t) • 1 + t • P_{swap i j}`. -/
@[expose] def tTransformMat {F : Type u} [Ring F] {n : ℕ}
    (i j : Fin n) (t : F) : Matrix (Fin n) (Fin n) F :=
  (1 - t) • (1 : Matrix (Fin n) (Fin n) F) +
    t • ((Equiv.swap i j).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)

/-- `y` is obtained from `x` by applying a finite sequence of `T`-transforms with parameters
`0 ≤ t_r ≤ 1` (including transpositions at `t_r = 1` and the empty product `1` at `m = 0`). -/
@[expose] def IsTTransformChain {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x y : Fin n → F) : Prop :=
  ∃ (m : ℕ) (is js : Fin m → Fin n) (ts : Fin m → F),
    (∀ r : Fin m, 0 ≤ ts r ∧ ts r ≤ 1) ∧
    y = (List.ofFn fun r : Fin m => tTransformMat (is r) (js r) (ts r)).prod *ᵥ x

/-- Schur convexity of `Φ : (Fin n → F) → F`: `VecMajorizes x y → Φ y ≤ Φ x`. -/
@[expose] def IsSchurConvexFn {F : Type u} [AddCommMonoid F] [LinearOrder F] {n : ℕ}
    (Φ : (Fin n → F) → F) : Prop :=
  ∀ x y : Fin n → F, VecMajorizes x y → Φ y ≤ Φ x

/-- R. F. Muirhead's symmetric monomial sum `∑_{σ : Perm (Fin n)} ∏_{i : Fin n} x (σ i) ^ a i`. -/
@[expose] def muirheadSymSum {F : Type u} [CommSemiring F] {n : ℕ}
    (a : Fin n → ℕ) (x : Fin n → F) : F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, x (σ i) ^ a i

private theorem vecSortDesc_antitone_and_perm {α : Type v} [LinearOrder α] {n : ℕ} (x : Fin n → α) :
    Antitone (vecSortDesc x) ∧
      (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, vecSortDesc x i = x (σ i)) ∧
      ∀ (z : Fin n → α) (τ : Equiv.Perm (Fin n)),
        Antitone z → (∀ i : Fin n, z i = x (τ i)) → z = vecSortDesc x :=
  ⟨Tuple.antitone_sortDesc x, ⟨Tuple.sortDesc x, fun _ => rfl⟩, fun z τ hz hτ => by
    have hzeq : z = x ∘ τ := funext hτ
    rw [hzeq]
    exact Tuple.unique_antitone (hzeq ▸ hz) (Tuple.antitone_sortDesc x)⟩

private theorem vecSortDesc_perm_eq {α : Type v} [LinearOrder α] {n : ℕ}
    (x : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    vecSortDesc (fun i => x (τ i)) = vecSortDesc x := by
  have hspec := vecSortDesc_antitone_and_perm (fun i => x (τ i))
  rcases hspec.right.left with ⟨σ, hσ⟩
  exact (vecSortDesc_antitone_and_perm x).right.right (vecSortDesc (fun i => x (τ i))) (τ * σ)
    hspec.left (fun i => by rw [hσ i]; rfl)

private theorem vecSortDesc_eq_self_of_antitone {α : Type v} [LinearOrder α] {n : ℕ}
    {x : Fin n → α} (hx : Antitone x) : x ∘ Tuple.sortDesc x = x :=
  ((vecSortDesc_antitone_and_perm x).right.right x 1 hx (fun _ => rfl)).symm

private theorem tTransformMat_isDoublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDoublyStochasticMat (tTransformMat i j t) := by
  have h1 : IsDoublyStochasticMat (1 : Matrix (Fin n) (Fin n) F) := by
    rw [← peqToMatrix_one (R := F)]
    exact peqToMatrix_isDoublyStochastic 1
  have hswap : IsDoublyStochasticMat
      ((Equiv.swap i j).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) :=
    peqToMatrix_isDoublyStochastic (Equiv.swap i j)
  have hconv := isDoublyStochasticMat_convex hswap h1 ht0 ht1
  have heq : t • ((Equiv.swap i j).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) +
      (1 - t) • (1 : Matrix (Fin n) (Fin n) F) = tTransformMat i j t := add_comm _ _
  rw [← heq]
  exact hconv

private theorem tTransformMat_mulVec_apply {F : Type u} [Ring F] {n : ℕ}
    (i j : Fin n) (t : F) (x : Fin n → F) (r : Fin n) :
    (tTransformMat i j t *ᵥ x) r = (1 - t) * x r + t * x (Equiv.swap i j r) := by
  simp only [tTransformMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, peqToMatrix_mulVec]

private theorem isTTransformChain_refl {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x : Fin n → F) : IsTTransformChain x x :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]⟩

private theorem isTTransformChain_trans {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    {x y z : Fin n → F} (hxy : IsTTransformChain x y) (hyz : IsTTransformChain y z) :
    IsTTransformChain x z := by
  rcases hxy with ⟨m₁, is₁, js₁, ts₁, hts₁, hy⟩
  rcases hyz with ⟨m₂, is₂, js₂, ts₂, hts₂, hz⟩
  refine ⟨m₂ + m₁, Fin.append is₂ is₁, Fin.append js₂ js₁, Fin.append ts₂ ts₁, fun r => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) r
    · simp only [Fin.append_left]; exact hts₂ a
    · simp only [Fin.append_right]; exact hts₁ b
  · have hof : (List.ofFn fun r : Fin (m₂ + m₁) =>
        tTransformMat (Fin.append is₂ is₁ r) (Fin.append js₂ js₁ r) (Fin.append ts₂ ts₁ r)) =
        (List.ofFn fun r : Fin m₂ => tTransformMat (is₂ r) (js₂ r) (ts₂ r)) ++
        (List.ofFn fun r : Fin m₁ => tTransformMat (is₁ r) (js₁ r) (ts₁ r)) := by
      refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append])
        fun k hk1 hk2 => ?_
      simp only [List.length_ofFn] at hk1
      rw [List.getElem_ofFn]
      by_cases hk : k < m₂
      · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hk), List.getElem_ofFn]
        have heq : (⟨k, hk1⟩ : Fin (m₂ + m₁)) = Fin.castAdd m₁ ⟨k, hk⟩ := rfl
        rw [heq, Fin.append_left, Fin.append_left, Fin.append_left]
      · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
        have heq : (⟨k, hk1⟩ : Fin (m₂ + m₁)) = Fin.natAdd m₂ ⟨k - m₂, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_natAdd]; omega)
        rw [heq, Fin.append_right, Fin.append_right, Fin.append_right]
        simp only [List.length_ofFn]
    rw [hof, List.prod_append, ← Matrix.mulVec_mulVec, ← hy, hz]

private theorem isTTransformChain_step {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x : Fin n → F) (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTTransformChain x (tTransformMat i j t *ᵥ x) :=
  ⟨1, fun _ => i, fun _ => j, fun _ => t, fun _ => ⟨ht0, ht1⟩, by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩

private theorem isTTransformChain_of_perm {F : Type u} [Ring F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} (x : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    IsTTransformChain x (fun i => x (σ i)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => exact isTTransformChain_refl x
  | swap_mul τ a b hab ih =>
    have hstep : IsTTransformChain x (fun i => x (Equiv.swap a b i)) := by
      have heq : (fun i => x (Equiv.swap a b i)) = tTransformMat a b 1 *ᵥ x := by
        funext r
        rw [tTransformMat_mulVec_apply, sub_self, zero_mul, zero_add, one_mul]
      rw [heq]
      exact isTTransformChain_step x a b zero_le_one le_rfl
    have hrest := ih (fun i => x (Equiv.swap a b i))
    have hcomp : (fun i => x (Equiv.swap a b (τ i))) = (fun i => x ((Equiv.swap a b * τ) i)) := rfl
    rw [hcomp] at hrest
    exact isTTransformChain_trans hstep hrest

private theorem isTTransformChain_implies_doublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x y : Fin n → F} (h : IsTTransformChain x y) :
    ∃ M : Matrix (Fin n) (Fin n) F, IsDoublyStochasticMat M ∧ y = M *ᵥ x := by
  rcases h with ⟨m, is, js, ts, hts, hy⟩
  refine ⟨(List.ofFn fun r : Fin m => tTransformMat (is r) (js r) (ts r)).prod, ?_, hy⟩
  have hprod : ∀ l : List (Matrix (Fin n) (Fin n) F),
      (∀ A ∈ l, IsDoublyStochasticMat A) → IsDoublyStochasticMat l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, ← peqToMatrix_one (R := F)]
      exact peqToMatrix_isDoublyStochastic 1
    | cons A rest ih =>
      intro hall
      rw [List.prod_cons]
      exact isDoublyStochasticMat_mul (hall A (List.mem_cons_self ..))
        (ih fun B hB => hall B (List.mem_cons_of_mem A hB))
  refine hprod _ fun A hA => ?_
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
  exact tTransformMat_isDoublyStochastic (is r) (js r) (hts r).left (hts r).right

private theorem doublyStochastic_implies_vecMajorizes {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x y : Fin n → F} {M : Matrix (Fin n) (Fin n) F}
    (hM : IsDoublyStochasticMat M) (hy : y = M *ᵥ x) : VecMajorizes x y := by
  have hsum : ∑ i : Fin n, y i = ∑ i : Fin n, x i := by
    rw [hy]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin n, ∑ i : Fin n, M i j * x j = x j := fun j => by
      rw [← Finset.sum_mul, hM.right.right j, one_mul]
    simp_rw [hterm]
  refine ⟨fun k => ?_, hsum⟩
  rcases (vecSortDesc_antitone_and_perm x).right.left with ⟨σx, hσx⟩
  rcases (vecSortDesc_antitone_and_perm y).right.left with ⟨σy, hσy⟩
  have hxanti : Antitone (vecSortDesc x) := (vecSortDesc_antitone_and_perm x).left
  let N : Matrix (Fin n) (Fin n) F :=
    (σy.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) * M *
      (σx⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)
  have hN : IsDoublyStochasticMat N :=
    isDoublyStochasticMat_mul
      (isDoublyStochasticMat_mul (peqToMatrix_isDoublyStochastic σy) hM)
      (peqToMatrix_isDoublyStochastic σx⁻¹)
  have hNy : vecSortDesc y = N *ᵥ vecSortDesc x := by
    have h1 : vecSortDesc y = (σy.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) *ᵥ y := by
      funext i; rw [peqToMatrix_mulVec, hσy i]
    have h2 : x = (σx⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) *ᵥ vecSortDesc x := by
      funext i; rw [peqToMatrix_mulVec, hσx (σx⁻¹ i), perm_apply_inv]
    dsimp only [N]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h2, ← hy, ← h1]
  let c : Fin n → F := fun j => ∑ i : Fin n, if i ≤ k then N i j else 0
  have hc0 : ∀ j : Fin n, 0 ≤ c j := fun j =>
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact hN.left i j
      · exact le_rfl
  have hc1 : ∀ j : Fin n, c j ≤ 1 := fun j => by
    calc c j ≤ ∑ i : Fin n, N i j := Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact le_rfl
            · exact hN.left i j
      _ = 1 := hN.right.right j
  have hcsum : ∑ j : Fin n, c j = ∑ j : Fin n, if j ≤ k then (1 : F) else 0 := by
    simp only [c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact hN.right.left i
    · exact Finset.sum_const_zero
  have hy_part : ∑ i : Fin n, (if i ≤ k then vecSortDesc y i else 0) =
      ∑ j : Fin n, c j * vecSortDesc x j := by
    have h1 : ∑ i : Fin n, (if i ≤ k then vecSortDesc y i else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if i ≤ k then N i j else 0) * vecSortDesc x j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [hNy]; rfl
      · simp only [zero_mul, Finset.sum_const_zero]
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hdiff : (∑ i : Fin n, if i ≤ k then vecSortDesc y i else 0) -
      (∑ j : Fin n, if j ≤ k then vecSortDesc x j else 0) =
      ∑ j : Fin n, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) := by
    rw [hy_part]
    have hkx : ∑ j : Fin n, (c j - if j ≤ k then 1 else 0) * vecSortDesc x k = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcsum, sub_self, zero_mul]
    have hexp : ∑ j : Fin n, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) =
        (∑ j : Fin n, (c j - if j ≤ k then 1 else 0) * vecSortDesc x j) -
          ∑ j : Fin n, (c j - if j ≤ k then 1 else 0) * vecSortDesc x k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    rw [hexp, hkx, sub_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hle0 : ∑ j : Fin n,
      (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      have h1 : c j - 1 ≤ 0 := sub_nonpos.mpr (hc1 j)
      have h2 : 0 ≤ vecSortDesc x j - vecSortDesc x k := sub_nonneg.mpr (hxanti hjk)
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    · simp only [hjk, ↓reduceIte, sub_zero]
      have hkj : k ≤ j := le_of_not_ge hjk
      have h2 : vecSortDesc x j - vecSortDesc x k ≤ 0 := sub_nonpos.mpr (hxanti hkj)
      exact mul_nonpos_of_nonneg_of_nonpos (hc0 j) h2
  linarith

private theorem vecMajorizes_antitone_to_tTransformChain {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    ∀ (d : ℕ) (x y : Fin n → F),
      Antitone x → Antitone y → VecMajorizes x y →
      (Finset.univ.filter fun r : Fin n => x r ≠ y r).card ≤ d →
      IsTTransformChain x y := by
  intro d
  induction d with
  | zero =>
    intro x y _ _ _ hcard
    have heq : x = y := by
      funext r
      by_contra hne
      have hmem : r ∈ Finset.univ.filter fun r : Fin n => x r ≠ y r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hmem
      exact Finset.notMem_empty r hmem
    rw [heq]
    exact isTTransformChain_refl y
  | succ d ih =>
    intro x y hx hy hmaj hcard
    by_cases hxy : x = y
    · rw [hxy]; exact isTTransformChain_refl y
    · have hmaj_raw : (∀ k : Fin n,
          (∑ i : Fin n, if i ≤ k then y i else 0) ≤ ∑ i : Fin n, if i ≤ k then x i else 0) ∧
          ∑ i : Fin n, y i = ∑ i : Fin n, x i := by
        simpa only [VecMajorizes, vecSortDesc_eq_self_of_antitone hx,
          vecSortDesc_eq_self_of_antitone hy] using hmaj
      have hlt_ne : (Finset.univ.filter fun r : Fin n => x r < y r).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle : ∀ r : Fin n, y r ≤ x r := by
          intro r
          by_contra hlt
          push Not at hlt
          have hmem : r ∈ Finset.univ.filter fun r : Fin n => x r < y r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty r hmem
        have hdiff0 : ∑ r : Fin n, (x r - y r) = 0 := by
          rw [Finset.sum_sub_distrib, hmaj_raw.right, sub_self]
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sub_nonneg.mpr (hle r)).mp hdiff0
        exact hxy (funext fun r => sub_eq_zero.mp (hall0 r (Finset.mem_univ r)))
      let q : Fin n := (Finset.univ.filter fun r : Fin n => x r < y r).min' hlt_ne
      have hxq_lt_yq : x q < y q := (Finset.mem_filter.mp (Finset.min'_mem _ hlt_ne)).right
      have hq_min : ∀ r : Fin n, r < q → y r ≤ x r := by
        intro r hrq
        by_contra hlt
        push Not at hlt
        have hmem : r ∈ Finset.univ.filter fun r : Fin n => x r < y r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩
        exact not_le_of_gt hrq (Finset.min'_le _ r hmem)
      have hgt_ne : (Finset.univ.filter fun r : Fin n => r < q ∧ y r < x r).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have heq_lt : ∀ r : Fin n, r < q → y r = x r := by
          intro r hrq
          apply le_antisymm (hq_min r hrq)
          by_contra hlt
          push Not at hlt
          have hmem : r ∈ Finset.univ.filter fun r : Fin n => r < q ∧ y r < x r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq, hlt⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty r hmem
        have hsum_q : (∑ i : Fin n, if i ≤ q then x i else 0) <
            ∑ i : Fin n, if i ≤ q then y i else 0 := by
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
          · split_ifs with hiq
            · rcases eq_or_lt_of_le hiq with rfl | hlt
              · exact hxq_lt_yq.le
              · rw [heq_lt i hlt]
            · exact le_rfl
          · simp only [le_refl, ↓reduceIte]
            exact hxq_lt_yq
        exact not_le_of_gt hsum_q (hmaj_raw.left q)
      let p : Fin n := (Finset.univ.filter fun r : Fin n => r < q ∧ y r < x r).max' hgt_ne
      have hp_spec := (Finset.mem_filter.mp (Finset.max'_mem _ hgt_ne)).right
      have hpq : p < q := hp_spec.left
      have hyp_lt_xp : y p < x p := hp_spec.right
      have hmid_eq : ∀ r : Fin n, p < r → r < q → x r = y r := by
        intro r hpr hrq
        apply le_antisymm
        · by_contra hlt
          push Not at hlt
          have hmem : r ∈ Finset.univ.filter fun s : Fin n => s < q ∧ y s < x s :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq, hlt⟩
          exact not_le_of_gt hpr (Finset.le_max' _ r hmem)
        · exact hq_min r hrq
      have hxp_gt_xq : x q < x p :=
        lt_of_lt_of_le (lt_of_lt_of_le hxq_lt_yq (hy hpq.le)) hyp_lt_xp.le
      let δ : F := min (x p - y p) (y q - x q)
      have hδpos : 0 < δ := lt_min (sub_pos.mpr hyp_lt_xp) (sub_pos.mpr hxq_lt_yq)
      have hδle_p : δ ≤ x p - y p := min_le_left _ _
      have hδle_q : δ ≤ y q - x q := min_le_right _ _
      have hδlt_diff : δ < x p - x q := by
        have h1 : y q ≤ y p := hy hpq.le
        linarith
      let t : F := δ / (x p - x q)
      have ht0 : 0 ≤ t := (div_pos hδpos (sub_pos.mpr hxp_gt_xq)).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hxp_gt_xq)).mpr hδlt_diff.le
      let x' : Fin n → F := tTransformMat p q t *ᵥ x
      have hx'_p : x' p = x p - δ := by
        simp only [x', tTransformMat_mulVec_apply, Equiv.swap_apply_left, t]
        have hmul : δ / (x p - x q) * (x p - x q) = δ :=
          div_mul_cancel₀ δ (sub_ne_zero.mpr hxp_gt_xq.ne')
        linarith
      have hx'_q : x' q = x q + δ := by
        simp only [x', tTransformMat_mulVec_apply, Equiv.swap_apply_right, t]
        have hmul : δ / (x p - x q) * (x p - x q) = δ :=
          div_mul_cancel₀ δ (sub_ne_zero.mpr hxp_gt_xq.ne')
        linarith
      have hx'_other : ∀ r : Fin n, r ≠ p → r ≠ q → x' r = x r := by
        intro r hrp hrq
        simp only [x', tTransformMat_mulVec_apply, Equiv.swap_apply_of_ne_of_ne hrp hrq]
        ring
      have hx'_anti : Antitone x' := by
        intro a b hab
        have hbounds_p : y p ≤ x' p ∧ x' p ≤ x p := ⟨by linarith, by linarith⟩
        have hbounds_q : x q ≤ x' q ∧ x' q ≤ y q := ⟨by linarith, by linarith⟩
        by_cases hap : a = p
        · subst hap
          by_cases hbp : b = p
          · subst hbp; exact le_rfl
          · by_cases hbq : b = q
            · subst hbq; exact le_trans hbounds_q.right (le_trans (hy hpq.le) hbounds_p.left)
            · rw [hx'_other b hbp hbq]
              have hpb : p < b := lt_of_le_of_ne hab (Ne.symm hbp)
              by_cases hltq : b < q
              · rw [hmid_eq b hpb hltq]
                exact le_trans (hy hab) hbounds_p.left
              · exact le_trans (hx (le_of_not_gt hltq))
                  (le_trans hbounds_q.left (le_trans hbounds_q.right
                    (le_trans (hy hpq.le) hbounds_p.left)))
        · by_cases haq : a = q
          · subst haq
            by_cases hbp : b = p
            · subst hbp; exact False.elim (not_lt_of_ge hab hpq)
            · by_cases hbq : b = q
              · subst hbq; exact le_rfl
              · rw [hx'_other b hbp hbq]
                exact le_trans (hx hab) hbounds_q.left
          · rw [hx'_other a hap haq]
            by_cases hbp : b = p
            · subst hbp; exact le_trans hbounds_p.right (hx hab)
            · by_cases hbq : b = q
              · subst hbq
                by_cases hap' : a < p
                · exact le_trans (le_trans hbounds_q.right (le_trans (hy hpq.le) hbounds_p.left))
                    (le_trans hbounds_p.right (hx hap'.le))
                · have hpa : p < a := lt_of_le_of_ne (le_of_not_gt hap') (Ne.symm hap)
                  have haq' : a < q := lt_of_le_of_ne hab haq
                  rw [hmid_eq a hpa haq']
                  exact le_trans hbounds_q.right (hy hab)
              · rw [hx'_other b hbp hbq]
                exact hx hab
      have hx'_maj : VecMajorizes x' y := by
        have hsum_eq : ∑ i : Fin n, x' i = ∑ i : Fin n, x i := by
          have hds := tTransformMat_isDoublyStochastic p q ht0 ht1
          simp only [x', Matrix.mulVec, dotProduct]
          rw [Finset.sum_comm]
          have hterm : ∀ j : Fin n, ∑ i : Fin n, tTransformMat p q t i j * x j = x j := fun j => by
            rw [← Finset.sum_mul, hds.right.right j, one_mul]
          simp_rw [hterm]
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone hx'_anti,
          vecSortDesc_eq_self_of_antitone hy, hsum_eq]
        refine ⟨fun k => ?_, hmaj_raw.right⟩
        by_cases hkp : k < p
        · have heq : ∑ i : Fin n, (if i ≤ k then x' i else 0) =
              ∑ i : Fin n, if i ≤ k then x i else 0 :=
            Finset.sum_congr rfl fun i _ => by
              split_ifs with hik
              · exact hx'_other i (ne_of_lt (lt_of_le_of_lt hik hkp))
                  (ne_of_lt (lt_of_le_of_lt hik (lt_trans hkp hpq)))
              · rfl
          rw [heq]
          exact hmaj_raw.left k
        · by_cases hkq : k < q
          · have hpk : p ≤ k := le_of_not_gt hkp
            have hsum_x' : (∑ i : Fin n, if i ≤ k then x' i else 0) =
                (∑ i : Fin n, if i ≤ k then x i else 0) - δ := by
              have hdiff : (∑ i : Fin n, if i ≤ k then x' i else 0) -
                  (∑ i : Fin n, if i ≤ k then x i else 0) = -δ := by
                rw [← Finset.sum_sub_distrib]
                have hterm : ∀ i : Fin n,
                    (if i ≤ k then x' i else 0) - (if i ≤ k then x i else 0) =
                    if i = p then -δ else 0 := fun i => by
                  by_cases hip : i = p
                  · subst hip
                    simp only [hpk, ↓reduceIte, hx'_p]
                    ring
                  · simp only [hip, ↓reduceIte]
                    split_ifs with hik
                    · rw [hx'_other i hip (ne_of_lt (lt_of_le_of_lt hik hkq)), sub_self]
                    · rw [sub_self]
                simp_rw [hterm]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              linarith
            rw [hsum_x']
            rcases le_total (x p - y p) (y q - x q) with hcase | hcase
            · have hδeq : δ = x p - y p := min_eq_left hcase
              rw [hδeq]
              have hterm_le : ∀ i : Fin n,
                  (if i ≤ k then y i else 0) ≤
                    (if i ≤ k then x i else 0) - (if i = p then x p - y p else 0) := fun i => by
                by_cases hip : i = p
                · subst hip
                  simp only [hpk, ↓reduceIte]
                  linarith
                · simp only [hip, ↓reduceIte, sub_zero]
                  split_ifs with hik
                  · exact hq_min i (lt_of_le_of_lt hik hkq)
                  · exact le_rfl
              calc
                ∑ i : Fin n, (if i ≤ k then y i else 0)
                    ≤ ∑ i : Fin n, ((if i ≤ k then x i else 0) -
                        if i = p then x p - y p else 0) := Finset.sum_le_sum fun i _ => hterm_le i
                _ = (∑ i : Fin n, if i ≤ k then x i else 0) - (x p - y p) := by
                  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
            · have hδeq : δ = y q - x q := min_eq_right hcase
              rw [hδeq]
              have htail : (∑ i : Fin n, if i ≤ q then y i else 0) -
                  (∑ i : Fin n, if i ≤ k then y i else 0) =
                  ((∑ i : Fin n, if i ≤ q then x i else 0) -
                    (∑ i : Fin n, if i ≤ k then x i else 0)) + (y q - x q) := by
                have hdiff_y : (∑ i : Fin n, if i ≤ q then y i else 0) -
                    (∑ i : Fin n, if i ≤ k then y i else 0) =
                    ∑ i : Fin n, if k < i ∧ i ≤ q then y i else 0 := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hik : i ≤ k
                  · have hiq : i ≤ q := le_trans hik hkq.le
                    simp only [hik, hiq, not_lt_of_ge hik, false_and, ↓reduceIte, sub_self]
                  · have hki : k < i := lt_of_not_ge hik
                    by_cases hiq : i ≤ q
                    · simp only [hik, hiq, hki, and_self, ↓reduceIte, sub_zero]
                    · simp only [hik, hiq, and_false, ↓reduceIte, sub_self]
                have hdiff_x : (∑ i : Fin n, if i ≤ q then x i else 0) -
                    (∑ i : Fin n, if i ≤ k then x i else 0) =
                    ∑ i : Fin n, if k < i ∧ i ≤ q then x i else 0 := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hik : i ≤ k
                  · have hiq : i ≤ q := le_trans hik hkq.le
                    simp only [hik, hiq, not_lt_of_ge hik, false_and, ↓reduceIte, sub_self]
                  · have hki : k < i := lt_of_not_ge hik
                    by_cases hiq : i ≤ q
                    · simp only [hik, hiq, hki, and_self, ↓reduceIte, sub_zero]
                    · simp only [hik, hiq, and_false, ↓reduceIte, sub_self]
                rw [hdiff_y, hdiff_x]
                have hsub : (∑ i : Fin n, if k < i ∧ i ≤ q then y i else 0) -
                    (∑ i : Fin n, if k < i ∧ i ≤ q then x i else 0) = y q - x q := by
                  rw [← Finset.sum_sub_distrib]
                  have hterm : ∀ i : Fin n,
                      (if k < i ∧ i ≤ q then y i else 0) - (if k < i ∧ i ≤ q then x i else 0) =
                      if i = q then y q - x q else 0 := fun i => by
                    by_cases hiq : i = q
                    · subst hiq
                      simp only [hkq, le_refl, and_self, ↓reduceIte]
                    · simp only [hiq, ↓reduceIte]
                      split_ifs with hcond
                      · have hpi : p < i := lt_of_le_of_lt hpk hcond.left
                        have hiq' : i < q := lt_of_le_of_ne hcond.right hiq
                        rw [hmid_eq i hpi hiq', sub_self]
                      · rw [sub_self]
                  simp_rw [hterm]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                linarith
              linarith [hmaj_raw.left q]
          · have hqk : q ≤ k := le_of_not_gt hkq
            have hpk : p ≤ k := le_trans hpq.le hqk
            have heq : ∑ i : Fin n, (if i ≤ k then x' i else 0) =
                ∑ i : Fin n, if i ≤ k then x i else 0 := by
              have hdiff : (∑ i : Fin n, if i ≤ k then x' i else 0) -
                  (∑ i : Fin n, if i ≤ k then x i else 0) = 0 := by
                rw [← Finset.sum_sub_distrib]
                have hterm : ∀ i : Fin n,
                    (if i ≤ k then x' i else 0) - (if i ≤ k then x i else 0) =
                    (if i = p then -δ else 0) + (if i = q then δ else 0) := fun i => by
                  by_cases hip : i = p
                  · subst hip
                    simp only [hpk, hpq.ne, ↓reduceIte, hx'_p, add_zero]
                    ring
                  · by_cases hiq : i = q
                    · subst hiq
                      simp only [hqk, hip, ↓reduceIte, hx'_q, zero_add]
                      ring
                    · simp only [hip, hiq, ↓reduceIte, add_zero]
                      split_ifs
                      · rw [hx'_other i hip hiq, sub_self]
                      · rw [sub_self]
                simp_rw [hterm]
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte, neg_add_cancel]
              linarith
            rw [heq]
            exact hmaj_raw.left k
      have hcard' : (Finset.univ.filter fun r : Fin n => x' r ≠ y r).card ≤ d := by
        have hsub : (Finset.univ.filter fun r : Fin n => x' r ≠ y r) ⊂
            (Finset.univ.filter fun r : Fin n => x r ≠ y r) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr => ?_, fun heq => ?_⟩
          · have hne' := (Finset.mem_filter.mp hr).right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            by_cases hrp : r = p
            · subst hrp; exact hyp_lt_xp.ne'
            · by_cases hrq : r = q
              · subst hrq; exact hxq_lt_yq.ne
              · rwa [hx'_other r hrp hrq] at hne'
          · rcases le_total (x p - y p) (y q - x q) with hcase | hcase
            · have hmem : p ∈ Finset.univ.filter fun r : Fin n => x r ≠ y r :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ p, hyp_lt_xp.ne'⟩
              rw [← heq] at hmem
              have hne' := (Finset.mem_filter.mp hmem).right
              apply hne'
              rw [hx'_p]
              dsimp only [δ]
              rw [min_eq_left hcase]
              ring
            · have hmem : q ∈ Finset.univ.filter fun r : Fin n => x r ≠ y r :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxq_lt_yq.ne⟩
              rw [← heq] at hmem
              have hne' := (Finset.mem_filter.mp hmem).right
              apply hne'
              rw [hx'_q]
              dsimp only [δ]
              rw [min_eq_right hcase]
              ring
        have hlt := Finset.card_lt_card hsub
        omega
      exact isTTransformChain_trans (isTTransformChain_step x p q ht0 ht1)
        (ih x' y hx'_anti hy hx'_maj hcard')

private theorem hardy_littlewood_polya_majorization_tfae {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    (VecMajorizes x y ↔ ∃ M : Matrix (Fin n) (Fin n) F, IsDoublyStochasticMat M ∧ y = M *ᵥ x) ∧
    (VecMajorizes x y ↔ IsTTransformChain x y) ∧
    ((∃ M : Matrix (Fin n) (Fin n) F, IsDoublyStochasticMat M ∧ y = M *ᵥ x) ↔
      IsTTransformChain x y) := by
  have hMT : VecMajorizes x y → IsTTransformChain x y := by
    intro hmaj
    rcases (vecSortDesc_antitone_and_perm x).right.left with ⟨σx, hσx⟩
    rcases (vecSortDesc_antitone_and_perm y).right.left with ⟨σy, hσy⟩
    have h1 : IsTTransformChain x (vecSortDesc x) := by
      have heq : vecSortDesc x = fun i => x (σx i) := funext hσx
      rw [heq]
      exact isTTransformChain_of_perm x σx
    have hmaj_sort : VecMajorizes (vecSortDesc x) (vecSortDesc y) := by
      have hxsum : ∑ i : Fin n, vecSortDesc x i = ∑ i : Fin n, x i := by
        simp_rw [hσx]
        exact Equiv.sum_comp σx x
      have hysum : ∑ i : Fin n, vecSortDesc y i = ∑ i : Fin n, y i := by
        simp_rw [hσy]
        exact Equiv.sum_comp σy y
      refine ⟨?_, by rw [hysum, hxsum]; exact hmaj.right⟩
      rw [vecSortDesc_eq_self_of_antitone (vecSortDesc_antitone_and_perm x).left,
        vecSortDesc_eq_self_of_antitone (vecSortDesc_antitone_and_perm y).left]
      exact hmaj.left
    have h2 : IsTTransformChain (vecSortDesc x) (vecSortDesc y) :=
      vecMajorizes_antitone_to_tTransformChain _ (vecSortDesc x) (vecSortDesc y)
        (vecSortDesc_antitone_and_perm x).left (vecSortDesc_antitone_and_perm y).left
        hmaj_sort le_rfl
    have h3 : IsTTransformChain (vecSortDesc y) y := by
      have heq : y = fun i => vecSortDesc y (σy⁻¹ i) := by
        funext i
        rw [hσy (σy⁻¹ i), perm_apply_inv]
      conv_rhs => rw [heq]
      exact isTTransformChain_of_perm (vecSortDesc y) σy⁻¹
    exact isTTransformChain_trans (isTTransformChain_trans h1 h2) h3
  have hTD : IsTTransformChain x y →
      ∃ M : Matrix (Fin n) (Fin n) F, IsDoublyStochasticMat M ∧ y = M *ᵥ x :=
    isTTransformChain_implies_doublyStochastic
  have hDM : (∃ M : Matrix (Fin n) (Fin n) F, IsDoublyStochasticMat M ∧ y = M *ᵥ x) →
      VecMajorizes x y := fun ⟨_, hM, hy⟩ => doublyStochastic_implies_vecMajorizes hM hy
  exact ⟨⟨fun h => hTD (hMT h), hDM⟩,
    ⟨hMT, fun h => hDM (hTD h)⟩,
    ⟨fun h => hMT (hDM h), hTD⟩⟩

/-- **Hardy–Littlewood–Pólya Majorization Theorem (1929/1934, Doubly Stochastic Form):** over every
linearly ordered field `F`, `VecMajorizes x y` iff `y = M *ᵥ x` for a doubly stochastic `M`. -/
theorem vecMajorizes_iff_exists_doublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔ ∃ M : Matrix (Fin n) (Fin n) F, IsDoublyStochasticMat M ∧ y = M *ᵥ x :=
  (hardy_littlewood_polya_majorization_tfae x y).left

/-- **Hardy–Littlewood–Pólya Majorization Theorem (1929/1934, `T`-Transform Form):** over every
linearly ordered field `F`, `VecMajorizes x y` iff `y` is obtained from `x` by a finite chain of
elementary pinching `T`-transforms. -/
theorem vecMajorizes_iff_isTTransformChain {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔ IsTTransformChain x y :=
  (hardy_littlewood_polya_majorization_tfae x y).right.left

private theorem convexOn_tTransform_sum_le {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {φ : F → F} (hφ : ConvexOn F Set.univ φ)
    (x : Fin n → F) (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ r : Fin n, φ ((tTransformMat i j t *ᵥ x) r) ≤ ∑ r : Fin n, φ (x r) := by
  by_cases hij : i = j
  · subst hij
    have heq : ∀ r : Fin n, (tTransformMat i i t *ᵥ x) r = x r := fun r => by
      rw [tTransformMat_mulVec_apply, Equiv.swap_self, Equiv.refl_apply]
      ring
    simp_rw [heq]
    exact le_rfl
  · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hpi : φ ((tTransformMat i j t *ᵥ x) i) ≤ (1 - t) * φ (x i) + t * φ (x j) := by
      rw [tTransformMat_mulVec_apply, Equiv.swap_apply_left]
      exact hφ.right (Set.mem_univ (x i)) (Set.mem_univ (x j)) h1t ht0 (sub_add_cancel 1 t)
    have hpj : φ ((tTransformMat i j t *ᵥ x) j) ≤ (1 - t) * φ (x j) + t * φ (x i) := by
      rw [tTransformMat_mulVec_apply, Equiv.swap_apply_right]
      exact hφ.right (Set.mem_univ (x j)) (Set.mem_univ (x i)) h1t ht0 (sub_add_cancel 1 t)
    have hpair : φ ((tTransformMat i j t *ᵥ x) i) + φ ((tTransformMat i j t *ᵥ x) j) ≤
        φ (x i) + φ (x j) := by linarith
    have hsplitL : ∑ r : Fin n, φ ((tTransformMat i j t *ᵥ x) r) =
        φ ((tTransformMat i j t *ᵥ x) i) + φ ((tTransformMat i j t *ᵥ x) j) +
          ∑ r ∈ (Finset.univ.erase i).erase j, φ ((tTransformMat i j t *ᵥ x) r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        add_assoc]
    have hsplitR : ∑ r : Fin n, φ (x r) =
        φ (x i) + φ (x j) + ∑ r ∈ (Finset.univ.erase i).erase j, φ (x r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        add_assoc]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, φ ((tTransformMat i j t *ᵥ x) r) =
        ∑ r ∈ (Finset.univ.erase i).erase j, φ (x r) :=
      Finset.sum_congr rfl fun r hr => by
        have hrj : r ≠ j := Finset.ne_of_mem_erase hr
        have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        rw [tTransformMat_mulVec_apply, Equiv.swap_apply_of_ne_of_ne hri hrj]
        congr 1
        ring
    rw [hsplitL, hsplitR, hrest]
    linarith

private theorem karamata_majorization_iff_and_schur {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    (VecMajorizes x y ↔
      ∀ φ : F → F, ConvexOn F Set.univ φ → ∑ i : Fin n, φ (y i) ≤ ∑ i : Fin n, φ (x i)) ∧
    ∀ φ : F → F, ConvexOn F Set.univ φ →
      IsSchurConvexFn (fun z : Fin n → F => ∑ i : Fin n, φ (z i)) := by
  have hfwd : ∀ (u v : Fin n → F) (φ : F → F),
      ConvexOn F Set.univ φ → VecMajorizes u v → ∑ i : Fin n, φ (v i) ≤ ∑ i : Fin n, φ (u i) := by
    intro u v φ hφ hmaj
    rcases ((hardy_littlewood_polya_majorization_tfae u v).right.left).mp hmaj with
      ⟨m, is, js, ts, hts, hv⟩
    rw [hv]
    clear hmaj hv v
    induction m with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
      exact le_rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
      have hstep := convexOn_tTransform_sum_le hφ
        ((List.ofFn fun r : Fin m => tTransformMat (is r.succ) (js r.succ) (ts r.succ)).prod *ᵥ u)
        (is 0) (js 0) (hts 0).left (hts 0).right
      exact hstep.trans (ih (fun r => is r.succ) (fun r => js r.succ) (fun r => ts r.succ)
        (fun r => hts r.succ))
  refine ⟨⟨fun hmaj φ hφ => hfwd x y φ hφ hmaj, fun hall => ?_⟩,
    fun φ hφ u v hmaj => hfwd u v φ hφ hmaj⟩
  have hconv_id : ConvexOn F Set.univ (fun u : F => u) :=
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab => by
      simp only [smul_eq_mul]; exact le_rfl⟩
  have hconv_neg : ConvexOn F Set.univ (fun u : F => -u) :=
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab => by
      simp only [smul_eq_mul]; linarith⟩
  have hsum_le : ∑ i : Fin n, y i ≤ ∑ i : Fin n, x i := hall (fun u => u) hconv_id
  have hsum_ge : ∑ i : Fin n, x i ≤ ∑ i : Fin n, y i := by
    have h := hall (fun u => -u) hconv_neg
    simp only [Finset.sum_neg_distrib] at h
    linarith
  refine ⟨fun k => ?_, le_antisymm hsum_le hsum_ge⟩
  let c : F := vecSortDesc x k
  let φk : F → F := fun u => max (u - c) 0
  have hconv_k : ConvexOn F Set.univ φk :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab => by
      simp only [φk, smul_eq_mul, max_le_iff]
      constructor
      · have h1 : u - c ≤ max (u - c) 0 := le_max_left _ _
        have h2 : v - c ≤ max (v - c) 0 := le_max_left _ _
        have hmul1 : a * (u - c) ≤ a * max (u - c) 0 := mul_le_mul_of_nonneg_left h1 ha
        have hmul2 : b * (v - c) ≤ b * max (v - c) 0 := mul_le_mul_of_nonneg_left h2 hb
        have hcomb : a * u + b * v - c = a * (u - c) + b * (v - c) := by
          have hc : c = (a + b) * c := by rw [hab, one_mul]
          linarith
        linarith
      · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
  have hineq := hall φk hconv_k
  rcases (vecSortDesc_antitone_and_perm x).right.left with ⟨σx, hσx⟩
  rcases (vecSortDesc_antitone_and_perm y).right.left with ⟨σy, hσy⟩
  have hxsum : ∑ i : Fin n, φk (x i) = ∑ i : Fin n, φk (vecSortDesc x i) := by
    simp_rw [hσx]
    exact (Equiv.sum_comp σx (fun u => φk (x u))).symm
  have hysum : ∑ i : Fin n, φk (y i) = ∑ i : Fin n, φk (vecSortDesc y i) := by
    simp_rw [hσy]
    exact (Equiv.sum_comp σy (fun u => φk (y u))).symm
  rw [hxsum, hysum] at hineq
  have hx_eval : ∑ i : Fin n, φk (vecSortDesc x i) =
      ∑ i : Fin n, if i ≤ k then vecSortDesc x i - c else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxanti := (vecSortDesc_antitone_and_perm x).left
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte, φk]
      exact max_eq_left (sub_nonneg.mpr (hxanti hik))
    · have hki : k ≤ i := le_of_not_ge hik
      simp only [hik, ↓reduceIte, φk]
      exact max_eq_right (sub_nonpos.mpr (hxanti hki))
  have hy_lb : ∑ i : Fin n, (if i ≤ k then vecSortDesc y i - c else 0) ≤
      ∑ i : Fin n, φk (vecSortDesc y i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hle_diff : ∑ i : Fin n, (if i ≤ k then vecSortDesc y i - c else 0) ≤
      ∑ i : Fin n, (if i ≤ k then vecSortDesc x i - c else 0) :=
    le_trans hy_lb (hineq.trans_eq hx_eval)
  have hsub_y : ∑ i : Fin n, (if i ≤ k then vecSortDesc y i - c else 0) =
      (∑ i : Fin n, if i ≤ k then vecSortDesc y i else 0) -
        ∑ i : Fin n, if i ≤ k then c else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hsub_x : ∑ i : Fin n, (if i ≤ k then vecSortDesc x i - c else 0) =
      (∑ i : Fin n, if i ≤ k then vecSortDesc x i else 0) -
        ∑ i : Fin n, if i ≤ k then c else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hsub_y, hsub_x] at hle_diff
  linarith

/-- **J. Karamata's Two-Way Convex Majorization Inequality (1932):** over every linearly ordered
field `F`, `VecMajorizes x y` iff `∑ i, φ (y i) ≤ ∑ i, φ (x i)` for every `ConvexOn F Set.univ`
function `φ : F → F`. -/
theorem karamata_majorization_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔
      ∀ φ : F → F, ConvexOn F Set.univ φ → ∑ i : Fin n, φ (y i) ≤ ∑ i : Fin n, φ (x i) :=
  (karamata_majorization_iff_and_schur x y).left

/-- Separable sums of convex functions are Schur-convex over every linearly ordered field `F`. -/
theorem isSchurConvexFn_sum_of_convexOn {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {φ : F → F} (hφ : ConvexOn F Set.univ φ) :
    IsSchurConvexFn (fun z : Fin n → F => ∑ i : Fin n, φ (z i)) :=
  (karamata_majorization_iff_and_schur (0 : Fin n → F) 0).right φ hφ

/-- Algebraic Schur criterion: `Φ : (Fin n → F) → F` is Schur-convex iff it is permutation-symmetric
and nonincreasing under every elementary `2`-coordinate pinching `T`-transform. -/
theorem isSchurConvexFn_iff_symm_pinch {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (Φ : (Fin n → F) → F) :
    IsSchurConvexFn Φ ↔
      (∀ (x : Fin n → F) (σ : Equiv.Perm (Fin n)), Φ (fun i => x (σ i)) = Φ x) ∧
      ∀ (x : Fin n → F) (i j : Fin n) (t : F),
        0 ≤ t → t ≤ 1 → Φ (tTransformMat i j t *ᵥ x) ≤ Φ x := by
  constructor
  · intro hS
    refine ⟨fun x σ => ?_, fun x i j t ht0 ht1 => ?_⟩
    · have h1 : VecMajorizes x (fun i => x (σ i)) :=
        ((hardy_littlewood_polya_majorization_tfae x (fun i => x (σ i))).right.left).mpr
          (isTTransformChain_of_perm x σ)
      have h2 : VecMajorizes (fun i => x (σ i)) x := by
        have heq : x = fun i => (fun j => x (σ j)) (σ⁻¹ i) := by
          funext i; exact (congrArg x (perm_apply_inv σ i)).symm
        have hch := isTTransformChain_of_perm (fun j => x (σ j)) σ⁻¹
        rw [← heq] at hch
        exact ((hardy_littlewood_polya_majorization_tfae _ _).right.left).mpr hch
      exact le_antisymm (hS _ _ h1) (hS _ _ h2)
    · have hmaj : VecMajorizes x (tTransformMat i j t *ᵥ x) :=
        ((hardy_littlewood_polya_majorization_tfae _ _).right.left).mpr
          (isTTransformChain_step x i j ht0 ht1)
      exact hS _ _ hmaj
  · rintro ⟨_, hpinch⟩ x y hmaj
    rcases ((hardy_littlewood_polya_majorization_tfae x y).right.left).mp hmaj with
      ⟨m, is, js, ts, hts, hy⟩
    rw [hy]
    clear hmaj hy y
    induction m with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
      exact le_rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact (hpinch _ (is 0) (js 0) (ts 0) (hts 0).left (hts 0).right).trans
        (ih (fun r => is r.succ) (fun r => js r.succ) (fun r => ts r.succ)
          (fun r => hts r.succ))

private theorem muirhead_pinch_le {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {a : Fin n → ℕ} {p q : Fin n} (hpq : p ≠ q) {δ : ℕ}
    (hδ : a q + δ ≤ a p - δ) (hδp : δ ≤ a p) {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    let a' : Fin n → ℕ := fun i => if i = p then a p - δ else if i = q then a q + δ else a i
    muirheadSymSum a' x ≤ muirheadSymSum a x := by
  intro a'
  have hswap_step : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, x (σ i) ^ a' i) + (∏ i : Fin n, x ((σ * Equiv.swap p q) i) ^ a' i) ≤
      (∏ i : Fin n, x (σ i) ^ a i) + (∏ i : Fin n, x ((σ * Equiv.swap p q) i) ^ a i) := by
    intro σ
    set u : F := x (σ p)
    set v : F := x (σ q)
    have hu : 0 ≤ u := hx (σ p)
    have hv : 0 ≤ v := hx (σ q)
    set R : F := ∏ i ∈ (Finset.univ.erase p).erase q, x (σ i) ^ a i
    have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => pow_nonneg (hx (σ i)) _
    have hrest_a' : ∀ i ∈ (Finset.univ.erase p).erase q, a' i = a i := fun i hi => by
      have hiq : i ≠ q := Finset.ne_of_mem_erase hi
      have hip : i ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp only [a', hip, hiq, ↓reduceIte]
    have hrest_sw : ∀ i ∈ (Finset.univ.erase p).erase q, (σ * Equiv.swap p q) i = σ i :=
      fun i hi => by
        have hiq : i ≠ q := Finset.ne_of_mem_erase hi
        have hip : i ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hip hiq]
    have hsplit : ∀ (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n)),
        (∏ i : Fin n, x (τ i) ^ e i) =
          x (τ p) ^ e p * x (τ q) ^ e q * ∏ i ∈ (Finset.univ.erase p).erase q, x (τ i) ^ e i :=
      fun e τ => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) _
            (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩),
          mul_assoc]
    have h1 : ∏ i : Fin n, x (σ i) ^ a i = u ^ a p * v ^ a q * R := hsplit a σ
    have h2 : ∏ i : Fin n, x ((σ * Equiv.swap p q) i) ^ a i = v ^ a p * u ^ a q * R := by
      rw [hsplit a (σ * Equiv.swap p q)]
      have hr : ∏ i ∈ (Finset.univ.erase p).erase q, x ((σ * Equiv.swap p q) i) ^ a i = R :=
        Finset.prod_congr rfl fun i hi => by rw [hrest_sw i hi]
      rw [hr]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, u, v]
    have h3 : ∏ i : Fin n, x (σ i) ^ a' i = u ^ (a p - δ) * v ^ (a q + δ) * R := by
      rw [hsplit a' σ]
      have hr : ∏ i ∈ (Finset.univ.erase p).erase q, x (σ i) ^ a' i = R :=
        Finset.prod_congr rfl fun i hi => by rw [hrest_a' i hi]
      rw [hr]
      simp only [a', ↓reduceIte, Ne.symm hpq, u, v]
    have h4 : ∏ i : Fin n, x ((σ * Equiv.swap p q) i) ^ a' i =
        v ^ (a p - δ) * u ^ (a q + δ) * R := by
      rw [hsplit a' (σ * Equiv.swap p q)]
      have hr : ∏ i ∈ (Finset.univ.erase p).erase q, x ((σ * Equiv.swap p q) i) ^ a' i = R :=
        Finset.prod_congr rfl fun i hi => by rw [hrest_a' i hi, hrest_sw i hi]
      rw [hr]
      simp only [a', ↓reduceIte, Ne.symm hpq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, u, v]
    rw [h1, h2, h3, h4]
    have hdiff : (u ^ a p * v ^ a q + v ^ a p * u ^ a q) -
        (u ^ (a p - δ) * v ^ (a q + δ) + v ^ (a p - δ) * u ^ (a q + δ)) =
        u ^ a q * v ^ a q * (u ^ (a p - δ - a q) - v ^ (a p - δ - a q)) * (u ^ δ - v ^ δ) := by
      have hα : a q + (a p - δ - a q) + δ = a p := by omega
      have hα' : a q + (a p - δ - a q) = a p - δ := by omega
      have h_ap : ∀ z : F, z ^ a p = z ^ a q * z ^ (a p - δ - a q) * z ^ δ := fun z => by
        rw [← pow_add, ← pow_add, hα]
      have h_ap' : ∀ z : F, z ^ (a p - δ) = z ^ a q * z ^ (a p - δ - a q) := fun z => by
        rw [← pow_add, hα']
      have h_aq' : ∀ z : F, z ^ (a q + δ) = z ^ a q * z ^ δ := fun z => pow_add z (a q) δ
      rw [h_ap u, h_ap v, h_ap' u, h_ap' v, h_aq' u, h_aq' v]
      ring
    have hfac : 0 ≤ (u ^ (a p - δ - a q) - v ^ (a p - δ - a q)) * (u ^ δ - v ^ δ) := by
      rcases le_total v u with hvu | huv
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))
          (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _))
          (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _))
    have hcore : u ^ (a p - δ) * v ^ (a q + δ) + v ^ (a p - δ) * u ^ (a q + δ) ≤
        u ^ a p * v ^ a q + v ^ a p * u ^ a q := by
      have hnn : 0 ≤ u ^ a q * v ^ a q *
          (u ^ (a p - δ - a q) - v ^ (a p - δ - a q)) * (u ^ δ - v ^ δ) := by
        rw [mul_assoc (u ^ a q * v ^ a q)]
        exact mul_nonneg (mul_nonneg (pow_nonneg hu (a q)) (pow_nonneg hv (a q))) hfac
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcore hR
    linarith
  have hsum2 : muirheadSymSum a' x + muirheadSymSum a' x ≤
      muirheadSymSum a x + muirheadSymSum a x := by
    have hreindex : ∀ (e : Fin n → ℕ),
        muirheadSymSum e x = ∑ σ : Equiv.Perm (Fin n),
          ∏ i : Fin n, x ((σ * Equiv.swap p q) i) ^ e i := fun e =>
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap p q))
        (fun τ => ∏ i : Fin n, x (τ i) ^ e i)).symm
    conv_lhs => rhs; rw [hreindex a']
    conv_rhs => rhs; rw [hreindex a]
    simp only [muirheadSymSum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hswap_step σ
  linarith

private theorem vecMajorizes_nat_antitone_muirhead_le {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    ∀ (d : ℕ) (a b : Fin n → ℕ),
      Antitone a → Antitone b →
      VecMajorizes (fun i => (a i : F)) (fun i => (b i : F)) →
      (Finset.univ.filter fun r : Fin n => a r ≠ b r).card ≤ d →
      ∀ x : Fin n → F, (∀ i : Fin n, 0 ≤ x i) → muirheadSymSum b x ≤ muirheadSymSum a x := by
  intro d
  induction d with
  | zero =>
    intro a b _ _ _ hcard x _
    have heq : a = b := by
      funext r
      by_contra hne
      have hmem : r ∈ Finset.univ.filter fun r : Fin n => a r ≠ b r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hmem
      exact Finset.notMem_empty r hmem
    rw [heq]
  | succ d ih =>
    intro a b ha hb hmaj hcard x hx
    by_cases hab : a = b
    · rw [hab]
    · have haF : Antitone (fun i => (a i : F)) := fun i j hij => Nat.cast_le.mpr (ha hij)
      have hbF : Antitone (fun i => (b i : F)) := fun i j hij => Nat.cast_le.mpr (hb hij)
      have hmaj_nat : (∀ k : Fin n,
            (∑ i : Fin n, if i ≤ k then b i else 0) ≤ ∑ i : Fin n, if i ≤ k then a i else 0) ∧
          ∑ i : Fin n, b i = ∑ i : Fin n, a i := by
        have hraw := hmaj
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone haF,
          vecSortDesc_eq_self_of_antitone hbF] at hraw
        refine ⟨fun k => ?_, ?_⟩
        · have hk := hraw.left k
          have h1 : ((∑ i : Fin n, if i ≤ k then b i else 0 : ℕ) : F) =
              ∑ i : Fin n, if i ≤ k then (b i : F) else 0 := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
          have h2 : ((∑ i : Fin n, if i ≤ k then a i else 0 : ℕ) : F) =
              ∑ i : Fin n, if i ≤ k then (a i : F) else 0 := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
          rw [← h1, ← h2] at hk
          exact Nat.cast_le.mp hk
        · have hs := hraw.right
          rw [← Nat.cast_sum, ← Nat.cast_sum] at hs
          exact Nat.cast_injective hs
      have hlt_ne : (Finset.univ.filter fun r : Fin n => a r < b r).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle : ∀ r : Fin n, b r ≤ a r := fun r => by
          by_contra hlt
          push Not at hlt
          have hmem : r ∈ Finset.univ.filter fun r : Fin n => a r < b r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty r hmem
        have hdiff : ∑ r : Fin n, (a r - b r) = 0 := by
          have hadd : (∑ r : Fin n, (a r - b r)) + ∑ r : Fin n, b r = ∑ r : Fin n, a r := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hle r)
          omega
        have hall0 := Finset.sum_eq_zero_iff.mp hdiff
        exact hab (funext fun r => by
          have h0 := hall0 r (Finset.mem_univ r)
          have hle_r := hle r
          omega)
      let q : Fin n := (Finset.univ.filter fun r : Fin n => a r < b r).min' hlt_ne
      have haq_lt_bq : a q < b q := (Finset.mem_filter.mp (Finset.min'_mem _ hlt_ne)).right
      have hq_min : ∀ r : Fin n, r < q → b r ≤ a r := fun r hrq => by
        by_contra hlt
        push Not at hlt
        exact not_le_of_gt hrq (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩))
      have hgt_ne : (Finset.univ.filter fun r : Fin n => r < q ∧ b r < a r).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have heq_lt : ∀ r : Fin n, r < q → b r = a r := fun r hrq =>
          le_antisymm (hq_min r hrq) (by
            by_contra hlt
            push Not at hlt
            have hmem : r ∈ Finset.univ.filter fun r : Fin n => r < q ∧ b r < a r :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq, hlt⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty r hmem)
        have hsum_q : (∑ i : Fin n, if i ≤ q then a i else 0) <
            ∑ i : Fin n, if i ≤ q then b i else 0 :=
          Finset.sum_lt_sum (fun i _ => by
            split_ifs with hiq
            · rcases eq_or_lt_of_le hiq with rfl | hlt
              · exact haq_lt_bq.le
              · rw [heq_lt i hlt]
            · exact le_rfl)
            ⟨q, Finset.mem_univ q, by simp only [le_refl, ↓reduceIte]; exact haq_lt_bq⟩
        exact not_le_of_gt hsum_q (hmaj_nat.left q)
      let p : Fin n := (Finset.univ.filter fun r : Fin n => r < q ∧ b r < a r).max' hgt_ne
      have hp_spec := (Finset.mem_filter.mp (Finset.max'_mem _ hgt_ne)).right
      have hpq : p < q := hp_spec.left
      have hbp_lt_ap : b p < a p := hp_spec.right
      have hmid_eq : ∀ r : Fin n, p < r → r < q → a r = b r := fun r hpr hrq =>
        le_antisymm (by
          by_contra hlt
          push Not at hlt
          exact not_le_of_gt hpr (Finset.le_max' _ r
            (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq, hlt⟩))) (hq_min r hrq)
      let δ : ℕ := min (a p - b p) (b q - a q)
      have hδpos : 1 ≤ δ := by
        have h1 : 1 ≤ a p - b p := by omega
        have h2 : 1 ≤ b q - a q := by omega
        exact le_min h1 h2
      have hδle_p : δ ≤ a p - b p := min_le_left _ _
      have hδle_q : δ ≤ b q - a q := min_le_right _ _
      have hbq_le_bp : b q ≤ b p := hb hpq.le
      let a' : Fin n → ℕ := fun i => if i = p then a p - δ else if i = q then a q + δ else a i
      have ha'_anti : Antitone a' := by
        intro r s hrs
        have hbp : b p ≤ a p - δ ∧ a p - δ ≤ a p := by omega
        have hbq : a q ≤ a q + δ ∧ a q + δ ≤ b q := by omega
        by_cases hrp : r = p
        · subst hrp
          by_cases hsp : s = p
          · subst hsp; exact le_rfl
          · by_cases hsq : s = q
            · subst hsq
              simp only [a', ↓reduceIte, hpq.ne.symm]
              omega
            · simp only [a', ↓reduceIte, hsp, hsq]
              have hps : p < s := lt_of_le_of_ne hrs (Ne.symm hsp)
              by_cases hsq' : s < q
              · rw [hmid_eq s hps hsq']
                exact le_trans (hb hrs) hbp.left
              · exact le_trans (ha (le_of_not_gt hsq')) (by omega)
        · by_cases hrq : r = q
          · subst hrq
            by_cases hsp : s = p
            · subst hsp; exact False.elim (not_lt_of_ge hrs hpq)
            · by_cases hsq : s = q
              · subst hsq; exact le_rfl
              · simp only [a', ↓reduceIte, hpq.ne.symm, hsp, hsq]
                exact le_trans (ha hrs) hbq.left
          · by_cases hsp : s = p
            · subst hsp
              simp only [a', ↓reduceIte, hrp, hrq]
              exact le_trans hbp.right (ha hrs)
            · by_cases hsq : s = q
              · subst hsq
                simp only [a', ↓reduceIte, hrp, hrq, hpq.ne.symm]
                by_cases hrp' : r < p
                · exact le_trans (by omega) (le_trans hbp.right (ha hrp'.le))
                · have hpr : p < r := lt_of_le_of_ne (le_of_not_gt hrp') (Ne.symm hrp)
                  have hrq' : r < q := lt_of_le_of_ne hrs hrq
                  rw [hmid_eq r hpr hrq']
                  exact le_trans hbq.right (hb hrs)
              · simp only [a', ↓reduceIte, hrp, hrq, hsp, hsq]
                exact ha hrs
      have hpinch : muirheadSymSum a' x ≤ muirheadSymSum a x :=
        muirhead_pinch_le hpq.ne (by omega) (by omega) hx
      have ha'_maj : VecMajorizes (fun i => (a' i : F)) (fun i => (b i : F)) := by
        have ha'F : Antitone (fun i => (a' i : F)) := fun i j hij => Nat.cast_le.mpr (ha'_anti hij)
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone ha'F, vecSortDesc_eq_self_of_antitone hbF]
        have hsum_a' : ∑ i : Fin n, (a' i : F) = ∑ i : Fin n, (a i : F) := by
          have hdiff : ∑ i : Fin n, ((a' i : F) - (a i : F)) = 0 := by
            have hterm : ∀ i : Fin n, (a' i : F) - (a i : F) =
                (if i = p then -(δ : F) else 0) + (if i = q then (δ : F) else 0) := fun i => by
              by_cases hip : i = p
              · subst hip
                simp only [a', ↓reduceIte, hpq.ne, add_zero, Nat.cast_sub (by omega : δ ≤ a p)]
                ring
              · by_cases hiq : i = q
                · subst hiq
                  simp only [a', ↓reduceIte, hip, zero_add, Nat.cast_add]
                  ring
                · simp only [a', ↓reduceIte, hip, hiq, add_zero, sub_self]
            simp_rw [hterm]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              neg_add_cancel]
          rw [Finset.sum_sub_distrib] at hdiff
          linarith
        refine ⟨fun k => ?_, ?_⟩
        · have hle_nat : (∑ i : Fin n, if i ≤ k then b i else 0) ≤
              ∑ i : Fin n, if i ≤ k then a' i else 0 := by
            by_cases hkp : k < p
            · have heq : ∑ i : Fin n, (if i ≤ k then a' i else 0) =
                  ∑ i : Fin n, if i ≤ k then a i else 0 :=
                Finset.sum_congr rfl fun i _ => by
                  split_ifs with hik
                  · have hip : i ≠ p := ne_of_lt (lt_of_le_of_lt hik hkp)
                    have hiq : i ≠ q := ne_of_lt (lt_of_le_of_lt hik (lt_trans hkp hpq))
                    simp only [a', hip, hiq, ↓reduceIte]
                  · rfl
              rw [heq]
              exact hmaj_nat.left k
            · by_cases hkq : k < q
              · have hpk : p ≤ k := le_of_not_gt hkp
                have hsum_add : (∑ i : Fin n, if i ≤ k then a' i else 0) + δ =
                    ∑ i : Fin n, if i ≤ k then a i else 0 := by
                  have hterm : ∀ i : Fin n,
                      (if i ≤ k then a' i else 0) + (if i = p then δ else 0) =
                      if i ≤ k then a i else 0 := fun i => by
                    by_cases hip : i = p
                    · subst hip
                      simp only [a', hpk, ↓reduceIte]
                      omega
                    · simp only [hip, ↓reduceIte, add_zero]
                      split_ifs with hik
                      · have hiq : i ≠ q := ne_of_lt (lt_of_le_of_lt hik hkq)
                        simp only [a', hip, hiq, ↓reduceIte]
                      · rfl
                  have hδsum : (∑ i : Fin n, if i = p then δ else 0) = δ := by
                    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  rw [← hδsum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun i _ => hterm i
                rcases le_total (a p - b p) (b q - a q) with hcase | hcase
                · have hδeq : δ = a p - b p := min_eq_left hcase
                  have hterm_le : ∀ i : Fin n,
                      (if i ≤ k then b i else 0) + (if i = p then δ else 0) ≤
                      if i ≤ k then a i else 0 := fun i => by
                    by_cases hip : i = p
                    · subst hip
                      simp only [hpk, ↓reduceIte]
                      omega
                    · simp only [hip, ↓reduceIte, add_zero]
                      split_ifs with hik
                      · exact hq_min i (lt_of_le_of_lt hik hkq)
                      · exact le_rfl
                  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm_le i
                  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte] at hsum_le
                  omega
                · have hδeq : δ = b q - a q := min_eq_right hcase
                  have hsplit_b : (∑ i : Fin n, if i ≤ q then b i else 0) =
                      (∑ i : Fin n, if i ≤ k then b i else 0) +
                        ∑ i : Fin n, if k < i ∧ i ≤ q then b i else 0 := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    by_cases hik : i ≤ k
                    · simp only [hik, le_trans hik hkq.le, not_lt_of_ge hik, false_and, ↓reduceIte,
                        add_zero]
                    · have hki : k < i := lt_of_not_ge hik
                      by_cases hiq : i ≤ q
                      · simp only [hik, hiq, hki, and_self, ↓reduceIte, zero_add]
                      · simp only [hik, hiq, and_false, ↓reduceIte, add_zero]
                  have hsplit_a : (∑ i : Fin n, if i ≤ q then a i else 0) =
                      (∑ i : Fin n, if i ≤ k then a i else 0) +
                        ∑ i : Fin n, if k < i ∧ i ≤ q then a i else 0 := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    by_cases hik : i ≤ k
                    · simp only [hik, le_trans hik hkq.le, not_lt_of_ge hik, false_and, ↓reduceIte,
                        add_zero]
                    · have hki : k < i := lt_of_not_ge hik
                      by_cases hiq : i ≤ q
                      · simp only [hik, hiq, hki, and_self, ↓reduceIte, zero_add]
                      · simp only [hik, hiq, and_false, ↓reduceIte, add_zero]
                  have htail_eq : (∑ i : Fin n, if k < i ∧ i ≤ q then b i else 0) =
                      (∑ i : Fin n, if k < i ∧ i ≤ q then a i else 0) + δ := by
                    have hδsum : (∑ i : Fin n, if i = q then δ else 0) = δ := by
                      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                    rw [← hδsum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    by_cases hiq : i = q
                    · subst hiq
                      simp only [hkq, le_refl, and_self, ↓reduceIte]
                      omega
                    · simp only [hiq, ↓reduceIte, add_zero]
                      split_ifs with hcond
                      · have hpi : p < i := lt_of_le_of_lt hpk hcond.left
                        have hiq' : i < q := lt_of_le_of_ne hcond.right hiq
                        exact (hmid_eq i hpi hiq').symm
                      · rfl
                  have hqle := hmaj_nat.left q
                  omega
              · have hqk : q ≤ k := le_of_not_gt hkq
                have hpk : p ≤ k := le_trans hpq.le hqk
                have heq : ∑ i : Fin n, (if i ≤ k then a' i else 0) =
                    ∑ i : Fin n, if i ≤ k then a i else 0 := by
                  have hadd : (∑ i : Fin n, if i ≤ k then a' i else 0) + δ =
                      (∑ i : Fin n, if i ≤ k then a i else 0) + δ := by
                    have h1 : ∀ i : Fin n,
                        (if i ≤ k then a' i else 0) + (if i = p then δ else 0) =
                        (if i ≤ k then a i else 0) + (if i = q then δ else 0) := fun i => by
                      by_cases hip : i = p
                      · subst hip
                        simp only [a', hpk, hpq.ne, ↓reduceIte, add_zero]
                        omega
                      · by_cases hiq : i = q
                        · subst hiq
                          simp only [a', hqk, hip, ↓reduceIte, add_zero]
                        · simp only [a', hip, hiq, ↓reduceIte, add_zero]
                    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h1 i
                    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                      ↓reduceIte] at hs
                    exact hs
                  omega
                rw [heq]
                exact hmaj_nat.left k
          have h1 : ((∑ i : Fin n, if i ≤ k then b i else 0 : ℕ) : F) =
              ∑ i : Fin n, if i ≤ k then (b i : F) else 0 := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
          have h2 : ((∑ i : Fin n, if i ≤ k then a' i else 0 : ℕ) : F) =
              ∑ i : Fin n, if i ≤ k then (a' i : F) else 0 := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
          rw [← h1, ← h2]
          exact Nat.cast_le.mpr hle_nat
        · rw [hsum_a']
          have h := hmaj_nat.right
          rw [← Nat.cast_sum, ← Nat.cast_sum]
          exact congrArg Nat.cast h
      have hcard' : (Finset.univ.filter fun r : Fin n => a' r ≠ b r).card ≤ d := by
        have hsub : (Finset.univ.filter fun r : Fin n => a' r ≠ b r) ⊂
            (Finset.univ.filter fun r : Fin n => a r ≠ b r) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr => ?_, fun heq => ?_⟩
          · have hne' := (Finset.mem_filter.mp hr).right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            by_cases hrp : r = p
            · subst hrp; exact hbp_lt_ap.ne'
            · by_cases hrq : r = q
              · subst hrq; exact haq_lt_bq.ne
              · simpa only [a', hrp, hrq, ↓reduceIte] using hne'
          · rcases le_total (a p - b p) (b q - a q) with hcase | hcase
            · have hmem : p ∈ Finset.univ.filter fun r : Fin n => a r ≠ b r :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbp_lt_ap.ne'⟩
              rw [← heq] at hmem
              have hne' := (Finset.mem_filter.mp hmem).right
              apply hne'
              simp only [a', ↓reduceIte]
              have hδeq : δ = a p - b p := min_eq_left hcase
              omega
            · have hmem : q ∈ Finset.univ.filter fun r : Fin n => a r ≠ b r :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ q, haq_lt_bq.ne⟩
              rw [← heq] at hmem
              have hne' := (Finset.mem_filter.mp hmem).right
              apply hne'
              simp only [a', ↓reduceIte, hpq.ne.symm]
              have hδeq : δ = b q - a q := min_eq_right hcase
              omega
        have hlt := Finset.card_lt_card hsub
        omega
      exact (ih a' b ha'_anti hb ha'_maj hcard' x hx).trans hpinch

private theorem muirhead_symmetric_ineq_core {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (a b : Fin n → ℕ) :
    ((∀ x : Fin n → F, (∀ i : Fin n, 0 < x i) → muirheadSymSum b x ≤ muirheadSymSum a x) ↔
      VecMajorizes (fun i => (a i : F)) (fun i => (b i : F))) ∧
    (VecMajorizes (fun i => (a i : F)) (fun i => (b i : F)) →
      ∀ x : Fin n → F, (∀ i : Fin n, 0 ≤ x i) → muirheadSymSum b x ≤ muirheadSymSum a x) := by
  have hcast_sort : ∀ c : Fin n → ℕ,
      vecSortDesc.{u} (fun i => (c i : F)) = fun i => (vecSortDesc.{0} c i : F) := by
    intro c
    rcases (vecSortDesc_antitone_and_perm.{0} c).right.left with ⟨σ, hσ⟩
    have hanti : Antitone (fun i => (vecSortDesc.{0} c i : F)) :=
      fun i j hij => Nat.cast_le.mpr ((vecSortDesc_antitone_and_perm.{0} c).left hij)
    exact ((vecSortDesc_antitone_and_perm.{u} (fun i => (c i : F))).right.right
      (fun i => (vecSortDesc.{0} c i : F)) σ hanti (fun i => by rw [hσ i])).symm
  have hsymm : ∀ (c : Fin n → ℕ) (x : Fin n → F),
      muirheadSymSum (vecSortDesc.{0} c) x = muirheadSymSum c x := by
    intro c x
    rcases (vecSortDesc_antitone_and_perm.{0} c).right.left with ⟨σ, hσ⟩
    have h1 : vecSortDesc.{0} c = fun i => c (σ i) := funext hσ
    rw [h1]
    simp only [muirheadSymSum]
    refine (Equiv.sum_comp (Equiv.mulRight σ)
      (fun τ => ∏ i : Fin n, x (τ i) ^ c (σ i))).symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine (Equiv.prod_comp σ⁻¹ (fun i => x ((τ * σ) i) ^ c (σ i))).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Equiv.Perm.mul_apply, perm_apply_inv]
  have hfwd : VecMajorizes (fun i => (a i : F)) (fun i => (b i : F)) →
      ∀ x : Fin n → F, (∀ i : Fin n, 0 ≤ x i) → muirheadSymSum b x ≤ muirheadSymSum a x := by
    intro hmaj x hx
    rw [← hsymm a x, ← hsymm b x]
    have hmaj' : VecMajorizes (fun i => (vecSortDesc.{0} a i : F))
        (fun i => (vecSortDesc.{0} b i : F)) := by
      rw [← hcast_sort a, ← hcast_sort b]
      rcases (vecSortDesc_antitone_and_perm.{0} a).right.left with ⟨σa, hσa⟩
      rcases (vecSortDesc_antitone_and_perm.{0} b).right.left with ⟨σb, hσb⟩
      refine ⟨?_, ?_⟩
      · rw [vecSortDesc_eq_self_of_antitone (vecSortDesc_antitone_and_perm.{u} _).left,
          vecSortDesc_eq_self_of_antitone (vecSortDesc_antitone_and_perm.{u} _).left]
        exact hmaj.left
      · have h1 : ∑ i : Fin n, vecSortDesc.{u} (fun j => (a j : F)) i = ∑ i : Fin n, (a i : F) := by
          rw [hcast_sort a]
          simp_rw [hσa]
          exact Equiv.sum_comp σa (fun i => (a i : F))
        have h2 : ∑ i : Fin n, vecSortDesc.{u} (fun j => (b j : F)) i = ∑ i : Fin n, (b i : F) := by
          rw [hcast_sort b]
          simp_rw [hσb]
          exact Equiv.sum_comp σb (fun i => (b i : F))
        rw [h1, h2]
        exact hmaj.right
    exact vecMajorizes_nat_antitone_muirhead_le _ (vecSortDesc.{0} a) (vecSortDesc.{0} b)
      (vecSortDesc_antitone_and_perm.{0} a).left (vecSortDesc_antitone_and_perm.{0} b).left
      hmaj' le_rfl x hx
  refine ⟨⟨fun hall => ?_, fun hmaj x hx => hfwd hmaj x fun i => (hx i).le⟩, hfwd⟩
  have hfact_pos : (0 : F) < (n.factorial : F) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hconst_eval : ∀ (c : Fin n → ℕ) (t : F),
      muirheadSymSum c (fun _ => t) = (n.factorial : F) * t ^ (∑ i : Fin n, c i) := by
    intro c t
    simp only [muirheadSymSum, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : ∑ i : Fin n, b i = ∑ i : Fin n, a i := by
    have h2 : muirheadSymSum b (fun _ => (2 : F)) ≤ muirheadSymSum a (fun _ => (2 : F)) :=
      hall (fun _ => 2) fun _ => by norm_num
    have hinv : muirheadSymSum b (fun _ => (2⁻¹ : F)) ≤ muirheadSymSum a (fun _ => (2⁻¹ : F)) :=
      hall (fun _ => 2⁻¹) fun _ => inv_pos.mpr (by norm_num)
    rw [hconst_eval, hconst_eval] at h2 hinv
    have h2' : (2 : F) ^ (∑ i : Fin n, b i) ≤ (2 : F) ^ (∑ i : Fin n, a i) :=
      le_of_mul_le_mul_left h2 hfact_pos
    have hinv' : (2⁻¹ : F) ^ (∑ i : Fin n, b i) ≤ (2⁻¹ : F) ^ (∑ i : Fin n, a i) :=
      le_of_mul_le_mul_left hinv hfact_pos
    have hle1 : ∑ i : Fin n, b i ≤ ∑ i : Fin n, a i := by
      by_contra hgt
      push Not at hgt
      have hlt := pow_lt_pow_right₀ (by norm_num : (1 : F) < 2) hgt
      exact not_le_of_gt hlt h2'
    have hle2 : ∑ i : Fin n, a i ≤ ∑ i : Fin n, b i := by
      by_contra hgt
      push Not at hgt
      have hlt : (2 : F) ^ (∑ i : Fin n, b i) < (2 : F) ^ (∑ i : Fin n, a i) :=
        pow_lt_pow_right₀ (by norm_num : (1 : F) < 2) hgt
      have hinv_lt : (2⁻¹ : F) ^ (∑ i : Fin n, a i) < (2⁻¹ : F) ^ (∑ i : Fin n, b i) := by
        rw [inv_pow, inv_pow]
        exact inv_strictAnti₀ (pow_pos (by norm_num) _) hlt
      exact not_le_of_gt hinv_lt hinv'
    exact le_antisymm hle1 hle2
  refine ⟨fun k => ?_, by rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_eq]⟩
  change (∑ i : Fin n, if i ≤ k then vecSortDesc.{u} (fun j => (b j : F)) i else 0) ≤
    ∑ i : Fin n, if i ≤ k then vecSortDesc.{u} (fun j => (a j : F)) i else 0
  rw [hcast_sort a, hcast_sort b]
  have h1 : ((∑ i : Fin n, if i ≤ k then vecSortDesc.{0} b i else 0 : ℕ) : F) =
      ∑ i : Fin n, if i ≤ k then (vecSortDesc.{0} b i : F) else 0 := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
  have h2 : ((∑ i : Fin n, if i ≤ k then vecSortDesc.{0} a i else 0 : ℕ) : F) =
      ∑ i : Fin n, if i ≤ k then (vecSortDesc.{0} a i : F) else 0 := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
  rw [← h1, ← h2]
  apply Nat.cast_le.mpr
  let t : F := (n.factorial + 1 : F)
  have ht1 : (1 : F) < t := by
    have hpos : (0 : F) < (n.factorial : F) := hfact_pos
    linarith
  have htpos : (0 : F) < t := lt_trans zero_lt_one ht1
  let x : Fin n → F := fun i => if i ≤ k then t else 1
  have hxpos : ∀ i : Fin n, 0 < x i := fun i => by
    dsimp only [x]
    split_ifs
    · exact htpos
    · exact zero_lt_one
  have hineq : muirheadSymSum (vecSortDesc b) x ≤ muirheadSymSum (vecSortDesc a) x := by
    rw [hsymm b x, hsymm a x]
    exact hall x hxpos
  have hterm_eval : ∀ (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
      ∏ i : Fin n, x (σ i) ^ c i = t ^ (∑ i : Fin n, if σ i ≤ k then c i else 0) := by
    intro c σ
    have hfactor : ∀ i : Fin n, x (σ i) ^ c i = t ^ (if σ i ≤ k then c i else 0) := fun i => by
      dsimp only [x]
      split_ifs
      · rfl
      · rw [one_pow, pow_zero]
    simp_rw [hfactor]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  have hlb : t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc b i else 0) ≤
      muirheadSymSum (vecSortDesc b) x := by
    have hsingle := Finset.single_le_sum
      (f := fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, x (σ i) ^ vecSortDesc b i)
      (fun σ _ => Finset.prod_nonneg fun i _ => pow_nonneg (hxpos (σ i)).le _)
      (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    rwa [hterm_eval] at hsingle
  have hexp_le : ∀ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, if σ i ≤ k then vecSortDesc a i else 0) ≤
        ∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0 := by
    intro σ
    have hsum_cast : ((∑ i : Fin n, if σ i ≤ k then vecSortDesc a i else 0 : ℕ) : F) ≤
        ((∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0 : ℕ) : F) := by
      have hM : IsDoublyStochasticMat
          ((σ⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F)) :=
        peqToMatrix_isDoublyStochastic σ⁻¹
      -- Actually direct finite-set rearrangement on antitone `vecSortDesc a`!
      set A := Finset.univ.filter fun i : Fin n => σ i ≤ k
      set B := Finset.univ.filter fun i : Fin n => i ≤ k
      have hcard_eq : A.card = B.card := by
        refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_)
          (fun i₁ _ i₂ _ h => σ.injective h) (fun j hj => ⟨σ⁻¹ j, ?_, perm_apply_inv σ j⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).right⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [perm_apply_inv]; exact (Finset.mem_filter.mp hj).right⟩
      have hdiff_card : (A \ B).card = (B \ A).card := by
        have h1 := Finset.card_sdiff_add_card_inter A B
        have h2 := Finset.card_sdiff_add_card_inter B A
        rw [Finset.inter_comm] at h2
        omega
      have hsumA : ∑ i : Fin n, (if σ i ≤ k then vecSortDesc.{0} a i else 0) =
          ∑ i ∈ A, vecSortDesc.{0} a i := by
        rw [Finset.sum_filter]
      have hsumB : ∑ i : Fin n, (if i ≤ k then vecSortDesc.{0} a i else 0) =
          ∑ i ∈ B, vecSortDesc.{0} a i := by
        rw [Finset.sum_filter]
      have hle_nat : ∑ i ∈ A, vecSortDesc.{0} a i ≤ ∑ i ∈ B, vecSortDesc.{0} a i := by
        have hA_split : ∑ i ∈ A, vecSortDesc.{0} a i =
            (∑ i ∈ A \ B, vecSortDesc.{0} a i) + ∑ i ∈ A ∩ B, vecSortDesc.{0} a i := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
        have hB_split : ∑ i ∈ B, vecSortDesc.{0} a i =
            (∑ i ∈ B \ A, vecSortDesc.{0} a i) + ∑ i ∈ B ∩ A, vecSortDesc.{0} a i := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
        rw [hA_split, hB_split, Finset.inter_comm B A]
        have hanti := (vecSortDesc_antitone_and_perm.{0} a).left
        have h1 : ∑ i ∈ A \ B, vecSortDesc.{0} a i ≤ (A \ B).card * vecSortDesc.{0} a k := by
          calc ∑ i ∈ A \ B, vecSortDesc.{0} a i
              ≤ ∑ _i ∈ A \ B, vecSortDesc.{0} a k := Finset.sum_le_sum fun i hi => by
                have hnotB : ¬ i ≤ k := fun hik =>
                  (Finset.mem_sdiff.mp hi).right (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)
                exact hanti (le_of_not_ge hnotB)
            _ = (A \ B).card * vecSortDesc.{0} a k := by rw [Finset.sum_const, smul_eq_mul]
        have h2 : (B \ A).card * vecSortDesc.{0} a k ≤ ∑ i ∈ B \ A, vecSortDesc.{0} a i := by
          calc (B \ A).card * vecSortDesc.{0} a k
              = ∑ _i ∈ B \ A, vecSortDesc.{0} a k := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ B \ A, vecSortDesc.{0} a i := Finset.sum_le_sum fun i hi =>
                hanti (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).left).right
        rw [hdiff_card] at h1
        omega
      rw [hsumA, hsumB]
      exact Nat.cast_le.mpr hle_nat
    exact Nat.cast_le.mp hsum_cast
  have hub : muirheadSymSum (vecSortDesc a) x ≤
      (n.factorial : F) * t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) := by
    simp only [muirheadSymSum]
    calc
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, x (σ i) ^ vecSortDesc a i
          ≤ ∑ _σ : Equiv.Perm (Fin n),
              t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) :=
        Finset.sum_le_sum fun σ _ => by
          rw [hterm_eval]
          exact pow_le_pow_right₀ ht1.le (hexp_le σ)
      _ = (n.factorial : F) * t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcomp : t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc b i else 0) ≤
      (n.factorial : F) * t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) :=
    le_trans hlb (hineq.trans hub)
  by_contra hgt
  push Not at hgt
  have hsucc : (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) + 1 ≤
      ∑ i : Fin n, if i ≤ k then vecSortDesc b i else 0 := hgt
  have hpow : t * t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) ≤
      t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc b i else 0) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ ht1.le hsucc
  have hstrict : (n.factorial : F) * t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) <
      t * t ^ (∑ i : Fin n, if i ≤ k then vecSortDesc a i else 0) := by
    have hlt_t : (n.factorial : F) < t := by dsimp only [t]; linarith
    exact mul_lt_mul_of_pos_right hlt_t (pow_pos htpos _)
  linarith

/-- **R. F. Muirhead's Symmetric Mean Theorem (1903, Exact `iff`, All Linearly Ordered Fields):**
`muirheadSymSum b x ≤ muirheadSymSum a x` holds for all strictly positive `x : Fin n → F` iff
`(a : Fin n → F)` majorizes `(b : Fin n → F)`. -/
theorem muirhead_symmetric_ineq_iff {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (a b : Fin n → ℕ) :
    (∀ x : Fin n → F, (∀ i : Fin n, 0 < x i) → muirheadSymSum b x ≤ muirheadSymSum a x) ↔
      VecMajorizes (fun i => (a i : F)) (fun i => (b i : F)) :=
  (muirhead_symmetric_ineq_core a b).left

/-- Nonnegative Muirhead inequality: if `(a : Fin n → F)` majorizes `(b : Fin n → F)`, then
`muirheadSymSum b x ≤ muirheadSymSum a x` for every nonnegative `x : Fin n → F`. -/
theorem muirhead_symmetric_ineq_of_nonneg {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {a b : Fin n → ℕ}
    (hmaj : VecMajorizes (fun i => (a i : F)) (fun i => (b i : F)))
    {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    muirheadSymSum b x ≤ muirheadSymSum a x :=
  (muirhead_symmetric_ineq_core a b).right hmaj x hx

private theorem ordered_field_am_gm_and_eq_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n ≤ (∑ i : Fin n, x i) ^ n ∧
      ((∏ i : Fin n, x i) * (n : F) ^ n = (∑ i : Fin n, x i) ^ n ↔
        ∀ i j : Fin n, x i = x j) := by
  have hfact_pos : (0 : F) < (n.factorial : F) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hones_eval :
      muirheadSymSum (fun _ : Fin n => 1) x = (n.factorial : F) * ∏ i : Fin n, x i := by
    simp only [muirheadSymSum, pow_one]
    have hterm : ∀ σ : Equiv.Perm (Fin n), ∏ i : Fin n, x (σ i) = ∏ i : Fin n, x i := fun σ =>
      Equiv.prod_comp σ x
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hmaj_ones : ∀ a : Fin n → ℕ, (∑ i : Fin n, a i = n) →
      VecMajorizes (fun i => (a i : F)) (fun _ => ((1 : ℕ) : F)) := by
    intro a hasum
    have hsort1 : vecSortDesc.{u} (fun _ : Fin n => ((1 : ℕ) : F)) = fun _ => 1 := by
      funext i; simp only [vecSortDesc, Function.comp_apply, Nat.cast_one]
    have hcast_a : vecSortDesc.{u} (fun i => (a i : F)) = fun i => (vecSortDesc.{0} a i : F) := by
      rcases (vecSortDesc_antitone_and_perm.{0} a).right.left with ⟨σ, hσ⟩
      exact ((vecSortDesc_antitone_and_perm.{u} (fun i => (a i : F))).right.right
        (fun i => (vecSortDesc.{0} a i : F)) σ
        (fun i j hij => Nat.cast_le.mpr ((vecSortDesc_antitone_and_perm.{0} a).left hij))
        (fun i => by rw [hσ i])).symm
    have hsum_sort : ∑ i : Fin n, vecSortDesc a i = n := by
      rcases (vecSortDesc_antitone_and_perm a).right.left with ⟨σ, hσ⟩
      simp_rw [hσ]
      rw [Equiv.sum_comp σ a, hasum]
    refine ⟨fun k => ?_, ?_⟩
    · change
        (∑ i : Fin n, if i ≤ k then vecSortDesc.{u} (fun _ : Fin n => ((1 : ℕ) : F)) i else 0) ≤
        ∑ i : Fin n, if i ≤ k then vecSortDesc.{u} (fun j => (a j : F)) i else 0
      rw [hsort1, hcast_a]
      have h1 : ((∑ i : Fin n, if i ≤ k then 1 else 0 : ℕ) : F) =
          ∑ i : Fin n, if i ≤ k then (1 : F) else 0 := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by
          split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
      have h2 : ((∑ i : Fin n, if i ≤ k then vecSortDesc.{0} a i else 0 : ℕ) : F) =
          ∑ i : Fin n, if i ≤ k then (vecSortDesc.{0} a i : F) else 0 := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp only [Nat.cast_zero]
      rw [← h1, ← h2]
      apply Nat.cast_le.mpr
      by_contra hlt
      push Not at hlt
      have hanti := (vecSortDesc_antitone_and_perm.{0} a).left
      have hak0 : vecSortDesc.{0} a k = 0 := by
        by_contra hpos
        have hge1 : 1 ≤ vecSortDesc.{0} a k := Nat.pos_of_ne_zero hpos
        have hle : ∑ i : Fin n, (if i ≤ k then 1 else 0) ≤
            ∑ i : Fin n, if i ≤ k then vecSortDesc.{0} a i else 0 :=
          Finset.sum_le_sum fun i _ => by
            split_ifs with hik
            · exact le_trans hge1 (hanti hik)
            · exact le_rfl
        omega
      have htail0 : ∀ i : Fin n, ¬ i ≤ k → vecSortDesc.{0} a i = 0 := fun i hik =>
        Nat.le_zero.mp (hak0 ▸ hanti (le_of_not_ge hik))
      have htotal_eq : (∑ i : Fin n, if i ≤ k then vecSortDesc.{0} a i else 0) = n := by
        refine Eq.trans ?_ hsum_sort
        exact Finset.sum_congr rfl fun i _ => by
          split_ifs with hik
          · rfl
          · exact (htail0 i hik).symm
      have hle_n : ∑ i : Fin n, (if i ≤ k then 1 else 0) ≤ n := by
        calc ∑ i : Fin n, (if i ≤ k then 1 else 0)
            ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> decide
          _ = n := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      omega
    · rw [Nat.cast_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
        hasum]
  have hfib_sum : ∀ f : Fin n → Fin n,
      (∑ i : Fin n, (Finset.univ.filter fun r : Fin n => f r = i).card) = n := fun f => by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.card_fin] using hcard.symm
  have hpow_expand : (∑ i : Fin n, x i) ^ n = ∑ f : Fin n → Fin n, ∏ r : Fin n, x (f r) := by
    rw [Finset.sum_pow']
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hprod_fib : ∀ (f : Fin n → Fin n) (σ : Equiv.Perm (Fin n)),
      ∏ r : Fin n, x (σ (f r)) =
        ∏ i : Fin n, x (σ i) ^ (Finset.univ.filter fun r : Fin n => f r = i).card := fun f σ => by
    have h := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _) (fun r => x (σ (f r)))
    rw [← h]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hconst : ∀ r ∈ Finset.univ.filter (fun r => f r = i), x (σ (f r)) = x (σ i) :=
      fun r hr => by rw [(Finset.mem_filter.mp hr).right]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hsum_all : (n.factorial : F) * (∑ i : Fin n, x i) ^ n =
      ∑ f : Fin n → Fin n, muirheadSymSum
        (fun i => (Finset.univ.filter fun r : Fin n => f r = i).card) x := by
    have h1 : (n.factorial : F) * (∑ i : Fin n, x i) ^ n =
        ∑ σ : Equiv.Perm (Fin n), (∑ i : Fin n, x (σ i)) ^ n := by
      have hterm : ∀ σ : Equiv.Perm (Fin n), (∑ i : Fin n, x (σ i)) ^ n = (∑ i : Fin n, x i) ^ n :=
        fun σ => congrArg (· ^ n) (Equiv.sum_comp σ x)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h1]
    have h2 : ∀ σ : Equiv.Perm (Fin n), (∑ i : Fin n, x (σ i)) ^ n =
        ∑ f : Fin n → Fin n,
          ∏ i : Fin n, x (σ i) ^ (Finset.univ.filter fun r : Fin n => f r = i).card := fun σ => by
      rw [Finset.sum_pow']
      exact Finset.sum_congr rfl fun f _ => hprod_fib f σ
    simp_rw [h2]
    rw [Finset.sum_comm]
    rfl
  have hterm_le : ∀ f : Fin n → Fin n,
      (n.factorial : F) * ∏ i : Fin n, x i ≤
        muirheadSymSum (fun i => (Finset.univ.filter fun r : Fin n => f r = i).card) x := by
    intro f
    rw [← hones_eval]
    exact muirhead_symmetric_ineq_of_nonneg (hmaj_ones _ (hfib_sum f)) hx
  have hineq : (∏ i : Fin n, x i) * (n : F) ^ n ≤ (∑ i : Fin n, x i) ^ n := by
    have hsum_le : (n.factorial : F) * ((∏ i : Fin n, x i) * (n : F) ^ n) ≤
        (n.factorial : F) * (∑ i : Fin n, x i) ^ n := by
      rw [hsum_all]
      have hcard : (Fintype.card (Fin n → Fin n) : F) = (n : F) ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      calc (n.factorial : F) * ((∏ i : Fin n, x i) * (n : F) ^ n)
          = (Fintype.card (Fin n → Fin n) : F) * ((n.factorial : F) * ∏ i : Fin n, x i) := by
            rw [hcard]; ring
        _ = ∑ _f : Fin n → Fin n, (n.factorial : F) * ∏ i : Fin n, x i := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ f : Fin n → Fin n, muirheadSymSum
              (fun i => (Finset.univ.filter fun r : Fin n => f r = i).card) x :=
            Finset.sum_le_sum fun f _ => hterm_le f
    exact le_of_mul_le_mul_left hsum_le hfact_pos
  refine ⟨hineq, ⟨fun heq i j => ?_, fun hall => ?_⟩⟩
  · by_cases hij : i = j
    · rw [hij]
    · have hn2 : 2 ≤ n := by
        have hi := i.isLt
        have hj := j.isLt
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      let f₀ : Fin n → Fin n := fun _ => ⟨0, by omega⟩
      have hsum_eq : ∑ f : Fin n → Fin n,
          (muirheadSymSum (fun r => (Finset.univ.filter fun s : Fin n => f s = r).card) x -
            (n.factorial : F) * ∏ r : Fin n, x r) = 0 := by
        rw [Finset.sum_sub_distrib, ← hsum_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← heq]
        ring
      have hf₀_eq : muirheadSymSum
          (fun r => (Finset.univ.filter fun s : Fin n => f₀ s = r).card) x =
          (n.factorial : F) * ∏ r : Fin n, x r := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => sub_nonneg.mpr (hterm_le f)).mp
          hsum_eq f₀ (Finset.mem_univ f₀)
        linarith
      let a₀ : Fin n → ℕ := fun r => if r = ⟨0, by omega⟩ then n else 0
      have ha₀_eq : (fun r => (Finset.univ.filter fun s : Fin n => f₀ s = r).card) = a₀ := by
        funext r
        dsimp only [f₀, a₀]
        split_ifs with hr
        · subst hr
          simp only [Finset.filter_true, Finset.card_fin]
        · have hne : ∀ s : Fin n, (⟨0, by omega⟩ : Fin n) ≠ r := fun _ h => hr h.symm
          have hemp : (Finset.univ.filter fun s : Fin n => (⟨0, by omega⟩ : Fin n) = r) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun s _ => hne s
          rw [hemp, Finset.card_empty]
      rw [ha₀_eq] at hf₀_eq
      let a₁ : Fin n → ℕ :=
        fun r => if r = ⟨0, by omega⟩ then n - 1 else if r = ⟨1, by omega⟩ then 1 else 0
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
        have hval : (0 : ℕ) = 1 := congrArg Fin.val h
        omega
      have ha₁_maj : VecMajorizes (fun r => (a₁ r : F)) (fun _ => ((1 : ℕ) : F)) := by
        refine hmaj_ones a₁ ?_
        have hsplit : ∑ r : Fin n, a₁ r =
            a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ +
              ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, a₁ r := by
          rw [← Finset.add_sum_erase Finset.univ a₁ (Finset.mem_univ _),
            ← Finset.add_sum_erase (Finset.univ.erase _) a₁
              (Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ _⟩),
            add_assoc]
        have her0 : ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, a₁ r = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hr1 : r ≠ ⟨1, by omega⟩ := Finset.ne_of_mem_erase hr
            have hr0 : r ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp only [a₁, hr0, hr1, ↓reduceIte]
        rw [hsplit, her0, add_zero]
        simp only [a₁, ↓reduceIte, h01.symm]
        omega
      have h1le : (n.factorial : F) * ∏ r : Fin n, x r ≤ muirheadSymSum a₁ x := by
        rw [← hones_eval]
        exact muirhead_symmetric_ineq_of_nonneg ha₁_maj hx
      have hpinch01 : muirheadSymSum a₁ x ≤ muirheadSymSum a₀ x := by
        have ha₁_def : a₁ = fun r =>
            if r = ⟨0, by omega⟩ then a₀ ⟨0, by omega⟩ - 1
            else if r = ⟨1, by omega⟩ then a₀ ⟨1, by omega⟩ + 1 else a₀ r := by
          funext r
          simp only [a₁, a₀, ↓reduceIte, h01.symm]
          split_ifs <;> omega
        rw [ha₁_def]
        exact muirhead_pinch_le h01 (by simp only [a₀, ↓reduceIte, h01.symm]; omega)
          (by simp only [a₀, ↓reduceIte]; omega) hx
      have ha₁_eq_a₀ : muirheadSymSum a₁ x = muirheadSymSum a₀ x :=
        le_antisymm hpinch01 (hf₀_eq ▸ h1le)
      have hdiff_sum : ∑ σ : Equiv.Perm (Fin n),
          ((x (σ ⟨0, by omega⟩) ^ (n - 1) - x (σ ⟨1, by omega⟩) ^ (n - 1)) *
            (x (σ ⟨0, by omega⟩) - x (σ ⟨1, by omega⟩))) = 0 := by
        have hterm_id : ∀ σ : Equiv.Perm (Fin n),
            (x (σ ⟨0, by omega⟩) ^ (n - 1) - x (σ ⟨1, by omega⟩) ^ (n - 1)) *
              (x (σ ⟨0, by omega⟩) - x (σ ⟨1, by omega⟩)) =
            (x (σ ⟨0, by omega⟩) ^ n + x (σ ⟨1, by omega⟩) ^ n) -
              (x (σ ⟨0, by omega⟩) ^ (n - 1) * x (σ ⟨1, by omega⟩) +
                x (σ ⟨1, by omega⟩) ^ (n - 1) * x (σ ⟨0, by omega⟩)) := fun σ => by
          have hp : ∀ u : F, u ^ (n - 1) * u = u ^ n := fun u => by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          have h1 := hp (x (σ ⟨0, by omega⟩))
          have h2 := hp (x (σ ⟨1, by omega⟩))
          linarith [show (x (σ ⟨0, by omega⟩) ^ (n - 1) - x (σ ⟨1, by omega⟩) ^ (n - 1)) *
            (x (σ ⟨0, by omega⟩) - x (σ ⟨1, by omega⟩)) =
            x (σ ⟨0, by omega⟩) ^ (n - 1) * x (σ ⟨0, by omega⟩) +
            x (σ ⟨1, by omega⟩) ^ (n - 1) * x (σ ⟨1, by omega⟩) -
            (x (σ ⟨0, by omega⟩) ^ (n - 1) * x (σ ⟨1, by omega⟩) +
              x (σ ⟨1, by omega⟩) ^ (n - 1) * x (σ ⟨0, by omega⟩)) by ring]
        simp_rw [hterm_id]
        have ha₀_eval : ∀ σ : Equiv.Perm (Fin n),
            ∏ r : Fin n, x (σ r) ^ a₀ r = x (σ ⟨0, by omega⟩) ^ n := fun σ => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
          have her1 : ∏ r ∈ Finset.univ.erase ⟨0, by omega⟩, x (σ r) ^ a₀ r = 1 :=
            Finset.prod_eq_one fun r hr => by
              simp only [a₀, Finset.ne_of_mem_erase hr, ↓reduceIte, pow_zero]
          simp only [a₀, ↓reduceIte, her1, mul_one]
        have ha₁_eval : ∀ σ : Equiv.Perm (Fin n),
            ∏ r : Fin n, x (σ r) ^ a₁ r = x (σ ⟨0, by omega⟩) ^ (n - 1) * x (σ ⟨1, by omega⟩) :=
          fun σ => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
              ← Finset.mul_prod_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin n)) _
                (Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ (⟨1, by omega⟩ : Fin n)⟩)]
            have her1 : ∏ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
                x (σ r) ^ a₁ r = 1 :=
              Finset.prod_eq_one fun r hr => by
                have hr1 := Finset.ne_of_mem_erase hr
                have hr0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                simp only [a₁, hr0, hr1, ↓reduceIte, pow_zero]
            simp only [a₁, ↓reduceIte, h01.symm, pow_one, her1, mul_one]
        have hsw0 : ∑ σ : Equiv.Perm (Fin n), x (σ ⟨1, by omega⟩) ^ n = muirheadSymSum a₀ x := by
          have h := Equiv.sum_comp
            (Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))
            (fun τ => ∏ r : Fin n, x (τ r) ^ a₀ r)
          unfold muirheadSymSum
          rw [← h]
          exact Finset.sum_congr rfl fun σ _ => by
            change x (σ ⟨1, by omega⟩) ^ n =
              ∏ r : Fin n, x ((σ * Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) r) ^ a₀ r
            rw [ha₀_eval]
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hsw1 : ∑ σ : Equiv.Perm (Fin n),
            x (σ ⟨1, by omega⟩) ^ (n - 1) * x (σ ⟨0, by omega⟩) = muirheadSymSum a₁ x := by
          have h := Equiv.sum_comp
            (Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))
            (fun τ => ∏ r : Fin n, x (τ r) ^ a₁ r)
          unfold muirheadSymSum
          rw [← h]
          exact Finset.sum_congr rfl fun σ _ => by
            change x (σ ⟨1, by omega⟩) ^ (n - 1) * x (σ ⟨0, by omega⟩) =
              ∏ r : Fin n, x ((σ * Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) r) ^ a₁ r
            rw [ha₁_eval]
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have h0sum : ∑ σ : Equiv.Perm (Fin n), x (σ ⟨0, by omega⟩) ^ n = muirheadSymSum a₀ x :=
          Finset.sum_congr rfl fun σ _ => (ha₀_eval σ).symm
        have h1sum : ∑ σ : Equiv.Perm (Fin n),
            x (σ ⟨0, by omega⟩) ^ (n - 1) * x (σ ⟨1, by omega⟩) = muirheadSymSum a₁ x :=
          Finset.sum_congr rfl fun σ _ => (ha₁_eval σ).symm
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          h0sum, hsw0, h1sum, hsw1, ha₁_eq_a₀, sub_self]
      have hnn_term : ∀ σ : Equiv.Perm (Fin n),
          0 ≤ (x (σ ⟨0, by omega⟩) ^ (n - 1) - x (σ ⟨1, by omega⟩) ^ (n - 1)) *
            (x (σ ⟨0, by omega⟩) - x (σ ⟨1, by omega⟩)) := fun σ => by
        rcases le_total (x (σ ⟨1, by omega⟩)) (x (σ ⟨0, by omega⟩)) with h | h
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx _) h _)) (sub_nonneg.mpr h)
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (hx _) h _))
            (sub_nonpos.mpr h)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hnn_term σ).mp hdiff_sum
      -- Construct a permutation sending 0 ↦ i and 1 ↦ j:
      let τ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ i
      let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁⁻¹ j) ⟨1, by omega⟩
      let σij : Equiv.Perm (Fin n) := τ₁ * τ₂
      have hσ0 : σij ⟨0, by omega⟩ = i := by
        have hne0 : τ₁⁻¹ j ≠ ⟨0, by omega⟩ := fun h => by
          have hj : j = τ₁ ⟨0, by omega⟩ := by rw [← h, perm_apply_inv]
          rw [Equiv.swap_apply_left] at hj
          exact hij hj.symm
        have hsw : τ₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne hne0.symm h01
        change τ₁ (τ₂ ⟨0, by omega⟩) = i
        rw [hsw, Equiv.swap_apply_left]
      have hσ1 : σij ⟨1, by omega⟩ = j := by
        change τ₁ (τ₂ ⟨1, by omega⟩) = j
        rw [Equiv.swap_apply_right, perm_apply_inv]
      have h0ij := hall0 σij (Finset.mem_univ σij)
      rw [hσ0, hσ1] at h0ij
      rcases mul_eq_zero.mp h0ij with hpow_eq | hsub_eq
      · have heqp : x i ^ (n - 1) = x j ^ (n - 1) := sub_eq_zero.mp hpow_eq
        rcases lt_trichotomy (x i) (x j) with hlt | heq' | hgt
        · exact False.elim ((pow_lt_pow_left₀ hlt (hx i) (by omega : n - 1 ≠ 0)).ne heqp)
        · exact heq'
        · exact False.elim ((pow_lt_pow_left₀ hgt (hx j) (by omega : n - 1 ≠ 0)).ne heqp.symm)
      · exact sub_eq_zero.mp hsub_eq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, pow_zero, mul_one]
    · let c : F := x ⟨0, hn⟩
      have hconst : ∀ i : Fin n, x i = c := fun i => hall i ⟨0, hn⟩
      simp_rw [hconst, Finset.prod_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow]
      ring

/-- **All-Ordered-Field `n`-Variable AM–GM Inequality (from Muirhead):** for every linearly ordered
field `F`, every `n : ℕ`, and every nonnegative `x : Fin n → F`,
`(∏ i, x i) * (n : F) ^ n ≤ (∑ i, x i) ^ n`. -/
theorem ordered_field_am_gm {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n ≤ (∑ i : Fin n, x i) ^ n :=
  (ordered_field_am_gm_and_eq_iff hx).left

/-- Equality characterization for the ordered-field `n`-variable AM–GM inequality: equality holds
if and only if all entries `x i` are equal. -/
theorem ordered_field_am_gm_eq_iff {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n = (∑ i : Fin n, x i) ^ n ↔
      ∀ i j : Fin n, x i = x j :=
  (ordered_field_am_gm_and_eq_iff hx).right

/-! ### 3. Quadratic complexification, Levy–Desplanques, Gershgorin, & Fiedler–Pták `M`-matrices -/

/-- In any linearly ordered field `F`, `-1` is not a square (`∀ r, r ^ 2 ≠ -1 + 0 * r`),
unlocking Mathlib's `Field (QuadraticAlgebra F (-1) 0)` without diamond risk. -/
instance instFactSqNeNegOne (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    Fact (∀ r : F, r ^ 2 ≠ (-1 : F) + 0 * r) :=
  ⟨fun r hr => by
    have hsq : 0 ≤ r ^ 2 := sq_nonneg r
    have hneg : (-1 : F) + 0 * r < 0 := by linarith
    linarith⟩

private theorem quadraticNegOne_norm_eq {F : Type u} [CommRing F]
    (z : QuadraticAlgebra F (-1) 0) :
    QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- Nonnegativity of `QuadraticAlgebra.norm` on `QuadraticAlgebra F (-1) 0` over any linearly
ordered field `F`. -/
theorem quadraticNegOne_norm_nonneg {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (z : QuadraticAlgebra F (-1) 0) :
    0 ≤ QuadraticAlgebra.norm z := by
  rw [quadraticNegOne_norm_eq]
  exact add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

private theorem quadraticNegOne_norm_algebraMap {F : Type u} [CommRing F] (x : F) :
    QuadraticAlgebra.norm (algebraMap F (QuadraticAlgebra F (-1) 0) x) = x ^ 2 := by
  rw [quadraticNegOne_norm_eq, ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C,
    QuadraticAlgebra.im_C]
  ring

private theorem quadraticNegOne_sum_re {F : Type u} [CommRing F] {ι : Type*} (s : Finset ι)
    (f : ι → QuadraticAlgebra F (-1) 0) :
    (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
  let _ := Classical.decEq ι
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, QuadraticAlgebra.re_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.re_add, ih]

private theorem quadraticNegOne_sum_im {F : Type u} [CommRing F] {ι : Type*} (s : Finset ι)
    (f : ι → QuadraticAlgebra F (-1) 0) :
    (∑ j ∈ s, f j).im = ∑ j ∈ s, (f j).im := by
  let _ := Classical.decEq ι
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, QuadraticAlgebra.im_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.im_add, ih]

private theorem quadraticNegOne_pair_dot_le {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (z w : QuadraticAlgebra F (-1) 0) {r s : F}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hz : QuadraticAlgebra.norm z ≤ r ^ 2) (hw : QuadraticAlgebra.norm w ≤ s ^ 2) :
    z.re * w.re + z.im * w.im ≤ r * s := by
  have hlag : (z.re * w.re + z.im * w.im) ^ 2 + (z.re * w.im - z.im * w.re) ^ 2 =
      QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
    rw [quadraticNegOne_norm_eq, quadraticNegOne_norm_eq]
    ring
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (r * s) ^ 2 := by
    have h1 : (z.re * w.re + z.im * w.im) ^ 2 ≤
        QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
      linarith [sq_nonneg (z.re * w.im - z.im * w.re)]
    have h2 : QuadraticAlgebra.norm z * QuadraticAlgebra.norm w ≤ r ^ 2 * s ^ 2 :=
      mul_le_mul hz hw (quadraticNegOne_norm_nonneg w) (sq_nonneg r)
    have h3 : r ^ 2 * s ^ 2 = (r * s) ^ 2 := by ring
    linarith
  by_contra hgt
  push Not at hgt
  have hpos : 0 ≤ r * s := mul_nonneg hr hs
  have hlt : (r * s) ^ 2 < (z.re * w.re + z.im * w.im) ^ 2 := by nlinarith
  linarith

private theorem quadraticNegOne_norm_sum_le_finset {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {ι : Type*} (s : Finset ι)
    (zs : ι → QuadraticAlgebra F (-1) 0) (rs : ι → F)
    (hr : ∀ j ∈ s, 0 ≤ rs j) (hzr : ∀ j ∈ s, QuadraticAlgebra.norm (zs j) ≤ rs j ^ 2) :
    QuadraticAlgebra.norm (∑ j ∈ s, zs j) ≤ (∑ j ∈ s, rs j) ^ 2 := by
  rw [quadraticNegOne_norm_eq, quadraticNegOne_sum_re, quadraticNegOne_sum_im,
    sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk =>
    quadraticNegOne_pair_dot_le (zs j) (zs k) (hr j hj) (hr k hk) (hzr j hj) (hzr k hk)

/-- Square-root-free Lagrange Cauchy–Schwarz triangle inequality for `QuadraticAlgebra.norm` on
`QuadraticAlgebra F (-1) 0` over any linearly ordered field `F`. -/
theorem quadraticNegOne_norm_sum_le {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ}
    (zs : Fin n → QuadraticAlgebra F (-1) 0) (rs : Fin n → F)
    (hr : ∀ j : Fin n, 0 ≤ rs j) (hzr : ∀ j : Fin n, QuadraticAlgebra.norm (zs j) ≤ rs j ^ 2) :
    QuadraticAlgebra.norm (∑ j : Fin n, zs j) ≤ (∑ j : Fin n, rs j) ^ 2 :=
  quadraticNegOne_norm_sum_le_finset Finset.univ zs rs (fun j _ => hr j) (fun j _ => hzr j)

private theorem finSuccEquiv_det_schur {F : Type u} [Field F] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (h0 : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin m =>
      A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ).det := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x => by
        cases x with
        | inl a =>
          have ha : a = 0 := Subsingleton.elim a 0
          subst ha; rfl
        | inr b => simp only [Sum.elim_inr, Fin.cases_succ]
      right_inv := fun i => Fin.cases rfl (fun _ => rfl) i }
  have hdet_e : A.det = (A.submatrix e e).det := (Matrix.det_submatrix_equiv_self e A).symm
  let B₁₁ : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => A 0 0
  let B₁₂ : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ j => A 0 j.succ
  let B₂₁ : Matrix (Fin m) (Fin 1) F := Matrix.of fun i _ => A i.succ 0
  let B₂₂ : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => A i.succ j.succ
  have hblocks : A.submatrix e e = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext x y
    cases x <;> cases y <;> rfl
  let _ : Invertible B₁₁ :=
    { invOf := Matrix.of fun _ _ => (A 0 0)⁻¹
      invOf_mul_self := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq, B₁₁,
          inv_mul_cancel₀ h0]
      mul_invOf_self := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq, B₁₁,
          mul_inv_cancel₀ h0] }
  have hschur := Matrix.det_fromBlocks₁₁ B₁₁ B₁₂ B₂₁ B₂₂
  have hdet11 : B₁₁.det = A 0 0 := by
    simp only [Matrix.det_fin_one, B₁₁, Matrix.of_apply]
  have hsub_eq : B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂ =
      Matrix.of (fun i j : Fin m => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, B₂₂, B₂₁, B₁₂]
    rfl
  rw [hdet_e, hblocks, hschur, hdet11, hsub_eq]

private theorem levy_desplanques_isUnit_quadratic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hdom : ∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < |A i i|) :
    IsUnit (A.map (algebraMap F (QuadraticAlgebra F (-1) 0))) := by
  let M : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (-1) 0) :=
    A.map (algebraMap F (QuadraticAlgebra F (-1) 0))
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨z, hzne, hMz⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hzne (funext fun i => False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)))
  rcases Finset.exists_max_image Finset.univ (fun i : Fin n => QuadraticAlgebra.norm (z i)) hne with
    ⟨i₀, _, hi₀max⟩
  have hzi₀_ne : z i₀ ≠ 0 := by
    intro h0
    apply hzne
    funext i
    have hle : QuadraticAlgebra.norm (z i) ≤ 0 := by
      have h := hi₀max i (Finset.mem_univ i)
      rw [h0, QuadraticAlgebra.norm_zero] at h
      exact h
    exact QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp
      (le_antisymm hle (quadraticNegOne_norm_nonneg (z i)))
  have hnorm_pos : 0 < QuadraticAlgebra.norm (z i₀) :=
    lt_of_le_of_ne (quadraticNegOne_norm_nonneg (z i₀))
      (Ne.symm (mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hzi₀_ne))
  have hrow0 : ∑ j : Fin n, algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j = 0 := by
    have h := congrFun hMz i₀
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] using h
  have hsplit : algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀) * z i₀ +
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
        algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j = 0 := by
    rw [Finset.add_sum_erase Finset.univ
      (fun j => algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j) (Finset.mem_univ i₀)]
    exact hrow0
  have hneg_eq : -(algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
        algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * (z j * (z i₀)⁻¹) := by
    have h1 : -(algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀) * z i₀) =
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
          algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j :=
      (eq_neg_of_add_eq_zero_right hsplit).symm
    have h2 : -(algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)) =
        (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
          algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j) * (z i₀)⁻¹ := by
      rw [← h1, neg_mul, mul_assoc, mul_inv_cancel₀ hzi₀_ne, mul_one]
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hnorm_lhs : QuadraticAlgebra.norm (-(algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀))) =
      |A i₀ i₀| ^ 2 := by
    rw [← map_neg, quadraticNegOne_norm_algebraMap, neg_sq, sq_abs]
  have hnorm_bound : QuadraticAlgebra.norm (-(algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀))) ≤
      (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀, |A i₀ j|) ^ 2 := by
    rw [hneg_eq]
    refine quadraticNegOne_norm_sum_le_finset _ _ (fun j => |A i₀ j|)
      (fun j _ => abs_nonneg _) (fun j _ => ?_)
    rw [map_mul, quadraticNegOne_norm_algebraMap, map_mul, ← sq_abs (A i₀ j)]
    have hinv_norm : QuadraticAlgebra.norm (z i₀)⁻¹ = (QuadraticAlgebra.norm (z i₀))⁻¹ := by
      have h1 : QuadraticAlgebra.norm (z i₀) * QuadraticAlgebra.norm (z i₀)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hzi₀_ne, map_one]
      exact eq_inv_of_mul_eq_one_right h1
    rw [hinv_norm]
    have hle1 : QuadraticAlgebra.norm (z j) * (QuadraticAlgebra.norm (z i₀))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hnorm_pos]
      exact hi₀max j (Finset.mem_univ j)
    calc |A i₀ j| ^ 2 * (QuadraticAlgebra.norm (z j) * (QuadraticAlgebra.norm (z i₀))⁻¹)
        ≤ |A i₀ j| ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
      _ = |A i₀ j| ^ 2 := mul_one _
  rw [hnorm_lhs] at hnorm_bound
  have hsum_nn : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀, |A i₀ j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlt := hdom i₀
  have hsq_lt : (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀, |A i₀ j|) ^ 2 < |A i₀ i₀| ^ 2 := by
    nlinarith
  linarith

private theorem levy_desplanques_det_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) F),
      (∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < A i i) →
      0 < A.det := by
  intro n
  induction n with
  | zero =>
    intro A _
    rw [Matrix.det_fin_zero]
    exact zero_lt_one
  | succ m ih =>
    intro A hdom
    have hd_pos : 0 < A 0 0 := lt_of_le_of_lt
      (Finset.sum_nonneg fun j _ => abs_nonneg (A 0 j)) (hdom 0)
    let S : Matrix (Fin m) (Fin m) F :=
      Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ
    have hdet : A.det = A 0 0 * S.det := finSuccEquiv_det_schur A hd_pos.ne'
    have hSdom : ∀ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |S i j| < S i i := by
      intro i
      have hrow0 : ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, |A 0 k| =
          |A 0 i.succ| + ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| := by
        have h1 : ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, |A 0 k| =
            ∑ j : Fin m, |A 0 j.succ| := by
          have h := Fin.sum_univ_succ (fun k : Fin (m + 1) => |A 0 k|)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
            (fun k => |A 0 k|) (Finset.mem_univ 0)
          linarith
        rw [h1, ← Finset.add_sum_erase Finset.univ (fun j : Fin m => |A 0 j.succ|)
          (Finset.mem_univ i)]
      have hrowi : ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase i.succ, |A i.succ k| =
          |A i.succ 0| + ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A i.succ j.succ| := by
        have h1 : ∑ k : Fin (m + 1), |A i.succ k| =
            |A i.succ 0| + (|A i.succ i.succ| +
              ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A i.succ j.succ|) := by
          rw [Fin.sum_univ_succ,
            ← Finset.add_sum_erase Finset.univ (fun j : Fin m => |A i.succ j.succ|)
              (Finset.mem_univ i)]
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
          (fun k => |A i.succ k|) (Finset.mem_univ i.succ)
        linarith
      have htri : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |S i j| ≤
          (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A i.succ j.succ|) +
          |A i.succ 0| * (A 0 0)⁻¹ *
            ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [S, Matrix.of_apply]
        calc |A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ|
            ≤ |A i.succ j.succ| + |A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ| := abs_sub _ _
          _ = |A i.succ j.succ| + |A i.succ 0| * (A 0 0)⁻¹ * |A 0 j.succ| := by
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      have hdom0 : |A 0 i.succ| +
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| < A 0 0 := by
        rw [← hrow0]; exact hdom 0
      have hdomi : |A i.succ 0| +
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A i.succ j.succ| < A i.succ i.succ := by
        rw [← hrowi]; exact hdom i.succ
      have hbound0 : |A i.succ 0| * (A 0 0)⁻¹ *
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| ≤
          |A i.succ 0| - |A i.succ 0| * (A 0 0)⁻¹ * |A 0 i.succ| := by
        have hle_diff : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| ≤
            A 0 0 - |A 0 i.succ| := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle_diff
          (mul_nonneg (abs_nonneg (A i.succ 0)) (inv_nonneg.mpr hd_pos.le))
        have hcancel : |A i.succ 0| * (A 0 0)⁻¹ * (A 0 0 - |A 0 i.succ|) =
            |A i.succ 0| - |A i.succ 0| * (A 0 0)⁻¹ * |A 0 i.succ| := by
          rw [mul_sub, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
        linarith
      have hdiag_le : A i.succ 0 * (A 0 0)⁻¹ * A 0 i.succ ≤
          |A i.succ 0| * (A 0 0)⁻¹ * |A 0 i.succ| := by
        have h1 : A i.succ 0 * A 0 i.succ ≤ |A i.succ 0| * |A 0 i.succ| := by
          rw [← abs_mul]; exact le_abs_self _
        have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hd_pos.le)
        linarith
      change ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |S i j| <
        A i.succ i.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 i.succ
      linarith
    rw [hdet]
    exact mul_pos hd_pos (ih S hSdom)

private theorem levy_desplanques_isUnit_and_det_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ((∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < |A i i|) →
      IsUnit A ∧ IsUnit (A.map (algebraMap F (QuadraticAlgebra F (-1) 0)))) ∧
    ((∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < A i i) →
      0 < A.det) := by
  refine ⟨fun hdom => ?_, levy_desplanques_det_pos A⟩
  have hQ : IsUnit (A.map (algebraMap F (QuadraticAlgebra F (-1) 0))) :=
    levy_desplanques_isUnit_quadratic hdom
  refine ⟨?_, hQ⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  have hdetQ : (A.map (algebraMap F (QuadraticAlgebra F (-1) 0))).det = 0 := by
    have hmap := RingHom.map_det (algebraMap F (QuadraticAlgebra F (-1) 0)) A
    change algebraMap F (QuadraticAlgebra F (-1) 0) A.det =
      (A.map (algebraMap F (QuadraticAlgebra F (-1) 0))).det at hmap
    rw [← hmap, hdet0, map_zero]
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hQ)) hdetQ

/-- **Levy–Desplanques Invertibility Theorem (All Ordered Fields):** every strictly row diagonally
dominant matrix `A` over a linearly ordered field `F` is invertible over both `F` and
`QuadraticAlgebra F (-1) 0`. -/
theorem levy_desplanques_isUnit {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hdom : ∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < |A i i|) :
    IsUnit A ∧ IsUnit (A.map (algebraMap F (QuadraticAlgebra F (-1) 0))) :=
  (levy_desplanques_isUnit_and_det_pos A).left hdom

/-- **Levy–Desplanques Positive-Determinant Theorem (All Ordered Fields):** if every diagonal entry
strictly exceeds the sum of absolute values of off-diagonal entries in its row, then `0 < A.det`. -/
theorem levy_desplanques_det_pos_of_diag_dom {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hdom : ∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < A i i) :
    0 < A.det :=
  (levy_desplanques_isUnit_and_det_pos A).right hdom

private theorem gershgorin_disc_real_and_quadratic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (∀ lam : F, A.charpoly.eval lam = 0 →
      ∃ i : Fin n, |lam - A i i| ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j|) ∧
    ∀ mu : QuadraticAlgebra F (-1) 0,
      (A.charpoly.map (algebraMap F (QuadraticAlgebra F (-1) 0))).eval mu = 0 →
      ∃ i : Fin n,
        QuadraticAlgebra.norm (mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i i)) ≤
          (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j|) ^ 2 := by
  constructor
  · intro lam hlam
    by_contra hno
    push Not at hno
    let B : Matrix (Fin n) (Fin n) F := lam • (1 : Matrix (Fin n) (Fin n) F) - A
    have hBdom : ∀ i : Fin n,
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |B i j| < |B i i| := by
      intro i
      have hdiag : B i i = lam - A i i := by
        simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
      have hoff : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |B i j| =
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| :=
        Finset.sum_congr rfl fun j hj => by
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
            mul_zero, zero_sub, abs_neg]
      rw [hdiag, hoff]
      exact hno i
    have hunit := ((levy_desplanques_isUnit_and_det_pos B).left hBdom).left
    have hdet0 : B.det = 0 := by
      have hsc : Matrix.scalar (Fin n) lam = lam • (1 : Matrix (Fin n) (Fin n) F) := by
        ext i j; simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have heval := Matrix.eval_charpoly A lam
      rw [hsc] at heval
      rw [← heval]
      exact hlam
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit) hdet0
  · intro mu hmu
    have hchar_map : (A.charpoly.map (algebraMap F (QuadraticAlgebra F (-1) 0))).eval mu =
        (mu • (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (-1) 0)) -
          A.map (algebraMap F (QuadraticAlgebra F (-1) 0))).det := by
      have hsc : Matrix.scalar (Fin n) mu =
          mu • (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (-1) 0)) :=
        Matrix.ext fun i j => by
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [← Matrix.charpoly_map A (algebraMap F (QuadraticAlgebra F (-1) 0)),
        Matrix.eval_charpoly, hsc]
    rw [hchar_map] at hmu
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hmu with ⟨z, hzne, hMz⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hzne (funext fun i => False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)))
    rcases Finset.exists_max_image Finset.univ
        (fun i : Fin n => QuadraticAlgebra.norm (z i)) hne with
      ⟨i₀, _, hi₀max⟩
    have hzi₀_ne : z i₀ ≠ 0 := by
      intro h0
      apply hzne
      funext i
      have hle : QuadraticAlgebra.norm (z i) ≤ 0 := by
        have h := hi₀max i (Finset.mem_univ i)
        rw [h0, QuadraticAlgebra.norm_zero] at h
        exact h
      exact QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp
        (le_antisymm hle (quadraticNegOne_norm_nonneg (z i)))
    have hnorm_pos : 0 < QuadraticAlgebra.norm (z i₀) :=
      lt_of_le_of_ne (quadraticNegOne_norm_nonneg (z i₀))
        (Ne.symm (mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hzi₀_ne))
    refine ⟨i₀, ?_⟩
    have hrow0 : (mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)) * z i₀ +
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
          (-algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j)) * z j = 0 := by
      have h := congrFun hMz i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, Pi.zero_apply] at h
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h
      simp only [Matrix.one_apply_eq, mul_one] at h
      have her : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
          (mu * (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (-1) 0)) i₀ j -
            algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j)) * z j =
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
            (-algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j)) * z j :=
        Finset.sum_congr rfl fun j hj => by
          rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, mul_zero, zero_sub]
      rw [her] at h
      exact h
    have heq : mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀) =
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
          algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * (z j * (z i₀)⁻¹) := by
      have h1 : (mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)) * z i₀ =
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
            algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j := by
        have h2 := eq_neg_of_add_eq_zero_left hrow0
        rw [h2, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀) =
          (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
            algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j) * (z i₀)⁻¹ := by
        rw [← h1, mul_assoc, mul_inv_cancel₀ hzi₀_ne, mul_one]
      rw [h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [heq]
    refine quadraticNegOne_norm_sum_le_finset _ _ (fun j => |A i₀ j|)
      (fun j _ => abs_nonneg _) (fun j _ => ?_)
    rw [map_mul, quadraticNegOne_norm_algebraMap, map_mul, ← sq_abs (A i₀ j)]
    have hinv_norm : QuadraticAlgebra.norm (z i₀)⁻¹ = (QuadraticAlgebra.norm (z i₀))⁻¹ := by
      have h1 : QuadraticAlgebra.norm (z i₀) * QuadraticAlgebra.norm (z i₀)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hzi₀_ne, map_one]
      exact eq_inv_of_mul_eq_one_right h1
    rw [hinv_norm]
    have hle1 : QuadraticAlgebra.norm (z j) * (QuadraticAlgebra.norm (z i₀))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hnorm_pos]
      exact hi₀max j (Finset.mem_univ j)
    calc |A i₀ j| ^ 2 * (QuadraticAlgebra.norm (z j) * (QuadraticAlgebra.norm (z i₀))⁻¹)
        ≤ |A i₀ j| ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
      _ = |A i₀ j| ^ 2 := mul_one _

/-- **S. A. Gershgorin's Disc Containment Theorem (1931, Ordered Field `F`):** every eigenvalue
`lam : F` of `A` lies in some Gershgorin interval `|lam - A i i| ≤ ∑_{j ≠ i} |A i j|`. -/
theorem gershgorin_disc_real {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) {lam : F} (hlam : A.charpoly.eval lam = 0) :
    ∃ i : Fin n, |lam - A i i| ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| :=
  (gershgorin_disc_real_and_quadratic A).left lam hlam

/-- **S. A. Gershgorin's Disc Containment Theorem (1931, `QuadraticAlgebra F (-1) 0`):** every
complexified eigenvalue `mu : QuadraticAlgebra F (-1) 0` of `A` lies in some squared-norm disc
`QuadraticAlgebra.norm (mu - algebraMap F _ (A i i)) ≤ (∑_{j ≠ i} |A i j|) ^ 2`. -/
theorem gershgorin_disc_quadratic {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) {mu : QuadraticAlgebra F (-1) 0}
    (hmu : (A.charpoly.map (algebraMap F (QuadraticAlgebra F (-1) 0))).eval mu = 0) :
    ∃ i : Fin n,
      QuadraticAlgebra.norm (mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i i)) ≤
        (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j|) ^ 2 :=
  (gershgorin_disc_real_and_quadratic A).right mu hmu

/-- Leading `(k.val + 1) × (k.val + 1)` Sylvester principal minor determinant of `M`. -/
@[expose] def sylvesterLeadingMinor {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  (M.submatrix
    (fun r : Fin (k.val + 1) =>
      ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
    (fun c : Fin (k.val + 1) =>
      ⟨c.val, Nat.lt_of_lt_of_le c.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)).det

private theorem zMatrix_inv_nonneg_of_leadingMinors_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) F),
      (∀ i j : Fin n, i ≠ j → M i j ≤ 0) →
      (∀ k : Fin n, 0 < sylvesterLeadingMinor M k) →
      IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j := by
  intro n
  induction n with
  | zero =>
    intro M _ _
    have hM1 : M = 1 := by ext i; exact Fin.elim0 i
    rw [hM1]
    exact ⟨isUnit_one, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro M hZ hlead
    let d : F := M 0 0
    have hd_pos : 0 < d := by
      have h0 := hlead 0
      have heq : sylvesterLeadingMinor M 0 = M 0 0 := by
        unfold sylvesterLeadingMinor
        exact Matrix.det_fin_one _
      rw [heq] at h0
      exact h0
    let c : Fin m → F := fun i => M i.succ 0
    let r : Fin m → F := fun j => M 0 j.succ
    have hc_le0 : ∀ i : Fin m, c i ≤ 0 := fun i => hZ i.succ 0 (Fin.succ_ne_zero i)
    have hr_le0 : ∀ j : Fin m, r j ≤ 0 := fun j => hZ 0 j.succ (Fin.succ_ne_zero j).symm
    let S : Matrix (Fin m) (Fin m) F :=
      Matrix.of fun i j => M i.succ j.succ - c i * d⁻¹ * r j
    have hSZ : ∀ i j : Fin m, i ≠ j → S i j ≤ 0 := by
      intro i j hij
      simp only [S, Matrix.of_apply]
      have hQ : M i.succ j.succ ≤ 0 := hZ i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))
      have hcr : 0 ≤ c i * d⁻¹ * r j := by
        have h1 : 0 ≤ c i * r j := mul_nonneg_of_nonpos_of_nonpos (hc_le0 i) (hr_le0 j)
        have h2 : c i * d⁻¹ * r j = d⁻¹ * (c i * r j) := by ring
        rw [h2]
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) h1
      linarith
    have hSlead : ∀ k : Fin m, 0 < sylvesterLeadingMinor S k := by
      intro k
      let Mk : Matrix (Fin (k.val + 1 + 1)) (Fin (k.val + 1 + 1)) F :=
        M.submatrix
          (fun a : Fin (k.val + 1 + 1) => ⟨a.val, by have := a.isLt; have := k.isLt; omega⟩)
          (fun b : Fin (k.val + 1 + 1) => ⟨b.val, by have := b.isLt; have := k.isLt; omega⟩)
      have hMk_det : Mk.det = sylvesterLeadingMinor M k.succ := rfl
      have hMk0 : Mk 0 0 = d := rfl
      have hschur := finSuccEquiv_det_schur Mk (hMk0 ▸ hd_pos.ne')
      have hsub_eq : (Matrix.of fun i j : Fin (k.val + 1) =>
          Mk i.succ j.succ - Mk i.succ 0 * (Mk 0 0)⁻¹ * Mk 0 j.succ) =
          S.submatrix
            (fun a : Fin (k.val + 1) =>
              ⟨a.val, Nat.lt_of_lt_of_le a.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
            (fun b : Fin (k.val + 1) =>
              ⟨b.val, Nat.lt_of_lt_of_le b.is_lt (Nat.succ_le_of_lt k.is_lt)⟩) := by
        ext i j
        rfl
      have hpos_prod : 0 < d * sylvesterLeadingMinor S k := by
        have heq : sylvesterLeadingMinor M k.succ = d * sylvesterLeadingMinor S k := by
          rw [← hMk_det, hschur, hsub_eq, hMk0]
          rfl
        rw [← heq]
        exact hlead k.succ
      exact pos_of_mul_pos_right hpos_prod hd_pos.le
    rcases ih S hSZ hSlead with ⟨hSunit, hSinv_nn⟩
    have hSM : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSunit)
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
      Matrix.of fun i j =>
        Fin.cases
          (Fin.cases
            (d⁻¹ + d⁻¹ * (∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) * d⁻¹)
            (fun j' => -(d⁻¹ * ∑ a : Fin m, r a * S⁻¹ a j'))
            j)
          (fun i' => Fin.cases
            (-(d⁻¹ * ∑ b : Fin m, S⁻¹ i' b * c b))
            (fun j' => S⁻¹ i' j')
            j)
          i
    have hMN : M * N = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply_eq]
          change d * (d⁻¹ + d⁻¹ * (∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) * d⁻¹) +
            ∑ x : Fin m, r x * -(d⁻¹ * ∑ b : Fin m, S⁻¹ x b * c b) = 1
          have hsum2 : ∑ x : Fin m, r x * -(d⁻¹ * ∑ b : Fin m, S⁻¹ x b * c b) =
              -(d⁻¹ * ∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have h3 : ∑ b : Fin m, r a * S⁻¹ a b * c b =
                r a * ∑ b : Fin m, S⁻¹ a b * c b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
            rw [h3]
            ring
          rw [hsum2]
          have hd1 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
          calc d * (d⁻¹ + d⁻¹ * (∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) * d⁻¹) +
                -(d⁻¹ * ∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b)
              = d * d⁻¹ + (d * d⁻¹) * (∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) * d⁻¹ -
                  d⁻¹ * ∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b := by ring
            _ = 1 := by rw [hd1]; ring
        · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
          change d * -(d⁻¹ * ∑ a : Fin m, r a * S⁻¹ a j') + ∑ x : Fin m, r x * S⁻¹ x j' = 0
          have hd1 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
          calc d * -(d⁻¹ * ∑ a : Fin m, r a * S⁻¹ a j') + ∑ x : Fin m, r x * S⁻¹ x j'
              = -(d * d⁻¹) * (∑ a : Fin m, r a * S⁻¹ a j') + ∑ x : Fin m, r x * S⁻¹ x j' := by
                ring
            _ = 0 := by rw [hd1]; ring
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            Matrix.one_apply_ne (Fin.succ_ne_zero i')]
          change c i' * (d⁻¹ + d⁻¹ * (∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) * d⁻¹) +
            ∑ x : Fin m, M i'.succ x.succ * -(d⁻¹ * ∑ b : Fin m, S⁻¹ x b * c b) = 0
          have hMsplit : ∀ x : Fin m, M i'.succ x.succ = S i' x + c i' * d⁻¹ * r x := fun x => by
            simp only [S, Matrix.of_apply]; ring
          simp_rw [hMsplit]
          have hexp : ∑ x : Fin m, (S i' x + c i' * d⁻¹ * r x) *
                -(d⁻¹ * ∑ b : Fin m, S⁻¹ x b * c b) =
              -(d⁻¹ * c i') -
                c i' * d⁻¹ * (∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b) * d⁻¹ := by
            have h1 : ∀ x : Fin m,
                (S i' x + c i' * d⁻¹ * r x) * -(d⁻¹ * ∑ b : Fin m, S⁻¹ x b * c b) =
                (-(d⁻¹ * ∑ b : Fin m, S i' x * S⁻¹ x b * c b)) +
                  (-(c i' * d⁻¹ * d⁻¹ * ∑ b : Fin m, r x * S⁻¹ x b * c b)) := fun x => by
              have hSsum : ∑ b : Fin m, S i' x * S⁻¹ x b * c b =
                  S i' x * ∑ b : Fin m, S⁻¹ x b * c b := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
              have hrsum : ∑ b : Fin m, r x * S⁻¹ x b * c b =
                  r x * ∑ b : Fin m, S⁻¹ x b * c b := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
              rw [hSsum, hrsum]
              ring
            simp_rw [h1]
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            have hSS : ∑ x : Fin m, ∑ b : Fin m, S i' x * S⁻¹ x b * c b = c i' := by
              rw [Finset.sum_comm]
              have hinner : ∀ b : Fin m,
                  ∑ x : Fin m, S i' x * S⁻¹ x b * c b = (1 : Matrix (Fin m) (Fin m) F) i' b * c b :=
                fun b => by
                  rw [← Finset.sum_mul, ← Matrix.mul_apply, hSM]
              simp_rw [hinner]
              simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
            rw [hSS]
            ring
          rw [hexp]
          ring
        · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
          have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i'.succ j'.succ =
              (1 : Matrix (Fin m) (Fin m) F) i' j' := by
            simp only [Matrix.one_apply, Fin.succ_inj]
          rw [h1]
          change c i' * -(d⁻¹ * ∑ a : Fin m, r a * S⁻¹ a j') +
            ∑ x : Fin m, M i'.succ x.succ * S⁻¹ x j' = (1 : Matrix (Fin m) (Fin m) F) i' j'
          have hMsplit : ∀ x : Fin m, M i'.succ x.succ = S i' x + c i' * d⁻¹ * r x := fun x => by
            simp only [S, Matrix.of_apply]; ring
          simp_rw [hMsplit, add_mul, Finset.sum_add_distrib]
          have hcancel : c i' * -(d⁻¹ * ∑ a : Fin m, r a * S⁻¹ a j') +
              ∑ x : Fin m, c i' * d⁻¹ * r x * S⁻¹ x j' = 0 := by
            have h2 : ∑ x : Fin m, c i' * d⁻¹ * r x * S⁻¹ x j' =
                c i' * d⁻¹ * ∑ x : Fin m, r x * S⁻¹ x j' := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
            rw [h2]; ring
          have hSS : ∑ x : Fin m, S i' x * S⁻¹ x j' = (1 : Matrix (Fin m) (Fin m) F) i' j' := by
            rw [← Matrix.mul_apply, hSM]
          linarith
    have hMunit : IsUnit M := by
      have hdet : M.det * N.det = 1 := by
        rw [← Matrix.det_mul, hMN, Matrix.det_one]
      exact (Matrix.isUnit_iff_isUnit_det M).mpr
        (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))
    have hMinv_eq : M⁻¹ = N := by
      have hleft : M⁻¹ * M = 1 :=
        Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hMunit)
      calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one M⁻¹).symm
        _ = M⁻¹ * (M * N) := by rw [hMN]
        _ = (M⁻¹ * M) * N := (Matrix.mul_assoc M⁻¹ M N).symm
        _ = N := by rw [hleft, Matrix.one_mul]
    refine ⟨hMunit, fun i j => ?_⟩
    rw [hMinv_eq]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [N, Matrix.of_apply, Fin.cases_zero]
        have hsum_nn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, r a * S⁻¹ a b * c b :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
            have h1 : 0 ≤ r a * c b := mul_nonneg_of_nonpos_of_nonpos (hr_le0 a) (hc_le0 b)
            have h2 : r a * S⁻¹ a b * c b = (r a * c b) * S⁻¹ a b := by ring
            rw [h2]
            exact mul_nonneg h1 (hSinv_nn a b)
        exact add_nonneg (inv_nonneg.mpr hd_pos.le)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr hd_pos.le) hsum_nn) (inv_nonneg.mpr hd_pos.le))
      · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        have hsum_np : ∑ a : Fin m, r a * S⁻¹ a j' ≤ 0 :=
          Finset.sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg (hr_le0 a) (hSinv_nn a j')
        have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) hsum_np
        linarith
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        have hsum_np : ∑ b : Fin m, S⁻¹ i' b * c b ≤ 0 :=
          Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (hSinv_nn i' b) (hc_le0 b)
        have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) hsum_np
        linarith
      · simp only [N, Matrix.of_apply, Fin.cases_succ]
        exact hSinv_nn i' j'

private theorem zMatrix_all_principal_minors_pos_of_witness {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0)
    {x : Fin n → F} (hx : ∀ i : Fin n, 0 < x i) (hMx : ∀ i : Fin n, 0 < (M *ᵥ x) i)
    (S : Finset (Fin n)) :
    0 < (M.submatrix
      (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
      (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).det := by
  let e := S.orderIsoOfFin rfl
  let MS : Matrix (Fin S.card) (Fin S.card) F :=
    M.submatrix (fun i => (e i).val) (fun j => (e j).val)
  let xS : Fin S.card → F := fun i => x (e i).val
  let B : Matrix (Fin S.card) (Fin S.card) F := MS * Matrix.diagonal xS
  have hBdom : ∀ i : Fin S.card,
      ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, |B i j| < B i i := by
    intro i
    have hoff : ∀ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, |B i j| = -B i j := by
      intro j hj
      have hij : (e i).val ≠ (e j).val := fun h =>
        (Finset.ne_of_mem_erase hj).symm (e.injective (Subtype.ext h))
      have hBij : B i j = M (e i).val (e j).val * x (e j).val := by
        simp only [B, Matrix.mul_diagonal, MS, Matrix.submatrix_apply, xS]
      rw [hBij]
      exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hZ _ _ hij) (hx _).le)
    rw [Finset.sum_congr rfl hoff, Finset.sum_neg_distrib]
    have hsumB : B i i + ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, B i j =
        ∑ j ∈ S, M (e i).val j * x j := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      refine Finset.sum_nbij (fun j : Fin S.card => (e j).val)
        (fun j _ => (e j).property)
        (fun a _ b _ h => e.injective (Subtype.ext h))
        (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp only [OrderIso.apply_symm_apply]⟩)
        (fun j _ => by simp only [B, Matrix.mul_diagonal, MS, Matrix.submatrix_apply, xS])
    have hge : (M *ᵥ x) (e i).val ≤ ∑ j ∈ S, M (e i).val j * x j := by
      change ∑ j : Fin n, M (e i).val j * x j ≤ ∑ j ∈ S, M (e i).val j * x j
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hrest_np : ∑ j ∈ Finset.univ \ S, M (e i).val j * x j ≤ 0 :=
        Finset.sum_nonpos fun j hj => by
          have hne : (e i).val ≠ j := fun h =>
            (Finset.mem_sdiff.mp hj).right (h ▸ (e i).property)
          exact mul_nonpos_of_nonpos_of_nonneg (hZ _ _ hne) (hx j).le
      linarith
    linarith [hMx (e i).val]
  have hBdet : 0 < B.det := levy_desplanques_det_pos B hBdom
  have hBdet_eq : B.det = MS.det * ∏ i : Fin S.card, xS i := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
  rw [hBdet_eq] at hBdet
  exact pos_of_mul_pos_left hBdet (Finset.prod_nonneg fun i _ => (hx (e i).val).le)

private theorem fiedler_ptak_mMatrix_tfae {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    (s : F) :
    ((IsUnit (s • (1 : Matrix (Fin n) (Fin n) F) - A) ∧
        ∀ i j : Fin n, 0 ≤ (s • (1 : Matrix (Fin n) (Fin n) F) - A)⁻¹ i j) ↔
      ∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i) ∧
    ((∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i) ↔
      ∀ k : Fin n, 0 < sylvesterLeadingMinor (s • (1 : Matrix (Fin n) (Fin n) F) - A) k) ∧
    ((∀ k : Fin n, 0 < sylvesterLeadingMinor (s • (1 : Matrix (Fin n) (Fin n) F) - A) k) →
      ∀ S : Finset (Fin n),
        0 < ((s • (1 : Matrix (Fin n) (Fin n) F) - A).submatrix
          (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
          (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).det) := by
  let M : Matrix (Fin n) (Fin n) F := s • (1 : Matrix (Fin n) (Fin n) F) - A
  have hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0 := fun i j hij => by
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, zero_sub, neg_nonpos]
    exact hA i j
  have h12 : (IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j) →
      ∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i := by
    rintro ⟨hunit, hinv_nn⟩
    let x : Fin n → F := M⁻¹ *ᵥ (fun _ => 1)
    have hMx : M *ᵥ x = fun _ => 1 := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
        Matrix.one_mulVec]
    refine ⟨x, fun i => ?_, fun i => ?_⟩
    · have hnn : 0 ≤ x i := by
        change 0 ≤ ∑ j : Fin n, M⁻¹ i j * 1
        exact Finset.sum_nonneg fun j _ => by rw [mul_one]; exact hinv_nn i j
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hrow0 : ∀ j : Fin n, M⁻¹ i j = 0 := fun j => by
        have hsum0 : ∑ k : Fin n, M⁻¹ i k = 0 := by
          simpa only [x, Matrix.mulVec, dotProduct, mul_one] using h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hinv_nn i k).mp hsum0 j
          (Finset.mem_univ j)
      have hleft : (M⁻¹ * M) i i = 1 := by
        rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
          Matrix.one_apply_eq]
      have hzero : (M⁻¹ * M) i i = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ => by rw [hrow0 j, zero_mul]
      rw [hzero] at hleft
      exact zero_ne_one hleft
    · have hi : (M *ᵥ x) i = 1 := congrFun hMx i
      have hsub : (M *ᵥ x) i = s * x i - (A *ᵥ x) i := by
        simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
      linarith
  have h2all : (∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i) →
      ∀ S : Finset (Fin n),
        0 < (M.submatrix
          (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
          (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).det := by
    rintro ⟨x, hx, hAx⟩ S
    refine zMatrix_all_principal_minors_pos_of_witness hZ hx (fun i => ?_) S
    have hsub : (M *ᵥ x) i = s * x i - (A *ᵥ x) i := by
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
    linarith [hAx i]
  have h23 : (∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i) →
      ∀ k : Fin n, 0 < sylvesterLeadingMinor M k := by
    intro hex k
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i ≤ k
    have hScard : S.card = k.val + 1 := by
      have heq : S = Finset.Iic k := by ext i; simp only [S, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_Iic]
      rw [heq, Fin.card_Iic]
    have hdetS := h2all hex S
    let eFin : Fin (k.val + 1) ≃ Fin S.card := finCongr hScard.symm
    have hsub_eq : (M.submatrix
        (fun r : Fin (k.val + 1) =>
          ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
        (fun c : Fin (k.val + 1) =>
          ⟨c.val, Nat.lt_of_lt_of_le c.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)) =
        (M.submatrix
          (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
          (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).submatrix eFin eFin := by
      have hord : ∀ r : Fin (k.val + 1),
          (S.orderIsoOfFin rfl (eFin r)).val =
            ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩ := by
        let f : Fin (k.val + 1) ↪o Fin n :=
          ⟨⟨fun r => ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩,
            fun a b h => Fin.ext (Fin.mk.inj h)⟩, Iff.rfl⟩
        let g : Fin (k.val + 1) ≃o S :=
          { toFun := fun r =>
              ⟨f r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.is_lt⟩⟩
            invFun := fun x =>
              ⟨x.val.val, Nat.lt_succ_of_le (Finset.mem_filter.mp x.property).right⟩
            left_inv := fun _ => Fin.ext rfl
            right_inv := fun _ => Subtype.ext (Fin.ext rfl)
            map_rel_iff' := Iff.rfl }
        have hiso : (S.orderIsoOfFin rfl).trans g.symm =
            Fin.castOrderIso hScard := Subsingleton.elim _ _
        intro r
        have h1 : g.symm (S.orderIsoOfFin rfl (eFin r)) = r := by
          have h2 := congrArg (fun iso => iso (eFin r)) hiso
          simp only [OrderIso.trans_apply] at h2
          rw [h2]
          apply Fin.ext
          simp only [Fin.castOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_cast, eFin,
            finCongr_apply]
        have h3 := congrArg (fun u => (g u).val) h1
        simp only [OrderIso.apply_symm_apply] at h3
        exact h3
      ext a b
      simp only [Matrix.submatrix_apply, hord a, hord b]
    rw [sylvesterLeadingMinor, hsub_eq, Matrix.det_submatrix_equiv_self]
    exact hdetS
  have h31 : (∀ k : Fin n, 0 < sylvesterLeadingMinor M k) →
      IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j := zMatrix_inv_nonneg_of_leadingMinors_pos M hZ
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩,
    fun h3 => h2all (h12 (h31 h3))⟩

/-- **Fiedler–Pták (1962) Nonsingular `M`-Matrix Inverse-Positivity Characterization:** for
nonnegative `A`, `s • 1 - A` is invertible with entrywise nonnegative inverse iff there exists a
strictly positive vector `x` with `A *ᵥ x < s • x`. -/
theorem fiedler_ptak_mMatrix_inv_nonneg_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    (s : F) :
    (IsUnit (s • (1 : Matrix (Fin n) (Fin n) F) - A) ∧
        ∀ i j : Fin n, 0 ≤ (s • (1 : Matrix (Fin n) (Fin n) F) - A)⁻¹ i j) ↔
      ∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i :=
  (fiedler_ptak_mMatrix_tfae hA s).left

/-- **Fiedler–Pták (1962) Nonsingular `M`-Matrix Sylvester-Minor Characterization:** for nonnegative
`A`, `∃ x > 0, A *ᵥ x < s • x` iff all leading Sylvester principal minors of `s • 1 - A` are
strictly positive. -/
theorem fiedler_ptak_mMatrix_sylvester_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    (s : F) :
    (∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, (A *ᵥ x) i < s * x i) ↔
      ∀ k : Fin n, 0 < sylvesterLeadingMinor (s • (1 : Matrix (Fin n) (Fin n) F) - A) k :=
  (fiedler_ptak_mMatrix_tfae hA s).right.left

/-- **Fiedler–Pták (1962) All-Principal-Minors Positivity:** if all leading Sylvester minors of
`s • 1 - A` (`A ≥ 0`) are strictly positive, then every principal minor of `s • 1 - A` is strictly
positive. -/
theorem fiedler_ptak_mMatrix_principal_det_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    (s : F)
    (hsylv : ∀ k : Fin n, 0 < sylvesterLeadingMinor (s • (1 : Matrix (Fin n) (Fin n) F) - A) k)
    (S : Finset (Fin n)) :
    0 < ((s • (1 : Matrix (Fin n) (Fin n) F) - A).submatrix
      (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
      (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).det :=
  (fiedler_ptak_mMatrix_tfae hA s).right.right hsylv S

/-! ### 4. Euler–Lagrange splitting, polynomial IVT, and Artin–Schreier real closures -/

private theorem isRealClosed_exists_nonneg_sqrt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {x : R} (hx : 0 ≤ x) :
    ∃ y : R, 0 ≤ y ∧ y ^ 2 = x := by
  rcases IsRealClosed.nonneg_iff_isSquare.mp hx with ⟨r, hr⟩
  rcases le_total 0 r with hpos | hneg
  · exact ⟨r, hpos, by rw [sq, ← hr]⟩
  · exact ⟨-r, neg_nonneg.mpr hneg, by rw [neg_sq, sq, ← hr]⟩

private theorem quadraticNegOne_exists_sq_of_isRealClosed {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (z : QuadraticAlgebra R (-1) 0) :
    ∃ w : QuadraticAlgebra R (-1) 0, w ^ 2 = z := by
  have hnorm_nn : 0 ≤ z.re ^ 2 + z.im ^ 2 := add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)
  rcases isRealClosed_exists_nonneg_sqrt hnorm_nn with ⟨r, hr0, hr2⟩
  have hra_nn : 0 ≤ (r + z.re) / 2 := by
    have h1 : 0 ≤ r + z.re := by nlinarith [sq_nonneg z.im]
    linarith
  have hrm_nn : 0 ≤ (r - z.re) / 2 := by
    have h1 : 0 ≤ r - z.re := by nlinarith [sq_nonneg z.im]
    linarith
  rcases isRealClosed_exists_nonneg_sqrt hra_nn with ⟨u, hu0, hu2⟩
  rcases isRealClosed_exists_nonneg_sqrt hrm_nn with ⟨v, hv0, hv2⟩
  have huv_re : u ^ 2 - v ^ 2 = z.re := by linarith
  have huv_im2 : (2 * u * v) ^ 2 = z.im ^ 2 := by
    have h1 : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [h1, hu2, hv2]
    nlinarith [hr2]
  have huv_nn : 0 ≤ 2 * u * v := by nlinarith
  rcases le_total 0 z.im with hbp | hbn
  · have huv_eq : 2 * u * v = z.im := by nlinarith
    refine ⟨⟨u, v⟩, ?_⟩
    rw [sq]
    ext
    · simp only [QuadraticAlgebra.re_mul]; linarith
    · simp only [QuadraticAlgebra.im_mul]; linarith
  · have huv_eq : -(2 * u * v) = z.im := by nlinarith
    refine ⟨⟨u, -v⟩, ?_⟩
    rw [sq]
    ext
    · simp only [QuadraticAlgebra.re_mul]; linarith
    · simp only [QuadraticAlgebra.im_mul]; linarith

private theorem quadraticNegOne_no_deg_two_irreducible {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R]
    (p : Polynomial (QuadraticAlgebra R (-1) 0)) (hdeg : p.natDegree = 2) :
    ¬ Irreducible p := by
  intro hirr
  let C := QuadraticAlgebra R (-1) 0
  have h2ne : (2 : C) ≠ 0 := by
    intro h2
    have hre : (2 : R) = 0 := by
      have h := congrArg QuadraticAlgebra.re h2
      simpa only [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_zero] using h
    linarith
  let a : C := p.coeff 2
  have ha : a ≠ 0 := by
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  let b : C := p.coeff 1
  let c : C := p.coeff 0
  have hp_eq : p = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c := by
    rw [Polynomial.as_sum_range_C_mul_X_pow p, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, a, b, c]
    ring
  rcases quadraticNegOne_exists_sq_of_isRealClosed (b ^ 2 - 4 * a * c) with ⟨δ, hδ⟩
  let r : C := (-b + δ) / (2 * a)
  have hroot : p.eval r = 0 := by
    rw [hp_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, r]
    have h2a : 2 * a ≠ 0 := mul_ne_zero h2ne ha
    have hclear : (2 * a) ^ 2 * (a * ((-b + δ) / (2 * a)) ^ 2 + b * ((-b + δ) / (2 * a)) + c) =
        a * (δ ^ 2 - (b ^ 2 - 4 * a * c)) := by
      have h1 : (2 * a) ^ 2 * (a * ((-b + δ) / (2 * a)) ^ 2) = a * (-b + δ) ^ 2 := by
        rw [div_pow, ← mul_assoc, mul_comm ((2 * a) ^ 2) a, mul_assoc,
          mul_div_cancel₀ _ (pow_ne_zero 2 h2a)]
      have h2 : (2 * a) ^ 2 * (b * ((-b + δ) / (2 * a))) = 2 * a * b * (-b + δ) := by
        have hsq : (2 * a) ^ 2 = (2 * a) * (2 * a) := sq (2 * a)
        rw [hsq]
        have hcancel : (2 * a) * ((-b + δ) / (2 * a)) = -b + δ := mul_div_cancel₀ _ h2a
        calc (2 * a) * (2 * a) * (b * ((-b + δ) / (2 * a)))
            = 2 * a * b * ((2 * a) * ((-b + δ) / (2 * a))) := by ring
          _ = 2 * a * b * (-b + δ) := by rw [hcancel]
      rw [mul_add, mul_add, h1, h2]
      ring
    rw [hδ, sub_self, mul_zero] at hclear
    exact (mul_eq_zero.mp hclear).resolve_left (pow_ne_zero 2 h2a)
  have hdvd : Polynomial.X - Polynomial.C r ∣ p := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨q, hq⟩
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    exact one_ne_zero hdeg0
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hqne : q ≠ 0 := hu.ne_zero
    have hdeg_sum : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hqne]
    rw [hdeg, Polynomial.natDegree_X_sub_C, hdeg0, add_zero] at hdeg_sum
    omega

private theorem isRealClosed_irreducible_splits_quadraticNegOne {R : Type u} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (q : Polynomial R) (hq : Irreducible q) :
    (q.map (algebraMap R (QuadraticAlgebra R (-1) 0))).Splits := by
  let C := QuadraticAlgebra R (-1) 0
  let p2 : Polynomial R := Polynomial.X ^ 2 + 1
  have hp2_deg : p2.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial R).natDegree = 2 := Polynomial.natDegree_X_pow 2
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_one, h1]; decide
  have hp2_noroot : ∀ x : R, p2.eval x ≠ 0 := fun x hx => by
    simp only [p2, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      at hx
    nlinarith [sq_nonneg x]
  have hp2_irr : Irreducible p2 := by
    have hmon : p2.Monic := by
      have h1 : (Polynomial.X ^ 2 : Polynomial R).Monic := Polynomial.monic_X_pow 2
      have h2 : (1 : Polynomial R).degree < (Polynomial.X ^ 2 : Polynomial R).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_X_pow]
        decide
      exact h1.add_of_left h2
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmon.ne_zero)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmon.ne_zero)
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp2_deg]
      by_cases had : a.natDegree = 0
      · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (Polynomial.degree_eq_natDegree ha0 ▸ by rw [had]; rfl))
      · by_cases hbd : b.natDegree = 0
        · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree hb0 ▸ by rw [hbd]; rfl))
        · have had1 : a.natDegree = 1 := by omega
          have hlin : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one had1.le
          have ha1 : a.coeff 1 ≠ 0 := by
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr ha0
            rwa [Polynomial.leadingCoeff, had1] at hlc
          let r : R := -(a.coeff 0) / a.coeff 1
          have har : a.eval r = 0 := by
            rw [hlin]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, r]
            rw [mul_div_cancel₀ _ ha1, neg_add_cancel]
          have hp2r : p2.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, har, zero_mul]
          exact False.elim (hp2_noroot r hp2r)
  by_cases hassoc : Associated q p2
  · rcases hassoc with ⟨u, hu⟩
    have hp2_splits : (p2.map (algebraMap R C)).Splits := by
      have hfac : p2.map (algebraMap R C) =
          (Polynomial.X - Polynomial.C QuadraticAlgebra.omega) *
            (Polynomial.X + Polynomial.C QuadraticAlgebra.omega) := by
        have h1 : (QuadraticAlgebra.omega : C) * QuadraticAlgebra.omega = -1 := by
          rw [QuadraticAlgebra.omega_mul_omega_eq_add]
          simp only [neg_smul, one_smul, zero_smul, add_zero]
        have h2 : p2.map (algebraMap R C) = Polynomial.X ^ 2 + 1 := by
          simp only [p2, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one]
        rw [h2]
        have hmul : (Polynomial.X - Polynomial.C (QuadraticAlgebra.omega : C)) *
            (Polynomial.X + Polynomial.C (QuadraticAlgebra.omega : C)) =
            Polynomial.X ^ 2 - Polynomial.C ((QuadraticAlgebra.omega : C) *
              QuadraticAlgebra.omega) := by
          rw [Polynomial.C_mul]
          ring
        rw [hmul, h1, map_neg, map_one, sub_neg_eq_add]
      rw [hfac]
      exact (Polynomial.Splits.X_sub_C _).mul
        (by simpa only [sub_neg_eq_add, map_neg] using
          Polynomial.Splits.X_sub_C (-QuadraticAlgebra.omega : C))
    have hq_eq : q = p2 * (u⁻¹ : (Polynomial R)ˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [hq_eq, Polynomial.map_mul]
    have hu_deg : ((u⁻¹ : (Polynomial R)ˣ) : Polynomial R).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (u⁻¹).isUnit
    have hu_map : (((u⁻¹ : (Polynomial R)ˣ) : Polynomial R).map (algebraMap R C)).Splits :=
      Polynomial.Splits.of_natDegree_le_one
        (le_trans Polynomial.natDegree_map_le (by omega))
    exact hp2_splits.mul hu_map
  · have hcop : IsCoprime q p2 :=
      hq.coprime_iff_not_dvd.mpr fun hdvd => by
        rcases hdvd with ⟨s, hs⟩
        rcases hp2_irr.isUnit_or_isUnit hs with hqu | hsu
        · exact hq.not_isUnit hqu
        · exact hassoc ⟨hsu.unit, hs.symm⟩
    have hsep : (q * p2).Separable := hq.separable.mul hp2_irr.separable hcop
    let K := (q * p2).SplittingField
    have hgal : IsGalois R K := IsGalois.of_separable_splitting_field hsep
    have hfinK : FiniteDimensional R K := Polynomial.IsSplittingField.finiteDimensional K (q * p2)
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let P : Sylow 2 (K ≃ₐ[R] K) := Classical.arbitrary _
    let E : IntermediateField R K := IntermediateField.fixedField P.toSubgroup
    have hoddE : Odd (Module.finrank R E) := by
      have hmul := Module.finrank_mul_finrank R E K
      have hcardK : Nat.card (K ≃ₐ[R] K) = Module.finrank R K := IsGalois.card_aut_eq_finrank R K
      have hcardP : Module.finrank E K = Nat.card P.toSubgroup :=
        IntermediateField.finrank_fixedField_eq_card P.toSubgroup
      have hlag := Subgroup.card_mul_index P.toSubgroup
      rw [hcardK, ← hmul, hcardP, mul_comm (Nat.card P.toSubgroup)] at hlag
      have hPpos : 0 < Nat.card P.toSubgroup := Nat.card_pos
      have hidx : Module.finrank R E = P.toSubgroup.index :=
        Nat.eq_of_mul_eq_mul_right hPpos hlag.symm
      rw [hidx]
      exact Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun h0 =>
        P.not_dvd_index (Nat.dvd_of_mod_eq_zero h0))
    have hfinE : FiniteDimensional R E := Module.Finite.left R E K
    rcases Field.exists_primitive_element R E with ⟨α, hα⟩
    have hdeg_α : (minpoly R α).natDegree = Module.finrank R E := by
      have h1 : Module.finrank R (IntermediateField.adjoin R {α}) = (minpoly R α).natDegree :=
        IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)
      rw [hα] at h1
      have htop : Module.finrank R (⊤ : IntermediateField R E) = Module.finrank R E :=
        LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
      rw [htop] at h1
      exact h1.symm
    rcases IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg_α.symm ▸ hoddE) with ⟨r, hr⟩
    have hmin_irr : Irreducible (minpoly R α) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
    have hdeg1 : (minpoly R α).natDegree = 1 := by
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨s, hs⟩
      rcases hmin_irr.isUnit_or_isUnit hs with hu | hu
      · exact False.elim (one_ne_zero
          (Polynomial.natDegree_X_sub_C r ▸ Polynomial.natDegree_eq_zero_of_isUnit hu))
      · have hs0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hs, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hu.ne_zero,
          Polynomial.natDegree_X_sub_C, hs0, add_zero]
    have hfinE1 : Module.finrank R E = 1 := hdeg_α ▸ hdeg1
    have hcard_eq : Nat.card P.toSubgroup = Nat.card (K ≃ₐ[R] K) := by
      have hmul := Module.finrank_mul_finrank R E K
      rw [hfinE1, one_mul, IntermediateField.finrank_fixedField_eq_card,
        ← IsGalois.card_aut_eq_finrank R K] at hmul
      exact hmul
    have h2grp : IsPGroup 2 (K ≃ₐ[R] K) := by
      rcases (IsPGroup.iff_card (p := 2) (G := P.toSubgroup)).mp P.isPGroup with ⟨m, hm⟩
      rw [hcard_eq] at hm
      exact IsPGroup.of_card hm
    have hqp2_K_splits : ((q * p2).map (algebraMap R K)).Splits :=
      Polynomial.SplittingField.splits (q * p2)
    have hqp2_K_ne : (q * p2).map (algebraMap R K) ≠ 0 :=
      Polynomial.map_ne_zero (mul_ne_zero hq.ne_zero hp2_irr.ne_zero)
    have hp2_K_splits : (p2.map (algebraMap R K)).Splits :=
      hqp2_K_splits.of_dvd hqp2_K_ne (by rw [Polynomial.map_mul]; exact dvd_mul_left _ _)
    have hp2_K_deg : (p2.map (algebraMap R K)).degree ≠ 0 := by
      have hnd : (p2.map (algebraMap R K)).natDegree = 2 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap R K).injective, hp2_deg]
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hp2_irr.ne_zero), hnd]
      decide
    rcases hp2_K_splits.exists_eval_eq_zero hp2_K_deg with ⟨iK, hiK⟩
    have hiK_sq : iK * iK = (-1 : R) • (1 : K) + (0 : R) • iK := by
      simp only [p2, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hiK
      simp only [neg_smul, one_smul, zero_smul, add_zero]
      rw [← sq]
      exact eq_neg_of_add_eq_zero_left hiK
    let φ : C →ₐ[R] K := QuadraticAlgebra.lift ⟨iK, hiK_sq⟩
    let E₀ : IntermediateField R K := φ.fieldRange
    let H : Subgroup (K ≃ₐ[R] K) := E₀.fixingSubgroup
    have hH2 : IsPGroup 2 H := h2grp.to_subgroup H
    rcases (IsPGroup.iff_card (p := 2) (G := H)).mp hH2 with ⟨m, hm⟩
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
      have hdvd : 2 ^ (m - 1) ∣ Nat.card H := by
        rw [hm]
        exact pow_dvd_pow 2 (Nat.sub_le m 1)
      rcases Sylow.exists_subgroup_card_pow_prime (G := H) 2 hdvd with ⟨H'sub, hH'card⟩
      let H' : Subgroup (K ≃ₐ[R] K) := H'sub.map H.subtype
      have hH'_le : H' ≤ H := Subgroup.map_subtype_le H'sub
      have hH'_card : Nat.card H' = 2 ^ (m - 1) := by
        rw [← hH'card]
        exact Nat.card_congr
          (H'sub.equivMapOfInjective H.subtype H.subtype_injective).toEquiv.symm
      let E' : IntermediateField R K := IntermediateField.fixedField H'
      have hE₀_eq : IntermediateField.fixedField H = E₀ :=
        IsGalois.intermediateFieldEquivSubgroup.left_inv E₀
      have hE₀_le : E₀ ≤ E' := by
        rw [← hE₀_eq]
        exact (IsGalois.intermediateFieldEquivSubgroup (F := R) (E := K)).symm.monotone
          (OrderDual.toDual_le_toDual.mpr hH'_le)
      have hfin_E₀ : Module.finrank E₀ K = 2 ^ m := by
        rw [← hE₀_eq, IntermediateField.finrank_fixedField_eq_card, hm]
      have hfin_E' : Module.finrank E' K = 2 ^ (m - 1) := by
        rw [IntermediateField.finrank_fixedField_eq_card, hH'_card]
      let _ : Algebra E₀ E' := (IntermediateField.inclusion hE₀_le).toAlgebra
      have _ : IsScalarTower E₀ E' K :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hfin_step : Module.finrank E₀ E' = 2 := by
        have htower := Module.finrank_mul_finrank E₀ E' K
        rw [hfin_E₀, hfin_E'] at htower
        have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        rw [hpow] at htower
        exact Nat.eq_of_mul_eq_mul_right (by positivity) htower
      have hfin_E₀E' : FiniteDimensional E₀ E' :=
        Module.finite_of_finrank_pos (by omega)
      rcases Field.exists_primitive_element E₀ E' with ⟨β, hβ⟩
      have hdeg_β : (minpoly E₀ β).natDegree = 2 := by
        have h1 : Module.finrank E₀ (IntermediateField.adjoin E₀ {β}) = (minpoly E₀ β).natDegree :=
          IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β)
        rw [hβ] at h1
        have htop : Module.finrank E₀ (⊤ : IntermediateField E₀ E') = Module.finrank E₀ E' :=
          IntermediateField.finrank_top'
        rw [htop, hfin_step] at h1
        exact h1.symm
      let eC : C ≃ₐ[R] E₀ := AlgEquiv.ofInjectiveField φ
      let pC : Polynomial C := (minpoly E₀ β).map eC.symm.toRingEquiv.toRingHom
      have hpC_deg : pC.natDegree = 2 := by
        rw [Polynomial.natDegree_map_eq_of_injective eC.symm.injective, hdeg_β]
      have hpC_irr : Irreducible pC := by
        have hmin_irr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := E₀) β)
        exact (MulEquiv.irreducible_iff
          (Polynomial.mapEquiv eC.symm.toRingEquiv).toMulEquiv).mpr hmin_irr
      exact quadraticNegOne_no_deg_two_irreducible pC hpC_deg hpC_irr
    have hfin_E₀1 : Module.finrank E₀ K = 1 := by
      have hE₀_eq : IntermediateField.fixedField H = E₀ :=
        IsGalois.intermediateFieldEquivSubgroup.left_inv E₀
      rw [← hE₀_eq, IntermediateField.finrank_fixedField_eq_card, hm, hm0, pow_zero]
    have hE₀_top : E₀ = ⊤ := by
      have h1 := Module.finrank_mul_finrank R E₀ K
      rw [hfin_E₀1, mul_one] at h1
      exact IntermediateField.eq_of_le_of_finrank_eq le_top (by
        rw [h1, IntermediateField.finrank_top'])
    have hφ_surj : Function.Surjective φ := fun y => by
      have hy : y ∈ E₀ := hE₀_top ▸ IntermediateField.mem_top
      exact hy
    let eCK : C ≃ₐ[R] K := AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
    have hq_K_splits : (q.map (algebraMap R K)).Splits :=
      hqp2_K_splits.of_dvd hqp2_K_ne (by rw [Polynomial.map_mul]; exact dvd_mul_right _ _)
    have hcomp : (q.map (algebraMap R C)) =
        (q.map (algebraMap R K)).map eCK.symm.toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro x
      exact (eCK.symm.commutes x).symm
    rw [hcomp]
    exact hq_K_splits.map eCK.symm.toRingHom

/-- **Euler–Lagrange Algebraic Closure of `R(√(-1))`:** over every real-closed ordered field `R`
(`IsRealClosed R`), every polynomial `f : Polynomial R` splits completely over
`QuadraticAlgebra R (-1) 0`. -/
theorem isRealClosed_quadraticNegOne_splits {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (f : Polynomial R) :
    (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).Splits := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases h0 : f = 0
    · subst h0
      simp only [Polynomial.map_zero, Polynomial.Splits.zero]
    · by_cases hd : d = 0
      · exact Polynomial.Splits.of_natDegree_le_one
          (le_trans Polynomial.natDegree_map_le (by omega))
      · have hpos : 0 < f.natDegree := by omega
        rcases Polynomial.exists_irreducible_of_natDegree_pos hpos with ⟨q, hqirr, hqdvd⟩
        rcases hqdvd with ⟨r, rfl⟩
        have hr0 : r ≠ 0 := right_ne_zero_of_mul h0
        have hqpos : 0 < q.natDegree := by
          by_contra h0q
          have hqdeg0 : q.natDegree = 0 := by omega
          exact hqirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree hqirr.ne_zero ▸ by rw [hqdeg0]; rfl))
        have hrlt : r.natDegree < d := by
          have hsum := Polynomial.natDegree_mul hqirr.ne_zero hr0
          omega
        rw [Polynomial.map_mul]
        exact (isRealClosed_irreducible_splits_quadraticNegOne q hqirr).mul
          (ih r.natDegree hrlt r rfl)

private theorem isRealClosed_poly_ivt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] :
    ∀ (d : ℕ) (f : Polynomial R), f.natDegree ≤ d →
      ∀ {a b : R}, a < b → f.eval a < 0 → 0 < f.eval b →
        ∃ r : R, a < r ∧ r < b ∧ f.eval r = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hdeg a b hab hfa hfb
    have hf0 : f ≠ 0 := fun h => by rw [h, Polynomial.eval_zero] at hfb; exact lt_irrefl 0 hfb
    by_cases hd0 : f.natDegree = 0
    · have hconst := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hconst, Polynomial.eval_C] at hfa hfb
      linarith
    · have hsplits := isRealClosed_quadraticNegOne_splits f
      have hmap_deg : (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).degree ≠ 0 := by
        have hnd : (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).natDegree = f.natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective
            (algebraMap R (QuadraticAlgebra R (-1) 0)).injective]
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf0), hnd]
        intro h0
        exact hd0 (WithBot.coe_eq_coe.mp h0)
      rcases hsplits.exists_eval_eq_zero hmap_deg with ⟨μ, hμ⟩
      by_cases him : μ.im = 0
      · let r : R := μ.re
        have hμeq : μ = algebraMap R (QuadraticAlgebra R (-1) 0) r := by
          ext
          · simp only [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C, r]
          · simp only [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_C, him]
        have hfr : f.eval r = 0 := by
          have h1 : algebraMap R (QuadraticAlgebra R (-1) 0) (f.eval r) = 0 := by
            rw [← Polynomial.eval_map_apply (algebraMap R (QuadraticAlgebra R (-1) 0)) r, ← hμeq]
            exact hμ
          exact (algebraMap R (QuadraticAlgebra R (-1) 0)).injective (h1.trans (map_zero _).symm)
        rcases lt_trichotomy r a with hra | rfl | har
        · rcases Polynomial.dvd_iff_isRoot.mpr hfr with ⟨q, hq⟩
          have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf0)
          have hqdeg : q.natDegree < d := by
            have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0
            rw [← hq, Polynomial.natDegree_X_sub_C] at h1
            omega
          have hqa : q.eval a < 0 := by
            rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hfa
            have hpos : 0 < a - r := sub_pos.mpr hra
            nlinarith
          have hqb : 0 < q.eval b := by
            rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hfb
            have hpos : 0 < b - r := sub_pos.mpr (lt_trans hra hab)
            nlinarith
          rcases ih q.natDegree hqdeg q le_rfl hab hqa hqb with ⟨r', hr'a, hr'b, hqr'⟩
          exact ⟨r', hr'a, hr'b, by rw [hq, Polynomial.eval_mul, hqr', mul_zero]⟩
        · linarith
        · rcases lt_trichotomy r b with hrb | rfl | hbr
          · exact ⟨r, har, hrb, hfr⟩
          · linarith
          · rcases Polynomial.dvd_iff_isRoot.mpr hfr with ⟨q, hq⟩
            have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf0)
            have hqdeg : (-q).natDegree < d := by
              rw [Polynomial.natDegree_neg]
              have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0
              rw [← hq, Polynomial.natDegree_X_sub_C] at h1
              omega
            have hqa : (-q).eval a < 0 := by
              rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hfa
              rw [Polynomial.eval_neg]
              have hneg : a - r < 0 := sub_neg.mpr (lt_trans hab hbr)
              nlinarith
            have hqb : 0 < (-q).eval b := by
              rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hfb
              rw [Polynomial.eval_neg]
              have hneg : b - r < 0 := sub_neg.mpr hbr
              nlinarith
            rcases ih (-q).natDegree hqdeg (-q) le_rfl hab hqa hqb with ⟨r', hr'a, hr'b, hqr'⟩
            rw [Polynomial.eval_neg, neg_eq_zero] at hqr'
            exact ⟨r', hr'a, hr'b, by rw [hq, Polynomial.eval_mul, hqr', mul_zero]⟩
      · -- Complex conjugate pair divides `f`: `(X - C μ.re)^2 + C (μ.im^2) ∣ f`.
        let g : Polynomial R :=
          (Polynomial.X - Polynomial.C μ.re) ^ 2 + Polynomial.C (μ.im ^ 2)
        have hg_mon : g.Monic := by
          have h1 : ((Polynomial.X - Polynomial.C μ.re) ^ 2).Monic :=
            (Polynomial.monic_X_sub_C μ.re).pow 2
          have h2 : (Polynomial.C (μ.im ^ 2)).degree <
              ((Polynomial.X - Polynomial.C μ.re) ^ 2).degree := by
            have hd1 : ((Polynomial.X - Polynomial.C μ.re) ^ 2).natDegree = 2 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
            rw [Polynomial.degree_eq_natDegree h1.ne_zero, hd1]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          exact h1.add_of_left h2
        have hg_deg : g.natDegree = 2 := by
          have h1 : ((Polynomial.X - Polynomial.C μ.re) ^ 2).natDegree = 2 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact h1
          · rw [Polynomial.natDegree_C, h1]; decide
        have hg_eval_pos : ∀ x : R, 0 < g.eval x := fun x => by
          simp only [g, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          nlinarith [sq_nonneg (x - μ.re), sq_pos_of_ne_zero him]
        have hg_dvd : g ∣ f := by
          let rem := f %ₘ g
          have hrem_deg : rem.natDegree < 2 := by
            by_cases hrem0 : rem = 0
            · rw [hrem0, Polynomial.natDegree_zero]; decide
            · have hlt := Polynomial.degree_modByMonic_lt f hg_mon
              rw [Polynomial.degree_eq_natDegree hrem0,
                Polynomial.degree_eq_natDegree hg_mon.ne_zero, hg_deg] at hlt
              exact WithBot.coe_lt_coe.mp hlt
          have hgμ : (g.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval μ = 0 := by
            simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
              Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            have hsub : μ - algebraMap R (QuadraticAlgebra R (-1) 0) μ.re =
                ⟨0, μ.im⟩ := by
              ext
              · simp only [QuadraticAlgebra.re_sub, ← QuadraticAlgebra.C_eq_algebraMap,
                  QuadraticAlgebra.re_C, sub_self]
              · simp only [QuadraticAlgebra.im_sub, ← QuadraticAlgebra.C_eq_algebraMap,
                  QuadraticAlgebra.im_C, sub_zero]
            rw [hsub, sq]
            ext
            · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
                ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C, QuadraticAlgebra.re_zero]
              ring
            · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
                ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_C, QuadraticAlgebra.im_zero]
              ring
          have hremμ : (rem.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval μ = 0 := by
            have hdiv := Polynomial.modByMonic_add_div f g
            rw [← hdiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
              Polynomial.eval_mul, hgμ, zero_mul, add_zero] at hμ
            exact hμ
          have hrem0 : rem = 0 := by
            have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ hrem_deg)
            rw [hlin] at hremμ
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              at hremμ
            have him_eq : rem.coeff 1 * μ.im = 0 := by
              have h := congrArg QuadraticAlgebra.im hremμ
              simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
                ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C,
                QuadraticAlgebra.im_zero, zero_mul, add_zero] at h
              exact h
            have hc1 : rem.coeff 1 = 0 := (mul_eq_zero.mp him_eq).resolve_right him
            have hc0 : rem.coeff 0 = 0 := by
              have h := congrArg QuadraticAlgebra.re hremμ
              simp only [hc1, map_zero, zero_mul, zero_add, ← QuadraticAlgebra.C_eq_algebraMap,
                QuadraticAlgebra.re_C, QuadraticAlgebra.re_zero] at h
              exact h
            rw [hlin, hc1, hc0, map_zero, zero_mul, zero_add]
          exact (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mp hrem0
        rcases hg_dvd with ⟨q, hq⟩
        have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf0)
        have hqdeg : q.natDegree < d := by
          have h1 := Polynomial.natDegree_mul hg_mon.ne_zero hq0
          rw [← hq, hg_deg] at h1
          omega
        have hqa : q.eval a < 0 := by
          rw [hq, Polynomial.eval_mul] at hfa
          nlinarith [hg_eval_pos a]
        have hqb : 0 < q.eval b := by
          rw [hq, Polynomial.eval_mul] at hfb
          nlinarith [hg_eval_pos b]
        rcases ih q.natDegree hqdeg q le_rfl hab hqa hqb with ⟨r, hra, hrb, hqr⟩
        exact ⟨r, hra, hrb, by rw [hq, Polynomial.eval_mul, hqr, mul_zero]⟩

private theorem exists_linearOrder_of_cone {K : Type u} [Field K] (P : Set K)
    (h0 : (0 : K) ∈ P) (h1 : (1 : K) ∈ P)
    (hadd : ∀ {x y : K}, x ∈ P → y ∈ P → x + y ∈ P)
    (hmul : ∀ {x y : K}, x ∈ P → y ∈ P → x * y ∈ P)
    (htot : ∀ x : K, x ∈ P ∨ -x ∈ P)
    (hanti : ∀ {x : K}, x ∈ P → -x ∈ P → x = 0) :
    ∃ (instLO : LinearOrder K),
      letI : LinearOrder K := instLO
      IsStrictOrderedRing K ∧ ∀ x : K, (0 : K) ≤ x ↔ x ∈ P := by
  let instLO : LinearOrder K :=
    { le := fun x y => y - x ∈ P
      le_refl := fun x => by simpa only [sub_self] using h0
      le_trans := fun x y z hxy hyz => by
        have heq : z - x = (z - y) + (y - x) := by ring
        exact heq ▸ hadd hyz hxy
      le_antisymm := fun x y hxy hyx =>
        (sub_eq_zero.mp (hanti hxy (by convert hyx using 1; ring))).symm
      le_total := fun x y => by
        rcases htot (y - x) with h | h
        · exact Or.inl h
        · exact Or.inr (by convert h using 1; ring)
      toDecidableLE := fun _ _ => Classical.propDecidable _ }
  let _ : LinearOrder K := instLO
  have h0_iff : ∀ x : K, (0 : K) ≤ x ↔ x ∈ P := fun x => by
    change x - 0 ∈ P ↔ x ∈ P
    rw [sub_zero]
  refine ⟨instLO,
    { add_le_add_left := fun a b hab c => by
        change b - a ∈ P at hab
        change (b + c) - (a + c) ∈ P
        convert hab using 1; ring
      le_of_add_le_add_left := fun a b c hab => by
        change c - b ∈ P
        change (a + c) - (a + b) ∈ P at hab
        convert hab using 1; ring
      zero_le_one := (h0_iff 1).mpr h1
      mul_lt_mul_of_pos_left := fun a ha b c hbc =>
        lt_of_le_of_ne (show a * c - a * b ∈ P by
          rw [← mul_sub]; exact hmul ((h0_iff a).mp ha.le) hbc.le)
          fun heq => hbc.ne (mul_left_cancel₀ ha.ne' heq)
      mul_lt_mul_of_pos_right := fun a ha b c hbc =>
        lt_of_le_of_ne (show c * a - b * a ∈ P by
          rw [← sub_mul]; exact hmul hbc.le ((h0_iff a).mp ha.le))
          fun heq => hbc.ne (mul_right_cancel₀ ha.ne' heq)
      exists_pair_ne := ⟨0, 1, zero_ne_one⟩ },
    h0_iff⟩

/-- **Artin–Schreier Real Closure Existence (`0 Real`, `0 Complex`):** every linearly ordered field
`F` embeds order-preservingly into a real-closed ordered field `R` satisfying Mathlib's
`IsRealClosed R`. -/
theorem exists_isRealClosed_algExt (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ (R : Type u) (instF : Field R) (instL : LinearOrder R),
      letI : Field R := instF
      letI : LinearOrder R := instL
      ∃ (_ : IsStrictOrderedRing R) (_ : IsRealClosed R),
        ∃ ι : F →+* R, ∀ x y : F, x ≤ y ↔ ι x ≤ ι y := by
  let Ω := AlgebraicClosure F
  let IsCone (K : IntermediateField F Ω) (P : Set Ω) : Prop :=
    P ⊆ (K : Set Ω) ∧ (∀ x ∈ K, x ^ 2 ∈ P) ∧
      (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ (∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) ∧ (-1 : Ω) ∉ P
  let S : Set (IntermediateField F Ω × Set Ω) := {p | IsCone p.1 p.2}
  let P₀ : Set Ω := {x : Ω | ∃ a : F, 0 ≤ a ∧ algebraMap F Ω a = x}
  have hS₀ : (⊥, P₀) ∈ S := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨a, _, rfl⟩; exact IntermediateField.mem_bot.mpr ⟨a, rfl⟩
    · intro x hx
      rcases IntermediateField.mem_bot.mp hx with ⟨a, rfl⟩
      exact ⟨a ^ 2, sq_nonneg a, map_pow _ a 2⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, add_nonneg ha hb, map_add _ a b⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_nonneg ha hb, map_mul _ a b⟩
    · rintro ⟨a, ha, h⟩
      have h1 : a = -1 := (algebraMap F Ω).injective (by rw [h, map_neg, map_one])
      linarith
  have hzorn := zorn_le_nonempty₀ S (fun c hcS hc E₁ hE₁ => by
    have : Nonempty c := ⟨⟨E₁, hE₁⟩⟩
    have hdir : Directed (· ≤ ·) (fun p : c => p.val.1) := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => by
      rcases hc.total hp₁ hp₂ with h | h
      · exact ⟨⟨p₂, hp₂⟩, h.1, le_rfl⟩
      · exact ⟨⟨p₁, hp₁⟩, le_rfl, h.1⟩
    let Kub : IntermediateField F Ω := ⨆ p : c, p.val.1
    let Pub : Set Ω := ⋃ p : c, p.val.2
    have hKub_coe : (Kub : Set Ω) = ⋃ p : c, (p.val.1 : Set Ω) :=
      IntermediateField.coe_iSup_of_directed hdir
    refine ⟨(Kub, Pub), ⟨?_, ?_, ?_, ?_, ?_⟩, fun p hp =>
      ⟨le_iSup (fun q : c => q.val.1) ⟨p, hp⟩, fun x hx => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hx⟩⟩⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨p, hp⟩, hxp⟩
      exact hKub_coe ▸ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (hcS hp).1 hxp⟩
    · intro x hx
      change x ∈ (Kub : Set Ω) at hx
      rw [hKub_coe] at hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨p, hp⟩, hxp⟩
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (hcS hp).2.1 x hxp⟩
    · intro x hx y hy
      rcases Set.mem_iUnion.mp hx with ⟨⟨p₁, hp₁⟩, hx₁⟩
      rcases Set.mem_iUnion.mp hy with ⟨⟨p₂, hp₂⟩, hy₂⟩
      rcases hc.total hp₁ hp₂ with h | h
      · exact Set.mem_iUnion.mpr ⟨⟨p₂, hp₂⟩, (hcS hp₂).2.2.1 _ (h.2 hx₁) _ hy₂⟩
      · exact Set.mem_iUnion.mpr ⟨⟨p₁, hp₁⟩, (hcS hp₁).2.2.1 _ hx₁ _ (h.2 hy₂)⟩
    · intro x hx y hy
      rcases Set.mem_iUnion.mp hx with ⟨⟨p₁, hp₁⟩, hx₁⟩
      rcases Set.mem_iUnion.mp hy with ⟨⟨p₂, hp₂⟩, hy₂⟩
      rcases hc.total hp₁ hp₂ with h | h
      · exact Set.mem_iUnion.mpr ⟨⟨p₂, hp₂⟩, (hcS hp₂).2.2.2.1 _ (h.2 hx₁) _ hy₂⟩
      · exact Set.mem_iUnion.mpr ⟨⟨p₁, hp₁⟩, (hcS hp₁).2.2.2.1 _ hx₁ _ (h.2 hy₂)⟩
    · intro hm1
      rcases Set.mem_iUnion.mp hm1 with ⟨⟨p, hp⟩, hmp⟩
      exact (hcS hp).2.2.2.2 hmp) (⊥, P₀) hS₀
  rcases hzorn with ⟨⟨Rmax, P⟩, ⟨_, hP₀_le⟩, hRmax⟩
  have ⟨hP_sub, hP_sq, hP_add, hP_mul, hPn1⟩ := hRmax.prop
  have hP0 : (0 : Ω) ∈ P := by simpa only [zero_pow two_ne_zero] using hP_sq 0 Rmax.zero_mem
  have hP1 : (1 : Ω) ∈ P := by simpa only [one_pow] using hP_sq 1 Rmax.one_mem
  have hP_total : ∀ a ∈ Rmax, a ∈ P ∨ -a ∈ P := by
    intro a haR
    by_cases ha : a ∈ P
    · exact Or.inl ha
    · refine Or.inr ?_
      let P' : Set Ω := {z | ∃ t₁ ∈ P, ∃ t₂ ∈ P, z = t₁ - a * t₂}
      have hPP' : P ⊆ P' := fun t ht => ⟨t, ht, 0, hP0, by ring⟩
      have hn1' : (-1 : Ω) ∉ P' := by
        rintro ⟨t₁, ht₁, t₂, ht₂, heq⟩
        have ht₂0 : t₂ ≠ 0 := fun h0 =>
          hPn1 (by rw [h0, mul_zero, sub_zero] at heq; exact heq ▸ ht₁)
        have ha_eq : a = (1 + t₁) * t₂ * (t₂⁻¹) ^ 2 := by
          have h1 : a * t₂ = 1 + t₁ := by linear_combination heq
          calc a = a * t₂ * t₂⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ht₂0, mul_one]
            _ = (1 + t₁) * t₂ * (t₂⁻¹) ^ 2 := by rw [h1]; field_simp [ht₂0]
        exact ha (ha_eq ▸ hP_mul _ (hP_mul _ (hP_add _ hP1 _ ht₁) _ ht₂) _
          (hP_sq t₂⁻¹ (Rmax.inv_mem (hP_sub ht₂))))
      have hP'S : (Rmax, P') ∈ S := by
        refine ⟨?_, fun x hx => hPP' (hP_sq x hx), ?_, ?_, hn1'⟩
        · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          exact Rmax.sub_mem (hP_sub ht₁) (Rmax.mul_mem haR (hP_sub ht₂))
        · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          exact ⟨t₁ + s₁, hP_add _ ht₁ _ hs₁, t₂ + s₂, hP_add _ ht₂ _ hs₂, by ring⟩
        · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          exact ⟨t₁ * s₁ + a ^ 2 * (t₂ * s₂),
            hP_add _ (hP_mul _ ht₁ _ hs₁) _ (hP_mul _ (hP_sq a haR) _ (hP_mul _ ht₂ _ hs₂)),
            t₁ * s₂ + t₂ * s₁, hP_add _ (hP_mul _ ht₁ _ hs₂) _ (hP_mul _ ht₂ _ hs₁), by ring⟩
      have hPe : P = P' := congrArg Prod.snd (hRmax.eq_of_le hP'S ⟨le_rfl, hPP'⟩)
      exact hPe ▸ ⟨0, hP0, 1, hP1, by ring⟩
  have hP_anti : ∀ x ∈ P, -x ∈ P → x = 0 := fun x hx hnx => by
    by_contra hx0
    have h1 : (-1 : Ω) = (-x) * x * (x⁻¹) ^ 2 := by field_simp [hx0]
    exact hPn1 (h1 ▸ hP_mul _ (hP_mul _ hnx _ hx) _ (hP_sq x⁻¹ (Rmax.inv_mem (hP_sub hx))))
  obtain ⟨instL, hSOR, hcone_iff⟩ := exists_linearOrder_of_cone {x : Rmax | x.val ∈ P}
    hP0 hP1 (fun hx hy => hP_add _ hx _ hy) (fun hx hy => hP_mul _ hx _ hy)
    (fun x => hP_total x.val x.property) (fun {x} hx hnx => Subtype.ext (hP_anti x.val hx hnx))
  let _ : LinearOrder Rmax := instL
  have hneg1_mem_sqCone : ∀ (α : Ω), α ∉ Rmax →
      ∃ (m : ℕ) (cs : Fin m → Rmax)
        (ss : Fin m → IntermediateField.adjoin Rmax ({α} : Set Ω)),
        (∀ i, 0 ≤ cs i) ∧
        ∑ i : Fin m, algebraMap Rmax _ (cs i) * ss i ^ 2 = -1 := by
    intro α hαR
    let K' := IntermediateField.adjoin Rmax ({α} : Set Ω)
    let P' : Set Ω := {w : Ω | ∃ (m : ℕ) (cs ss : Fin m → Ω),
      (∀ i, cs i ∈ P) ∧ (∀ i, ss i ∈ K') ∧ w = ∑ i : Fin m, cs i * ss i ^ 2}
    have hneg1 : (-1 : Ω) ∈ P' := by
      by_contra hn1
      have hP'S : (K'.restrictScalars F, P') ∈ S := by
        refine ⟨?_, ?_, ?_, ?_, hn1⟩
        · rintro _ ⟨m, cs, ss, hcs, hss, rfl⟩
          exact K'.sum_mem fun i _ => K'.mul_mem (K'.algebraMap_mem ⟨cs i, hP_sub (hcs i)⟩)
            (by rw [sq]; exact K'.mul_mem (hss i) (hss i))
        · intro x hx
          exact ⟨1, fun _ => 1, fun _ => x, fun _ => hP1, fun _ => hx, by
            simp only [Fin.sum_univ_one, one_mul]⟩
        · rintro _ ⟨m₁, c₁, s₁, hc₁, hs₁, rfl⟩ _ ⟨m₂, c₂, s₂, hc₂, hs₂, rfl⟩
          refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append s₁ s₂,
            Fin.addCases (fun i => by simpa only [Fin.append_left] using hc₁ i)
              (fun j => by simpa only [Fin.append_right] using hc₂ j),
            Fin.addCases (fun i => by simpa only [Fin.append_left] using hs₁ i)
              (fun j => by simpa only [Fin.append_right] using hs₂ j), ?_⟩
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right]
        · rintro _ ⟨m₁, c₁, s₁, hc₁, hs₁, rfl⟩ _ ⟨m₂, c₂, s₂, hc₂, hs₂, rfl⟩
          let e := finProdFinEquiv (m := m₁) (n := m₂)
          refine ⟨m₁ * m₂, fun k => c₁ (e.symm k).1 * c₂ (e.symm k).2,
            fun k => s₁ (e.symm k).1 * s₂ (e.symm k).2,
            fun k => hP_mul _ (hc₁ _) _ (hc₂ _),
            fun k => K'.mul_mem (hs₁ _) (hs₂ _), ?_⟩
          rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
          refine (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
          ring
      have hle : (Rmax, P) ≤ (K'.restrictScalars F, P') :=
        ⟨fun x hx => K'.algebraMap_mem ⟨x, hx⟩, fun x hx =>
          ⟨1, fun _ => x, fun _ => 1, fun _ => hx, fun _ => K'.one_mem, by
            simp only [Fin.sum_univ_one, one_pow, mul_one]⟩⟩
      have hK'eq : Rmax = K'.restrictScalars F := congrArg Prod.fst (hRmax.eq_of_le hP'S hle)
      exact hαR (hK'eq ▸ IntermediateField.mem_adjoin_simple_self Rmax α)
    rcases hneg1 with ⟨m, cs, ss, hcs, hss, hsum⟩
    refine ⟨m, fun i => ⟨cs i, hP_sub (hcs i)⟩, fun i => ⟨ss i, hss i⟩,
      fun i => (hcone_iff _).mpr (hcs i), Subtype.ext ?_⟩
    simpa only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow,
      IntermediateField.coe_algebraMap_apply, IntermediateField.algebraMap_apply,
      NegMemClass.coe_neg, OneMemClass.coe_one] using hsum.symm
  have hexists_mul : ∀ (α : Ω), α ∉ Rmax → IsIntegral Rmax α →
      ∃ q : Polynomial Rmax,
        q.natDegree < (minpoly Rmax α).natDegree ∧
        Even ((minpoly Rmax α).natDegree + q.natDegree) ∧
        0 < q.leadingCoeff ∧
        ∀ r : Rmax, 1 ≤ (minpoly Rmax α * q).eval r := by
    intro α hαR hα_int
    let μ := minpoly Rmax α
    have hμ_mon : μ.Monic := minpoly.monic hα_int
    have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hα_int
    rcases hneg1_mem_sqCone α hαR with ⟨m, cs, ss, hcs, hneg1⟩
    let pb := IntermediateField.adjoin.powerBasis hα_int
    have hgs_ex : ∀ i : Fin m, ∃ g : Polynomial Rmax,
        g.natDegree < μ.natDegree ∧ Polynomial.aeval pb.gen g = ss i := fun i => by
      rcases pb.exists_eq_aeval (ss i) with ⟨g, hg_deg, hg_eq⟩
      exact ⟨g, by simpa only [pb, IntermediateField.adjoin.powerBasis_dim] using hg_deg,
        hg_eq.symm⟩
    choose gs hgs_deg hgs_eq using hgs_ex
    let H : Polynomial Rmax := 1 + ∑ i : Fin m, Polynomial.C (cs i) * gs i ^ 2
    have hH_aeval : Polynomial.aeval α H = 0 := by
      have h1 : Polynomial.aeval pb.gen H = 0 := by
        simp only [H, map_add, map_one, map_sum, map_mul, map_pow, Polynomial.aeval_C, hgs_eq,
          hneg1, add_neg_cancel]
      simpa only [pb, IntermediateField.adjoin.powerBasis_gen,
        IntermediateField.AdjoinSimple.coe_aeval_gen_apply, ZeroMemClass.coe_zero] using
        congrArg Subtype.val h1
    have hμ_dvd_H : μ ∣ H := minpoly.dvd Rmax α hH_aeval
    have hH_eval : ∀ r : Rmax, 1 ≤ H.eval r := fun r => by
      simp only [H, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      have hnn : 0 ≤ ∑ i : Fin m, cs i * (gs i).eval r ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hcs i) (sq_nonneg _)
      linarith
    have hH0 : H ≠ 0 := fun h0 => by
      have := hH_eval 0; rw [h0, Polynomial.eval_zero] at this; linarith
    let Spos : Finset (Fin m) := Finset.univ.filter fun i => cs i ≠ 0 ∧ gs i ≠ 0
    have hSpos_ne : Spos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hH1 : H = 1 := by
        have hsum0 : ∑ i : Fin m, Polynomial.C (cs i) * gs i ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by
            by_cases hci : cs i = 0
            · simp only [hci, map_zero, zero_mul]
            · have hgi : gs i = 0 := by
                by_contra hgi
                exact Finset.notMem_empty i
                  (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci, hgi⟩)
              simp only [hgi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        simp only [H, hsum0, add_zero]
      have hdeg := Polynomial.natDegree_le_of_dvd (hH1 ▸ hμ_dvd_H) one_ne_zero
      rw [Polynomial.natDegree_one] at hdeg
      omega
    rcases Finset.exists_max_image Spos (fun i => (gs i).natDegree) hSpos_ne with
      ⟨i₀, hi₀S, hi₀max⟩
    let M : ℕ := (gs i₀).natDegree
    have hterm_deg : ∀ i : Fin m, (Polynomial.C (cs i) * gs i ^ 2).natDegree ≤ 2 * M := fun i => by
      by_cases hi : i ∈ Spos
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [Polynomial.natDegree_pow]; exact Nat.mul_le_mul_left 2 (hi₀max i hi))
      · have h0 : cs i = 0 ∨ gs i = 0 := by
          by_contra hboth; push Not at hboth
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1, hboth.2⟩)
        rcases h0 with hci | hgi
        · simp [hci]
        · simp [hgi]
    have hH_deg_le : H.natDegree ≤ 2 * M :=
      Polynomial.natDegree_add_le_of_degree_le
        (by simp only [Polynomial.natDegree_one, Nat.zero_le])
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => hterm_deg i)
    have hcoeff_pos : 0 < H.coeff (2 * M) := by
      rw [show H.coeff (2 * M) = (1 : Polynomial Rmax).coeff (2 * M) +
          ∑ i : Fin m, (Polynomial.C (cs i) * gs i ^ 2).coeff (2 * M) by
        simp only [H, Polynomial.coeff_add, Polynomial.finsetSum_coeff]]
      have h1_nn : 0 ≤ (1 : Polynomial Rmax).coeff (2 * M) := by
        rw [Polynomial.coeff_one]; split_ifs <;> norm_num
      have hterm_nn : ∀ i : Fin m, 0 ≤ (Polynomial.C (cs i) * gs i ^ 2).coeff (2 * M) := fun i => by
        rw [Polynomial.coeff_C_mul]
        by_cases hi : i ∈ Spos
        · rcases eq_or_lt_of_le (hi₀max i hi) with heqM | hltM
          · have hdeg2 : (gs i ^ 2).natDegree = 2 * M := by rw [Polynomial.natDegree_pow, heqM]
            rw [← hdeg2, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
            exact mul_nonneg (hcs i) (sq_nonneg _)
          · have hlt : (gs i ^ 2).natDegree < 2 * M := by rw [Polynomial.natDegree_pow]; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        · have h0 : cs i = 0 ∨ gs i = 0 := by
            by_contra hboth; push Not at hboth
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1, hboth.2⟩)
          rcases h0 with hci | hgi
          · simp only [hci, zero_mul, le_refl]
          · simp only [hgi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              Polynomial.coeff_zero, mul_zero, le_refl]
      have hi₀_pos : 0 < (Polynomial.C (cs i₀) * gs i₀ ^ 2).coeff (2 * M) := by
        have hspec := (Finset.mem_filter.mp hi₀S).2
        have hdeg2 : (gs i₀ ^ 2).natDegree = 2 * M := Polynomial.natDegree_pow _ _
        rw [Polynomial.coeff_C_mul, ← hdeg2, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
        exact mul_pos (lt_of_le_of_ne (hcs i₀) (Ne.symm hspec.1))
          (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hspec.2))
      linarith [Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀)]
    have hH_deg_eq : H.natDegree = 2 * M :=
      le_antisymm hH_deg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne')
    rcases hμ_dvd_H with ⟨q, hq⟩
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hH0)
    have hdeg_mul : μ.natDegree + q.natDegree = 2 * M := by
      rw [← hμ_mon.natDegree_mul' hq0, ← hq, hH_deg_eq]
    have hq_lc : 0 < q.leadingCoeff := by
      have hlc : H.leadingCoeff = q.leadingCoeff := by
        rw [hq, Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, one_mul]
      rw [← hlc, Polynomial.leadingCoeff, hH_deg_eq]
      exact hcoeff_pos
    have hM_lt : M < (minpoly Rmax α).natDegree := hgs_deg i₀
    have hdeg_mul' : (minpoly Rmax α).natDegree + q.natDegree = 2 * M := hdeg_mul
    exact ⟨q, by omega, ⟨M, by omega⟩, hq_lc, fun r => hq ▸ hH_eval r⟩
  have hsqrt : ∀ {a : Rmax}, 0 ≤ a → IsSquare a := by
    intro a ha
    by_contra hnsq
    obtain ⟨α, hα2⟩ := IsAlgClosed.exists_pow_nat_eq a.val zero_lt_two
    have hα_not : α ∉ Rmax := fun hmem =>
      hnsq ⟨⟨α, hmem⟩, Subtype.ext (by rw [← sq]; exact hα2.symm)⟩
    have hα_aeval : Polynomial.aeval α (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_eq_zero.mpr hα2
    have hα_int : IsIntegral Rmax α :=
      ⟨Polynomial.X ^ 2 - Polynomial.C a, Polynomial.monic_X_pow_sub_C a two_ne_zero, hα_aeval⟩
    have hμ_deg2 : 2 ≤ (minpoly Rmax α).natDegree := by
      by_contra! hlt
      have hpos := minpoly.natDegree_pos hα_int
      have hlin := (minpoly.monic hα_int).eq_X_add_C (by omega : (minpoly Rmax α).natDegree = 1)
      have hev := minpoly.aeval Rmax α
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      exact hα_not (eq_neg_of_add_eq_zero_left hev ▸ (-((minpoly Rmax α).coeff 0)).property)
    have hμ_eq : Polynomial.X ^ 2 - Polynomial.C a = minpoly Rmax α :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic hα_int) (Polynomial.monic_X_pow_sub_C a two_ne_zero)
        (minpoly.dvd Rmax α hα_aeval) (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hμ_deg2)
    obtain ⟨q, hq_deg, ⟨M, hM⟩, hq_lc, hq_eval⟩ := hexists_mul α hα_not hα_int
    rw [← hμ_eq, Polynomial.natDegree_X_pow_sub_C] at hq_deg hM
    have hq0 : q.natDegree = 0 := by omega
    have hq_c0 : 0 < q.coeff 0 := by rwa [Polynomial.leadingCoeff, hq0] at hq_lc
    have h1 : 1 ≤ ((Polynomial.X ^ 2 - Polynomial.C a) * q).eval 0 := hμ_eq ▸ hq_eval 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at h1
    nlinarith
  have hodd_root : ∀ (d : ℕ) (f : Polynomial Rmax), f.natDegree = d → Odd d →
      ∃ x : Rmax, f.IsRoot x := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hfdeg hodd
      have hfpos : 0 < f.natDegree := by rw [← hfdeg, Nat.odd_iff] at hodd; omega
      obtain ⟨p, hp_irr, g, rfl⟩ := Polynomial.exists_irreducible_of_natDegree_pos hfpos
      have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
      have hg0 : g ≠ 0 := fun h0 => by
        simp only [h0, mul_zero, Polynomial.natDegree_zero] at hfpos
        exact Nat.lt_irrefl 0 hfpos
      have hsum : p.natDegree + g.natDegree = d := by
        rw [← Polynomial.natDegree_mul hp_irr.ne_zero hg0, hfdeg]
      rcases Nat.even_or_odd p.natDegree with hpe | hpo
      · have hgo : Odd g.natDegree := (Nat.odd_add'.mp (hsum.symm ▸ hodd)).mpr hpe
        obtain ⟨r, hr⟩ := ih g.natDegree (by omega) g rfl hgo
        exact ⟨r, hr.dvd (dvd_mul_left g p)⟩
      · have hpA_deg : (p.map (algebraMap Rmax Ω)).degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hp_irr.ne_zero),
            Polynomial.natDegree_map_eq_of_injective (algebraMap Rmax Ω).injective]
          exact Nat.cast_ne_zero.mpr hp_pos.ne'
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (p.map (algebraMap Rmax Ω)) hpA_deg
        by_cases hαR : α ∈ Rmax
        · refine ⟨⟨α, hαR⟩, Polynomial.IsRoot.dvd ?_ (dvd_mul_right p g)⟩
          apply (algebraMap Rmax Ω).injective
          change (p.map (algebraMap Rmax Ω)).eval (algebraMap Rmax Ω ⟨α, hαR⟩) = 0 at hα
          rw [Polynomial.eval_map_apply] at hα
          simpa only [map_zero] using hα
        · exfalso
          have hα_aeval : Polynomial.aeval α p = 0 := by
            rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
          have hα_int : IsIntegral Rmax α := IsAlgebraic.isIntegral ⟨p, hp_irr.ne_zero, hα_aeval⟩
          have hμ_deg : (minpoly Rmax α).natDegree = p.natDegree := by
            rw [← minpoly.eq_of_irreducible hp_irr hα_aeval, mul_comm, Polynomial.natDegree_C_mul
              (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_irr.ne_zero))]
          obtain ⟨q, hq_lt, hq_even, _, hq_eval⟩ := hexists_mul α hαR hα_int
          have hq_odd : Odd q.natDegree := (Nat.even_add'.mp hq_even).mp (hμ_deg.symm ▸ hpo)
          obtain ⟨r, hr⟩ := ih q.natDegree (by omega) q rfl hq_odd
          have := hq_eval r
          rw [Polynomial.eval_mul, hr.eq_zero, mul_zero] at this
          linarith
  have hRC : IsRealClosed Rmax :=
    IsRealClosed.of_linearOrderedField hsqrt fun {f} hf => hodd_root f.natDegree f rfl hf
  have hmono : ∀ {a b : F}, a ≤ b → algebraMap F Rmax a ≤ algebraMap F Rmax b := fun {a b} h => by
    rw [← sub_nonneg, ← map_sub]
    exact (hcone_iff _).mpr (hP₀_le ⟨b - a, sub_nonneg.mpr h, rfl⟩)
  refine ⟨Rmax, inferInstance, instL, hSOR, hRC, algebraMap F Rmax, fun x y =>
    ⟨fun h => hmono h, fun h => by
      by_contra! hyx
      exact hyx.ne' ((algebraMap F Rmax).injective (le_antisymm h (hmono hyx.le)))⟩⟩

/-! ### 5. Zero-topology algebraic Perron–Frobenius theory over real-closed ordered fields -/

/-- Irreducible nonnegative matrix: entrywise `≥ 0` with strongly connected positive support
(`∀ i j, ∃ k, 0 < (A ^ k) i j`, including `1 × 1` nonnegative matrices via `k = 0`). -/
@[expose] def IsIrreducibleNonnegMat {R : Type u} [Semiring R] [PartialOrder R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, 0 ≤ A i j) ∧ ∀ i j : Fin n, ∃ k : ℕ, 0 < (A ^ k) i j

private noncomputable abbrev matPrincipalCharpoly {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) : Polynomial R :=
  (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).charpoly

/-- Finite set of all roots in `R` of all nonempty principal characteristic polynomials of `A`. -/
@[expose] noncomputable def principalMinorRootFinset {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Finset R :=
  ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).biUnion fun S =>
    ((A.submatrix (fun i : S => i.val) (fun j : S => j.val)).charpoly).roots.toFinset

private theorem charpoly_submatrix_equiv {R : Type u} [CommRing R] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).charpoly = M.charpoly := by
  change (Matrix.reindex e.symm e.symm M).charpoly = M.charpoly
  exact Matrix.charpoly_reindex e.symm M

private theorem matPrincipalCharpoly_eq_orderIso {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    matPrincipalCharpoly A S =
      (A.submatrix
        (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
        (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).charpoly :=
  (charpoly_submatrix_equiv (S.orderIsoOfFin rfl).toEquiv
    (A.submatrix (fun i : S => i.val) (fun j : S => j.val))).symm

private theorem matPrincipalCharpoly_monic {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    (matPrincipalCharpoly A S).Monic :=
  Matrix.charpoly_monic _

private theorem exists_principalMinor_eval_eq_zero_of_mem {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {r : R} (hr : r ∈ principalMinorRootFinset A) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (matPrincipalCharpoly A S).eval r = 0 := by
  rw [principalMinorRootFinset, Finset.mem_biUnion] at hr
  rcases hr with ⟨S, hSf, hSroot⟩
  have hSne : S.Nonempty := (Finset.mem_filter.mp hSf).right
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (matPrincipalCharpoly_monic A S).ne_zero,
    Polynomial.IsRoot.def] at hSroot
  exact ⟨S, hSne, hSroot⟩

private theorem eval_matPrincipalCharpoly {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (t : R) :
    (matPrincipalCharpoly A S).eval t =
      ((t • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
        (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
        (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).det := by
  rw [matPrincipalCharpoly_eq_orderIso]
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hiff : i = j ↔ (S.orderIsoOfFin rfl i).val = (S.orderIsoOfFin rfl j).val :=
    ⟨fun h => h ▸ rfl, fun h => (S.orderIsoOfFin rfl).injective (Subtype.ext h)⟩
  simp only [hiff]

private theorem matPrincipalCharpoly_submatrix_image {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (T : Finset (Fin n)) (U : Finset (Fin T.card)) :
    let e := T.orderIsoOfFin rfl
    matPrincipalCharpoly (A.submatrix (fun i => (e i).val) (fun j => (e j).val)) U =
      matPrincipalCharpoly A (U.image fun i => (e i).val) := by
  intro e
  let f : Fin T.card → Fin n := fun i => (e i).val
  have hf_inj : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  let U' : Finset (Fin n) := U.image f
  have hU'card : U'.card = U.card := Finset.card_image_of_injective U hf_inj
  simp only [matPrincipalCharpoly_eq_orderIso]
  let eU : Fin U.card ≃ Fin U'.card := finCongr hU'card.symm
  have hord : ∀ i : Fin U.card,
      (U'.orderIsoOfFin rfl (eU i)).val = (e (U.orderIsoOfFin rfl i).val).val := by
    let g : U ≃o U' :=
      { toFun := fun x => ⟨f x.val, Finset.mem_image_of_mem f x.property⟩
        invFun := fun y =>
          let hy := Finset.mem_image.mp y.property
          ⟨Classical.choose hy, (Classical.choose_spec hy).left⟩
        left_inv := fun x => Subtype.ext (hf_inj (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem f x.property))).right)
        right_inv := fun y => Subtype.ext
          (Classical.choose_spec (Finset.mem_image.mp y.property)).right
        map_rel_iff' := fun {a b} => by
          change (e a.val).val ≤ (e b.val).val ↔ a.val ≤ b.val
          exact OrderIso.le_iff_le e }
    have hiso : (U.orderIsoOfFin rfl).trans g =
        (Fin.castOrderIso hU'card.symm).trans (U'.orderIsoOfFin rfl) := Subsingleton.elim _ _
    intro i
    exact (congrArg (fun iso => (iso i).val) hiso).symm
  have hsub : (A.submatrix (fun i => (e i).val) (fun j => (e j).val)).submatrix
        (fun i => (U.orderIsoOfFin rfl i).val) (fun j => (U.orderIsoOfFin rfl j).val) =
      (A.submatrix (fun i => (U'.orderIsoOfFin rfl i).val)
        (fun j => (U'.orderIsoOfFin rfl j).val)).submatrix eU eU := by
    ext a b
    simp only [Matrix.submatrix_apply, hord a, hord b]
  rw [hsub]
  exact charpoly_submatrix_equiv eU _

private theorem adjugate_submatrix_diag_zero_eq_erase {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (T : Finset (Fin n)) (hT : 1 ≤ T.card) (t : R) :
    let e := T.orderIsoOfFin rfl
    let i₀ : Fin T.card := ⟨0, hT⟩
    (Matrix.adjugate (t • (1 : Matrix (Fin T.card) (Fin T.card) R) -
      A.submatrix (fun i => (e i).val) (fun j => (e j).val))) i₀ i₀ =
      (matPrincipalCharpoly A (T.erase (e i₀).val)).eval t := by
  intro e i₀
  let MT : Matrix (Fin T.card) (Fin T.card) R :=
    t • (1 : Matrix (Fin T.card) (Fin T.card) R) -
      A.submatrix (fun i => (e i).val) (fun j => (e j).val)
  rcases (⟨T.card - 1, by omega⟩ : ∃ m : ℕ, T.card = m + 1) with ⟨m, hm⟩
  let T' : Finset (Fin n) := T.erase (e i₀).val
  rw [eval_matPrincipalCharpoly]
  let eM : Fin (m + 1) ≃ Fin T.card := finCongr hm.symm
  have h00 := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eM MT) 0) 0
  simp only [Matrix.submatrix_apply] at h00
  have hi0 : eM 0 = i₀ := Fin.ext rfl
  rw [hi0] at h00
  change (Matrix.adjugate MT) i₀ i₀ = _
  rw [← h00, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have hT'card : T'.card = m := by
    have hc : T'.card = T.card - 1 := Finset.card_erase_of_mem (e i₀).property
    omega
  let eT' : Fin m ≃ Fin T'.card := finCongr hT'card.symm
  have hord : ∀ a : Fin m, (T'.orderIsoOfFin rfl (eT' a)).val = (e (eM a.succ)).val := by
    let g : Fin m ≃o T' :=
      { toFun := fun a => ⟨(e (eM a.succ)).val,
          Finset.mem_erase.mpr ⟨fun h => by
            have h1 : eM a.succ = i₀ := e.injective (Subtype.ext h)
            have h2 := congrArg Fin.val h1
            simp only [eM, finCongr_apply, Fin.val_cast, Fin.val_succ, i₀] at h2
            omega,
          (e (eM a.succ)).property⟩⟩
        invFun := fun x =>
          let idx := e.symm ⟨x.val, Finset.mem_of_mem_erase x.property⟩
          ⟨(eM.symm idx).val - 1, by
            have hlt := (eM.symm idx).isLt
            have hne0 : (eM.symm idx).val ≠ 0 := fun h0 => by
              have h1 : eM.symm idx = 0 := Fin.ext h0
              have h2 : idx = i₀ := by
                calc idx = eM (eM.symm idx) := (eM.apply_symm_apply idx).symm
                  _ = eM 0 := by rw [h1]
                  _ = i₀ := hi0
              have h3 : x.val = (e i₀).val := by
                have h4 := congrArg (fun u => (e u).val) h2
                simpa only [idx, OrderIso.apply_symm_apply] using h4
              exact (Finset.ne_of_mem_erase x.property) h3
            omega⟩
        left_inv := fun a => by
          apply Fin.ext
          dsimp only
          have h1 : e.symm ⟨(e (eM a.succ)).val, (e (eM a.succ)).property⟩ = eM a.succ :=
            e.symm_apply_apply (eM a.succ)
          rw [h1, Equiv.symm_apply_apply]
          simp only [Fin.val_succ, Nat.add_sub_cancel]
        right_inv := fun x => by
          apply Subtype.ext
          dsimp only
          set idx := e.symm ⟨x.val, Finset.mem_of_mem_erase x.property⟩
          have hne0 : (eM.symm idx).val ≠ 0 := fun h0 => by
            have h1 : eM.symm idx = 0 := Fin.ext h0
            have h2 : idx = i₀ := by
              calc idx = eM (eM.symm idx) := (eM.apply_symm_apply idx).symm
                _ = eM 0 := by rw [h1]
                _ = i₀ := hi0
            have h3 : x.val = (e i₀).val := by
              have h4 := congrArg (fun u => (e u).val) h2
              simpa only [idx, OrderIso.apply_symm_apply] using h4
            exact (Finset.ne_of_mem_erase x.property) h3
          have hsucc : (⟨(eM.symm idx).val - 1, by have := (eM.symm idx).isLt; omega⟩ :
              Fin m).succ = eM.symm idx := Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hsucc, Equiv.apply_symm_apply]
          simp only [idx, OrderIso.apply_symm_apply]
        map_rel_iff' := fun {a b} => by
          change e (eM a.succ) ≤ e (eM b.succ) ↔ a ≤ b
          rw [OrderIso.le_iff_le]
          change a.succ.val ≤ b.succ.val ↔ a.val ≤ b.val
          simp only [Fin.val_succ]
          omega }
    have hiso : g = (Fin.castOrderIso hT'card.symm).trans (T'.orderIsoOfFin rfl) :=
      Subsingleton.elim _ _
    intro a
    exact (congrArg (fun iso => (iso a).val) hiso).symm
  have hsub : (MT.submatrix eM eM).submatrix Fin.succ Fin.succ =
      ((t • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
        (fun i => (T'.orderIsoOfFin rfl i).val)
        (fun j => (T'.orderIsoOfFin rfl j).val)).submatrix eT' eT' := by
    ext a b
    simp only [Matrix.submatrix_apply, MT, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hord a, hord b]
    have hiff : eM a.succ = eM b.succ ↔ (e (eM a.succ)).val = (e (eM b.succ)).val :=
      ⟨fun h => h ▸ rfl, fun h => e.injective (Subtype.ext h)⟩
    simp only [hiff]
  rw [hsub, Matrix.det_submatrix_equiv_self]

private theorem matPrincipalCharpoly_univ {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matPrincipalCharpoly A Finset.univ = A.charpoly := by
  rw [matPrincipalCharpoly_eq_orderIso]
  let eU := (Finset.univ : Finset (Fin n)).orderIsoOfFin rfl
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n :=
    { toFun := fun i => (eU i).val
      invFun := fun x => eU.symm ⟨x, Finset.mem_univ x⟩
      left_inv := fun i => eU.symm_apply_apply i
      right_inv := fun x => congrArg Subtype.val (eU.apply_symm_apply ⟨x, Finset.mem_univ x⟩) }
  exact charpoly_submatrix_equiv e A

private theorem adjugate_diag_zero_eq_erase {R : Type u} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (t : R) :
    (Matrix.adjugate (t • (1 : Matrix (Fin n) (Fin n) R) - A)) ⟨0, hn⟩ ⟨0, hn⟩ =
      (matPrincipalCharpoly A (Finset.univ.erase ⟨0, hn⟩)).eval t := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hT : 1 ≤ (Finset.univ : Finset (Fin n)).card := by omega
  let eU := (Finset.univ : Finset (Fin n)).orderIsoOfFin rfl
  let g : Fin n ≃o (Finset.univ : Finset (Fin n)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hiso : eU = (Fin.castOrderIso hcard).trans g := Subsingleton.elim _ _
  have heU_val : ∀ i : Fin (Finset.univ : Finset (Fin n)).card, (eU i).val = (finCongr hcard) i :=
    fun i => congrArg (fun iso => (iso i).val) hiso
  have heU0 : (eU ⟨0, hT⟩).val = ⟨0, hn⟩ := by
    rw [heU_val]; exact Fin.ext rfl
  have hmain := adjugate_submatrix_diag_zero_eq_erase A Finset.univ hT t
  dsimp only at hmain
  rw [heU0] at hmain
  rw [← hmain]
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr hcard
  have hMsub : (t • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix e e =
      t • (1 : Matrix (Fin (Finset.univ : Finset (Fin n)).card)
        (Fin (Finset.univ : Finset (Fin n)).card) R) -
      A.submatrix (fun i => (eU i).val) (fun j => (eU j).val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, heU_val i, heU_val j]
    have hiff : e i = e j ↔ i = j := e.injective.eq_iff
    simp only [hiff, e]
  have hadj := Matrix.adjugate_submatrix_equiv_self e (t • (1 : Matrix (Fin n) (Fin n) R) - A)
  rw [hMsub] at hadj
  have h00 := congrFun (congrFun hadj ⟨0, hT⟩) ⟨0, hT⟩
  simp only [Matrix.submatrix_apply] at h00
  have he0 : e ⟨0, hT⟩ = ⟨0, hn⟩ := Fin.ext rfl
  rw [he0] at h00
  exact h00.symm

private theorem matPrincipalCharpoly_singleton {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    matPrincipalCharpoly A {i} = Polynomial.X - Polynomial.C (A i i) := by
  rw [matPrincipalCharpoly_eq_orderIso]
  have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  let e1 : Fin ({i} : Finset (Fin n)).card ≃ Fin 1 := finCongr hcard
  have hre : (A.submatrix
      (fun a : Fin ({i} : Finset (Fin n)).card => (({i} : Finset (Fin n)).orderIsoOfFin rfl a).val)
      (fun b : Fin ({i} : Finset (Fin n)).card =>
        (({i} : Finset (Fin n)).orderIsoOfFin rfl b).val)).charpoly =
      (Matrix.of fun _ _ : Fin 1 => A i i).charpoly := by
    have hsub : (Matrix.of fun _ _ : Fin 1 => A i i).submatrix e1 e1 =
        A.submatrix
          (fun a => (({i} : Finset (Fin n)).orderIsoOfFin rfl a).val)
          (fun b => (({i} : Finset (Fin n)).orderIsoOfFin rfl b).val) := by
      ext a b
      have ha : (({i} : Finset (Fin n)).orderIsoOfFin rfl a).val = i :=
        Finset.mem_singleton.mp (({i} : Finset (Fin n)).orderIsoOfFin rfl a).property
      have hb : (({i} : Finset (Fin n)).orderIsoOfFin rfl b).val = i :=
        Finset.mem_singleton.mp (({i} : Finset (Fin n)).orderIsoOfFin rfl b).property
      simp only [Matrix.submatrix_apply, Matrix.of_apply, ha, hb]
    rw [← hsub]
    exact charpoly_submatrix_equiv e1 _
  rw [hre]
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, ↓reduceIte]

/-- When `1 ≤ n`, `principalMinorRootFinset A` is nonempty (contains every diagonal entry). -/
theorem principalMinorRootFinset_nonempty {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (principalMinorRootFinset A).Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨A i₀ i₀, ?_⟩
  rw [principalMinorRootFinset, Finset.mem_biUnion]
  refine ⟨{i₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty i₀⟩, ?_⟩
  change A i₀ i₀ ∈ (matPrincipalCharpoly A {i₀}).roots.toFinset
  rw [matPrincipalCharpoly_singleton, Multiset.mem_toFinset,
    Polynomial.mem_roots (Polynomial.X_sub_C_ne_zero _), Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

/-- Algebraic Perron–Frobenius root `ρ(A) := max` root in `R` of all nonempty principal minors
`det(t • 1 - A_S)`. -/
@[expose] noncomputable def perronFrobeniusRoot {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) : R :=
  (principalMinorRootFinset A).max' (principalMinorRootFinset_nonempty hn A)

private theorem exists_principalMinor_eval_eq_zero_at_rho {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) = 0 :=
  exists_principalMinor_eval_eq_zero_of_mem
    (Finset.max'_mem (principalMinorRootFinset A) (principalMinorRootFinset_nonempty hn A))

private theorem diag_le_perronFrobeniusRoot {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    A i i ≤ perronFrobeniusRoot hn A := by
  refine Finset.le_max' (principalMinorRootFinset A) (A i i) ?_
  rw [principalMinorRootFinset, Finset.mem_biUnion]
  refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty i⟩, ?_⟩
  change A i i ∈ (matPrincipalCharpoly A {i}).roots.toFinset
  rw [matPrincipalCharpoly_singleton, Multiset.mem_toFinset,
    Polynomial.mem_roots (Polynomial.X_sub_C_ne_zero _), Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

private theorem perronFrobeniusRoot_nonneg {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    0 ≤ perronFrobeniusRoot hn A :=
  le_trans (hA ⟨0, hn⟩ ⟨0, hn⟩) (diag_le_perronFrobeniusRoot hn A ⟨0, hn⟩)

private theorem root_le_perronFrobeniusRoot {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R)
    {S : Finset (Fin n)} (hSne : S.Nonempty) {r : R}
    (hr : (matPrincipalCharpoly A S).eval r = 0) :
    r ≤ perronFrobeniusRoot hn A := by
  refine Finset.le_max' (principalMinorRootFinset A) r ?_
  rw [principalMinorRootFinset, Finset.mem_biUnion]
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne⟩, ?_⟩
  have hne0 : matPrincipalCharpoly A S ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
  exact hr

private theorem principalMinor_eval_pos_of_gt_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {S : Finset (Fin n)} (hSne : S.Nonempty) {s : R} (hs : perronFrobeniusRoot hn A < s) :
    0 < (matPrincipalCharpoly A S).eval s := by
  let B : R := ∑ i : Fin n, ∑ j : Fin n, A i j
  let T : R := max s (B + 1) + 1
  have hsT : s < T := by
    have h1 : s ≤ max s (B + 1) := le_max_left _ _
    linarith
  have hT_pos : 0 < (matPrincipalCharpoly A S).eval T := by
    rw [eval_matPrincipalCharpoly]
    refine levy_desplanques_det_pos _ fun i => ?_
    let e := S.orderIsoOfFin rfl
    have hrow : ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i,
        |((T • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix (fun a => (e a).val)
          (fun b => (e b).val)) i j| =
        ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, A (e i).val (e j).val :=
      Finset.sum_congr rfl fun j hj => by
        have hne : (e i).val ≠ (e j).val := fun h =>
          (Finset.ne_of_mem_erase hj).symm (e.injective (Subtype.ext h))
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hne, smul_eq_mul, mul_zero, zero_sub, abs_neg,
          abs_of_nonneg (hA _ _)]
    have hdiag : ((T • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix (fun a => (e a).val)
        (fun b => (e b).val)) i i = T - A (e i).val (e i).val := by
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hrow, hdiag]
    have hsum_le : A (e i).val (e i).val +
        ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, A (e i).val (e j).val ≤ B := by
      rw [Finset.add_sum_erase Finset.univ (fun j => A (e i).val (e j).val) (Finset.mem_univ i)]
      have h1 : ∑ j : Fin S.card, A (e i).val (e j).val = ∑ j ∈ S, A (e i).val j :=
        Finset.sum_nbij (fun j => (e j).val) (fun j _ => (e j).property)
          (fun a _ b _ h => e.injective (Subtype.ext h))
          (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by
            simp only [OrderIso.apply_symm_apply]⟩)
          (fun _ _ => rfl)
      rw [h1]
      have h2 : ∑ j ∈ S, A (e i).val j ≤ ∑ j : Fin n, A (e i).val j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hA _ j
      have h3 : ∑ j : Fin n, A (e i).val j ≤ B :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hA a b)
          (Finset.mem_univ (e i).val)
      linarith
    have hTB : B + 1 < T := by
      have h1 : B + 1 ≤ max s (B + 1) := le_max_right _ _
      linarith
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hle_rho := root_le_perronFrobeniusRoot hn A hSne heq
    linarith
  · rcases isRealClosed_poly_ivt _ (matPrincipalCharpoly A S) le_rfl hsT hlt hT_pos with
      ⟨r, hsr, _, hfr⟩
    have hle_rho := root_le_perronFrobeniusRoot hn A hSne hfr
    linarith

private theorem resolvent_nonneg_of_gt_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {s : R} (hs : perronFrobeniusRoot hn A < s) :
    IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
      ∀ i j : Fin n, 0 ≤ (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j := by
  have hfp := fiedler_ptak_mMatrix_tfae hA s
  refine hfp.left.mpr (hfp.right.left.mpr fun k => ?_)
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i ≤ k
  have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  have hpos := principalMinor_eval_pos_of_gt_rho hn hA hSne hs
  rw [eval_matPrincipalCharpoly] at hpos
  have hScard : S.card = k.val + 1 := by
    have heq : S = Finset.Iic k := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rw [heq, Fin.card_Iic]
  let eFin : Fin (k.val + 1) ≃ Fin S.card := finCongr hScard.symm
  have hsub_eq : ((s • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
      (fun r : Fin (k.val + 1) =>
        ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
      (fun c : Fin (k.val + 1) =>
        ⟨c.val, Nat.lt_of_lt_of_le c.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)) =
      ((s • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
        (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
        (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val)).submatrix eFin eFin := by
    have hord : ∀ r : Fin (k.val + 1),
        (S.orderIsoOfFin rfl (eFin r)).val =
          ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩ := by
      let f : Fin (k.val + 1) ↪o Fin n :=
        ⟨⟨fun r => ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩,
          fun a b h => Fin.ext (Fin.mk.inj h)⟩, Iff.rfl⟩
      let g : Fin (k.val + 1) ≃o S :=
        { toFun := fun r =>
            ⟨f r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.is_lt⟩⟩
          invFun := fun x =>
            ⟨x.val.val, Nat.lt_succ_of_le (Finset.mem_filter.mp x.property).right⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Subtype.ext (Fin.ext rfl)
          map_rel_iff' := Iff.rfl }
      have hiso : (S.orderIsoOfFin rfl).trans g.symm = Fin.castOrderIso hScard :=
        Subsingleton.elim _ _
      intro r
      have h1 : g.symm (S.orderIsoOfFin rfl (eFin r)) = r := by
        have h2 := congrArg (fun iso => iso (eFin r)) hiso
        simp only [OrderIso.trans_apply] at h2
        rw [h2]
        apply Fin.ext
        simp only [Fin.castOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_cast, eFin,
          finCongr_apply]
      have h3 := congrArg (fun u => (g u).val) h1
      simp only [OrderIso.apply_symm_apply] at h3
      exact h3
    ext a b
    simp only [Matrix.submatrix_apply, hord a, hord b]
  rw [sylvesterLeadingMinor, hsub_eq, Matrix.det_submatrix_equiv_self]
  exact hpos

private theorem poly_eval_nonneg_of_forall_gt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : Polynomial R) (ρ : R) (h : ∀ s : R, ρ < s → 0 ≤ p.eval s) :
    0 ≤ p.eval ρ := by
  by_contra hneg
  push Not at hneg
  let q : Polynomial R := p.comp (Polynomial.X + Polynomial.C ρ)
  have hq0 : q.eval 0 = p.eval ρ := by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add]
  have hq_nn : ∀ t : R, 0 < t → 0 ≤ q.eval t := fun t ht => by
    have hev : q.eval t = p.eval (t + ρ) := by
      simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [hev]
    exact h (t + ρ) (by linarith)
  let B : R := ∑ k ∈ Finset.range q.natDegree, |q.coeff (k + 1)|
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun k _ => abs_nonneg _
  let t : R := min 1 ((-q.eval 0) / (2 * (B + 1)))
  have htpos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htB : t * B ≤ (-q.eval 0) / 2 := by
    have ht_le : t ≤ (-q.eval 0) / (2 * (B + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right ht_le hBnn
    have hB_le : (-q.eval 0) / (2 * (B + 1)) * B ≤ (-q.eval 0) / 2 := by
      have h1 : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : (-q.eval 0) / (2 * (B + 1)) * B = ((-q.eval 0) / 2) * (B / (B + 1)) := by
        rw [div_mul_eq_mul_div, div_mul_div_comm]
      rw [h2]
      calc ((-q.eval 0) / 2) * (B / (B + 1))
          ≤ ((-q.eval 0) / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (-q.eval 0) / 2 := mul_one _
    linarith
  have hq_expand : q.eval t =
      q.eval 0 + ∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) * t ^ (k + 1) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one,
      ← Polynomial.coeff_zero_eq_eval_zero, add_comm]
  have hsum_le : ∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) * t ^ (k + 1) ≤ t * B := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow_le : t ^ (k + 1) ≤ t := by
      rw [pow_succ']
      calc t * t ^ k ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ htpos.le ht1) htpos.le
        _ = t := mul_one t
    calc q.coeff (k + 1) * t ^ (k + 1)
        ≤ |q.coeff (k + 1)| * t ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg htpos.le _)
      _ ≤ |q.coeff (k + 1)| * t := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = t * |q.coeff (k + 1)| := mul_comm _ _
  have hqt_neg : q.eval t < 0 := by linarith
  linarith [hq_nn t htpos]

private theorem adjugate_nonneg_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    ∀ i j : Fin n, 0 ≤ (Matrix.adjugate (perronFrobeniusRoot hn A •
      (1 : Matrix (Fin n) (Fin n) R) - A)) i j := by
  intro i j
  let P : Matrix (Fin n) (Fin n) (Polynomial R) := Matrix.charmatrix A
  let p : Polynomial R := (Matrix.adjugate P) i j
  have hpeval : ∀ s : R, p.eval s =
      (Matrix.adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A)) i j := by
    intro s
    have hmap : (P.map (Polynomial.evalRingHom s)) = s • (1 : Matrix (Fin n) (Fin n) R) - A := by
      ext a b
      change Polynomial.eval s
        (((Matrix.scalar (Fin n) (Polynomial.X : Polynomial R) -
          Polynomial.C.mapMatrix A) : Matrix (Fin n) (Fin n) (Polynomial R)) a b) = _
      rw [Matrix.sub_apply, Polynomial.eval_sub, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.eval_C]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simp only [Polynomial.eval_X, mul_one]
      · simp only [Polynomial.eval_zero, mul_zero]
    have hadj := RingHom.map_adjugate (Polynomial.evalRingHom s) P
    have hentry := congrFun (congrFun hadj i) j
    change p.eval s = (Matrix.adjugate (P.map (Polynomial.evalRingHom s))) i j at hentry
    rw [hmap] at hentry
    exact hentry
  rw [← hpeval (perronFrobeniusRoot hn A)]
  refine poly_eval_nonneg_of_forall_gt p (perronFrobeniusRoot hn A) fun s hs => ?_
  rw [hpeval s]
  rcases resolvent_nonneg_of_gt_rho hn hA hs with ⟨hunit, hinv_nn⟩
  have hdet_pos : 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A).det := by
    have hpos := principalMinor_eval_pos_of_gt_rho hn hA
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hs
    rw [matPrincipalCharpoly_univ, Matrix.eval_charpoly] at hpos
    have hsc : Matrix.scalar (Fin n) s = s • (1 : Matrix (Fin n) (Fin n) R) := by
      ext a b; simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rwa [hsc] at hpos
  have hadj_eq : Matrix.adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A) =
      (s • (1 : Matrix (Fin n) (Fin n) R) - A).det •
        (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ := by
    have h1 := Matrix.mul_adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A)
    have h2 := Matrix.nonsing_inv_mul (s • (1 : Matrix (Fin n) (Fin n) R) - A)
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    calc Matrix.adjugate (s • 1 - A)
        = 1 * Matrix.adjugate (s • 1 - A) := (Matrix.one_mul _).symm
      _ = ((s • 1 - A)⁻¹ * (s • 1 - A)) * Matrix.adjugate (s • 1 - A) := by rw [h2]
      _ = (s • 1 - A)⁻¹ * ((s • 1 - A) * Matrix.adjugate (s • 1 - A)) := Matrix.mul_assoc _ _ _
      _ = (s • 1 - A)⁻¹ * ((s • 1 - A).det • 1) := by rw [h1]
      _ = (s • 1 - A).det • (s • 1 - A)⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hadj_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg hdet_pos.le (hinv_nn i j)

private theorem mat_pow_nonneg {R : Type u} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : Fin n), 0 ≤ (A ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (ih i r) (hA r j)

private theorem mat_pow_pos_iff_walk {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : Fin n),
      0 < (A ^ k) i j ↔
        ∃ v : Fin (k + 1) → Fin n,
          v 0 = i ∧ v (Fin.last k) = j ∧ ∀ r : Fin k, 0 < A (v r.castSucc) (v r.succ) := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    constructor
    · intro hpos
      have hij : i = j := by
        by_contra hne
        simp only [hne, ↓reduceIte, lt_self_iff_false] at hpos
      subst hij
      exact ⟨fun _ => i, rfl, rfl, fun r => Fin.elim0 r⟩
    · rintro ⟨v, h0, hlast, _⟩
      have hij : i = j := by rw [← h0, ← hlast]; rfl
      simp only [hij, ↓reduceIte, zero_lt_one]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · intro hpos
      have hex : ∃ m : Fin n, 0 < (A ^ k) i m * A m j := by
        by_contra hnone
        push Not at hnone
        have hle : ∑ m : Fin n, (A ^ k) i m * A m j ≤ 0 :=
          Finset.sum_nonpos fun m _ => hnone m
        linarith
      rcases hex with ⟨m, hm⟩
      have hm1 : 0 < (A ^ k) i m := by
        refine lt_of_le_of_ne (mat_pow_nonneg hA k i m) (Ne.symm fun h0 => ?_)
        rw [h0, zero_mul] at hm
        exact lt_irrefl 0 hm
      have hm2 : 0 < A m j := by
        refine lt_of_le_of_ne (hA m j) (Ne.symm fun h0 => ?_)
        rw [h0, mul_zero] at hm
        exact lt_irrefl 0 hm
      rcases (ih i m).mp hm1 with ⟨v, hv0, hvlast, hvedge⟩
      refine ⟨Fin.snoc v j, ?_, ?_, fun r => ?_⟩
      · rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc, hv0]
      · simp only [Fin.snoc_last]
      · refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hvlast]
          exact hm2
        · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]
          exact hvedge r'
    · rintro ⟨v, hv0, hvlast, hvedge⟩
      let m : Fin n := v (Fin.last k).castSucc
      have h1 : 0 < (A ^ k) i m := (ih i m).mpr
        ⟨fun a => v a.castSucc, hv0, rfl, fun r => by
          have he := hvedge r.castSucc
          simpa only [Fin.succ_castSucc] using he⟩
      have h2 : 0 < A m j := by
        have he := hvedge (Fin.last k)
        simpa only [Fin.succ_last, hvlast, m] using he
      exact lt_of_lt_of_le (mul_pos h1 h2)
        (Finset.single_le_sum (fun r _ => mul_nonneg (mat_pow_nonneg hA k i r) (hA r j))
          (Finset.mem_univ m))

private theorem irreducible_exists_pow_lt_n {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsIrreducibleNonnegMat A) (i j : Fin n) :
    ∃ k < n, 0 < (A ^ k) i j := by
  let _ : DecidablePred (fun k : ℕ => 0 < (A ^ k) i j) := Classical.decPred _
  let k : ℕ := Nat.find (hA.right i j)
  have hk_pos : 0 < (A ^ k) i j := Nat.find_spec (hA.right i j)
  have hk_min : ∀ m < k, ¬ 0 < (A ^ m) i j := fun m hm => Nat.find_min (hA.right i j) hm
  refine ⟨k, ?_, hk_pos⟩
  by_contra hge
  have hnk : n ≤ k := Nat.le_of_not_lt hge
  rcases (mat_pow_pos_iff_walk hA.left k i j).mp hk_pos with ⟨v, hv0, hvlast, hvedge⟩
  have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_fin, Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt v hlt_card with ⟨a, b, hab, hvab⟩
  have hex_lt : ∃ a' b' : Fin (k + 1), a' < b' ∧ v a' = v b' := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hvab⟩
    · exact ⟨b, a, h, hvab.symm⟩
  rcases hex_lt with ⟨a', b', hab', hvab'⟩
  let k' : ℕ := a'.val + (k - b'.val)
  have hk'_lt : k' < k := by have := a'.isLt; have := b'.isLt; omega
  let w : Fin (k' + 1) → Fin n := fun t =>
    if ht : t.val ≤ a'.val then v ⟨t.val, by have := a'.isLt; omega⟩
    else v ⟨t.val - a'.val + b'.val, by have := t.isLt; have := b'.isLt; omega⟩
  have hw_pos : 0 < (A ^ k') i j := (mat_pow_pos_iff_walk hA.left k' i j).mpr ⟨w, ?_, ?_, ?_⟩
  · exact False.elim (hk_min k' hk'_lt hw_pos)
  · simp only [w, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hv0
  · simp only [w, Fin.val_last]
    split_ifs with hle
    · have hb_k : b'.val = k := by have := b'.isLt; omega
      have hk'_eq : k' = a'.val := by omega
      have hka : (⟨k', by have := a'.isLt; omega⟩ : Fin (k + 1)) = a' := Fin.ext hk'_eq
      have hbk : b' = Fin.last k := Fin.ext hb_k
      rw [hka, hvab', hbk, hvlast]
    · have heq_k : ⟨k' - a'.val + b'.val, by have := b'.isLt; omega⟩ = Fin.last k :=
        Fin.ext (by simp only [Fin.val_last, k']; have := b'.isLt; omega)
      rw [heq_k, hvlast]
  · intro r
    simp only [w, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : r.val + 1 ≤ a'.val
    · have h0 : r.val ≤ a'.val := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact hvedge ⟨r.val, by have := a'.isLt; omega⟩
    · by_cases h0 : r.val ≤ a'.val
      · have hra : r.val = a'.val := by omega
        simp only [h0, h1, ↓reduceDIte]
        have heq1 : (⟨r.val, by have := a'.isLt; omega⟩ : Fin (k + 1)) = a' := Fin.ext hra
        rw [heq1, hvab']
        have heq2 : (⟨r.val + 1 - a'.val + b'.val, by have := r.isLt; have := b'.isLt; omega⟩ :
            Fin (k + 1)) = (⟨b'.val, by have := b'.isLt; omega⟩ : Fin k).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have heq_b : b' = (⟨b'.val, by have := r.isLt; have := b'.isLt; omega⟩ : Fin k).castSucc :=
          Fin.ext rfl
        have hb_lt_k : b'.val < k := by have := r.isLt; have := b'.isLt; omega
        have he := hvedge ⟨b'.val, hb_lt_k⟩
        have hcast : (⟨b'.val, hb_lt_k⟩ : Fin k).castSucc = b' := Fin.ext rfl
        have hsucc : (⟨b'.val, hb_lt_k⟩ : Fin k).succ =
            ⟨r.val + 1 - a'.val + b'.val, by have := r.isLt; have := b'.isLt; omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hcast, hsucc] at he
        exact he
      · simp only [h0, h1, ↓reduceDIte]
        have hidx : r.val - a'.val + b'.val < k := by have := r.isLt; have := b'.isLt; omega
        have he := hvedge ⟨r.val - a'.val + b'.val, hidx⟩
        have hsucc : (⟨r.val - a'.val + b'.val, hidx⟩ : Fin k).succ =
            ⟨r.val + 1 - a'.val + b'.val, by have := r.isLt; have := b'.isLt; omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hsucc] at he
        exact he

private theorem irreducible_sum_pows_pos {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsIrreducibleNonnegMat A) (i j : Fin n) :
    0 < (∑ k ∈ Finset.range n, A ^ k) i j := by
  rcases irreducible_exists_pow_lt_n hA i j with ⟨k, hkn, hkpos⟩
  rw [Matrix.sum_apply]
  exact lt_of_lt_of_le hkpos (Finset.single_le_sum
    (fun m _ => mat_pow_nonneg hA.left m i j) (Finset.mem_range.mpr hkn))

private theorem irreducible_no_strict_subeigenvector {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A)
    {u : Fin n → R} (hu_nn : ∀ i : Fin n, 0 ≤ u i) (hu_ne : u ≠ 0)
    (hsub : ∀ i : Fin n, perronFrobeniusRoot hn A * u i ≤ (A *ᵥ u) i) :
    A *ᵥ u = perronFrobeniusRoot hn A • u := by
  let ρ := perronFrobeniusRoot hn A
  by_contra hne
  let w : Fin n → R := A *ᵥ u - ρ • u
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i => sub_nonneg.mpr (hsub i)
  have hw_ne : w ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  let P : Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, A ^ k
  have hP_pos : ∀ i j : Fin n, 0 < P i j := irreducible_sum_pows_pos hA
  have hAP_comm : A * P = P * A := by
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (pow_mul_comm' A k).symm
  have hP_pos_vec : ∀ {z : Fin n → R}, (∀ i, 0 ≤ z i) → z ≠ 0 → ∀ i : Fin n, 0 < (P *ᵥ z) i := by
    intro z hznn hzne i
    have hex : ∃ j : Fin n, 0 < z j := by
      by_contra hnone
      push Not at hnone
      exact hzne (funext fun j => le_antisymm (hnone j) (hznn j))
    rcases hex with ⟨j, hj⟩
    exact lt_of_lt_of_le (mul_pos (hP_pos i j) hj)
      (Finset.single_le_sum (fun r _ => mul_nonneg (hP_pos i r).le (hznn r)) (Finset.mem_univ j))
  let y : Fin n → R := P *ᵥ u
  have hy_pos : ∀ i : Fin n, 0 < y i := hP_pos_vec hu_nn hu_ne
  have hAy_gt : ∀ i : Fin n, ρ * y i < (A *ᵥ y) i := by
    intro i
    have hdiff : (A *ᵥ y - ρ • y) i = (P *ᵥ w) i := by
      have hvec : A *ᵥ y - ρ • y = P *ᵥ w := by
        dsimp only [y, w]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAP_comm,
          ← Matrix.mulVec_mulVec]
      exact congrFun hvec i
    have hpos_w : 0 < (P *ᵥ w) i := hP_pos_vec hw_nn hw_ne i
    have hsub_i : (A *ᵥ y - ρ • y) i = (A *ᵥ y) i - ρ * y i := rfl
    linarith
  have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n => (A *ᵥ y) i / y i) hne_u with
    ⟨i₀, _, hi₀min⟩
  let s : R := (A *ᵥ y) i₀ / y i₀
  have hρs : ρ < s := (lt_div_iff₀ (hy_pos i₀)).mpr (hAy_gt i₀)
  let t : R := (ρ + s) / 2
  have hρt : ρ < t := by dsimp only [t]; linarith
  have hts : t < s := by dsimp only [t]; linarith
  rcases resolvent_nonneg_of_gt_rho hn hA.left hρt with ⟨hunit, hinv_nn⟩
  have hty_neg : ∀ i : Fin n, ((t • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ y) i ≤ 0 := by
    intro i
    have hsle : s ≤ (A *ᵥ y) i / y i := hi₀min i (Finset.mem_univ i)
    have hsy : s * y i ≤ (A *ᵥ y) i := (le_div_iff₀ (hy_pos i)).mp hsle
    have hty_eq : ((t • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ y) i = t * y i - (A *ᵥ y) i := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [hty_eq]
    nlinarith [hy_pos i]
  have hy_le0 : y ⟨0, hn⟩ ≤ 0 := by
    have hrecover : (t • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ *ᵥ
        ((t • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rw [← hrecover, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hinv_nn ⟨0, hn⟩ j) (hty_neg j)
  linarith [hy_pos ⟨0, hn⟩]

private theorem irreducible_proper_principalMinor_pos_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A)
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hSprop : S ≠ Finset.univ) :
    0 < (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) := by
  let ρ := perronFrobeniusRoot hn A
  have hge0 : ∀ T : Finset (Fin n), T.Nonempty → 0 ≤ (matPrincipalCharpoly A T).eval ρ :=
    fun T hTne => poly_eval_nonneg_of_forall_gt (matPrincipalCharpoly A T) ρ fun s hs =>
      (principalMinor_eval_pos_of_gt_rho hn hA.left hTne hs).le
  by_contra hnot
  have hS0 : (matPrincipalCharpoly A S).eval ρ = 0 :=
    le_antisymm (le_of_not_gt hnot) (hge0 S hSne)
  let Bad : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T => T.Nonempty ∧ T ≠ Finset.univ ∧ (matPrincipalCharpoly A T).eval ρ = 0
  have hBad_ne : Bad.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hSprop, hS0⟩⟩
  rcases Finset.exists_min_image Bad Finset.card hBad_ne with ⟨T, hTbad, hTmin⟩
  have hTspec := (Finset.mem_filter.mp hTbad).right
  have hTne : T.Nonempty := hTspec.left
  have hTprop : T ≠ Finset.univ := hTspec.right.left
  have hT0 : (matPrincipalCharpoly A T).eval ρ = 0 := hTspec.right.right
  have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  let e := T.orderIsoOfFin rfl
  let AT : Matrix (Fin T.card) (Fin T.card) R :=
    A.submatrix (fun i => (e i).val) (fun j => (e j).val)
  have hATnn : ∀ i j : Fin T.card, 0 ≤ AT i j := fun i j => hA.left (e i).val (e j).val
  have hρT_le : perronFrobeniusRoot hTcard_pos AT ≤ ρ := by
    rcases exists_principalMinor_eval_eq_zero_at_rho hTcard_pos AT with ⟨U, hUne, hevU⟩
    rw [matPrincipalCharpoly_submatrix_image A T U] at hevU
    exact root_le_perronFrobeniusRoot hn A (hUne.image _) hevU
  have hρT_ge : ρ ≤ perronFrobeniusRoot hTcard_pos AT := by
    refine root_le_perronFrobeniusRoot hTcard_pos AT
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hTcard_pos⟩⟩) ?_
    rw [matPrincipalCharpoly_univ]
    rwa [matPrincipalCharpoly_eq_orderIso] at hT0
  have hρT_eq : perronFrobeniusRoot hTcard_pos AT = ρ := le_antisymm hρT_le hρT_ge
  let MT : Matrix (Fin T.card) (Fin T.card) R := ρ • 1 - AT
  have hMT_det0 : MT.det = 0 := by
    have h1 := eval_matPrincipalCharpoly A T ρ
    rw [hT0] at h1
    have hMTeq : MT = (ρ • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
        (fun i => (e i).val) (fun j => (e j).val) := by
      ext i j
      simp only [MT, AT, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.submatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hiff : i = j ↔ (e i).val = (e j).val :=
        ⟨fun h => h ▸ rfl, fun h => e.injective (Subtype.ext h)⟩
      simp only [hiff]
    rw [hMTeq]
    exact h1.symm
  have hadj_nn : ∀ i j : Fin T.card, 0 ≤ (Matrix.adjugate MT) i j := by
    have h := adjugate_nonneg_at_rho hTcard_pos hATnn
    rwa [hρT_eq] at h
  let i₀ : Fin T.card := ⟨0, hTcard_pos⟩
  have hdiag_pos : 0 < (Matrix.adjugate MT) i₀ i₀ := by
    rw [adjugate_submatrix_diag_zero_eq_erase A T hTcard_pos ρ]
    rcases eq_or_lt_of_le hTcard_pos with h1 | h2
    · have hemp : T.erase (e i₀).val = ∅ := by
        have hc := Finset.card_erase_of_mem (e i₀).property
        exact Finset.card_eq_zero.mp (by omega)
      rw [hemp, eval_matPrincipalCharpoly]
      let e0 : Fin (∅ : Finset (Fin n)).card ≃ Fin 0 := finCongr Finset.card_empty
      rw [← Matrix.det_submatrix_equiv_self e0.symm, Matrix.det_fin_zero]
      exact zero_lt_one
    · let T' : Finset (Fin n) := T.erase (e i₀).val
      have hT'ne : T'.Nonempty := by
        have hc : T'.card = T.card - 1 := Finset.card_erase_of_mem (e i₀).property
        exact Finset.card_pos.mp (by omega)
      have hT'prop : T' ≠ Finset.univ := fun h => hTprop (eq_top_mono (Finset.erase_subset _ T) h)
      by_contra hnot'
      have hT'0 : (matPrincipalCharpoly A T').eval ρ = 0 :=
        le_antisymm (le_of_not_gt hnot') (hge0 T' hT'ne)
      have hT'bad : T' ∈ Bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'ne, hT'prop, hT'0⟩
      have hle := hTmin T' hT'bad
      have hc : T'.card = T.card - 1 := Finset.card_erase_of_mem (e i₀).property
      omega
  let uT : Fin T.card → R := fun a => (Matrix.adjugate MT) a i₀
  have hAT_uT : AT *ᵥ uT = ρ • uT := by
    have hmul : MT *ᵥ uT = 0 := by
      funext a
      have h1 := congrFun (congrFun (Matrix.mul_adjugate MT) a) i₀
      rw [hMT_det0, zero_smul, Matrix.zero_apply] at h1
      exact h1
    have hsub : MT *ᵥ uT = ρ • uT - AT *ᵥ uT := by
      simp only [MT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsub] at hmul
    exact (sub_eq_zero.mp hmul).symm
  let u : Fin n → R := fun i =>
    if hi : i ∈ T then uT (e.symm ⟨i, hi⟩) else 0
  have hu_nn : ∀ i : Fin n, 0 ≤ u i := fun i => by
    dsimp only [u]
    split_ifs
    · exact hadj_nn _ i₀
    · exact le_rfl
  have hu_i0_pos : 0 < u (e i₀).val := by
    have hmem : (e i₀).val ∈ T := (e i₀).property
    simp only [u, hmem, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
    exact hdiag_pos
  have hu_ne : u ≠ 0 := fun h0 => by
    have h := congrFun h0 (e i₀).val
    rw [Pi.zero_apply] at h
    linarith
  have hsub_u : ∀ i : Fin n, ρ * u i ≤ (A *ᵥ u) i := by
    intro i
    by_cases hi : i ∈ T
    · have hsum_T : ∑ j ∈ T, A i j * u j = ρ * u i := by
        have h1 : ∑ j ∈ T, A i j * u j = (AT *ᵥ uT) (e.symm ⟨i, hi⟩) := by
          refine (Finset.sum_nbij (fun j : Fin T.card => (e j).val)
            (fun j _ => (e j).property)
            (fun a _ b _ h => e.injective (Subtype.ext h))
            (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by
              simp only [OrderIso.apply_symm_apply]⟩)
            (fun j _ => ?_)).symm
          simp only [AT, Matrix.submatrix_apply, OrderIso.apply_symm_apply, u, (e j).property,
            ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
        rw [h1, hAT_uT]
        simp only [Pi.smul_apply, smul_eq_mul, u, hi, ↓reduceDIte]
      rw [← hsum_T, Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun j _ _ => mul_nonneg (hA.left i j) (hu_nn j)
    · simp only [u, hi, ↓reduceDIte, mul_zero]
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hA.left i j) (hu_nn j)
  have hAu_eq := irreducible_no_strict_subeigenvector hn hA hu_nn hu_ne hsub_u
  have hnot_all : ∃ j : Fin n, j ∉ T := by
    by_contra hall
    push Not at hall
    exact hTprop (Finset.eq_univ_iff_forall.mpr hall)
  rcases hnot_all with ⟨j₀, hj₀⟩
  have huj0 : u j₀ = 0 := by simp only [u, hj₀, ↓reduceDIte]
  have hpow_u : ∀ k : ℕ, (A ^ k) *ᵥ u = ρ ^ k • u := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Matrix.one_mulVec, one_smul]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAu_eq, smul_smul, ← pow_succ]
  rcases irreducible_exists_pow_lt_n hA j₀ (e i₀).val with ⟨k, _, hkpos⟩
  have hpos_j0 : 0 < ((A ^ k) *ᵥ u) j₀ :=
    lt_of_lt_of_le (mul_pos hkpos hu_i0_pos)
      (Finset.single_le_sum (fun r _ => mul_nonneg (mat_pow_nonneg hA.left k j₀ r) (hu_nn r))
        (Finset.mem_univ (e i₀).val))
  rw [hpow_u k, Pi.smul_apply, smul_eq_mul, huj0, mul_zero] at hpos_j0
  exact lt_irrefl 0 hpos_j0

private theorem charpoly_derivative_eq_sum_principal {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.charpoly.derivative = ∑ i : Fin n, matPrincipalCharpoly A (Finset.univ.erase i) := by
  let M : Matrix (Fin n) (Fin n) (Polynomial R) := Matrix.charmatrix A
  have hderiv_M : ∀ a b : Fin n, (M a b).derivative = if a = b then 1 else 0 := fun a b => by
    simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero]
    · simp only [zero_sub, Polynomial.derivative_neg, Polynomial.derivative_C, neg_zero]
  have hchar_det : A.charpoly = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ j : Fin n, M (σ j) j := Matrix.det_apply M
  have hderiv_sum : A.charpoly.derivative =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * (M (σ i) i).derivative := by
    rw [hchar_det, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul Polynomial.derivative]
    congr 1
    rw [Finset.prod_eq_multiset_prod, Polynomial.derivative_prod]
    change (Finset.univ.val.map fun i : Fin n =>
        ((Finset.univ.val.erase i).map fun j => M (σ j) j).prod * (M (σ i) i).derivative).sum =
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * (M (σ i) i).derivative
    rfl
  rw [hderiv_sum]
  have hpush : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ •
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * (M (σ i) i).derivative =
      ∑ i : Fin n, if σ i = i then
        Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i, M (σ j) j else 0 := fun σ => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hderiv_M (σ i) i]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, smul_zero]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S : Finset (Fin n) := Finset.univ.erase i
  let e := S.orderIsoOfFin rfl
  let emb : Equiv.Perm (Fin S.card) → Equiv.Perm (Fin n) := fun τ =>
    Equiv.Perm.ofSubtype ((e.toEquiv.trans (Equiv.subtypeEquivRight (q := fun x : Fin n => x ≠ i)
      fun x => by simp only [S, Finset.mem_erase, Finset.mem_univ, and_true])).permCongr τ)
  have hemb_fix : ∀ τ : Equiv.Perm (Fin S.card), emb τ i = i := fun τ =>
    Equiv.Perm.ofSubtype_apply_of_not_mem _ (by
      simp only [ne_eq, not_true_eq_false, not_false_eq_true])
  have hemb_apply : ∀ (τ : Equiv.Perm (Fin S.card)) (a : Fin S.card),
      emb τ (e a).val = (e (τ a)).val := fun τ a => by
    have hne : (e a).val ≠ i := Finset.ne_of_mem_erase (e a).property
    have hcoe : (⟨(e a).val, hne⟩ : {x : Fin n // x ≠ i}).val = (e a).val := rfl
    dsimp only [emb]
    rw [← hcoe, Equiv.Perm.ofSubtype_apply_coe]
    simp only [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply,
      RelIso.coe_fn_toEquiv, Subtype.coe_eta]
    exact congrArg (fun u => (e (τ u)).val) (e.symm_apply_apply a)
  have hemb_sign : ∀ τ : Equiv.Perm (Fin S.card), Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ :=
    fun τ => by
      simp only [emb, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
  have hemb_inj : Function.Injective emb := by
    intro τ₁ τ₂ h
    ext a
    have h1 := congrFun (congrArg DFunLike.coe h) (e a).val
    rw [hemb_apply, hemb_apply] at h1
    exact congrArg Fin.val (e.injective (Subtype.ext h1))
  have hemb_surj : ∀ σ : Equiv.Perm (Fin n),
      σ i = i → ∃ τ : Equiv.Perm (Fin S.card), emb τ = σ := by
    intro σ hσi
    let p : Equiv.Perm {x : Fin n // x ≠ i} :=
      Equiv.Perm.subtypePerm σ fun x => ⟨fun h h' => h (h' ▸ hσi),
        fun h h' => h (σ.injective (h'.trans hσi.symm))⟩
    let eqv : Fin S.card ≃ {x : Fin n // x ≠ i} :=
      e.toEquiv.trans (Equiv.subtypeEquivRight fun x => by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true])
    refine ⟨eqv.symm.permCongr p, ?_⟩
    apply Equiv.ext
    intro x
    by_cases hxi : x = i
    · subst hxi; rw [hemb_fix, hσi]
    · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩
      have hx_eq : x = (e (e.symm ⟨x, hxS⟩)).val := by simp only [OrderIso.apply_symm_apply]
      have h1 : emb (eqv.symm.permCongr p) x =
          emb (eqv.symm.permCongr p) (e (e.symm ⟨x, hxS⟩)).val := congrArg _ hx_eq
      rw [h1, hemb_apply]
      have h2 : eqv ((eqv.symm.permCongr p) (e.symm ⟨x, hxS⟩)) = p (eqv (e.symm ⟨x, hxS⟩)) := by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      have h3 := congrArg Subtype.val h2
      change (e ((eqv.symm.permCongr p) (e.symm ⟨x, hxS⟩))).val =
        (p (eqv (e.symm ⟨x, hxS⟩))).val at h3
      rw [h3]
      change σ (e (e.symm ⟨x, hxS⟩)).val = σ x
      rw [← hx_eq]
  rw [← Finset.sum_filter]
  rw [matPrincipalCharpoly_eq_orderIso]
  rw [Matrix.charpoly, Matrix.det_apply]
  refine (Finset.sum_nbij emb (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_fix τ⟩)
    (fun τ₁ _ τ₂ _ h => hemb_inj h)
    (fun σ hσ => by
      rcases hemb_surj σ (Finset.mem_filter.mp hσ).right with ⟨τ, rfl⟩
      exact ⟨τ, Finset.mem_univ τ, rfl⟩)
    (fun τ _ => ?_)).symm
  rw [hemb_sign]
  congr 1
  refine Finset.prod_nbij (fun a : Fin S.card => (e a).val)
    (fun a _ => (e a).property)
    (fun a _ b _ h => e.injective (Subtype.ext h))
    (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp only [OrderIso.apply_symm_apply]⟩)
    (fun a _ => ?_)
  rw [hemb_apply]
  simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
  have hiff : τ a = a ↔ (e (τ a)).val = (e a).val :=
    ⟨fun h => by rw [h], fun h => e.injective (Subtype.ext h)⟩
  simp only [hiff]
  rfl

private theorem irreducible_main_core {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    let rho := perronFrobeniusRoot hn A
    A.charpoly.eval rho = 0 ∧
      ((2 ≤ n ∨ 0 < A ⟨0, hn⟩ ⟨0, hn⟩) → 0 < rho) ∧
      (∀ s : R, rho < s → IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
        ∀ i j : Fin n, 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j) ∧
      (∃ v : Fin n → R,
        (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = rho • v) ∧
      0 < A.charpoly.derivative.eval rho ∧
      ¬ ((Polynomial.X - Polynomial.C rho) ^ 2 ∣ A.charpoly) ∧
      ∀ u w : Fin n → R, A *ᵥ u = rho • u → w ≠ 0 → A *ᵥ w = rho • w → ∃ c : R, u = c • w := by
  let ρ := perronFrobeniusRoot hn A
  have hρ_nn : 0 ≤ ρ := perronFrobeniusRoot_nonneg hn hA.left
  -- 1. `A.charpoly.eval ρ = 0`:
  have hchar0 : A.charpoly.eval ρ = 0 := by
    rcases exists_principalMinor_eval_eq_zero_at_rho hn A with ⟨S, hSne, hevS⟩
    have hSuniv : S = Finset.univ := by
      by_contra hprop
      have hpos := irreducible_proper_principalMinor_pos_at_rho hn hA hSne hprop
      linarith
    rw [hSuniv, matPrincipalCharpoly_univ] at hevS
    exact hevS
  -- 2. Strict positivity of `ρ` when `2 ≤ n ∨ 0 < A 0 0`:
  have hρ_pos : (2 ≤ n ∨ 0 < A ⟨0, hn⟩ ⟨0, hn⟩) → 0 < ρ := by
    rintro (hn2 | h00)
    · have hrow_pos : ∀ i : Fin n, 0 < (A *ᵥ (fun _ => 1)) i := by
        intro i
        let j : Fin n := if i = ⟨0, hn⟩ then ⟨1, by omega⟩ else ⟨0, hn⟩
        have hij : i ≠ j := by
          dsimp only [j]
          split_ifs with h
          · rw [h]; intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
          · exact h
        rcases irreducible_exists_pow_lt_n hA i j with ⟨k, _, hkpos⟩
        have hk_ne0 : k ≠ 0 := fun h0 => by
          rw [h0, pow_zero, Matrix.one_apply_ne hij] at hkpos
          exact lt_irrefl 0 hkpos
        rcases (mat_pow_pos_iff_walk hA.left k i j).mp hkpos with ⟨v, hv0, _, hvedge⟩
        have hstep := hvedge ⟨0, Nat.pos_of_ne_zero hk_ne0⟩
        have h0_eq : (⟨0, Nat.pos_of_ne_zero hk_ne0⟩ : Fin k).castSucc = 0 := rfl
        rw [h0_eq, hv0] at hstep
        rw [Matrix.mulVec, dotProduct]
        exact lt_of_lt_of_le (by simpa only [mul_one] using hstep)
          (Finset.single_le_sum (f := fun r : Fin n => A i r * 1)
            (fun r _ => by rw [mul_one]; exact hA.left i r) (Finset.mem_univ _))
      by_contra hle0
      have hρ0 : ρ = 0 := le_antisymm (le_of_not_gt hle0) hρ_nn
      have hmin_pos : ∃ ε : R, 0 < ε ∧ ∀ i : Fin n, ε ≤ (A *ᵥ (fun _ => 1)) i := by
        rcases Finset.exists_min_image Finset.univ (fun i : Fin n => (A *ᵥ (fun _ => 1)) i)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ with ⟨i₀, _, hi₀min⟩
        exact ⟨(A *ᵥ (fun _ => 1)) i₀, hrow_pos i₀, fun i => hi₀min i (Finset.mem_univ i)⟩
      rcases hmin_pos with ⟨ε, hε, hεle⟩
      have hgt : ρ < ε / 2 := by rw [hρ0]; linarith
      rcases resolvent_nonneg_of_gt_rho hn hA.left hgt with ⟨hunit, hinv_nn⟩
      have hneg_vec : ∀ i : Fin n,
          (((ε / 2) • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ (fun _ => 1)) i ≤ 0 := fun i => by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, mul_one]
        linarith [hεle i]
      have h1_le0 : (1 : R) ≤ 0 := by
        have hrec : ((ε / 2) • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ *ᵥ
            (((ε / 2) • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ (fun _ => 1)) = fun _ => 1 := by
          rw [Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
            Matrix.one_mulVec]
        have h0 := congrFun hrec ⟨0, hn⟩
        rw [← h0, Matrix.mulVec, dotProduct]
        exact Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (hinv_nn ⟨0, hn⟩ j) (hneg_vec j)
      linarith
    · exact lt_of_lt_of_le h00 (diag_le_perronFrobeniusRoot hn A ⟨0, hn⟩)
  -- 3. Strictly positive resolvent for `s > ρ`:
  have hres_pos : ∀ s : R, ρ < s → IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
      ∀ i j : Fin n, 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j := by
    intro s hs
    rcases resolvent_nonneg_of_gt_rho hn hA.left hs with ⟨hunit, hinv_nn⟩
    refine ⟨hunit, fun i j => ?_⟩
    let B : Matrix (Fin n) (Fin n) R := (s • 1 - A)⁻¹
    have hs_pos : 0 < s := lt_of_le_of_lt hρ_nn hs
    have hBs : s • B = 1 + A * B := by
      have hmul := Matrix.mul_nonsing_inv (s • (1 : Matrix (Fin n) (Fin n) R) - A)
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      have hsub : (s • (1 : Matrix (Fin n) (Fin n) R) - A) * B = s • B - A * B := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [hsub] at hmul
      exact eq_add_of_sub_eq hmul
    have hstep_le : ∀ k : ℕ, ∀ a b : Fin n, (A ^ k * B) a b ≤ s ^ k * B a b := by
      intro k
      induction k with
      | zero =>
        intro a b
        simp only [pow_zero, one_mul, le_refl]
      | succ k ih =>
        intro a b
        rw [pow_succ', Matrix.mul_assoc]
        have h1 : (A * (A ^ k * B)) a b ≤ (A * (s ^ k • B)) a b := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (ih r b) (hA.left a r)
        have h2 : (A * (s ^ k • B)) a b = s ^ k * (A * B) a b := by
          rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        have h3 : (A * B) a b ≤ s * B a b := by
          have h := congrFun (congrFun hBs a) b
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
          have h1_nn : (0 : R) ≤ (1 : Matrix (Fin n) (Fin n) R) a b := by
            rw [Matrix.one_apply]
            split_ifs
            · exact zero_le_one
            · exact le_rfl
          linarith
        calc (A * (A ^ k * B)) a b
            ≤ s ^ k * (A * B) a b := by rw [← h2]; exact h1
          _ ≤ s ^ k * (s * B a b) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hs_pos.le k)
          _ = s ^ (k + 1) * B a b := by rw [pow_succ']; ring
    have hBjj : 0 < B j j := by
      have h := congrFun (congrFun hBs j) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul] at h
      have hAB_nn : 0 ≤ (A * B) j j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun r _ => mul_nonneg (hA.left j r) (hinv_nn r j)
      have hsB : 0 < s * B j j := by linarith
      exact pos_of_mul_pos_right hsB hs_pos.le
    rcases irreducible_exists_pow_lt_n hA i j with ⟨k, _, hkpos⟩
    have hAB_pos : 0 < (A ^ k * B) i j := by
      rw [Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hkpos hBjj)
        (Finset.single_le_sum (fun r _ => mul_nonneg (mat_pow_nonneg hA.left k i r) (hinv_nn r j))
          (Finset.mem_univ j))
    have hsB_pos : 0 < s ^ k * B i j := lt_of_lt_of_le hAB_pos (hstep_le k i j)
    exact pos_of_mul_pos_right hsB_pos (pow_nonneg hs_pos.le k)
  -- 4. Every `(n - 1) × (n - 1)` principal minor at `ρ` is strictly positive:
  have hminor_pos : ∀ i : Fin n, 0 < (matPrincipalCharpoly A (Finset.univ.erase i)).eval ρ := by
    intro i
    by_cases hn1 : n = 1
    · have hemp : Finset.univ.erase i = ∅ := by
        ext j
        have hij : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
        simp only [Finset.mem_erase, hij, ne_eq, not_true_eq_false, false_and, Finset.notMem_empty]
      rw [hemp, eval_matPrincipalCharpoly]
      have h0 : (∅ : Finset (Fin n)).card = 0 := Finset.card_empty
      let e0 : Fin (∅ : Finset (Fin n)).card ≃ Fin 0 := finCongr h0
      rw [← Matrix.det_submatrix_equiv_self e0.symm, Matrix.det_fin_zero]
      exact zero_lt_one
    · have hne : (Finset.univ.erase i).Nonempty := by
        have hc : (Finset.univ.erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        exact Finset.card_pos.mp (by omega)
      have hprop : Finset.univ.erase i ≠ Finset.univ := fun h => by
        have hmem : i ∈ Finset.univ.erase i := by rw [h]; exact Finset.mem_univ i
        exact Finset.notMem_erase i Finset.univ hmem
      exact irreducible_proper_principalMinor_pos_at_rho hn hA hne hprop
  -- 5. Positive derivative and simple root:
  have hderiv_pos : 0 < A.charpoly.derivative.eval ρ := by
    rw [charpoly_derivative_eq_sum_principal]
    have hev : (∑ i : Fin n, matPrincipalCharpoly A (Finset.univ.erase i)).eval ρ =
        ∑ i : Fin n, (matPrincipalCharpoly A (Finset.univ.erase i)).eval ρ := by
      change Polynomial.evalRingHom ρ _ = _
      rw [map_sum]
      rfl
    rw [hev]
    exact Finset.sum_pos (fun i _ => hminor_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnot_sq : ¬ ((Polynomial.X - Polynomial.C ρ) ^ 2 ∣ A.charpoly) := by
    rintro ⟨q, hq⟩
    have hderiv0 : A.charpoly.derivative.eval ρ = 0 := by
      rw [hq, sq, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero]
    linarith
  -- 6. Strictly positive normalized eigenvector `v`:
  let M : Matrix (Fin n) (Fin n) R := ρ • 1 - A
  have hM_det0 : M.det = 0 := by
    have h1 := Matrix.eval_charpoly A ρ
    have hsc : Matrix.scalar (Fin n) ρ = ρ • (1 : Matrix (Fin n) (Fin n) R) := by
      ext a b; simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hsc] at h1
    rw [← h1, hchar0]
  have hadj_nn := adjugate_nonneg_at_rho hn hA.left
  let i₀ : Fin n := ⟨0, hn⟩
  have hadj00_pos : 0 < (Matrix.adjugate M) i₀ i₀ := by
    rw [adjugate_diag_zero_eq_erase hn A ρ]
    exact hminor_pos i₀
  let u : Fin n → R := fun i => (Matrix.adjugate M) i i₀
  have hu_eig : A *ᵥ u = ρ • u := by
    have hmul : M *ᵥ u = 0 := by
      funext i
      have h := congrFun (congrFun (Matrix.mul_adjugate M) i) i₀
      rw [hM_det0, zero_smul, Matrix.zero_apply] at h
      exact h
    have hsub : M *ᵥ u = ρ • u - A *ᵥ u := by
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsub] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hu_pos : ∀ i : Fin n, 0 < u i := by
    intro i
    have hpow_u : ∀ k : ℕ, (A ^ k) *ᵥ u = ρ ^ k • u := by
      intro k
      induction k with
      | zero => simp only [pow_zero, Matrix.one_mulVec, one_smul]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu_eig, smul_smul,
          ← pow_succ]
    let P : Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, A ^ k
    have hPu_pos : 0 < (P *ᵥ u) i := by
      rw [Matrix.mulVec, dotProduct]
      exact lt_of_lt_of_le (mul_pos (irreducible_sum_pows_pos hA i i₀) hadj00_pos)
        (Finset.single_le_sum
          (fun r _ => mul_nonneg (irreducible_sum_pows_pos hA i r).le (hadj_nn r i₀))
          (Finset.mem_univ i₀))
    have hPu_eq : (P *ᵥ u) i = (∑ k ∈ Finset.range n, ρ ^ k) * u i := by
      have hvec : P *ᵥ u = (∑ k ∈ Finset.range n, ρ ^ k) • u := by
        simp only [P, Matrix.sum_mulVec, hpow_u, Finset.sum_smul]
      exact congrFun hvec i
    have hsum_ρ_pos : 0 < ∑ k ∈ Finset.range n, ρ ^ k :=
      lt_of_lt_of_le (by rw [pow_zero]; exact zero_lt_one)
        (Finset.single_le_sum (fun k _ => pow_nonneg hρ_nn k) (Finset.mem_range.mpr hn))
    rw [hPu_eq] at hPu_pos
    exact pos_of_mul_pos_right hPu_pos hsum_ρ_pos.le
  have hsum_u_pos : 0 < ∑ i : Fin n, u i :=
    Finset.sum_pos (fun i _ => hu_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  let v : Fin n → R := (∑ i : Fin n, u i)⁻¹ • u
  have hv_pos : ∀ i : Fin n, 0 < v i := fun i => mul_pos (inv_pos.mpr hsum_u_pos) (hu_pos i)
  have hv_sum : ∑ i : Fin n, v i = 1 := by
    simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_u_pos.ne']
  have hv_eig : A *ᵥ v = ρ • v := by
    dsimp only [v]
    rw [Matrix.mulVec_smul, hu_eig, smul_comm]
  -- 7. Geometric simplicity (1-dimensional eigenspace):
  have hgeom : ∀ u' w' : Fin n → R,
      A *ᵥ u' = ρ • u' → w' ≠ 0 → A *ᵥ w' = ρ • w' → ∃ c : R, u' = c • w' := by
    have hspan_v : ∀ z : Fin n → R, A *ᵥ z = ρ • z → z = (z i₀ / v i₀) • v := by
      intro z hz
      let d : Fin n → R := z - (z i₀ / v i₀) • v
      have hd0 : d i₀ = 0 := by
        simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ (hv_pos i₀).ne', sub_self]
      have hMd : M *ᵥ d = 0 := by
        simp only [M, d, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_smul, hz, hv_eig]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
      have hd_zero : d = 0 := by
        let S := Finset.univ.erase i₀
        let e := S.orderIsoOfFin rfl
        let MS : Matrix (Fin S.card) (Fin S.card) R :=
          M.submatrix (fun a => (e a).val) (fun b => (e b).val)
        let dS : Fin S.card → R := fun a => d (e a).val
        have hMSdS : MS *ᵥ dS = 0 := by
          funext a
          have hrow := congrFun hMd (e a).val
          have hsplit := Finset.add_sum_erase Finset.univ (fun j => M (e a).val j * d j)
            (Finset.mem_univ i₀)
          rw [hd0, mul_zero, zero_add] at hsplit
          have hsum_eq : (MS *ᵥ dS) a = ∑ j ∈ S, M (e a).val j * d j :=
            Finset.sum_nbij (fun b => (e b).val) (fun b _ => (e b).property)
              (fun b₁ _ b₂ _ h => e.injective (Subtype.ext h))
              (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by
                simp only [OrderIso.apply_symm_apply]⟩)
              (fun _ _ => rfl)
          rw [hsum_eq, hsplit]
          exact hrow
        have hMS_det : MS.det ≠ 0 := by
          have hpos := hminor_pos i₀
          rw [eval_matPrincipalCharpoly] at hpos
          exact hpos.ne'
        have hdS0 : dS = 0 := by
          by_contra hne
          exact hMS_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨dS, hne, hMSdS⟩)
        funext i
        by_cases hi : i = i₀
        · rw [hi, hd0]; rfl
        · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have h1 := congrFun hdS0 (e.symm ⟨i, hiS⟩)
          simpa only [dS, OrderIso.apply_symm_apply, Pi.zero_apply] using h1
      exact sub_eq_zero.mp hd_zero
    intro u' w' hu' hw'ne hw'
    have hu'eq := hspan_v u' hu'
    have hw'eq := hspan_v w' hw'
    have hw'0 : w' i₀ ≠ 0 := fun h0 => hw'ne (by rw [hw'eq, h0, zero_div, zero_smul])
    refine ⟨u' i₀ / w' i₀, ?_⟩
    have hcoef : u' i₀ / v i₀ = (u' i₀ / w' i₀) * (w' i₀ / v i₀) := by
      field_simp [hw'0, (hv_pos i₀).ne']
    calc u' = (u' i₀ / v i₀) • v := hu'eq
      _ = ((u' i₀ / w' i₀) * (w' i₀ / v i₀)) • v := by rw [hcoef]
      _ = (u' i₀ / w' i₀) • ((w' i₀ / v i₀) • v) := (smul_smul _ _ _).symm
      _ = (u' i₀ / w' i₀) • w' := by rw [← hw'eq]
  exact ⟨hchar0, hρ_pos, hres_pos, ⟨v, hv_pos, hv_sum, hv_eig⟩, hderiv_pos, hnot_sq, hgeom⟩

private theorem irreducible_transpose {R : Type u} [CommSemiring R] [PartialOrder R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    IsIrreducibleNonnegMat Aᵀ :=
  ⟨fun i j => hA.left j i, fun i j => by
    rcases hA.right j i with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
    exact hk⟩

private theorem perronFrobeniusRoot_transpose {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    perronFrobeniusRoot hn Aᵀ = perronFrobeniusRoot hn A := by
  have hpoly : ∀ S : Finset (Fin n), matPrincipalCharpoly Aᵀ S = matPrincipalCharpoly A S := by
    intro S
    simp only [matPrincipalCharpoly_eq_orderIso]
    have hsub : Aᵀ.submatrix (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
        (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val) =
        (A.submatrix (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)
          (fun j : Fin S.card => (S.orderIsoOfFin rfl j).val))ᵀ := rfl
    rw [hsub, Matrix.charpoly_transpose]
  have hfin : principalMinorRootFinset Aᵀ = principalMinorRootFinset A := by
    unfold principalMinorRootFinset
    exact Finset.biUnion_congr rfl fun S _ => by
      change (matPrincipalCharpoly Aᵀ S).roots.toFinset = (matPrincipalCharpoly A S).roots.toFinset
      rw [hpoly S]
  unfold perronFrobeniusRoot
  simp only [hfin]

private theorem perron_frobenius_irreducible_main {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    let rho := perronFrobeniusRoot hn A
    A.charpoly.eval rho = 0 ∧
      ((2 ≤ n ∨ 0 < A ⟨0, hn⟩ ⟨0, hn⟩) → 0 < rho) ∧
      (∀ s : R, rho < s → IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
        ∀ i j : Fin n, 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j) ∧
      (∃! v : Fin n → R,
        (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = rho • v) ∧
      (∀ (u : Fin n → R) (mu : R),
        (∀ i : Fin n, 0 ≤ u i) → u ≠ 0 → A *ᵥ u = mu • u → mu = rho) ∧
      0 < A.charpoly.derivative.eval rho ∧
      ¬ ((Polynomial.X - Polynomial.C rho) ^ 2 ∣ A.charpoly) ∧
      ∀ u w : Fin n → R, A *ᵥ u = rho • u → w ≠ 0 → A *ᵥ w = rho • w → ∃ c : R, u = c • w := by
  have ⟨hchar0, hρ_pos, hres_pos, ⟨v, hv_pos, hv_sum, hv_eig⟩, hderiv_pos, hnot_sq, hgeom⟩ :=
    irreducible_main_core hn hA
  have hAt_core := irreducible_main_core hn (irreducible_transpose hA)
  rcases hAt_core.right.right.right.left with ⟨w, hw_pos, _, hw_eig⟩
  rw [perronFrobeniusRoot_transpose hn A] at hw_eig
  have hv_ne : v ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨0, hn⟩
    rw [Pi.zero_apply] at h
    linarith [hv_pos ⟨0, hn⟩]
  have huniq_v : ∃! v' : Fin n → R,
      (∀ i : Fin n, 0 < v' i) ∧ (∑ i : Fin n, v' i = 1) ∧
        A *ᵥ v' = perronFrobeniusRoot hn A • v' := by
    refine ⟨v, ⟨hv_pos, hv_sum, hv_eig⟩, fun v' ⟨_, hv'sum, hv'eig⟩ => ?_⟩
    rcases hgeom v' v hv'eig hv_ne hv_eig with ⟨c, rfl⟩
    have hc : c = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum, mul_one] at hv'sum
      exact hv'sum
    rw [hc, one_smul]
  have huniq_mu : ∀ (u : Fin n → R) (mu : R),
      (∀ i : Fin n, 0 ≤ u i) → u ≠ 0 → A *ᵥ u = mu • u → mu = perronFrobeniusRoot hn A := by
    intro u mu hunn hune hueig
    have hdot_pos : 0 < dotProduct w u := by
      have hex : ∃ j : Fin n, 0 < u j := by
        by_contra hnone
        push Not at hnone
        exact hune (funext fun j => le_antisymm (hnone j) (hunn j))
      rcases hex with ⟨j, hj⟩
      exact lt_of_lt_of_le (mul_pos (hw_pos j) hj)
        (Finset.single_le_sum (fun r _ => mul_nonneg (hw_pos r).le (hunn r)) (Finset.mem_univ j))
    have hdot_eq : dotProduct w (A *ᵥ u) = dotProduct (Aᵀ *ᵥ w) u := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 : mu * dotProduct w u = perronFrobeniusRoot hn A * dotProduct w u := by
      have hL : dotProduct w (A *ᵥ u) = mu * dotProduct w u := by
        rw [hueig, dotProduct_smul, smul_eq_mul]
      have hR : dotProduct (Aᵀ *ᵥ w) u = perronFrobeniusRoot hn A * dotProduct w u := by
        rw [hw_eig, smul_dotProduct, smul_eq_mul]
      rw [← hL, ← hR, hdot_eq]
    exact mul_right_cancel₀ hdot_pos.ne' h1
  exact ⟨hchar0, hρ_pos, hres_pos, huniq_v, huniq_mu, hderiv_pos, hnot_sq, hgeom⟩

/-- **Perron–Frobenius (1907/1912) Irreducible Root & Positive Resolvent:**
`ρ := perronFrobeniusRoot hn A` is an eigenvalue of `A`, strictly positive whenever
`2 ≤ n ∨ 0 < A 0 0`, and `(s • 1 - A)⁻¹` exists and is entrywise strictly positive for `s > ρ`. -/
theorem perron_frobenius_irreducible_root_and_resolvent {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    let rho := perronFrobeniusRoot hn A
    A.charpoly.eval rho = 0 ∧
      ((2 ≤ n ∨ 0 < A ⟨0, hn⟩ ⟨0, hn⟩) → 0 < rho) ∧
      ∀ s : R, rho < s → IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
        ∀ i j : Fin n, 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j :=
  let h := perron_frobenius_irreducible_main hn hA
  ⟨h.left, h.right.left, h.right.right.left⟩

/-- **Perron–Frobenius (1907/1912) Unique Normalized Positive Eigenvector (`∃!`):** every
irreducible nonnegative matrix over a real-closed ordered field has a unique strictly positive
right eigenvector `v` normalized by `∑ i, v i = 1` for `perronFrobeniusRoot hn A`. -/
theorem perron_frobenius_irreducible_eigenvector_existsUnique {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    ∃! v : Fin n → R,
      (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = perronFrobeniusRoot hn A • v :=
  (perron_frobenius_irreducible_main hn hA).right.right.right.left

/-- **Perron–Frobenius (1907/1912) Uniqueness of Nonnegative Eigenvalue:** for an irreducible
nonnegative matrix `A`, `perronFrobeniusRoot hn A` is the only eigenvalue admitting a nonzero
nonnegative eigenvector. -/
theorem perron_frobenius_irreducible_nonneg_eigenvalue_eq {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A)
    {u : Fin n → R} {mu : R} (hu : ∀ i : Fin n, 0 ≤ u i) (hune : u ≠ 0) (heig : A *ᵥ u = mu • u) :
    mu = perronFrobeniusRoot hn A :=
  (perron_frobenius_irreducible_main hn hA).right.right.right.right.left u mu hu hune heig

/-- **Perron–Frobenius (1907/1912) Algebraic & Geometric Simplicity:** `perronFrobeniusRoot hn A`
is a simple root of `A.charpoly` with `0 < A.charpoly.derivative.eval ρ`,
`¬ ((X - C ρ) ^ 2 ∣ A.charpoly)`, and `1`-dimensional eigenspace. -/
theorem perron_frobenius_irreducible_simple {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    let rho := perronFrobeniusRoot hn A
    0 < A.charpoly.derivative.eval rho ∧
      ¬ ((Polynomial.X - Polynomial.C rho) ^ 2 ∣ A.charpoly) ∧
      ∀ u w : Fin n → R, A *ᵥ u = rho • u → w ≠ 0 → A *ᵥ w = rho • w → ∃ c : R, u = c • w :=
  let h := perron_frobenius_irreducible_main hn hA
  ⟨h.right.right.right.right.right.left,
    h.right.right.right.right.right.right.left,
    h.right.right.right.right.right.right.right⟩

private theorem perron_frobenius_collatz_wielandt_and_dominance {R : Type u} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A) :
    let rho := perronFrobeniusRoot hn A
    (∀ x : Fin n → R, (∀ i : Fin n, 0 < x i) →
      let ratios := (Finset.univ : Finset (Fin n)).image fun i => (A *ᵥ x) i / x i
      let hne : ratios.Nonempty := ⟨(A *ᵥ x) ⟨0, hn⟩ / x ⟨0, hn⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      ratios.min' hne ≤ rho ∧ rho ≤ ratios.max' hne ∧
        (ratios.min' hne = rho ↔ A *ᵥ x = rho • x) ∧
        (ratios.max' hne = rho ↔ A *ᵥ x = rho • x)) ∧
    (∀ mu : QuadraticAlgebra R (-1) 0,
      (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0 →
      QuadraticAlgebra.norm mu ≤ rho ^ 2) ∧
    ((∀ i j : Fin n, 0 < A i j) →
      ∀ mu : QuadraticAlgebra R (-1) 0,
        (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0 →
        mu ≠ algebraMap R (QuadraticAlgebra R (-1) 0) rho →
        QuadraticAlgebra.norm mu < rho ^ 2) := by
  let ρ := perronFrobeniusRoot hn A
  have hmain := perron_frobenius_irreducible_main hn hA
  rcases hmain.right.right.right.left with ⟨v, ⟨hv_pos, _, hv_eig⟩, _⟩
  have hAt_main := perron_frobenius_irreducible_main hn (irreducible_transpose hA)
  rcases hAt_main.right.right.right.left with ⟨w, ⟨hw_pos, _, hw_eig⟩, _⟩
  rw [perronFrobeniusRoot_transpose hn A] at hw_eig
  have hdot_A : ∀ x : Fin n → R, dotProduct w (A *ᵥ x) = ρ * dotProduct w x := fun x => by
    have h1 : dotProduct w (A *ᵥ x) = dotProduct (Aᵀ *ᵥ w) x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hw_eig, smul_dotProduct, smul_eq_mul]
  -- 1. Collatz–Wielandt:
  have hcw : ∀ x : Fin n → R, (∀ i : Fin n, 0 < x i) →
      let ratios := (Finset.univ : Finset (Fin n)).image fun i => (A *ᵥ x) i / x i
      let hne : ratios.Nonempty := ⟨(A *ᵥ x) ⟨0, hn⟩ / x ⟨0, hn⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      ratios.min' hne ≤ ρ ∧ ρ ≤ ratios.max' hne ∧
        (ratios.min' hne = ρ ↔ A *ᵥ x = ρ • x) ∧
        (ratios.max' hne = ρ ↔ A *ᵥ x = ρ • x) := by
    intro x hx
    dsimp only
    let ratios := (Finset.univ : Finset (Fin n)).image fun i => (A *ᵥ x) i / x i
    let hne : ratios.Nonempty := ⟨(A *ᵥ x) ⟨0, hn⟩ / x ⟨0, hn⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let rmin := ratios.min' hne
    let rmax := ratios.max' hne
    have hwx_pos : 0 < dotProduct w x :=
      Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hmin_le : ∀ i : Fin n, rmin * x i ≤ (A *ᵥ x) i := fun i =>
      (le_div_iff₀ (hx i)).mp
        (Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hmax_ge : ∀ i : Fin n, (A *ᵥ x) i ≤ rmax * x i := fun i =>
      (div_le_iff₀ (hx i)).mp
        (Finset.le_max' ratios _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hrmin_le : rmin ≤ ρ := by
      have hsum : rmin * dotProduct w x ≤ ρ * dotProduct w x := by
        rw [← hdot_A x, dotProduct, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hmin_le i) (hw_pos i).le
      exact le_of_mul_le_mul_right hsum hwx_pos
    have hρ_le : ρ ≤ rmax := by
      have hsum : ρ * dotProduct w x ≤ rmax * dotProduct w x := by
        rw [← hdot_A x, dotProduct, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hmax_ge i) (hw_pos i).le
      exact le_of_mul_le_mul_right hsum hwx_pos
    refine ⟨hrmin_le, hρ_le, ⟨fun heq => ?_, fun heig => ?_⟩, ⟨fun heq => ?_, fun heig => ?_⟩⟩
    · have hsum0 : ∑ i : Fin n, w i * ((A *ᵥ x) i - ρ * x i) = 0 := by
        have hexp : ∑ i : Fin n, w i * ((A *ᵥ x) i - ρ * x i) =
            dotProduct w (A *ᵥ x) - ρ * dotProduct w x := by
          simp only [mul_sub, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, hdot_A x, sub_self]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw_pos i).le (sub_nonneg.mpr (heq ▸ hmin_le i))).mp hsum0
      funext i
      have hi0 := (mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left (hw_pos i).ne'
      exact sub_eq_zero.mp hi0
    · apply le_antisymm hrmin_le
      refine Finset.le_min' ratios hne ρ fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ ρ (hx i).ne']
    · have hsum0 : ∑ i : Fin n, w i * (ρ * x i - (A *ᵥ x) i) = 0 := by
        have hexp : ∑ i : Fin n, w i * (ρ * x i - (A *ᵥ x) i) =
            ρ * dotProduct w x - dotProduct w (A *ᵥ x) := by
          simp only [mul_sub, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, hdot_A x, sub_self]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw_pos i).le (sub_nonneg.mpr (heq ▸ hmax_ge i))).mp hsum0
      funext i
      have hi0 := (mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left (hw_pos i).ne'
      exact (sub_eq_zero.mp hi0).symm
    · apply le_antisymm _ hρ_le
      refine Finset.max'_le ratios hne ρ fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ ρ (hx i).ne']
  -- 2 & 3. Spectral dominance and strict positivity gap via `v`-conjugation `P`:
  let P : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (v i)⁻¹ * A i j * v j
  have hP_nn : ∀ i j : Fin n, 0 ≤ P i j := fun i j =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv_pos i).le) (hA.left i j)) (hv_pos j).le
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = ρ := fun i => by
    have hsum : ∑ j : Fin n, P i j = (v i)⁻¹ * (A *ᵥ v) i := by
      simp only [P, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hv_eig, Pi.smul_apply, smul_eq_mul, mul_comm ρ, ← mul_assoc,
      inv_mul_cancel₀ (hv_pos i).ne', one_mul]
  have hP_charpoly : P.charpoly = A.charpoly := by
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal v
    let Dinv : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i => (v i)⁻¹
    have hDD : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hv_pos i).ne']
    have hDD' : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hv_pos i).ne']
    have hP_conj : P = Dinv * A * D := by
      ext i j
      simp only [P, D, Dinv, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hP_conj, Matrix.charpoly_mul_comm (Dinv * A) D, ← Matrix.mul_assoc, hDD', Matrix.one_mul]
  have hdom_core : ∀ mu : QuadraticAlgebra R (-1) 0,
      (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0 →
      QuadraticAlgebra.norm mu ≤ ρ ^ 2 ∧
        ((∀ i j : Fin n, 0 < A i j) → mu ≠ algebraMap R (QuadraticAlgebra R (-1) 0) ρ →
          QuadraticAlgebra.norm mu < ρ ^ 2) := by
    intro mu hmu
    rw [← hP_charpoly] at hmu
    have hchar_map : (P.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu =
        (mu • (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra R (-1) 0)) -
          P.map (algebraMap R (QuadraticAlgebra R (-1) 0))).det := by
      have hsc : Matrix.scalar (Fin n) mu =
          mu • (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra R (-1) 0)) :=
        Matrix.ext fun i j => by
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [← Matrix.charpoly_map P (algebraMap R (QuadraticAlgebra R (-1) 0)),
        Matrix.eval_charpoly, hsc]
    rw [hchar_map] at hmu
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hmu with ⟨y, hyne, hPy⟩
    rcases Finset.exists_max_image Finset.univ (fun i : Fin n => QuadraticAlgebra.norm (y i))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ with ⟨i₀, _, hi₀max⟩
    have hyi₀_ne : y i₀ ≠ 0 := by
      intro h0
      apply hyne
      funext i
      have hle : QuadraticAlgebra.norm (y i) ≤ 0 := by
        have h := hi₀max i (Finset.mem_univ i)
        rw [h0, QuadraticAlgebra.norm_zero] at h
        exact h
      exact QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp
        (le_antisymm hle (quadraticNegOne_norm_nonneg (y i)))
    have hnorm_pos : 0 < QuadraticAlgebra.norm (y i₀) :=
      lt_of_le_of_ne (quadraticNegOne_norm_nonneg (y i₀))
        (Ne.symm (mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hyi₀_ne))
    let u : Fin n → QuadraticAlgebra R (-1) 0 := fun j => y j * (y i₀)⁻¹
    have hui₀ : u i₀ = 1 := mul_inv_cancel₀ hyi₀_ne
    have hu_le1 : ∀ j : Fin n, QuadraticAlgebra.norm (u j) ≤ 1 := fun j => by
      dsimp only [u]
      rw [map_mul]
      have hinv : QuadraticAlgebra.norm (y i₀)⁻¹ = (QuadraticAlgebra.norm (y i₀))⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hyi₀_ne, map_one])
      rw [hinv, ← div_eq_mul_inv, div_le_one hnorm_pos]
      exact hi₀max j (Finset.mem_univ j)
    have hmu_eq : mu = ∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j := by
      have hrow := congrFun hPy i₀
      have h1 : mu * y i₀ = ∑ j : Fin n,
          algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * y j := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
        exact sub_eq_zero.mp hrow
      calc mu = (mu * y i₀) * (y i₀)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hyi₀_ne, mul_one]
        _ = (∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * y j) * (y i₀)⁻¹ := by
          rw [h1]
        _ = ∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    have hnorm_le : QuadraticAlgebra.norm mu ≤ ρ ^ 2 := by
      rw [hmu_eq, ← hP_row i₀]
      refine quadraticNegOne_norm_sum_le_finset Finset.univ _ (fun j => P i₀ j)
        (fun j _ => hP_nn i₀ j) (fun j _ => ?_)
      rw [map_mul, quadraticNegOne_norm_algebraMap]
      calc P i₀ j ^ 2 * QuadraticAlgebra.norm (u j)
          ≤ P i₀ j ^ 2 * 1 := mul_le_mul_of_nonneg_left (hu_le1 j) (sq_nonneg _)
        _ = P i₀ j ^ 2 := mul_one _
    refine ⟨hnorm_le, fun hApos hmu_ne => lt_of_le_of_ne hnorm_le fun hnorm_eq => hmu_ne ?_⟩
    have hP_pos : ∀ j : Fin n, 0 < P i₀ j := fun j =>
      mul_pos (mul_pos (inv_pos.mpr (hv_pos i₀)) (hApos i₀ j)) (hv_pos j)
    -- Equality in Cauchy–Schwarz forces every `u j = 1`:
    have hsum_diff0 : ∑ j : Fin n, ∑ k : Fin n,
        (P i₀ j * P i₀ k -
          ((algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).re *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).re +
          (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).im *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).im)) = 0 := by
      have h1 : ρ ^ 2 = ∑ j : Fin n, ∑ k : Fin n, P i₀ j * P i₀ k := by
        rw [← hP_row i₀, sq, Finset.sum_mul_sum]
      have h2 : QuadraticAlgebra.norm mu = ∑ j : Fin n, ∑ k : Fin n,
          ((algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).re *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).re +
          (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).im *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).im) := by
        rw [hmu_eq, quadraticNegOne_norm_eq, quadraticNegOne_sum_re, quadraticNegOne_sum_im,
          sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_add_distrib).symm
      have h3 : ρ ^ 2 - QuadraticAlgebra.norm mu = 0 := by rw [hnorm_eq, sub_self]
      rw [h1, h2, ← Finset.sum_sub_distrib] at h3
      have h4 : ∑ j : Fin n, ((∑ k : Fin n, P i₀ j * P i₀ k) -
          ∑ k : Fin n, ((algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).re *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).re +
          (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).im *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).im)) =
          ∑ j : Fin n, ∑ k : Fin n,
            (P i₀ j * P i₀ k -
              ((algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).re *
                (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).re +
              (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).im *
                (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).im)) :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_sub_distrib]
      rw [← h4]
      exact h3
    have hterm_nn : ∀ j k : Fin n,
        0 ≤ P i₀ j * P i₀ k -
          ((algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).re *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).re +
          (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j).im *
            (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k).im) := fun j k => by
      have hdot := quadraticNegOne_pair_dot_le
        (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j)
        (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k)
        (hP_nn i₀ j) (hP_nn i₀ k)
        (by
          rw [map_mul, quadraticNegOne_norm_algebraMap]
          calc P i₀ j ^ 2 * QuadraticAlgebra.norm (u j) ≤ P i₀ j ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (hu_le1 j) (sq_nonneg _)
            _ = P i₀ j ^ 2 := mul_one _)
        (by
          rw [map_mul, quadraticNegOne_norm_algebraMap]
          calc P i₀ k ^ 2 * QuadraticAlgebra.norm (u k) ≤ P i₀ k ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (hu_le1 k) (sq_nonneg _)
            _ = P i₀ k ^ 2 := mul_one _)
      linarith
    have hall0_j := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => hterm_nn j k).mp hsum_diff0
    have hu_one : ∀ j : Fin n, u j = 1 := by
      intro j
      have h0_jk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm_nn j k).mp
        (hall0_j j (Finset.mem_univ j)) i₀ (Finset.mem_univ i₀)
      have hre_mul : ∀ (r : R) (z : QuadraticAlgebra R (-1) 0),
          (algebraMap R (QuadraticAlgebra R (-1) 0) r * z).re = r * z.re := fun r z => by
        simp only [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_C, QuadraticAlgebra.im_C]
        ring
      have him_mul : ∀ (r : R) (z : QuadraticAlgebra R (-1) 0),
          (algebraMap R (QuadraticAlgebra R (-1) 0) r * z).im = r * z.im := fun r z => by
        simp only [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_C, QuadraticAlgebra.im_C]
        ring
      rw [hre_mul, hre_mul, him_mul, him_mul, hui₀, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one] at h0_jk
      have hfac : P i₀ j * P i₀ i₀ * (1 - (u j).re) = 0 := by linarith
      have hre1 : (u j).re = 1 := by
        have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_pos (hP_pos j) (hP_pos i₀)).ne'
        linarith
      have hle1 := hu_le1 j
      rw [quadraticNegOne_norm_eq, hre1] at hle1
      have him0 : (u j).im = 0 := by nlinarith [sq_nonneg (u j).im]
      ext
      · rw [hre1, QuadraticAlgebra.re_one]
      · rw [him0, QuadraticAlgebra.im_one]
    rw [hmu_eq]
    simp_rw [hu_one, mul_one]
    rw [← map_sum, hP_row i₀]
  exact ⟨hcw, fun mu hmu => (hdom_core mu hmu).left,
    fun hApos mu hmu hne => (hdom_core mu hmu).right hApos hne⟩

/-- **Collatz–Wielandt Min–Max Bounds (1942/1950):** for every irreducible nonnegative matrix `A`
(`1 ≤ n`) over a real-closed ordered field `R` and every strictly positive vector `x : Fin n → R`,
`min_i (A x)_i / x_i ≤ ρ(A) ≤ max_i (A x)_i / x_i`, with either equality iff `A *ᵥ x = ρ(A) • x`. -/
theorem perron_frobenius_collatz_wielandt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A)
    {x : Fin n → R} (hx : ∀ i : Fin n, 0 < x i) :
    let rho := perronFrobeniusRoot hn A
    let ratios := (Finset.univ : Finset (Fin n)).image fun i => (A *ᵥ x) i / x i
    let hne : ratios.Nonempty := ⟨(A *ᵥ x) ⟨0, hn⟩ / x ⟨0, hn⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    ratios.min' hne ≤ rho ∧ rho ≤ ratios.max' hne ∧
      (ratios.min' hne = rho ↔ A *ᵥ x = rho • x) ∧
      (ratios.max' hne = rho ↔ A *ᵥ x = rho • x) :=
  (perron_frobenius_collatz_wielandt_and_dominance hn hA).left x hx

/-- **Perron–Frobenius Spectral Dominance:** every complexified eigenvalue
`mu : QuadraticAlgebra R (-1) 0` of an irreducible nonnegative matrix `A` satisfies
`QuadraticAlgebra.norm mu ≤ perronFrobeniusRoot hn A ^ 2`. -/
theorem perron_frobenius_spectral_dominance {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A)
    {mu : QuadraticAlgebra R (-1) 0}
    (hmu : (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0) :
    QuadraticAlgebra.norm mu ≤ perronFrobeniusRoot hn A ^ 2 :=
  (perron_frobenius_collatz_wielandt_and_dominance hn hA).right.left mu hmu

/-- **Perron's (1907) Strict Spectral Gap:** for an entrywise strictly positive matrix `A`
(`1 ≤ n`) over a real-closed ordered field `R`, every complexified eigenvalue `mu ≠ ρ(A)` satisfies
`QuadraticAlgebra.norm mu < perronFrobeniusRoot hn A ^ 2`. -/
theorem perron_frobenius_pos_spectral_gap {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hApos : ∀ i j : Fin n, 0 < A i j)
    {mu : QuadraticAlgebra R (-1) 0}
    (hmu : (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0)
    (hne : mu ≠ algebraMap R (QuadraticAlgebra R (-1) 0) (perronFrobeniusRoot hn A)) :
    QuadraticAlgebra.norm mu < perronFrobeniusRoot hn A ^ 2 :=
  (perron_frobenius_collatz_wielandt_and_dominance hn
    ⟨fun i j => (hApos i j).le, fun i j => ⟨1, by rw [pow_one]; exact hApos i j⟩⟩).right.right
    hApos mu hmu hne

/-- **Frobenius Strict Irreducible Monotonicity (1912):** if `A` is irreducible nonnegative
(`1 ≤ n`) and `0 ≤ B ≤ A` with `B ≠ A` (`B` possibly reducible), then
`perronFrobeniusRoot hn B < perronFrobeniusRoot hn A`. -/
theorem perron_frobenius_strict_mono {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsIrreducibleNonnegMat A)
    (hB0 : ∀ i j : Fin n, 0 ≤ B i j) (hBA : ∀ i j : Fin n, B i j ≤ A i j) (hne : B ≠ A) :
    perronFrobeniusRoot hn B < perronFrobeniusRoot hn A := by
  let ρA := perronFrobeniusRoot hn A
  let ρB := perronFrobeniusRoot hn B
  have hmain := perron_frobenius_irreducible_main hn hA
  rcases hmain.right.right.right.left with ⟨v, ⟨hv_pos, _, hv_eig⟩, _⟩
  have hBv_le : ∀ i : Fin n, (B *ᵥ v) i ≤ ρA * v i := fun i => by
    have h1 : (B *ᵥ v) i ≤ (A *ᵥ v) i := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hv_pos j).le
    rwa [hv_eig, Pi.smul_apply, smul_eq_mul] at h1
  have hρB_le : ρB ≤ ρA := by
    by_contra hgt
    push Not at hgt
    rcases exists_principalMinor_eval_eq_zero_at_rho hn B with ⟨S, _, hevS⟩
    have hfp := (fiedler_ptak_mMatrix_tfae hB0 ρB)
    have hstrict_v : ∀ i : Fin n, (B *ᵥ v) i < ρB * v i := fun i => by
      have h1 : ρA * v i < ρB * v i := mul_lt_mul_of_pos_right hgt (hv_pos i)
      linarith [hBv_le i]
    have hpos := hfp.right.right (hfp.right.left.mp ⟨v, hv_pos, hstrict_v⟩) S
    rw [eval_matPrincipalCharpoly] at hevS
    linarith
  refine lt_of_le_of_ne hρB_le fun hρ_eq => ?_
  -- If `ρB = ρA`, pick minimal nonempty `S` with `(matPrincipalCharpoly B S).eval ρA = 0`:
  rcases exists_principalMinor_eval_eq_zero_at_rho hn B with ⟨S₀, hS₀ne, hS₀0_B⟩
  have hS₀0 : (matPrincipalCharpoly B S₀).eval ρA = 0 := by
    rwa [hρ_eq] at hS₀0_B
  let ZeroS : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T => T.Nonempty ∧ (matPrincipalCharpoly B T).eval ρA = 0
  have hZeroS_ne : ZeroS.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀ne, hS₀0⟩⟩
  rcases Finset.exists_min_image ZeroS Finset.card hZeroS_ne with ⟨T, hTmem, hTmin⟩
  have hTne : T.Nonempty := (Finset.mem_filter.mp hTmem).right.left
  have hT0 : (matPrincipalCharpoly B T).eval ρA = 0 := (Finset.mem_filter.mp hTmem).right.right
  have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  let e := T.orderIsoOfFin rfl
  let BT : Matrix (Fin T.card) (Fin T.card) R :=
    B.submatrix (fun i => (e i).val) (fun j => (e j).val)
  have hBT0 : ∀ i j : Fin T.card, 0 ≤ BT i j := fun i j => hB0 (e i).val (e j).val
  have hρBT_eq : perronFrobeniusRoot hTcard_pos BT = ρA := by
    apply le_antisymm
    · rcases exists_principalMinor_eval_eq_zero_at_rho hTcard_pos BT with ⟨U, hUne, hevU⟩
      rw [matPrincipalCharpoly_submatrix_image B T U] at hevU
      have h : ρB = ρA := hρ_eq
      rw [← h]
      exact root_le_perronFrobeniusRoot hn B (hUne.image _) hevU
    · refine root_le_perronFrobeniusRoot hTcard_pos BT
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hTcard_pos⟩⟩) ?_
      rw [matPrincipalCharpoly_univ]
      rwa [matPrincipalCharpoly_eq_orderIso] at hT0
  let MT : Matrix (Fin T.card) (Fin T.card) R := ρA • 1 - BT
  have hMT_det0 : MT.det = 0 := by
    have h1 := eval_matPrincipalCharpoly B T ρA
    rw [hT0] at h1
    have hMTeq : MT = (ρA • (1 : Matrix (Fin n) (Fin n) R) - B).submatrix
        (fun i => (e i).val) (fun j => (e j).val) := by
      ext i j
      simp only [MT, BT, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.submatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hiff : i = j ↔ (e i).val = (e j).val :=
        ⟨fun h => h ▸ rfl, fun h => e.injective (Subtype.ext h)⟩
      simp only [hiff]
    rw [hMTeq]
    exact h1.symm
  have hadj_nn : ∀ i j : Fin T.card, 0 ≤ (Matrix.adjugate MT) i j := by
    have h := adjugate_nonneg_at_rho hTcard_pos hBT0
    rwa [hρBT_eq] at h
  let i₀ : Fin T.card := ⟨0, hTcard_pos⟩
  have hadj00_pos : 0 < (Matrix.adjugate MT) i₀ i₀ := by
    rw [adjugate_submatrix_diag_zero_eq_erase B T hTcard_pos ρA]
    rcases eq_or_lt_of_le hTcard_pos with h1 | h2
    · have hemp : T.erase (e i₀).val = ∅ := by
        have hc := Finset.card_erase_of_mem (e i₀).property
        exact Finset.card_eq_zero.mp (by omega)
      rw [hemp, eval_matPrincipalCharpoly]
      let e0 : Fin (∅ : Finset (Fin n)).card ≃ Fin 0 := finCongr Finset.card_empty
      rw [← Matrix.det_submatrix_equiv_self e0.symm, Matrix.det_fin_zero]
      exact zero_lt_one
    · let T' : Finset (Fin n) := T.erase (e i₀).val
      have hT'ne : T'.Nonempty := by
        have hc : T'.card = T.card - 1 := Finset.card_erase_of_mem (e i₀).property
        exact Finset.card_pos.mp (by omega)
      have hge0 : 0 ≤ (matPrincipalCharpoly B T').eval ρA :=
        poly_eval_nonneg_of_forall_gt (matPrincipalCharpoly B T') ρA fun s hs =>
          (principalMinor_eval_pos_of_gt_rho hn hB0 hT'ne (hρ_eq ▸ hs)).le
      refine lt_of_le_of_ne hge0 (Ne.symm fun h0 => ?_)
      have hT'mem : T' ∈ ZeroS := Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'ne, h0⟩
      have hle := hTmin T' hT'mem
      have hc : T'.card = T.card - 1 := Finset.card_erase_of_mem (e i₀).property
      omega
  let uT : Fin T.card → R := fun a => (Matrix.adjugate MT) a i₀
  have hBT_uT : BT *ᵥ uT = ρA • uT := by
    have hmul : MT *ᵥ uT = 0 := by
      funext a
      have h1 := congrFun (congrFun (Matrix.mul_adjugate MT) a) i₀
      rw [hMT_det0, zero_smul, Matrix.zero_apply] at h1
      exact h1
    have hsub : MT *ᵥ uT = ρA • uT - BT *ᵥ uT := by
      simp only [MT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsub] at hmul
    exact (sub_eq_zero.mp hmul).symm
  let u : Fin n → R := fun i => if hi : i ∈ T then uT (e.symm ⟨i, hi⟩) else 0
  have hu_nn : ∀ i : Fin n, 0 ≤ u i := fun i => by
    dsimp only [u]
    split_ifs
    · exact hadj_nn _ i₀
    · exact le_rfl
  have hu_i0_pos : 0 < u (e i₀).val := by
    simp only [u, (e i₀).property, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
    exact hadj00_pos
  have hu_ne : u ≠ 0 := fun h0 => by
    have h := congrFun h0 (e i₀).val; rw [Pi.zero_apply] at h; linarith
  have hsub_B : ∀ i : Fin n, ρA * u i ≤ (B *ᵥ u) i := fun i => by
    by_cases hi : i ∈ T
    · have hsum_T : ∑ j ∈ T, B i j * u j = ρA * u i := by
        have h1 : ∑ j ∈ T, B i j * u j = (BT *ᵥ uT) (e.symm ⟨i, hi⟩) := by
          refine (Finset.sum_nbij (fun j : Fin T.card => (e j).val)
            (fun j _ => (e j).property)
            (fun a _ b _ h => e.injective (Subtype.ext h))
            (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by
              simp only [OrderIso.apply_symm_apply]⟩)
            (fun j _ => by
              simp only [BT, Matrix.submatrix_apply, OrderIso.apply_symm_apply, u, (e j).property,
                ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply])).symm
        rw [h1, hBT_uT]
        simp only [Pi.smul_apply, smul_eq_mul, u, hi, ↓reduceDIte]
      rw [← hsum_T, Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun j _ _ => mul_nonneg (hB0 i j) (hu_nn j)
    · simp only [u, hi, ↓reduceDIte, mul_zero]
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hB0 i j) (hu_nn j)
  have hsub_A : ∀ i : Fin n, ρA * u i ≤ (A *ᵥ u) i := fun i => by
    refine le_trans (hsub_B i) ?_
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hu_nn j)
  have hAu_eq : A *ᵥ u = ρA • u := irreducible_no_strict_subeigenvector hn hA hu_nn hu_ne hsub_A
  have hv_ne : v ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨0, hn⟩; rw [Pi.zero_apply] at h; linarith [hv_pos ⟨0, hn⟩]
  rcases hmain.right.right.right.right.right.right.right u v hAu_eq hv_ne hv_eig with ⟨c, hc_eq⟩
  have hc_pos : 0 < c := by
    have h := hu_i0_pos
    rw [hc_eq, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h (hv_pos (e i₀).val).le
  have hex_lt : ∃ i j : Fin n, B i j < A i j := by
    by_contra hnone
    push Not at hnone
    exact hne (Matrix.ext fun i j => le_antisymm (hBA i j) (hnone i j))
  rcases hex_lt with ⟨i₁, j₁, hlt⟩
  have hstrict_i1 : (B *ᵥ (c • v)) i₁ < (A *ᵥ (c • v)) i₁ := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_right (hBA i₁ j) (mul_pos hc_pos (hv_pos j)).le)
      ⟨j₁, Finset.mem_univ j₁, mul_lt_mul_of_pos_right hlt (mul_pos hc_pos (hv_pos j₁))⟩
  have h1 := hsub_B i₁
  rw [hc_eq] at h1 hAu_eq
  rw [hAu_eq] at hstrict_i1
  simp only [Pi.smul_apply, smul_eq_mul] at h1 hstrict_i1
  linarith

private theorem nonneg_perron_root_core {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] :
    ∀ (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R),
      (∀ i j : Fin n, 0 ≤ A i j) →
      0 ≤ perronFrobeniusRoot hn A ∧
        A.charpoly.eval (perronFrobeniusRoot hn A) = 0 ∧
        (∃ v : Fin n → R, v ≠ 0 ∧ (∀ i : Fin n, 0 ≤ v i) ∧
          A *ᵥ v = perronFrobeniusRoot hn A • v) ∧
        ∀ mu : QuadraticAlgebra R (-1) 0,
          (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0 →
          QuadraticAlgebra.norm mu ≤ perronFrobeniusRoot hn A ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A hA
    by_cases hirr : IsIrreducibleNonnegMat A
    · have hmain := perron_frobenius_irreducible_main hn hirr
      have hcw := perron_frobenius_collatz_wielandt_and_dominance hn hirr
      rcases hmain.right.right.right.left with ⟨v, ⟨hv_pos, _, hv_eig⟩, _⟩
      have hv_ne : v ≠ 0 := fun h0 => by
        have h := congrFun h0 ⟨0, hn⟩; rw [Pi.zero_apply] at h; linarith [hv_pos ⟨0, hn⟩]
      exact ⟨perronFrobeniusRoot_nonneg hn hA, hmain.left,
        ⟨v, hv_ne, fun i => (hv_pos i).le, hv_eig⟩, hcw.right.left⟩
    · -- Reducible: split `Fin n` into reachable `S` and complement `Sᶜ` (`A_S,Sc = 0`):
      have hex_unreach : ∃ i₀ j₀ : Fin n, ∀ k : ℕ, (A ^ k) i₀ j₀ = 0 := by
        by_contra hnone
        push Not at hnone
        apply hirr
        refine ⟨hA, fun i j => ?_⟩
        rcases hnone i j with ⟨k, hk⟩
        exact ⟨k, lt_of_le_of_ne (mat_pow_nonneg hA k i j) (Ne.symm hk)⟩
      rcases hex_unreach with ⟨i₀, j₀, hunreach⟩
      let _ : DecidablePred (fun j : Fin n => ∃ k : ℕ, 0 < (A ^ k) i₀ j) := Classical.decPred _
      let S : Finset (Fin n) := Finset.univ.filter fun j => ∃ k : ℕ, 0 < (A ^ k) i₀ j
      let Sc : Finset (Fin n) := Sᶜ
      have hi0S : i₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i₀, ⟨0, by rw [pow_zero, Matrix.one_apply_eq]; exact zero_lt_one⟩⟩
      have hj0Sc : j₀ ∈ Sc := Finset.mem_compl.mpr fun hmem => by
        rcases (Finset.mem_filter.mp hmem).right with ⟨k, hk⟩
        rw [hunreach k] at hk
        exact lt_irrefl 0 hk
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i₀, hi0S⟩
      have hScpos : 1 ≤ Sc.card := Finset.card_pos.mpr ⟨j₀, hj0Sc⟩
      have hcard_add : S.card + Sc.card = n := by
        have h := Finset.card_add_card_compl S
        simpa only [Fintype.card_fin] using h
      have hSlt : S.card < n := by omega
      have hSclt : Sc.card < n := by omega
      have hzero_block : ∀ a ∈ S, ∀ b ∈ Sc, A a b = 0 := by
        intro a ha b hb
        refine le_antisymm ?_ (hA a b)
        by_contra hpos
        push Not at hpos
        rcases (Finset.mem_filter.mp ha).right with ⟨k, hk⟩
        have hk1 : 0 < (A ^ (k + 1)) i₀ b := by
          rw [pow_succ, Matrix.mul_apply]
          exact lt_of_lt_of_le (mul_pos hk hpos)
            (Finset.single_le_sum (fun r _ => mul_nonneg (mat_pow_nonneg hA k i₀ r) (hA r b))
              (Finset.mem_univ a))
        exact (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨k + 1, hk1⟩⟩)
      let eS := S.orderIsoOfFin rfl
      let eSc := Sc.orderIsoOfFin rfl
      let A₁ : Matrix (Fin S.card) (Fin S.card) R :=
        A.submatrix (fun i => (eS i).val) (fun j => (eS j).val)
      let A₂ : Matrix (Fin Sc.card) (Fin Sc.card) R :=
        A.submatrix (fun i => (eSc i).val) (fun j => (eSc j).val)
      let C : Matrix (Fin Sc.card) (Fin S.card) R :=
        A.submatrix (fun i => (eSc i).val) (fun j => (eS j).val)
      have hA₁nn : ∀ i j, 0 ≤ A₁ i j := fun i j => hA _ _
      have hA₂nn : ∀ i j, 0 ≤ A₂ i j := fun i j => hA _ _
      let eSum : Fin S.card ⊕ Fin Sc.card ≃ Fin n :=
        { toFun := Sum.elim (fun i => (eS i).val) (fun j => (eSc j).val)
          invFun := fun x =>
            if hx : x ∈ S then Sum.inl (eS.symm ⟨x, hx⟩)
            else Sum.inr (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)
          left_inv := fun z => by
            cases z with
            | inl a => simp only [Sum.elim_inl, (eS a).property, ↓reduceDIte, Subtype.coe_eta,
                OrderIso.symm_apply_apply]
            | inr b =>
              have hnot : (eSc b).val ∉ S := Finset.mem_compl.mp (eSc b).property
              simp only [Sum.elim_inr, hnot, ↓reduceDIte, Subtype.coe_eta,
                OrderIso.symm_apply_apply]
          right_inv := fun x => by
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte, Sum.elim_inl, OrderIso.apply_symm_apply]
            · simp only [hx, ↓reduceDIte, Sum.elim_inr, OrderIso.apply_symm_apply] }
      have hblocks : A.submatrix eSum eSum = Matrix.fromBlocks A₁ 0 C A₂ := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => rfl
          | inr b =>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, eSum,
              Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
            exact hzero_block _ (eS a).property _ (eSc b).property
        | inr a =>
          cases y with
          | inl b => rfl
          | inr b => rfl
      have hchar_split : A.charpoly = A₁.charpoly * A₂.charpoly := by
        rw [← charpoly_submatrix_equiv eSum A, hblocks]
        exact Matrix.charpoly_fromBlocks_zero₁₂ A₁ C A₂
      -- Every principal submatrix `A_T` also splits into `(T ∩ S)` and `(T ∩ Sc)`:
      have hminor_split : ∀ T : Finset (Fin n),
          matPrincipalCharpoly A T =
            matPrincipalCharpoly A (T ∩ S) * matPrincipalCharpoly A (T ∩ Sc) := by
        intro T
        let T₁ := T ∩ S
        let T₂ := T ∩ Sc
        let eT := T.orderIsoOfFin rfl
        let eT₁ := T₁.orderIsoOfFin rfl
        let eT₂ := T₂.orderIsoOfFin rfl
        let eTSum : Fin T₁.card ⊕ Fin T₂.card ≃ Fin T.card :=
          { toFun := Sum.elim
              (fun a => eT.symm ⟨(eT₁ a).val, (Finset.mem_inter.mp (eT₁ a).property).left⟩)
              (fun b => eT.symm ⟨(eT₂ b).val, (Finset.mem_inter.mp (eT₂ b).property).left⟩)
            invFun := fun i =>
              if hi : (eT i).val ∈ S then
                Sum.inl (eT₁.symm ⟨(eT i).val, Finset.mem_inter.mpr ⟨(eT i).property, hi⟩⟩)
              else
                Sum.inr (eT₂.symm ⟨(eT i).val,
                  Finset.mem_inter.mpr ⟨(eT i).property, Finset.mem_compl.mpr hi⟩⟩)
            left_inv := fun z => by
              cases z with
              | inl a =>
                have hS : (eT₁ a).val ∈ S := (Finset.mem_inter.mp (eT₁ a).property).right
                simp only [Sum.elim_inl, OrderIso.apply_symm_apply, hS, ↓reduceDIte,
                  Subtype.coe_eta, OrderIso.symm_apply_apply]
              | inr b =>
                have hnot : (eT₂ b).val ∉ S :=
                  Finset.mem_compl.mp (Finset.mem_inter.mp (eT₂ b).property).right
                simp only [Sum.elim_inr, OrderIso.apply_symm_apply, hnot, ↓reduceDIte,
                  Subtype.coe_eta, OrderIso.symm_apply_apply]
            right_inv := fun i => by
              by_cases hi : (eT i).val ∈ S
              · simp only [hi, ↓reduceDIte, Sum.elim_inl, OrderIso.apply_symm_apply,
                  Subtype.coe_eta, OrderIso.symm_apply_apply]
              · simp only [hi, ↓reduceDIte, Sum.elim_inr, OrderIso.apply_symm_apply,
                  Subtype.coe_eta, OrderIso.symm_apply_apply] }
        let CT : Matrix (Fin T₂.card) (Fin T₁.card) R :=
          A.submatrix (fun i => (eT₂ i).val) (fun j => (eT₁ j).val)
        have hTblocks :
            (A.submatrix (fun i => (eT i).val) (fun j => (eT j).val)).submatrix eTSum eTSum =
            Matrix.fromBlocks
              (A.submatrix (fun i => (eT₁ i).val) (fun j => (eT₁ j).val)) 0
              CT
              (A.submatrix (fun i => (eT₂ i).val) (fun j => (eT₂ j).val)) := by
          ext x y
          cases x with
          | inl a =>
            cases y with
            | inl b =>
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, eTSum, Equiv.coe_fn_mk,
                Sum.elim_inl, OrderIso.apply_symm_apply]
            | inr b =>
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                eTSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, OrderIso.apply_symm_apply]
              exact hzero_block _ (Finset.mem_inter.mp (eT₁ a).property).right _
                (Finset.mem_inter.mp (eT₂ b).property).right
          | inr a =>
            cases y with
            | inl b =>
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, CT, eTSum,
                Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, OrderIso.apply_symm_apply]
            | inr b =>
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, eTSum, Equiv.coe_fn_mk,
                Sum.elim_inr, OrderIso.apply_symm_apply]
        simp only [matPrincipalCharpoly_eq_orderIso]
        rw [← charpoly_submatrix_equiv eTSum _, hTblocks]
        exact Matrix.charpoly_fromBlocks_zero₁₂ _ CT _
      have hρ_eq_max : perronFrobeniusRoot hn A =
          max (perronFrobeniusRoot hSpos A₁) (perronFrobeniusRoot hScpos A₂) := by
        apply le_antisymm
        · rcases exists_principalMinor_eval_eq_zero_at_rho hn A with ⟨T, _, hevT⟩
          rw [hminor_split T, Polynomial.eval_mul] at hevT
          rcases mul_eq_zero.mp hevT with h1 | h2
          · have hT1ne : (T ∩ S).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, eval_matPrincipalCharpoly] at h1
              let e0 : Fin (∅ : Finset (Fin n)).card ≃ Fin 0 := finCongr Finset.card_empty
              rw [← Matrix.det_submatrix_equiv_self e0.symm, Matrix.det_fin_zero] at h1
              exact one_ne_zero h1
            let U : Finset (Fin S.card) := Finset.univ.filter fun a => (eS a).val ∈ T ∩ S
            have hUne : U.Nonempty := by
              rcases hT1ne with ⟨x, hx⟩
              exact ⟨eS.symm ⟨x, (Finset.mem_inter.mp hx).right⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp only [OrderIso.apply_symm_apply]; exact hx⟩⟩
            have hUimg : U.image (fun a => (eS a).val) = T ∩ S := by
              ext x
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx
                exact ⟨eS.symm ⟨x, (Finset.mem_inter.mp hx).right⟩,
                  by simp only [OrderIso.apply_symm_apply]; exact hx,
                  by simp only [OrderIso.apply_symm_apply]⟩
            have hpoly := matPrincipalCharpoly_submatrix_image A S U
            dsimp only at hpoly
            rw [hUimg] at hpoly
            rw [← hpoly] at h1
            exact le_trans (root_le_perronFrobeniusRoot hSpos A₁ hUne h1) (le_max_left _ _)
          · have hT2ne : (T ∩ Sc).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, eval_matPrincipalCharpoly] at h2
              let e0 : Fin (∅ : Finset (Fin n)).card ≃ Fin 0 := finCongr Finset.card_empty
              rw [← Matrix.det_submatrix_equiv_self e0.symm, Matrix.det_fin_zero] at h2
              exact one_ne_zero h2
            let U : Finset (Fin Sc.card) := Finset.univ.filter fun a => (eSc a).val ∈ T ∩ Sc
            have hUne : U.Nonempty := by
              rcases hT2ne with ⟨x, hx⟩
              exact ⟨eSc.symm ⟨x, (Finset.mem_inter.mp hx).right⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp only [OrderIso.apply_symm_apply]; exact hx⟩⟩
            have hUimg : U.image (fun a => (eSc a).val) = T ∩ Sc := by
              ext x
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx
                exact ⟨eSc.symm ⟨x, (Finset.mem_inter.mp hx).right⟩,
                  by simp only [OrderIso.apply_symm_apply]; exact hx,
                  by simp only [OrderIso.apply_symm_apply]⟩
            have hpoly := matPrincipalCharpoly_submatrix_image A Sc U
            dsimp only at hpoly
            rw [hUimg] at hpoly
            rw [← hpoly] at h2
            exact le_trans (root_le_perronFrobeniusRoot hScpos A₂ hUne h2) (le_max_right _ _)
        · refine max_le ?_ ?_
          · rcases exists_principalMinor_eval_eq_zero_at_rho hSpos A₁ with ⟨U, hUne, hevU⟩
            rw [matPrincipalCharpoly_submatrix_image A S U] at hevU
            exact root_le_perronFrobeniusRoot hn A (hUne.image _) hevU
          · rcases exists_principalMinor_eval_eq_zero_at_rho hScpos A₂ with ⟨U, hUne, hevU⟩
            rw [matPrincipalCharpoly_submatrix_image A Sc U] at hevU
            exact root_le_perronFrobeniusRoot hn A (hUne.image _) hevU
      have ⟨hρ₁nn, hchar₁, ⟨v₁, hv₁ne, hv₁nn, hv₁eig⟩, hdom₁⟩ := ih S.card hSlt hSpos A₁ hA₁nn
      have ⟨hρ₂nn, hchar₂, ⟨v₂, hv₂ne, hv₂nn, hv₂eig⟩, hdom₂⟩ := ih Sc.card hSclt hScpos A₂ hA₂nn
      refine ⟨perronFrobeniusRoot_nonneg hn hA, ?_, ?_, ?_⟩
      · rw [hchar_split, Polynomial.eval_mul, hρ_eq_max]
        rcases le_total (perronFrobeniusRoot hSpos A₁) (perronFrobeniusRoot hScpos A₂) with h | h
        · rw [max_eq_right h, hchar₂, mul_zero]
        · rw [max_eq_left h, hchar₁, zero_mul]
      · -- Construct nonnegative eigenvector `v` from `v₁` or `v₂` + Fiedler–Pták!
        by_cases hle : perronFrobeniusRoot hSpos A₁ ≤ perronFrobeniusRoot hScpos A₂
        · have hρeq : perronFrobeniusRoot hn A = perronFrobeniusRoot hScpos A₂ := by
            rw [hρ_eq_max, max_eq_right hle]
          let v : Fin n → R := fun x =>
            Sum.elim (fun _ => 0) v₂ (eSum.symm x)
          refine ⟨v, ?_, fun x => ?_, ?_⟩
          · intro h0
            apply hv₂ne
            funext b
            have h := congrFun h0 (eSc b).val
            simpa only [v, eSum, Equiv.coe_fn_symm_mk, Finset.mem_compl.mp (eSc b).property,
              ↓reduceDIte, Sum.elim_inr, Subtype.coe_eta, OrderIso.symm_apply_apply,
              Pi.zero_apply] using h
          · dsimp only [v]
            cases eSum.symm x with
            | inl _ => exact le_rfl
            | inr b => exact hv₂nn b
          · rw [hρeq]
            have hvec_e : (A.submatrix eSum eSum) *ᵥ (v ∘ eSum) =
                perronFrobeniusRoot hScpos A₂ • (v ∘ eSum) := by
              rw [hblocks]
              have hcomp : v ∘ eSum = Sum.elim (0 : Fin S.card → R) v₂ := by
                funext z; simp only [Function.comp_apply, v, Equiv.symm_apply_apply]; rfl
              rw [hcomp, Matrix.fromBlocks_mulVec]
              simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
                Matrix.zero_mulVec, add_zero, zero_add, hv₂eig]
              funext z
              cases z <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
                smul_zero]
            funext x
            have hx := congrFun hvec_e (eSum.symm x)
            simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply] at hx
            have hmul : ((A.submatrix eSum eSum) *ᵥ (v ∘ eSum)) (eSum.symm x) = (A *ᵥ v) x := by
              simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
                Equiv.apply_symm_apply]
              exact Equiv.sum_comp eSum fun y => A x y * v y
            rw [← hmul]
            exact hx
        · have hstrict : perronFrobeniusRoot hScpos A₂ < perronFrobeniusRoot hSpos A₁ :=
            lt_of_not_ge hle
          have hρeq : perronFrobeniusRoot hn A = perronFrobeniusRoot hSpos A₁ := by
            rw [hρ_eq_max, max_eq_left hstrict.le]
          rcases resolvent_nonneg_of_gt_rho hScpos hA₂nn hstrict with ⟨hunit₂, hinv₂_nn⟩
          let w₂ : Fin Sc.card → R := (perronFrobeniusRoot hSpos A₁ • 1 - A₂)⁻¹ *ᵥ (C *ᵥ v₁)
          have hw₂nn : ∀ b : Fin Sc.card, 0 ≤ w₂ b := fun b => by
            dsimp only [w₂]
            rw [Matrix.mulVec, dotProduct]
            exact Finset.sum_nonneg fun r _ => mul_nonneg (hinv₂_nn b r) (by
              rw [Matrix.mulVec, dotProduct]
              exact Finset.sum_nonneg fun a _ => mul_nonneg (hA _ _) (hv₁nn a))
          have hw₂eq : C *ᵥ v₁ + A₂ *ᵥ w₂ = perronFrobeniusRoot hSpos A₁ • w₂ := by
            have hrec : (perronFrobeniusRoot hSpos A₁ • 1 - A₂) *ᵥ w₂ = C *ᵥ v₁ := by
              dsimp only [w₂]
              rw [Matrix.mulVec_mulVec,
                Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit₂),
                Matrix.one_mulVec]
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hrec
            funext b
            have hb := congrFun hrec b
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hb ⊢
            linarith
          let v : Fin n → R := fun x => Sum.elim v₁ w₂ (eSum.symm x)
          refine ⟨v, ?_, fun x => ?_, ?_⟩
          · intro h0
            apply hv₁ne
            funext a
            have h := congrFun h0 (eS a).val
            simpa only [v, eSum, Equiv.coe_fn_symm_mk, (eS a).property, ↓reduceDIte,
              Sum.elim_inl, Subtype.coe_eta, OrderIso.symm_apply_apply, Pi.zero_apply] using h
          · dsimp only [v]
            cases eSum.symm x with
            | inl a => exact hv₁nn a
            | inr b => exact hw₂nn b
          · rw [hρeq]
            have hvec_e : (A.submatrix eSum eSum) *ᵥ (v ∘ eSum) =
                perronFrobeniusRoot hSpos A₁ • (v ∘ eSum) := by
              rw [hblocks]
              have hcomp : v ∘ eSum = Sum.elim v₁ w₂ := by
                funext z; simp only [Function.comp_apply, v, Equiv.symm_apply_apply]
              rw [hcomp, Matrix.fromBlocks_mulVec]
              simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
                hv₁eig, hw₂eq]
              funext z
              cases z <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply]
            funext x
            have hx := congrFun hvec_e (eSum.symm x)
            simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply] at hx
            have hmul : ((A.submatrix eSum eSum) *ᵥ (v ∘ eSum)) (eSum.symm x) = (A *ᵥ v) x := by
              simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
                Equiv.apply_symm_apply]
              exact Equiv.sum_comp eSum fun y => A x y * v y
            rw [← hmul]
            exact hx
      · intro mu hmu
        rw [hchar_split, Polynomial.map_mul, Polynomial.eval_mul] at hmu
        rcases mul_eq_zero.mp hmu with h1 | h2
        · have hle1 := hdom₁ mu h1
          have hρle : perronFrobeniusRoot hSpos A₁ ≤ perronFrobeniusRoot hn A := by
            rw [hρ_eq_max]; exact le_max_left _ _
          exact le_trans hle1 (pow_le_pow_left₀ hρ₁nn hρle 2)
        · have hle2 := hdom₂ mu h2
          have hρle : perronFrobeniusRoot hScpos A₂ ≤ perronFrobeniusRoot hn A := by
            rw [hρ_eq_max]; exact le_max_right _ _
          exact le_trans hle2 (pow_le_pow_left₀ hρ₂nn hρle 2)

/-- **General Nonnegative Perron Root Theorem (`0 Real`, `0 Complex`, topology-free):** over every
real-closed ordered field `R` (`IsRealClosed R`) and for every nonnegative matrix
`A : Matrix (Fin n) (Fin n) R` (`1 ≤ n`), `ρ = perronFrobeniusRoot hn A ≥ 0` is a root of
`A.charpoly` with a nonzero nonnegative right eigenvector and dominates every complexified
eigenvalue of `A` in `QuadraticAlgebra R (-1) 0`. -/
theorem nonneg_perron_root_spec {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    0 ≤ perronFrobeniusRoot hn A ∧
      A.charpoly.eval (perronFrobeniusRoot hn A) = 0 ∧
      (∃ v : Fin n → R, v ≠ 0 ∧ (∀ i : Fin n, 0 ≤ v i) ∧
        A *ᵥ v = perronFrobeniusRoot hn A • v) ∧
      ∀ mu : QuadraticAlgebra R (-1) 0,
        (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0 →
        QuadraticAlgebra.norm mu ≤ perronFrobeniusRoot hn A ^ 2 :=
  nonneg_perron_root_core n hn A hA

end Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron
