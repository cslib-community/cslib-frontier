/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Hermite Normal Form, PID Module Structure, Jordan Canonical Form, and Jordan–Chevalley Theory

Strictly zero-`Real` and zero-`Complex` canonical lattice, module, and operator structure theory
reusing Mathlib's `IsConj`, `Module.End.genEigenspace`, `IsNilpotent`, `Commute`,
`Module.equiv_free_prod_directSum`, `Submodule.nonempty_basis_of_pid`, and `Matrix.charpoly`:

1. **Hermite's (1851) unique integer row-echelon normal form:**
   `hermite_normal_form_int_existsUnique` (`∃!`) and two-way `ℤ`-row lattice equality
   characterization (`isIntHermiteRowForm_eq_iff_rowSpan_eq`).
2. **Non-Euclidean PID Smith normal form and complete finitely generated PID module structure:**
   unimodular Smith diagonalization (`smith_normal_form_pid`) over arbitrary (not necessarily
   Euclidean) principal ideal domains via Noetherian ascending-chain stabilization and `SL_2(R)`
   Bézout rotations, together with atomic existence and strict uniqueness theorems for finitely
   generated PID modules in both invariant-factor (`pid_fg_module_invariant_factors_exists`,
   `pid_fg_module_invariant_factors_unique`) and primary elementary-divisor
   (`pid_fg_module_primary_decomposition_exists`, `pid_fg_module_primary_decomposition_unique`)
   forms.
3. **Jordan–Weyr canonical form and all-characteristic Jordan–Chevalley decomposition:**
   E. Weyr's (1885) generalized-eigenspace dimension formula (`weyr_genEigenspace_finrank`) and
   second-difference Jordan block count (`jordan_block_count_eq_second_diff`) directly on Mathlib's
   `Module.End.genEigenspace`, C. Jordan's (1870) canonical block form
   (`exists_jordan_canonical_form_iff`, `jordan_canonical_form_existsUnique`,
   `jordan_canonical_form_algClosed`) via Mathlib's `IsConj`, split-squarefree minimal-polynomial
   diagonalizability (`isGLDiagonalizable_iff_splits_squarefree_minpoly`), and C. Chevalley's (1951)
   all-characteristic (including imperfect fields of characteristic `p`) additive polynomial
   Jordan–Chevalley decomposition `A = S + N` (`jordan_chevalley_exists_poly`,
   `jordan_chevalley_existsUnique`, `N ^ n = 0`, `P(0) = Q(0) = 0`), complementing Mathlib's
   `Module.End.exists_isNilpotent_isSemisimple` (which requires `[PerfectField K]`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

open scoped Matrix

universe u v

/-! ### 1. Hermite's (1851) integer row normal form (`∃!`) and non-Euclidean PID Smith form -/

/-- Row-style integer Hermite normal form predicate: the first `r ≤ m` rows have strictly
increasing pivot columns `piv : Fin r → Fin n` with pivots `1 ≤ H i (piv i)`, zeros to the left,
reduced entries `0 ≤ H k (piv i) < H i (piv i)` strictly above each pivot, and zero bottom rows. -/
@[expose] def IsIntHermiteRowForm {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (r : ℕ) (hr : r ≤ m) (piv : Fin r → Fin n),
    StrictMono piv ∧
    (∀ t : Fin r,
      1 ≤ H (Fin.castLE hr t) (piv t) ∧
      (∀ j : Fin n, j < piv t → H (Fin.castLE hr t) j = 0) ∧
      ∀ k : Fin r, k < t →
        0 ≤ H (Fin.castLE hr k) (piv t) ∧
          H (Fin.castLE hr k) (piv t) < H (Fin.castLE hr t) (piv t)) ∧
    ∀ (i : Fin m), r ≤ i.val → ∀ j : Fin n, H i j = 0

/-! #### Shared elementary unimodular matrix units over arbitrary `[CommRing R]` -/

private def swapMat {R : Type u} [CommRing R] {m : ℕ} (i j : Fin m) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c => if r = Equiv.swap i j c then 1 else 0

private theorem swapMat_mul_self {R : Type u} [CommRing R] {m : ℕ} (i j : Fin m) :
    swapMat (R := R) i j * swapMat (R := R) i j = 1 := by
  ext r c
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp only [↓reduceIte, Equiv.swap_apply_self]
  · intro b _ hb
    simp only [hb, ↓reduceIte, ite_self]
  · intro hc; exact (hc (Finset.mem_univ _)).elim

private def swapUnit {R : Type u} [CommRing R] {m : ℕ} (i j : Fin m) :
    (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨swapMat i j, swapMat i j, swapMat_mul_self i j, swapMat_mul_self i j⟩

private theorem swapUnit_mul_apply {R : Type u} [CommRing R] {m n : ℕ}
    (i j : Fin m) (A : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n) :
    ((swapUnit (R := R) i j).val * A) r c = A (Equiv.swap i j r) c := by
  change (swapMat (R := R) i j * A) r c = A (Equiv.swap i j r) c
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Equiv.swap i j r)]
  · simp only [Equiv.swap_apply_self, ↓reduceIte]
  · intro b _ hb
    have hne : r ≠ Equiv.swap i j b := fun h => hb (by rw [h, Equiv.swap_apply_self])
    simp only [hne, ↓reduceIte]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_swapUnit_apply {R : Type u} [CommRing R] {m n : ℕ}
    (i j : Fin n) (A : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n) :
    (A * (swapUnit (R := R) i j).val) r c = A r (Equiv.swap i j c) := by
  change (A * swapMat (R := R) i j) r c = A r (Equiv.swap i j c)
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp only [↓reduceIte]
  · intro b _ hb
    simp only [hb, ↓reduceIte]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def shearMat {R : Type u} [CommRing R] {m : ℕ} (i j : Fin m) (q : R) :
    Matrix (Fin m) (Fin m) R :=
  1 + q • Matrix.single i j (1 : R)

private theorem shearMat_mul_neg {R : Type u} [CommRing R] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (q : R) :
    shearMat i j q * shearMat i j (-q) = 1 := by
  ext r c
  have hsq : Matrix.single i j (1 : R) * Matrix.single i j (1 : R) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : j = k
    · subst hk
      have hne : ¬ (i = j ∧ j = b) := fun h => hij h.left
      simp only [hne, ↓reduceIte, mul_zero]
    · simp only [hk, and_false, ↓reduceIte, zero_mul]
  have hmul : shearMat i j q * shearMat i j (-q) = 1 := by
    simp only [shearMat, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_neg, hsq, smul_zero, add_zero,
      add_neg_cancel_right]
  rw [hmul]

private def shearUnit {R : Type u} [CommRing R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (q : R) :
    (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨shearMat i j q, shearMat i j (-q), shearMat_mul_neg hij q,
    by simpa only [neg_neg] using shearMat_mul_neg hij (-q)⟩

private theorem shearUnit_mul_apply {R : Type u} [CommRing R] {m n : ℕ}
    {i j : Fin m} (hij : i ≠ j) (q : R) (A : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n) :
    ((shearUnit hij q).val * A) r c = if r = i then A i c + q * A j c else A r c := by
  change (((1 : Matrix (Fin m) (Fin m) R) + q • Matrix.single i j (1 : R)) * A) r c = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single j]
    · simp only [true_and, ↓reduceIte, one_mul]
    · intro b _ hb
      simp only [true_and, hb.symm, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · simp only [mul_zero, add_zero, hri, ↓reduceIte]
    · intro k _
      have hne : ¬ (i = r ∧ j = k) := fun h => hri h.left.symm
      simp only [hne, ↓reduceIte, zero_mul]

private def scaleRowUnit {R : Type u} [CommRing R] {m : ℕ} (i : Fin m) (u : Rˣ) :
    (Matrix (Fin m) (Fin m) R)ˣ where
  val := Matrix.diagonal (Function.update (fun _ => (1 : R)) i u.val)
  inv := Matrix.diagonal (Function.update (fun _ => (1 : R)) i u⁻¹.val)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := R) (n := Fin m)]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self, Units.mul_inv]
    · simp only [Function.update_of_ne hk, mul_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := R) (n := Fin m)]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self, Units.inv_mul]
    · simp only [Function.update_of_ne hk, mul_one]

private theorem scaleRowUnit_mul_apply {R : Type u} [CommRing R] {m n : ℕ}
    (i : Fin m) (u : Rˣ) (A : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n) :
    ((scaleRowUnit i u).val * A) r c = if r = i then u.val * A i c else A r c := by
  change (Matrix.diagonal (Function.update (fun _ => (1 : R)) i u.val) * A) r c = _
  simp only [Matrix.diagonal_mul]
  by_cases hri : r = i
  · subst hri; simp only [Function.update_self, ↓reduceIte]
  · simp only [Function.update_of_ne hri, one_mul, hri, ↓reduceIte]

private def bezoutMat {R : Type u} [CommRing R] {m : ℕ} (i j : Fin m) (a b c d : R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r s =>
    if r = i then (if s = i then a else if s = j then b else 0)
    else if r = j then (if s = i then c else if s = j then d else 0)
    else if r = s then 1 else 0

private theorem sum_ite_two_mul {R : Type u} [CommRing R] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (a b : R) (f : Fin m → R) :
    ∑ k : Fin m, (if k = i then a else if k = j then b else 0) * f k = a * f i + b * f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero, add_zero]
  · simp only [↓reduceIte, hij.symm]
  · intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
    simp only [hki, hkj, ↓reduceIte, zero_mul]

private theorem bezoutMat_mul_inv {R : Type u} [CommRing R] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (a b c d : R) (hdet : a * d - b * c = 1) :
    bezoutMat i j a b c d * bezoutMat i j d (-b) (-c) a = 1 := by
  ext r s
  simp only [Matrix.mul_apply, bezoutMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, sum_ite_two_mul hij a b]
    by_cases hsr : s = r
    · subst hsr; simp only [↓reduceIte, hij.symm]; linear_combination hdet
    · by_cases hsj : s = j
      · subst hsj; simp only [hsr, ↓reduceIte, Ne.symm hsr]; ring
      · simp only [hsr, hsj, ↓reduceIte, mul_zero, add_zero, Ne.symm hsr, hij.symm]
  · by_cases hrj : r = j
    · subst hrj
      simp only [hri, ↓reduceIte, sum_ite_two_mul hij c d]
      by_cases hsi : s = i
      · subst hsi; simp only [↓reduceIte, hij.symm]; ring
      · by_cases hsr : s = r
        · subst hsr; simp only [hsi, ↓reduceIte]; linear_combination hdet
        · simp only [hsi, hsr, ↓reduceIte, mul_zero, add_zero, Ne.symm hsr]
    · simp only [hri, hrj, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, hri, hrj, one_mul]
      · intro k _ hkr
        simp only [Ne.symm hkr, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim

private def bezoutUnit {R : Type u} [CommRing R] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a b c d : R) (hdet : a * d - b * c = 1) : (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨bezoutMat i j a b c d, bezoutMat i j d (-b) (-c) a,
    bezoutMat_mul_inv hij a b c d hdet,
    by
      have hdet' : d * a - (-b) * (-c) = 1 := by linear_combination hdet
      simpa only [neg_neg] using bezoutMat_mul_inv hij d (-b) (-c) a hdet'⟩

private theorem bezoutUnit_mul_apply_left {R : Type u} [CommRing R] {m n : ℕ}
    {i j : Fin m} (hij : i ≠ j) (a b c d : R) (hdet : a * d - b * c = 1)
    (A : Matrix (Fin m) (Fin n) R) (s : Fin n) :
    ((bezoutUnit hij a b c d hdet).val * A) i s = a * A i s + b * A j s := by
  change (bezoutMat i j a b c d * A) i s = _
  simp only [bezoutMat, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte, sum_ite_two_mul hij a b]

private theorem mul_bezoutUnit_transpose_apply {R : Type u} [CommRing R] {m n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (a b c d : R) (hdet : a * d - b * c = 1)
    (A : Matrix (Fin m) (Fin n) R) (r : Fin m) :
    (A * (bezoutUnit hij a c b d (by linear_combination hdet)).val) r i =
      a * A r i + b * A r j := by
  change (A * bezoutMat i j a c b d) r i = _
  simp only [bezoutMat, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
  have hsum : (∑ k : Fin n, A r k *
      (if k = i then a else if k = j then b else if k = i then 1 else 0)) =
      ∑ k : Fin n, (if k = i then a else if k = j then b else 0) * A r k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = i
    · simp only [h1, ↓reduceIte, mul_comm]
    · by_cases h2 : k = j
      · simp only [h2, ↓reduceIte, mul_comm]
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
  rw [hsum, sum_ite_two_mul hij a b]

private def blockExtendMat {R : Type u} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private theorem blockExtendMat_mul {R : Type u} [CommRing R] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) R) :
    blockExtendMat M * blockExtendMat N = blockExtendMat (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, blockExtendMat, Matrix.of_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, Finset.sum_const_zero,
        add_zero]
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero]
    · simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]

private theorem blockExtendMat_one {R : Type u} [CommRing R] {m : ℕ} :
    blockExtendMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  simp only [blockExtendMat, Matrix.of_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [Fin.cases_zero, ↓reduceIte]
  · simp only [Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero _).symm, ↓reduceIte]
  · simp only [Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
  · simp only [Fin.cases_succ, Fin.succ_inj]

private def blockExtendUnit {R : Type u} [CommRing R] {m : ℕ}
    (U : (Matrix (Fin m) (Fin m) R)ˣ) : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ where
  val := blockExtendMat U.val
  inv := blockExtendMat U⁻¹.val
  val_inv := by rw [blockExtendMat_mul, Units.mul_inv, blockExtendMat_one]
  inv_val := by rw [blockExtendMat_mul, Units.inv_mul, blockExtendMat_one]

private theorem blockExtendUnit_mul_apply {R : Type u} [CommRing R] {m n : ℕ}
    (U : (Matrix (Fin m) (Fin m) R)ˣ) (A : Matrix (Fin (m + 1)) (Fin n) R) :
    (∀ j : Fin n, ((blockExtendUnit U).val * A) 0 j = A 0 j) ∧
    (∀ (i : Fin m) (j : Fin n),
      ((blockExtendUnit U).val * A) i.succ j =
        (U.val * Matrix.of (fun (a : Fin m) (b : Fin n) => A a.succ b)) i j) := by
  constructor
  · intro j
    change (blockExtendMat U.val * A) 0 j = A 0 j
    simp only [blockExtendMat, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, Finset.sum_const_zero,
      add_zero]
  · intro i j
    change (blockExtendMat U.val * A) i.succ j = _
    simp only [blockExtendMat, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]

private theorem mul_blockExtendUnit_apply {R : Type u} [CommRing R] {m n : ℕ}
    (V : (Matrix (Fin n) (Fin n) R)ˣ) (A : Matrix (Fin m) (Fin (n + 1)) R) :
    (∀ i : Fin m, (A * (blockExtendUnit V).val) i 0 = A i 0) ∧
    (∀ (i : Fin m) (j : Fin n),
      (A * (blockExtendUnit V).val) i j.succ =
        (Matrix.of (fun (a : Fin m) (b : Fin n) => A a b.succ) * V.val) i j) := by
  constructor
  · intro i
    change (A * blockExtendMat V.val) i 0 = A i 0
    simp only [blockExtendMat, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, Finset.sum_const_zero,
      add_zero]
  · intro i j
    change (A * blockExtendMat V.val) i j.succ = _
    simp only [blockExtendMat, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]

private theorem clear_col0_below {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (hdvd : ∀ i : Fin m, A 0 0 ∣ A i.succ 0) :
    ∃ U : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ,
      (∀ j : Fin (n + 1), (U.val * A) 0 j = A 0 j) ∧
      ∀ i : Fin m, (U.val * A) i.succ 0 = 0 := by
  choose q hq using hdvd
  let mkL (c : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun r s =>
      Fin.cases (Fin.cases 1 (fun _ => 0) s)
        (fun r' => Fin.cases (c r') (fun s' => if r' = s' then 1 else 0) s) r
  have hmul : ∀ (c d : Fin m → R), mkL c * mkL d = mkL (c + d) := by
    intro c d
    ext r s
    simp only [Matrix.mul_apply, mkL, Matrix.of_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_one, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_one, Pi.add_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hzero : mkL (0 : Fin m → R) = 1 := by
    ext r s
    simp only [mkL, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
    · simp only [Fin.cases_zero, ↓reduceIte]
    · simp only [Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero _).symm, ↓reduceIte]
    · simp only [Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, Pi.zero_apply]
    · simp only [Fin.cases_succ, Fin.succ_inj]
  let U : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ :=
    ⟨mkL (-q), mkL q, by rw [hmul, neg_add_cancel, hzero], by rw [hmul, add_neg_cancel, hzero]⟩
  refine ⟨U, ?_, ?_⟩
  · intro j
    change (mkL (-q) * A) 0 j = A 0 j
    simp only [mkL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  · intro i
    change (mkL (-q) * A) i.succ 0 = 0
    simp only [mkL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, Pi.neg_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hq i]
    ring

/-! #### Hermite Normal Form existence & filtered-sublattice uniqueness -/

private theorem hermite_rowSpan_unit_mul {m n : ℕ}
    (U : (Matrix (Fin m) (Fin m) ℤ)ˣ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Submodule.span ℤ (Set.range (fun i : Fin m => (U.val * A) i)) =
      Submodule.span ℤ (Set.range (fun i : Fin m => A i)) := by
  have hle : ∀ (P : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ),
      Submodule.span ℤ (Set.range (fun i : Fin m => (P * B) i)) ≤
        Submodule.span ℤ (Set.range (fun i : Fin m => B i)) := by
    intro P B
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have heq : (P * B) i = ∑ k : Fin m, P i k • B k := by
      ext j
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only
    rw [heq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine le_antisymm (hle U.val A) ?_
  have hback : A = U⁻¹.val * (U.val * A) := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  calc Submodule.span ℤ (Set.range (fun i : Fin m => A i))
      = Submodule.span ℤ (Set.range (fun i : Fin m => (U⁻¹.val * (U.val * A)) i)) := by
        conv_lhs => rw [hback]
    _ ≤ Submodule.span ℤ (Set.range (fun i : Fin m => (U.val * A) i)) := hle U⁻¹.val (U.val * A)

private theorem hermite_int_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (H : Matrix (Fin m) (Fin n) ℤ),
      IsIntHermiteRowForm H ∧ ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, U.val * A = H := by
  induction n generalizing m with
  | zero =>
    refine ⟨A, ⟨0, Nat.zero_le m, Fin.elim0, fun a => Fin.elim0 a,
      fun t => Fin.elim0 t, fun _ _ j => Fin.elim0 j⟩, 1, Matrix.one_mul A⟩
  | succ n ih =>
    by_cases hcol0 : ∀ i : Fin m, A i 0 = 0
    · let A' : Matrix (Fin m) (Fin n) ℤ := fun i j => A i j.succ
      rcases ih A' with ⟨H', ⟨r, hr, piv', hmono', hrows', hzero'⟩, U, hUA'⟩
      have hcol0' : ∀ i : Fin m, (U.val * A) i 0 = 0 := fun i => by
        simp only [Matrix.mul_apply, hcol0, mul_zero, Finset.sum_const_zero]
      have htail : ∀ (i : Fin m) (j : Fin n), (U.val * A) i j.succ = H' i j := fun i j => by
        have h := congrFun (congrFun hUA' i) j
        rw [Matrix.mul_apply] at h ⊢
        exact h
      refine ⟨U.val * A, ⟨r, hr, fun t => (piv' t).succ,
        fun a b hab => Fin.succ_lt_succ_iff.mpr (hmono' hab), ?_, ?_⟩, U, rfl⟩
      · intro t
        rcases hrows' t with ⟨hpos, hleft, habove⟩
        refine ⟨by rw [htail]; exact hpos, ?_, ?_⟩
        · intro j hj
          induction j using Fin.cases with
          | zero => exact hcol0' _
          | succ j' =>
            rw [htail]
            exact hleft j' (Fin.succ_lt_succ_iff.mp hj)
        · intro k hk
          rw [htail, htail]
          exact habove k hk
      · intro i hi j
        induction j using Fin.cases with
        | zero => exact hcol0' i
        | succ j' =>
          rw [htail]
          exact hzero' i hi j'
    · push Not at hcol0
      rcases hcol0 with ⟨i_nz, hi_nz⟩
      cases m with
      | zero => exact Fin.elim0 i_nz
      | succ m' =>
        classical
        have hex : ∃ k : ℕ, ∃ (U : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ) (i : Fin (m' + 1)),
            (U.val * A) i 0 ≠ 0 ∧ ((U.val * A) i 0).natAbs = k :=
          ⟨(A i_nz 0).natAbs, 1, i_nz, by simpa only [Units.val_one, Matrix.one_mul] using hi_nz,
            by simp only [Units.val_one, Matrix.one_mul]⟩
        let k0 : ℕ := Nat.find hex
        rcases Nat.find_spec hex with ⟨U₁, i₁, hU₁nz, hU₁abs⟩
        have hk0_pos : 0 < k0 := by
          have := Int.natAbs_pos.mpr hU₁nz; omega
        let U₂ := swapUnit (R := ℤ) 0 i₁ * U₁
        have hU₂_0 : (U₂.val * A) 0 0 = (U₁.val * A) i₁ 0 := by
          dsimp only [U₂]
          rw [Units.val_mul, Matrix.mul_assoc, swapUnit_mul_apply, Equiv.swap_apply_left]
        let sgn : ℤˣ := if 0 ≤ (U₂.val * A) 0 0 then 1 else -1
        let U₃ := scaleRowUnit (R := ℤ) 0 sgn * U₂
        let B := U₃.val * A
        have hB00 : B 0 0 = (k0 : ℤ) := by
          have habs : (U₂.val * A) 0 0 ≠ 0 ∧ ((U₂.val * A) 0 0).natAbs = k0 := by
            rw [hU₂_0]; exact ⟨hU₁nz, hU₁abs⟩
          have hval : B 0 0 = sgn.val * (U₂.val * A) 0 0 := by
            simp only [B, U₃, Units.val_mul, Matrix.mul_assoc, scaleRowUnit_mul_apply, ↓reduceIte]
          rw [hval]
          by_cases hnn : 0 ≤ (U₂.val * A) 0 0
          · simp only [sgn, hnn, ↓reduceIte, Units.val_one, one_mul]
            omega
          · simp only [sgn, hnn, ↓reduceIte, Units.val_neg, Units.val_one, neg_one_mul]
            omega
        have hB_dvd : ∀ i : Fin (m' + 1), (k0 : ℤ) ∣ B i 0 := by
          intro i
          by_cases hi0 : i = 0
          · subst hi0; rw [hB00]
          · by_contra hndvd
            let q : ℤ := B i 0 / (k0 : ℤ)
            let U_sh := shearUnit (R := ℤ) hi0 (-q) * U₃
            have hrem : (U_sh.val * A) i 0 = B i 0 % (k0 : ℤ) := by
              simp only [U_sh, Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply, ↓reduceIte]
              change B i 0 + (-q) * B 0 0 = B i 0 % (k0 : ℤ)
              rw [hB00]
              have hdiv := Int.mul_ediv_add_emod (B i 0) (k0 : ℤ)
              dsimp only [q]
              linear_combination -hdiv
            have hrem_ne : (U_sh.val * A) i 0 ≠ 0 := by
              rw [hrem]
              intro hz
              exact hndvd (Int.dvd_of_emod_eq_zero hz)
            have hrem_lt : ((U_sh.val * A) i 0).natAbs < k0 := by
              rw [hrem]
              have h1 := Int.emod_nonneg (B i 0) (by omega : (k0 : ℤ) ≠ 0)
              have h2 := Int.emod_lt_of_pos (B i 0) (by omega : (0 : ℤ) < (k0 : ℤ))
              omega
            exact Nat.find_min hex hrem_lt ⟨U_sh, i, hrem_ne, rfl⟩
        -- Clear all entries below `(0, 0)` in column `0`
        rcases clear_col0_below B (fun i => by rw [hB00]; exact hB_dvd i.succ) with
          ⟨U₄, hC_row0, hCcol0⟩
        have hC00 : (U₄.val * B) 0 0 = (k0 : ℤ) := (hC_row0 0).trans hB00
        let C := U₄.val * B
        let Csub : Matrix (Fin m') (Fin n) ℤ := fun i j => C i.succ j.succ
        rcases ih Csub with ⟨H', ⟨r', hr', piv', hmono', hrows', hzero'⟩, Usub, hUsub⟩
        let D := (blockExtendUnit Usub).val * C
        have hD00 : D 0 0 = (k0 : ℤ) := by
          dsimp only [D]; rw [(blockExtendUnit_mul_apply Usub C).left 0]; exact hC00
        have hDcol0 : ∀ i : Fin m', D i.succ 0 = 0 := fun i => by
          dsimp only [D]; rw [(blockExtendUnit_mul_apply Usub C).right i 0, Matrix.mul_apply]
          have hcz : ∀ k : Fin m', C k.succ 0 = 0 := fun k => hCcol0 k
          simp only [Matrix.of_apply, hcz, mul_zero, Finset.sum_const_zero]
        have hDsub : ∀ (i : Fin m') (j : Fin n), D i.succ j.succ = H' i j := fun i j => by
          dsimp only [D]; rw [(blockExtendUnit_mul_apply Usub C).right i j.succ]
          exact congrFun (congrFun hUsub i) j
        -- Reduce row `0` above the `r'` pivots `(piv' 0).succ, ..., (piv' (r'-1)).succ`
        have hreduce : ∃ U₅ : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ,
            (U₅.val * D) 0 0 = (k0 : ℤ) ∧
            (∀ (i : Fin m') (j : Fin (n + 1)), (U₅.val * D) i.succ j = D i.succ j) ∧
            (∀ t : Fin r', 0 ≤ (U₅.val * D) 0 (piv' t).succ ∧
              (U₅.val * D) 0 (piv' t).succ < H' (Fin.castLE hr' t) (piv' t)) := by
          have hstep : ∀ (s : ℕ), s ≤ r' →
              ∃ U : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ,
                (U.val * D) 0 0 = (k0 : ℤ) ∧
                (∀ (i : Fin m') (j : Fin (n + 1)), (U.val * D) i.succ j = D i.succ j) ∧
                (∀ t : Fin r', t.val < s →
                  0 ≤ (U.val * D) 0 (piv' t).succ ∧
                  (U.val * D) 0 (piv' t).succ < H' (Fin.castLE hr' t) (piv' t)) := by
            intro s
            induction s with
            | zero =>
              intro _
              exact ⟨1, by simp only [Units.val_one, Matrix.one_mul, hD00],
                fun _ _ => by simp only [Units.val_one, Matrix.one_mul],
                fun _ h => by omega⟩
            | succ s ih_s =>
              intro hs
              rcases ih_s (Nat.le_of_succ_le hs) with ⟨U, h00, hbot, hprev⟩
              let t₀ : Fin r' := ⟨s, hs⟩
              let rowIdx : Fin m' := Fin.castLE hr' t₀
              have hne : (0 : Fin (m' + 1)) ≠ rowIdx.succ := (Fin.succ_ne_zero rowIdx).symm
              let pivVal : ℤ := H' rowIdx (piv' t₀)
              have hpiv_pos : 1 ≤ pivVal := (hrows' t₀).left
              let q : ℤ := (U.val * D) 0 (piv' t₀).succ / pivVal
              let U' := shearUnit (R := ℤ) hne (-q) * U
              refine ⟨U', ?_, ?_, ?_⟩
              · simp only [U', Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply, ↓reduceIte]
                rw [h00, hbot rowIdx 0, hDcol0 rowIdx, mul_zero, add_zero]
              · intro i j
                simp only [U', Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply,
                  Fin.succ_ne_zero, ↓reduceIte]
                exact hbot i j
              · intro t ht
                simp only [U', Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply, ↓reduceIte]
                rw [hbot rowIdx (piv' t).succ, hDsub rowIdx (piv' t)]
                by_cases hts : t.val < s
                · have hlt_piv : piv' t < piv' t₀ := hmono' (Fin.mk_lt_mk.mpr hts)
                  have hz : H' rowIdx (piv' t) = 0 := (hrows' t₀).right.left (piv' t) hlt_piv
                  rw [hz, mul_zero, add_zero]
                  exact hprev t hts
                · have ht_eq : t = t₀ := Fin.ext (by simp only [t₀]; omega)
                  rw [ht_eq]
                  have heq : (U.val * D) 0 (piv' t₀).succ + (-q) * H' rowIdx (piv' t₀) =
                      (U.val * D) 0 (piv' t₀).succ % pivVal := by
                    have hdiv := Int.mul_ediv_add_emod ((U.val * D) 0 (piv' t₀).succ) pivVal
                    change (U.val * D) 0 (piv' t₀).succ + (-q) * pivVal = _
                    dsimp only [q]
                    linear_combination -hdiv
                  rw [heq]
                  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
          rcases hstep r' (le_refl r') with ⟨U, h00, hbot, hprev⟩
          exact ⟨U, h00, hbot, fun t => hprev t t.isLt⟩
        rcases hreduce with ⟨U₅, hH00, hHbot, hHred⟩
        let H := U₅.val * D
        let Ufinal := U₅ * blockExtendUnit Usub * U₄ * U₃
        have hUfinal : Ufinal.val * A = H := by
          simp only [Ufinal, H, D, C, B, Units.val_mul, Matrix.mul_assoc]
        let piv : Fin (r' + 1) → Fin (n + 1) := Fin.cases 0 (fun t => (piv' t).succ)
        have hmono : StrictMono piv := by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact (lt_irrefl _ hab).elim
            | succ b' => exact Fin.succ_pos (piv' b')
          | succ a' =>
            induction b using Fin.cases with
            | zero => exact (Nat.not_lt_zero _ hab).elim
            | succ b' => exact Fin.succ_lt_succ_iff.mpr (hmono' (Fin.succ_lt_succ_iff.mp hab))
        refine ⟨H, ⟨r' + 1, Nat.succ_le_succ hr', piv, hmono, ?_, ?_⟩, Ufinal, hUfinal⟩
        · intro t
          induction t using Fin.cases with
          | zero =>
            refine ⟨by change 1 ≤ (U₅.val * D) 0 0; rw [hH00]; omega,
              fun j hj => (Nat.not_lt_zero j.val hj).elim,
              fun k hk => (Nat.not_lt_zero k.val hk).elim⟩
          | succ t' =>
            rcases hrows' t' with ⟨hpos, hleft, habove⟩
            refine ⟨by change 1 ≤ (U₅.val * D) (Fin.castLE hr' t').succ (piv' t').succ
                       rw [hHbot, hDsub]; exact hpos, ?_, ?_⟩
            · intro j hj
              induction j using Fin.cases with
              | zero =>
                change (U₅.val * D) (Fin.castLE hr' t').succ 0 = 0
                rw [hHbot, hDcol0]
              | succ j' =>
                change (U₅.val * D) (Fin.castLE hr' t').succ j'.succ = 0
                rw [hHbot, hDsub]
                exact hleft j' (Fin.succ_lt_succ_iff.mp hj)
            · intro k hk
              induction k using Fin.cases with
              | zero =>
                change 0 ≤ (U₅.val * D) 0 (piv' t').succ ∧
                    (U₅.val * D) 0 (piv' t').succ <
                      (U₅.val * D) (Fin.castLE hr' t').succ (piv' t').succ
                rw [hHbot, hDsub]
                exact hHred t'
              | succ k' =>
                change 0 ≤ (U₅.val * D) (Fin.castLE hr' k').succ (piv' t').succ ∧
                    (U₅.val * D) (Fin.castLE hr' k').succ (piv' t').succ <
                      (U₅.val * D) (Fin.castLE hr' t').succ (piv' t').succ
                rw [hHbot, hDsub, hHbot, hDsub]
                exact habove k' (Fin.succ_lt_succ_iff.mp hk)
        · intro i hi j
          induction i using Fin.cases with
          | zero => simp only [Fin.val_zero] at hi; omega
          | succ i' =>
            dsimp only [H]
            rw [hHbot]
            induction j using Fin.cases with
            | zero => exact hDcol0 i'
            | succ j' =>
              rw [hDsub]
              exact hzero' i' (Nat.le_of_succ_le_succ hi) j'

private theorem hermite_rowSpan_mem_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℤ}
    {r : ℕ} {hr : r ≤ m}
    (hzero : ∀ (i : Fin m), r ≤ i.val → ∀ j : Fin n, H i j = 0)
    (v : Fin n → ℤ) :
    v ∈ Submodule.span ℤ (Set.range (fun i : Fin m => H i)) ↔
      ∃ α : Fin r → ℤ, v = ∑ t : Fin r, α t • H (Fin.castLE hr t) := by
  constructor
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨fun t => c (Fin.castLE hr t), ?_⟩
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h =>
        Fin.ext (by simpa only [Fin.ext_iff, Fin.val_castLE] using h))]
    · intro i _ hi
      have hge : r ≤ i.val := by
        by_contra hlt
        exact hi (Finset.mem_image.mpr
          ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hzero i hge j, mul_zero]
  · rintro ⟨α, rfl⟩
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hr t, rfl⟩)

private theorem hermite_int_unique_of_rowSpan {m n : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin n) ℤ)
    (h₁ : IsIntHermiteRowForm H₁) (h₂ : IsIntHermiteRowForm H₂)
    (hspan : Submodule.span ℤ (Set.range (fun i : Fin m => H₁ i)) =
      Submodule.span ℤ (Set.range (fun i : Fin m => H₂ i))) : H₁ = H₂ := by
  rcases h₁ with ⟨r₁, hr₁, piv₁, hmono₁, hrows₁, hzero₁⟩
  rcases h₂ with ⟨r₂, hr₂, piv₂, hmono₂, hrows₂, hzero₂⟩
  -- For any HNF matrix, `j ∈ Set.range piv ↔ ∃ v ∈ rowSpan, (∀ c < j, v c = 0) ∧ v j ≠ 0`
  have hpiv_char : ∀ {H : Matrix (Fin m) (Fin n) ℤ} {r : ℕ} {hr : r ≤ m} {piv : Fin r → Fin n},
      StrictMono piv →
      (∀ t : Fin r, 1 ≤ H (Fin.castLE hr t) (piv t) ∧
        (∀ j : Fin n, j < piv t → H (Fin.castLE hr t) j = 0) ∧
        ∀ k : Fin r, k < t → 0 ≤ H (Fin.castLE hr k) (piv t) ∧
          H (Fin.castLE hr k) (piv t) < H (Fin.castLE hr t) (piv t)) →
      (∀ (i : Fin m), r ≤ i.val → ∀ j : Fin n, H i j = 0) →
      ∀ j : Fin n, j ∈ Set.range piv ↔
        ∃ v ∈ Submodule.span ℤ (Set.range (fun i : Fin m => H i)),
          (∀ c : Fin n, c < j → v c = 0) ∧ v j ≠ 0 := by
    intro H r hr piv hmono hrows hzero j
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨H (Fin.castLE hr t), Submodule.subset_span ⟨Fin.castLE hr t, rfl⟩,
        (hrows t).right.left, by have := (hrows t).left; omega⟩
    · rintro ⟨v, hv, hltz, hvj⟩
      rcases (hermite_rowSpan_mem_iff hzero v).mp hv with ⟨α, hv_eq⟩
      rw [hv_eq] at hltz hvj
      have hex_nz : ∃ t : Fin r, α t ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hvj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hall, zero_mul,
          Finset.sum_const_zero]
      have hfind : ∃ k : ℕ, ∃ hk : k < r, α ⟨k, hk⟩ ≠ 0 := by
        rcases hex_nz with ⟨t, ht⟩; exact ⟨t.val, t.isLt, ht⟩
      let k0 : ℕ := Nat.find hfind
      rcases Nat.find_spec hfind with ⟨hk0, hα0⟩
      let t0 : Fin r := ⟨k0, hk0⟩
      have hα_lt : ∀ t : Fin r, t < t0 → α t = 0 := by
        intro t ht
        by_contra hnz
        exact Nat.find_min hfind ht ⟨t.isLt, hnz⟩
      have heval_t0 : (∑ t : Fin r, α t • H (Fin.castLE hr t)) (piv t0) =
          α t0 * H (Fin.castLE hr t0) (piv t0) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single t0]
        · intro t _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hα_lt t hlt, zero_mul]
          · rw [(hrows t).right.left (piv t0) (hmono hgt), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hne_t0 : (∑ t : Fin r, α t • H (Fin.castLE hr t)) (piv t0) ≠ 0 := by
        rw [heval_t0]
        exact mul_ne_zero hα0 (by have := (hrows t0).left; omega)
      have hj_le : j ≤ piv t0 := by
        by_contra hgt
        exact hne_t0 (hltz (piv t0) (lt_of_not_ge hgt))
      have hpt0_le : piv t0 ≤ j := by
        by_contra hgt
        have hlt : j < piv t0 := lt_of_not_ge hgt
        apply hvj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : t < t0
        · rw [hα_lt t ht, zero_mul]
        · have hle : t0 ≤ t := le_of_not_gt ht
          rw [(hrows t).right.left j (lt_of_lt_of_le hlt (hmono.monotone hle)), mul_zero]
      exact ⟨t0, le_antisymm hpt0_le hj_le⟩
  have hrange : Set.range piv₁ = Set.range piv₂ := by
    ext j
    rw [hpiv_char hmono₁ hrows₁ hzero₁, hpiv_char hmono₂ hrows₂ hzero₂, hspan]
  -- Two `StrictMono` maps from `Fin r₁`, `Fin r₂` with equal range must have `r₁ = r₂` and agree
  have hr_eq : r₁ = r₂ := by
    have hc1 : (Finset.univ.image piv₁).card = r₁ := by
      rw [Finset.card_image_of_injective _ hmono₁.injective, Finset.card_fin]
    have hc2 : (Finset.univ.image piv₂).card = r₂ := by
      rw [Finset.card_image_of_injective _ hmono₂.injective, Finset.card_fin]
    have himg : Finset.univ.image piv₁ = Finset.univ.image piv₂ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hrange j
    rw [himg] at hc1
    omega
  subst hr_eq
  have hpiv_eq : piv₁ = piv₂ := by
    funext t
    have hfin : ∀ k : ℕ, (hk : k < r₁) → piv₁ ⟨k, hk⟩ = piv₂ ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have h1mem : piv₁ ⟨k, hk⟩ ∈ Set.range piv₂ := by
          rw [← hrange]; exact ⟨⟨k, hk⟩, rfl⟩
        rcases h1mem with ⟨s₂, hs₂⟩
        have h2mem : piv₂ ⟨k, hk⟩ ∈ Set.range piv₁ := by
          rw [hrange]; exact ⟨⟨k, hk⟩, rfl⟩
        rcases h2mem with ⟨s₁, hs₁⟩
        have hs₂_ge : k ≤ s₂.val := by
          by_contra hlt
          have hlt' : s₂.val < k := Nat.lt_of_not_ge hlt
          have heq := ih s₂.val hlt' s₂.isLt
          have : piv₁ ⟨s₂.val, s₂.isLt⟩ = piv₁ ⟨k, hk⟩ := by rw [heq, hs₂]
          exact ne_of_lt hlt' (congrArg Fin.val (hmono₁.injective this))
        have hs₁_ge : k ≤ s₁.val := by
          by_contra hlt
          have hlt' : s₁.val < k := Nat.lt_of_not_ge hlt
          have heq := ih s₁.val hlt' s₁.isLt
          have : piv₂ ⟨s₁.val, s₁.isLt⟩ = piv₂ ⟨k, hk⟩ := by rw [← heq, hs₁]
          exact ne_of_lt hlt' (congrArg Fin.val (hmono₂.injective this))
        have hle1 : piv₂ ⟨k, hk⟩ ≤ piv₁ ⟨k, hk⟩ := by
          rw [← hs₂]; exact hmono₂.monotone (Fin.mk_le_mk.mpr hs₂_ge)
        have hle2 : piv₁ ⟨k, hk⟩ ≤ piv₂ ⟨k, hk⟩ := by
          rw [← hs₁]; exact hmono₁.monotone (Fin.mk_le_mk.mpr hs₁_ge)
        exact le_antisymm hle2 hle1
    exact hfin t.val t.isLt
  subst hpiv_eq
  -- For any Hermite matrix `H` with pivot columns `piv₁` and `v ∈ rowSpan H` vanishing on
  -- `< piv₁ t`, `v = ∑ s ≥ t, β s • H s`
  have htail_rep : ∀ (H : Matrix (Fin m) (Fin n) ℤ) (hr : r₁ ≤ m),
      (∀ t : Fin r₁, 1 ≤ H (Fin.castLE hr t) (piv₁ t) ∧
        (∀ j : Fin n, j < piv₁ t → H (Fin.castLE hr t) j = 0)) →
      (∀ (i : Fin m), r₁ ≤ i.val → ∀ j : Fin n, H i j = 0) →
      ∀ (t : Fin r₁) (v : Fin n → ℤ),
        v ∈ Submodule.span ℤ (Set.range (fun i : Fin m => H i)) →
        (∀ c : Fin n, c < piv₁ t → v c = 0) →
        ∃ β : Fin r₁ → ℤ, (∀ s : Fin r₁, s < t → β s = 0) ∧
          v = ∑ s : Fin r₁, β s • H (Fin.castLE hr s) := by
    intro H hr hrows hzero t v hv hlt
    rcases (hermite_rowSpan_mem_iff hzero v).mp hv with ⟨β, hv_eq⟩
    rw [hv_eq] at hlt
    refine ⟨β, ?_, hv_eq⟩
    intro s hs
    have hzero_lt : ∀ k : ℕ, (hk : k < r₁) → k < t.val → β ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk hkt
        have heval : (∑ u : Fin r₁, β u • H (Fin.castLE hr u)) (piv₁ ⟨k, hk⟩) = 0 :=
          hlt (piv₁ ⟨k, hk⟩) (hmono₁ (Fin.mk_lt_mk.mpr hkt))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
        rw [Finset.sum_eq_single ⟨k, hk⟩] at heval
        · exact (mul_eq_zero.mp heval).resolve_right (by have := (hrows ⟨k, hk⟩).left; omega)
        · intro u _ hne
          rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
          · rw [ih u.val hlt_u u.isLt (lt_trans hlt_u hkt), zero_mul]
          · rw [(hrows u).right (piv₁ ⟨k, hk⟩) (hmono₁ hgt_u), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    exact hzero_lt s.val s.isLt hs
  -- Pivot diagonal values match
  have hpiv_val_eq : ∀ t : Fin r₁, H₁ (Fin.castLE hr₁ t) (piv₁ t) =
      H₂ (Fin.castLE hr₂ t) (piv₁ t) := by
    have hdvd_dir : ∀ (Ha Hb : Matrix (Fin m) (Fin n) ℤ) (hra hrb : r₁ ≤ m),
        Submodule.span ℤ (Set.range (fun i : Fin m => Ha i)) =
          Submodule.span ℤ (Set.range (fun i : Fin m => Hb i)) →
        (∀ t : Fin r₁, 1 ≤ Ha (Fin.castLE hra t) (piv₁ t) ∧
          (∀ j : Fin n, j < piv₁ t → Ha (Fin.castLE hra t) j = 0)) →
        (∀ t : Fin r₁, 1 ≤ Hb (Fin.castLE hrb t) (piv₁ t) ∧
          (∀ j : Fin n, j < piv₁ t → Hb (Fin.castLE hrb t) j = 0)) →
        (∀ (i : Fin m), r₁ ≤ i.val → ∀ j : Fin n, Hb i j = 0) →
        ∀ t : Fin r₁, Hb (Fin.castLE hrb t) (piv₁ t) ∣ Ha (Fin.castLE hra t) (piv₁ t) := by
      intro Ha Hb hra hrb hsp hrowA hrowB hzeroB t
      have hainb : Ha (Fin.castLE hra t) ∈
          Submodule.span ℤ (Set.range (fun i : Fin m => Hb i)) := by
        rw [← hsp]; exact Submodule.subset_span ⟨Fin.castLE hra t, rfl⟩
      rcases htail_rep Hb hrb hrowB hzeroB t _ hainb (hrowA t).right with ⟨β, hβlt, hβeq⟩
      refine ⟨β t, ?_⟩
      have hev := congrFun hβeq (piv₁ t)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
      rw [Finset.sum_eq_single t] at hev
      · rw [mul_comm]; exact hev
      · intro u _ hne
        rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
        · rw [hβlt u hlt_u, zero_mul]
        · rw [(hrowB u).right (piv₁ t) (hmono₁ hgt_u), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro t
    have h1' := fun u => And.intro (hrows₁ u).left (hrows₁ u).right.left
    have h2' := fun u => And.intro (hrows₂ u).left (hrows₂ u).right.left
    exact Int.dvd_antisymm (by have := (hrows₁ t).left; omega) (by have := (hrows₂ t).left; omega)
      (hdvd_dir H₂ H₁ hr₂ hr₁ hspan.symm h2' h1' hzero₁ t)
      (hdvd_dir H₁ H₂ hr₁ hr₂ hspan h1' h2' hzero₂ t)
  -- Full rows match via upward-reduction squeeze
  ext i j
  by_cases hi : i.val < r₁
  · let t : Fin r₁ := ⟨i.val, hi⟩
    have hdiff_mem : H₁ (Fin.castLE hr₁ t) - H₂ (Fin.castLE hr₂ t) ∈
        Submodule.span ℤ (Set.range (fun k : Fin m => H₂ k)) :=
      Submodule.sub_mem _ (by rw [← hspan]; exact Submodule.subset_span ⟨Fin.castLE hr₁ t, rfl⟩)
        (Submodule.subset_span ⟨Fin.castLE hr₂ t, rfl⟩)
    have hdiff_lt : ∀ c : Fin n, c < piv₁ t →
        (H₁ (Fin.castLE hr₁ t) - H₂ (Fin.castLE hr₂ t)) c = 0 := fun c hc => by
      simp only [Pi.sub_apply, (hrows₁ t).right.left c hc, (hrows₂ t).right.left c hc, sub_self]
    rcases htail_rep H₂ hr₂ (fun u => ⟨(hrows₂ u).left, (hrows₂ u).right.left⟩) hzero₂ t _
        hdiff_mem hdiff_lt with ⟨β, hβlt, hβeq⟩
    have hβ_zero : ∀ s : Fin r₁, β s = 0 := by
      intro s
      have hall : ∀ k : ℕ, (hk : k < r₁) → β ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          let u : Fin r₁ := ⟨k, hk⟩
          by_cases hut : u < t
          · exact hβlt u hut
          · have hev := congrFun hβeq (piv₁ u)
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
            rw [Finset.sum_eq_single u] at hev
            · by_cases hequ : u = t
              · have hβeq_ut : β ⟨k, hk⟩ = β t := congrArg β hequ
                rw [hequ, hpiv_val_eq t, sub_self] at hev
                rw [hβeq_ut]
                exact (mul_eq_zero.mp hev.symm).resolve_right (by have := (hrows₂ t).left; omega)
              · have htu : t < u := lt_of_le_of_ne (le_of_not_gt hut) (Ne.symm hequ)
                have hb1 := (hrows₁ u).right.right t htu
                have hb2 := (hrows₂ u).right.right t htu
                rw [hpiv_val_eq u] at hb1
                have hpos : 1 ≤ H₂ (Fin.castLE hr₂ u) (piv₁ u) := (hrows₂ u).left
                have hlt : |β u| * H₂ (Fin.castLE hr₂ u) (piv₁ u) <
                    1 * H₂ (Fin.castLE hr₂ u) (piv₁ u) := by
                  rw [one_mul]
                  conv_lhs =>
                    rw [← abs_of_nonneg (by omega : 0 ≤ H₂ (Fin.castLE hr₂ u) (piv₁ u)),
                      ← abs_mul, ← hev]
                  rw [abs_lt]
                  omega
                have h1 := abs_lt.mp (lt_of_mul_lt_mul_right hlt (by omega))
                exact show β u = 0 by omega
            · intro w _ hne
              rcases lt_or_gt_of_ne hne with hlt_w | hgt_w
              · rw [ih w.val hlt_w w.isLt, zero_mul]
              · rw [(hrows₂ w).right.left (piv₁ u) (hmono₁ hgt_w), mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
      exact hall s.val s.isLt
    have hrowEq : H₁ (Fin.castLE hr₁ t) = H₂ (Fin.castLE hr₂ t) :=
      sub_eq_zero.mp (hβeq.trans (Finset.sum_eq_zero fun s _ => by rw [hβ_zero s, zero_smul]))
    rw [show i = Fin.castLE hr₁ t from Fin.ext rfl]
    exact congrFun hrowEq j
  · have hge : r₁ ≤ i.val := Nat.le_of_not_lt hi
    rw [hzero₁ i hge j, hzero₂ i hge j]

/-- Two integer Hermite row-echelon matrices are equal if and only if they generate the same
`ℤ`-row lattice. -/
theorem isIntHermiteRowForm_eq_iff_rowSpan_eq {m n : ℕ} {H₁ H₂ : Matrix (Fin m) (Fin n) ℤ}
    (h₁ : IsIntHermiteRowForm H₁) (h₂ : IsIntHermiteRowForm H₂) :
    H₁ = H₂ ↔
      Submodule.span ℤ (Set.range (fun i : Fin m => H₁ i)) =
        Submodule.span ℤ (Set.range (fun i : Fin m => H₂ i)) :=
  ⟨fun h => by subst h; rfl, hermite_int_unique_of_rowSpan H₁ H₂ h₁ h₂⟩

/-- C. Hermite's (1851) strictly unique integer row-echelon normal form (`∃!`). -/
theorem hermite_normal_form_int_existsUnique {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃! H : Matrix (Fin m) (Fin n) ℤ,
      IsIntHermiteRowForm H ∧ ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, U.val * A = H := by
  rcases hermite_int_exists A with ⟨H, hH, U, hUA⟩
  refine ⟨H, ⟨hH, U, hUA⟩, ?_⟩
  rintro H' ⟨hH', U', hU'A⟩
  refine (isIntHermiteRowForm_eq_iff_rowSpan_eq hH' hH).mpr ?_
  rw [← hU'A, ← hUA, hermite_rowSpan_unit_mul, hermite_rowSpan_unit_mul]

/-! #### Non-Euclidean PID Smith Normal Form (`smith_normal_form_pid`) -/

/-- Rectangular Smith diagonal matrix of shape `m × n`, rank `r`, and diagonal `d : Fin r → R`. -/
@[expose] def smithDiagMatrix {R : Type u} [Zero R] (m n r : ℕ) (d : Fin r → R) :
    Matrix (Fin m) (Fin n) R :=
  fun i j => if h : i.val = j.val ∧ i.val < r then d ⟨i.val, h.right⟩ else 0

/-- Valid Smith invariant-factor sequence (`r ≤ min m n`, nonzero, `d_0 ∣ ⋯ ∣ d_{r-1}`). -/
@[expose] def IsSmithFactorSeq {R : Type u} [CommRing R] (m n r : ℕ) (d : Fin r → R) : Prop :=
  r ≤ min m n ∧
    (∀ i : Fin r, d i ≠ 0) ∧
    ∀ (i j : Fin r), i ≤ j → d i ∣ d j

/-- Unimodular two-sided `GL` equivalence over `R`. -/
@[expose] def IsUnimodularEquiv {R : Type u} [CommRing R] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (U : (Matrix (Fin m) (Fin m) R)ˣ) (V : (Matrix (Fin n) (Fin n) R)ˣ),
    U.val * A * V.val = B

private theorem isUnimodularEquiv_refl {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : IsUnimodularEquiv A A :=
  ⟨1, 1, by simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]⟩

private theorem isUnimodularEquiv_trans {R : Type u} [CommRing R] {m n : ℕ}
    {A B C : Matrix (Fin m) (Fin n) R} (h₁ : IsUnimodularEquiv A B) (h₂ : IsUnimodularEquiv B C) :
    IsUnimodularEquiv A C := by
  rcases h₁ with ⟨U₁, V₁, h₁⟩
  rcases h₂ with ⟨U₂, V₂, h₂⟩
  refine ⟨U₂ * U₁, V₁ * V₂, ?_⟩
  simp only [Units.val_mul]
  calc U₂.val * U₁.val * A * (V₁.val * V₂.val)
      = U₂.val * (U₁.val * A * V₁.val) * V₂.val := by simp only [Matrix.mul_assoc]
    _ = U₂.val * B * V₂.val := by rw [h₁]
    _ = C := h₂

private theorem pid_bezout_pair {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {a b : R} (ha : a ≠ 0) :
    ∃ (g u v a' b' : R), g ≠ 0 ∧ u * a + v * b = g ∧ a = a' * g ∧ b = b' * g ∧
      u * a' + v * b' = 1 ∧ Ideal.span {a} ≤ Ideal.span {g} ∧ g ∣ b := by
  let I : Ideal R := Ideal.span ({a, b} : Set R)
  let g : R := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have haI : a ∈ Ideal.span {g} := by
    rw [← hI]; exact Ideal.subset_span (Set.mem_insert a _)
  have hbI : b ∈ Ideal.span {g} := by
    rw [← hI]; exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hg_dvd_a : g ∣ a := Ideal.mem_span_singleton.mp haI
  have hg_dvd_b : g ∣ b := Ideal.mem_span_singleton.mp hbI
  have hg_ne : g ≠ 0 := by
    intro hg0; rw [hg0, zero_dvd_iff] at hg_dvd_a; exact ha hg_dvd_a
  rcases hg_dvd_a with ⟨a', ha'⟩
  rcases hg_dvd_b with ⟨b', hb'⟩
  have hgI : g ∈ Ideal.span ({a, b} : Set R) := by
    change g ∈ I
    rw [hI]; exact Ideal.subset_span (Set.mem_singleton g)
  rw [Ideal.mem_span_pair] at hgI
  rcases hgI with ⟨u, v, huv⟩
  have hdet : u * a' + v * b' = 1 := by
    apply mul_right_cancel₀ hg_ne
    calc (u * a' + v * b') * g = u * (g * a') + v * (g * b') := by ring
      _ = u * a + v * b := by rw [← ha', ← hb']
      _ = g := huv
      _ = 1 * g := (one_mul g).symm
  refine ⟨g, u, v, a', b', hg_ne, huv, by rw [ha', mul_comm], by rw [hb', mul_comm], hdet,
    Ideal.span_singleton_le_span_singleton.mpr ⟨a', ha'⟩, ⟨b', hb'⟩⟩

/-- Smith normal form over arbitrary (not necessarily Euclidean) principal ideal domains, via
Noetherian ascending-chain stabilization and `SL_2(R)` Bézout rotations. -/
theorem smith_normal_form_pid {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ (r : ℕ) (d : Fin r → R),
      IsSmithFactorSeq m n r d ∧ IsUnimodularEquiv A (smithDiagMatrix m n r d) := by
  induction m generalizing n with
  | zero =>
    refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      1, 1, ?_⟩
    ext i; exact Fin.elim0 i
  | succ m' ih =>
    cases n with
    | zero =>
      refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        1, 1, ?_⟩
      ext _ j; exact Fin.elim0 j
    | succ n' =>
      by_cases hA0 : A = 0
      · subst hA0
        refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
          1, 1, ?_⟩
        ext i j
        simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply,
          smithDiagMatrix, Nat.not_lt_zero, and_false, ↓reduceDIte]
      · classical
        have hnz : ∃ (i : Fin (m' + 1)) (j : Fin (n' + 1)), A i j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hA0 (Matrix.ext hall)
        let ℐ : Set (Ideal R) := {I | ∃ (T : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R)
            (i : Fin (m' + 1)) (j : Fin (n' + 1)),
          IsUnimodularEquiv A T ∧ T i j ≠ 0 ∧ I = Ideal.span {T i j}}
        have hℐ_ne : ℐ.Nonempty := by
          rcases hnz with ⟨i, j, hij⟩
          exact ⟨Ideal.span {A i j}, A, i, j, isUnimodularEquiv_refl A, hij, rfl⟩
        rcases set_has_maximal_iff_noetherian.mpr inferInstance ℐ hℐ_ne with
          ⟨I₀, ⟨T₀, i₀, j₀, hAT₀, hT₀nz, rfl⟩, hI₀max⟩
        -- Move `(i₀, j₀)` to `(0, 0)`
        let S := (swapUnit (R := R) 0 i₀).val * T₀ * (swapUnit (R := R) 0 j₀).val
        have hAS : IsUnimodularEquiv A S :=
          isUnimodularEquiv_trans hAT₀ ⟨swapUnit 0 i₀, swapUnit 0 j₀, rfl⟩
        have hS00_eq : S 0 0 = T₀ i₀ j₀ := by
          dsimp only [S]
          rw [mul_swapUnit_apply (R := R), swapUnit_mul_apply (R := R), Equiv.swap_apply_left,
            Equiv.swap_apply_left]
        have hS00_nz : S 0 0 ≠ 0 := by rw [hS00_eq]; exact hT₀nz
        have hSmax : ∀ {T : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R}
            (i : Fin (m' + 1)) (j : Fin (n' + 1)),
            IsUnimodularEquiv A T → T i j ≠ 0 →
            Ideal.span {S 0 0} ≤ Ideal.span {T i j} →
            Ideal.span {S 0 0} = Ideal.span {T i j} := by
          intro T i j hAT hTnz hle
          rw [hS00_eq] at hle ⊢
          by_contra hne
          exact hI₀max (Ideal.span {T i j}) ⟨T, i, j, hAT, hTnz, rfl⟩ (lt_of_le_of_ne hle hne)
        -- Row divisibility: `S 0 0 ∣ S i 0`
        have hrow_dvd : ∀ i : Fin (m' + 1), S 0 0 ∣ S i 0 := by
          intro i
          by_cases hi : i = 0
          · subst hi; exact dvd_refl _
          · rcases pid_bezout_pair (a := S 0 0) (b := S i 0) hS00_nz with
              ⟨g, u, v, a', b', hgnz, hlin, _, _, hdet, hle, hgdvd⟩
            have hdet' : u * a' - v * (-b') = 1 := by linear_combination hdet
            let B := bezoutUnit (R := R) (Ne.symm hi) u v (-b') a' hdet'
            let T := B.val * S
            have hAT : IsUnimodularEquiv A T :=
              isUnimodularEquiv_trans hAS ⟨B, 1, by simp only [T, Units.val_one, Matrix.mul_one]⟩
            have hT00 : T 0 0 = g := by
              simp only [T, B, bezoutUnit_mul_apply_left]; exact hlin
            have heq := hSmax 0 0 hAT (by rw [hT00]; exact hgnz) (by rw [hT00]; exact hle)
            rw [hT00] at heq
            have hS_dvd_g : S 0 0 ∣ g :=
              Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)
            exact dvd_trans hS_dvd_g hgdvd
        -- Clear column `0` below row `0`
        rcases clear_col0_below S (fun i => hrow_dvd i.succ) with ⟨U₁, hS₁row0_eq, hS₁col0⟩
        let S₁ := U₁.val * S
        have hS₁00 : S₁ 0 0 = S 0 0 := hS₁row0_eq 0
        have hAS₁ : IsUnimodularEquiv A S₁ :=
          isUnimodularEquiv_trans hAS ⟨U₁, 1, by simp only [S₁, Units.val_one, Matrix.mul_one]⟩
        -- Column divisibility: `S 0 0 ∣ S₁ 0 j` (using `S₁ 0 0 = S 0 0`)
        have hcol_dvd_of_equiv : ∀ {M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R},
            IsUnimodularEquiv A M → M 0 0 = S 0 0 →
            ∀ j : Fin (n' + 1), S 0 0 ∣ M 0 j := by
          intro M hAM hM00 j
          by_cases hj : j = 0
          · subst hj; rw [hM00]
          · rcases pid_bezout_pair (a := S 0 0) (b := M 0 j) hS00_nz with
              ⟨g, u, v, a', b', hgnz, hlin, _, _, hdet, hle, hgdvd⟩
            have hdet' : u * a' - v * (-b') = 1 := by linear_combination hdet
            let V := bezoutUnit (R := R) (Ne.symm hj) u (-b') v a' (by linear_combination hdet')
            let T := M * V.val
            have hAT : IsUnimodularEquiv A T :=
              isUnimodularEquiv_trans hAM ⟨1, V, by simp only [T, Units.val_one, Matrix.one_mul]⟩
            have hT00 : T 0 0 = g := by
              have hmul := mul_bezoutUnit_transpose_apply (R := R) (Ne.symm hj) u v (-b') a' hdet'
                M 0
              simpa only [T, V, hM00, hlin] using hmul
            have heq := hSmax 0 0 hAT (by rw [hT00]; exact hgnz) (by rw [hT00]; exact hle)
            rw [hT00] at heq
            exact dvd_trans (Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)) hgdvd
        have hS₁row0_dvd : ∀ j : Fin (n' + 1), S 0 0 ∣ S₁ 0 j := hcol_dvd_of_equiv hAS₁ hS₁00
        -- Clear row `0` to the right of `(0, 0)` while keeping column `0` zero below row `0`
        rcases clear_col0_below S₁ᵀ (fun j => by
            change S₁ 0 0 ∣ S₁ 0 j.succ
            rw [hS₁00]; exact hS₁row0_dvd j.succ) with ⟨U_row, hU_row0, hU_col0⟩
        let V₁ : (Matrix (Fin (n' + 1)) (Fin (n' + 1)) R)ˣ :=
          ⟨U_row.valᵀ, U_row⁻¹.valᵀ,
            by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
            by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
        have hSV_apply : ∀ i j, (S₁ * V₁.val) i j = (U_row.val * S₁ᵀ) j i := fun i j => by
          change (S₁ * U_row.valᵀ) i j = _
          rw [← Matrix.transpose_apply (U_row.val * S₁ᵀ), Matrix.transpose_mul,
            Matrix.transpose_transpose]
        have hS₂00 : (S₁ * V₁.val) 0 0 = S 0 0 := (hSV_apply 0 0).trans ((hU_row0 0).trans hS₁00)
        have hS₂col0 : ∀ i : Fin m', (S₁ * V₁.val) i.succ 0 = 0 := fun i =>
          (hSV_apply i.succ 0).trans ((hU_row0 i.succ).trans (hS₁col0 i))
        have hS₂row0 : ∀ j : Fin n', (S₁ * V₁.val) 0 j.succ = 0 := fun j =>
          (hSV_apply 0 j.succ).trans (hU_col0 j)
        let S₂ := S₁ * V₁.val
        have hAS₂ : IsUnimodularEquiv A S₂ :=
          isUnimodularEquiv_trans hAS₁ ⟨1, V₁, by simp only [S₂, Units.val_one, Matrix.one_mul]⟩
        -- Every lower-right entry `S₂ i.succ j.succ` is divisible by `S 0 0`
        have hsub_dvd : ∀ (i : Fin m') (j : Fin n'), S 0 0 ∣ S₂ i.succ j.succ := by
          intro i j
          let Uadd := shearUnit (R := R) (Fin.succ_ne_zero i).symm 1
          let M := Uadd.val * S₂
          have hAM : IsUnimodularEquiv A M :=
            isUnimodularEquiv_trans hAS₂ ⟨Uadd, 1, by simp only [M, Units.val_one, Matrix.mul_one]⟩
          have hM00 : M 0 0 = S 0 0 := by
            simp only [M, Uadd, shearUnit_mul_apply, ↓reduceIte]
            dsimp only [S₂]
            rw [hS₂00, hS₂col0 i, mul_zero, add_zero]
          have hM0j : M 0 j.succ = S₂ i.succ j.succ := by
            simp only [M, Uadd, shearUnit_mul_apply, ↓reduceIte, one_mul]
            dsimp only [S₂]
            rw [hS₂row0 j, zero_add]
          rw [← hM0j]
          exact hcol_dvd_of_equiv hAM hM00 j.succ
        -- Apply IH to the lower-right `m' × n'` block
        let B : Matrix (Fin m') (Fin n') R := fun i j => S₂ i.succ j.succ
        rcases ih B with ⟨r', d', ⟨hr'le, hd'nz, hd'dvd⟩, ⟨Usub, Vsub, hUVB⟩⟩
        let d : Fin (r' + 1) → R := Fin.cases (S 0 0) d'
        have hd_dvd_B : ∀ (i : Fin m') (j : Fin n'), S 0 0 ∣ (Usub.val * B * Vsub.val) i j := by
          intro i j
          simp only [Matrix.mul_apply]
          refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
          refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hsub_dvd l k) _
        have hS00_dvd_d' : ∀ k : Fin r', S 0 0 ∣ d' k := by
          intro k
          have hk1 : k.val < m' := lt_of_lt_of_le k.isLt (le_trans hr'le (min_le_left _ _))
          have hk2 : k.val < n' := lt_of_lt_of_le k.isLt (le_trans hr'le (min_le_right _ _))
          have hentry := congrFun (congrFun hUVB ⟨k.val, hk1⟩) ⟨k.val, hk2⟩
          have hd_eq : smithDiagMatrix m' n' r' d' ⟨k.val, hk1⟩ ⟨k.val, hk2⟩ = d' k := by
            simp only [smithDiagMatrix, k.isLt, and_self, ↓reduceDIte]
          rw [← hd_eq, ← hentry]
          exact hd_dvd_B ⟨k.val, hk1⟩ ⟨k.val, hk2⟩
        refine ⟨r' + 1, d, ⟨?_, ?_, ?_⟩, ?_⟩
        · exact le_min (Nat.succ_le_succ (le_trans hr'le (min_le_left _ _)))
            (Nat.succ_le_succ (le_trans hr'le (min_le_right _ _)))
        · intro k
          exact Fin.cases hS00_nz hd'nz k
        · intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact dvd_refl _
            | succ j' => exact hS00_dvd_d' j'
          | succ i' =>
            induction j using Fin.cases with
            | zero => exact (Nat.not_lt_zero i'.val hij).elim
            | succ j' => exact hd'dvd i' j' (Fin.succ_le_succ_iff.mp hij)
        · refine isUnimodularEquiv_trans hAS₂ ⟨blockExtendUnit Usub, blockExtendUnit Vsub, ?_⟩
          ext i j
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero =>
              rw [(mul_blockExtendUnit_apply Vsub _).left 0,
                (blockExtendUnit_mul_apply Usub S₂).left 0]
              dsimp only [S₂]
              rw [hS₂00]
              simp only [smithDiagMatrix, Fin.val_zero, Nat.zero_lt_succ, and_self, ↓reduceDIte, d]
              rfl
            | succ j' =>
              rw [(mul_blockExtendUnit_apply Vsub _).right 0 j', Matrix.mul_apply]
              have hzero_row : ∀ k : Fin n', ((blockExtendUnit Usub).val * S₂) 0 k.succ = 0 :=
                fun k => by
                  rw [(blockExtendUnit_mul_apply Usub S₂).left k.succ]
                  exact hS₂row0 k
              simp only [Matrix.of_apply, hzero_row, zero_mul, Finset.sum_const_zero,
                smithDiagMatrix, Fin.val_zero, Fin.val_succ, Nat.zero_ne_add_one, false_and,
                ↓reduceDIte]
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              rw [(mul_blockExtendUnit_apply Vsub _).left i'.succ,
                (blockExtendUnit_mul_apply Usub S₂).right i' 0]
              have hzero_col : ∀ k : Fin m', S₂ k.succ 0 = 0 := fun k => hS₂col0 k
              simp only [Matrix.mul_apply, Matrix.of_apply, hzero_col, mul_zero,
                Finset.sum_const_zero, smithDiagMatrix, Fin.val_succ, Fin.val_zero,
                Nat.add_one_ne_zero, false_and, ↓reduceDIte]
            | succ j' =>
              rw [(mul_blockExtendUnit_apply Vsub _).right i'.succ j']
              have hmul : (Matrix.of (fun (a : Fin (m' + 1)) (b : Fin n') =>
                  ((blockExtendUnit Usub).val * S₂) a b.succ) *
                  Vsub.val) i'.succ j' = (Usub.val * B * Vsub.val) i' j' := by
                rw [Matrix.mul_apply, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Matrix.of_apply]
                rw [(blockExtendUnit_mul_apply Usub S₂).right i' k.succ]
                rfl
              rw [hmul, hUVB]
              simp only [smithDiagMatrix, Fin.val_succ, Nat.add_right_cancel_iff,
                Nat.add_lt_add_iff_right]
              by_cases h : i'.val = j'.val ∧ i'.val < r'
              · simp only [h]
                rfl
              · simp only [h]
                rfl

/-! ### 2. Complete structure theorem for finitely generated modules over every PID -/

/-- Valid PID invariant-factor chain: nonzero nonunits `d : Fin s → R` with `d_0 ∣ ⋯ ∣ d_{s-1}`. -/
@[expose] def IsPIDInvariantFactorSeq {R : Type u} [CommRing R] {s : ℕ} (d : Fin s → R) : Prop :=
  (∀ i : Fin s, d i ≠ 0 ∧ ¬ IsUnit (d i)) ∧
    ∀ i j : Fin s, i ≤ j → d i ∣ d j

/-- Valid PID elementary-divisor family: `(p i, e i)` with `Irreducible (p i)` and `1 ≤ e i`. -/
@[expose] def IsPIDElementaryDivisorSeq {R : Type u} [CommRing R] {t : ℕ}
    (pe : Fin t → R × ℕ) : Prop :=
  ∀ i : Fin t, Irreducible (pe i).fst ∧ 1 ≤ (pe i).snd

/-! #### Torsion separation (Betti rank uniqueness) and `κ_p`-slice dimension invariant -/

private theorem pid_torsion_prod_free_quot {R : Type u} [CommRing R] [IsDomain R]
    {β k : ℕ} {c : Fin k → R} (hc : ∀ i : Fin k, c i ≠ 0) :
    Submodule.torsion R ((Fin β → R) × (∀ i : Fin k, R ⧸ Ideal.span {c i})) =
      Submodule.prod ⊥ ⊤ := by
  ext ⟨v, w⟩
  simp only [Submodule.mem_torsion_iff, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
    and_true]
  constructor
  · rintro ⟨⟨a, ha⟩, haw⟩
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    have hv0 : a • v = 0 := congrArg Prod.fst haw
    funext i
    have hvi : a * v i = 0 := congrFun hv0 i
    exact (mul_eq_zero.mp hvi).resolve_left ha0
  · intro hv
    subst hv
    let P : R := ∏ i : Fin k, c i
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
    refine ⟨⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩, ?_⟩
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_zero, Prod.fst_zero]
    · funext i
      simp only [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
      induction w i using Quotient.inductionOn with
      | _ r =>
        change Ideal.Quotient.mk (Ideal.span {c i}) (P * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem c (Finset.mem_univ i)) r

private theorem pid_betti_and_torsion_equiv {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    {β₁ β₂ k₁ k₂ : ℕ} {c₁ : Fin k₁ → R} {c₂ : Fin k₂ → R}
    (hc₁ : ∀ i, c₁ i ≠ 0) (hc₂ : ∀ i, c₂ i ≠ 0)
    (e₁ : M ≃ₗ[R] (Fin β₁ → R) × (∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}))
    (e₂ : M ≃ₗ[R] (Fin β₂ → R) × (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i})) :
    β₁ = β₂ ∧
      Nonempty ((∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}) ≃ₗ[R]
        (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i})) := by
  let e := e₁.symm.trans e₂
  have htor_map : ∀ {b₁ b₂ l₁ l₂ : ℕ} {d₁ : Fin l₁ → R} {d₂ : Fin l₂ → R},
      (∀ i, d₁ i ≠ 0) → (∀ i, d₂ i ≠ 0) →
      ∀ (f : ((Fin b₁ → R) × (∀ i : Fin l₁, R ⧸ Ideal.span {d₁ i})) ≃ₗ[R]
        ((Fin b₂ → R) × (∀ i : Fin l₂, R ⧸ Ideal.span {d₂ i})))
        (w : ∀ i : Fin l₁, R ⧸ Ideal.span {d₁ i}),
      (f (0, w)).fst = 0 := by
    intro b₁ b₂ l₁ l₂ d₁ d₂ hd₁ hd₂ f w
    have hw : ((0 : Fin b₁ → R), w) ∈
        Submodule.torsion R ((Fin b₁ → R) × (∀ i : Fin l₁, R ⧸ Ideal.span {d₁ i})) := by
      rw [pid_torsion_prod_free_quot hd₁]
      exact ⟨rfl, trivial⟩
    rw [Submodule.mem_torsion_iff] at hw
    rcases hw with ⟨a, haw⟩
    have hew : f (0, w) ∈
        Submodule.torsion R ((Fin b₂ → R) × (∀ i : Fin l₂, R ⧸ Ideal.span {d₂ i})) := by
      rw [Submodule.mem_torsion_iff]
      refine ⟨a, ?_⟩
      change (a : R) • f (0, w) = 0
      rw [← f.map_smul]
      change f (a • (0, w)) = 0
      rw [haw, f.map_zero]
    rw [pid_torsion_prod_free_quot hd₂] at hew
    exact hew.left
  have htor_fst : ∀ w, (e (0, w)).fst = 0 := htor_map hc₁ hc₂ e
  have htor_symm_fst : ∀ w, (e.symm (0, w)).fst = 0 := htor_map hc₂ hc₁ e.symm
  have hfree : (Fin β₁ → R) ≃ₗ[R] (Fin β₂ → R) :=
    { toFun := fun v => (e (v, 0)).fst
      invFun := fun v => (e.symm (v, 0)).fst
      map_add' := fun u v => by
        have h : (u + v, (0 : ∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i})) = (u, 0) + (v, 0) :=
          Prod.ext rfl (add_zero 0).symm
        rw [h, e.map_add, Prod.fst_add]
      map_smul' := fun r v => by
        have h : (r • v, (0 : ∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i})) = r • (v, 0) :=
          Prod.ext rfl (smul_zero r).symm
        rw [h, e.map_smul, Prod.smul_fst, RingHom.id_apply]
      left_inv := fun v => by
        have hdecomp : e (v, 0) = ((e (v, 0)).fst, 0) + (0, (e (v, 0)).snd) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        have hback := congrArg (fun x => (e.symm x).fst) hdecomp
        rw [e.symm_apply_apply, e.symm.map_add, Prod.fst_add, htor_symm_fst, add_zero] at hback
        exact hback.symm
      right_inv := fun v => by
        have hdecomp : e.symm (v, 0) = ((e.symm (v, 0)).fst, 0) + (0, (e.symm (v, 0)).snd) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        have hfwd := congrArg (fun x => (e x).fst) hdecomp
        rw [e.apply_symm_apply, e.map_add, Prod.fst_add, htor_fst, add_zero] at hfwd
        exact hfwd.symm }
  have htor : (∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}) ≃ₗ[R]
      (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i}) :=
    { toFun := fun w => (e (0, w)).snd
      invFun := fun w => (e.symm (0, w)).snd
      map_add' := fun u v => by
        have h : ((0 : Fin β₁ → R), u + v) = (0, u) + (0, v) :=
          Prod.ext (add_zero 0).symm rfl
        rw [h, e.map_add, Prod.snd_add]
      map_smul' := fun r w => by
        have h : ((0 : Fin β₁ → R), r • w) = r • (0, w) :=
          Prod.ext (smul_zero r).symm rfl
        rw [h, e.map_smul, Prod.smul_snd, RingHom.id_apply]
      left_inv := fun w => by
        have hzero : e (0, w) = (0, (e (0, w)).snd) := Prod.ext (htor_fst w) rfl
        have hback := congrArg (fun x => (e.symm x).snd) hzero
        rw [e.symm_apply_apply] at hback
        exact hback.symm
      right_inv := fun w => by
        have hzero : e.symm (0, w) = (0, (e.symm (0, w)).snd) := Prod.ext (htor_symm_fst w) rfl
        have hfwd := congrArg (fun x => (e x).snd) hzero
        rw [e.apply_symm_apply] at hfwd
        exact hfwd.symm }
  have hβ : β₁ = β₂ := by
    have hfr := LinearEquiv.finrank_eq hfree
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    exact hfr
  exact ⟨hβ, ⟨htor⟩⟩

/-! #### `κ_p`-slice vector space `(p^e T) / (p^(e+1) T)` for PID torsion uniqueness -/

private def pPowSub {R : Type u} {T : Type v} [CommRing R] [AddCommGroup T] [Module R T]
    (p : R) (e : ℕ) : Submodule R T :=
  LinearMap.range (LinearMap.lsmul R T (p ^ e))

private def pSlice {R : Type u} (T : Type v) [CommRing R] [AddCommGroup T] [Module R T]
    (p : R) (e : ℕ) : Type v :=
  (pPowSub (R := R) (T := T) p e) ⧸
    ((pPowSub (R := R) (T := T) p (e + 1)).comap (pPowSub (R := R) (T := T) p e).subtype)

private instance instAddCommGroupPSlice {R : Type u} {T : Type v} [CommRing R] [AddCommGroup T]
    [Module R T] (p : R) (e : ℕ) : AddCommGroup (pSlice (R := R) T p e) :=
  inferInstanceAs (AddCommGroup ((pPowSub (R := R) (T := T) p e) ⧸ _))

private instance instModuleR_PSlice {R : Type u} {T : Type v} [CommRing R] [AddCommGroup T]
    [Module R T] (p : R) (e : ℕ) : Module R (pSlice (R := R) T p e) :=
  inferInstanceAs (Module R ((pPowSub (R := R) (T := T) p e) ⧸ _))

private theorem pSlice_p_smul_eq_zero {R : Type u} {T : Type v} [CommRing R] [AddCommGroup T]
    [Module R T] (p : R) (e : ℕ) (x : pSlice (R := R) T p e) : p • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rcases y with ⟨v, t, rfl⟩
    change Submodule.Quotient.mk (⟨p • (p ^ e • t), p • t, by
        change p ^ e • (p • t) = p • (p ^ e • t); rw [smul_comm]⟩ :
      pPowSub (R := R) (T := T) p e) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨t, ?_⟩
    simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]
    rfl

private instance instModuleResiduePSlice {R : Type u} {T : Type v} [CommRing R] [AddCommGroup T]
    [Module R T] (p : R) (e : ℕ) : Module (R ⧸ Ideal.span {p}) (pSlice (R := R) T p e) where
  smul q x := Quotient.liftOn' q (fun r => r • x) (by
    intro a b hab
    have hmem : a - b ∈ Ideal.span {p} := Ideal.Quotient.eq.mp (Quotient.sound hab)
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
    have hab' : a = b + p * k := by linear_combination hk
    rw [hab', add_smul, mul_smul, smul_comm, pSlice_p_smul_eq_zero, smul_zero, add_zero])
  one_smul x := one_smul R x
  mul_smul q₁ q₂ x := by
    induction q₁ using Quotient.inductionOn with
    | _ r₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ r₂ => exact mul_smul r₁ r₂ x
  smul_zero q := by
    induction q using Quotient.inductionOn with
    | _ r => exact smul_zero r
  smul_add q x y := by
    induction q using Quotient.inductionOn with
    | _ r => exact smul_add r x y
  add_smul q₁ q₂ x := by
    induction q₁ using Quotient.inductionOn with
    | _ r₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ r₂ => exact add_smul r₁ r₂ x
  zero_smul x := zero_smul R x

private theorem pSlice_equiv_of_linearEquiv {R : Type u} {T₁ T₂ : Type v}
    [CommRing R] [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    (p : R) (e : ℕ) (f : T₁ ≃ₗ[R] T₂) :
    Nonempty (pSlice (R := R) T₁ p e ≃ₗ[R ⧸ Ideal.span {p}] pSlice (R := R) T₂ p e) := by
  have hmap : ∀ {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (g : A ≃ₗ[R] B) (k : ℕ) (v : A), v ∈ pPowSub (R := R) p k → g v ∈ pPowSub (R := R) p k := by
    rintro A B _ _ _ _ g k v ⟨t, rfl⟩
    exact ⟨g t, by change p ^ k • g t = g (p ^ k • t); exact (g.map_smul (p ^ k) t).symm⟩
  let fwd_sub : pPowSub (R := R) (T := T₁) p e →ₗ[R] pPowSub (R := R) (T := T₂) p e :=
    { toFun := fun x => ⟨f x.val, hmap f e x.val x.property⟩
      map_add' := fun x y => Subtype.ext (f.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (f.map_smul r x.val) }
  let bwd_sub : pPowSub (R := R) (T := T₂) p e →ₗ[R] pPowSub (R := R) (T := T₁) p e :=
    { toFun := fun x => ⟨f.symm x.val, hmap f.symm e x.val x.property⟩
      map_add' := fun x y => Subtype.ext (f.symm.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (f.symm.map_smul r x.val) }
  let fwd : pSlice (R := R) T₁ p e →ₗ[R] pSlice (R := R) T₂ p e :=
    Submodule.mapQ _ _ fwd_sub (fun x hx => hmap f (e + 1) x.val hx)
  let bwd : pSlice (R := R) T₂ p e →ₗ[R] pSlice (R := R) T₁ p e :=
    Submodule.mapQ _ _ bwd_sub (fun x hx => hmap f.symm (e + 1) x.val hx)
  refine ⟨{
    toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fun q x => by
      induction q using Quotient.inductionOn with
      | _ r => exact fwd.map_smul r x
    left_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        change Submodule.Quotient.mk ⟨f.symm (f y.val), _⟩ = Submodule.Quotient.mk y
        congr 1; exact Subtype.ext (f.symm_apply_apply y.val)
    right_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        change Submodule.Quotient.mk ⟨f (f.symm y.val), _⟩ = Submodule.Quotient.mk y
        congr 1; exact Subtype.ext (f.apply_symm_apply y.val) }⟩

private theorem pSlice_finrank_pi {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {p : R} (hp : Irreducible p) (e : ℕ) {k : ℕ} (T : Fin k → Type u)
    [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    (hfin : ∀ i, Module.Finite (R ⧸ Ideal.span {p}) (pSlice (R := R) (T i) p e)) :
    Module.finrank (R ⧸ Ideal.span {p}) (pSlice (R := R) (∀ i, T i) p e) =
      ∑ i : Fin k, Module.finrank (R ⧸ Ideal.span {p}) (pSlice (R := R) (T i) p e) := by
  let _ : Ideal.IsMaximal (Ideal.span {p}) :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  let _ := hfin
  have hproj : ∀ (m : ℕ) (f : ∀ i, T i),
      f ∈ pPowSub (R := R) p m ↔ ∀ i, f i ∈ pPowSub (R := R) p m := by
    intro m f
    constructor
    · rintro ⟨g, rfl⟩ i
      exact ⟨g i, rfl⟩
    · intro hall
      choose g hg using hall
      exact ⟨g, funext hg⟩
  let toPi_sub : pPowSub (R := R) (T := ∀ i, T i) p e →ₗ[R]
      ∀ i, pSlice (R := R) (T i) p e :=
    { toFun := fun x i => Submodule.Quotient.mk ⟨x.val i, (hproj e x.val).mp x.property i⟩
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let toPi : pSlice (R := R) (∀ i, T i) p e →ₗ[R] ∀ i, pSlice (R := R) (T i) p e :=
    Submodule.liftQ _ toPi_sub (fun x hx => funext fun i => by
      change Submodule.Quotient.mk
        (⟨x.val i, (hproj e x.val).mp x.property i⟩ : pPowSub (R := R) (T := T i) p e) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hproj (e + 1) x.val).mp hx i)
  have hbij : Function.Bijective toPi := by
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | _ a =>
        induction y using Submodule.Quotient.induction_on with
        | _ b =>
          change Submodule.Quotient.mk a = Submodule.Quotient.mk b
          rw [Submodule.Quotient.eq]
          change a.val - b.val ∈ pPowSub (R := R) p (e + 1)
          rw [hproj]
          intro i
          have hi := congrFun hxy i
          change Submodule.Quotient.mk
            (⟨a.val i, (hproj e a.val).mp a.property i⟩ : pPowSub (R := R) (T := T i) p e) =
            Submodule.Quotient.mk
            (⟨b.val i, (hproj e b.val).mp b.property i⟩ : pPowSub (R := R) (T := T i) p e) at hi
          rw [Submodule.Quotient.eq] at hi
          exact hi
    · intro f
      have hrep : ∀ i, ∃ v : pPowSub (R := R) (T := T i) p e, Submodule.Quotient.mk v = f i :=
        fun i => Submodule.Quotient.mk_surjective _ (f i)
      choose v hv using hrep
      refine ⟨Submodule.Quotient.mk ⟨fun i => (v i).val, (hproj e _).mpr fun i => (v i).property⟩,
        funext fun i => hv i⟩
  let eqv : pSlice (R := R) (∀ i, T i) p e ≃ₗ[R ⧸ Ideal.span {p}]
      ∀ i, pSlice (R := R) (T i) p e :=
    { toFun := toPi
      invFun := (Equiv.ofBijective toPi hbij).symm
      map_add' := toPi.map_add
      map_smul' := fun q x => by
        induction q using Quotient.inductionOn with
        | _ r => exact toPi.map_smul r x
      left_inv := (Equiv.ofBijective toPi hbij).left_inv
      right_inv := (Equiv.ofBijective toPi hbij).right_inv }
  rw [LinearEquiv.finrank_eq eqv]
  exact Module.finrank_pi_fintype (R ⧸ Ideal.span {p})

private theorem pSlice_finrank_quot {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {p c : R} (hp : Irreducible p) (e : ℕ) [Decidable (p ^ (e + 1) ∣ c)] :
    Module.Finite (R ⧸ Ideal.span {p}) (pSlice (R := R) (R ⧸ Ideal.span {c}) p e) ∧
    Module.finrank (R ⧸ Ideal.span {p}) (pSlice (R := R) (R ⧸ Ideal.span {c}) p e) =
      if p ^ (e + 1) ∣ c then 1 else 0 := by
  let _ : Ideal.IsMaximal (Ideal.span {p}) :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  have hp0 : p ≠ 0 := hp.ne_zero
  let mkC := Ideal.Quotient.mk (Ideal.span {c})
  let gen : pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e :=
    ⟨mkC (p ^ e), mkC 1, by
      change mkC (p ^ e) * mkC 1 = mkC (p ^ e)
      rw [map_one, mul_one]⟩
  let genQ : pSlice (R := R) (R ⧸ Ideal.span {c}) p e := Submodule.Quotient.mk gen
  let toSpan : (R ⧸ Ideal.span {p}) →ₗ[R ⧸ Ideal.span {p}]
      pSlice (R := R) (R ⧸ Ideal.span {c}) p e :=
    LinearMap.toSpanSingleton (R ⧸ Ideal.span {p}) _ genQ
  have hsurj : Function.Surjective toSpan := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      rcases y with ⟨v, t, rfl⟩
      induction t using Quotient.inductionOn with
      | _ r =>
        refine ⟨Ideal.Quotient.mk (Ideal.span {p}) r, ?_⟩
        change Submodule.Quotient.mk (r • gen) =
          Submodule.Quotient.mk (⟨p ^ e • mkC r, mkC r, rfl⟩ :
            pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e)
        congr 1
        apply Subtype.ext
        change mkC (r * p ^ e) = mkC (p ^ e * r)
        rw [mul_comm]
  refine ⟨Module.Finite.of_surjective toSpan hsurj, ?_⟩
  by_cases hdvd : p ^ (e + 1) ∣ c
  · simp only [hdvd, ↓reduceIte]
    have hgen_ne : genQ ≠ 0 := by
      intro h0
      change Submodule.Quotient.mk gen =
        (0 : (pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e) ⧸ _) at h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      rcases h0 with ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | _ s =>
        change mkC (p ^ (e + 1) * s) = mkC (p ^ e) at hq
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq.symm) with ⟨t, ht⟩
        rcases hdvd with ⟨u, hcu⟩
        have hfac : (1 - p * (s + u * t)) * p ^ e = 0 := by
          have h1 : p ^ e - p ^ (e + 1) * s = p ^ (e + 1) * u * t := by rw [← hcu]; exact ht
          rw [pow_succ'] at h1
          linear_combination h1
        have h1 : 1 - p * (s + u * t) = 0 :=
          (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero e hp0)
        exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨s + u * t, by linear_combination -h1⟩)
    have hinj : Function.Injective toSpan := by
      intro a b hab
      have h0 : (a - b) • genQ = 0 := by
        simpa only [toSpan, LinearMap.toSpanSingleton_apply, sub_smul, sub_eq_zero] using hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hgen_ne)
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective toSpan ⟨hinj, hsurj⟩),
      Module.finrank_self]
  · simp only [hdvd, ↓reduceIte]
    classical
    have hsub : Subsingleton (pSlice (R := R) (R ⧸ Ideal.span {c}) p e) := by
      have hex : ∃ k : ℕ, ¬ (p ^ (k + 1) ∣ c) := ⟨e, hdvd⟩
      let a := Nat.find hex
      have ha_le : a ≤ e := Nat.find_min' hex hdvd
      have ha_dvd : p ^ a ∣ c := by
        cases h : a with
        | zero => simp only [pow_zero, one_dvd]
        | succ a' =>
          by_contra hnot
          exact Nat.find_min hex (by omega : a' < a) hnot
      rcases ha_dvd with ⟨b, hcb⟩
      have hp_ndvd_b : ¬ (p ∣ b) := by
        intro hpb
        rcases hpb with ⟨d, rfl⟩
        apply Nat.find_spec hex
        refine ⟨d, ?_⟩
        calc c = p ^ a * (p * d) := hcb
          _ = p ^ (a + 1) * d := by rw [pow_succ]; ring
      rcases hp.coprime_iff_not_dvd.mpr hp_ndvd_b with ⟨u, v, huv⟩
      have hpe : p ^ e = p ^ (e + 1) * u + c * (p ^ (e - a) * v) := by
        have hpa : p ^ a * p ^ (e - a) = p ^ e := by
          rw [← pow_add, Nat.add_sub_cancel' ha_le]
        calc p ^ e = p ^ e * 1 := (mul_one _).symm
          _ = p ^ e * (u * p + v * b) := by rw [huv]
          _ = p ^ (e + 1) * u + (p ^ a * p ^ (e - a)) * b * v := by
              rw [hpa, pow_succ]; ring
          _ = p ^ (e + 1) * u + (p ^ a * b) * (p ^ (e - a) * v) := by ring
          _ = p ^ (e + 1) * u + c * (p ^ (e - a) * v) := by rw [← hcb]
      have hgen0 : genQ = 0 := by
        change Submodule.Quotient.mk gen =
          (0 : (pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e) ⧸ _)
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨mkC u, ?_⟩
        change mkC (p ^ (e + 1) * u) = mkC (p ^ e)
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-(p ^ (e - a) * v), by linear_combination -hpe⟩
      refine ⟨fun x y => ?_⟩
      rcases hsurj x with ⟨qx, rfl⟩
      rcases hsurj y with ⟨qy, rfl⟩
      simp only [toSpan, LinearMap.toSpanSingleton_apply, hgen0, smul_zero]
    exact Module.finrank_zero_of_subsingleton

private theorem pid_associated_of_prime_pow_dvd_iff {R : Type u}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hiff : ∀ (p : R), Irreducible p → ∀ e : ℕ, p ^ (e + 1) ∣ a ↔ p ^ (e + 1) ∣ b) :
    Associated a b := by
  induction a using WfDvdMonoid.induction_on_irreducible generalizing b with
  | zero => exact (ha rfl).elim
  | unit u hu =>
    have hub : IsUnit b := by
      by_contra hnu
      rcases WfDvdMonoid.exists_irreducible_factor hnu hb with ⟨p, hp, hpb⟩
      have hpa : p ∣ u := by
        have h1 := (hiff p hp 0).mpr (by simpa only [zero_add, pow_one] using hpb)
        simpa only [zero_add, pow_one] using h1
      exact hp.not_isUnit (isUnit_of_dvd_unit hpa hu)
    exact associated_of_dvd_dvd hu.dvd hub.dvd
  | mul x p hx hp ih =>
    have hpb : p ∣ b := by
      have h1 := (hiff p hp 0).mp (by simpa only [zero_add, pow_one] using dvd_mul_right p x)
      simpa only [zero_add, pow_one] using h1
    rcases hpb with ⟨y, rfl⟩
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hb
    have hxy : Associated x y := by
      apply ih hx hy0
      intro q hq e
      by_cases hass : Associated q p
      · rcases hass with ⟨u, rfl⟩
        have hqp_irr : Irreducible (q * (u : R)) := (Associated.irreducible ⟨u, rfl⟩) hq
        have hpow_ass : Associated ((q * (u : R)) ^ (e + 1)) (q ^ (e + 1)) :=
          ⟨u⁻¹ ^ (e + 1), by
            rw [mul_pow, Units.val_pow_eq_pow_val, mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
              mul_one]⟩
        have h1 : (q * (u : R)) ^ (e + 2) ∣ q * (u : R) * x ↔ q ^ (e + 1) ∣ x := by
          rw [pow_succ', mul_dvd_mul_iff_left (mul_ne_zero hq.ne_zero u.ne_zero)]
          exact hpow_ass.dvd_iff_dvd_left
        have h2 : (q * (u : R)) ^ (e + 2) ∣ q * (u : R) * y ↔ q ^ (e + 1) ∣ y := by
          rw [pow_succ', mul_dvd_mul_iff_left (mul_ne_zero hq.ne_zero u.ne_zero)]
          exact hpow_ass.dvd_iff_dvd_left
        rw [← h1, ← h2]
        exact hiff (q * (u : R)) hqp_irr (e + 1)
      · have hqndvd : ¬ (q ∣ p) := fun hdvd =>
          hass (hq.associated_of_dvd hp hdvd)
        have hcop : IsCoprime (q ^ (e + 1)) p :=
          (hq.coprime_iff_not_dvd.mpr hqndvd).pow_left
        have h1 : q ^ (e + 1) ∣ p * x ↔ q ^ (e + 1) ∣ x :=
          ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h p⟩
        have h2 : q ^ (e + 1) ∣ p * y ↔ q ^ (e + 1) ∣ y :=
          ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h p⟩
        rw [← h1, ← h2]
        exact hiff q hq e
    exact hxy.mul_left p

private theorem pid_quot_count_eq_of_equiv {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k₁ k₂ : ℕ} {c₁ : Fin k₁ → R} {c₂ : Fin k₂ → R}
    (e : (∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}) ≃ₗ[R] (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i}))
    {p : R} (hp : Irreducible p) (m : ℕ)
    [DecidablePred fun i : Fin k₁ => p ^ (m + 1) ∣ c₁ i]
    [DecidablePred fun i : Fin k₂ => p ^ (m + 1) ∣ c₂ i] :
    (Finset.univ.filter (fun i : Fin k₁ => p ^ (m + 1) ∣ c₁ i)).card =
      (Finset.univ.filter (fun i : Fin k₂ => p ^ (m + 1) ∣ c₂ i)).card := by
  let _ : Ideal.IsMaximal (Ideal.span {p}) :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  rcases pSlice_equiv_of_linearEquiv p m e with ⟨eqv⟩
  have hfr := LinearEquiv.finrank_eq eqv
  rw [pSlice_finrank_pi (T := fun i => R ⧸ Ideal.span {c₁ i}) hp m
      (fun i => (pSlice_finrank_quot (c := c₁ i) hp m).left),
    pSlice_finrank_pi (T := fun i => R ⧸ Ideal.span {c₂ i}) hp m
      (fun i => (pSlice_finrank_quot (c := c₂ i) hp m).left)]
    at hfr
  have hsum : ∀ {k : ℕ} (c : Fin k → R) [DecidablePred fun i : Fin k => p ^ (m + 1) ∣ c i],
      ∑ i : Fin k, Module.finrank (R ⧸ Ideal.span {p})
          (pSlice (R := R) (R ⧸ Ideal.span {c i}) p m) =
        (Finset.univ.filter (fun i : Fin k => p ^ (m + 1) ∣ c i)).card := by
    intro k c _
    calc ∑ i : Fin k, _ = ∑ i : Fin k, (if p ^ (m + 1) ∣ c i then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => (pSlice_finrank_quot hp m).right
      _ = (Finset.univ.filter (fun i : Fin k => p ^ (m + 1) ∣ c i)).card := by
          rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum c₁, hsum c₂] at hfr
  exact hfr

/-- Invariant-factor existence for finitely generated modules over every PID. -/
theorem pid_fg_module_invariant_factors_exists {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (β s : ℕ) (d : Fin s → R),
      IsPIDInvariantFactorSeq d ∧
      Nonempty (M ≃ₗ[R] (Fin β → R) × (∀ i : Fin s, R ⧸ Ideal.span {d i})) := by
  classical
  -- Existence from finite free presentation + `smith_normal_form_pid`
  rcases Module.Finite.exists_fin (R := R) (M := M) with ⟨m, f, hf⟩
  let π : (Fin m → R) →ₗ[R] M :=
    Fintype.linearCombination R f
  have hπ_surj : Function.Surjective π := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  let bM : Module.Basis (Fin m) R (Fin m → R) := Pi.basisFun R (Fin m)
  rcases Submodule.nonempty_basis_of_pid bM (LinearMap.ker π) with ⟨n, ⟨bK⟩⟩
  let inc : (Fin n → R) →ₗ[R] (Fin m → R) :=
    (LinearMap.ker π).subtype.comp (bK.equivFun.symm.toLinearMap)
  have hrange_inc : LinearMap.range inc = LinearMap.ker π := by
    ext x
    simp only [LinearMap.mem_range, inc, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨c, rfl⟩; exact (bK.equivFun.symm c).property
    · intro hx
      refine ⟨bK.equivFun ⟨x, hx⟩, ?_⟩
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  let A : Matrix (Fin m) (Fin n) R := LinearMap.toMatrix' inc
  have hA_mulVec : A.mulVecLin = inc := LinearMap.mulVecLin_toMatrix' inc
  rcases smith_normal_form_pid A with ⟨r, d, ⟨hr_le, hd_nz, hd_dvd⟩, ⟨U, V, hUV⟩⟩
  let D := smithDiagMatrix m n r d
  have hM_quot : M ≃ₗ[R] (Fin m → R) ⧸ LinearMap.range D.mulVecLin := by
    have e1 : ((Fin m → R) ⧸ LinearMap.ker π) ≃ₗ[R] M :=
      LinearMap.quotKerEquivOfSurjective π hπ_surj
    let hUequiv : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
      { toFun := U.val.mulVecLin
        invFun := U⁻¹.val.mulVecLin
        map_add' := U.val.mulVecLin.map_add
        map_smul' := U.val.mulVecLin.map_smul
        left_inv := fun v => by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul,
            Matrix.one_mulVec]
        right_inv := fun v => by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv,
            Matrix.one_mulVec] }
    have hmap_range : Submodule.map hUequiv.toLinearMap (LinearMap.ker π) =
        LinearMap.range D.mulVecLin := by
      rw [← hrange_inc, ← hA_mulVec]
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, hUequiv, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨V⁻¹.val.mulVec x, ?_⟩
        change D.mulVec (V⁻¹.val.mulVec x) = U.val.mulVec (A.mulVec x)
        dsimp only [D]
        rw [← hUV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      · rintro ⟨z, rfl⟩
        refine ⟨A.mulVec (V.val.mulVec z), ⟨V.val.mulVec z, rfl⟩, ?_⟩
        change U.val.mulVec (A.mulVec (V.val.mulVec z)) = D.mulVec z
        dsimp only [D]
        rw [← hUV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact e1.symm.trans (Submodule.Quotient.equiv (LinearMap.ker π) (LinearMap.range D.mulVecLin)
      hUequiv hmap_range)
  -- Identify `(Fin m → R) ⧸ range D.mulVecLin ≃ₗ[R] ∀ i : Fin m, R ⧸ Ideal.span {diag i}`
  let diag : Fin m → R := fun i => if h : i.val < r then d ⟨i.val, h⟩ else 0
  have hD_mulVec : ∀ (x : Fin n → R) (i : Fin m),
      D.mulVec x i = if h : i.val < r then
        d ⟨i.val, h⟩ * x ⟨i.val, lt_of_lt_of_le h (le_trans hr_le (min_le_right _ _))⟩
      else 0 := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, D, smithDiagMatrix]
    by_cases hi : i.val < r
    · have hin : i.val < n := lt_of_lt_of_le hi (le_trans hr_le (min_le_right _ _))
      rw [Finset.sum_eq_single ⟨i.val, hin⟩]
      · simp only [hi, and_self, ↓reduceDIte]
      · intro j _ hne
        have hneq : ¬ (i.val = j.val ∧ i.val < r) := fun h => hne (Fin.ext h.left.symm)
        simp only [hneq, ↓reduceDIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro j _
      simp only [and_false, ↓reduceDIte, zero_mul]
  have hrange_D : ∀ v : Fin m → R,
      v ∈ LinearMap.range D.mulVecLin ↔ ∀ i : Fin m, v i ∈ Ideal.span {diag i} := by
    intro v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩ i
      rw [hD_mulVec x i]
      by_cases hi : i.val < r
      · simp only [diag, hi, ↓reduceDIte]
        exact dvd_mul_right _ _
      · simp only [diag, hi, ↓reduceDIte, dvd_refl]
    · intro hall
      choose c hc using hall
      refine ⟨fun j => if hj : j.val < r then
          c ⟨j.val, lt_of_lt_of_le hj (le_trans hr_le (min_le_left _ _))⟩ else 0, ?_⟩
      funext i
      rw [hD_mulVec]
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceDIte]
        have hci := hc i
        simp only [diag, hi, ↓reduceDIte] at hci
        exact hci.symm
      · simp only [hi, ↓reduceDIte]
        have hci := hc i
        simp only [diag, hi, ↓reduceDIte, zero_mul] at hci
        exact hci.symm
  -- Split `Fin m` into unit prefix `< u0`, nonunit torsion `[u0, r)`, and free `[r, m)`
  let u0 : ℕ := if hex : ∃ k : Fin r, ¬ IsUnit (d k) then
    Nat.find (⟨(Classical.choose hex).val, (Classical.choose hex).isLt,
      Classical.choose_spec hex⟩ : ∃ t : ℕ, ∃ ht : t < r, ¬ IsUnit (d ⟨t, ht⟩))
    else r
  have hu0_le : u0 ≤ r := by
    by_cases hex : ∃ k : Fin r, ¬ IsUnit (d k)
    · simp only [u0, hex, ↓reduceDIte]
      rcases Nat.find_spec (⟨(Classical.choose hex).val, (Classical.choose hex).isLt,
        Classical.choose_spec hex⟩ : ∃ t : ℕ, ∃ ht : t < r, ¬ IsUnit (d ⟨t, ht⟩)) with ⟨ht, _⟩
      exact le_of_lt ht
    · simp only [u0, hex, ↓reduceDIte, le_refl]
  have hunit_lt : ∀ i : Fin r, i.val < u0 → IsUnit (d i) := by
    intro i hi
    by_cases hex : ∃ k : Fin r, ¬ IsUnit (d k)
    · simp only [u0, hex, ↓reduceDIte] at hi
      by_contra hnu
      exact Nat.find_min _ hi ⟨i.isLt, hnu⟩
    · push Not at hex
      exact hex i
  have hnonunit_ge : ∀ i : Fin r, u0 ≤ i.val → ¬ IsUnit (d i) := by
    intro i hi
    by_cases hex : ∃ k : Fin r, ¬ IsUnit (d k)
    · simp only [u0, hex, ↓reduceDIte] at hi
      rcases Nat.find_spec (⟨(Classical.choose hex).val, (Classical.choose hex).isLt,
        Classical.choose_spec hex⟩ : ∃ t : ℕ, ∃ ht : t < r, ¬ IsUnit (d ⟨t, ht⟩)) with ⟨ht, hnu⟩
      let k0 : Fin r := ⟨Nat.find _, ht⟩
      intro hu
      exact hnu (isUnit_of_dvd_unit (hd_dvd k0 i hi) hu)
    · simp only [u0, hex, ↓reduceDIte] at hi
      exact absurd i.isLt (not_lt.mpr hi)
  let β : ℕ := m - r
  let s : ℕ := r - u0
  have hr_le_m : r ≤ m := le_trans hr_le (min_le_left _ _)
  let d' : Fin s → R := fun j => d ⟨u0 + j.val, by omega⟩
  let toOut : (Fin m → R) →ₗ[R] (Fin β → R) × (∀ j : Fin s, R ⧸ Ideal.span {d' j}) :=
    { toFun := fun v =>
        (fun j => v ⟨r + j.val, by omega⟩,
         fun j => Ideal.Quotient.mk (Ideal.span {d' j}) (v ⟨u0 + j.val, by omega⟩))
      map_add' := fun _ _ => Prod.ext rfl (funext fun _ => RingHom.map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext rfl (funext fun _ => rfl) }
  have hker_out : LinearMap.range D.mulVecLin = LinearMap.ker toOut := by
    ext v
    rw [hrange_D, LinearMap.mem_ker]
    constructor
    · intro hv
      apply Prod.ext
      · funext j
        have h := hv ⟨r + j.val, by omega⟩
        simp only [diag, show ¬ (r + j.val < r) by omega, ↓reduceDIte, Ideal.span_singleton_zero,
          Submodule.mem_bot] at h
        exact h
      · funext j
        have h := hv ⟨u0 + j.val, by omega⟩
        simp only [diag, show u0 + j.val < r by omega, ↓reduceDIte] at h
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    · intro hv i
      by_cases h1 : i.val < u0
      · have hir : i.val < r := lt_of_lt_of_le h1 hu0_le
        have hu : IsUnit (diag i) := by
          simp only [diag, hir, ↓reduceDIte]
          exact hunit_lt ⟨i.val, hir⟩ h1
        rw [Ideal.span_singleton_eq_top.mpr hu]; trivial
      · by_cases h2 : i.val < r
        · have hsnd := congrFun (congrArg Prod.snd hv) ⟨i.val - u0, by omega⟩
          have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hsnd
          have hi_eq : (⟨u0 + (i.val - u0), by omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp only; omega)
          have hd_eq : d' ⟨i.val - u0, by omega⟩ = diag i := by
            simp only [d', diag, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hi_eq, hd_eq] at hmem
          exact hmem
        · have hfst : v ⟨r + (i.val - r), by omega⟩ = 0 :=
            congrFun (congrArg Prod.fst hv) ⟨i.val - r, by omega⟩
          have hi_eq : (⟨r + (i.val - r), by omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hi_eq] at hfst
          rw [hfst]; exact Submodule.zero_mem _
  have hsurj_out : Function.Surjective toOut := by
    rintro ⟨vf, vt⟩
    choose rv hrv using fun j : Fin s => Ideal.Quotient.mk_surjective (vt j)
    refine ⟨fun i =>
      if h1 : i.val < u0 then 0
      else if h2 : i.val < r then rv ⟨i.val - u0, by omega⟩
      else vf ⟨i.val - r, by omega⟩, ?_⟩
    apply Prod.ext
    · funext j
      change (if h1 : r + j.val < u0 then 0
        else if h2 : r + j.val < r then _
        else vf ⟨r + j.val - r, by omega⟩) = vf j
      simp only [show ¬ (r + j.val < u0) by omega, show ¬ (r + j.val < r) by omega, ↓reduceDIte]
      exact congrArg vf (Fin.ext (Nat.add_sub_cancel_left r j.val))
    · funext j
      change Ideal.Quotient.mk (Ideal.span {d' j}) (if h1 : u0 + j.val < u0 then 0
        else if h2 : u0 + j.val < r then rv ⟨u0 + j.val - u0, by omega⟩ else _) = vt j
      simp only [show ¬ (u0 + j.val < u0) by omega, show u0 + j.val < r by omega, ↓reduceDIte]
      have hj : (⟨u0 + j.val - u0, by omega⟩ : Fin s) = j :=
        Fin.ext (Nat.add_sub_cancel_left u0 j.val)
      rw [hj]; exact hrv j
  let eOut : ((Fin m → R) ⧸ LinearMap.range D.mulVecLin) ≃ₗ[R]
      (Fin β → R) × (∀ j : Fin s, R ⧸ Ideal.span {d' j}) :=
    (Submodule.quotEquivOfEq _ _ hker_out).trans
      (LinearMap.quotKerEquivOfSurjective toOut hsurj_out)
  refine ⟨β, s, d', ⟨fun j => ⟨hd_nz _, hnonunit_ge _ (by simp only; omega)⟩,
    fun i j hij => hd_dvd _ _ (by simp only [Fin.le_iff_val_le_val] at hij ⊢; omega)⟩,
    ⟨hM_quot.trans eOut⟩⟩

/-- Strict Betti-rank and invariant-factor ideal uniqueness for PID modules. -/
theorem pid_fg_module_invariant_factors_unique {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    {β₁ β₂ s₁ s₂ : ℕ} {d₁ : Fin s₁ → R} {d₂ : Fin s₂ → R}
    (hd₁ : IsPIDInvariantFactorSeq d₁) (hd₂ : IsPIDInvariantFactorSeq d₂)
    (e₁ : M ≃ₗ[R] (Fin β₁ → R) × (∀ i : Fin s₁, R ⧸ Ideal.span {d₁ i}))
    (e₂ : M ≃ₗ[R] (Fin β₂ → R) × (∀ i : Fin s₂, R ⧸ Ideal.span {d₂ i})) :
    β₁ = β₂ ∧ ∃ hs : s₁ = s₂, ∀ i : Fin s₁,
      Ideal.span {d₁ i} = Ideal.span {d₂ (i.cast hs)} ∧ Associated (d₁ i) (d₂ (i.cast hs)) := by
  classical
  rcases pid_betti_and_torsion_equiv (fun i => (hd₁.left i).left) (fun i => (hd₂.left i).left)
      e₁ e₂ with ⟨hβ, ⟨htor⟩⟩
  refine ⟨hβ, ?_⟩
  have hcnt : ∀ (p : R), Irreducible p → ∀ m : ℕ,
      (Finset.univ.filter (fun i : Fin s₁ => p ^ (m + 1) ∣ d₁ i)).card =
        (Finset.univ.filter (fun i : Fin s₂ => p ^ (m + 1) ∣ d₂ i)).card :=
    fun p hp m => pid_quot_count_eq_of_equiv htor hp m
  have hs : s₁ = s₂ := by
    have hle : ∀ {a b : ℕ} {f : Fin a → R} {g : Fin b → R},
        IsPIDInvariantFactorSeq f →
        (∀ p, Irreducible p → (Finset.univ.filter (fun i : Fin a => p ^ 1 ∣ f i)).card =
          (Finset.univ.filter (fun i : Fin b => p ^ 1 ∣ g i)).card) → a ≤ b := by
      intro a b f g hf hfeq
      cases a with
      | zero => exact Nat.zero_le b
      | succ a' =>
        rcases WfDvdMonoid.exists_irreducible_factor (hf.left 0).right (hf.left 0).left with
          ⟨p, hp, hpf0⟩
        have hall : ∀ i : Fin (a' + 1), p ^ 1 ∣ f i := fun i => by
          rw [pow_one]
          exact dvd_trans hpf0 (hf.right 0 i (Fin.zero_le i))
        have hcard_a : (Finset.univ.filter (fun i : Fin (a' + 1) => p ^ 1 ∣ f i)).card =
            a' + 1 := by
          rw [Finset.filter_true_of_mem fun i _ => hall i, Finset.card_fin]
        rw [hfeq p hp] at hcard_a
        calc a' + 1 = (Finset.univ.filter (fun i : Fin b => p ^ 1 ∣ g i)).card := hcard_a.symm
          _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
          _ = b := Finset.card_fin b
    exact le_antisymm (hle hd₁ fun p hp => hcnt p hp 0)
      (hle hd₂ fun p hp => (hcnt p hp 0).symm)
  subst hs
  refine ⟨rfl, fun i => ?_⟩
  -- For an invariant-factor chain `d_0 ∣ ⋯ ∣ d_{s-1}`,
  -- `p^(m+1) ∣ d i ↔ s - i ≤ #{j | p^(m+1) ∣ d j}`
  have hchain_iff : ∀ {s : ℕ} {d : Fin s → R}, IsPIDInvariantFactorSeq d →
      ∀ (p : R) (m : ℕ) (i : Fin s),
        p ^ (m + 1) ∣ d i ↔
          s - i.val ≤ (Finset.univ.filter (fun j : Fin s => p ^ (m + 1) ∣ d j)).card := by
    intro s d hd p m i
    have hcard_ge : ∀ a : ℕ, (Finset.univ.filter (fun j : Fin s => a ≤ j.val)).card = s - a := by
      intro a
      rw [← Nat.card_Ico a s]
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨hj.right, j.isLt⟩
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.right⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.left⟩, rfl⟩
    constructor
    · intro hdi
      have hsub : Finset.univ.filter (fun j : Fin s => i.val ≤ j.val) ⊆
          Finset.univ.filter (fun j : Fin s => p ^ (m + 1) ∣ d j) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, dvd_trans hdi (hd.right i j hj.right)⟩
      rw [← hcard_ge i.val]
      exact Finset.card_le_card hsub
    · intro hcard
      by_contra hnot
      have hsub : Finset.univ.filter (fun j : Fin s => p ^ (m + 1) ∣ d j) ⊆
          Finset.univ.filter (fun j : Fin s => i.val + 1 ≤ j.val) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        exact hnot (dvd_trans hj.right (hd.right j i (by
          change j.val ≤ i.val; omega)))
      have hle2 := Finset.card_le_card hsub
      rw [hcard_ge (i.val + 1)] at hle2
      have := i.isLt
      omega
  have hass : Associated (d₁ i) (d₂ i) := by
    refine pid_associated_of_prime_pow_dvd_iff (hd₁.left i).left (hd₂.left i).left
      fun p hp m => ?_
    rw [hchain_iff hd₁ p m i, hchain_iff hd₂ p m i, hcnt p hp m]
  exact ⟨Ideal.span_singleton_eq_span_singleton.mpr hass, hass⟩

/-- Primary (elementary-divisor) CRT existence for finitely generated modules over every PID
(filtering nonzero exponents from Mathlib's `Module.equiv_free_prod_directSum`). -/
theorem pid_fg_module_primary_decomposition_exists {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (β t : ℕ) (pe : Fin t → R × ℕ),
      IsPIDElementaryDivisorSeq pe ∧
      Nonempty (M ≃ₗ[R]
        (Fin β → R) × (∀ i : Fin t, R ⧸ Ideal.span {(pe i).fst ^ (pe i).snd})) := by
  classical
  -- Existence from Mathlib's `Module.equiv_free_prod_directSum`
  rcases Module.equiv_free_prod_directSum R M with ⟨β, ι, hfin, p, hp, e, ⟨eM⟩⟩
  let _ : Fintype ι := hfin
  let ePi : M ≃ₗ[R] (Fin β → R) × (∀ i : ι, R ⧸ Ideal.span {p i ^ e i}) :=
    eM.trans (LinearEquiv.prodCongr (Finsupp.linearEquivFunOnFinite R R (Fin β))
      (DirectSum.linearEquivFunOnFintype R ι (fun i => R ⧸ Ideal.span {p i ^ e i})))
  -- Drop indices with `e i = 0` (`R ⧸ Ideal.span {1}` is subsingleton)
  let posIdx := {i : ι // 1 ≤ e i}
  let idxEquiv : posIdx ≃ Fin (Fintype.card posIdx) := Fintype.equivFin posIdx
  let t := Fintype.card posIdx
  let pe : Fin t → R × ℕ := fun k => (p (idxEquiv.symm k).val, e (idxEquiv.symm k).val)
  have hzero_sub : ∀ i : ι, ¬ (1 ≤ e i) → Subsingleton (R ⧸ Ideal.span {p i ^ e i}) := by
    intro i hi
    have he0 : e i = 0 := by omega
    rw [he0, pow_zero, Ideal.span_singleton_one]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  let toDrop : (∀ i : ι, R ⧸ Ideal.span {p i ^ e i}) →ₗ[R]
      (∀ k : Fin t, R ⧸ Ideal.span {(pe k).fst ^ (pe k).snd}) :=
    { toFun := fun f k => f (idxEquiv.symm k).val
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  have htoDrop_bij : Function.Bijective toDrop := by
    constructor
    · intro f g hfg
      funext i
      by_cases hi : 1 ≤ e i
      · have hk := congrFun hfg (idxEquiv ⟨i, hi⟩)
        have heq : (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val = i :=
          congrArg Subtype.val (idxEquiv.symm_apply_apply ⟨i, hi⟩)
        change f (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val =
          g (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val at hk
        generalize hidx : (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val = j at hk heq
        subst heq; exact hk
      · exact (hzero_sub i hi).elim _ _
    · intro g
      have hrep : ∀ k : Fin t, ∃ r₀ : R,
          Ideal.Quotient.mk (Ideal.span {(pe k).fst ^ (pe k).snd}) r₀ = g k :=
        fun k => Ideal.Quotient.mk_surjective (g k)
      choose rv hrv using hrep
      refine ⟨fun i => if hi : 1 ≤ e i then
          Ideal.Quotient.mk (Ideal.span {p i ^ e i}) (rv (idxEquiv ⟨i, hi⟩)) else 0, ?_⟩
      funext k
      have hk : 1 ≤ e (idxEquiv.symm k).val := (idxEquiv.symm k).property
      change (if hi : 1 ≤ e (idxEquiv.symm k).val then
        Ideal.Quotient.mk (Ideal.span {p (idxEquiv.symm k).val ^ e (idxEquiv.symm k).val})
          (rv (idxEquiv ⟨(idxEquiv.symm k).val, hi⟩)) else 0) = g k
      simp only [hk, ↓reduceDIte]
      have heq : idxEquiv ⟨(idxEquiv.symm k).val, hk⟩ = k := by
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [heq]
      exact hrv k
  refine ⟨β, t, pe, fun k => ⟨hp (idxEquiv.symm k).val, (idxEquiv.symm k).property⟩,
    ⟨ePi.trans (LinearEquiv.prodCongr (LinearEquiv.refl R (Fin β → R))
      (LinearEquiv.ofBijective toDrop htoDrop_bij))⟩⟩

/-- Primary elementary-divisor uniqueness up to permutation and associates for PID modules. -/
theorem pid_fg_module_primary_decomposition_unique {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    {β₁ β₂ t₁ t₂ : ℕ} {pe₁ : Fin t₁ → R × ℕ} {pe₂ : Fin t₂ → R × ℕ}
    (hpe₁ : IsPIDElementaryDivisorSeq pe₁) (hpe₂ : IsPIDElementaryDivisorSeq pe₂)
    (e₁ : M ≃ₗ[R] (Fin β₁ → R) × (∀ i : Fin t₁, R ⧸ Ideal.span {(pe₁ i).fst ^ (pe₁ i).snd}))
    (e₂ : M ≃ₗ[R] (Fin β₂ → R) × (∀ i : Fin t₂, R ⧸ Ideal.span {(pe₂ i).fst ^ (pe₂ i).snd})) :
    β₁ = β₂ ∧ ∃ σ : Fin t₁ ≃ Fin t₂, ∀ i : Fin t₁,
      Associated (pe₁ i).fst (pe₂ (σ i)).fst ∧ (pe₁ i).snd = (pe₂ (σ i)).snd := by
  classical
  have hc₁ : ∀ i : Fin t₁, (pe₁ i).fst ^ (pe₁ i).snd ≠ 0 :=
    fun i => pow_ne_zero _ (hpe₁ i).left.ne_zero
  have hc₂ : ∀ i : Fin t₂, (pe₂ i).fst ^ (pe₂ i).snd ≠ 0 :=
    fun i => pow_ne_zero _ (hpe₂ i).left.ne_zero
  rcases pid_betti_and_torsion_equiv hc₁ hc₂ e₁ e₂ with ⟨hβ, ⟨htor⟩⟩
  refine ⟨hβ, ?_⟩
  -- For irreducibles `p, q` and `m ≥ 1`, `p ^ m ∣ q ^ k ↔ Associated p q ∧ m ≤ k`
  have hprime_pow_dvd : ∀ {p q : R} {m k : ℕ}, Irreducible p → Irreducible q → 1 ≤ m →
      (p ^ m ∣ q ^ k ↔ Associated p q ∧ m ≤ k) := by
    intro p q m k hp hq hm
    constructor
    · intro hdvd
      have hp_dvd_qk : p ∣ q ^ k := dvd_trans (dvd_pow_self p (by omega)) hdvd
      have hp_dvd_q : p ∣ q := hp.prime.dvd_of_dvd_pow hp_dvd_qk
      have hass : Associated p q := (hp.associated_of_dvd hq hp_dvd_q)
      refine ⟨hass, ?_⟩
      by_contra hlt
      have hkm : k < m := Nat.lt_of_not_ge hlt
      rcases hass with ⟨u, rfl⟩
      have hdvd' : p ^ m ∣ p ^ k * (u : R) ^ k := by rwa [mul_pow] at hdvd
      have hdvd'' : p ^ m ∣ p ^ k := (Units.isUnit u |>.pow k |>.dvd_mul_right).mp hdvd'
      rcases hdvd'' with ⟨w, hw⟩
      have h1 : p ^ k * 1 = p ^ k * (p ^ (m - k) * w) := by
        rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hkm)]
        exact hw
      have hunit : IsUnit (p ^ (m - k)) := by
        have hmul : p ^ (m - k) * w = 1 :=
          (mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) h1).symm
        exact ⟨⟨p ^ (m - k), w, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
      have hp_unit : IsUnit p := isUnit_of_dvd_unit (dvd_pow_self p (by omega)) hunit
      exact hp.not_isUnit hp_unit
    · rintro ⟨⟨u, rfl⟩, hle⟩
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hle) _
  -- Exact fiber count match for every `(Associates.mk p, m)` with `Irreducible p`, `m ≥ 1`
  have hge_cnt : ∀ {p : R} (hp : Irreducible p) (m : ℕ), 1 ≤ m →
      (Finset.univ.filter (fun i : Fin t₁ =>
          Associated p (pe₁ i).fst ∧ m ≤ (pe₁ i).snd)).card =
        (Finset.univ.filter (fun j : Fin t₂ =>
          Associated p (pe₂ j).fst ∧ m ≤ (pe₂ j).snd)).card := by
    intro p hp m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hcnt := pid_quot_count_eq_of_equiv htor hp m'
    have hflt : ∀ {t : ℕ} {pe : Fin t → R × ℕ}, IsPIDElementaryDivisorSeq pe →
        Finset.univ.filter (fun i : Fin t => p ^ (m' + 1) ∣ (pe i).fst ^ (pe i).snd) =
          Finset.univ.filter (fun i : Fin t =>
            Associated p (pe i).fst ∧ m' + 1 ≤ (pe i).snd) := by
      intro t pe hpe
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hprime_pow_dvd hp (hpe i).left (Nat.succ_pos m')
    rw [← hflt hpe₁, ← hflt hpe₂]
    exact hcnt
  have heq_cnt : ∀ {p : R} (hp : Irreducible p) (m : ℕ), 1 ≤ m →
      (Finset.univ.filter (fun i : Fin t₁ =>
          Associated p (pe₁ i).fst ∧ (pe₁ i).snd = m)).card =
        (Finset.univ.filter (fun j : Fin t₂ =>
          Associated p (pe₂ j).fst ∧ (pe₂ j).snd = m)).card := by
    intro p hp m hm
    have hsplit : ∀ {t : ℕ} (pe : Fin t → R × ℕ),
        (Finset.univ.filter (fun i : Fin t => Associated p (pe i).fst ∧ m ≤ (pe i).snd)).card =
        (Finset.univ.filter (fun i : Fin t => Associated p (pe i).fst ∧ (pe i).snd = m)).card +
        (Finset.univ.filter (fun i : Fin t =>
          Associated p (pe i).fst ∧ m + 1 ≤ (pe i).snd)).card := by
      intro t pe
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ha, hle⟩
          by_cases heq : (pe i).snd = m
          · exact Or.inl ⟨ha, heq⟩
          · exact Or.inr ⟨ha, by omega⟩
        · rintro (⟨ha, rfl⟩ | ⟨ha, hle⟩)
          · exact ⟨ha, le_refl _⟩
          · exact ⟨ha, by omega⟩
      · rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    have h1 := hsplit pe₁
    have h2 := hsplit pe₂
    have hm0 := hge_cnt hp m hm
    have hm1 := hge_cnt hp (m + 1) (by omega)
    omega
  -- Paste fiberwise bijections over `Associates R × ℕ`
  let key₁ : Fin t₁ → Associates R × ℕ := fun i => (Associates.mk (pe₁ i).fst, (pe₁ i).snd)
  let key₂ : Fin t₂ → Associates R × ℕ := fun j => (Associates.mk (pe₂ j).fst, (pe₂ j).snd)
  have hfiber_card : ∀ a : Associates R × ℕ,
      Fintype.card {i : Fin t₁ // key₁ i = a} = Fintype.card {j : Fin t₂ // key₂ j = a} := by
    intro a
    by_cases h1 : Nonempty {i : Fin t₁ // key₁ i = a}
    · rcases h1 with ⟨⟨i₀, hi₀⟩⟩
      have hcard_key : ∀ {t : ℕ} (pe : Fin t → R × ℕ),
          Fintype.card {i : Fin t // (Associates.mk (pe i).fst, (pe i).snd) = a} =
            (Finset.univ.filter (fun i : Fin t =>
              Associated (pe₁ i₀).fst (pe i).fst ∧ (pe i).snd = (pe₁ i₀).snd)).card := by
        intro t pe
        rw [Fintype.card_subtype]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hi₀, key₁, Prod.mk.injEq,
          Associates.mk_eq_mk_iff_associated]
        exact ⟨fun h => ⟨h.left.symm, h.right⟩, fun h => ⟨h.left.symm, h.right⟩⟩
      rw [hcard_key pe₁, hcard_key pe₂]
      exact heq_cnt (hpe₁ i₀).left (pe₁ i₀).snd (hpe₁ i₀).right
    · rw [not_nonempty_iff] at h1
      have h2 : IsEmpty {j : Fin t₂ // key₂ j = a} := by
        refine ⟨fun ⟨j₀, hj₀⟩ => ?_⟩
        have hpos : 0 < (Finset.univ.filter (fun j : Fin t₂ =>
            Associated (pe₂ j₀).fst (pe₂ j).fst ∧ (pe₂ j).snd = (pe₂ j₀).snd)).card :=
          Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Associated.refl _,
            rfl⟩⟩
        rw [← heq_cnt (hpe₂ j₀).left (pe₂ j₀).snd (hpe₂ j₀).right] at hpos
        rcases Finset.card_pos.mp hpos with ⟨i₀, hi₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        apply h1.false ⟨i₀, ?_⟩
        rw [← hj₀]
        exact Prod.ext (Associates.mk_eq_mk_iff_associated.mpr hi₀.left.symm) hi₀.right
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  let fiberEquiv : ∀ a : Associates R × ℕ,
      {i : Fin t₁ // key₁ i = a} ≃ {j : Fin t₂ // key₂ j = a} :=
    fun a => Fintype.equivOfCardEq (hfiber_card a)
  let σ : Fin t₁ ≃ Fin t₂ :=
    (Equiv.sigmaFiberEquiv key₁).symm.trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv key₂))
  refine ⟨σ, fun i => ?_⟩
  have hkey : key₂ (σ i) = key₁ i := by
    change key₂ (fiberEquiv (key₁ i) ⟨i, rfl⟩).val = key₁ i
    exact (fiberEquiv (key₁ i) ⟨i, rfl⟩).property
  have hfst := congrArg Prod.fst hkey
  have hsnd := congrArg Prod.snd hkey
  exact ⟨(Associates.mk_eq_mk_iff_associated.mp hfst).symm, hsnd.symm⟩

/-! ### 3. Jordan–Weyr canonical form (`iff` + `∃!`) and all-char Chevalley `S + N` (`∃!`) -/

private def IsGLSimilar {K : Type u} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ G : (Matrix (Fin n) (Fin n) K)ˣ, G.val * A * G⁻¹.val = B

private theorem isConj_iff_isGLSimilar {K : Type u} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    IsConj A B ↔ IsGLSimilar A B := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G, ?_⟩
    calc G.val * A * G⁻¹.val = B * G.val * G⁻¹.val := by rw [hG.eq]
      _ = B * (G.val * G⁻¹.val) := Matrix.mul_assoc _ _ _
      _ = B := by rw [Units.mul_inv, Matrix.mul_one]
  · rintro ⟨G, hG⟩
    refine ⟨G, ?_⟩
    change G.val * A = B * G.val
    rw [← hG, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- Direct sum of square blocks indexed by `blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)`. -/
@[expose] def matrixListBlockDiag {K : Type u} [Zero K] :
    (blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) →
    Matrix (Fin (blocks.map Sigma.fst).sum) (Fin (blocks.map Sigma.fst).sum) K
  | [] => fun i => Fin.elim0 i
  | ⟨k, B⟩ :: rest =>
    let R := matrixListBlockDiag rest
    fun i j =>
      if hi : i.val < k then
        if hj : j.val < k then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < k then 0
        else R ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
               ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩

/-- Upper-bidiagonal Jordan block `J_k(μ)` with `μ` on `(i, i)` and `1` on `(i, i + 1)`. -/
@[expose] def jordanBlockMatrix {K : Type u} [CommRing K] (μ : K) (k : ℕ) :
    Matrix (Fin k) (Fin k) K :=
  fun i j => if i = j then μ else if i.val + 1 = j.val then 1 else 0

/-- Block-diagonal Jordan matrix assembled from `bs : List (K × ℕ)`. -/
@[expose] def jordanCanonicalMatrix {K : Type u} [CommRing K] {n : ℕ}
    (bs : List (K × ℕ)) (hn : (bs.map Prod.snd).sum = n) : Matrix (Fin n) (Fin n) K :=
  (matrixListBlockDiag
    (bs.map (fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
      Σ k : ℕ, Matrix (Fin k) (Fin k) K)))).submatrix
    (Fin.cast (by rw [List.map_map]; exact hn.symm))
    (Fin.cast (by rw [List.map_map]; exact hn.symm))

/-- Empty block-diagonal matrix equals `Fin.elim0`. -/
@[simp] theorem matrixListBlockDiag_nil {K : Type u} [Zero K] :
    matrixListBlockDiag ([] : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) = fun i => Fin.elim0 i :=
  rfl

/-- Cons entry formula for `matrixListBlockDiag`. -/
@[simp] theorem matrixListBlockDiag_cons {K : Type u} [Zero K] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (i j : Fin (k + (rest.map Sigma.fst).sum)) :
    matrixListBlockDiag (⟨k, B⟩ :: rest) i j =
      if hi : i.val < k then
        if hj : j.val < k then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < k then 0
        else matrixListBlockDiag rest
          ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
          ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩ :=
  rfl

/-- Valid Jordan block list of total size `n`: every block has size `≥ 1` and `∑ b.snd = n`. -/
@[expose] def IsJordanBlockList {K : Type u} (n : ℕ) (bs : List (K × ℕ)) : Prop :=
  (∀ b ∈ bs, 1 ≤ b.snd) ∧ (bs.map Prod.snd).sum = n

private noncomputable def weyrNullity {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (m : ℕ) : ℕ :=
  Module.finrank K (LinearMap.ker (((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ m).mulVecLin))

private theorem finrank_genEigenspace_eq_weyrNullity {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (m : ℕ) :
    Module.finrank K (Module.End.genEigenspace A.mulVecLin μ m) = weyrNullity A μ m := by
  unfold weyrNullity
  apply congrArg (fun S : Submodule K (Fin n → K) => Module.finrank K S)
  ext v
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, LinearMap.mem_ker]
  have h1 : A.mulVecLin - μ • (1 : Module.End K (Fin n → K)) =
      (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin := by
    refine LinearMap.ext fun w => ?_
    change A.mulVec w - μ • w = (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hpow : (A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ m =
      ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ m).mulVecLin := by
    rw [h1]
    induction m with
    | zero =>
      refine LinearMap.ext fun w => ?_
      change w = (1 : Matrix (Fin n) (Fin n) K).mulVec w
      rw [Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      refine LinearMap.ext fun w => ?_
      change (((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ k).mulVec
        ((A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec w)) =
        (((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ k *
          (A - μ • (1 : Matrix (Fin n) (Fin n) K))).mulVec w)
      rw [Matrix.mulVec_mulVec]
  rw [hpow]

/-! #### Similarity, block-diagonal algebra, and Jordan block nullity / charpoly helpers -/

private theorem units_conj_pow {K : Type u} [CommRing K] {n : ℕ}
    (G : (Matrix (Fin n) (Fin n) K)ˣ) (A : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    (G.val * A * G⁻¹.val) ^ m = G.val * A ^ m * G⁻¹.val := by
  induction m with
  | zero => simp only [pow_zero, Matrix.mul_one, Units.mul_inv]
  | succ r ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹.val G.val, Units.inv_mul, Matrix.one_mul]

private theorem eq_zero_of_units_conj_eq_zero {K : Type u} [CommRing K] {n : ℕ}
    (G : (Matrix (Fin n) (Fin n) K)ˣ) {A : Matrix (Fin n) (Fin n) K}
    (h : G.val * A * G⁻¹.val = 0) : A = 0 := by
  have h2 := congrArg (fun X => G⁻¹.val * X * G.val) h
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at h2
  rw [← Matrix.mul_assoc G⁻¹.val G.val, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] at h2
  exact h2

private theorem isGLSimilar_symm {K : Type u} [CommRing K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (h : IsGLSimilar A B) : IsGLSimilar B A := by
  rcases h with ⟨G, rfl⟩
  refine ⟨G⁻¹, ?_⟩
  simp only [inv_inv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G⁻¹.val, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]

private theorem isGLSimilar_trans {K : Type u} [CommRing K] {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) K} (h₁ : IsGLSimilar A B) (h₂ : IsGLSimilar B C) :
    IsGLSimilar A C := by
  rcases h₁ with ⟨G₁, rfl⟩
  rcases h₂ with ⟨G₂, rfl⟩
  refine ⟨G₂ * G₁, ?_⟩
  simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

private theorem isGLSimilar_of_linearEquiv {K : Type u} [CommRing K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (Φ : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (hcomm : ∀ v : Fin n → K, A.mulVec (Φ v) = Φ (B.mulVec v)) :
    IsGLSimilar A B := by
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Φ.toLinearMap
  let Q : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Φ.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; apply LinearMap.ext; intro v; exact Φ.apply_symm_apply v
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; apply LinearMap.ext; intro v; exact Φ.symm_apply_apply v
  let G : (Matrix (Fin n) (Fin n) K)ˣ := ⟨Q, P, hQP, hPQ⟩
  refine ⟨G, ?_⟩
  have hAP : A * P = P * B := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro v
    have hPm : P.mulVecLin = Φ.toLinearMap := LinearMap.mulVecLin_toMatrix' Φ.toLinearMap
    have hP : ∀ w, P.mulVec w = Φ w := fun w => congrFun (congrArg DFunLike.coe hPm) w
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hP]
    exact hcomm v
  change Q * A * P = B
  rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

private theorem finAddEquiv_blockDiag_eq {K : Type u} [Zero K] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K)) :
    matrixListBlockDiag (⟨k, B⟩ :: rest) =
      (Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  have h_lt : ∀ (x : Fin (k + (rest.map Sigma.fst).sum)) (hx : x.val < k),
      finSumFinEquiv.symm x = Sum.inl ⟨x.val, hx⟩ := fun x hx =>
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp only [finSumFinEquiv_apply_left]; rfl))
  have h_ge : ∀ (x : Fin (k + (rest.map Sigma.fst).sum)) (hx : ¬ x.val < k),
      finSumFinEquiv.symm x =
        Sum.inr ⟨x.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.isLt⟩ := fun x hx =>
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega))
  apply Matrix.ext
  intro (i : Fin (k + (rest.map Sigma.fst).sum)) (j : Fin (k + (rest.map Sigma.fst).sum))
  change (if hi : i.val < k then
      if hj : j.val < k then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < k then 0
      else matrixListBlockDiag rest
        ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
        ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩) =
    (Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)) (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j)
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simp only [hi, hj, ↓reduceDIte, h_lt i hi, h_lt j hj, Matrix.fromBlocks_apply₁₁]
  · simp only [hi, hj, ↓reduceDIte, h_lt i hi, h_ge j hj, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
  · simp only [hi, hj, ↓reduceDIte, h_ge i hi, h_lt j hj, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
  · simp only [hi, hj, ↓reduceDIte, h_ge i hi, h_ge j hj, Matrix.fromBlocks_apply₂₂]

private theorem matrixListBlockDiag_offDiag_zero {K : Type u} [Zero K]
    (blocks : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (hblocks : ∀ b ∈ blocks, ∀ i j : Fin b.fst, i ≠ j → b.snd i j = 0)
    {a c : Fin (blocks.map Sigma.fst).sum} (hac : a ≠ c) :
    matrixListBlockDiag blocks a c = 0 := by
  induction blocks with
  | nil => exact Fin.elim0 a
  | cons hd tl ih =>
    rcases hd with ⟨k, B⟩
    revert a c
    intro (a : Fin (k + (tl.map Sigma.fst).sum)) (c : Fin (k + (tl.map Sigma.fst).sum)) hac
    change (if ha : a.val < k then
        if hc : c.val < k then B ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < k then 0
        else matrixListBlockDiag tl
          ⟨a.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp ha) a.isLt⟩
          ⟨c.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hc) c.isLt⟩) = 0
    by_cases ha : a.val < k <;> by_cases hc : c.val < k
    · simp only [ha, hc, ↓reduceDIte]
      exact hblocks ⟨k, B⟩ List.mem_cons_self ⟨a.val, ha⟩ ⟨c.val, hc⟩
        (fun h => hac (Fin.ext (congrArg (Fin.val (n := k)) h)))
    · simp only [ha, hc, ↓reduceDIte]
    · simp only [ha, hc, ↓reduceDIte]
    · simp only [ha, hc, ↓reduceDIte]
      apply ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact hac (Fin.ext (by omega))

private theorem matrixListBlockDiag_eq_zero {K : Type u} [Zero K]
    (blocks : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (hblocks : ∀ b ∈ blocks, b.snd = 0) :
    matrixListBlockDiag blocks = 0 := by
  induction blocks with
  | nil => ext i; exact Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨k, B⟩
    have hB : B = 0 := hblocks ⟨k, B⟩ List.mem_cons_self
    apply Matrix.ext
    intro (a : Fin (k + (tl.map Sigma.fst).sum)) (c : Fin (k + (tl.map Sigma.fst).sum))
    change (if ha : a.val < k then
        if hc : c.val < k then B ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < k then 0
        else matrixListBlockDiag tl
          ⟨a.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp ha) a.isLt⟩
          ⟨c.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hc) c.isLt⟩) = 0
    by_cases ha : a.val < k <;> by_cases hc : c.val < k
    · simp only [ha, hc, ↓reduceDIte, hB, Matrix.zero_apply]
    · simp only [ha, hc, ↓reduceDIte]
    · simp only [ha, hc, ↓reduceDIte]
    · simp only [ha, hc, ↓reduceDIte, ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb)),
        Matrix.zero_apply]

private theorem matrixListBlockDiag_cons_mulVec_inl {K : Type u} [CommRing K] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (w : Fin (k + (rest.map Sigma.fst).sum) → K) (r : Fin k) :
    (matrixListBlockDiag (⟨k, B⟩ :: rest)).mulVec w (finSumFinEquiv (Sum.inl r)) =
      B.mulVec (fun x => w (finSumFinEquiv (Sum.inl x))) r := by
  let e := finSumFinEquiv (m := k) (n := (rest.map Sigma.fst).sum)
  rw [finAddEquiv_blockDiag_eq B rest]
  change ((Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)).submatrix e.symm e.symm).mulVec w
    (e (Sum.inl r)) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h0 : ∑ x : Fin (rest.map Sigma.fst).sum,
      (Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)) (Sum.inl r)
        (e.symm (e (Sum.inr x))) * w (e (Sum.inr x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; rfl

private theorem matrixListBlockDiag_cons_mulVec_inr {K : Type u} [CommRing K] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (w : Fin (k + (rest.map Sigma.fst).sum) → K) (r : Fin (rest.map Sigma.fst).sum) :
    (matrixListBlockDiag (⟨k, B⟩ :: rest)).mulVec w (finSumFinEquiv (Sum.inr r)) =
      (matrixListBlockDiag rest).mulVec (fun x => w (finSumFinEquiv (Sum.inr x))) r := by
  let e := finSumFinEquiv (m := k) (n := (rest.map Sigma.fst).sum)
  rw [finAddEquiv_blockDiag_eq B rest]
  change ((Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)).submatrix e.symm e.symm).mulVec w
    (e (Sum.inr r)) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h0 : ∑ x : Fin k,
      (Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)) (Sum.inr r)
        (e.symm (e (Sum.inl x))) * w (e (Sum.inl x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]; rfl

private theorem matrix_submatrix_cast_ker_finrank {K : Type u} [Field K] {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (M : Matrix (Fin m₂) (Fin m₂) K) :
    Module.finrank K (LinearMap.ker (M.submatrix (Fin.cast h) (Fin.cast h)).mulVecLin) =
      Module.finrank K (LinearMap.ker M.mulVecLin) := by
  subst h; rfl

private theorem aeval_submatrix_equiv {K : Type u} [CommRing K]
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (eqv : α ≃ β) (M : Matrix α α K) (P : Polynomial K) :
    Polynomial.aeval (M.submatrix eqv.symm eqv.symm) P =
      (Polynomial.aeval M P).submatrix eqv.symm eqv.symm := by
  let φ : Matrix α α K →ₐ[K] Matrix β β K := (Matrix.reindexAlgEquiv K K eqv).toAlgHom
  have hφ : ∀ X : Matrix α α K, φ X = X.submatrix eqv.symm eqv.symm := fun _ => rfl
  rw [← hφ, Polynomial.aeval_algHom_apply, hφ]

private theorem matrixListBlockDiag_map_aeval {K : Type u} [CommRing K]
    (blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) (P : Polynomial K) :
    Polynomial.aeval (matrixListBlockDiag blocks) P =
      (matrixListBlockDiag (blocks.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast (by rw [List.map_map]; rfl))
        (Fin.cast (by rw [List.map_map]; rfl)) := by
  have hfb_aeval : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (M₁ : Matrix α α K) (M₂ : Matrix β β K) (Q : Polynomial K),
      Polynomial.aeval (Matrix.fromBlocks M₁ 0 0 M₂) Q =
        Matrix.fromBlocks (Polynomial.aeval M₁ Q) 0 0 (Polynomial.aeval M₂ Q) := by
    intro α β _ _ _ _ M₁ M₂ Q
    let φ : (Matrix α α K × Matrix β β K) →ₐ[K] Matrix (α ⊕ β) (α ⊕ β) K :=
      { toFun := fun p => Matrix.fromBlocks p.fst 0 0 p.snd
        map_one' := Matrix.fromBlocks_one
        map_mul' := fun p q => by
          simp only [Prod.fst_mul, Prod.snd_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, zero_add]
        map_zero' := Matrix.fromBlocks_zero
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.fromBlocks_add, add_zero]
        commutes' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          ext i j
          cases i <;> cases j <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
            Prod.snd_one, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
            Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Matrix.zero_apply, smul_zero] }
    have h1 : Polynomial.aeval (Matrix.fromBlocks M₁ 0 0 M₂) Q = φ (Polynomial.aeval (M₁, M₂) Q) :=
      Polynomial.aeval_algHom_apply φ (M₁, M₂) Q
    have hfst : (Polynomial.aeval (M₁, M₂) Q).fst = Polynomial.aeval M₁ Q :=
      (Polynomial.aeval_algHom_apply (AlgHom.fst K (Matrix α α K) (Matrix β β K)) (M₁, M₂) Q).symm
    have hsnd : (Polynomial.aeval (M₁, M₂) Q).snd = Polynomial.aeval M₂ Q :=
      (Polynomial.aeval_algHom_apply (AlgHom.snd K (Matrix α α K) (Matrix β β K)) (M₁, M₂) Q).symm
    rw [h1]
    change Matrix.fromBlocks (Polynomial.aeval (M₁, M₂) Q).fst 0 0
      (Polynomial.aeval (M₁, M₂) Q).snd = _
    rw [hfst, hsnd]
  induction blocks with
  | nil =>
    ext i; exact Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨k, B⟩
    have hfrom := finAddEquiv_blockDiag_eq B tl
    have hfrom_P := finAddEquiv_blockDiag_eq (Polynomial.aeval B P)
      (tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)
    let e := finSumFinEquiv (m := k) (n := (tl.map Sigma.fst).sum)
    rw [hfrom]
    have hstep := aeval_submatrix_equiv e (Matrix.fromBlocks B 0 0 (matrixListBlockDiag tl)) P
    change Polynomial.aeval ((Matrix.fromBlocks B 0 0 (matrixListBlockDiag tl)).submatrix
      e.symm e.symm) P = _
    rw [hstep, hfb_aeval B (matrixListBlockDiag tl) P, ih]
    apply Matrix.ext
    intro (i : Fin (k + (tl.map Sigma.fst).sum)) (j : Fin (k + (tl.map Sigma.fst).sum))
    have hcast_eq : k + (tl.map Sigma.fst).sum =
        k + ((tl.map fun b => (⟨b.fst, Polynomial.aeval b.snd P⟩ :
          Σ r, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum := by
      rw [List.map_map]; rfl
    change (Matrix.fromBlocks (Polynomial.aeval B P) 0 0
      ((matrixListBlockDiag (tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast (by rw [List.map_map]; rfl)) (Fin.cast (by rw [List.map_map]; rfl))))
        (e.symm i) (e.symm j) =
      matrixListBlockDiag (⟨k, Polynomial.aeval B P⟩ ::
        tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)
        (Fin.cast hcast_eq i) (Fin.cast hcast_eq j)
    rw [hfrom_P]
    change (Matrix.fromBlocks (Polynomial.aeval B P) 0 0
      ((matrixListBlockDiag (tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast (by rw [List.map_map]; rfl)) (Fin.cast (by rw [List.map_map]; rfl))))
        (e.symm i) (e.symm j) =
      (Matrix.fromBlocks (Polynomial.aeval B P) 0 0
        (matrixListBlockDiag (tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)))
        (finSumFinEquiv.symm (Fin.cast hcast_eq i))
        (finSumFinEquiv.symm (Fin.cast hcast_eq j))
    have hinl : ∀ (x : Fin (k + (tl.map Sigma.fst).sum)) (x1 : Fin k),
        e.symm x = Sum.inl x1 →
        finSumFinEquiv.symm (Fin.cast hcast_eq x) = Sum.inl x1 := fun x x1 hx => by
      apply finSumFinEquiv.symm_apply_eq.mpr
      have hv := congrArg Fin.val (e.symm_apply_eq.mp hx)
      exact Fin.ext (by
        simp only [Fin.val_cast, e, finSumFinEquiv_apply_left, Fin.val_castAdd] at hv ⊢
        exact hv)
    have hinr : ∀ (x : Fin (k + (tl.map Sigma.fst).sum)) (x2 : Fin (tl.map Sigma.fst).sum),
        e.symm x = Sum.inr x2 →
        finSumFinEquiv.symm (Fin.cast hcast_eq x) =
          Sum.inr (Fin.cast (by rw [List.map_map]; rfl) x2) := fun x x2 hx => by
      apply finSumFinEquiv.symm_apply_eq.mpr
      have hv := congrArg Fin.val (e.symm_apply_eq.mp hx)
      exact Fin.ext (by
        simp only [Fin.val_cast, e, finSumFinEquiv_apply_right, Fin.val_natAdd] at hv ⊢
        exact hv)
    cases h1 : e.symm i with
    | inl i1 =>
      cases h2 : e.symm j with
      | inl j1 =>
        simp only [hinl i i1 h1, hinl j j1 h2, Matrix.fromBlocks_apply₁₁]
      | inr j2 =>
        simp only [hinl i i1 h1, hinr j j2 h2, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr i2 =>
      cases h2 : e.symm j with
      | inl j1 =>
        simp only [hinr i i2 h1, hinl j j1 h2, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j2 =>
        simp only [hinr i i2 h1, hinr j j2 h2, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]

private theorem jordanCanonicalMatrix_aeval {K : Type u} [CommRing K] {n : ℕ}
    (bs : List (K × ℕ)) (hn : (bs.map Prod.snd).sum = n) (P : Polynomial K) :
    Polynomial.aeval (jordanCanonicalMatrix bs hn) P =
      (matrixListBlockDiag
        (bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P⟩ :
          Σ r : ℕ, Matrix (Fin r) (Fin r) K))).submatrix
        (Fin.cast (by rw [List.map_map]; exact hn.symm))
        (Fin.cast (by rw [List.map_map]; exact hn.symm)) := by
  let blocks : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K) :=
    bs.map fun b => ⟨b.snd, jordanBlockMatrix b.fst b.snd⟩
  have hcast : (blocks.map Sigma.fst).sum = n := by simp only [blocks, List.map_map]; exact hn
  let eCast : Fin (blocks.map Sigma.fst).sum ≃ Fin n := (Fin.castOrderIso hcast).toEquiv
  have h1 : Polynomial.aeval (jordanCanonicalMatrix bs hn) P =
      (Polynomial.aeval (matrixListBlockDiag blocks) P).submatrix eCast.symm eCast.symm :=
    aeval_submatrix_equiv eCast (matrixListBlockDiag blocks) P
  rw [h1, matrixListBlockDiag_map_aeval blocks P]
  have hmap : (blocks.map fun b => (⟨b.fst, Polynomial.aeval b.snd P⟩ :
      Σ r : ℕ, Matrix (Fin r) (Fin r) K)) =
      bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P⟩ :
        Σ r : ℕ, Matrix (Fin r) (Fin r) K) := by
    simp only [blocks, List.map_map]; rfl
  have hcast_diag : ∀ {L₁ L₂ : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K)} (hL : L₁ = L₂)
      (h1 : n = (L₁.map Sigma.fst).sum) (h2 : n = (L₂.map Sigma.fst).sum),
      (matrixListBlockDiag L₁).submatrix (Fin.cast h1) (Fin.cast h1) =
        (matrixListBlockDiag L₂).submatrix (Fin.cast h2) (Fin.cast h2) := by
    rintro L _ rfl _ _; rfl
  have h1' : n = ((blocks.map fun b => (⟨b.fst, Polynomial.aeval b.snd P⟩ :
      Σ r : ℕ, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum := by
    rw [List.map_map]; exact hcast.symm
  have h2' : n = ((bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P⟩ :
      Σ r : ℕ, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum := by
    rw [List.map_map]; exact hn.symm
  have hsub : ∀ hbl, ((matrixListBlockDiag
      (blocks.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
      (Fin.cast hbl) (Fin.cast hbl)).submatrix eCast.symm eCast.symm =
      (matrixListBlockDiag (blocks.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast h1') (Fin.cast h1') := fun _ => Matrix.ext fun _ _ => rfl
  exact (hsub _).trans (hcast_diag hmap h1' h2')

private theorem matrixListBlockDiag_charpoly {K : Type u} [CommRing K]
    (blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) :
    (matrixListBlockDiag blocks).charpoly = (blocks.map fun b => b.snd.charpoly).prod := by
  induction blocks with
  | nil =>
    change (matrixListBlockDiag ([] : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K))).charpoly = 1
    let _ : IsEmpty (Fin (([] : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)).map Sigma.fst).sum) :=
      ⟨fun i => Fin.elim0 i⟩
    exact Matrix.charpoly_isEmpty
  | cons hd tl ih =>
    rcases hd with ⟨k, B⟩
    rw [finAddEquiv_blockDiag_eq B tl]
    have hreidx : ((Matrix.fromBlocks B 0 0 (matrixListBlockDiag tl)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).charpoly =
        (Matrix.fromBlocks B 0 0 (matrixListBlockDiag tl)).charpoly :=
      Matrix.charpoly_reindex finSumFinEquiv _
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks B 0 0 (matrixListBlockDiag tl))).charpoly = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, ih, List.map_cons,
      List.prod_cons]

private theorem matrixListBlockDiag_ker_finrank {K : Type u} [Field K]
    (blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) :
    Module.finrank K (LinearMap.ker (matrixListBlockDiag blocks).mulVecLin) =
      (blocks.map fun b => Module.finrank K (LinearMap.ker b.snd.mulVecLin)).sum := by
  induction blocks with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have : Subsingleton (LinearMap.ker
        (matrixListBlockDiag ([] : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K))).mulVecLin) :=
      ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    exact Module.finrank_zero_of_subsingleton
  | cons hd tl ih =>
    rcases hd with ⟨k, B⟩
    let R := matrixListBlockDiag tl
    let e := finSumFinEquiv (m := k) (n := (tl.map Sigma.fst).sum)
    let kerEquiv :
        LinearMap.ker (matrixListBlockDiag (⟨k, B⟩ :: tl)).mulVecLin ≃ₗ[K]
        (LinearMap.ker B.mulVecLin × LinearMap.ker R.mulVecLin) := by
      have hmul : ∀ (v : Fin (k + (tl.map Sigma.fst).sum) → K),
          (matrixListBlockDiag (⟨k, B⟩ :: tl)).mulVec v = 0 ↔
            B.mulVec (fun i => v (e (Sum.inl i))) = 0 ∧
            R.mulVec (fun j => v (e (Sum.inr j))) = 0 := by
        intro v
        constructor
        · intro hv
          constructor
          · funext i
            rw [← matrixListBlockDiag_cons_mulVec_inl B tl v i]
            exact congrFun hv (e (Sum.inl i))
          · funext j
            rw [← matrixListBlockDiag_cons_mulVec_inr B tl v j]
            exact congrFun hv (e (Sum.inr j))
        · rintro ⟨hB, hR⟩
          funext (x : Fin (k + (tl.map Sigma.fst).sum))
          cases hx : e.symm x with
          | inl i =>
            have hxe : x = e (Sum.inl i) := e.symm_apply_eq.mp hx
            rw [hxe]
            exact (matrixListBlockDiag_cons_mulVec_inl B tl v i).trans (congrFun hB i)
          | inr j =>
            have hxe : x = e (Sum.inr j) := e.symm_apply_eq.mp hx
            rw [hxe]
            exact (matrixListBlockDiag_cons_mulVec_inr B tl v j).trans (congrFun hR j)
      refine
        { toFun := fun v =>
            (⟨fun i => v.val (e (Sum.inl i)), ((hmul v.val).mp v.property).left⟩,
             ⟨fun j => v.val (e (Sum.inr j)), ((hmul v.val).mp v.property).right⟩)
          invFun := fun p =>
            ⟨fun (x : Fin (k + (tl.map Sigma.fst).sum)) => Sum.elim p.fst.val p.snd.val (e.symm x),
              (hmul _).mpr ⟨by
                have h1 : (fun i => Sum.elim p.fst.val p.snd.val (e.symm (e (Sum.inl i)))) =
                    p.fst.val := funext fun i => by simp only [Equiv.symm_apply_apply, Sum.elim_inl]
                rw [h1]; exact p.fst.property,
              by
                have h2 : (fun j => Sum.elim p.fst.val p.snd.val (e.symm (e (Sum.inr j)))) =
                    p.snd.val := funext fun j => by simp only [Equiv.symm_apply_apply, Sum.elim_inr]
                rw [h2]; exact p.snd.property⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => Subtype.ext (funext fun (x : Fin (k + (tl.map Sigma.fst).sum)) => by
            change Sum.elim (fun i => v.val (e (Sum.inl i)))
              (fun j => v.val (e (Sum.inr j))) (e.symm x) = v.val x
            cases hx : e.symm x with
            | inl i =>
              have hxe : e (Sum.inl i) = x := (e.symm_apply_eq.mp hx).symm
              rw [Sum.elim_inl, hxe]
            | inr j =>
              have hxe : e (Sum.inr j) = x := (e.symm_apply_eq.mp hx).symm
              rw [Sum.elim_inr, hxe])
          right_inv := fun p => Prod.ext
            (Subtype.ext (funext fun i => by simp only [Equiv.symm_apply_apply, Sum.elim_inl]))
            (Subtype.ext (funext fun j => by simp only [Equiv.symm_apply_apply, Sum.elim_inr])) }
    rw [LinearEquiv.finrank_eq kerEquiv, Module.finrank_prod, ih, List.map_cons, List.sum_cons]

private theorem jordanBlockMatrix_charpoly {K : Type u} [CommRing K] (μ : K) (k : ℕ) :
    (jordanBlockMatrix μ k).charpoly = (Polynomial.X - Polynomial.C μ) ^ k := by
  have hut : (jordanBlockMatrix μ k).charmatrix.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    rw [Matrix.charmatrix_apply_ne _ _ _ hne]
    have h0 : jordanBlockMatrix μ k i j = 0 := by
      simp only [jordanBlockMatrix, hne, ↓reduceIte]
      have hlt : ¬ (i.val + 1 = j.val) := by
        have : j.val < i.val := hij; omega
      simp only [hlt, ↓reduceIte]
    rw [h0, map_zero, neg_zero]
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hut]
  simp only [Matrix.charmatrix_apply_eq, jordanBlockMatrix, ↓reduceIte, Finset.prod_const,
    Finset.card_fin]

private theorem jordanBlockMatrix_sub_pow_ker_finrank {K : Type u} [Field K] [DecidableEq K]
    (lam μ : K) (k m : ℕ) :
    Module.finrank K
      (LinearMap.ker
        (((jordanBlockMatrix lam k - μ • (1 : Matrix (Fin k) (Fin k) K)) ^ m).mulVecLin)) =
      if lam = μ then min k m else 0 := by
  by_cases hlm : lam = μ
  · subst hlm
    simp only [↓reduceIte]
    let N : Matrix (Fin k) (Fin k) K := jordanBlockMatrix lam k - lam • 1
    have hN_apply : ∀ i j : Fin k, N i j = if i.val + 1 = j.val then 1 else 0 := by
      intro i j
      simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlockMatrix,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij
        have hne : ¬ (i.val + 1 = i.val) := by omega
        simp only [↓reduceIte, sub_self, hne]
      · simp only [hij, ↓reduceIte, sub_zero]
    have hN_pow : ∀ r : ℕ, ∀ i j : Fin k, (N ^ r) i j = if i.val + r = j.val then 1 else 0 := by
      intro r
      induction r with
      | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
      | succ r ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        by_cases hlt : i.val + r < k
        · let mid : Fin k := ⟨i.val + r, hlt⟩
          rw [Finset.sum_eq_single mid]
          · rw [ih i mid, hN_apply mid j]
            simp only [mid, ↓reduceIte, one_mul, Nat.add_assoc]
          · intro t _ ht
            rw [ih i t]
            have hne : ¬ (i.val + r = t.val) := fun h => ht (Fin.ext h.symm)
            simp only [hne, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hne : ¬ (i.val + (r + 1) = j.val) := by have := j.isLt; omega
          simp only [hne, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro t _
          rw [ih i t]
          have hnet : ¬ (i.val + r = t.val) := by have := t.isLt; omega
          simp only [hnet, ↓reduceIte, zero_mul]
    have hker_iff : ∀ v : Fin k → K,
        v ∈ LinearMap.ker (N ^ m).mulVecLin ↔ ∀ j : Fin k, m ≤ j.val → v j = 0 := by
      intro v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hv j hj
        have hi : j.val - m < k := by have := j.isLt; omega
        have hev := congrFun hv ⟨j.val - m, hi⟩
        simp only [Matrix.mulVec, dotProduct, hN_pow, Pi.zero_apply] at hev
        rw [Finset.sum_eq_single j] at hev
        · have heq : j.val - m + m = j.val := Nat.sub_add_cancel hj
          simpa only [heq, ↓reduceIte, one_mul] using hev
        · intro t _ ht
          have hne : ¬ (j.val - m + m = t.val) := fun h =>
            ht (Fin.ext (by rw [Nat.sub_add_cancel hj] at h; exact h.symm))
          simp only [hne, ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro hv
        funext i
        simp only [Matrix.mulVec, dotProduct, hN_pow, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro j _
        by_cases heq : i.val + m = j.val
        · rw [hv j (by omega), mul_zero]
        · simp only [heq, ↓reduceIte, zero_mul]
    let eqv : LinearMap.ker (N ^ m).mulVecLin ≃ₗ[K] (Fin (min k m) → K) :=
      { toFun := fun v i => v.val ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left k m)⟩
        invFun := fun c =>
          ⟨fun j => if hj : j.val < min k m then c ⟨j.val, hj⟩ else 0,
            (hker_iff _).mpr fun j hj => by
              have hnot : ¬ (j.val < min k m) := by omega
              simp only [hnot, ↓reduceDIte]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => Subtype.ext (funext fun j => by
          by_cases hj : j.val < min k m
          · simp only [hj, ↓reduceDIte]
          · simp only [hj, ↓reduceDIte]
            have hge : m ≤ j.val := by have := j.isLt; omega
            exact ((hker_iff v.val).mp v.property j hge).symm)
        right_inv := fun c => funext fun i => by
          simp only [i.isLt, ↓reduceDIte] }
    rw [LinearEquiv.finrank_eq eqv, Module.finrank_fin_fun]
  · simp only [hlm, ↓reduceIte]
    let M : Matrix (Fin k) (Fin k) K := jordanBlockMatrix lam k - μ • 1
    have hut : M.BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hlt : ¬ (i.val + 1 = j.val) := by have : j.val < i.val := hij; omega
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlockMatrix,
        hne, hlt, ↓reduceIte, smul_zero, sub_self]
    have hdet : (M ^ m).det ≠ 0 := by
      rw [Matrix.det_pow, Matrix.det_of_isUpperTriangular hut]
      have hdiag : ∀ i : Fin k, M i i = lam - μ := fun i => by
        simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlockMatrix,
          ↓reduceIte, smul_eq_mul, mul_one]
      simp only [hdiag, Finset.prod_const, Finset.card_fin]
      exact pow_ne_zero m (pow_ne_zero k (sub_ne_zero.mpr hlm))
    have hker : LinearMap.ker (M ^ m).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hu : IsUnit (M ^ m).det := hdet.isUnit
      let invM := (M ^ m)⁻¹
      have h1 : invM * (M ^ m) = 1 := Matrix.nonsing_inv_mul _ hu
      have hv0 : (M ^ m).mulVec v = 0 := hv
      calc v = (1 : Matrix (Fin k) (Fin k) K).mulVec v := (Matrix.one_mulVec v).symm
        _ = (invM * (M ^ m)).mulVec v := by rw [h1]
        _ = invM.mulVec ((M ^ m).mulVec v) := (Matrix.mulVec_mulVec v invM (M ^ m)).symm
        _ = invM.mulVec 0 := by rw [hv0]
        _ = 0 := Matrix.mulVec_zero invM
    rw [hker]
    exact Module.finrank_zero_of_subsingleton

private theorem weyrNullity_of_isGLSimilar {K : Type u} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hsim : IsGLSimilar A B) (μ : K) (m : ℕ) :
    weyrNullity A μ m = weyrNullity B μ m := by
  rcases hsim with ⟨G, rfl⟩
  have hconj : (G.val * A * G⁻¹.val - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ m =
      G.val * (A - μ • 1) ^ m * G⁻¹.val := by
    have h1 : G.val * A * G⁻¹.val - μ • (1 : Matrix (Fin n) (Fin n) K) =
        G.val * (A - μ • 1) * G⁻¹.val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Units.mul_inv]
    rw [h1, units_conj_pow]
  unfold weyrNullity
  rw [hconj]
  let e : LinearMap.ker ((A - μ • 1) ^ m).mulVecLin ≃ₗ[K]
      LinearMap.ker (G.val * (A - μ • 1) ^ m * G⁻¹.val).mulVecLin :=
    { toFun := fun v => ⟨G.val.mulVec v.val, by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hv : ((A - μ • 1) ^ m).mulVec v.val = 0 := v.property
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
      invFun := fun w => ⟨G⁻¹.val.mulVec w.val, by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hw : (G.val * (A - μ • 1) ^ m * G⁻¹.val).mulVec w.val = 0 := w.property
        have h2 := congrArg G⁻¹.val.mulVec hw
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Units.inv_mul, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
        exact h2⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add G.val u.val v.val)
      map_smul' := fun r v => Subtype.ext (by
        simp only [RingHom.id_apply]; exact Matrix.mulVec_smul G.val r v.val)
      left_inv := fun v => Subtype.ext (by
        simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
      right_inv := fun w => Subtype.ext (by
        simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]) }
  exact LinearEquiv.finrank_eq e

/-- E. Weyr's (1885) generalized-eigenspace dimension formula on Mathlib's
`Module.End.genEigenspace`. -/
theorem weyr_genEigenspace_finrank {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {bs : List (K × ℕ)} (hbs : IsJordanBlockList n bs)
    (hsim : IsConj A (jordanCanonicalMatrix bs hbs.right)) (μ : K) (m : ℕ) :
    Module.finrank K (Module.End.genEigenspace A.mulVecLin μ m) =
      (bs.map (fun b => if b.fst = μ then min b.snd m else 0)).sum := by
  rw [finrank_genEigenspace_eq_weyrNullity,
    weyrNullity_of_isGLSimilar ((isConj_iff_isGLSimilar _ _).mp hsim) μ m]
  unfold weyrNullity
  let P : Polynomial K := (Polynomial.X - Polynomial.C μ) ^ m
  have haeval_P : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) K),
      Polynomial.aeval M P = (M - μ • (1 : Matrix (Fin d) (Fin d) K)) ^ m := fun M => by
    simp only [P, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
  rw [← haeval_P (jordanCanonicalMatrix bs hbs.right), jordanCanonicalMatrix_aeval bs hbs.right P,
    matrix_submatrix_cast_ker_finrank, matrixListBlockDiag_ker_finrank]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply]
  rw [haeval_P (jordanBlockMatrix b.fst b.snd)]
  exact jordanBlockMatrix_sub_pow_ker_finrank b.fst μ b.snd m

/-- E. Weyr's (1885) exact second-difference Jordan block multiplicity formula on Mathlib's
`Module.End.genEigenspace`. -/
theorem jordan_block_count_eq_second_diff {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {bs : List (K × ℕ)} (hbs : IsJordanBlockList n bs)
    (hsim : IsConj A (jordanCanonicalMatrix bs hbs.right)) (μ : K) {k : ℕ} (hk : 1 ≤ k) :
    (bs : Multiset (K × ℕ)).count (μ, k) =
      2 * Module.finrank K (Module.End.genEigenspace A.mulVecLin μ (k : ℕ)) -
        Module.finrank K (Module.End.genEigenspace A.mulVecLin μ ((k - 1 : ℕ) : ℕ∞)) -
        Module.finrank K (Module.End.genEigenspace A.mulVecLin μ ((k + 1 : ℕ) : ℕ∞)) := by
  rw [weyr_genEigenspace_finrank A hbs hsim μ k,
    weyr_genEigenspace_finrank A hbs hsim μ (k - 1),
    weyr_genEigenspace_finrank A hbs hsim μ (k + 1)]
  clear A hbs hsim
  have hterm : ∀ b : K × ℕ,
      2 * (if b.fst = μ then min b.snd k else 0) =
        (if b.fst = μ then min b.snd (k - 1) else 0) +
        (if b.fst = μ then min b.snd (k + 1) else 0) +
        if (μ, k) = b then 1 else 0 := by
    rintro ⟨a, m⟩
    by_cases h1 : a = μ
    · subst h1
      rcases lt_trichotomy m k with hlt | hmk | hgt
      · have hne : (a, k) ≠ (a, m) := fun h => ne_of_lt hlt (Prod.mk.inj h).right.symm
        have hle1 : m ≤ k - 1 := Nat.le_sub_one_of_lt hlt
        simp only [↓reduceIte, hne, min_eq_left (le_of_lt hlt), min_eq_left hle1,
          min_eq_left (Nat.le_succ_of_le (le_of_lt hlt)), add_zero, two_mul]
      · subst hmk
        have hle1 : m - 1 ≤ m := Nat.sub_le m 1
        simp only [↓reduceIte, min_self, min_eq_right hle1, min_eq_left (Nat.le_succ m)]
        omega
      · have hne : (a, k) ≠ (a, m) := fun h => ne_of_gt hgt (Prod.mk.inj h).right.symm
        have hle1 : k - 1 ≤ m := le_trans (Nat.sub_le k 1) (le_of_lt hgt)
        simp only [↓reduceIte, hne, min_eq_right (le_of_lt hgt), min_eq_right hle1,
          min_eq_right (Nat.succ_le_of_lt hgt), add_zero]
        omega
    · have hne : (μ, k) ≠ (a, m) := fun h => h1 (Prod.mk.inj h).left.symm
      simp only [h1, hne, ↓reduceIte]
  have hadd : ∀ L : List (K × ℕ),
      2 * (L.map (fun b => if b.fst = μ then min b.snd k else 0)).sum =
        (L.map (fun b => if b.fst = μ then min b.snd (k - 1) else 0)).sum +
        (L.map (fun b => if b.fst = μ then min b.snd (k + 1) else 0)).sum +
        (L : Multiset (K × ℕ)).count (μ, k) := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, Multiset.coe_nil, Multiset.count_zero,
        mul_zero, add_zero]
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.count_cons, mul_add]
      rw [hterm hd, ih]
      ac_rfl
  have h := hadd bs
  omega

/-! #### `K[X]`-module `PolyMod A` and cyclic Jordan block equivalence -/

private structure PolyMod {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) where
  vec : Fin n → K

private theorem polyMod_ext {K : Type u} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {x y : PolyMod A} (h : x.vec = y.vec) : x = y := by
  cases x; cases y; congr

private instance instAddCommGroupPolyMod {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : AddCommGroup (PolyMod A) where
  add x y := ⟨x.vec + y.vec⟩
  zero := ⟨0⟩
  neg x := ⟨-x.vec⟩
  sub x y := ⟨x.vec - y.vec⟩
  nsmul m x := ⟨m • x.vec⟩
  zsmul m x := ⟨m • x.vec⟩
  add_assoc _ _ _ := polyMod_ext (add_assoc _ _ _)
  zero_add _ := polyMod_ext (zero_add _)
  add_zero _ := polyMod_ext (add_zero _)
  nsmul_zero _ := polyMod_ext (zero_smul _ _)
  nsmul_succ _ _ := polyMod_ext (succ_nsmul _ _)
  zsmul_zero' _ := polyMod_ext (zero_smul _ _)
  zsmul_succ' m x := polyMod_ext (by
    change ((m + 1 : ℕ) : ℤ) • x.vec = (m : ℤ) • x.vec + x.vec
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' m x := polyMod_ext (funext fun i => by
    change (Int.negSucc m • x.vec) i = -(((m + 1 : ℕ) : ℤ) • x.vec) i
    rw [Int.negSucc_eq, neg_smul, Pi.neg_apply, Nat.cast_succ])
  neg_add_cancel _ := polyMod_ext (neg_add_cancel _)
  add_comm _ _ := polyMod_ext (add_comm _ _)
  sub_eq_add_neg _ _ := polyMod_ext (sub_eq_add_neg _ _)

private instance instModuleKPolyMod {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Module K (PolyMod A) where
  smul r x := ⟨r • x.vec⟩
  one_smul _ := polyMod_ext (one_smul _ _)
  mul_smul _ _ _ := polyMod_ext (mul_smul _ _ _)
  smul_zero _ := polyMod_ext (smul_zero _)
  smul_add _ _ _ := polyMod_ext (smul_add _ _ _)
  add_smul _ _ _ := polyMod_ext (add_smul _ _ _)
  zero_smul _ := polyMod_ext (zero_smul _ _)

private noncomputable instance instModulePolyMod {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Module (Polynomial K) (PolyMod A) where
  smul P x := ⟨(Polynomial.aeval A P).mulVec x.vec⟩
  one_smul x := polyMod_ext (by
    change (Polynomial.aeval A 1).mulVec x.vec = x.vec
    rw [map_one, Matrix.one_mulVec])
  mul_smul P Q x := polyMod_ext (by
    change (Polynomial.aeval A (P * Q)).mulVec x.vec =
      (Polynomial.aeval A P).mulVec ((Polynomial.aeval A Q).mulVec x.vec)
    rw [map_mul, Matrix.mulVec_mulVec])
  smul_zero P := polyMod_ext (by
    change (Polynomial.aeval A P).mulVec 0 = 0
    exact Matrix.mulVec_zero _)
  smul_add P x y := polyMod_ext (by
    change (Polynomial.aeval A P).mulVec (x.vec + y.vec) =
      (Polynomial.aeval A P).mulVec x.vec + (Polynomial.aeval A P).mulVec y.vec
    exact Matrix.mulVec_add _ _ _)
  add_smul P Q x := polyMod_ext (by
    change (Polynomial.aeval A (P + Q)).mulVec x.vec =
      (Polynomial.aeval A P).mulVec x.vec + (Polynomial.aeval A Q).mulVec x.vec
    rw [map_add, Matrix.add_mulVec])
  zero_smul x := polyMod_ext (by
    change (Polynomial.aeval A 0).mulVec x.vec = 0
    rw [map_zero, Matrix.zero_mulVec])

private theorem polyMod_finite {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Module.Finite (Polynomial K) (PolyMod A) := by
  classical
  refine Module.Finite.of_surjective
    (Fintype.linearCombination (Polynomial K) (fun i : Fin n => (⟨Pi.single i 1⟩ : PolyMod A))) ?_
  intro x
  refine ⟨fun i => Polynomial.C (x.vec i), ?_⟩
  apply polyMod_ext
  funext j
  have hsum : (Fintype.linearCombination (Polynomial K)
      (fun i : Fin n => (⟨Pi.single i 1⟩ : PolyMod A))
      (fun i => Polynomial.C (x.vec i))).vec j =
      ∑ i : Fin n, ((Polynomial.aeval A (Polynomial.C (x.vec i))).mulVec (Pi.single i 1)) j := by
    simp only [Fintype.linearCombination_apply]
    have hvec : ∀ (s : Finset (Fin n)) (g : Fin n → PolyMod A),
        (∑ i ∈ s, g i).vec j = ∑ i ∈ s, (g i).vec j := by
      intro s g
      induction s using Finset.induction with
      | empty => rfl
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).vec j + (∑ i ∈ s', g i).vec j = _
        rw [ih]
    exact hvec Finset.univ (fun i => Polynomial.C (x.vec i) • (⟨Pi.single i 1⟩ : PolyMod A))
  rw [hsum]
  rw [Finset.sum_eq_single j]
  · simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hij
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem jordanBlock_cyclic_equiv {K : Type u} [Field K] (μ : K) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ψ : (Fin k → K) ≃ₗ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X - Polynomial.C μ) ^ k}),
      (∀ (a : K) (c : Fin k → K),
        (Polynomial.C a : Polynomial K) • ψ c = ψ (a • c)) ∧
      (∀ c : Fin k → K,
        (Polynomial.X : Polynomial K) • ψ c = ψ ((jordanBlockMatrix μ k).mulVec c)) := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let mkI := Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C μ) ^ (k' + 1)})
  let toQ : (Fin (k' + 1) → K) →ₗ[K]
      (Polynomial K ⧸ Ideal.span {(Polynomial.X - Polynomial.C μ) ^ (k' + 1)}) :=
    { toFun := fun c =>
        mkI (∑ j : Fin (k' + 1),
          Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val))
      map_add' := fun a b => by
        rw [← RingHom.map_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.add_apply, Polynomial.C_add, add_mul]
      map_smul' := fun r c => by
        let p : Polynomial K :=
          ∑ j : Fin (k' + 1), Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)
        have hsum : (∑ j : Fin (k' + 1),
            Polynomial.C ((r • c) j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)) =
            Polynomial.C r * p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, mul_assoc]
        change mkI _ = r • mkI p
        rw [hsum, RingHom.map_mul]
        exact (Algebra.smul_def r (mkI p)).symm }
  have hcomp_shift : ∀ P : Polynomial K,
      (P.comp (Polynomial.X + Polynomial.C μ)).comp (Polynomial.X - Polynomial.C μ) = P := by
    intro P
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
  have hshift_dvd : ∀ P : Polynomial K,
      (Polynomial.X - Polynomial.C μ) ^ (k' + 1) ∣ P ↔
        Polynomial.X ^ (k' + 1) ∣ P.comp (Polynomial.X + Polynomial.C μ) := by
    intro P
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨Q.comp (Polynomial.X + Polynomial.C μ), ?_⟩
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, add_sub_cancel_right]
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.comp (Polynomial.X - Polynomial.C μ), ?_⟩
      have h := congrArg (fun f => f.comp (Polynomial.X - Polynomial.C μ)) hQ
      rw [hcomp_shift, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at h
      exact h
  have hcomp_sum : ∀ f : Fin (k' + 1) → K,
      (∑ j : Fin (k' + 1), Polynomial.C (f j) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)).comp (Polynomial.X + Polynomial.C μ) =
        ∑ j : Fin (k' + 1), Polynomial.C (f j) * Polynomial.X ^ (k' - j.val) := by
    intro f
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
  have hsum_coeff : ∀ (f : Fin (k' + 1) → K) (d : ℕ) (hd : d < k' + 1),
      (∑ j : Fin (k' + 1), Polynomial.C (f j) * Polynomial.X ^ (k' - j.val)).coeff d =
        f ⟨k' - d, by omega⟩ := by
    intro f d hd
    change (Polynomial.lcoeff K d) (∑ j : Fin (k' + 1), _) = _
    rw [map_sum]
    let j₀ : Fin (k' + 1) := ⟨k' - d, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hd_eq : k' - j₀.val = d := by simp only [j₀]; omega
      change (Polynomial.C (f j₀) * Polynomial.X ^ (k' - j₀.val)).coeff d = _
      rw [hd_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro i _ hij
      change (Polynomial.C (f i) * Polynomial.X ^ (k' - i.val)).coeff d = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : d ≠ k' - i.val := by
        have := i.isLt; intro h; exact hij (Fin.ext (by simp only [j₀]; omega))
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hbij : Function.Bijective toQ := by
    constructor
    · intro a b hab
      have hsub : toQ (a - b) = 0 := by rw [toQ.map_sub, sub_eq_zero]; exact hab
      change mkI _ = 0 at hsub
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hshift_dvd, hcomp_sum,
        Polynomial.X_pow_dvd_iff] at hsub
      funext j
      have hcoeff := hsub (k' - j.val) (by omega)
      rw [hsum_coeff (a - b) (k' - j.val) (by omega)] at hcoeff
      have hj : (⟨k' - (k' - j.val), by omega⟩ : Fin (k' + 1)) = j :=
        Fin.ext (by dsimp only; have := j.isLt; omega)
      rw [hj, Pi.sub_apply] at hcoeff
      exact sub_eq_zero.mp hcoeff
    · intro q
      induction q using Quotient.inductionOn with
      | _ P =>
        let Q := P.comp (Polynomial.X + Polynomial.C μ)
        let c : Fin (k' + 1) → K := fun j => Q.coeff (k' - j.val)
        refine ⟨c, ?_⟩
        change mkI _ = mkI P
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hshift_dvd, Polynomial.sub_comp,
          hcomp_sum, Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [Polynomial.coeff_sub, hsum_coeff c d hd]
        have hd_eq : k' - (k' - d) = d := by omega
        simp only [c, Q, hd_eq, sub_self]
  let ψ := LinearEquiv.ofBijective toQ hbij
  refine ⟨ψ, fun a c => by
    rw [ψ.map_smul]
    induction ψ c using Quotient.inductionOn with
    | _ P =>
      change mkI (Polynomial.C a * P) = a • mkI P
      rw [RingHom.map_mul]
      exact (Algebra.smul_def a (mkI P)).symm, fun c => ?_⟩
  change mkI (Polynomial.X * ∑ j : Fin (k' + 1),
      Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)) =
    mkI (∑ i : Fin (k' + 1), Polynomial.C ((jordanBlockMatrix μ (k' + 1)).mulVec c i) *
      (Polynomial.X - Polynomial.C μ) ^ (k' - i.val))
  have hmulVec_J : ∀ i : Fin (k' + 1),
      (jordanBlockMatrix μ (k' + 1)).mulVec c i =
        μ * c i + if h : i.val + 1 < k' + 1 then c ⟨i.val + 1, h⟩ else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, jordanBlockMatrix]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    by_cases h : i.val + 1 < k' + 1
    · simp only [h, ↓reduceDIte]
      let nxt : Fin (k' + 1) := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single nxt]
      · have hne : i ≠ nxt := fun heq => by
          have := congrArg Fin.val heq; simp only [nxt] at this; omega
        simp only [hne, ↓reduceIte, nxt, one_mul]
      · intro j hj hjnxt
        have hji : j ≠ i := (Finset.mem_erase.mp hj).left
        have hne2 : ¬ (i.val + 1 = j.val) := fun heq => hjnxt (Fin.ext heq.symm)
        simp only [hji.symm, hne2, ↓reduceIte, zero_mul]
      · intro hnot
        have hne : nxt ≠ i := fun heq => by
          have := congrArg Fin.val heq; simp only [nxt] at this; omega
        exact (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
    · simp only [h, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).left
      have hne2 : ¬ (i.val + 1 = j.val) := by have := j.isLt; omega
      simp only [hji.symm, hne2, ↓reduceIte, zero_mul]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hX_split : Polynomial.X = Polynomial.C μ + (Polynomial.X - Polynomial.C μ) :=
    (add_sub_cancel _ _).symm
  have hLHS : Polynomial.X * ∑ j : Fin (k' + 1),
        Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val) =
      (∑ j : Fin (k' + 1),
        Polynomial.C (μ * c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)) +
      (∑ j : Fin (k' + 1),
        Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val + 1)) := by
    conv_lhs => arg 1; rw [hX_split]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.C_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', mul_left_comm]
  have hRHS : ∑ i : Fin (k' + 1), Polynomial.C ((jordanBlockMatrix μ (k' + 1)).mulVec c i) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - i.val) =
      (∑ i : Fin (k' + 1),
        Polynomial.C (μ * c i) * (Polynomial.X - Polynomial.C μ) ^ (k' - i.val)) +
      (∑ i : Fin (k' + 1),
        (if h : i.val + 1 < k' + 1 then Polynomial.C (c ⟨i.val + 1, h⟩) else 0) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - i.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmulVec_J i, Polynomial.C_add, add_mul]
    congr 2
    by_cases h : i.val + 1 < k' + 1 <;> simp only [h, ↓reduceDIte, Polynomial.C_0]
  rw [hLHS, hRHS, add_sub_add_left_eq_sub, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last k').val + 1 < k' + 1) := by simp only [Fin.val_last]; omega
  simp only [Fin.val_zero, Nat.sub_zero, hlast, ↓reduceDIte, zero_mul, add_zero]
  have hcancel : (∑ i : Fin k',
        Polynomial.C (c i.succ) * (Polynomial.X - Polynomial.C μ) ^ (k' - i.succ.val + 1)) =
      ∑ i : Fin k',
        (if h : i.castSucc.val + 1 < k' + 1 then Polynomial.C (c ⟨i.castSucc.val + 1, h⟩) else 0) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - i.castSucc.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.castSucc.val + 1 < k' + 1 := by
      simp only [Fin.val_castSucc]; exact Nat.succ_lt_succ i.isLt
    have hexp : k' - i.succ.val + 1 = k' - i.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc]; have := i.isLt; omega
    simp only [hi, ↓reduceDIte, hexp]
    rfl
  rw [hcancel, add_sub_cancel_right]
  exact dvd_mul_left _ _

private theorem map_fst_jordanBlocks {K : Type u} [CommRing K] (bs : List (K × ℕ)) :
    ((bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
      Σ r, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum = (bs.map Prod.snd).sum := by
  rw [List.map_map]; rfl

private theorem jordan_block_list_equiv_pi {K : Type u} [Field K]
    (bs : List (K × ℕ)) (hbs : ∀ b ∈ bs, 1 ≤ b.snd) :
    ∃ Ψ : (Fin (bs.map Prod.snd).sum → K) ≃ₗ[K]
      (∀ i : Fin bs.length,
        Polynomial K ⧸
          Ideal.span {(Polynomial.X - Polynomial.C (bs.get i).fst) ^ (bs.get i).snd}),
      (∀ (a : K) (v : Fin (bs.map Prod.snd).sum → K),
        (Polynomial.C a : Polynomial K) • Ψ v = Ψ (a • v)) ∧
      (∀ v : Fin (bs.map Prod.snd).sum → K,
        (Polynomial.X : Polynomial K) • Ψ v =
          Ψ ((matrixListBlockDiag
            (bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
              Σ r, Matrix (Fin r) (Fin r) K))).mulVec
            (v ∘ Fin.cast (map_fst_jordanBlocks bs)) ∘
              Fin.cast (map_fst_jordanBlocks bs).symm)) := by
  induction bs with
  | nil =>
    refine ⟨{
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      map_smul' := fun _ _ => funext fun i => Fin.elim0 i
      left_inv := fun _ => funext fun i => Fin.elim0 i
      right_inv := fun _ => funext fun i => Fin.elim0 i },
      fun _ _ => funext fun i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i⟩
  | cons hd tl ih =>
    rcases hd with ⟨μ, k⟩
    rcases jordanBlock_cyclic_equiv μ (hbs (μ, k) List.mem_cons_self) with ⟨ψ₀, hψ₀C, hψ₀X⟩
    rcases ih (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) with ⟨Ψ_tl, hΨC, hΨX⟩
    let e := finSumFinEquiv (m := k) (n := (tl.map Prod.snd).sum)
    let splitVec : (Fin (k + (tl.map Prod.snd).sum) → K) ≃ₗ[K]
        ((Fin k → K) × (Fin (tl.map Prod.snd).sum → K)) :=
      { toFun := fun v => (fun i => v (e (Sum.inl i)), fun j => v (e (Sum.inr j)))
        invFun := fun p x => Sum.elim p.fst p.snd (e.symm x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => funext fun x => by
          change Sum.elim (fun i => v (e (Sum.inl i))) (fun j => v (e (Sum.inr j))) (e.symm x) =
            v x
          cases hx : e.symm x with
          | inl i => rw [Sum.elim_inl, (e.symm_apply_eq.mp hx).symm]
          | inr j => rw [Sum.elim_inr, (e.symm_apply_eq.mp hx).symm]
        right_inv := fun p => Prod.ext
          (funext fun i => by simp only [Equiv.symm_apply_apply, Sum.elim_inl])
          (funext fun j => by simp only [Equiv.symm_apply_apply, Sum.elim_inr]) }
    let F : Fin (tl.length + 1) → Type u := fun i =>
      Polynomial K ⧸
        Ideal.span {(Polynomial.X - Polynomial.C (((μ, k) :: tl).get i).fst) ^
          (((μ, k) :: tl).get i).snd}
    let piCons : (F 0 × (∀ i : Fin tl.length, F i.succ)) ≃ₗ[K]
        (∀ i : Fin (tl.length + 1), F i) :=
      { toFun := fun p i => Fin.cases (motive := F) p.fst p.snd i
        invFun := fun f => (f 0, fun j => f j.succ)
        map_add' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
        left_inv := fun _ => Prod.ext rfl rfl
        right_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
    let Ψ := splitVec.trans ((LinearEquiv.prodCongr ψ₀ Ψ_tl).trans piCons)
    refine ⟨Ψ, fun a v => ?_, fun (v : Fin (k + (tl.map Prod.snd).sum) → K) => ?_⟩
    · funext i
      induction i using Fin.cases with
      | zero => exact hψ₀C a _
      | succ j => exact congrFun (hΨC a _) j
    · funext i
      let blocks_tl := tl.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
        Σ r, Matrix (Fin r) (Fin r) K)
      let eB := finSumFinEquiv (m := k) (n := (blocks_tl.map Sigma.fst).sum)
      have hsum_cons : k + (blocks_tl.map Sigma.fst).sum = k + (tl.map Prod.snd).sum :=
        congrArg (k + ·) (map_fst_jordanBlocks tl)
      let w : Fin (k + (blocks_tl.map Sigma.fst).sum) → K := v ∘ Fin.cast hsum_cons
      have hw_inl : ∀ x : Fin k, w (eB (Sum.inl x)) = v (e (Sum.inl x)) := fun x =>
        congrArg v (Fin.ext (by simp only [Fin.val_cast, eB, e, finSumFinEquiv_apply_left,
          Fin.val_castAdd]))
      have hw_inr : ∀ x : Fin (blocks_tl.map Sigma.fst).sum,
          w (eB (Sum.inr x)) = v (e (Sum.inr (Fin.cast (map_fst_jordanBlocks tl) x))) := fun x =>
        congrArg v (Fin.ext (by simp only [Fin.val_cast, eB, e, finSumFinEquiv_apply_right,
          Fin.val_natAdd]))
      have hmul_inl : ∀ r : Fin k,
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
            (Fin.cast hsum_cons.symm (e (Sum.inl r))) =
            (jordanBlockMatrix μ k).mulVec (fun x => v (e (Sum.inl x))) r := by
        intro r
        have hidx : Fin.cast hsum_cons.symm (e (Sum.inl r)) = eB (Sum.inl r) :=
          Fin.ext (by simp only [Fin.val_cast, e, eB, finSumFinEquiv_apply_left, Fin.val_castAdd])
        have hstep1 := congrArg (fun x : Fin (k + (blocks_tl.map Sigma.fst).sum) =>
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w x) hidx
        have hstep2 := matrixListBlockDiag_cons_mulVec_inl (jordanBlockMatrix μ k) blocks_tl w r
        have hfun : (fun x => w (eB (Sum.inl x))) = (fun x => v (e (Sum.inl x))) :=
          funext hw_inl
        exact (hstep1.trans hstep2).trans (congrArg (jordanBlockMatrix μ k).mulVec hfun |> fun h =>
          congrFun h r)
      have hmul_inr : ∀ r : Fin (tl.map Prod.snd).sum,
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
            (Fin.cast hsum_cons.symm (e (Sum.inr r))) =
            ((matrixListBlockDiag blocks_tl).mulVec
              ((fun x => v (e (Sum.inr x))) ∘ Fin.cast (map_fst_jordanBlocks tl)) ∘
              Fin.cast (map_fst_jordanBlocks tl).symm) r := by
        intro r
        have hidx : Fin.cast hsum_cons.symm (e (Sum.inr r)) =
            eB (Sum.inr (Fin.cast (map_fst_jordanBlocks tl).symm r)) :=
          Fin.ext (by simp only [Fin.val_cast, e, eB, finSumFinEquiv_apply_right, Fin.val_natAdd])
        have hstep1 := congrArg (fun x : Fin (k + (blocks_tl.map Sigma.fst).sum) =>
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w x) hidx
        have hstep2 := matrixListBlockDiag_cons_mulVec_inr (jordanBlockMatrix μ k) blocks_tl w
          (Fin.cast (map_fst_jordanBlocks tl).symm r)
        have hfun : (fun x => w (eB (Sum.inr x))) =
            ((fun x => v (e (Sum.inr x))) ∘ Fin.cast (map_fst_jordanBlocks tl)) :=
          funext hw_inr
        exact (hstep1.trans hstep2).trans (congrArg (matrixListBlockDiag blocks_tl).mulVec hfun |>
          fun h => congrFun h (Fin.cast (map_fst_jordanBlocks tl).symm r))
      induction i using Fin.cases with
      | zero =>
        change (Polynomial.X : Polynomial K) • ψ₀ (fun x => v (e (Sum.inl x))) =
          ψ₀ (fun r => (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
              (Fin.cast hsum_cons.symm (e (Sum.inl r))))
        rw [hψ₀X]
        congr 1; funext r; exact (hmul_inl r).symm
      | succ j =>
        change ((Polynomial.X : Polynomial K) • Ψ_tl (fun x => v (e (Sum.inr x)))) j =
          (Ψ_tl (fun r => (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
              (Fin.cast hsum_cons.symm (e (Sum.inr r))))) j
        rw [hΨX]
        have hfun : (fun r =>
              (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
              (Fin.cast hsum_cons.symm (e (Sum.inr r)))) =
            ((matrixListBlockDiag blocks_tl).mulVec
              ((fun x => v (e (Sum.inr x))) ∘ Fin.cast (map_fst_jordanBlocks tl)) ∘
              Fin.cast (map_fst_jordanBlocks tl).symm) := funext hmul_inr
        rw [hfun]

private theorem jordan_exists_of_annihilator_splits {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {F : Polynomial K} (hF0 : F ≠ 0)
    (hFann : Polynomial.aeval A F = 0) (hFsplit : F.Splits) :
    ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
      IsGLSimilar A (jordanCanonicalMatrix bs hbs.right) ∧
      ∀ b ∈ bs, (Polynomial.X - Polynomial.C b.fst) ^ b.snd ∣ F := by
  classical
  have : Module.Finite (Polynomial K) (PolyMod A) := polyMod_finite A
  rcases pid_fg_module_primary_decomposition_exists (R := Polynomial K)
      (M := PolyMod A) with ⟨β, t, pe, hpe, ⟨eM⟩⟩
  -- `F ≠ 0` annihilates `PolyMod A`, forcing `β = 0` and `(pe i).fst ^ (pe i).snd ∣ F`
  have hF_ann_mod : ∀ x : PolyMod A, F • x = 0 := fun x => by
    apply polyMod_ext
    change (Polynomial.aeval A F).mulVec x.vec = 0
    rw [hFann, Matrix.zero_mulVec]
  have hF_ann_prod : ∀ w : (Fin β → Polynomial K) ×
      (∀ i : Fin t, Polynomial K ⧸ Ideal.span {(pe i).fst ^ (pe i).snd}), F • w = 0 := fun w => by
    have h := congrArg eM (hF_ann_mod (eM.symm w))
    rw [eM.map_smul, eM.apply_symm_apply, eM.map_zero] at h
    exact h
  have hβ0 : β = 0 := by
    by_contra hβne
    let z0 : Fin β := ⟨0, Nat.pos_of_ne_zero hβne⟩
    have hFw := hF_ann_prod (Pi.single z0 1, 0)
    have h0 : F * (1 : Polynomial K) = 0 := by
      have h := congrFun (congrArg Prod.fst hFw) z0
      simpa only [Prod.smul_fst, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Prod.fst_zero,
        Pi.zero_apply] using h
    rw [mul_one] at h0
    exact hF0 h0
  subst hβ0
  have hdvd_F : ∀ i : Fin t, (pe i).fst ^ (pe i).snd ∣ F := by
    intro i
    have hFw := hF_ann_prod (0, Pi.single i (Ideal.Quotient.mk _ 1))
    have hi := congrFun (congrArg Prod.snd hFw) i
    simp only [Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same, Prod.snd_zero,
      Pi.zero_apply] at hi
    change Ideal.Quotient.mk (Ideal.span {(pe i).fst ^ (pe i).snd}) (F * 1) = 0 at hi
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
    exact hi
  -- Each irreducible `(pe i).fst ∣ F` splits into a linear factor `Associated _ (X - C μ_i)`
  have hlin : ∀ i : Fin t, ∃ μ : K, Associated (pe i).fst (Polynomial.X - Polynomial.C μ) := by
    intro i
    have hp_dvd : (pe i).fst ∣ F :=
      dvd_trans (dvd_pow_self _ (by have := (hpe i).right; omega)) (hdvd_F i)
    have hpsplit : (pe i).fst.Splits := hFsplit.of_dvd hF0 hp_dvd
    have hdeg_le : (pe i).fst.natDegree ≤ 1 := hpsplit.natDegree_le_one_of_irreducible (hpe i).left
    have hdeg_pos : 0 < (pe i).fst.natDegree := by
      by_contra h0
      have hdeg0 : (pe i).fst.natDegree = 0 := by omega
      have hconst : (pe i).fst = Polynomial.C ((pe i).fst.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : (pe i).fst.coeff 0 ≠ 0 := by
        intro hz; rw [hz, map_zero] at hconst; exact (hpe i).left.ne_zero hconst
      have hu : IsUnit (pe i).fst := by
        rw [hconst]
        exact (IsUnit.mk0 _ hc0).map Polynomial.C
      exact (hpe i).left.not_isUnit hu
    have hdeg1 : (pe i).fst.natDegree = 1 := by omega
    have hlead : (pe i).fst.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (hpe i).left.ne_zero
    let a : K := (pe i).fst.leadingCoeff
    let b : K := (pe i).fst.coeff 0
    have hpeq : (pe i).fst = Polynomial.C a * Polynomial.X + Polynomial.C b := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_le
      simpa only [a, b, Polynomial.leadingCoeff, hdeg1] using h1
    let μ : K := -(a⁻¹ * b)
    refine ⟨μ, ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 a⁻¹ (inv_ne_zero hlead)), ?_⟩⟩
    change (pe i).fst * Polynomial.C a⁻¹ = Polynomial.X - Polynomial.C μ
    rw [hpeq]
    calc (Polynomial.C a * Polynomial.X + Polynomial.C b) * Polynomial.C a⁻¹
        = (Polynomial.C a * Polynomial.C a⁻¹) * Polynomial.X +
            Polynomial.C b * Polynomial.C a⁻¹ := by
          rw [add_mul, mul_right_comm]
      _ = Polynomial.C (a * a⁻¹) * Polynomial.X + Polynomial.C (a⁻¹ * b) := by
          rw [← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm b a⁻¹]
      _ = Polynomial.X - Polynomial.C (-(a⁻¹ * b)) := by
          rw [mul_inv_cancel₀ hlead, Polynomial.C_1, one_mul, Polynomial.C_neg, sub_neg_eq_add]
  choose μ hμ using hlin
  have hμ_pow : ∀ i : Fin t,
      Associated ((pe i).fst ^ (pe i).snd) ((Polynomial.X - Polynomial.C (μ i)) ^ (pe i).snd) := by
    intro i
    rcases hμ i with ⟨u, hu⟩
    exact ⟨u ^ (pe i).snd, by
      rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
  let bs : List (K × ℕ) := List.ofFn fun i : Fin t => (μ i, (pe i).snd)
  have hbs_pos : ∀ b ∈ bs, 1 ≤ b.snd := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    exact (hpe i).right
  rcases jordan_block_list_equiv_pi bs hbs_pos with ⟨Ψ, hΨC, hΨX⟩
  have hlen : bs.length = t := List.length_ofFn
  let toPolyMod : (Fin n → K) ≃ₗ[K] PolyMod A :=
    { toFun := fun v => ⟨v⟩
      invFun := fun x => x.vec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let dropEmpty : ((Fin 0 → Polynomial K) ×
      (∀ i : Fin t, Polynomial K ⧸ Ideal.span {(pe i).fst ^ (pe i).snd})) ≃ₗ[Polynomial K]
      (∀ i : Fin t, Polynomial K ⧸ Ideal.span {(pe i).fst ^ (pe i).snd}) :=
    { toFun := Prod.snd
      invFun := fun f => (Fin.elim0, f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Prod.ext (funext fun i => Fin.elim0 i) rfl
      right_inv := fun _ => rfl }
  have hspan_eq : ∀ i : Fin bs.length,
      Ideal.span {(pe (i.cast hlen)).fst ^ (pe (i.cast hlen)).snd} =
        Ideal.span {(Polynomial.X - Polynomial.C (bs.get i).fst) ^ (bs.get i).snd} := by
    intro i
    have hbs_i : bs.get i = (μ (i.cast hlen), (pe (i.cast hlen)).snd) := by
      simp only [bs, List.get_eq_getElem, List.getElem_ofFn]; rfl
    rw [hbs_i]
    exact Ideal.span_singleton_eq_span_singleton.mpr (hμ_pow (i.cast hlen))
  let qEquiv (i : Fin bs.length) :
      (Polynomial K ⧸ Ideal.span {(pe (i.cast hlen)).fst ^ (pe (i.cast hlen)).snd}) ≃ₗ[Polynomial K]
      (Polynomial K ⧸
        Ideal.span {(Polynomial.X - Polynomial.C (bs.get i).fst) ^ (bs.get i).snd}) :=
    Submodule.quotEquivOfEq _ _ (hspan_eq i)
  let reidxQuot :
      (∀ i : Fin t, Polynomial K ⧸ Ideal.span {(pe i).fst ^ (pe i).snd}) ≃ₗ[Polynomial K]
      (∀ i : Fin bs.length,
        Polynomial K ⧸
          Ideal.span {(Polynomial.X - Polynomial.C (bs.get i).fst) ^ (bs.get i).snd}) :=
    { toFun := fun f i => qEquiv i (f (i.cast hlen))
      invFun := fun g j => (qEquiv (j.cast hlen.symm)).symm (g (j.cast hlen.symm))
      map_add' := fun f₁ f₂ => funext fun i => (qEquiv i).map_add _ _
      map_smul' := fun r f => funext fun i => (qEquiv i).map_smul r _
      left_inv := fun f => funext fun j => (qEquiv (j.cast hlen.symm)).symm_apply_apply (f j)
      right_inv := fun g => funext fun i => (qEquiv i).apply_symm_apply (g i) }
  let ePoly : PolyMod A ≃ₗ[Polynomial K]
      (∀ i : Fin bs.length,
        Polynomial K ⧸
          Ideal.span {(Polynomial.X - Polynomial.C (bs.get i).fst) ^ (bs.get i).snd}) :=
    eM.trans (dropEmpty.trans reidxQuot)
  let eK : PolyMod A ≃ₗ[K]
      (∀ i : Fin bs.length,
        Polynomial K ⧸
          Ideal.span {(Polynomial.X - Polynomial.C (bs.get i).fst) ^ (bs.get i).snd}) :=
    { toFun := ePoly
      invFun := ePoly.symm
      map_add' := ePoly.map_add
      map_smul' := fun r x => by
        have hC : r • x = Polynomial.C r • x := by
          apply polyMod_ext
          change r • x.vec = (Polynomial.aeval A (Polynomial.C r)).mulVec x.vec
          simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        rw [hC, ePoly.map_smul]
        funext i
        change Polynomial.C r • ePoly x i = r • ePoly x i
        induction ePoly x i using Quotient.inductionOn with
        | _ P =>
          change Ideal.Quotient.mk _ (Polynomial.C r * P) = r • Ideal.Quotient.mk _ P
          rw [RingHom.map_mul]
          exact (Algebra.smul_def r (Ideal.Quotient.mk _ P)).symm
      left_inv := ePoly.left_inv
      right_inv := ePoly.right_inv }
  let Φsum : (Fin (bs.map Prod.snd).sum → K) ≃ₗ[K] (Fin n → K) :=
    Ψ.trans (eK.symm.trans toPolyMod.symm)
  have hsum_eq : (bs.map Prod.snd).sum = n := by
    have hfr := LinearEquiv.finrank_eq Φsum
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    exact hfr
  let castVec : (Fin n → K) ≃ₗ[K] (Fin (bs.map Prod.snd).sum → K) :=
    LinearEquiv.funCongrLeft K K (Fin.castOrderIso hsum_eq).toEquiv
  let Φ : (Fin n → K) ≃ₗ[K] (Fin n → K) := castVec.trans Φsum
  have hcomm : ∀ v : Fin n → K,
      A.mulVec (Φ v) = Φ ((jordanCanonicalMatrix bs hsum_eq).mulVec v) := by
    intro v
    have hX_poly : ∀ x : PolyMod A, (Polynomial.X : Polynomial K) • x = ⟨A.mulVec x.vec⟩ :=
      fun x => by
        apply polyMod_ext
        change (Polynomial.aeval A Polynomial.X).mulVec x.vec = _
        rw [Polynomial.aeval_X]
    have hstep : ePoly (toPolyMod (A.mulVec (Φ v))) =
        (Polynomial.X : Polynomial K) • Ψ (castVec v) := by
      have h1 : toPolyMod (A.mulVec (Φ v)) =
          (Polynomial.X : Polynomial K) • ePoly.symm (Ψ (castVec v)) := by
        rw [hX_poly]
        rfl
      rw [h1, ePoly.map_smul, ePoly.apply_symm_apply]
    have hJ_mulVec : castVec ((jordanCanonicalMatrix bs hsum_eq).mulVec v) =
        (matrixListBlockDiag
            (bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
              Σ r, Matrix (Fin r) (Fin r) K))).mulVec
          (castVec v ∘ Fin.cast (map_fst_jordanBlocks bs)) ∘
            Fin.cast (map_fst_jordanBlocks bs).symm := by
      funext i
      simp only [castVec, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        Function.comp_apply, jordanCanonicalMatrix, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply]
      have hlen_b : ((bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
          Σ r, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum = n :=
        (map_fst_jordanBlocks bs).trans hsum_eq
      rw [← (Fin.castOrderIso hlen_b).toEquiv.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rfl
    have hEq : ePoly (toPolyMod (A.mulVec (Φ v))) =
        ePoly (toPolyMod (Φ ((jordanCanonicalMatrix bs hsum_eq).mulVec v))) := by
      rw [hstep, hΨX, ← hJ_mulVec]
      change Ψ (castVec ((jordanCanonicalMatrix bs hsum_eq).mulVec v)) =
        ePoly (ePoly.symm (Ψ (castVec ((jordanCanonicalMatrix bs hsum_eq).mulVec v))))
      rw [ePoly.apply_symm_apply]
    exact toPolyMod.injective (ePoly.injective hEq)
  refine ⟨bs, ⟨hbs_pos, hsum_eq⟩, isGLSimilar_of_linearEquiv Φ hcomm, ?_⟩
  intro b hb
  rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
  exact (hμ_pow i).dvd_iff_dvd_left.mp (hdvd_F i)

/-- C. Jordan's (1870) canonical form existence criterion in all characteristics: `A` is conjugate
to a Jordan block matrix if and only if `A.charpoly.Splits`. -/
theorem exists_jordan_canonical_form_iff {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
        IsConj A (jordanCanonicalMatrix bs hbs.right)) ↔
      A.charpoly.Splits := by
  constructor
  · rintro ⟨bs, hbs, hconj⟩
    rcases (isConj_iff_isGLSimilar _ _).mp hconj with ⟨G, hG⟩
    have hcp : A.charpoly = (jordanCanonicalMatrix bs hbs.right).charpoly := by
      rw [← hG]
      calc A.charpoly = (G⁻¹.val * (G.val * A)).charpoly := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (G.val * A * G⁻¹.val).charpoly := Matrix.charpoly_mul_comm _ _
    rw [hcp]
    have hreidx : (jordanCanonicalMatrix bs hbs.right).charpoly =
        (matrixListBlockDiag
          (bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
            Σ r : ℕ, Matrix (Fin r) (Fin r) K))).charpoly := by
      let eCast : Fin ((bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
          Σ r : ℕ, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum ≃ Fin n :=
        (Fin.castOrderIso (by rw [List.map_map]; exact hbs.right)).toEquiv
      change (Matrix.reindex eCast eCast (matrixListBlockDiag _)).charpoly = _
      exact Matrix.charpoly_reindex eCast _
    rw [hreidx, matrixListBlockDiag_charpoly]
    refine Polynomial.Splits.listProd fun f hf => ?_
    rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
    rcases List.mem_map.mp hb with ⟨pair, _, rfl⟩
    rw [jordanBlockMatrix_charpoly]
    exact (Polynomial.Splits.X_sub_C pair.fst).pow pair.snd
  · intro hsplit
    rcases jordan_exists_of_annihilator_splits A (Matrix.charpoly_monic A).ne_zero
        (Matrix.aeval_self_charpoly A) hsplit with ⟨bs, hbs, hsim, _⟩
    exact ⟨bs, hbs, (isConj_iff_isGLSimilar _ _).mpr hsim⟩

/-- C. Jordan's (1870) strict multiset uniqueness (`∃!`) in all characteristics whenever
`A.charpoly.Splits`. -/
theorem jordan_canonical_form_existsUnique {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hsplit : A.charpoly.Splits) :
    ∃! M : Multiset (K × ℕ), ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
      (bs : Multiset (K × ℕ)) = M ∧ IsConj A (jordanCanonicalMatrix bs hbs.right) := by
  rcases (exists_jordan_canonical_form_iff A).mpr hsplit with ⟨bs₀, hbs₀, hsim₀⟩
  refine ⟨(bs₀ : Multiset (K × ℕ)), ⟨bs₀, hbs₀, rfl, hsim₀⟩, ?_⟩
  rintro M ⟨bs, hbs, rfl, hsim⟩
  let _ : DecidableEq K := Classical.decEq K
  ext ⟨μ, k⟩
  by_cases hk : 1 ≤ k
  · rw [jordan_block_count_eq_second_diff A hbs hsim μ hk,
      jordan_block_count_eq_second_diff A hbs₀ hsim₀ μ hk]
  · have hk0 : k = 0 := by omega
    subst hk0
    have hnot1 : (μ, 0) ∉ (bs : Multiset (K × ℕ)) := fun h => by
      have := hbs.left (μ, 0) (Multiset.mem_coe.mp h); omega
    have hnot0 : (μ, 0) ∉ (bs₀ : Multiset (K × ℕ)) := fun h => by
      have := hbs₀.left (μ, 0) (Multiset.mem_coe.mp h); omega
    rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot0]

/-- Over every algebraically closed field (all characteristics), every square matrix has a strictly
unique Jordan block multiset. -/
theorem jordan_canonical_form_algClosed {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃! M : Multiset (K × ℕ), ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
      (bs : Multiset (K × ℕ)) = M ∧ IsConj A (jordanCanonicalMatrix bs hbs.right) :=
  jordan_canonical_form_existsUnique A (IsAlgClosed.splits A.charpoly)

/-- `K`-diagonalizability predicate: conjugacy (`IsConj`) to a diagonal matrix over `K`. -/
@[expose] def IsGLDiagonalizable {K : Type u} [CommRing K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ d : Fin n → K, IsConj S (Matrix.diagonal d)

private theorem isGLDiagonalizable_iff_sim {K : Type u} [CommRing K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) :
    IsGLDiagonalizable S ↔ ∃ d : Fin n → K, IsGLSimilar S (Matrix.diagonal d) := by
  simp only [IsGLDiagonalizable, isConj_iff_isGLSimilar]

private theorem aeval_diagonal {K : Type u} [CommRing K] {n : ℕ}
    (d : Fin n → K) (P : Polynomial K) :
    Polynomial.aeval (Matrix.diagonal d) P =
      Matrix.diagonal (fun i => Polynomial.eval (d i) P) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.diagonal_add, Polynomial.eval_add]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow,
      Matrix.smul_mul, Matrix.one_mul, Polynomial.eval_monomial]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Pi.pow_apply]
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]

private theorem aeval_units_conj {K : Type u} [CommRing K] {n : ℕ}
    (G : (Matrix (Fin n) (Fin n) K)ˣ) (A : Matrix (Fin n) (Fin n) K) (P : Polynomial K) :
    Polynomial.aeval (G.val * A * G⁻¹.val) P = G.val * Polynomial.aeval A P * G⁻¹.val := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, units_conj_pow,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

/-- All-characteristic split-squarefree minimal-polynomial criterion for diagonalizability. -/
theorem isGLDiagonalizable_iff_splits_squarefree_minpoly {K : Type u} [Field K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) :
    IsGLDiagonalizable S ↔ (minpoly K S).Splits ∧ Squarefree (minpoly K S) := by
  classical
  rw [isGLDiagonalizable_iff_sim]
  constructor
  · rintro ⟨d, ⟨G, hG⟩⟩
    let R_set : Finset K := Finset.univ.image d
    let F : Polynomial K := ∏ μ ∈ R_set, (Polynomial.X - Polynomial.C μ)
    have hF_split : F.Splits :=
      Polynomial.Splits.prod fun μ _ => Polynomial.Splits.X_sub_C μ
    have hF_sq : Squarefree F := by
      have hgen : ∀ S : Finset K, Squarefree (∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)) := by
        intro S
        induction S using Finset.induction with
        | empty => simp only [Finset.prod_empty]; exact squarefree_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, squarefree_mul_iff]
          refine ⟨?_, (Polynomial.irreducible_X_sub_C a).squarefree, ih⟩
          apply IsCoprime.isRelPrime
          refine IsCoprime.prod_right fun μ hμ => ?_
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (sub_ne_zero.mpr (fun (h : a = μ) => ha (h ▸ hμ))).isUnit
      exact hgen R_set
    have hF_ann : Polynomial.aeval S F = 0 := by
      have hconj := aeval_units_conj G S F
      rw [hG, aeval_diagonal] at hconj
      have hdiag0 : Matrix.diagonal (fun i => Polynomial.eval (d i) F) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, F, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i))
            (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
        · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
      rw [hdiag0] at hconj
      exact eq_zero_of_units_conj_eq_zero G hconj.symm
    have hdvd : minpoly K S ∣ F := minpoly.dvd K S hF_ann
    have hFne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ => Polynomial.X_sub_C_ne_zero μ
    exact ⟨hF_split.of_dvd hFne hdvd, Squarefree.squarefree_of_dvd hdvd hF_sq⟩
  · rintro ⟨hsplit, hsq⟩
    have hmin_ne : minpoly K S ≠ 0 := (minpoly.monic (Matrix.isIntegral S)).ne_zero
    rcases jordan_exists_of_annihilator_splits S hmin_ne (minpoly.aeval K S) hsplit with
      ⟨bs, hbs, hsim, hdvd⟩
    -- Squarefree `minpoly K S` forces every Jordan block to have size `1`
    have hall1 : ∀ b ∈ bs, b.snd = 1 := by
      intro b hb
      have hge1 : 1 ≤ b.snd := hbs.left b hb
      by_contra hne1
      have hge2 : 2 ≤ b.snd := by omega
      have hsq_dvd : (Polynomial.X - Polynomial.C b.fst) * (Polynomial.X - Polynomial.C b.fst) ∣
          minpoly K S := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow _ hge2) (hdvd b hb)
      exact (Polynomial.irreducible_X_sub_C b.fst).not_isUnit (hsq _ hsq_dvd)
    -- Every size-1 Jordan block `J_1(μ)` is diagonal `[μ]`, so `jordanCanonicalMatrix` is diagonal!
    have hdiag_eq : ∃ d : Fin n → K, jordanCanonicalMatrix bs hbs.right = Matrix.diagonal d := by
      refine ⟨fun i => jordanCanonicalMatrix bs hbs.right i i, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
      · simp only [Matrix.diagonal_apply_ne _ hij]
        unfold jordanCanonicalMatrix
        refine matrixListBlockDiag_offDiag_zero _ (fun b hb a c hac => ?_) (fun h => by
          have h' := congrArg Fin.val h
          simp only [Fin.val_cast] at h'
          exact hij (Fin.ext h'))
        rcases List.mem_map.mp hb with ⟨pair, hpair, rfl⟩
        have h1 : pair.snd = 1 := hall1 pair hpair
        have ha := a.isLt
        have hc := c.isLt
        dsimp only at ha hc
        exact (hac (Fin.ext (by omega))).elim
    rcases hdiag_eq with ⟨d, hd⟩
    rw [hd] at hsim
    exact ⟨d, hsim⟩

/-! #### Polynomial Bézout CRT & simultaneous diagonalization for Chevalley `S + N` (`∃!`) -/

private theorem poly_crt_list {K : Type u} [Field K] :
    ∀ (pairs : List (Polynomial K × Polynomial K)),
      pairs.Pairwise (fun a b => IsCoprime a.fst b.fst) →
      ∃ P : Polynomial K, ∀ pair ∈ pairs, pair.fst ∣ (P - pair.snd) := by
  intro pairs
  induction pairs with
  | nil => intro _; exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | cons hd tl ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    rcases ih hpw.right with ⟨P₁, hP₁⟩
    let M : Polynomial K := (tl.map Prod.fst).prod
    have hcop : IsCoprime hd.fst M := by
      have hgen : ∀ L : List (Polynomial K × Polynomial K),
          (∀ x ∈ L, IsCoprime hd.fst x.fst) → IsCoprime hd.fst (L.map Prod.fst).prod := by
        intro L
        induction L with
        | nil => intro _; exact isCoprime_one_right
        | cons x xs ihL =>
          intro hall
          rw [List.map_cons, List.prod_cons]
          exact (hall x List.mem_cons_self).mul_right
            (ihL fun y hy => hall y (List.mem_cons_of_mem _ hy))
      exact hgen tl hpw.left
    rcases hcop with ⟨u, v, huv⟩
    -- `P := hd.snd * (v * M) + P₁ * (u * hd.fst)` satisfies both congruences!
    refine ⟨hd.snd * (v * M) + P₁ * (u * hd.fst), fun pair hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · refine ⟨P₁ * u - pair.snd * u, ?_⟩
      have h1 : v * M = 1 - u * pair.fst := by linear_combination huv
      rw [h1]; ring
    · have hpairM : pair.fst ∣ M := List.dvd_prod (List.mem_map_of_mem htl)
      rcases hpairM with ⟨q, hq⟩
      rcases hP₁ pair htl with ⟨r, hr⟩
      refine ⟨hd.snd * v * q - P₁ * v * q + r, ?_⟩
      have h1 : u * hd.fst = 1 - v * M := by linear_combination huv
      rw [h1, hq]
      linear_combination hr

private theorem commuting_diagonalizable_sub_isGLDiagonalizable {K : Type u} [Field K] {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) K} (hS₁ : IsGLDiagonalizable S₁) (hS₂ : IsGLDiagonalizable S₂)
    (hcomm : S₁ * S₂ = S₂ * S₁) : IsGLDiagonalizable (S₁ - S₂) := by
  classical
  rw [isGLDiagonalizable_iff_sim] at hS₁ hS₂ ⊢
  rcases hS₂ with ⟨d, ⟨G, hG⟩⟩
  let T : Matrix (Fin n) (Fin n) K := G.val * S₁ * G⁻¹.val
  have hT_diag : IsGLDiagonalizable T := by
    rw [isGLDiagonalizable_iff_sim]
    rcases hS₁ with ⟨d₁, h1⟩
    exact ⟨d₁, isGLSimilar_trans (isGLSimilar_symm ⟨G, rfl⟩) h1⟩
  have hT_comm : T * Matrix.diagonal d = Matrix.diagonal d * T := by
    rw [← hG]
    simp only [T, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹.val G.val, Units.inv_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc G⁻¹.val G.val, Units.inv_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc S₁, hcomm, Matrix.mul_assoc]
  have hT_zero_off : ∀ i j : Fin n, d i ≠ d j → T i j = 0 := by
    intro i j hne
    have hij := congrFun (congrFun hT_comm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    have hfac : (d i - d j) * T i j = 0 := by linear_combination -hij
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  -- Block restriction of `T` to each eigenspace fiber `{i : Fin n // d i = μ}`
  let F (μ : K) := {i : Fin n // d i = μ}
  let eF (μ : K) : F μ ≃ Fin (Fintype.card (F μ)) := Fintype.equivFin (F μ)
  let Tblock (μ : K) : Matrix (Fin (Fintype.card (F μ))) (Fin (Fintype.card (F μ))) K :=
    fun a b => T ((eF μ).symm a).val ((eF μ).symm b).val
  -- Assemble global matrix from eigenspace fiber blocks as a `K`-algebra hom
  let assemble : (∀ μ : K, Matrix (Fin (Fintype.card (F μ))) (Fin (Fintype.card (F μ))) K) →
      Matrix (Fin n) (Fin n) K := fun blk i j =>
    if h : d i = d j then blk (d i) (eF (d i) ⟨i, rfl⟩) (eF (d i) ⟨j, h.symm⟩) else 0
  have hblock_mul : ∀ (A_blk B_blk : ∀ μ : K, Matrix (Fin (Fintype.card (F μ)))
      (Fin (Fintype.card (F μ))) K),
      assemble A_blk * assemble B_blk = assemble (fun μ => A_blk μ * B_blk μ) := by
    intro A_blk B_blk
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [assemble]
    by_cases hij : d i = d j
    · conv_rhs => simp only [hij, ↓reduceDIte]
      have hfilt : ∑ k : Fin n,
          (if h1 : d i = d k then
            A_blk (d i) (eF (d i) ⟨i, rfl⟩) (eF (d i) ⟨k, h1.symm⟩) else 0) *
          (if h2 : d k = d j then
            B_blk (d k) (eF (d k) ⟨k, rfl⟩) (eF (d k) ⟨j, h2.symm⟩) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => d k = d i),
            (if h1 : d i = d k then
              A_blk (d i) (eF (d i) ⟨i, rfl⟩) (eF (d i) ⟨k, h1.symm⟩) else 0) *
            (if h2 : d k = d j then
              B_blk (d k) (eF (d k) ⟨k, rfl⟩) (eF (d k) ⟨j, h2.symm⟩) else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
        have hne : d i ≠ d k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp only [hne, ↓reduceDIte, zero_mul]
      have hB_eq : ∀ (μ₁ μ₂ : K) (_ : μ₁ = μ₂) (a b : Fin n)
          (ha₁ : d a = μ₁) (hb₁ : d b = μ₁) (ha₂ : d a = μ₂) (hb₂ : d b = μ₂),
          B_blk μ₁ (eF μ₁ ⟨a, ha₁⟩) (eF μ₁ ⟨b, hb₁⟩) =
            B_blk μ₂ (eF μ₂ ⟨a, ha₂⟩) (eF μ₂ ⟨b, hb₂⟩) := by
        rintro μ _ rfl _ _ _ _ _ _; rfl
      rw [Matrix.mul_apply]
      have hbij : ∑ x : Fin (Fintype.card (F (d i))),
            A_blk (d i) (eF (d i) ⟨i, rfl⟩) x * B_blk (d i) x (eF (d i) ⟨j, hij.symm⟩) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => d k = d i),
            (if h1 : d i = d k then
              A_blk (d i) (eF (d i) ⟨i, rfl⟩) (eF (d i) ⟨k, h1.symm⟩) else 0) *
            (if h2 : d k = d j then
              B_blk (d k) (eF (d k) ⟨k, rfl⟩) (eF (d k) ⟨j, h2.symm⟩) else 0) := by
        refine Finset.sum_bij (fun x _ => ((eF (d i)).symm x).val) ?_ ?_ ?_ ?_
        · intro x _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((eF (d i)).symm x).property⟩
        · intro x _ y _ hxy
          exact (eF (d i)).symm.injective (Subtype.ext hxy)
        · intro k hk
          have hdk : d k = d i := (Finset.mem_filter.mp hk).right
          refine ⟨eF (d i) ⟨k, hdk⟩, Finset.mem_univ _, ?_⟩
          simp only [Equiv.symm_apply_apply]
        · intro x _
          have hx : d ((eF (d i)).symm x).val = d i := ((eF (d i)).symm x).property
          have h1 : d i = d ((eF (d i)).symm x).val := hx.symm
          have h2 : d ((eF (d i)).symm x).val = d j := hx.trans hij
          simp only [h1, h2, ↓reduceDIte]
          have heq_x : eF (d i) ⟨((eF (d i)).symm x).val, h1.symm⟩ = x := by
            simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
          rw [heq_x]
          congr 1
          calc B_blk (d i) x (eF (d i) ⟨j, hij.symm⟩)
              = B_blk (d i) (eF (d i) ⟨((eF (d i)).symm x).val, h1.symm⟩)
                  (eF (d i) ⟨j, hij.symm⟩) := by rw [heq_x]
            _ = B_blk (d ((eF (d i)).symm x).val)
                  (eF (d ((eF (d i)).symm x).val) ⟨((eF (d i)).symm x).val, rfl⟩)
                  (eF (d ((eF (d i)).symm x).val) ⟨j, h2.symm⟩) :=
                  hB_eq (d i) (d ((eF (d i)).symm x).val) h1
                    ((eF (d i)).symm x).val j h1.symm hij.symm rfl h2.symm
      exact hfilt.trans hbij.symm
    · simp only [hij, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h1 : d i = d k
      · have h2 : d k ≠ d j := fun h => hij (h1.trans h)
        simp only [h1, h2, ↓reduceDIte, mul_zero]
      · simp only [h1, ↓reduceDIte, zero_mul]
  have hassemble_one : assemble (fun μ => (1 : Matrix _ _ K)) = 1 := by
    ext i j
    simp only [assemble, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte]
    · by_cases hd : d i = d j
      · simp only [hd, hij, ↓reduceDIte, ↓reduceIte]
        have hne : eF (d i) ⟨i, rfl⟩ ≠ eF (d i) ⟨j, hd.symm⟩ := fun h =>
          hij (congrArg Subtype.val ((eF (d i)).injective h))
        simp only [hne, ↓reduceIte]
      · simp only [hd, hij, ↓reduceDIte, ↓reduceIte]
  have hT_assemble : T = assemble Tblock := by
    ext i j
    simp only [assemble, Tblock]
    by_cases hd : d i = d j
    · simp only [hd, ↓reduceDIte, Equiv.symm_apply_apply]
    · simp only [hd, ↓reduceDIte]
      exact hT_zero_off i j hd
  let assembleAlgHom :
      (∀ μ : K, Matrix (Fin (Fintype.card (F μ))) (Fin (Fintype.card (F μ))) K) →ₐ[K]
      Matrix (Fin n) (Fin n) K :=
    { toFun := assemble
      map_one' := hassemble_one
      map_mul' := fun A_blk B_blk => (hblock_mul A_blk B_blk).symm
      map_zero' := by
        ext i j; simp only [assemble, Pi.zero_apply, Matrix.zero_apply, dite_eq_ite, ite_self]
      map_add' := fun A_blk B_blk => by
        ext i j
        simp only [Matrix.add_apply]
        dsimp only [assemble]
        split_ifs with hd
        · rfl
        · exact (add_zero 0).symm
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← hassemble_one]
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul]
        dsimp only [assemble]
        split_ifs with hd
        · rfl
        · exact (mul_zero r).symm }
  have hTmin := (isGLDiagonalizable_iff_splits_squarefree_minpoly T).mp hT_diag
  have hblock_diag : ∀ μ : K, IsGLDiagonalizable (Tblock μ) := by
    intro μ
    rw [isGLDiagonalizable_iff_splits_squarefree_minpoly]
    have hann : Polynomial.aeval (Tblock μ) (minpoly K T) = 0 := by
      have haeval_T : assemble (Polynomial.aeval Tblock (minpoly K T)) = 0 := by
        have h1 := Polynomial.aeval_algHom_apply assembleAlgHom Tblock (minpoly K T)
        change Polynomial.aeval (assemble Tblock) (minpoly K T) =
          assemble (Polynomial.aeval Tblock (minpoly K T)) at h1
        rw [← hT_assemble, minpoly.aeval K T] at h1
        exact h1.symm
      have hpi : ∀ ν : K,
          Polynomial.aeval Tblock (minpoly K T) ν = Polynomial.aeval (Tblock ν) (minpoly K T) :=
        fun ν => (Polynomial.aeval_algHom_apply
          (Pi.evalAlgHom K (fun μ => Matrix (Fin (Fintype.card (F μ)))
            (Fin (Fintype.card (F μ))) K) ν) Tblock (minpoly K T)).symm
      ext a b
      have hab := congrFun (congrFun haeval_T ((eF μ).symm a).val) ((eF μ).symm b).val
      have ha : d ((eF μ).symm a).val = μ := ((eF μ).symm a).property
      have hb : d ((eF μ).symm b).val = μ := ((eF μ).symm b).property
      have hdd : d ((eF μ).symm a).val = d ((eF μ).symm b).val := ha.trans hb.symm
      simp only [assemble, hdd, ↓reduceDIte, Matrix.zero_apply] at hab
      rw [hpi] at hab
      have hcast : ∀ (ν : K) (hν : ν = μ) (ha' : d ((eF μ).symm a).val = ν)
          (hb' : d ((eF μ).symm b).val = ν),
          Polynomial.aeval (Tblock ν) (minpoly K T)
            (eF ν ⟨((eF μ).symm a).val, ha'⟩) (eF ν ⟨((eF μ).symm b).val, hb'⟩) =
            Polynomial.aeval (Tblock μ) (minpoly K T) a b := by
        rintro _ rfl _ _
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [hcast _ ha rfl hdd.symm] at hab
      exact hab
    have hdvd : minpoly K (Tblock μ) ∣ minpoly K T := minpoly.dvd K (Tblock μ) hann
    have hTne : minpoly K T ≠ 0 := (minpoly.monic (Matrix.isIntegral T)).ne_zero
    exact ⟨hTmin.left.of_dvd hTne hdvd, Squarefree.squarefree_of_dvd hdvd hTmin.right⟩
  choose δ hδ_sim using fun μ => (isGLDiagonalizable_iff_sim _).mp (hblock_diag μ)
  choose Hblk hHblk using hδ_sim
  have hdiag_assemble : Matrix.diagonal d = assemble (fun μ => μ • (1 : Matrix _ _ K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [assemble, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, ↓reduceDIte]
    · simp only [Matrix.diagonal_apply_ne _ hij, assemble]
      by_cases hd : d i = d j
      · simp only [hd, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        have hne : eF (d i) ⟨i, rfl⟩ ≠ eF (d i) ⟨j, hd.symm⟩ := fun h =>
          hij (congrArg Subtype.val ((eF (d i)).injective h))
        rw [Matrix.one_apply_ne hne, mul_zero]
      · simp only [hd, ↓reduceDIte]
  let Hunit : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨assemble (fun μ => (Hblk μ).val), assemble (fun μ => (Hblk μ)⁻¹.val),
      (hblock_mul (fun μ => (Hblk μ).val) (fun μ => (Hblk μ)⁻¹.val)).trans
        (by simp only [Units.mul_inv]; exact hassemble_one),
      (hblock_mul (fun μ => (Hblk μ)⁻¹.val) (fun μ => (Hblk μ).val)).trans
        (by simp only [Units.inv_mul]; exact hassemble_one)⟩
  have hTD_diag : IsGLSimilar (T - Matrix.diagonal d)
      (Matrix.diagonal (fun i => δ (d i) (eF (d i) ⟨i, rfl⟩) - d i)) := by
    refine ⟨Hunit, ?_⟩
    have hsub_ass : T - Matrix.diagonal d = assemble (fun μ => Tblock μ - μ • 1) := by
      rw [hT_assemble, hdiag_assemble]
      ext i j
      rw [Matrix.sub_apply]
      dsimp only [assemble]
      by_cases hd : d i = d j
      · simp only [hd, ↓reduceDIte, Matrix.sub_apply]
      · simp only [hd, ↓reduceDIte, sub_self]
    have hstep1 : assemble (fun μ => (Hblk μ).val) * (T - Matrix.diagonal d) *
        assemble (fun μ => (Hblk μ)⁻¹.val) =
        assemble (fun μ => (Hblk μ).val * (Tblock μ - μ • 1) * (Hblk μ)⁻¹.val) := by
      rw [hsub_ass]
      exact (congrArg (· * assemble (fun μ => (Hblk μ)⁻¹.val))
        (hblock_mul (fun μ => (Hblk μ).val) (fun μ => Tblock μ - μ • 1))).trans
        (hblock_mul (fun μ => (Hblk μ).val * (Tblock μ - μ • 1)) (fun μ => (Hblk μ)⁻¹.val))
    have hconj : ∀ μ : K, (Hblk μ).val * (Tblock μ - μ • 1) * (Hblk μ)⁻¹.val =
        Matrix.diagonal (δ μ) - μ • 1 := fun μ => by
      rw [Matrix.mul_sub, Matrix.sub_mul, hHblk μ, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Units.mul_inv]
    change assemble (fun μ => (Hblk μ).val) * (T - Matrix.diagonal d) *
      assemble (fun μ => (Hblk μ)⁻¹.val) = _
    rw [hstep1]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [assemble, Matrix.diagonal_apply_eq, ↓reduceDIte, hconj (d i), Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · simp only [assemble, Matrix.diagonal_apply_ne _ hij]
      split_ifs with hd
      · have hne : eF (d i) ⟨i, rfl⟩ ≠ eF (d i) ⟨j, hd.symm⟩ := fun h =>
          hij (congrArg Subtype.val ((eF (d i)).injective h))
        rw [hconj (d i), Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
          Matrix.one_apply_ne hne, smul_zero, sub_self]
      · rfl
  have hsim_sub : IsGLSimilar (S₁ - S₂) (T - Matrix.diagonal d) := by
    refine ⟨G, ?_⟩
    rw [Matrix.mul_sub, Matrix.sub_mul, hG]
  exact ⟨fun i => δ (d i) (eF (d i) ⟨i, rfl⟩) - d i, isGLSimilar_trans hsim_sub hTD_diag⟩

/-- C. Chevalley's (1951) additive polynomial Jordan–Chevalley decomposition in all
characteristics (including imperfect fields of characteristic `p`) whenever `A.charpoly.Splits`:
`A = S + N` with `S` diagonalizable, `N ^ n = 0`, `Commute S N`, constant-free polynomials
`S = P(A)` and `N = Q(A)` (`P.coeff 0 = Q.coeff 0 = 0`), and centralizer preservation. -/
theorem jordan_chevalley_exists_poly {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hsplit : A.charpoly.Splits) :
    ∃ (S N : Matrix (Fin n) (Fin n) K) (P Q : Polynomial K),
      A = S + N ∧
      IsGLDiagonalizable S ∧
      N ^ n = 0 ∧
      Commute S N ∧
      P.coeff 0 = 0 ∧
      Q.coeff 0 = 0 ∧
      S = Polynomial.aeval A P ∧
      N = Polynomial.aeval A Q ∧
      ∀ B : Matrix (Fin n) (Fin n) K, Commute A B → Commute S B ∧ Commute N B := by
  classical
  cases n with
  | zero =>
    refine ⟨0, 0, 0, 0, by ext i; exact Fin.elim0 i,
      (isGLDiagonalizable_iff_sim _).mpr ⟨Fin.elim0, 1, by ext i; exact Fin.elim0 i⟩,
      by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i, rfl, rfl,
      by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i,
      fun _ _ => ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩⟩
  | succ n' =>
    let m := n' + 1
    rcases (exists_jordan_canonical_form_iff A).mpr hsplit with ⟨bs, hbs, hconj⟩
    rcases (isConj_iff_isGLSimilar _ _).mp hconj with ⟨G, hG⟩
    let R_list : List K := (bs.map Prod.fst).dedup
    let basePairs : List (Polynomial K × Polynomial K) :=
      R_list.map fun μ => ((Polynomial.X - Polynomial.C μ) ^ m, Polynomial.C μ)
    let allPairs : List (Polynomial K × Polynomial K) :=
      if (0 : K) ∈ R_list then basePairs else (Polynomial.X, 0) :: basePairs
    have hcop_lin : ∀ {a b : K}, a ≠ b →
        IsCoprime ((Polynomial.X - Polynomial.C a) ^ m)
          ((Polynomial.X - Polynomial.C b) ^ m) := fun hab =>
      ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow_left).pow_right
    have hpw_base : basePairs.Pairwise (fun a b => IsCoprime a.fst b.fst) := by
      rw [List.pairwise_map]
      exact (List.nodup_dedup (bs.map Prod.fst)).imp fun hab => hcop_lin hab
    have hpw_all : allPairs.Pairwise (fun a b => IsCoprime a.fst b.fst) := by
      by_cases h0 : (0 : K) ∈ R_list
      · simp only [allPairs, h0, ↓reduceIte]; exact hpw_base
      · simp only [allPairs, h0, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun pair hp => ?_, hpw_base⟩
        rcases List.mem_map.mp hp with ⟨μ, hμ, rfl⟩
        have hμ0 : (0 : K) ≠ μ := fun h => h0 (h ▸ hμ)
        have h1 : IsCoprime (Polynomial.X : Polynomial K) (Polynomial.X - Polynomial.C μ) := by
          simpa only [Polynomial.C_0, sub_zero] using
            Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hμ0).isUnit
        exact h1.pow_right
    rcases poly_crt_list allPairs hpw_all with ⟨P, hP⟩
    let Q : Polynomial K := Polynomial.X - P
    have hX_dvd_P : Polynomial.X ∣ P := by
      by_cases h0 : (0 : K) ∈ R_list
      · have hmem :
            ((Polynomial.X - Polynomial.C (0 : K)) ^ m, Polynomial.C (0 : K)) ∈ allPairs := by
          simp only [allPairs, h0, ↓reduceIte, basePairs]
          exact List.mem_map_of_mem h0
        have hdvd := hP _ hmem
        simp only [map_zero, sub_zero] at hdvd
        exact dvd_trans (dvd_pow_self Polynomial.X (Nat.succ_ne_zero n')) hdvd
      · have hmem : (Polynomial.X, (0 : Polynomial K)) ∈ allPairs := by
          simp only [allPairs, h0, ↓reduceIte]; exact List.mem_cons_self
        have hdvd := hP _ hmem
        simpa only [sub_zero] using hdvd
    have hP0 : P.coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX_dvd_P
    have hQ0 : Q.coeff 0 = 0 := by
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_zero, hP0, sub_self]
    have hP_cong : ∀ b ∈ bs,
        (Polynomial.X - Polynomial.C b.fst) ^ m ∣ (P - Polynomial.C b.fst) := by
      intro b hb
      have hmem_R : b.fst ∈ R_list := List.mem_dedup.mpr (List.mem_map_of_mem hb)
      have hmem_base :
          ((Polynomial.X - Polynomial.C b.fst) ^ m, Polynomial.C b.fst) ∈ basePairs :=
        List.mem_map_of_mem hmem_R
      have hmem_all :
          ((Polynomial.X - Polynomial.C b.fst) ^ m, Polynomial.C b.fst) ∈ allPairs := by
        by_cases h0 : (0 : K) ∈ R_list
        · simp only [allPairs, h0, ↓reduceIte]; exact hmem_base
        · simp only [allPairs, h0, ↓reduceIte]; exact List.mem_cons_of_mem _ hmem_base
      exact hP _ hmem_all
    let S : Matrix (Fin m) (Fin m) K := Polynomial.aeval A P
    let N : Matrix (Fin m) (Fin m) K := Polynomial.aeval A Q
    have hA_eq : A = S + N := by
      simp only [S, N, Q, map_sub, Polynomial.aeval_X, add_sub_cancel]
    have hSN_comm : S * N = N * S := by
      simp only [S, N, ← map_mul, mul_comm P Q]
    have hcomm_B : ∀ B : Matrix (Fin m) (Fin m) K,
        A * B = B * A → S * B = B * S ∧ N * B = B * N := by
      intro B hAB
      have haeval_comm : ∀ R : Polynomial K,
          Polynomial.aeval A R * B = B * Polynomial.aeval A R := fun R => by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Commute.pow_left hAB i]
      exact ⟨haeval_comm P, haeval_comm Q⟩
    -- Evaluate `P` and `Q` on each Jordan block `J_k(μ)` (`k ≤ m`)
    have hblock_nil : ∀ (μ : K) (k : ℕ), (jordanBlockMatrix μ k - μ • 1) ^ k = 0 := fun μ k => by
      have hch := Matrix.aeval_self_charpoly (jordanBlockMatrix μ k)
      rw [jordanBlockMatrix_charpoly] at hch
      simpa only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] using hch
    have hblock_P : ∀ b ∈ bs, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P =
        b.fst • (1 : Matrix (Fin b.snd) (Fin b.snd) K) := by
      intro b hb
      have hb_le : b.snd ≤ m := by
        dsimp only [m]
        rw [← hbs.right]
        exact List.le_sum_of_mem (List.mem_map_of_mem hb)
      rcases hP_cong b hb with ⟨R, hR⟩
      have hPeq : P = Polynomial.C b.fst + (Polynomial.X - Polynomial.C b.fst) ^ m * R := by
        linear_combination hR
      rw [hPeq, map_add (Polynomial.aeval _), map_mul (Polynomial.aeval _), map_pow, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hpow0 : (jordanBlockMatrix b.fst b.snd - b.fst • 1) ^ m = 0 := by
        rw [← Nat.add_sub_cancel' hb_le, pow_add, hblock_nil b.fst b.snd, Matrix.zero_mul]
      rw [hpow0, Matrix.zero_mul, add_zero]
    have hblock_Q_pow : ∀ b ∈ bs,
        (Polynomial.aeval (jordanBlockMatrix b.fst b.snd) Q) ^ m = 0 := by
      intro b hb
      have hb_le : b.snd ≤ m := by
        dsimp only [m]
        rw [← hbs.right]
        exact List.le_sum_of_mem (List.mem_map_of_mem hb)
      simp only [Q, map_sub, Polynomial.aeval_X, hblock_P b hb]
      rw [← Nat.add_sub_cancel' hb_le, pow_add, hblock_nil b.fst b.snd, Matrix.zero_mul]
    -- Conjugate `S` and `N^m` to Jordan block diagonal form
    have haeval_J : ∀ R : Polynomial K,
        G.val * Polynomial.aeval A R * G⁻¹.val =
          (matrixListBlockDiag
            (bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) R⟩ :
              Σ r : ℕ, Matrix (Fin r) (Fin r) K))).submatrix
            (Fin.cast (by rw [List.map_map]; exact hbs.right.symm))
            (Fin.cast (by rw [List.map_map]; exact hbs.right.symm)) := fun R => by
      rw [← aeval_units_conj G A R, hG, jordanCanonicalMatrix_aeval bs hbs.right R]
    have hS_diag : IsGLDiagonalizable S := by
      rw [isGLDiagonalizable_iff_sim]
      refine ⟨fun i => (G.val * S * G⁻¹.val) i i, ⟨G, ?_⟩⟩
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
      · simp only [Matrix.diagonal_apply_ne _ hij]
        dsimp only [S]
        rw [haeval_J P]
        refine matrixListBlockDiag_offDiag_zero _ (fun b hb a c hac => ?_) (fun h => by
          have h' := congrArg Fin.val h
          simp only [Fin.val_cast] at h'
          exact hij (Fin.ext h'))
        rcases List.mem_map.mp hb with ⟨pair, hpair, rfl⟩
        simp only [hblock_P pair hpair, Matrix.smul_apply, Matrix.one_apply, hac, ↓reduceIte,
          smul_zero]
    have hN_pow : N ^ m = 0 := by
      have hconj : G.val * N ^ m * G⁻¹.val = 0 := by
        have h1 : N ^ m = Polynomial.aeval A (Q ^ m) := by simp only [N, map_pow]
        rw [h1, haeval_J (Q ^ m)]
        have hz : matrixListBlockDiag
            (bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) (Q ^ m)⟩ :
              Σ r, Matrix (Fin r) (Fin r) K)) = 0 := by
          refine matrixListBlockDiag_eq_zero _ fun b hb => ?_
          rcases List.mem_map.mp hb with ⟨pair, hpair, rfl⟩
          rw [map_pow]
          exact hblock_Q_pow pair hpair
        rw [hz]
        ext i j; rfl
      exact eq_zero_of_units_conj_eq_zero G hconj
    exact ⟨S, N, P, Q, hA_eq, hS_diag, hN_pow, hSN_comm, hP0, hQ0, rfl, rfl, hcomm_B⟩

/-- C. Chevalley's (1951) strict uniqueness (`∃!`) for the commuting diagonalizable-plus-nilpotent
decomposition in all characteristics whenever `A.charpoly.Splits`, using Mathlib's `IsNilpotent`
and `Commute`. -/
theorem jordan_chevalley_existsUnique {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hsplit : A.charpoly.Splits) :
    ∃! sn : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
      A = sn.fst + sn.snd ∧
      IsGLDiagonalizable sn.fst ∧
      IsNilpotent sn.snd ∧
      Commute sn.fst sn.snd := by
  classical
  rcases jordan_chevalley_exists_poly A hsplit with
    ⟨S, N, _, _, hA, hS, hNpow, hSN, _, _, _, _, hcommB⟩
  refine ⟨(S, N), ⟨hA, hS, ⟨n, hNpow⟩, hSN⟩, ?_⟩
  rintro ⟨S', N'⟩ ⟨hA', hS', ⟨m', hN'pow⟩, hS'N'⟩
  have hAS' : Commute A S' := by
    change A * S' = S' * A
    rw [hA', Matrix.add_mul, Matrix.mul_add, hS'N'.eq]
  have hAN' : Commute A N' := by
    change A * N' = N' * A
    rw [hA', Matrix.add_mul, Matrix.mul_add, hS'N'.eq]
  have hSS' : S * S' = S' * S := (hcommB S' hAS').left.eq
  have hNN' : Commute N N' := (hcommB N' hAN').right
  have hdiff_eq : S - S' = N' - N := by
    have hsum : S + N = S' + N' := hA.symm.trans hA'
    rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, hsum, add_comm]
  have hdiff_diag : IsGLDiagonalizable (S - S') :=
    commuting_diagonalizable_sub_isGLDiagonalizable hS hS' hSS'
  have hdiff_nil : IsNilpotent (S - S') := by
    rw [hdiff_eq]
    exact Commute.isNilpotent_sub hNN'.symm ⟨m', hN'pow⟩ ⟨n, hNpow⟩
  have hdiff0 : S - S' = 0 := by
    rcases (isGLDiagonalizable_iff_sim _).mp hdiff_diag with ⟨δ, ⟨G, hG⟩⟩
    rcases hdiff_nil with ⟨r, hr⟩
    have hdpow : (Matrix.diagonal δ) ^ r = 0 := by
      rw [← hG, units_conj_pow, hr, Matrix.mul_zero, Matrix.zero_mul]
    have hδ0 : δ = 0 := by
      funext i
      have hi : δ i ^ r = 0 := by
        have h := congrFun (congrFun hdpow i) i
        simp only [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply,
          Matrix.zero_apply] at h
        exact h
      exact eq_zero_of_pow_eq_zero hi
    have hdiag_z : Matrix.diagonal δ = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, hδ0, Pi.zero_apply, Matrix.zero_apply]
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
    rw [hdiag_z] at hG
    exact eq_zero_of_units_conj_eq_zero G hG
  have hSeq : S' = S := (sub_eq_zero.mp hdiff0).symm
  have hNeq : N' = N := by
    have hsum : S' + N' = S' + N := by rw [← hA', hA, hSeq]
    exact add_left_cancel hsum
  exact Prod.ext hSeq hNeq

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

