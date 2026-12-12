/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Engel
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lie's Theorem and All-Prime Modular Counterexamples

This module proves Lie's simultaneous upper-triangularization theorem for solvable matrix Lie
subalgebras over algebraically closed characteristic-zero fields, paired with explicit
`2`-dimensional solvable and `3`-dimensional step-`2` nilpotent matrix Lie subalgebras showing
that Lie's theorem fails in every prime characteristic `p` (even over algebraically closed fields).

## Main results

* `Cslib.Algebra.LieAndSl2.lie_solvable_triangularization`: every solvable matrix Lie subalgebra
  over an algebraically closed field of characteristic zero admits a common eigenvector (for
  `1 ≤ n`), simultaneous upper-triangularization, dimension `≤ n(n + 1)/2`, and nilpotent derived
  subalgebra.
* `Cslib.Algebra.LieAndSl2.modularShiftMat`, `Cslib.Algebra.LieAndSl2.modularDiagMat`,
  `Cslib.Algebra.LieAndSl2.modularDerivMat`, `Cslib.Algebra.LieAndSl2.modularMulMat`: explicit
  `p × p` matrix generators for the modular counterexamples.
* `Cslib.Algebra.LieAndSl2.lie_theorem_fails_every_prime_char`: for every prime `p` and every field
  `K` of characteristic `p`, exhibits a `2`-dimensional solvable matrix Lie subalgebra (with
  non-nilpotent commutator) and a `3`-dimensional step-`2` nilpotent matrix Lie subalgebra that
  both lack a common eigenvector.

## Implementation notes

* The inductive triangularization in `lie_exists_gl` mirrors `Engel.lean` by conjugating a common
  eigenvector into column `0` via `exists_gl_col0_eq`, projecting onto the trailing
  `(n - 1) × (n - 1)` block via `submatrixSuccLieHom`, and preserving solvability along the
  surjective homomorphism.
* `upperTriSubmodule`, `conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one`, and
  `lie_mem_of_mem_span` are exposed for reuse in Cartan's trace solvability criterion.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K : Type u} [Field K]

/-! ### Upper-triangular matrices and Lie's theorem -/

/-- Upper-triangular `n × n` matrices over `K`. -/
@[expose] def upperTriSubmodule (K : Type u) [Field K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | ∀ i j : Fin n, j < i → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]

private lemma finrank_upperTri (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (upperTriSubmodule K n) = n * (n + 1) / 2 := by
  rw [finrank_matrix_support K (upperTriSubmodule K n) (fun i j => i ≤ j) (fun X => by
    constructor
    · intro h i j hij
      exact h i j (not_le.mp hij)
    · intro h i j hij
      exact h i j (not_le.mpr hij))]
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n =>
      @decide (p.fst ≤ p.snd) (Classical.propDecidable _)).card =
      ∑ j : Fin n, (Finset.Iic j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [decide_eq_true_eq, ← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  rw [hcard]
  simp only [Fin.card_Iic]
  rw [Fin.sum_univ_eq_sum_range (fun m => m + 1) n, Finset.sum_add_distrib,
    Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  cases n with
  | zero => rfl
  | succ m =>
    have hmul : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hmul' : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm (m + 1) m]
    have h2 : 2 * (m * (m + 1) / 2 + (m + 1)) = 2 * ((m + 1) * (m + 1 + 1) / 2) := by
      rw [mul_add, hmul, hmul']
      ring
    exact Nat.eq_of_mul_eq_mul_left Nat.two_pos h2

private lemma lieBracket_mem_strictUpperTri_of_upperTri {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) K} (hX : X ∈ upperTriSubmodule K n)
    (hY : Y ∈ upperTriSubmodule K n) :
    ⁅X, Y⁆ ∈ strictUpperTri K n := by
  intro i j hij
  change (X * Y - Y * X) i j = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have h1 : ∑ m : Fin n, X j m * Y m j = X j j * Y j j := by
      rw [Finset.sum_eq_single j]
      · intro m _ hmj
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · rw [hX j m hlt, zero_mul]
        · rw [hY m j hgt, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have h2 : ∑ m : Fin n, Y j m * X m j = Y j j * X j j := by
      rw [Finset.sum_eq_single j]
      · intro m _ hmj
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · rw [hY j m hlt, zero_mul]
        · rw [hX m j hgt, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, mul_comm, sub_self]
  · have h1 : ∑ m : Fin n, X i m * Y m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : m < i
      · rw [hX i m hm, zero_mul]
      · rw [hY m j (lt_of_lt_of_le hlt (not_lt.mp hm)), mul_zero]
    have h2 : ∑ m : Fin n, Y i m * X m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : m < i
      · rw [hY i m hm, zero_mul]
      · rw [hX m j (lt_of_lt_of_le hlt (not_lt.mp hm)), mul_zero]
    rw [h1, h2, sub_self]

private lemma lie_common_eigenvector [CharZero K] [IsAlgClosed K] {n : ℕ}
    (hn : 1 ≤ n) (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L] :
    ∃ (v : Fin n → K) (wt : L →ₗ[K] K), v ≠ 0 ∧ ∀ X : L, X.val.mulVec v = wt X • v := by
  have hnt : Nontrivial (MatVec K n) :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    inferInstanceAs (Nontrivial (Fin n → K))
  have hfin : Module.Finite K (MatVec K n) := inferInstanceAs (Module.Finite K (Fin n → K))
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L (MatVec K n)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace (MatVec K n) χ)
  refine ⟨v, χ, fun h => hv0 (Subtype.ext h), fun X => ?_⟩
  exact (LieModule.mem_weightSpace (R := K) (L := L) (M := MatVec K n) (χ := χ) (m := v)).mp hv X

private lemma lie_exists_gl [CharZero K] [IsAlgClosed K] :
    ∀ {n : ℕ} (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L],
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0
  | 0, _, _ => ⟨1, fun _ _ i => i.elim0⟩
  | n + 1, L, _ => by
    -- Place a common eigenvector in column 0 so `L₁` is block upper-triangular.
    obtain ⟨v, wt, hv, hv_eig⟩ := lie_common_eigenvector (by omega) L
    obtain ⟨P₁, hP₁⟩ := exists_gl_col0_eq hv
    let L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
      L.map (conjLieEquiv P₁).toLieHom
    have hL₁_col0 : ∀ Y ∈ L₁, ∀ i : Fin n, Y i.succ 0 = 0 := by
      rintro _ ⟨X, hX, rfl⟩ i
      have hPinv_mul : (P₁⁻¹).val * P₁.val = 1 := congrArg Units.val (inv_mul_cancel P₁)
      have hPinv : (P₁⁻¹).val.mulVec v = Pi.single 0 1 := by
        rw [← hP₁, Matrix.mulVec_mulVec, hPinv_mul, Matrix.one_mulVec]
      have hvec : ((P₁⁻¹).val * X * P₁.val).mulVec (Pi.single 0 1) =
          wt ⟨X, hX⟩ • Pi.single 0 1 := by
        rw [← Matrix.mulVec_mulVec, hP₁, ← Matrix.mulVec_mulVec, hv_eig ⟨X, hX⟩,
          Matrix.mulVec_smul, hPinv]
      have hi := congrFun hvec i.succ
      change (conjLieEquiv P₁ X) i.succ 0 = 0
      rw [conjLieEquiv_apply]
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
        Fin.succ_ne_zero, ↓reduceIte, smul_zero] using hi
    -- Project onto the trailing `n × n` block; surjectivity transfers solvability.
    let subHom := submatrixSuccLieHom L₁ hL₁_col0
    let L' : LieSubalgebra K (Matrix (Fin n) (Fin n) K) := subHom.range
    let compHom : L →ₗ⁅K⁆ L' :=
      { toFun := fun X => ⟨subHom ⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩,
          ⟨⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩, rfl⟩⟩
        map_add' := fun X Y => Subtype.ext (by
          change ((conjLieEquiv P₁ (X.val + Y.val)).submatrix Fin.succ Fin.succ) = _
          rw [map_add]
          rfl)
        map_smul' := fun c X => Subtype.ext (by
          change ((conjLieEquiv P₁ (c • X.val)).submatrix Fin.succ Fin.succ) = _
          rw [map_smul]
          rfl)
        map_lie' := fun {X Y} => Subtype.ext (by
          have hbr := subHom.map_lie
            (x := ⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩)
            (y := ⟨conjLieEquiv P₁ Y.val, ⟨Y.val, Y.property, rfl⟩⟩)
          have h1 : (⟨conjLieEquiv P₁ ⁅X, Y⁆.val, ⟨⁅X, Y⁆.val, ⁅X, Y⁆.property, rfl⟩⟩ : L₁) =
              ⁅(⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩ : L₁),
                ⟨conjLieEquiv P₁ Y.val, ⟨Y.val, Y.property, rfl⟩⟩⁆ :=
            Subtype.ext ((conjLieEquiv P₁).map_lie X.val Y.val)
          change subHom ⟨conjLieEquiv P₁ ⁅X, Y⁆.val, _⟩ = _
          rw [h1, hbr]
          rfl) }
    have hcomp_surj : Function.Surjective compHom := by
      rintro ⟨_, ⟨⟨_, ⟨X, hX, rfl⟩⟩, rfl⟩⟩
      exact ⟨⟨X, hX⟩, rfl⟩
    have : LieAlgebra.IsSolvable L' :=
      Function.Surjective.lieAlgebra_isSolvable (f := compHom) hcomp_surj
    obtain ⟨Q, hQ⟩ := lie_exists_gl L'
    refine ⟨P₁ * blockLiftGL Q, fun X hX i j hij => ?_⟩
    have hcol0 := hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩
    exact conjMat_mul_blockLift_eq_zero P₁ Q X hcol0
      (fun hi hj => by
        subst hi
        subst hj
        exact absurd hij (lt_irrefl 0))
      (fun j' hi hj => by
        subst hi
        subst hj
        exact absurd (Fin.lt_def.mp hij) (by simp))
      (fun i' j' hi hj => by
        subst hi
        subst hj
        exact hQ ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ)
          ⟨⟨conjLieEquiv P₁ X, ⟨X, hX, rfl⟩⟩, rfl⟩ i' j' (Fin.succ_lt_succ_iff.mp hij))

/-- If conjugation by `P` upper-triangularizes `L`, then every element of `[L, L]` conjugates into
`strictUpperTri K n`. -/
lemma conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one {n : ℕ}
    {L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)}
    {P : Matrix.GeneralLinearGroup (Fin n) K}
    (hP : ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0)
    {Z : L} (hZ : Z ∈ LieAlgebra.derivedSeries K L 1) :
    conjLieEquiv P Z.val ∈ strictUpperTri K n := by
  have hbr_sut : ∀ A B : L, conjLieEquiv P ⁅A, B⁆.val ∈ strictUpperTri K n := fun A B => by
    change conjLieEquiv P ⁅A.val, B.val⁆ ∈ strictUpperTri K n
    rw [(conjLieEquiv P).map_lie]
    exact lieBracket_mem_strictUpperTri_of_upperTri
      (fun i j hij => by
        rw [conjLieEquiv_apply]
        exact hP A.val A.property i j hij)
      (fun i j hij => by
        rw [conjLieEquiv_apply]
        exact hP B.val B.property i j hij)
  let J : LieIdeal K L :=
    { carrier := {A : L | conjLieEquiv P A.val ∈ strictUpperTri K n}
      add_mem' := fun {A B} hA hB => by
        change conjLieEquiv P (A.val + B.val) ∈ strictUpperTri K n
        rw [map_add]
        exact (strictUpperTri K n).add_mem hA hB
      zero_mem' := by
        change conjLieEquiv P 0 ∈ strictUpperTri K n
        rw [map_zero]
        exact (strictUpperTri K n).zero_mem
      smul_mem' := fun c {A} hA => by
        change conjLieEquiv P (c • A.val) ∈ strictUpperTri K n
        rw [map_smul]
        exact (strictUpperTri K n).smul_mem c hA
      lie_mem := fun {A B} _ => hbr_sut A B }
  have hle : LieAlgebra.derivedSeries K L 1 ≤ J := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.toSubmodule_le_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    exact hbr_sut a.val b.val
  exact hle hZ

/-- **Lie's theorem (1876):** over an algebraically closed field of characteristic zero, every
solvable matrix Lie subalgebra admits a common eigenvector (when `1 ≤ n`), simultaneous
upper-triangularization, dimension at most `n(n + 1)/2`, and nilpotent derived subalgebra. -/
theorem lie_solvable_triangularization [CharZero K] [IsAlgClosed K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L] :
    (1 ≤ n → ∃ (v : Fin n → K) (wt : L →ₗ[K] K),
      v ≠ 0 ∧ ∀ X : L, X.val.mulVec v = wt X • v) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank K L ≤ n * (n + 1) / 2 ∧
    ∀ Z ∈ LieAlgebra.derivedSeries K L 1, Z.val ^ n = 0 := by
  obtain ⟨P, hP⟩ := lie_exists_gl L
  refine ⟨fun hn => lie_common_eigenvector hn L, ⟨P, hP⟩,
    (finrank_le_of_conjLieEquiv_mem L P (upperTriSubmodule K n) hP).trans_eq
      (finrank_upperTri K n), ?_⟩
  -- Every commutator conjugates into `strictUpperTri K n`, hence has vanishing `n`-th power.
  intro Z hZ
  have hZ_conj : conjLieEquiv P Z.val ∈ strictUpperTri K n :=
    conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one hP hZ
  have hpow : (conjLieEquiv P Z.val) ^ n = 0 := strictUpperTri_pow_eq_zero hZ_conj
  rw [conjLieEquiv_apply, matPow_conj] at hpow
  have h := congrArg (fun M => P.val * M * (P⁻¹).val) hpow
  have h1 : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
  have h2 : P.val * ((P⁻¹).val * Z.val ^ n * P.val) * (P⁻¹).val = Z.val ^ n := by
    calc P.val * ((P⁻¹).val * Z.val ^ n * P.val) * (P⁻¹).val
        = (P.val * (P⁻¹).val) * Z.val ^ n * (P.val * (P⁻¹).val) := by
          simp only [Matrix.mul_assoc]
      _ = Z.val ^ n := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [h2, Matrix.mul_zero, Matrix.zero_mul] at h
  exact h

/-! ### All-prime modular counterexamples to Lie's theorem -/

/-- Cyclic shift matrix `(i, (i + 1) mod p)` over `K` of size `p × p`. -/
@[expose] def modularShiftMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if (i.val + 1) % p = j.val then 1 else 0

/-- Diagonal coordinate matrix `diag(0, 1, ..., p - 1)` over `K` of size `p × p`. -/
@[expose] def modularDiagMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i = j then (i.val : K) else 0

/-- Truncated derivation matrix `D(e_j) = j · e_{j - 1}` over `K` of size `p × p`. -/
@[expose] def modularDerivMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i.val + 1 = j.val then (j.val : K) else 0

/-- Truncated multiplication matrix `M(e_j) = e_{j + 1}` over `K` of size `p × p`. -/
@[expose] def modularMulMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if j.val + 1 = i.val then 1 else 0

private lemma lieSpan_eq_mk_span {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) K)}
    (hclosed : ∀ ⦃X Y : Matrix (Fin n) (Fin n) K⦄,
      X ∈ Submodule.span K S → Y ∈ Submodule.span K S → ⁅X, Y⁆ ∈ Submodule.span K S) :
    (LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K) S).toSubmodule = Submodule.span K S := by
  let L : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    { toSubmodule := Submodule.span K S
      lie_mem' := fun {X Y} hX hY => hclosed hX hY }
  have heq : LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K) S = L :=
    le_antisymm (LieSubalgebra.lieSpan_le.mpr fun X hX => Submodule.subset_span hX)
      (fun X hX => (Submodule.span_le.mpr (fun Y hY => LieSubalgebra.subset_lieSpan hY)) hX)
  exact congrArg LieSubalgebra.toSubmodule heq

/-- If all Lie brackets of generators from `s` and `t` lie in a submodule `U`, then so does every
bracket of elements from `span K s` and `span K t`. -/
lemma lie_mem_of_mem_span {K' : Type*} {L : Type*} [Field K'] [LieRing L] [LieAlgebra K' L]
    {s t : Set L} {U : Submodule K' L}
    (hst : ∀ a ∈ s, ∀ b ∈ t, ⁅a, b⁆ ∈ U)
    {x y : L} (hx : x ∈ Submodule.span K' s) (hy : y ∈ Submodule.span K' t) :
    ⁅x, y⁆ ∈ U := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro b hb
      exact hst a ha b hb
    · rw [lie_zero]
      exact zero_mem U
    · intro b₁ b₂ _ _ h₁ h₂
      rw [lie_add]
      exact add_mem h₁ h₂
    · intro c b _ hb
      rw [lie_smul]
      exact U.smul_mem c hb
  · rw [zero_lie]
    exact zero_mem U
  · intro a₁ a₂ _ _ h₁ h₂
    rw [add_lie]
    exact add_mem h₁ h₂
  · intro c a _ ha
    rw [smul_lie]
    exact U.smul_mem c ha

private lemma lieIdeal_bracket_eq_bot {K' : Type*} {L : Type*} [Field K'] [LieRing L]
    [LieAlgebra K' L] {I J : LieIdeal K' L} (h : ∀ a ∈ I, ∀ b ∈ J, ⁅a, b⁆ = 0) :
    ⁅I, J⁆ = ⊥ := by
  rw [← LieSubmodule.toSubmodule_eq_bot, LieSubmodule.lieIdeal_oper_eq_linear_span, eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  exact (Submodule.mem_bot K').mpr (h a.val a.property b.val b.property)

private lemma modularDiagMat_mulVec_apply {p : ℕ} (v : Fin p → K) (i : Fin p) :
    (modularDiagMat K p).mulVec v i = (i.val : K) * v i := by
  simp [Matrix.mulVec, dotProduct, modularDiagMat]

private lemma modularShiftMat_mulVec_apply {p : ℕ} (hp : 0 < p) (v : Fin p → K) (i : Fin p) :
    (modularShiftMat K p).mulVec v i = v ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩ := by
  simp only [Matrix.mulVec, dotProduct, modularShiftMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩]
  · simp
  · intro j _ hj
    exact ite_eq_right fun h => hj (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma modularShiftMat_lie_modularDiagMat {p : ℕ} [CharP K p] :
    ⁅modularShiftMat K p, modularDiagMat K p⁆ = modularShiftMat K p := by
  ext i j
  change (modularShiftMat K p * modularDiagMat K p -
    modularDiagMat K p * modularShiftMat K p) i j = modularShiftMat K p i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, modularShiftMat, modularDiagMat]
  rw [Finset.sum_eq_single j (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single i (fun _ _ h => by simp [h.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, ite_mul, mul_ite, one_mul, mul_one, mul_zero, zero_mul]
  split_ifs with h
  · have hj_cast : (j.val : K) = (i.val : K) + 1 := by
      rw [← h]
      have hdiv := Nat.div_add_mod (i.val + 1) p
      have hcast := congrArg (fun m : ℕ => (m : K)) hdiv
      simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, zero_add,
        Nat.cast_one] at hcast
      exact hcast
    rw [hj_cast]
    ring
  · simp

private lemma modularShiftMat_pow_apply {p : ℕ} (hp : 0 < p) (k : ℕ) (i j : Fin p) :
    (modularShiftMat K p ^ k) i j = if (i.val + k) % p = j.val then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
    by_cases h : i = j
    · subst h
      simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    let m₀ : Fin p := ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩
    rw [Finset.sum_eq_single m₀]
    · simp only [modularShiftMat, m₀, ↓reduceIte, one_mul, ih]
      have hmod : ((i.val + 1) % p + k) % p = (i.val + (k + 1)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
      simp only [hmod]
    · intro m _ hm
      have hne : (i.val + 1) % p ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp [modularShiftMat, hne]
    · intro h
      exact absurd (Finset.mem_univ m₀) h

private lemma modular_two_dim_counterexample {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) = 2 ∧
      LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 2 = ⊥ ∧
      (¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularShiftMat K p, modularDiagMat K p}, ∃ c : K, X.mulVec v = c • v) ∧
      ∃ Z ∈ LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 1, Z.val ^ p ≠ 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  set P := modularShiftMat K p
  set Q := modularDiagMat K p
  set S₂ : Submodule K (Matrix (Fin p) (Fin p) K) := Submodule.span K ({P, Q} : Set _)
  set L₂ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K) ({P, Q} : Set _)
  have hPQ : ⁅P, Q⁆ = P := modularShiftMat_lie_modularDiagMat
  have hQP : ⁅Q, P⁆ = -P := by rw [← lie_skew, hPQ]
  -- Show `L₂` equals the `2`-dimensional linear span of `{P, Q}` with derived series `≤ span {P}`.
  have hbr_in_P : ∀ ⦃X Y : Matrix (Fin p) (Fin p) K⦄, X ∈ S₂ → Y ∈ S₂ →
      ⁅X, Y⁆ ∈ Submodule.span K ({P} : Set _) := by
    intro X Y hX hY
    refine lie_mem_of_mem_span ?_ hX hY
    rintro A (rfl | rfl) B (rfl | rfl)
    · rw [lie_self]
      exact zero_mem _
    · rw [hPQ]
      exact Submodule.subset_span rfl
    · rw [hQP]
      exact neg_mem (Submodule.subset_span rfl)
    · rw [lie_self]
      exact zero_mem _
  have hL₂_eq : L₂.toSubmodule = S₂ :=
    lieSpan_eq_mk_span fun X Y hX hY =>
      Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)) (hbr_in_P hX hY)
  have hfin2 : Module.finrank K L₂ = 2 := by
    change Module.finrank K L₂.toSubmodule = 2
    rw [hL₂_eq]
    let f : Fin 2 → Matrix (Fin p) (Fin p) K := ![P, Q]
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
      have h11 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
      have hP01 : P ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
        simp [P, modularShiftMat, Nat.mod_eq_of_lt (by omega : 0 + 1 < p)]
      have hQ01 : Q ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 :=
        ite_eq_right fun h => Nat.zero_ne_one (congrArg Fin.val h)
      have hP11 : P ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by
        refine ite_eq_right fun h => ?_
        dsimp only at h
        by_cases hp2' : p = 2
        · subst hp2'
          simp at h
        · rw [Nat.mod_eq_of_lt (by omega)] at h
          omega
      have hQ11 : Q ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        simp [Q, modularDiagMat]
      rw [Fin.sum_univ_two] at h01 h11
      intro i
      fin_cases i
      · simpa [f, hP01, hQ01] using h01
      · simpa [f, hP11, hQ11] using h11
    have hspan : Submodule.span K (Set.range f) = S₂ := by
      congr 1
      ext X
      simp [f, or_comm]
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hder1_le : ∀ Z : L₂, Z ∈ LieAlgebra.derivedSeries K L₂ 1 →
      Z.val ∈ Submodule.span K ({P} : Set _) := by
    intro Z hZ
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hZ
    refine Submodule.span_induction (p := fun A _ => A.val ∈ Submodule.span K ({P} : Set _))
      ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨A, B, rfl⟩
      exact hbr_in_P (hL₂_eq ▸ A.val.property) (hL₂_eq ▸ B.val.property)
    · exact zero_mem _
    · intro A B _ _ hA hB
      exact add_mem hA hB
    · intro c A _ hA
      exact Submodule.smul_mem _ c hA
  have hder2 : LieAlgebra.derivedSeries K L₂ 2 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def]
    refine lieIdeal_bracket_eq_bot fun A hA B hB => ?_
    rcases Submodule.mem_span_singleton.mp (hder1_le A hA) with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp (hder1_le B hB) with ⟨b, hb⟩
    apply Subtype.ext
    change ⁅A.val, B.val⁆ = 0
    rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hP_mem : P ∈ L₂ := LieSubalgebra.subset_lieSpan (Or.inl rfl)
  have hQ_mem : Q ∈ L₂ := LieSubalgebra.subset_lieSpan (Or.inr rfl)
  -- Rule out any common eigenvector: `Q` forces support on a single coordinate, which `P` shifts.
  have hno_eig : ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₂, ∃ c : K, X.mulVec v = c • v := by
    rintro ⟨v, hv, heig⟩
    obtain ⟨cP, hcP⟩ := heig P hP_mem
    obtain ⟨cQ, hcQ⟩ := heig Q hQ_mem
    have hex : ∃ i₀ : Fin p, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hcQ_eq : cQ = (i₀.val : K) := by
      have hq := congrFun hcQ i₀
      rw [modularDiagMat_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hq
      exact mul_right_cancel₀ hi₀ hq.symm
    have hother : ∀ j : Fin p, j ≠ i₀ → v j = 0 := by
      intro j hj
      have hq := congrFun hcQ j
      rw [modularDiagMat_mulVec_apply, Pi.smul_apply, smul_eq_mul, hcQ_eq] at hq
      have hne : (j.val : K) - (i₀.val : K) ≠ 0 := by
        intro heq
        have hcast : (j.val : K) = (i₀.val : K) := sub_eq_zero.mp heq
        have hlt_ne : ∀ a b : Fin p, a.val < b.val → (a.val : K) ≠ (b.val : K) := by
          intro a b hab hEq
          have hsub : ((b.val - a.val : ℕ) : K) = 0 := by
            rw [Nat.cast_sub (le_of_lt hab), hEq, sub_self]
          have hle :=
            Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p (b.val - a.val)).mp hsub)
          omega
        rcases lt_or_gt_of_ne (fun h => hj (Fin.ext h)) with hlt | hgt
        · exact hlt_ne j i₀ hlt hcast
        · exact hlt_ne i₀ j hgt hcast.symm
      have hmul : ((j.val : K) - (i₀.val : K)) * v j = 0 := by
        rw [sub_mul, hq, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hcP0 : cP = 0 := by
      have h1 := congrFun hcP i₀
      rw [modularShiftMat_mulVec_apply (by omega), Pi.smul_apply, smul_eq_mul] at h1
      have hne : (⟨(i₀.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) ≠ i₀ := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only at hval
        by_cases hlast : i₀.val + 1 < p
        · rw [Nat.mod_eq_of_lt hlast] at hval
          omega
        · have hlast_eq : i₀.val + 1 = p := by omega
          rw [hlast_eq, Nat.mod_self] at hval
          omega
      rw [hother _ hne] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hi₀
    let prev : Fin p := ⟨(i₀.val + p - 1) % p, Nat.mod_lt _ (by omega)⟩
    have hprev_add : i₀.val + p - 1 + 1 = i₀.val + p := by omega
    have hprev_succ : (prev.val + 1) % p = i₀.val := by
      dsimp only [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hprev_add, Nat.add_mod_right,
        Nat.mod_eq_of_lt i₀.isLt]
    have h2 := congrFun hcP prev
    rw [modularShiftMat_mulVec_apply (by omega), hcP0, zero_smul, Pi.zero_apply] at h2
    have hidx : (⟨(prev.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = i₀ :=
      Fin.ext hprev_succ
    rw [hidx] at h2
    exact hi₀ h2
  -- Show `P ∈ [L₂, L₂]` has `P ^ p = 1 ≠ 0`, witnessing non-nilpotency of the derived subalgebra.
  have hP_nonnil : P ^ p ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [modularShiftMat_pow_apply (by omega) p ⟨0, by omega⟩ ⟨0, by omega⟩] at h00
    simp only [zero_add, Nat.mod_self, ↓reduceIte, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hP_der1 : (⟨P, hP_mem⟩ : L₂) ∈ LieAlgebra.derivedSeries K L₂ 1 := by
    have hbr : ⁅(⟨P, hP_mem⟩ : L₂), (⟨Q, hQ_mem⟩ : L₂)⁆ = (⟨P, hP_mem⟩ : L₂) := Subtype.ext hPQ
    rw [← hbr, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  exact ⟨hfin2, hder2, hno_eig, ⟨P, hP_mem⟩, hP_der1, hP_nonnil⟩

private lemma modularDerivMat_lie_modularMulMat {p : ℕ} (hp2 : 2 ≤ p) [CharP K p] :
    ⁅modularDerivMat K p, modularMulMat K p⁆ = 1 := by
  ext i j
  change (modularDerivMat K p * modularMulMat K p -
    modularMulMat K p * modularDerivMat K p) i j = (1 : Matrix (Fin p) (Fin p) K) i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, modularDerivMat, modularMulMat, Matrix.one_apply]
  have h1 : ∑ m : Fin p,
      (if i.val + 1 = m.val then (m.val : K) else 0) *
        (if j.val + 1 = m.val then (1 : K) else 0) =
      if i = j ∧ i.val + 1 < p then ((i.val + 1 : ℕ) : K) else 0 := by
    by_cases h : i = j ∧ i.val + 1 < p
    · rcases h with ⟨rfl, hlt⟩
      rw [ite_eq_left ⟨rfl, hlt⟩]
      rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
      · simp
      · intro m _ hm
        have hne : i.val + 1 ≠ m.val := fun heq => hm (Fin.ext heq.symm)
        simp [hne]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h1' h2'
      · exact absurd ⟨Fin.ext (by omega), by omega⟩ h
      · simp
      · simp
      · simp
  have h2 : ∑ m : Fin p,
      (if m.val + 1 = i.val then (1 : K) else 0) *
        (if m.val + 1 = j.val then (j.val : K) else 0) =
      if i = j ∧ 0 < i.val then (i.val : K) else 0 := by
    by_cases h : i = j ∧ 0 < i.val
    · rcases h with ⟨rfl, hpos⟩
      rw [ite_eq_left ⟨rfl, hpos⟩]
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hpos]
      · intro m _ hm
        have hne : m.val + 1 ≠ i.val := fun heq => hm (Fin.ext (Nat.eq_sub_of_add_eq heq))
        simp [hne]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h1' h2'
      · exact absurd ⟨Fin.ext (by omega), by omega⟩ h
      · simp
      · simp
      · simp
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    simp only [true_and, ↓reduceIte]
    by_cases h0 : 0 < i.val
    · by_cases hlt : i.val + 1 < p
      · simp only [hlt, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hip : i.val + 1 = p := by omega
        simp only [hlt, h0, ↓reduceIte, zero_sub]
        have hcast : (i.val : K) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, hip, CharP.cast_eq_zero K p]
        exact eq_of_sub_eq_zero (by linear_combination -hcast)
    · have hi0 : i.val = 0 := by omega
      have h1lt : 1 < p := by omega
      simp [hi0, h1lt]
  · simp [hij]

private lemma modular_three_dim_counterexample {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularDerivMat K p, modularMulMat K p, 1}) = 3 ∧
      LieModule.lowerCentralSeries K
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1})
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}) 2 = ⊥ ∧
      ¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}, ∃ c : K, X.mulVec v = c • v := by
  have hp2 : 2 ≤ p := hp.two_le
  set D := modularDerivMat K p
  set M := modularMulMat K p
  set S₃ : Submodule K (Matrix (Fin p) (Fin p) K) :=
    Submodule.span K ({D, M, (1 : Matrix (Fin p) (Fin p) K)} : Set _)
  set L₃ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
    ({D, M, (1 : Matrix (Fin p) (Fin p) K)} : Set _)
  have hDM : ⁅D, M⁆ = 1 := modularDerivMat_lie_modularMulMat hp2
  have hMD : ⁅M, D⁆ = -1 := by rw [← lie_skew, hDM]
  have h1L : ∀ X : Matrix (Fin p) (Fin p) K, ⁅(1 : Matrix (Fin p) (Fin p) K), X⁆ = 0 := by
    intro X
    change 1 * X - X * 1 = 0
    rw [Matrix.one_mul, Matrix.mul_one, sub_self]
  have hR1 : ∀ X : Matrix (Fin p) (Fin p) K, ⁅X, (1 : Matrix (Fin p) (Fin p) K)⁆ = 0 := by
    intro X
    change X * 1 - 1 * X = 0
    rw [Matrix.mul_one, Matrix.one_mul, sub_self]
  -- Show `L₃` is the `3`-dimensional Weyl-Heisenberg subalgebra with `[L₃, L₃] ≤ K · 1`.
  have hbr_mem : ∀ ⦃X Y : Matrix (Fin p) (Fin p) K⦄, X ∈ S₃ → Y ∈ S₃ →
      ⁅X, Y⁆ ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _) := by
    intro X Y hX hY
    refine lie_mem_of_mem_span ?_ hX hY
    rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl)
    · rw [lie_self]
      exact zero_mem _
    · rw [hDM]
      exact Submodule.subset_span rfl
    · rw [hR1]
      exact zero_mem _
    · rw [hMD]
      exact neg_mem (Submodule.subset_span rfl)
    · rw [lie_self]
      exact zero_mem _
    · rw [hR1]
      exact zero_mem _
    · rw [h1L]
      exact zero_mem _
    · rw [h1L]
      exact zero_mem _
    · rw [h1L]
      exact zero_mem _
  have hL₃_eq : L₃.toSubmodule = S₃ :=
    lieSpan_eq_mk_span fun X Y hX hY =>
      Submodule.span_mono (fun Z hZ => Or.inr (Or.inr hZ)) (hbr_mem hX hY)
  have hfin3 : Module.finrank K L₃ = 3 := by
    change Module.finrank K L₃.toSubmodule = 3
    rw [hL₃_eq]
    let f : Fin 3 → Matrix (Fin p) (Fin p) K := ![D, M, 1]
    have hf0 : f 0 = D := rfl
    have hf1 : f 1 = M := rfl
    have hf2 : f 2 = 1 := rfl
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
      have h10 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨0, by omega⟩
      have h00 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
      have hne01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ :=
        fun h => Nat.zero_ne_one (congrArg Fin.val h)
      have hD01 : D ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [D, modularDerivMat]
      have hD10 : D ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [D, modularDerivMat]
      have hD00 : D ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [D, modularDerivMat]
      have hM01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by simp [M, modularMulMat]
      have hM10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [M, modularMulMat]
      have hM00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [M, modularMulMat]
      have hI01 : (1 : Matrix (Fin p) (Fin p) K) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
        simp [hne01]
      have hI10 : (1 : Matrix (Fin p) (Fin p) K) ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
        simp [hne01.symm]
      have hI00 : (1 : Matrix (Fin p) (Fin p) K) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
        simp
      rw [Fin.sum_univ_three] at h01 h10 h00
      intro i
      fin_cases i
      · simpa [hf0, hf1, hf2, hD01, hM01, hI01] using h01
      · simpa [hf0, hf1, hf2, hD10, hM10, hI10] using h10
      · simpa [hf0, hf1, hf2, hD00, hM00, hI00] using h00
    have hspan : Submodule.span K (Set.range f) = S₃ := by
      congr 1
      ext X
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl hf0.symm
        · exact Or.inr (Or.inl hf1.symm)
        · exact Or.inr (Or.inr hf2.symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, hf0⟩
        · exact ⟨1, hf1⟩
        · exact ⟨2, hf2⟩
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  -- Establish step-2 nilpotency and refute any common eigenvector via `[D, M] = 1`.
  have hlcs1 : ∀ Z : L₃, Z ∈ LieModule.lowerCentralSeries K L₃ L₃ 1 →
      Z.val ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _) := by
    intro Z hZ
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hZ
    refine Submodule.span_induction
      (p := fun A _ => A.val ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _))
      ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨A, B, rfl⟩
      exact hbr_mem (hL₃_eq ▸ A.val.property) (hL₃_eq ▸ B.val.property)
    · exact zero_mem _
    · intro A B _ _ hA hB
      exact add_mem hA hB
    · intro c A _ hA
      exact Submodule.smul_mem _ c hA
  have hlcs2 : LieModule.lowerCentralSeries K L₃ L₃ 2 = ⊥ := by
    rw [LieModule.lowerCentralSeries_succ]
    refine lieIdeal_bracket_eq_bot fun A _ B hB => ?_
    rcases Submodule.mem_span_singleton.mp (hlcs1 B hB) with ⟨c, hc⟩
    apply Subtype.ext
    change ⁅A.val, B.val⁆ = 0
    rw [← hc, lie_smul, hR1, smul_zero]
  have hno_eig3 : ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₃, ∃ c : K, X.mulVec v = c • v := by
    rintro ⟨v, hv, heig⟩
    obtain ⟨cD, hcD⟩ := heig D (LieSubalgebra.subset_lieSpan (Or.inl rfl))
    obtain ⟨cM, hcM⟩ := heig M (LieSubalgebra.subset_lieSpan (Or.inr (Or.inl rfl)))
    have h1v : v = 0 := by
      calc v = (1 : Matrix (Fin p) (Fin p) K).mulVec v := (Matrix.one_mulVec v).symm
        _ = ⁅D, M⁆.mulVec v := by rw [hDM]
        _ = D.mulVec (M.mulVec v) - M.mulVec (D.mulVec v) := by
              change (D * M - M * D).mulVec v = _
              simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
        _ = (cM * cD - cD * cM) • v := by
              rw [hcM, hcD, Matrix.mulVec_smul, Matrix.mulVec_smul, hcD, hcM, smul_smul,
                smul_smul, sub_smul]
        _ = 0 := by rw [mul_comm cM cD, sub_self, zero_smul]
    exact hv h1v
  exact ⟨hfin3, hlcs2, hno_eig3⟩

/-- **All-prime modular failure of Lie's theorem:** over every field `K` of prime characteristic `p`
(including algebraically closed fields such as `AlgebraicClosure (ZMod p)`), both a `2`-dimensional
solvable matrix Lie subalgebra (with non-nilpotent commutator) and a `3`-dimensional step-`2`
nilpotent matrix Lie subalgebra lack a common eigenvector. -/
theorem lie_theorem_fails_every_prime_char {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    (Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) = 2 ∧
      LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 2 = ⊥ ∧
      (¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularShiftMat K p, modularDiagMat K p}, ∃ c : K, X.mulVec v = c • v) ∧
      ∃ Z ∈ LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 1, Z.val ^ p ≠ 0) ∧
    (Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularDerivMat K p, modularMulMat K p, 1}) = 3 ∧
      LieModule.lowerCentralSeries K
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1})
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}) 2 = ⊥ ∧
      ¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}, ∃ c : K, X.mulVec v = c • v) :=
  ⟨modular_two_dim_counterexample hp K, modular_three_dim_counterexample hp K⟩

end Cslib.Algebra.LieAndSl2
