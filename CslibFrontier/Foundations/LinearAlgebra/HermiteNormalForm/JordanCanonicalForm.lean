/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.WeyrNullity
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.PIDModules
import CslibFrontier.Tactic.SumRing

/-!
# Jordan Canonical Form in All Characteristics

C. Jordan's (1870) canonical block form existence criterion, strict multiset uniqueness, and
algebraically closed corollary in all characteristics via the `K[X]`-module primary decomposition
(`pid_fg_module_primary_decomposition_exists`) and Weyr's second-difference multiplicity formula
(`jordan_block_count_eq_second_diff`), with strictly zero `Real` or `Complex` dependencies.

## Main results

- `exists_jordan_canonical_form_of_annihilator_splits`: if a nonzero split polynomial `F`
  annihilates `A`, then `A` is conjugate to a Jordan canonical matrix whose block powers
  `(X - C μ) ^ k` each divide `F`.
- `exists_jordan_canonical_form_iff`: `A` is conjugate (`IsConj`) to a Jordan block matrix if and
  only if `A.charpoly.Splits`.
- `jordan_canonical_form_existsUnique`: strict multiset uniqueness (`∃!`) of the Jordan block
  multiset whenever `A.charpoly.Splits`.
- `jordan_canonical_form_algClosed`: over any algebraically closed field (all characteristics),
  every square matrix admits a strictly unique Jordan block multiset.

## Implementation notes

- `PolyMod A` equips `Fin n → K` with its `K[X]`-module structure via `Polynomial.aeval A`; it is
  kept `private` as internal bridge machinery between `PIDModules` and matrix conjugacy.
- `exists_jordan_canonical_form_of_annihilator_splits` is public because it is consumed both by
  `exists_jordan_canonical_form_iff` (for `F = A.charpoly`) and by `JordanChevalley` (for
  `F = minpoly K S`).
- The cyclic block identification (`jordanBlock_cyclic_equiv`) isolates the polynomial shift
  criterion (`poly_shift_pow_dvd_iff`) and the bidiagonal action (`jordanBlockMatrix_mulVec_apply`)
  as standalone helper lemmas.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

open scoped Matrix

universe u

/-! ### `K[X]`-module `PolyMod A` and cyclic Jordan block equivalence -/

section PolyMod

variable {K : Type u} [Field K] {n : ℕ}

private structure PolyMod (A : Matrix (Fin n) (Fin n) K) where
  vec : Fin n → K

omit [Field K] in
private theorem polyMod_ext {A : Matrix (Fin n) (Fin n) K} {x y : PolyMod A}
    (h : x.vec = y.vec) : x = y := by
  cases x
  cases y
  congr

private instance instAddCommGroupPolyMod (A : Matrix (Fin n) (Fin n) K) :
    AddCommGroup (PolyMod A) where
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

private instance instModuleKPolyMod (A : Matrix (Fin n) (Fin n) K) :
    Module K (PolyMod A) where
  smul r x := ⟨r • x.vec⟩
  one_smul _ := polyMod_ext (one_smul _ _)
  mul_smul _ _ _ := polyMod_ext (mul_smul _ _ _)
  smul_zero _ := polyMod_ext (smul_zero _)
  smul_add _ _ _ := polyMod_ext (smul_add _ _ _)
  add_smul _ _ _ := polyMod_ext (add_smul _ _ _)
  zero_smul _ := polyMod_ext (zero_smul _ _)

private noncomputable instance instModulePolyMod (A : Matrix (Fin n) (Fin n) K) :
    Module (Polynomial K) (PolyMod A) where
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

private instance instIsScalarTowerPolyMod (A : Matrix (Fin n) (Fin n) K) :
    IsScalarTower K (Polynomial K) (PolyMod A) where
  smul_assoc r P x := polyMod_ext (by
    change (Polynomial.aeval A (r • P)).mulVec x.vec = r • (Polynomial.aeval A P).mulVec x.vec
    rw [map_smul, Matrix.smul_mulVec])

private theorem polyMod_finite (A : Matrix (Fin n) (Fin n) K) :
    Module.Finite (Polynomial K) (PolyMod A) := by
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
  rw [hsum, Finset.sum_eq_single j]
  · simp [Algebra.algebraMap_eq_smul_one]
  · intro i _ hij
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne (Ne.symm hij)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end PolyMod

section CyclicBlocks

variable {K : Type u} [Field K]

/-- Divisibility by `(X - C μ) ^ k` is equivalent to divisibility by `X ^ k` after shifting by
`X + C μ`. -/
private theorem poly_shift_pow_dvd_iff (μ : K) (k : ℕ) (P : Polynomial K) :
    (Polynomial.X - Polynomial.C μ) ^ k ∣ P ↔
      Polynomial.X ^ k ∣ P.comp (Polynomial.X + Polynomial.C μ) := by
  have hcomp_shift : ∀ Q : Polynomial K,
      (Q.comp (Polynomial.X + Polynomial.C μ)).comp (Polynomial.X - Polynomial.C μ) = Q := by
    intro Q
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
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

/-- Explicit coordinatewise action of an upper-bidiagonal Jordan block `J_k(μ)` on a vector. -/
private theorem jordanBlockMatrix_mulVec_apply (μ : K) {k : ℕ} (c : Fin k → K) (i : Fin k) :
    (jordanBlockMatrix μ k).mulVec c i =
      μ * c i + if h : i.val + 1 < k then c ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, jordanBlockMatrix]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  by_cases h : i.val + 1 < k
  · simp only [h, ↓reduceDIte]
    let nxt : Fin k := ⟨i.val + 1, h⟩
    rw [Finset.sum_eq_single nxt]
    · have hne : i ≠ nxt := fun heq => by
        have := congrArg Fin.val heq
        simp only [nxt] at this
        omega
      simp [hne, nxt]
    · intro j hj hjnxt
      have hji : j ≠ i := (Finset.mem_erase.mp hj).left
      have hne2 : ¬ (i.val + 1 = j.val) := fun heq => hjnxt (Fin.ext heq.symm)
      simp [hji.symm, hne2]
    · intro hnot
      have hne : nxt ≠ i := fun heq => by
        have := congrArg Fin.val heq
        simp only [nxt] at this
        omega
      exact (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
  · simp only [h, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).left
    have hne2 : ¬ (i.val + 1 = j.val) := by
      have := j.isLt
      omega
    simp [hji.symm, hne2]

private theorem jordanBlock_cyclic_equiv (μ : K) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ψ : (Fin k → K) ≃ₗ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X - Polynomial.C μ) ^ k}),
      (∀ (a : K) (c : Fin k → K),
        (Polynomial.C a : Polynomial K) • ψ c = ψ (a • c)) ∧
      (∀ c : Fin k → K,
        (Polynomial.X : Polynomial K) • ψ c = ψ ((jordanBlockMatrix μ k).mulVec c)) := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let mkI := Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C μ) ^ (k' + 1)})
  -- Map `c : Fin (k' + 1) → K` to `∑ j, c_j (X - μ)^(k' - j) mod (X - μ)^(k' + 1)`.
  let toQ : (Fin (k' + 1) → K) →ₗ[K]
      (Polynomial K ⧸ Ideal.span {(Polynomial.X - Polynomial.C μ) ^ (k' + 1)}) :=
    { toFun := fun c =>
        mkI (∑ j : Fin (k' + 1),
          Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val))
      map_add' := fun a b => by
        rw [← RingHom.map_add]
        congr 1
        sum_ring [Pi.add_apply, Polynomial.C_add]
      map_smul' := fun r c => by
        let p : Polynomial K :=
          ∑ j : Fin (k' + 1), Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)
        have hsum : (∑ j : Fin (k' + 1),
            Polynomial.C ((r • c) j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)) =
            Polynomial.C r * p := by
          sum_ring [p, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul]
        change mkI _ = r • mkI p
        rw [hsum, RingHom.map_mul]
        exact (Algebra.smul_def r (mkI p)).symm }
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
    · have hd_eq : k' - j₀.val = d := by
        simp only [j₀]
        omega
      change (Polynomial.C (f j₀) * Polynomial.X ^ (k' - j₀.val)).coeff d = _
      rw [hd_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro i _ hij
      change (Polynomial.C (f i) * Polynomial.X ^ (k' - i.val)).coeff d = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : d ≠ k' - i.val := by
        have := i.isLt
        intro h
        apply hij
        apply Fin.ext
        change i.val = k' - d
        omega
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  -- Establish bijectivity of `toQ` by translating to `X`-basis coefficients via `X + C μ`.
  have hbij : Function.Bijective toQ := by
    constructor
    · intro a b hab
      have hsub : toQ (a - b) = 0 := by
        rw [toQ.map_sub, sub_eq_zero]
        exact hab
      change mkI _ = 0 at hsub
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, poly_shift_pow_dvd_iff,
        hcomp_sum, Polynomial.X_pow_dvd_iff] at hsub
      funext j
      have hcoeff := hsub (k' - j.val) (by omega)
      rw [hsum_coeff (a - b) (k' - j.val) (by omega)] at hcoeff
      have hj : (⟨k' - (k' - j.val), by omega⟩ : Fin (k' + 1)) = j :=
        Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt))
      rw [hj, Pi.sub_apply] at hcoeff
      exact sub_eq_zero.mp hcoeff
    · intro q
      induction q using Quotient.inductionOn with
      | _ P =>
        let Q := P.comp (Polynomial.X + Polynomial.C μ)
        let c : Fin (k' + 1) → K := fun j => Q.coeff (k' - j.val)
        refine ⟨c, ?_⟩
        change mkI _ = mkI P
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, poly_shift_pow_dvd_iff,
          Polynomial.sub_comp, hcomp_sum, Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [Polynomial.coeff_sub, hsum_coeff c d hd]
        have hd_eq : k' - (k' - d) = d := by omega
        simp [c, Q, hd_eq]
  let ψ := LinearEquiv.ofBijective toQ hbij
  refine ⟨ψ, fun a c => by
    rw [ψ.map_smul]
    induction ψ c using Quotient.inductionOn with
    | _ P =>
      change mkI (Polynomial.C a * P) = a • mkI P
      rw [RingHom.map_mul]
      exact (Algebra.smul_def a (mkI P)).symm, fun c => ?_⟩
  -- Intertwine multiplication by `X` with `jordanBlockMatrix μ (k' + 1)`.
  change mkI (Polynomial.X * ∑ j : Fin (k' + 1),
      Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)) =
    mkI (∑ i : Fin (k' + 1), Polynomial.C ((jordanBlockMatrix μ (k' + 1)).mulVec c i) *
      (Polynomial.X - Polynomial.C μ) ^ (k' - i.val))
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hX_split : Polynomial.X = Polynomial.C μ + (Polynomial.X - Polynomial.C μ) :=
    (add_sub_cancel _ _).symm
  have hLHS : Polynomial.X * ∑ j : Fin (k' + 1),
        Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val) =
      (∑ j : Fin (k' + 1),
        Polynomial.C (μ * c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val)) +
      (∑ j : Fin (k' + 1),
        Polynomial.C (c j) * (Polynomial.X - Polynomial.C μ) ^ (k' - j.val + 1)) := by
    conv_lhs =>
      arg 1
      rw [hX_split]
    sum_ring [Polynomial.C_mul, pow_succ']
  have hRHS : ∑ i : Fin (k' + 1), Polynomial.C ((jordanBlockMatrix μ (k' + 1)).mulVec c i) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - i.val) =
      (∑ i : Fin (k' + 1),
        Polynomial.C (μ * c i) * (Polynomial.X - Polynomial.C μ) ^ (k' - i.val)) +
      (∑ i : Fin (k' + 1),
        (if h : i.val + 1 < k' + 1 then Polynomial.C (c ⟨i.val + 1, h⟩) else 0) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - i.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [jordanBlockMatrix_mulVec_apply μ c i, Polynomial.C_add, add_mul]
    congr 2
    by_cases h : i.val + 1 < k' + 1 <;> simp [h]
  rw [hLHS, hRHS, add_sub_add_left_eq_sub, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last k').val + 1 < k' + 1) := by
    simp only [Fin.val_last]
    omega
  simp only [Fin.val_zero, Nat.sub_zero, hlast, ↓reduceDIte, zero_mul, add_zero]
  have hcancel : (∑ i : Fin k',
        Polynomial.C (c i.succ) * (Polynomial.X - Polynomial.C μ) ^ (k' - i.succ.val + 1)) =
      ∑ i : Fin k',
        (if h : i.castSucc.val + 1 < k' + 1 then Polynomial.C (c ⟨i.castSucc.val + 1, h⟩) else 0) *
        (Polynomial.X - Polynomial.C μ) ^ (k' - i.castSucc.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.castSucc.val + 1 < k' + 1 := by
      simp only [Fin.val_castSucc]
      exact Nat.succ_lt_succ i.isLt
    have hexp : k' - i.succ.val + 1 = k' - i.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      have := i.isLt
      omega
    simp only [hi, ↓reduceDIte, hexp]
    rfl
  rw [hcancel, add_sub_cancel_right]
  exact dvd_mul_left _ _

private theorem map_fst_jordanBlocks (bs : List (K × ℕ)) :
    ((bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
      Σ r, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum = (bs.map Prod.snd).sum := by
  rw [List.map_map]
  rfl

private theorem jordan_block_list_equiv_pi (bs : List (K × ℕ)) (hbs : ∀ b ∈ bs, 1 ≤ b.snd) :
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
          (funext fun i => by simp)
          (funext fun j => by simp) }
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
    · -- Verify blockwise intertwining of `Polynomial.X •` with `matrixListBlockDiag`.
      funext i
      let blocks_tl := tl.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
        Σ r, Matrix (Fin r) (Fin r) K)
      let eB := finSumFinEquiv (m := k) (n := (blocks_tl.map Sigma.fst).sum)
      have hsum_cons : k + (blocks_tl.map Sigma.fst).sum = k + (tl.map Prod.snd).sum :=
        congrArg (k + ·) (map_fst_jordanBlocks tl)
      let w : Fin (k + (blocks_tl.map Sigma.fst).sum) → K := v ∘ Fin.cast hsum_cons
      have hw_inl : ∀ x : Fin k, w (eB (Sum.inl x)) = v (e (Sum.inl x)) := fun x =>
        congrArg v (Fin.ext (by simp [eB, e]))
      have hw_inr : ∀ x : Fin (blocks_tl.map Sigma.fst).sum,
          w (eB (Sum.inr x)) = v (e (Sum.inr (Fin.cast (map_fst_jordanBlocks tl) x))) := fun x =>
        congrArg v (Fin.ext (by simp [eB, e]))
      have hmul_inl : ∀ r : Fin k,
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
            (Fin.cast hsum_cons.symm (e (Sum.inl r))) =
            (jordanBlockMatrix μ k).mulVec (fun x => v (e (Sum.inl x))) r := by
        intro r
        have hidx : Fin.cast hsum_cons.symm (e (Sum.inl r)) = eB (Sum.inl r) :=
          Fin.ext (by simp [e, eB])
        have hstep1 := congrArg (fun x : Fin (k + (blocks_tl.map Sigma.fst).sum) =>
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w x) hidx
        have hstep2 := matrixListBlockDiag_cons_mulVec_inl (jordanBlockMatrix μ k) blocks_tl w r
        have hfun : (fun x => w (eB (Sum.inl x))) = (fun x => v (e (Sum.inl x))) :=
          funext hw_inl
        exact (hstep1.trans hstep2).trans
          (congrArg (jordanBlockMatrix μ k).mulVec hfun |> fun h => congrFun h r)
      have hmul_inr : ∀ r : Fin (tl.map Prod.snd).sum,
          (matrixListBlockDiag (⟨k, jordanBlockMatrix μ k⟩ :: blocks_tl)).mulVec w
            (Fin.cast hsum_cons.symm (e (Sum.inr r))) =
            ((matrixListBlockDiag blocks_tl).mulVec
              ((fun x => v (e (Sum.inr x))) ∘ Fin.cast (map_fst_jordanBlocks tl)) ∘
              Fin.cast (map_fst_jordanBlocks tl).symm) r := by
        intro r
        have hidx : Fin.cast hsum_cons.symm (e (Sum.inr r)) =
            eB (Sum.inr (Fin.cast (map_fst_jordanBlocks tl).symm r)) :=
          Fin.ext (by simp [e, eB])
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
        congr 1
        funext r
        exact (hmul_inl r).symm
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

/-- Every irreducible polynomial over a field `K` that splits is associated to a monic linear factor
`X - C μ`. -/
private theorem associated_X_sub_C_of_irreducible_splits {p : Polynomial K}
    (hp : Irreducible p) (hsplit : p.Splits) :
    ∃ μ : K, Associated p (Polynomial.X - Polynomial.C μ) := by
  have hdeg_le : p.natDegree ≤ 1 := hsplit.natDegree_le_one_of_irreducible hp
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hconst
      exact hp.ne_zero hconst
    have hu : IsUnit p := by
      rw [hconst]
      exact (IsUnit.mk0 _ hc0).map Polynomial.C
    exact hp.not_isUnit hu
  have hdeg1 : p.natDegree = 1 := by omega
  have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  let a : K := p.leadingCoeff
  let b : K := p.coeff 0
  have hpeq : p = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_le
    simpa only [a, b, Polynomial.leadingCoeff, hdeg1] using h1
  let μ : K := -(a⁻¹ * b)
  refine ⟨μ, ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 a⁻¹ (inv_ne_zero hlead)), ?_⟩⟩
  change p * Polynomial.C a⁻¹ = Polynomial.X - Polynomial.C μ
  rw [hpeq]
  calc (Polynomial.C a * Polynomial.X + Polynomial.C b) * Polynomial.C a⁻¹
      = (Polynomial.C a * Polynomial.C a⁻¹) * Polynomial.X +
          Polynomial.C b * Polynomial.C a⁻¹ := by
        rw [add_mul, mul_right_comm]
    _ = Polynomial.C (a * a⁻¹) * Polynomial.X + Polynomial.C (a⁻¹ * b) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm b a⁻¹]
    _ = Polynomial.X - Polynomial.C (-(a⁻¹ * b)) := by
        rw [mul_inv_cancel₀ hlead, Polynomial.C_1, one_mul, Polynomial.C_neg, sub_neg_eq_add]

end CyclicBlocks

/-! ### Jordan canonical form existence and strict uniqueness -/

section JordanCanonicalFormTheorems

variable {K : Type u} [Field K] {n : ℕ}

private theorem isConj_of_linearEquiv {A B : Matrix (Fin n) (Fin n) K}
    (Φ : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (hcomm : ∀ v : Fin n → K, A.mulVec (Φ v) = Φ (B.mulVec v)) :
    IsConj A B := by
  rw [isConj_iff_exists_units_conj]
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Φ.toLinearMap
  let Q : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Φ.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro v
    exact Φ.apply_symm_apply v
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro v
    exact Φ.symm_apply_apply v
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

/-- Any matrix annihilated by a nonzero split polynomial `F` is conjugate (`IsConj`) to a Jordan
canonical matrix whose elementary block factors `(X - C μ) ^ k` each divide `F`. -/
theorem exists_jordan_canonical_form_of_annihilator_splits
    (A : Matrix (Fin n) (Fin n) K) {F : Polynomial K} (hF0 : F ≠ 0)
    (hFann : Polynomial.aeval A F = 0) (hFsplit : F.Splits) :
    ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
      IsConj A (jordanCanonicalMatrix bs hbs.sum_eq) ∧
      ∀ b ∈ bs, (Polynomial.X - Polynomial.C b.fst) ^ b.snd ∣ F := by
  classical
  have : Module.Finite (Polynomial K) (PolyMod A) := polyMod_finite A
  rcases pid_fg_module_primary_decomposition_exists (R := Polynomial K)
      (M := PolyMod A) with ⟨β, t, pe, hpe, ⟨eM⟩⟩
  -- Step 1: `F ≠ 0` annihilates `PolyMod A`, forcing `β = 0` and `(pe i).1 ^ (pe i).2 ∣ F`.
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
      simpa using h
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
  -- Step 2: Every irreducible factor `(pe i).1 ∣ F` splits and is associated to `X - C (μ i)`.
  have hlin : ∀ i : Fin t, ∃ μ : K, Associated (pe i).fst (Polynomial.X - Polynomial.C μ) := by
    intro i
    have hp_dvd : (pe i).fst ∣ F :=
      dvd_trans (dvd_pow_self _ (Nat.pos_iff_ne_zero.mp (hpe.pos i))) (hdvd_F i)
    exact associated_X_sub_C_of_irreducible_splits (hpe.irreducible i) (hFsplit.of_dvd hF0 hp_dvd)
  choose μ hμ using hlin
  have hμ_pow : ∀ i : Fin t,
      Associated ((pe i).fst ^ (pe i).snd) ((Polynomial.X - Polynomial.C (μ i)) ^ (pe i).snd) :=
    fun i => Associated.pow_pow (hμ i)
  -- Step 3: Transport the cyclic module decomposition back to a `K`-linear intertwiner `Φ`.
  let bs : List (K × ℕ) := List.ofFn fun i : Fin t => (μ i, (pe i).snd)
  have hbs_pos : ∀ b ∈ bs, 1 ≤ b.snd := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    exact hpe.pos i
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
      simp only [bs, List.get_eq_getElem, List.getElem_ofFn]
      rfl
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
  let eK := ePoly.restrictScalars K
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
        Function.comp_apply, jordanCanonicalMatrix, Matrix.mulVec, dotProduct]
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
  refine ⟨bs, ⟨hbs_pos, hsum_eq⟩, isConj_of_linearEquiv Φ hcomm, ?_⟩
  intro b hb
  rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
  exact (hμ_pow i).dvd_iff_dvd_left.mp (hdvd_F i)

/-- C. Jordan's (1870) canonical form existence criterion in all characteristics: `A` is conjugate
to a Jordan block matrix if and only if `A.charpoly.Splits`. -/
theorem exists_jordan_canonical_form_iff (A : Matrix (Fin n) (Fin n) K) :
    (∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
        IsConj A (jordanCanonicalMatrix bs hbs.sum_eq)) ↔
      A.charpoly.Splits := by
  constructor
  · rintro ⟨bs, hbs, hconj⟩
    rcases (isConj_iff_exists_units_conj _ _).mp hconj with ⟨G, hG⟩
    have hcp : A.charpoly = (jordanCanonicalMatrix bs hbs.sum_eq).charpoly := by
      rw [← hG]
      calc A.charpoly = (G⁻¹.val * (G.val * A)).charpoly := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (G.val * A * G⁻¹.val).charpoly := Matrix.charpoly_mul_comm _ _
    rw [hcp]
    have hreidx : (jordanCanonicalMatrix bs hbs.sum_eq).charpoly =
        (matrixListBlockDiag
          (bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
            Σ r : ℕ, Matrix (Fin r) (Fin r) K))).charpoly := by
      let eCast : Fin ((bs.map fun b => (⟨b.snd, jordanBlockMatrix b.fst b.snd⟩ :
          Σ r : ℕ, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum ≃ Fin n :=
        (Fin.castOrderIso ((map_fst_jordanBlocks bs).trans hbs.sum_eq)).toEquiv
      change (Matrix.reindex eCast eCast (matrixListBlockDiag _)).charpoly = _
      exact Matrix.charpoly_reindex eCast _
    rw [hreidx, matrixListBlockDiag_charpoly]
    refine Polynomial.Splits.listProd fun f hf => ?_
    rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
    rcases List.mem_map.mp hb with ⟨pair, _, rfl⟩
    rw [jordanBlockMatrix_charpoly]
    exact (Polynomial.Splits.X_sub_C pair.fst).pow pair.snd
  · intro hsplit
    rcases exists_jordan_canonical_form_of_annihilator_splits A (Matrix.charpoly_monic A).ne_zero
        (Matrix.aeval_self_charpoly A) hsplit with ⟨bs, hbs, hsim, _⟩
    exact ⟨bs, hbs, hsim⟩

/-- C. Jordan's (1870) strict multiset uniqueness (`∃!`) in all characteristics whenever
`A.charpoly.Splits`. -/
theorem jordan_canonical_form_existsUnique (A : Matrix (Fin n) (Fin n) K)
    (hsplit : A.charpoly.Splits) :
    ∃! M : Multiset (K × ℕ), ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
      (bs : Multiset (K × ℕ)) = M ∧ IsConj A (jordanCanonicalMatrix bs hbs.sum_eq) := by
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
      have := hbs.pos (μ, 0) (Multiset.mem_coe.mp h)
      omega
    have hnot0 : (μ, 0) ∉ (bs₀ : Multiset (K × ℕ)) := fun h => by
      have := hbs₀.pos (μ, 0) (Multiset.mem_coe.mp h)
      omega
    rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot0]

/-- Over every algebraically closed field (all characteristics), every square matrix has a strictly
unique Jordan block multiset. -/
theorem jordan_canonical_form_algClosed [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K) :
    ∃! M : Multiset (K × ℕ), ∃ (bs : List (K × ℕ)) (hbs : IsJordanBlockList n bs),
      (bs : Multiset (K × ℕ)) = M ∧ IsConj A (jordanCanonicalMatrix bs hbs.sum_eq) :=
  jordan_canonical_form_existsUnique A (IsAlgClosed.splits A.charpoly)

end JordanCanonicalFormTheorems

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
