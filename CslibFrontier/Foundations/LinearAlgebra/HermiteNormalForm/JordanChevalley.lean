/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.JordanCanonicalForm

/-!
# Diagonalizability Criterion and All-Characteristic Jordan–Chevalley Decomposition

Split-squarefree minimal-polynomial characterization of matrix diagonalizability and C. Chevalley's
(1951) additive polynomial Jordan–Chevalley decomposition `A = S + N` in all characteristics
(including imperfect fields of characteristic `p`), with strictly zero `Real` or `Complex`
dependencies.

## Main results

- `IsGLDiagonalizable`: `K`-diagonalizability predicate (`∃ d, IsConj S (Matrix.diagonal d)`).
- `isGLDiagonalizable_iff_splits_squarefree_minpoly`: `S` is diagonalizable over `K` if and only
  if `minpoly K S` splits and is squarefree (in arbitrary characteristic).
- `jordan_chevalley_exists_poly`: whenever `A.charpoly.Splits`, there exist commuting
  `S` (diagonalizable) and `N` (`N ^ n = 0`) with `A = S + N`, realized as constant-free
  polynomials `S = P(A)` and `N = Q(A)` (`P.coeff 0 = Q.coeff 0 = 0`) that preserve the
  centralizer of `A`.
- `jordan_chevalley_existsUnique`: strict uniqueness (`∃!`) of the commuting
  diagonalizable-plus-nilpotent decomposition whenever `A.charpoly.Splits`, complementing
  Mathlib's `Module.End.exists_isNilpotent_isSemisimple` (which requires `[PerfectField K]`).

## Implementation notes

- Simultaneous diagonalization of commuting diagonalizable matrices is factored through the
  eigenspace-fiber block-assembly `K`-algebra homomorphism `fiberBlockAssembleAlgHom`, making the
  preservation of `minpoly` divisibility on each eigenspace fiber transparent.
- Existence constructs `P` via pairwise-coprime polynomial Chinese remainder (`poly_crt_list`)
  modulo `(X - C μ) ^ n` (and modulo `X` if `0` is not an eigenvalue) so `P.coeff 0 = 0` and
  `Q := X - P` satisfies `Q.coeff 0 = 0`.
- Uniqueness reduces `S - S' = N' - N` to showing that a simultaneously diagonalizable and
  nilpotent matrix must vanish.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

open scoped Matrix

universe u

/-! ### Diagonalizability and the split-squarefree minimal polynomial criterion -/

/-- `K`-diagonalizability predicate: conjugacy (`IsConj`) to a diagonal matrix over `K`. -/
@[expose] def IsGLDiagonalizable {K : Type u} [CommRing K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ d : Fin n → K, IsConj S (Matrix.diagonal d)

section BlockDiagZero

variable {K : Type u} [Zero K]

private theorem matrixListBlockDiag_offDiag_zero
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
    · simp [ha, hc]
    · simp [ha, hc]
    · simp only [ha, hc, ↓reduceDIte]
      apply ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact hac (Fin.ext (by omega))

private theorem matrixListBlockDiag_eq_zero
    (blocks : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (hblocks : ∀ b ∈ blocks, b.snd = 0) :
    matrixListBlockDiag blocks = 0 := by
  induction blocks with
  | nil =>
    ext i
    exact Fin.elim0 i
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
    · simp [ha, hc, hB]
    · simp [ha, hc]
    · simp [ha, hc]
    · simp [ha, hc, ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))]

end BlockDiagZero

section CommRingHelpers

variable {K : Type u} [CommRing K] {n : ℕ}

private theorem aeval_diagonal (d : Fin n → K) (P : Polynomial K) :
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
      simp
    · simp [hij]

private theorem aeval_units_conj (G : (Matrix (Fin n) (Fin n) K)ˣ)
    (A : Matrix (Fin n) (Fin n) K) (P : Polynomial K) :
    Polynomial.aeval (G.val * A * G⁻¹.val) P = G.val * Polynomial.aeval A P * G⁻¹.val := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, G.conj_pow,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

private theorem jordanBlockMatrix_sub_self_pow_eq_zero (μ : K) (k : ℕ) :
    (jordanBlockMatrix μ k - μ • (1 : Matrix (Fin k) (Fin k) K)) ^ k = 0 := by
  have hch := Matrix.aeval_self_charpoly (jordanBlockMatrix μ k)
  rw [jordanBlockMatrix_charpoly] at hch
  simpa only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] using hch

end CommRingHelpers

section FieldCriterion

variable {K : Type u} [Field K]

private theorem squarefree_prod_X_sub_C (S : Finset K) :
    Squarefree (∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact squarefree_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, squarefree_mul_iff]
    refine ⟨?_, (Polynomial.irreducible_X_sub_C a).squarefree, ih⟩
    apply IsCoprime.isRelPrime
    refine IsCoprime.prod_right fun μ hμ => ?_
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun (h : a = μ) => ha (h ▸ hμ))).isUnit

/-- All-characteristic split-squarefree minimal-polynomial criterion for diagonalizability. -/
theorem isGLDiagonalizable_iff_splits_squarefree_minpoly {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) :
    IsGLDiagonalizable S ↔ (minpoly K S).Splits ∧ Squarefree (minpoly K S) := by
  classical
  constructor
  · rintro ⟨d, hconj⟩
    rcases (isConj_iff_exists_units_conj _ _).mp hconj with ⟨G, hG⟩
    let R_set : Finset K := Finset.univ.image d
    let F : Polynomial K := ∏ μ ∈ R_set, (Polynomial.X - Polynomial.C μ)
    have hF_split : F.Splits :=
      Polynomial.Splits.prod fun μ _ => Polynomial.Splits.X_sub_C μ
    have hF_ann : Polynomial.aeval S F = 0 := by
      have hconj_aeval := aeval_units_conj G S F
      rw [hG, aeval_diagonal] at hconj_aeval
      have hdiag0 : Matrix.diagonal (fun i => Polynomial.eval (d i) F) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, F, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
        · simp [hij]
      rw [hdiag0] at hconj_aeval
      exact G.mul_right_eq_zero.mp (G⁻¹.mul_left_eq_zero.mp hconj_aeval.symm)
    have hdvd : minpoly K S ∣ F := minpoly.dvd K S hF_ann
    have hFne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ => Polynomial.X_sub_C_ne_zero μ
    exact ⟨hF_split.of_dvd hFne hdvd, Squarefree.squarefree_of_dvd hdvd (squarefree_prod_X_sub_C _)⟩
  · rintro ⟨hsplit, hsq⟩
    have hmin_ne : minpoly K S ≠ 0 := (minpoly.monic (Matrix.isIntegral S)).ne_zero
    rcases exists_jordan_canonical_form_of_annihilator_splits S hmin_ne (minpoly.aeval K S)
        hsplit with ⟨bs, hbs, hsim, hdvd⟩
    -- Squarefree `minpoly K S` forces every Jordan block to have size `1`.
    have hall1 : ∀ b ∈ bs, b.snd = 1 := by
      intro b hb
      have hge1 : 1 ≤ b.snd := hbs.pos b hb
      by_contra hne1
      have hge2 : 2 ≤ b.snd := by omega
      have hsq_dvd : (Polynomial.X - Polynomial.C b.fst) * (Polynomial.X - Polynomial.C b.fst) ∣
          minpoly K S := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow _ hge2) (hdvd b hb)
      exact (Polynomial.irreducible_X_sub_C b.fst).not_isUnit (hsq _ hsq_dvd)
    -- Every size-`1` Jordan block `J_1(μ)` is diagonal `[μ]`, so `jordanCanonicalMatrix` is
    -- diagonal.
    have hdiag_eq : ∃ d : Fin n → K, jordanCanonicalMatrix bs hbs.sum_eq = Matrix.diagonal d := by
      refine ⟨fun i => jordanCanonicalMatrix bs hbs.sum_eq i i, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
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

end FieldCriterion

/-! ### Polynomial Bézout CRT and eigenspace-fiber simultaneous diagonalization -/

section FiberBlockAssembly

variable {K : Type u} [Field K]

/-- Pairwise-coprime Chinese remainder theorem over `Polynomial K`. -/
private theorem poly_crt_list :
    ∀ (pairs : List (Polynomial K × Polynomial K)),
      pairs.Pairwise (fun a b => IsCoprime a.fst b.fst) →
      ∃ P : Polynomial K, ∀ pair ∈ pairs, pair.fst ∣ (P - pair.snd) := by
  intro pairs
  induction pairs with
  | nil =>
    intro _
    exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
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
        | nil =>
          intro _
          exact isCoprime_one_right
        | cons x xs ihL =>
          intro hall
          rw [List.map_cons, List.prod_cons]
          exact (hall x List.mem_cons_self).mul_right
            (ihL fun y hy => hall y (List.mem_cons_of_mem _ hy))
      exact hgen tl hpw.left
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨hd.snd * (v * M) + P₁ * (u * hd.fst), fun pair hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · refine ⟨P₁ * u - pair.snd * u, ?_⟩
      have h1 : v * M = 1 - u * pair.fst := by linear_combination huv
      rw [h1]
      ring
    · have hpairM : pair.fst ∣ M := List.dvd_prod (List.mem_map_of_mem htl)
      rcases hpairM with ⟨q, hq⟩
      rcases hP₁ pair htl with ⟨r, hr⟩
      refine ⟨hd.snd * v * q - P₁ * v * q + r, ?_⟩
      have h1 : u * hd.fst = 1 - v * M := by linear_combination huv
      rw [h1, hq]
      linear_combination hr

section FiberBlocks

variable [DecidableEq K] {n : ℕ}

private abbrev EigenFiber (d : Fin n → K) (μ : K) := {i : Fin n // d i = μ}

/-- Restrict `T` to the eigenspace fiber `{i : Fin n // d i = μ}`. -/
private noncomputable def fiberBlockRestrict (d : Fin n → K) (T : Matrix (Fin n) (Fin n) K)
    (μ : K) : Matrix (Fin (Fintype.card (EigenFiber d μ)))
      (Fin (Fintype.card (EigenFiber d μ))) K :=
  Matrix.of fun a b =>
    T ((Fintype.equivFin (EigenFiber d μ)).symm a).val
      ((Fintype.equivFin (EigenFiber d μ)).symm b).val

/-- Assemble a global `n × n` matrix from blocks indexed by the fibers `EigenFiber d μ`
of a diagonal eigenvalue map `d : Fin n → K`. -/
private noncomputable def fiberBlockAssemble (d : Fin n → K)
    (blk : ∀ μ : K,
      Matrix (Fin (Fintype.card (EigenFiber d μ)))
        (Fin (Fintype.card (EigenFiber d μ))) K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if h : d i = d j then
      blk (d i)
        (Fintype.equivFin (EigenFiber d (d i)) ⟨i, rfl⟩)
        (Fintype.equivFin (EigenFiber d (d i)) ⟨j, h.symm⟩)
    else 0

private theorem fiberBlockAssemble_mul (d : Fin n → K)
    (A_blk B_blk : ∀ μ : K,
      Matrix (Fin (Fintype.card {i : Fin n // d i = μ}))
        (Fin (Fintype.card {i : Fin n // d i = μ})) K) :
    fiberBlockAssemble d A_blk * fiberBlockAssemble d B_blk =
      fiberBlockAssemble d (fun μ => A_blk μ * B_blk μ) := by
  ext i j
  rw [Matrix.mul_apply]
  dsimp only [fiberBlockAssemble]
  by_cases hij : d i = d j
  · conv_rhs => simp only [hij, ↓reduceDIte, Matrix.mul_apply]
    rw [← (Fintype.equivFin (EigenFiber d (d i))).sum_comp,
      ← Finset.sum_subset (Finset.filter_subset (fun k : Fin n => d k = d i) Finset.univ)]
    · refine Finset.sum_bij
        (fun k hk => (⟨k, (Finset.mem_filter.mp hk).2⟩ : EigenFiber d (d i)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩, rfl⟩)
        (fun k hk => ?_)
      have hdk : d k = d i := (Finset.mem_filter.mp hk).2
      simp only [hdk.symm, hdk.trans hij, ↓reduceDIte]
      congr 1
      have hB : ∀ (μ : K) (_ : μ = d i) (hk' : d k = μ) (hj' : d j = μ),
          B_blk μ (Fintype.equivFin _ ⟨k, hk'⟩) (Fintype.equivFin _ ⟨j, hj'⟩) =
            B_blk (d i) (Fintype.equivFin _ ⟨k, hdk⟩) (Fintype.equivFin _ ⟨j, hij.symm⟩) := by
        rintro _ rfl _ _
        rfl
      exact hB (d k) hdk rfl _
    · intro k _ hk
      have hne : d i ≠ d k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
      simp [hne]
  · simp only [hij, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : d i = d k
    · have h2 : d k ≠ d j := fun h => hij (h1.trans h)
      simp [h1, h2]
    · simp [h1]

private theorem fiberBlockAssemble_one (d : Fin n → K) :
    fiberBlockAssemble d (fun _ => (1 : Matrix _ _ K)) = 1 := by
  ext i j
  simp only [fiberBlockAssemble, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hd : d i = d j
    · simp only [hd, hij, ↓reduceDIte, ↓reduceIte]
      have hne : Fintype.equivFin {k : Fin n // d k = d i} ⟨i, rfl⟩ ≠
          Fintype.equivFin {k : Fin n // d k = d i} ⟨j, hd.symm⟩ := fun h =>
        hij (congrArg Subtype.val ((Fintype.equivFin _).injective h))
      simp [hne]
    · simp [hd, hij]

private noncomputable def fiberBlockAssembleAlgHom (d : Fin n → K) :
    (∀ μ : K,
      Matrix (Fin (Fintype.card {i : Fin n // d i = μ}))
        (Fin (Fintype.card {i : Fin n // d i = μ})) K) →ₐ[K]
    Matrix (Fin n) (Fin n) K where
  toFun := fiberBlockAssemble d
  map_one' := fiberBlockAssemble_one d
  map_mul' A_blk B_blk := (fiberBlockAssemble_mul d A_blk B_blk).symm
  map_zero' := by
    ext i j
    simp [fiberBlockAssemble]
  map_add' A_blk B_blk := by
    ext i j
    simp only [Matrix.add_apply]
    dsimp only [fiberBlockAssemble]
    split_ifs with hd
    · rfl
    · exact (add_zero 0).symm
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← fiberBlockAssemble_one d]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    dsimp only [fiberBlockAssemble]
    split_ifs with hd
    · rfl
    · exact (mul_zero r).symm

/-- A matrix commuting with `Matrix.diagonal d` is block-diagonal across the fibers
`EigenFiber d μ`. -/
private theorem fiberBlock_assemble_of_comm (d : Fin n → K) {T : Matrix (Fin n) (Fin n) K}
    (hT_comm : T * Matrix.diagonal d = Matrix.diagonal d * T) :
    T = fiberBlockAssemble d (fiberBlockRestrict d T) := by
  ext i j
  simp only [fiberBlockAssemble, fiberBlockRestrict, Matrix.of_apply]
  by_cases hd : d i = d j
  · simp [hd]
  · simp only [hd, ↓reduceDIte]
    have hij := congrFun (congrFun hT_comm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    have hfac : (d i - d j) * T i j = 0 := by linear_combination -hij
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hd)

/-- If `T` is diagonalizable and commutes with `Matrix.diagonal d`, then its restriction to each
eigenspace fiber `EigenFiber d μ` is diagonalizable. -/
private theorem fiberBlock_isGLDiagonalizable_of_comm (d : Fin n → K)
    {T : Matrix (Fin n) (Fin n) K} (hT_diag : IsGLDiagonalizable T)
    (hT_comm : T * Matrix.diagonal d = Matrix.diagonal d * T) (μ : K) :
    IsGLDiagonalizable (fiberBlockRestrict d T μ) := by
  let eF (ν : K) : EigenFiber d ν ≃ Fin (Fintype.card (EigenFiber d ν)) :=
    Fintype.equivFin (EigenFiber d ν)
  let Tblock := fiberBlockRestrict d T
  have hT_assemble : T = fiberBlockAssemble d Tblock := fiberBlock_assemble_of_comm d hT_comm
  have hTmin := (isGLDiagonalizable_iff_splits_squarefree_minpoly T).mp hT_diag
  rw [isGLDiagonalizable_iff_splits_squarefree_minpoly]
  have hann : Polynomial.aeval (Tblock μ) (minpoly K T) = 0 := by
    have haeval_T : fiberBlockAssemble d (Polynomial.aeval Tblock (minpoly K T)) = 0 := by
      have h1 := Polynomial.aeval_algHom_apply (fiberBlockAssembleAlgHom d) Tblock (minpoly K T)
      change Polynomial.aeval (fiberBlockAssemble d Tblock) (minpoly K T) =
        fiberBlockAssemble d (Polynomial.aeval Tblock (minpoly K T)) at h1
      rw [← hT_assemble, minpoly.aeval K T] at h1
      exact h1.symm
    have hpi : ∀ ν : K,
        Polynomial.aeval Tblock (minpoly K T) ν = Polynomial.aeval (Tblock ν) (minpoly K T) :=
      fun ν => (Polynomial.aeval_algHom_apply
        (Pi.evalAlgHom K (fun μ => Matrix (Fin (Fintype.card (EigenFiber d μ)))
          (Fin (Fintype.card (EigenFiber d μ))) K) ν) Tblock (minpoly K T)).symm
    ext a b
    have hab := congrFun (congrFun haeval_T ((eF μ).symm a).val) ((eF μ).symm b).val
    have ha : d ((eF μ).symm a).val = μ := ((eF μ).symm a).property
    have hb : d ((eF μ).symm b).val = μ := ((eF μ).symm b).property
    have hdd : d ((eF μ).symm a).val = d ((eF μ).symm b).val := ha.trans hb.symm
    simp only [fiberBlockAssemble, hdd, ↓reduceDIte, Matrix.zero_apply] at hab
    rw [hpi] at hab
    have hcast : ∀ (ν : K) (hν : ν = μ) (ha' : d ((eF μ).symm a).val = ν)
        (hb' : d ((eF μ).symm b).val = ν),
        Polynomial.aeval (Tblock ν) (minpoly K T)
          (eF ν ⟨((eF μ).symm a).val, ha'⟩) (eF ν ⟨((eF μ).symm b).val, hb'⟩) =
          Polynomial.aeval (Tblock μ) (minpoly K T) a b := by
      rintro _ rfl _ _
      simp
    rw [hcast _ ha rfl hdd.symm] at hab
    exact hab
  have hdvd : minpoly K (Tblock μ) ∣ minpoly K T := minpoly.dvd K (Tblock μ) hann
  have hTne : minpoly K T ≠ 0 := (minpoly.monic (Matrix.isIntegral T)).ne_zero
  exact ⟨hTmin.left.of_dvd hTne hdvd, Squarefree.squarefree_of_dvd hdvd hTmin.right⟩

end FiberBlocks

private theorem commuting_diagonalizable_sub_isGLDiagonalizable {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) K} (hS₁ : IsGLDiagonalizable S₁) (hS₂ : IsGLDiagonalizable S₂)
    (hcomm : S₁ * S₂ = S₂ * S₁) : IsGLDiagonalizable (S₁ - S₂) := by
  classical
  rcases hS₂ with ⟨d, hS₂conj⟩
  rcases (isConj_iff_exists_units_conj _ _).mp hS₂conj with ⟨G, hG⟩
  let T : Matrix (Fin n) (Fin n) K := G.val * S₁ * G⁻¹.val
  have hT_diag : IsGLDiagonalizable T := by
    rcases hS₁ with ⟨d₁, h1⟩
    exact ⟨d₁, ((isConj_iff_exists_units_conj S₁ T).mpr ⟨G, rfl⟩).symm.trans h1⟩
  have hT_comm : T * Matrix.diagonal d = Matrix.diagonal d * T := by
    rw [← hG]
    simp only [T, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹.val G.val, Units.inv_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc G⁻¹.val G.val, Units.inv_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc S₁, hcomm, Matrix.mul_assoc]
  -- Simultaneously diagonalize each eigenspace-fiber block of `T`.
  let eF (μ : K) : EigenFiber d μ ≃ Fin (Fintype.card (EigenFiber d μ)) :=
    Fintype.equivFin (EigenFiber d μ)
  let Tblock := fiberBlockRestrict d T
  have hblock_diag : ∀ μ : K, IsGLDiagonalizable (Tblock μ) :=
    fiberBlock_isGLDiagonalizable_of_comm d hT_diag hT_comm
  choose δ hδ_conj using hblock_diag
  choose Hblk hHblk using fun μ => (isConj_iff_exists_units_conj _ _).mp (hδ_conj μ)
  have hT_assemble : T = fiberBlockAssemble d Tblock := fiberBlock_assemble_of_comm d hT_comm
  have hdiag_assemble :
      Matrix.diagonal d = fiberBlockAssemble d (fun μ => μ • (1 : Matrix _ _ K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [fiberBlockAssemble]
    · simp only [Matrix.diagonal_apply_ne _ hij, fiberBlockAssemble]
      by_cases hd : d i = d j
      · simp only [hd, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        have hne : eF (d i) ⟨i, rfl⟩ ≠ eF (d i) ⟨j, hd.symm⟩ := fun h =>
          hij (congrArg Subtype.val ((eF (d i)).injective h))
        rw [Matrix.one_apply_ne hne, mul_zero]
      · simp [hd]
  let Hunit : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨fiberBlockAssemble d (fun μ => (Hblk μ).val), fiberBlockAssemble d (fun μ => (Hblk μ)⁻¹.val),
      (fiberBlockAssemble_mul d (fun μ => (Hblk μ).val) (fun μ => (Hblk μ)⁻¹.val)).trans (by
        simp only [Units.mul_inv]
        exact fiberBlockAssemble_one d),
      (fiberBlockAssemble_mul d (fun μ => (Hblk μ)⁻¹.val) (fun μ => (Hblk μ).val)).trans (by
        simp only [Units.inv_mul]
        exact fiberBlockAssemble_one d)⟩
  have hTD_diag : IsConj (T - Matrix.diagonal d)
      (Matrix.diagonal (fun i => δ (d i) (eF (d i) ⟨i, rfl⟩) - d i)) := by
    rw [isConj_iff_exists_units_conj]
    refine ⟨Hunit, ?_⟩
    have hsub_ass : T - Matrix.diagonal d = fiberBlockAssemble d (fun μ => Tblock μ - μ • 1) := by
      rw [hT_assemble, hdiag_assemble]
      ext i j
      rw [Matrix.sub_apply]
      dsimp only [fiberBlockAssemble]
      by_cases hd : d i = d j
      · simp [hd]
      · simp [hd]
    have hstep1 : fiberBlockAssemble d (fun μ => (Hblk μ).val) * (T - Matrix.diagonal d) *
        fiberBlockAssemble d (fun μ => (Hblk μ)⁻¹.val) =
        fiberBlockAssemble d (fun μ => (Hblk μ).val * (Tblock μ - μ • 1) * (Hblk μ)⁻¹.val) := by
      rw [hsub_ass]
      exact (congrArg (· * fiberBlockAssemble d (fun μ => (Hblk μ)⁻¹.val))
        (fiberBlockAssemble_mul d (fun μ => (Hblk μ).val) (fun μ => Tblock μ - μ • 1))).trans
        (fiberBlockAssemble_mul d (fun μ => (Hblk μ).val * (Tblock μ - μ • 1))
          (fun μ => (Hblk μ)⁻¹.val))
    have hconj : ∀ μ : K, (Hblk μ).val * (Tblock μ - μ • 1) * (Hblk μ)⁻¹.val =
        Matrix.diagonal (δ μ) - μ • 1 := fun μ => by
      rw [Matrix.mul_sub, Matrix.sub_mul, hHblk μ, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Units.mul_inv]
    change fiberBlockAssemble d (fun μ => (Hblk μ).val) * (T - Matrix.diagonal d) *
      fiberBlockAssemble d (fun μ => (Hblk μ)⁻¹.val) = _
    rw [hstep1]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [fiberBlockAssemble, Matrix.diagonal_apply_eq, ↓reduceDIte]
      rw [hconj (d i)]
      simp [eF]
    · simp only [fiberBlockAssemble, Matrix.diagonal_apply_ne _ hij]
      split_ifs with hd
      · have hne : eF (d i) ⟨i, rfl⟩ ≠ eF (d i) ⟨j, hd.symm⟩ := fun h =>
          hij (congrArg Subtype.val ((eF (d i)).injective h))
        rw [hconj (d i), Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
          Matrix.one_apply_ne hne, smul_zero, sub_self]
      · rfl
  have hsim_sub : IsConj (S₁ - S₂) (T - Matrix.diagonal d) := by
    rw [isConj_iff_exists_units_conj]
    refine ⟨G, ?_⟩
    rw [Matrix.mul_sub, Matrix.sub_mul, hG]
  exact ⟨fun i => δ (d i) (eF (d i) ⟨i, rfl⟩) - d i, hsim_sub.trans hTD_diag⟩

end FiberBlockAssembly

/-! ### C. Chevalley's (1951) additive polynomial Jordan–Chevalley decomposition -/

section JordanChevalleyTheorems

variable {K : Type u} [Field K] {n : ℕ}

/-- C. Chevalley's (1951) additive polynomial Jordan–Chevalley decomposition in all
characteristics (including imperfect fields of characteristic `p`) whenever `A.charpoly.Splits`:
`A = S + N` with `S` diagonalizable, `N ^ n = 0`, `Commute S N`, constant-free polynomials
`S = P(A)` and `N = Q(A)` (`P.coeff 0 = Q.coeff 0 = 0`), and centralizer preservation. -/
theorem jordan_chevalley_exists_poly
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
    refine ⟨0, 0, 0, 0,
      Matrix.ext fun i => Fin.elim0 i,
      ⟨Fin.elim0, (isConj_iff_exists_units_conj _ _).mpr ⟨1, Matrix.ext fun i => Fin.elim0 i⟩⟩,
      Matrix.ext fun i => Fin.elim0 i,
      Matrix.ext fun i => Fin.elim0 i,
      rfl, rfl,
      Matrix.ext fun i => Fin.elim0 i,
      Matrix.ext fun i => Fin.elim0 i,
      fun _ _ => ⟨Matrix.ext fun i => Fin.elim0 i, Matrix.ext fun i => Fin.elim0 i⟩⟩
  | succ n' =>
    let m := n' + 1
    -- Step 1: Conjugate `A` to Jordan canonical form and solve CRT for `P ≡ μ mod (X - μ)^m`
    -- (and `P ≡ 0 mod X` when `0` is not an eigenvalue) so `P(0) = Q(0) = 0`.
    rcases (exists_jordan_canonical_form_iff A).mpr hsplit with ⟨bs, hbs, hconj⟩
    rcases (isConj_iff_exists_units_conj _ _).mp hconj with ⟨G, hG⟩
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
      · simp only [allPairs, h0, ↓reduceIte]
        exact hpw_base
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
          simp only [allPairs, h0, ↓reduceIte]
          exact List.mem_cons_self
        have hdvd := hP _ hmem
        simpa only [sub_zero] using hdvd
    have hP0 : P.coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX_dvd_P
    have hQ0 : Q.coeff 0 = 0 := by simp [Q, hP0]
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
        · simp only [allPairs, h0, ↓reduceIte]
          exact hmem_base
        · simp only [allPairs, h0, ↓reduceIte]
          exact List.mem_cons_of_mem _ hmem_base
      exact hP _ hmem_all
    -- Step 2: Define `S := P(A)` and `N := Q(A)` and verify algebraic/centralizer identities.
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
    -- Step 3: Evaluate `P` and `Q^m` blockwise on the Jordan form to verify diagonalizability
    -- of `S` and nilpotency `N ^ m = 0`.
    have hblock_P : ∀ b ∈ bs, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P =
        b.fst • (1 : Matrix (Fin b.snd) (Fin b.snd) K) := by
      intro b hb
      have hb_le : b.snd ≤ m := by
        dsimp only [m]
        rw [← hbs.sum_eq]
        exact List.le_sum_of_mem (List.mem_map_of_mem hb)
      rcases hP_cong b hb with ⟨R, hR⟩
      have hPeq : P = Polynomial.C b.fst + (Polynomial.X - Polynomial.C b.fst) ^ m * R := by
        linear_combination hR
      rw [hPeq, map_add (Polynomial.aeval _), map_mul (Polynomial.aeval _), map_pow, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hpow0 : (jordanBlockMatrix b.fst b.snd - b.fst • 1) ^ m = 0 := by
        rw [← Nat.add_sub_cancel' hb_le, pow_add,
          jordanBlockMatrix_sub_self_pow_eq_zero b.fst b.snd, Matrix.zero_mul]
      rw [hpow0, Matrix.zero_mul, add_zero]
    have hblock_Q_pow : ∀ b ∈ bs,
        (Polynomial.aeval (jordanBlockMatrix b.fst b.snd) Q) ^ m = 0 := by
      intro b hb
      have hb_le : b.snd ≤ m := by
        dsimp only [m]
        rw [← hbs.sum_eq]
        exact List.le_sum_of_mem (List.mem_map_of_mem hb)
      simp only [Q, map_sub, Polynomial.aeval_X, hblock_P b hb]
      rw [← Nat.add_sub_cancel' hb_le, pow_add,
        jordanBlockMatrix_sub_self_pow_eq_zero b.fst b.snd, Matrix.zero_mul]
    have haeval_J : ∀ R : Polynomial K,
        G.val * Polynomial.aeval A R * G⁻¹.val =
          (matrixListBlockDiag
            (bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) R⟩ :
              Σ r : ℕ, Matrix (Fin r) (Fin r) K))).submatrix
            (Fin.cast (by simpa [List.map_map, Function.comp_def] using hbs.sum_eq.symm))
            (Fin.cast (by simpa [List.map_map, Function.comp_def] using hbs.sum_eq.symm)) :=
      fun R => by
        rw [← aeval_units_conj G A R, hG, jordanCanonicalMatrix_aeval bs hbs.sum_eq R]
    have hS_diag : IsGLDiagonalizable S := by
      refine ⟨fun i => (G.val * S * G⁻¹.val) i i, (isConj_iff_exists_units_conj _ _).mpr ⟨G, ?_⟩⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp only [Matrix.diagonal_apply_ne _ hij]
        dsimp only [S]
        rw [haeval_J P]
        refine matrixListBlockDiag_offDiag_zero _ (fun b hb a c hac => ?_) (fun h => by
          have h' := congrArg Fin.val h
          simp only [Fin.val_cast] at h'
          exact hij (Fin.ext h'))
        rcases List.mem_map.mp hb with ⟨pair, hpair, rfl⟩
        simp [hblock_P pair hpair, hac]
    have hN_pow : N ^ m = 0 := by
      have hconj_N : G.val * N ^ m * G⁻¹.val = 0 := by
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
        ext i j
        rfl
      exact G.mul_right_eq_zero.mp (G⁻¹.mul_left_eq_zero.mp hconj_N)
    exact ⟨S, N, P, Q, hA_eq, hS_diag, hN_pow, hSN_comm, hP0, hQ0, rfl, rfl, hcomm_B⟩

/-- C. Chevalley's (1951) strict uniqueness (`∃!`) for the commuting diagonalizable-plus-nilpotent
decomposition in all characteristics whenever `A.charpoly.Splits`, using Mathlib's `IsNilpotent`
and `Commute`. -/
theorem jordan_chevalley_existsUnique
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
    rcases hdiff_diag with ⟨δ, hconj⟩
    rcases (isConj_iff_exists_units_conj _ _).mp hconj with ⟨G, hG⟩
    rcases hdiff_nil with ⟨r, hr⟩
    have hdpow : (Matrix.diagonal δ) ^ r = 0 := by
      rw [← hG, G.conj_pow, hr, Matrix.mul_zero, Matrix.zero_mul]
    have hδ0 : δ = 0 := funext fun i => eq_zero_of_pow_eq_zero <| by
      have h := congrFun (congrFun hdpow i) i
      simpa only [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply,
        Matrix.zero_apply] using h
    rw [hδ0, Pi.zero_def, Matrix.diagonal_zero] at hG
    exact G.mul_right_eq_zero.mp (G⁻¹.mul_left_eq_zero.mp hG)
  have hSeq : S' = S := (sub_eq_zero.mp hdiff0).symm
  have hNeq : N' = N := by
    have hsum : S' + N' = S' + N := by rw [← hA', hA, hSeq]
    exact add_left_cancel hsum
  exact Prod.ext hSeq hNeq

end JordanChevalleyTheorems

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
