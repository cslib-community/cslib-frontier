/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Jordan Block-Diagonal Algebra and Weyr Generalized-Eigenspace Nullity

Block-diagonal Jordan matrix definitions, polynomial evaluation and characteristic-polynomial
identities on block-diagonal matrices, and E. Weyr's (1885) generalized-eigenspace dimension and
second-difference Jordan block multiplicity formulas directly on Mathlib's
`Module.End.genEigenspace`, with strictly zero `Real` or `Complex` dependencies.

## Main results

- `matrixListBlockDiag`, `jordanBlockMatrix`, `jordanCanonicalMatrix`: block-diagonal assembly of
  upper-bidiagonal Jordan blocks `J_k(μ)`.
- `IsJordanBlockList`: `Prop`-valued structure certifying positive block sizes summing to `n`.
- `jordanCanonicalMatrix_aeval`, `matrixListBlockDiag_charpoly`, `jordanBlockMatrix_charpoly`:
  blockwise polynomial evaluation and characteristic polynomial factorization.
- `weyr_genEigenspace_finrank`: E. Weyr's (1885) generalized-eigenspace dimension formula
  `finrank K (genEigenspace A.mulVecLin μ m) = ∑ b ∈ bs, if b.1 = μ then min b.2 m else 0`.
- `jordan_block_count_eq_second_diff`: E. Weyr's (1885) second-difference Jordan block
  multiplicity formula determining the multiset of Jordan blocks from generalized-eigenspace
  dimensions alone.

## Implementation notes

- Matrix similarity is expressed directly via Mathlib's `IsConj` (`isConj_iff_exists_units_conj`),
  reusing `IsConj.symm` and `IsConj.trans` instead of a parallel similarity relation.
- `IsJordanBlockList` is a `Prop`-valued structure (`pos`, `sum_eq`) to avoid positional
  conjunction projections in Jordan canonical form and Jordan–Chevalley statements.
- Block-diagonal algebra lemmas (`jordanCanonicalMatrix_aeval`, `matrixListBlockDiag_charpoly`,
  `jordanBlockMatrix_charpoly`, `matrixListBlockDiag_cons_mulVec_inl`,
  `matrixListBlockDiag_cons_mulVec_inr`) are exported for downstream use by
  `JordanCanonicalForm` and `JordanChevalley`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

open scoped Matrix

universe u

/-! ### Block-diagonal and Jordan matrix definitions -/

/-- Direct sum of square blocks indexed by `blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)`. -/
@[expose] def matrixListBlockDiag {K : Type u} [Zero K] :
    (blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) →
    Matrix (Fin (blocks.map Sigma.fst).sum) (Fin (blocks.map Sigma.fst).sum) K
  | [] => fun i => Fin.elim0 i
  | ⟨k, B⟩ :: rest =>
    fun i j =>
      if hi : i.val < k then
        if hj : j.val < k then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < k then 0
        else matrixListBlockDiag rest
          ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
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
    (Fin.cast (by simpa [List.map_map, Function.comp_def] using hn.symm))
    (Fin.cast (by simpa [List.map_map, Function.comp_def] using hn.symm))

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
structure IsJordanBlockList {K : Type u} (n : ℕ) (bs : List (K × ℕ)) : Prop where
  /-- Every Jordan block has size at least `1`. -/
  pos : ∀ b ∈ bs, 1 ≤ b.snd
  /-- The Jordan block sizes sum to `n`. -/
  sum_eq : (bs.map Prod.snd).sum = n

/-! ### Conjugacy and block-diagonal algebra -/

/-- Matrix conjugacy (`IsConj`) expressed as two-sided conjugation by a unit in `GL_n(K)`. -/
theorem isConj_iff_exists_units_conj {K : Type u} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    IsConj A B ↔ ∃ G : (Matrix (Fin n) (Fin n) K)ˣ, G.val * A * G⁻¹.val = B := by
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

private theorem finAddEquiv_blockDiag_eq {K : Type u} [Zero K] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K)) :
    matrixListBlockDiag (⟨k, B⟩ :: rest) =
      (Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  have h_lt : ∀ (x : Fin (k + (rest.map Sigma.fst).sum)) (hx : x.val < k),
      finSumFinEquiv.symm x = Sum.inl ⟨x.val, hx⟩ := fun x hx =>
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finSumFinEquiv_apply_left]))
  have h_ge : ∀ (x : Fin (k + (rest.map Sigma.fst).sum)) (hx : ¬ x.val < k),
      finSumFinEquiv.symm x =
        Sum.inr ⟨x.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.isLt⟩ := fun x hx =>
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega))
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
  · simp [hi, hj, h_lt i hi, h_lt j hj]
  · simp [hi, hj, h_lt i hi, h_ge j hj]
  · simp [hi, hj, h_ge i hi, h_lt j hj]
  · simp [hi, hj, h_ge i hi, h_ge j hj]

section BlockDiagAlgebra

variable {K : Type u} [CommRing K]

private theorem matrixListBlockDiag_cons_mulVec {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (w : Fin (k + (rest.map Sigma.fst).sum) → K) (x : Fin k ⊕ Fin (rest.map Sigma.fst).sum) :
    (matrixListBlockDiag (⟨k, B⟩ :: rest)).mulVec w (finSumFinEquiv x) =
      (Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)).mulVec (w ∘ finSumFinEquiv) x := by
  let e := finSumFinEquiv (m := k) (n := (rest.map Sigma.fst).sum)
  rw [finAddEquiv_blockDiag_eq B rest]
  change ((Matrix.fromBlocks B 0 0 (matrixListBlockDiag rest)).submatrix e.symm e.symm).mulVec w
    (e x) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp]
  simp [e]

/-- Action of `matrixListBlockDiag (⟨k, B⟩ :: rest)` on the leading `Fin k` coordinates. -/
theorem matrixListBlockDiag_cons_mulVec_inl {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (w : Fin (k + (rest.map Sigma.fst).sum) → K) (r : Fin k) :
    (matrixListBlockDiag (⟨k, B⟩ :: rest)).mulVec w (finSumFinEquiv (Sum.inl r)) =
      B.mulVec (fun x => w (finSumFinEquiv (Sum.inl x))) r := by
  refine (matrixListBlockDiag_cons_mulVec B rest w (Sum.inl r)).trans ?_
  rw [Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]

/-- Action of `matrixListBlockDiag (⟨k, B⟩ :: rest)` on the trailing `rest` coordinates. -/
theorem matrixListBlockDiag_cons_mulVec_inr {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (rest : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (w : Fin (k + (rest.map Sigma.fst).sum) → K) (r : Fin (rest.map Sigma.fst).sum) :
    (matrixListBlockDiag (⟨k, B⟩ :: rest)).mulVec w (finSumFinEquiv (Sum.inr r)) =
      (matrixListBlockDiag rest).mulVec (fun x => w (finSumFinEquiv (Sum.inr x))) r := by
  refine (matrixListBlockDiag_cons_mulVec B rest w (Sum.inr r)).trans ?_
  rw [Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]

private theorem aeval_submatrix_equiv
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (eqv : α ≃ β) (M : Matrix α α K) (P : Polynomial K) :
    Polynomial.aeval (M.submatrix eqv.symm eqv.symm) P =
      (Polynomial.aeval M P).submatrix eqv.symm eqv.symm := by
  let φ : Matrix α α K →ₐ[K] Matrix β β K := (Matrix.reindexAlgEquiv K K eqv).toAlgHom
  have hφ : ∀ X : Matrix α α K, φ X = X.submatrix eqv.symm eqv.symm := fun _ => rfl
  rw [← hφ, Polynomial.aeval_algHom_apply, hφ]

/-- Polynomial evaluation distributes over two-block diagonal matrices
`Matrix.fromBlocks M₁ 0 0 M₂`. -/
private theorem aeval_fromBlocks_diag
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M₁ : Matrix α α K) (M₂ : Matrix β β K) (Q : Polynomial K) :
    Polynomial.aeval (Matrix.fromBlocks M₁ 0 0 M₂) Q =
      Matrix.fromBlocks (Polynomial.aeval M₁ Q) 0 0 (Polynomial.aeval M₂ Q) := by
  let φ : (Matrix α α K × Matrix β β K) →ₐ[K] Matrix (α ⊕ β) (α ⊕ β) K :=
    { toFun := fun p => Matrix.fromBlocks p.fst 0 0 p.snd
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun p q => by simp [Matrix.fromBlocks_multiply]
      map_zero' := Matrix.fromBlocks_zero
      map_add' := fun p q => by simp [Matrix.fromBlocks_add]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        ext i j
        cases i <;> cases j <;> simp [Matrix.one_apply] }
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

private theorem matrixListBlockDiag_map_aeval
    (blocks : List (Σ k : ℕ, Matrix (Fin k) (Fin k) K)) (P : Polynomial K) :
    Polynomial.aeval (matrixListBlockDiag blocks) P =
      (matrixListBlockDiag (blocks.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast (by simp [List.map_map, Function.comp_def]))
        (Fin.cast (by simp [List.map_map, Function.comp_def])) := by
  induction blocks with
  | nil =>
    ext i
    exact Fin.elim0 i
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
    rw [hstep, aeval_fromBlocks_diag B (matrixListBlockDiag tl) P, ih]
    apply Matrix.ext
    intro (i : Fin (k + (tl.map Sigma.fst).sum)) (j : Fin (k + (tl.map Sigma.fst).sum))
    have hcast_eq : k + (tl.map Sigma.fst).sum =
        k + ((tl.map fun b => (⟨b.fst, Polynomial.aeval b.snd P⟩ :
          Σ r, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum := by
      rw [List.map_map]
      rfl
    change (Matrix.fromBlocks (Polynomial.aeval B P) 0 0
      ((matrixListBlockDiag (tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast (by simp [List.map_map, Function.comp_def]))
        (Fin.cast (by simp [List.map_map, Function.comp_def]))))
        (e.symm i) (e.symm j) =
      matrixListBlockDiag (⟨k, Polynomial.aeval B P⟩ ::
        tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)
        (Fin.cast hcast_eq i) (Fin.cast hcast_eq j)
    rw [hfrom_P]
    change (Matrix.fromBlocks (Polynomial.aeval B P) 0 0
      ((matrixListBlockDiag (tl.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast (by simp [List.map_map, Function.comp_def]))
        (Fin.cast (by simp [List.map_map, Function.comp_def]))))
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
          Sum.inr (Fin.cast (by simp [List.map_map, Function.comp_def]) x2) := fun x x2 hx => by
      apply finSumFinEquiv.symm_apply_eq.mpr
      have hv := congrArg Fin.val (e.symm_apply_eq.mp hx)
      exact Fin.ext (by
        simp only [Fin.val_cast, e, finSumFinEquiv_apply_right, Fin.val_natAdd] at hv ⊢
        exact hv)
    cases h1 : e.symm i with
    | inl i1 =>
      cases h2 : e.symm j with
      | inl j1 => simp [hinl i i1 h1, hinl j j1 h2]
      | inr j2 => simp [hinl i i1 h1, hinr j j2 h2]
    | inr i2 =>
      cases h2 : e.symm j with
      | inl j1 => simp [hinr i i2 h1, hinl j j1 h2]
      | inr j2 => simp [hinr i i2 h1, hinr j j2 h2]

/-- Polynomial evaluation on a Jordan canonical matrix distributes blockwise over each Jordan
block. -/
theorem jordanCanonicalMatrix_aeval {n : ℕ}
    (bs : List (K × ℕ)) (hn : (bs.map Prod.snd).sum = n) (P : Polynomial K) :
    Polynomial.aeval (jordanCanonicalMatrix bs hn) P =
      (matrixListBlockDiag
        (bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P⟩ :
          Σ r : ℕ, Matrix (Fin r) (Fin r) K))).submatrix
        (Fin.cast (by simpa [List.map_map, Function.comp_def] using hn.symm))
        (Fin.cast (by simpa [List.map_map, Function.comp_def] using hn.symm)) := by
  let blocks : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K) :=
    bs.map fun b => ⟨b.snd, jordanBlockMatrix b.fst b.snd⟩
  have hcast : (blocks.map Sigma.fst).sum = n := by
    simp only [blocks, List.map_map]
    exact hn
  let eCast : Fin (blocks.map Sigma.fst).sum ≃ Fin n := (Fin.castOrderIso hcast).toEquiv
  have h1 : Polynomial.aeval (jordanCanonicalMatrix bs hn) P =
      (Polynomial.aeval (matrixListBlockDiag blocks) P).submatrix eCast.symm eCast.symm :=
    aeval_submatrix_equiv eCast (matrixListBlockDiag blocks) P
  rw [h1, matrixListBlockDiag_map_aeval blocks P]
  have hmap : (blocks.map fun b => (⟨b.fst, Polynomial.aeval b.snd P⟩ :
      Σ r : ℕ, Matrix (Fin r) (Fin r) K)) =
      bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P⟩ :
        Σ r : ℕ, Matrix (Fin r) (Fin r) K) := by
    simp only [blocks, List.map_map]
    rfl
  have hcast_diag : ∀ {L₁ L₂ : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K)} (hL : L₁ = L₂)
      (h1 : n = (L₁.map Sigma.fst).sum) (h2 : n = (L₂.map Sigma.fst).sum),
      (matrixListBlockDiag L₁).submatrix (Fin.cast h1) (Fin.cast h1) =
        (matrixListBlockDiag L₂).submatrix (Fin.cast h2) (Fin.cast h2) := by
    rintro L _ rfl _ _
    rfl
  have h1' : n = ((blocks.map fun b => (⟨b.fst, Polynomial.aeval b.snd P⟩ :
      Σ r : ℕ, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum := by
    rw [List.map_map]
    exact hcast.symm
  have h2' : n = ((bs.map fun b => (⟨b.snd, Polynomial.aeval (jordanBlockMatrix b.fst b.snd) P⟩ :
      Σ r : ℕ, Matrix (Fin r) (Fin r) K)).map Sigma.fst).sum := by
    rw [List.map_map]
    exact hn.symm
  have hsub : ∀ hbl, ((matrixListBlockDiag
      (blocks.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
      (Fin.cast hbl) (Fin.cast hbl)).submatrix eCast.symm eCast.symm =
      (matrixListBlockDiag (blocks.map fun b => ⟨b.fst, Polynomial.aeval b.snd P⟩)).submatrix
        (Fin.cast h1') (Fin.cast h1') := fun _ => Matrix.ext fun _ _ => rfl
  exact (hsub _).trans (hcast_diag hmap h1' h2')

/-- Characteristic polynomial of a block-diagonal matrix equals the product of block characteristic
polynomials. -/
theorem matrixListBlockDiag_charpoly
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
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks B 0 0 (matrixListBlockDiag tl))).charpoly = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, ih, List.map_cons,
      List.prod_cons]

/-- Characteristic polynomial of the Jordan block `J_k(μ)` equals `(X - C μ) ^ k`. -/
theorem jordanBlockMatrix_charpoly (μ : K) (k : ℕ) :
    (jordanBlockMatrix μ k).charpoly = (Polynomial.X - Polynomial.C μ) ^ k := by
  have hut : (jordanBlockMatrix μ k).charmatrix.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    rw [Matrix.charmatrix_apply_ne _ _ _ hne]
    have h0 : jordanBlockMatrix μ k i j = 0 := by
      simp only [jordanBlockMatrix, hne, ↓reduceIte]
      have hlt : ¬ (i.val + 1 = j.val) := by
        have : j.val < i.val := hij
        omega
      simp [hlt]
    rw [h0, map_zero, neg_zero]
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hut]
  simp [jordanBlockMatrix]

end BlockDiagAlgebra

/-! ### E. Weyr's (1885) generalized-eigenspace nullity and second-difference formulas -/

section WeyrFormulas

variable {K : Type u} [Field K]

private noncomputable def weyrNullity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (m : ℕ) : ℕ :=
  Module.finrank K (LinearMap.ker (((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ m).mulVecLin))

private theorem finrank_genEigenspace_eq_weyrNullity {n : ℕ}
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

private theorem matrix_submatrix_cast_ker_finrank {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (M : Matrix (Fin m₂) (Fin m₂) K) :
    Module.finrank K (LinearMap.ker (M.submatrix (Fin.cast h) (Fin.cast h)).mulVecLin) =
      Module.finrank K (LinearMap.ker M.mulVecLin) := by
  subst h
  rfl

private theorem matrixListBlockDiag_ker_finrank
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
    let kerEquiv :
        LinearMap.ker (matrixListBlockDiag (⟨k, B⟩ :: tl)).mulVecLin ≃ₗ[K]
        (LinearMap.ker B.mulVecLin × LinearMap.ker R.mulVecLin) :=
      { toFun := fun v =>
          (⟨fun i => v.val (e (Sum.inl i)), ((hmul v.val).mp v.property).left⟩,
           ⟨fun j => v.val (e (Sum.inr j)), ((hmul v.val).mp v.property).right⟩)
        invFun := fun p =>
          ⟨fun (x : Fin (k + (tl.map Sigma.fst).sum)) => Sum.elim p.fst.val p.snd.val (e.symm x),
            (hmul _).mpr ⟨by
              have h1 : (fun i => Sum.elim p.fst.val p.snd.val (e.symm (e (Sum.inl i)))) =
                  p.fst.val := funext fun i => by simp
              rw [h1]
              exact p.fst.property,
            by
              have h2 : (fun j => Sum.elim p.fst.val p.snd.val (e.symm (e (Sum.inr j)))) =
                  p.snd.val := funext fun j => by simp
              rw [h2]
              exact p.snd.property⟩⟩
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
          (Subtype.ext (funext fun i => by simp))
          (Subtype.ext (funext fun j => by simp)) }
    rw [LinearEquiv.finrank_eq kerEquiv, Module.finrank_prod, ih, List.map_cons, List.sum_cons]

/-- Explicit entry formula for powers of the nilpotent shift `J_k(λ) - λI`. -/
private theorem nilpotent_jordanBlock_pow_apply (lam : K) (k r : ℕ) (i j : Fin k) :
    ((jordanBlockMatrix lam k - lam • (1 : Matrix (Fin k) (Fin k) K)) ^ r) i j =
      if i.val + r = j.val then 1 else 0 := by
  let N : Matrix (Fin k) (Fin k) K := jordanBlockMatrix lam k - lam • 1
  have hN_apply : ∀ a b : Fin k, N a b = if a.val + 1 = b.val then 1 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [N, jordanBlockMatrix]
    · simp [N, jordanBlockMatrix, hab]
  change (N ^ r) i j = _
  induction r generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hlt : i.val + r < k
    · let mid : Fin k := ⟨i.val + r, hlt⟩
      rw [Finset.sum_eq_single mid]
      · rw [ih i mid, hN_apply mid j]
        simp [mid, Nat.add_assoc]
      · intro t _ ht
        rw [ih i t]
        have hne : ¬ (i.val + r = t.val) := fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · have hne : ¬ (i.val + (r + 1) = j.val) := by
        have := j.isLt
        omega
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro t _
      rw [ih i t]
      have hnet : ¬ (i.val + r = t.val) := by
        have := t.isLt
        omega
      simp [hnet]

private theorem jordanBlockMatrix_sub_pow_ker_finrank [DecidableEq K] (lam μ : K) (k m : ℕ) :
    Module.finrank K
      (LinearMap.ker
        (((jordanBlockMatrix lam k - μ • (1 : Matrix (Fin k) (Fin k) K)) ^ m).mulVecLin)) =
      if lam = μ then min k m else 0 := by
  by_cases hlm : lam = μ
  · subst hlm
    simp only [↓reduceIte]
    let N : Matrix (Fin k) (Fin k) K := jordanBlockMatrix lam k - lam • 1
    have hker_iff : ∀ v : Fin k → K,
        v ∈ LinearMap.ker (N ^ m).mulVecLin ↔ ∀ j : Fin k, m ≤ j.val → v j = 0 := by
      intro v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hv j hj
        have hi : j.val - m < k := by
          have := j.isLt
          omega
        have hev := congrFun hv ⟨j.val - m, hi⟩
        simp only [Matrix.mulVec, dotProduct, N, nilpotent_jordanBlock_pow_apply,
          Pi.zero_apply] at hev
        rw [Finset.sum_eq_single j] at hev
        · have heq : j.val - m + m = j.val := Nat.sub_add_cancel hj
          simpa only [heq, ↓reduceIte, one_mul] using hev
        · intro t _ ht
          have hne : ¬ (j.val - m + m = t.val) := fun h =>
            ht (Fin.ext ((Nat.sub_add_cancel hj).symm.trans h).symm)
          simp [hne]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · intro hv
        funext i
        simp only [Matrix.mulVec, dotProduct, N, nilpotent_jordanBlock_pow_apply, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro j _
        by_cases heq : i.val + m = j.val
        · rw [hv j (by omega), mul_zero]
        · simp [heq]
    let eqv : LinearMap.ker (N ^ m).mulVecLin ≃ₗ[K] (Fin (min k m) → K) :=
      { toFun := fun v i => v.val ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left k m)⟩
        invFun := fun c =>
          ⟨fun j => if hj : j.val < min k m then c ⟨j.val, hj⟩ else 0,
            (hker_iff _).mpr fun j hj => by
              have hnot : ¬ (j.val < min k m) := by omega
              simp [hnot]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => Subtype.ext (funext fun j => by
          by_cases hj : j.val < min k m
          · simp [hj]
          · simp only [hj, ↓reduceDIte]
            have hge : m ≤ j.val := by
              have := j.isLt
              omega
            exact ((hker_iff v.val).mp v.property j hge).symm)
        right_inv := fun c => funext fun i => by simp only [i.isLt, ↓reduceDIte] }
    rw [LinearEquiv.finrank_eq eqv, Module.finrank_fin_fun]
  · simp only [hlm, ↓reduceIte]
    let M : Matrix (Fin k) (Fin k) K := jordanBlockMatrix lam k - μ • 1
    have hut : M.BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hlt : ¬ (i.val + 1 = j.val) := by
        have : j.val < i.val := hij
        omega
      simp [M, jordanBlockMatrix, hne, hlt]
    have hdet : (M ^ m).det ≠ 0 := by
      rw [Matrix.det_pow, Matrix.det_of_isUpperTriangular hut]
      have hdiag : ∀ i : Fin k, M i i = lam - μ := fun i => by
        simp [M, jordanBlockMatrix]
      simp only [hdiag, Finset.prod_const, Finset.card_fin]
      exact pow_ne_zero m (pow_ne_zero k (sub_ne_zero.mpr hlm))
    have hker : LinearMap.ker (M ^ m).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hu : IsUnit (M ^ m).det := hdet.isUnit
      have h1 : (M ^ m)⁻¹ * (M ^ m) = 1 := Matrix.nonsing_inv_mul _ hu
      have hv0 : (M ^ m).mulVec v = 0 := hv
      calc v = (1 : Matrix (Fin k) (Fin k) K).mulVec v := (Matrix.one_mulVec v).symm
        _ = ((M ^ m)⁻¹ * (M ^ m)).mulVec v := by rw [h1]
        _ = (M ^ m)⁻¹.mulVec ((M ^ m).mulVec v) := (Matrix.mulVec_mulVec v _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    rw [hker]
    exact Module.finrank_zero_of_subsingleton

private theorem weyrNullity_of_isConj {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hsim : IsConj A B) (μ : K) (m : ℕ) :
    weyrNullity A μ m = weyrNullity B μ m := by
  rcases (isConj_iff_exists_units_conj A B).mp hsim with ⟨G, rfl⟩
  have hconj : (G.val * A * G⁻¹.val - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ m =
      G.val * (A - μ • 1) ^ m * G⁻¹.val := by
    have h1 : G.val * A * G⁻¹.val - μ • (1 : Matrix (Fin n) (Fin n) K) =
        G.val * (A - μ • 1) * G⁻¹.val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Units.mul_inv]
    rw [h1]
    exact G.conj_pow (A - μ • 1) m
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
        simp only [RingHom.id_apply]
        exact Matrix.mulVec_smul G.val r v.val)
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun w => Subtype.ext (by simp) }
  exact LinearEquiv.finrank_eq e

/-- E. Weyr's (1885) generalized-eigenspace dimension formula on Mathlib's
`Module.End.genEigenspace`. -/
theorem weyr_genEigenspace_finrank [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {bs : List (K × ℕ)} (hbs : IsJordanBlockList n bs)
    (hsim : IsConj A (jordanCanonicalMatrix bs hbs.sum_eq)) (μ : K) (m : ℕ) :
    Module.finrank K (Module.End.genEigenspace A.mulVecLin μ m) =
      (bs.map (fun b => if b.fst = μ then min b.snd m else 0)).sum := by
  rw [finrank_genEigenspace_eq_weyrNullity, weyrNullity_of_isConj hsim μ m]
  unfold weyrNullity
  let P : Polynomial K := (Polynomial.X - Polynomial.C μ) ^ m
  have haeval_P : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) K),
      Polynomial.aeval M P = (M - μ • (1 : Matrix (Fin d) (Fin d) K)) ^ m := fun M => by
    simp [P, Algebra.algebraMap_eq_smul_one]
  rw [← haeval_P (jordanCanonicalMatrix bs hbs.sum_eq),
    jordanCanonicalMatrix_aeval bs hbs.sum_eq P,
    matrix_submatrix_cast_ker_finrank, matrixListBlockDiag_ker_finrank]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply]
  rw [haeval_P (jordanBlockMatrix b.fst b.snd)]
  exact jordanBlockMatrix_sub_pow_ker_finrank b.fst μ b.snd m

/-- E. Weyr's (1885) exact second-difference Jordan block multiplicity formula on Mathlib's
`Module.End.genEigenspace`. -/
theorem jordan_block_count_eq_second_diff [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {bs : List (K × ℕ)} (hbs : IsJordanBlockList n bs)
    (hsim : IsConj A (jordanCanonicalMatrix bs hbs.sum_eq)) (μ : K) {k : ℕ} (hk : 1 ≤ k) :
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
      simp [h1, hne]
  have hadd : ∀ L : List (K × ℕ),
      2 * (L.map (fun b => if b.fst = μ then min b.snd k else 0)).sum =
        (L.map (fun b => if b.fst = μ then min b.snd (k - 1) else 0)).sum +
        (L.map (fun b => if b.fst = μ then min b.snd (k + 1) else 0)).sum +
        (L : Multiset (K × ℕ)).count (μ, k) := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.count_cons, mul_add]
      rw [hterm hd, ih]
      ac_rfl
  have h := hadd bs
  omega

end WeyrFormulas

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
