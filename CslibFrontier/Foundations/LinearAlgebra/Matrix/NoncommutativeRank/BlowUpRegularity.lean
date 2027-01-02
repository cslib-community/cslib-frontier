/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.ShrunkSubspace
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.WongSequence
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank -- shake: keep
import CslibFrontier.Foundations.RingTheory.SkewLaurentSeries
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure -- shake: keep
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff -- shake: keep
import Mathlib.LinearAlgebra.Vandermonde -- shake: keep
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Blow-up regularity, Derksen-Makam blow-up bounds, and field invariance of `ncRank`

This module proves the IQS 2017 blow-up regularity lemma (`d ∣ blowUpRank A d d`, under
`[Infinite K]` and `(d : K) ≠ 0`, and unconditionally over `[CharZero K]`), the concavity and
`d + 1 → d` step-down theorems of Derksen and Makam (2017) (the latter under `[Infinite K]` and
`(d : K) ≠ 0`), the non-algorithmic existential blow-up rank characterization (existential part of
IQS 2017 Theorem 5.11; the deterministic algorithm, `d' ≤ (n + 1)! / (s + 1)!` bound,
`(n - r)`-shrunk subspace output, and arithmetic/bit-complexity bounds are not formalized here),
the `d ≥ n - 1` blow-up rank / determinant nonvanishing witness bound for `IsFullNCRank` over
`[CharZero K]` (blow-up witness form of Theorem 1.8), field-extension invariance of `ncRank` over
`[CharZero K]`, and the explicit `(d² - 1) × (d² - 1)` blow-up lower-bound construction achieving
minimum invertible blow-up size `⌊√(n + 1)⌋` (blow-up witness form of Theorem 1.10). Matrix
semi-invariant rings, null cones, and invariant-ring polynomial degree claims are not formalized
here.

## Main definitions and results

* `Cslib.NoncommutativeRank.derksenMakamTuple`: explicit `(d + 1)`-tuple of `(d² - 1) × (d² - 1)`
  matrices realizing `F_d` ([DerksenMakam2017, §4, arXiv:1512.03393v1 pp. 10-12]).
* `blowUpRank_map_eq`: field-extension invariance of `blowUpRank` over any infinite field.
* `blowUpRank_concave_right`, `blowUpRank_concave_left`: concavity of `r(p, q) = blowUpRank A p q`
  ([DerksenMakam2017, Lemma 2.7, p. 5]).
* `dvd_blowUpRank_of_natCast_ne_zero`, `dvd_blowUpRank`: IQS blow-up regularity lemma
  `d ∣ blowUpRank A d d` ([IvanyosQiaoSubrahmanyam2017, Lemma 5.6, arXiv:1508.00690v2 p. 17] and
  [DerksenMakam2017, Proposition 2.3, p. 5], requiring `[Infinite K]` and `(d : K) ≠ 0`, or
  `[CharZero K]`).
* `blowUpRank_eq_of_blowUpRank_one_one_eq_one`, `blowUpRank_step_down`: rank-1 rigidity and
  `d + 1 → d` step-down ([DerksenMakam2017, Lemma 2.9, Proposition 2.10, pp. 6-7], the latter
  requiring `[Infinite K]` and `(d : K) ≠ 0`).
* `exists_blowUpRank_eq_ncRank_mul`, `isFullNCRank_iff_exists_blowUpRank_eq`, `ncRank_map_eq`:
  non-algorithmic existential blow-up rank characterization and field-extension invariance of
  `ncRank` over `[CharZero K]` (existential characterization only from
  [IvanyosQiaoSubrahmanyam2017, Theorem 5.11, arXiv:1508.00690v2 p. 20]; deterministic algorithm,
  `d' ≤ (n + 1)! / (s + 1)!` bound, `(n - r)`-shrunk subspace output, and
  arithmetic/bit-complexity bounds are not formalized here; [IvanyosQiaoSubrahmanyam2018,
  Lemma 5.3, arXiv:1512.03531v6 p. 16]).
* `isFullNCRank_iff_blowUpRank_eq`, `isFullNCRank_iff_exists_blowUp_det_ne_zero`,
  `exists_blowUp_det_ne_zero_of_isFullNCRank`: blow-up rank / determinant nonvanishing witness
  upper bound (`d ≥ n - 1`, `[CharZero K]`; blow-up witness form of [DerksenMakam2017,
  Theorem 1.8, p. 3]; invariant-ring degree claims are not formalized here).
* `exists_blowUp_det_ne_zero_with_first_one`, `blowUpRank_derksenMakamTuple_lt`,
  `blowUpRank_derksenMakamTuple_eq`, `exists_fullNCRank_blowUp_lower_bound`:
  [DerksenMakam2017, Lemma 4.2, p. 8] and blow-up witness lower bound (`⌊√(n + 1)⌋`; blow-up
  witness form of [DerksenMakam2017, Theorem 1.10 and §4, pp. 3, 8-12]; invariant-ring degree
  claims are not formalized here).

## References

* [H. Derksen and V. Makam, *Polynomial degree bounds for matrix
  semi-invariants*][DerksenMakam2017], Adv. Math. 310:44-63, 2017 (arXiv:1512.03393v1).
* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Found. Comput. Math. 20(2):223-290, 2020
  (arXiv:1511.03730v4).
* [G. Ivanyos, Y. Qiao, and K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix
  semi-invariants*][IvanyosQiaoSubrahmanyam2017], Comput. Complexity 26(3):717-763, 2017
  (arXiv:1508.00690v2).
* [G. Ivanyos, Y. Qiao, and K. V. Subrahmanyam, *Constructive non-commutative rank computation is
  in deterministic polynomial time*][IvanyosQiaoSubrahmanyam2018], Comput. Complexity
  27(4):561-593, 2018 (arXiv:1512.03531v6).

## Attribution

Greenfield Lean 4 formalization from the cited primary papers without copying or adapting external
Lean repository code. Builds read-only on `ShrunkSubspace.lean`, `WongSequence.lean`,
`SkewLaurentSeries.lean`, `KroneckerRank.lean` (Samuel Schlesinger), and
`CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean` (Samuel Schlesinger, Karn Seth,
Sam McGuire).
-/

public section

namespace Cslib.NoncommutativeRank

universe u

open Matrix
open scoped BigOperators Kronecker

/-! ### Multivariate nonvanishing and field-extension invariance of `blowUpRank` -/

section FieldExtension

/-- A nonzero multivariate polynomial over an integral domain does not vanish on a product of
infinite sets. -/
private theorem exists_eval_ne_zero_in_infinite {R σ : Type*} [CommRing R] [IsDomain R]
    [Finite σ] {P : MvPolynomial σ R} (hP : P ≠ 0) {S : Set R} (hS : S.Infinite) :
    ∃ x : σ → R, (∀ i, x i ∈ S) ∧ MvPolynomial.eval x P ≠ 0 := by
  have hsub : ∀ i : σ, ∃ F : Finset R, (F : Set R) ⊆ S ∧ F.card = P.degreeOf i + 1 := fun i =>
    hS.exists_subset_card_eq (P.degreeOf i + 1)
  choose F hFS hFcard using hsub
  by_contra h
  push Not at h
  exact hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P F
    (fun i => (hFcard i).symm ▸ Nat.lt_succ_self _)
    fun x hx => h x fun i => hFS i (hx i))

/-- Generic `p × q` blow-up matrix over `MvPolynomial (ι × Fin p × Fin q) K`. -/
private noncomputable def genericBlowUp {K ι α : Type*} [CommSemiring K] [Fintype ι]
    (A : ι → Matrix α α K) (p q : ℕ) :
    Matrix (Fin p × α) (Fin q × α) (MvPolynomial (ι × Fin p × Fin q) K) :=
  blowUp (fun i => (A i).map MvPolynomial.C)
    (fun i => Matrix.of fun a b => MvPolynomial.X (i, a, b))

private theorem eval₂_submatrix_det_genericBlowUp {K L ι α : Type*} [CommRing K] [CommRing L]
    [Fintype ι] (φ : K →+* L) (A : ι → Matrix α α K) {p q r : ℕ}
    (row : Fin r → Fin p × α) (col : Fin r → Fin q × α) (T : ι → Matrix (Fin p) (Fin q) L) :
    MvPolynomial.eval₂Hom φ (fun v : ι × Fin p × Fin q => T v.1 v.2.1 v.2.2)
      ((genericBlowUp A p q).submatrix row col).det =
      ((blowUp (fun i => (A i).map φ) T).submatrix row col).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  rcases h1 : row a with ⟨ra, rx⟩
  rcases h2 : col b with ⟨cb, cy⟩
  simp [RingHom.mapMatrix_apply, genericBlowUp, blowUp_apply, h1, h2]

private theorem eval_submatrix_det_genericBlowUp {K ι α : Type*} [CommRing K] [Fintype ι]
    (A : ι → Matrix α α K) {p q r : ℕ} (row : Fin r → Fin p × α) (col : Fin r → Fin q × α)
    (T : ι → Matrix (Fin p) (Fin q) K) :
    MvPolynomial.eval (fun v : ι × Fin p × Fin q => T v.1 v.2.1 v.2.2)
      ((genericBlowUp A p q).submatrix row col).det =
      ((blowUp A T).submatrix row col).det := by
  have h := eval₂_submatrix_det_genericBlowUp (RingHom.id K) A row col T
  have hid : (fun i => (A i).map (RingHom.id K)) = A := funext fun i => Matrix.ext fun _ _ => rfl
  rw [hid] at h
  exact h

private theorem le_rank_of_submatrix_det_ne_zero {K β γ : Type*} [Field K] [Finite γ] {r : ℕ}
    (M : Matrix β γ K) (row : Fin r → β) (col : Fin r → γ)
    (hdet : (M.submatrix row col).det ≠ 0) : r ≤ M.rank :=
  (show r = (M.submatrix row col).rank by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]).trans_le
    (Matrix.rank_submatrix_le_of_finite_width M row col)

/-- Mapping entries along any ring homomorphism preserves `blowUp`. -/
theorem blowUp_map {R S : Type*} [CommSemiring R] [CommSemiring S] {ι α β γ : Type*} [Fintype ι]
    (φ : R →+* S) (A : ι → Matrix α α R) (T : ι → Matrix β γ R) :
    blowUp (fun i => (A i).map φ) (fun i => (T i).map φ) = (blowUp A T).map φ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [blowUp_apply, map_sum, map_mul]

/-- Passing to a field extension cannot decrease `blowUpRank`. -/
theorem blowUpRank_le_blowUpRank_map {K L ι α : Type*} [Field K] [Field L]
    [Fintype ι] [Fintype α] (φ : K →+* L) (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank A p q ≤ blowUpRank (fun i => (A i).map φ) p q := by
  obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A p q
  rw [← hT, ← Matrix.rank_map_of_field φ (blowUp A T), ← blowUp_map]
  exact rank_blowUp_le_blowUpRank (fun i => (A i).map φ) (fun i => (T i).map φ)

/-- Over an infinite field `K`, `blowUpRank` is invariant under every field extension `φ : K →+* L`.
-/
theorem blowUpRank_map_eq {K L ι α : Type*} [Field K] [Infinite K] [Field L]
    [Fintype ι] [Fintype α] (φ : K →+* L) (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank (fun i => (A i).map φ) p q = blowUpRank A p q := by
  refine le_antisymm ?_ (blowUpRank_le_blowUpRank_map φ A p q)
  obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank (fun i => (A i).map φ) p q
  obtain ⟨row, col, _, _, hdet⟩ := (blowUp (fun i => (A i).map φ) T).exists_submatrix_det_ne_zero
  have hPne : ((genericBlowUp A p q).submatrix row col).det ≠ 0 := fun h0 => hdet <| by
    rw [← eval₂_submatrix_det_genericBlowUp φ A row col T, h0, map_zero]
  obtain ⟨x, -, hx⟩ := exists_eval_ne_zero_in_infinite hPne Set.infinite_univ
  let T₀ : ι → Matrix (Fin p) (Fin q) K := fun i => Matrix.of fun a b => x (i, a, b)
  have hdet₀ : ((blowUp A T₀).submatrix row col).det ≠ 0 :=
    (eval_submatrix_det_genericBlowUp A row col T₀) ▸ hx
  exact hT ▸ (le_rank_of_submatrix_det_ne_zero (blowUp A T₀) row col hdet₀).trans
    (rank_blowUp_le_blowUpRank A T₀)

end FieldExtension

/-! ### Symmetry, monotonicity, scaling, and Derksen-Makam Lemma 2.7 (concavity) -/

section Concavity

variable {K ι α : Type*} [Field K] [Fintype ι] [Fintype α]

/-- Transposing a matrix tuple swaps the blow-up dimensions `(p, q)`. -/
@[simp]
theorem blowUpRank_transpose (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank (fun i => (A i)ᵀ) q p = blowUpRank A p q := by
  have hle : ∀ (B : ι → Matrix α α K) (a b : ℕ),
      blowUpRank B a b ≤ blowUpRank (fun i => (B i)ᵀ) b a := fun B a b => by
    obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank B a b
    have ht : (blowUp B T)ᵀ = blowUp (fun i => (B i)ᵀ) (fun i => (T i)ᵀ) := by
      ext ⟨x, y⟩ ⟨u, v⟩
      simp [blowUp_apply]
    rw [← hT, ← Matrix.rank_transpose, ht]
    exact rank_blowUp_le_blowUpRank (fun i => (B i)ᵀ) (fun i => (T i)ᵀ)
  exact le_antisymm (by simpa using hle (fun i => (A i)ᵀ) q p) (hle A p q)

/-- The `p × 0` blow-up rank is `0`. -/
@[simp, scoped grind =]
theorem blowUpRank_zero_right (A : ι → Matrix α α K) (p : ℕ) : blowUpRank A p 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using blowUpRank_le_right A p 0)

/-- The `0 × q` blow-up rank is `0`. -/
@[simp, scoped grind =]
theorem blowUpRank_zero_left (A : ι → Matrix α α K) (q : ℕ) : blowUpRank A 0 q = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using blowUpRank_le_left A 0 q)

/-- Monotonicity of `blowUpRank` in the second argument ([DerksenMakam2017, Lemma 2.7(1)]). -/
theorem blowUpRank_mono_right (A : ι → Matrix α α K) (p : ℕ) : Monotone (blowUpRank A p) := by
  refine monotone_nat_of_le_succ fun q => ?_
  obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A p q
  let T' : ι → Matrix (Fin p) (Fin (q + 1)) K := fun i =>
    Matrix.of fun a b => if hb : b.val < q then T i a ⟨b.val, hb⟩ else 0
  have hsub : (blowUp A T').submatrix id (Prod.map Fin.castSucc id) = blowUp A T := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [T', blowUp_apply, b.isLt]
  rw [← hT, ← hsub]
  exact (Matrix.rank_submatrix_le_of_finite_width _ _ _).trans (rank_blowUp_le_blowUpRank A T')

/-- Monotonicity of `blowUpRank` in the first argument ([DerksenMakam2017, Lemma 2.7(2)]). -/
theorem blowUpRank_mono_left (A : ι → Matrix α α K) (q : ℕ) :
    Monotone (fun p => blowUpRank A p q) := fun p₁ p₂ h => by
  dsimp only
  rw [← blowUpRank_transpose A p₁ q, ← blowUpRank_transpose A p₂ q]
  exact blowUpRank_mono_right (fun i => (A i)ᵀ) q h

/-- Kronecker-scaling a blow-up multiplies rank by at least `k`:
`k * blowUpRank A p q ≤ blowUpRank A (k * p) (k * q)`. -/
theorem mul_blowUpRank_le (A : ι → Matrix α α K) (k p q : ℕ) :
    k * blowUpRank A p q ≤ blowUpRank A (k * p) (k * q) := by
  obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A p q
  let eP : Fin (k * p) ≃ Fin k × Fin p := finProdFinEquiv.symm
  let eQ : Fin (k * q) ≃ Fin k × Fin q := finProdFinEquiv.symm
  let T' : ι → Matrix (Fin (k * p)) (Fin (k * q)) K := fun i =>
    ((1 : Matrix (Fin k) (Fin k) K) ⊗ₖ T i).submatrix eP eQ
  let idxP : Fin (k * p) × α ≃ Fin k × (Fin p × α) :=
    (Equiv.prodCongr eP (Equiv.refl α)).trans (Equiv.prodAssoc _ _ _)
  let idxQ : Fin (k * q) × α ≃ Fin k × (Fin q × α) :=
    (Equiv.prodCongr eQ (Equiv.refl α)).trans (Equiv.prodAssoc _ _ _)
  have hsub : ((1 : Matrix (Fin k) (Fin k) K) ⊗ₖ blowUp A T).submatrix idxP idxQ = blowUp A T' := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [T', idxP, idxQ, blowUp_apply, Matrix.one_apply, Finset.mul_sum]
  have hrk : (blowUp A T').rank = k * blowUpRank A p q := by
    rw [← hsub, Matrix.rank_submatrix, Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin, hT]
  exact hrk ▸ rank_blowUp_le_blowUpRank A T'

/-- **Derksen-Makam Lemma 2.7(3)** ([DerksenMakam2017, arXiv:1512.03393v1 p. 5]): over an infinite
field, `q ↦ blowUpRank A p q` is discrete-concave. -/
theorem blowUpRank_concave_right [Infinite K] (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank A p q + blowUpRank A p (q + 2) ≤ 2 * blowUpRank A p (q + 1) := by
  classical
  obtain ⟨Tq, hTq⟩ := exists_rank_blowUp_eq_blowUpRank A p q
  obtain ⟨Tq2, hTq2⟩ := exists_rank_blowUp_eq_blowUpRank A p (q + 2)
  obtain ⟨r₁, c₁, _, _, hdet₁⟩ := (blowUp A Tq).exists_submatrix_det_ne_zero
  obtain ⟨r₂, c₂, _, _, hdet₂⟩ := (blowUp A Tq2).exists_submatrix_det_ne_zero
  let emb : Fin q → Fin (q + 2) := fun b => ⟨b.val, by omega⟩
  let Tpad : ι → Matrix (Fin p) (Fin (q + 2)) K := fun i =>
    Matrix.of fun a b => if hb : b.val < q then Tq i a ⟨b.val, hb⟩ else 0
  have hP₁ : ((genericBlowUp A p (q + 2)).submatrix r₁ (Prod.map emb id ∘ c₁)).det ≠ 0 :=
    fun h0 => hdet₁ <| by
      have hev := eval_submatrix_det_genericBlowUp A r₁ (Prod.map emb id ∘ c₁) Tpad
      rw [h0, map_zero] at hev
      exact (Matrix.ext fun a b => by
        rcases h1 : r₁ a with ⟨ra, rx⟩
        rcases h2 : c₁ b with ⟨cb, cy⟩
        simp only [Matrix.submatrix_apply, Function.comp_apply, Prod.map_apply, id_eq, h1, h2,
          Tpad, emb, blowUp_apply, Matrix.of_apply, cb.isLt, ↓reduceDIte, Fin.eta] :
        (blowUp A Tpad).submatrix r₁ (Prod.map emb id ∘ c₁) =
          (blowUp A Tq).submatrix r₁ c₁) ▸ hev.symm
  have hP₂ : ((genericBlowUp A p (q + 2)).submatrix r₂ c₂).det ≠ 0 := fun h0 => hdet₂ <|
    (h0 ▸ (eval_submatrix_det_genericBlowUp A r₂ c₂ Tq2).symm).trans (map_zero _)
  obtain ⟨x, -, hx⟩ := exists_eval_ne_zero_in_infinite (mul_ne_zero hP₁ hP₂) Set.infinite_univ
  have hx' := mul_ne_zero_iff.mp (map_mul (MvPolynomial.eval x) _ _ ▸ hx)
  let T : ι → Matrix (Fin p) (Fin (q + 2)) K := fun i => Matrix.of fun a b => x (i, a, b)
  let M := blowUp A T
  let colSp (f : Fin (q + 1) → Fin (q + 2)) : Submodule K (Fin p × α → K) :=
    Submodule.span K (Set.range (M.submatrix id (Prod.map f id)).col)
  let f1 : Fin (q + 1) → Fin (q + 2) := fun b => ⟨b.val, by omega⟩
  let f2 : Fin (q + 1) → Fin (q + 2) := fun b =>
    if b.val < q then ⟨b.val, by omega⟩ else ⟨q + 1, by omega⟩
  have hWle (f : Fin (q + 1) → Fin (q + 2)) :
      Module.finrank K (colSp f) ≤ blowUpRank A p (q + 1) := by
    let Tf : ι → Matrix (Fin p) (Fin (q + 1)) K := fun i => Matrix.of fun a b => T i a (f b)
    have hEq : M.submatrix id (Prod.map f id) = blowUp A Tf :=
      Matrix.ext fun ⟨a, r⟩ ⟨b, c⟩ => by simp [M, Tf, blowUp_apply]
    exact (show colSp f = Submodule.span K (Set.range (blowUp A Tf).col) by rw [← hEq]) ▸
      (blowUp A Tf).finrank_span_range_col ▸ rank_blowUp_le_blowUpRank A Tf
  have hW0_ge : blowUpRank A p q ≤ Module.finrank K ↥(colSp f1 ⊓ colSp f2) :=
    (hTq ▸ le_rank_of_submatrix_det_ne_zero (M.submatrix id (Prod.map emb id)) r₁ c₁
      ((eval_submatrix_det_genericBlowUp A r₁ (Prod.map emb id ∘ c₁) T) ▸ hx'.1)).trans
      ((M.submatrix id (Prod.map emb id)).finrank_span_range_col ▸ Submodule.finrank_mono
        (le_inf (Submodule.span_le.mpr fun _ ⟨⟨b, y⟩, h⟩ =>
            h ▸ Submodule.subset_span ⟨(⟨b.val, by omega⟩, y), rfl⟩)
          (Submodule.span_le.mpr fun _ ⟨⟨b, y⟩, h⟩ =>
            h ▸ Submodule.subset_span ⟨(⟨b.val, by omega⟩, y), funext fun ⟨a, r⟩ => by
              simp [f2, emb, b.isLt]⟩)))
  have hM_ge : blowUpRank A p (q + 2) ≤ Module.finrank K ↥(colSp f1 ⊔ colSp f2) :=
    (hTq2 ▸ le_rank_of_submatrix_det_ne_zero M r₂ c₂
      ((eval_submatrix_det_genericBlowUp A r₂ c₂ T) ▸ hx'.2)).trans
      (M.finrank_span_range_col ▸ Submodule.finrank_mono
        (Submodule.span_le.mpr fun _ ⟨⟨b, y⟩, h⟩ => h ▸ by
          by_cases hb : b.val < q + 1
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(⟨b.val, hb⟩, y), rfl⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span
              ⟨(⟨q, by omega⟩, y), funext fun ⟨a, r⟩ => by
                simp [f2, show b = ⟨q + 1, by omega⟩ from
                  Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hb) b.isLt)]⟩)))
  linarith [Submodule.finrank_sup_add_finrank_inf_eq (colSp f1) (colSp f2), hWle f1, hWle f2]

/-- **Derksen-Makam Lemma 2.7(4)** ([DerksenMakam2017, arXiv:1512.03393v1 p. 5]): over an infinite
field, `p ↦ blowUpRank A p q` is discrete-concave. -/
theorem blowUpRank_concave_left [Infinite K] (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank A p q + blowUpRank A (p + 2) q ≤ 2 * blowUpRank A (p + 1) q := by
  rw [← blowUpRank_transpose A p q, ← blowUpRank_transpose A (p + 2) q,
    ← blowUpRank_transpose A (p + 1) q]
  exact blowUpRank_concave_right (fun i => (A i)ᵀ) q p

end Concavity

/-! ### IQS 2017 Blow-up Regularity Lemma (`d ∣ blowUpRank A d d`) -/

section BlowUpRegularity

open Cslib.RingTheory.SkewLaurentSeries
open scoped LaurentSeries

/-- Core division-ring regularity step: over a field `K` possessing a primitive `d`-th root of
unity `ζ`, the `d × d` blow-up rank over `E = K⸨Y⸩⸨Z⸩` is divisible by `d`. -/
private theorem dvd_blowUpRank_over_E {K : Type u} [Field K] {ι α : Type*}
    [Fintype ι] [Fintype α] {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d)
    (A : ι → Matrix α α K) :
    let E := LaurentSeries (LaurentSeries K)
    let ιK : K →+* E := (HahnSeries.C : LaurentSeries K →+* E).comp HahnSeries.C
    d ∣ blowUpRank (fun i => (A i).map ιK) d d := by
  intro E ιK
  classical
  let A_E : ι → Matrix α α E := fun i => (A i).map ιK
  let hζ0 : ζ ≠ 0 := hζ.ne_zero hd.ne'
  let hσ := scaleAut_pow_eq_one hζ0 hζ.pow_eq_one
  let D := Cslib.RingTheory.SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ0)
  let b : Fin d × Fin d → D := fun rs => C (HahnSeries.single (rs.1 : ℤ) 1) * U ^ (rs.2 : ℕ)
  let B := cyclicMatRepBasis hd hζ
  obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A_E d d
  obtain ⟨row, col, _, _, hdet⟩ := (blowUp A_E T).exists_submatrix_det_ne_zero
  let M_Q : Matrix (Fin d × α) (Fin d × α) (MvPolynomial (ι × Fin d × Fin d) E) :=
    blowUp (fun i => (A_E i).map MvPolynomial.C) fun i =>
      ∑ rs, (MvPolynomial.X (i, rs) : MvPolynomial _ E) • (B rs).map MvPolynomial.C
  have hev_det (c : ι × Fin d × Fin d → E) :
      MvPolynomial.eval c (M_Q.submatrix row col).det =
        ((blowUp A_E fun i => ∑ rs : Fin d × Fin d, c (i, rs) • B rs).submatrix row col).det := by
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => by
      rcases h1 : row (σ a) with ⟨ra, rx⟩
      rcases h2 : col a with ⟨ca, cy⟩
      simp [M_Q, blowUp_apply, Matrix.sum_apply, map_sum, map_mul, h1, h2])
  have hQne : (M_Q.submatrix row col).det ≠ 0 := fun h0 => hdet <| by
    have hev := hev_det fun ⟨i, rs⟩ => B.repr (T i) rs
    rw [h0, map_zero, show (fun i => ∑ rs, B.repr (T i) rs • B rs) = T from
      funext fun i => B.sum_repr (T i)] at hev
    exact hev.symm
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := exists_eval_ne_zero_in_infinite hQne
    (Set.infinite_coe_iff.mp (infinite_centralSubfieldE d hd))
  let X_D : ι → D := fun i => ∑ rs : Fin d × Fin d, embedE hd hσ (c₀ (i, rs)) * b rs
  have hrep_X (i : ι) : cyclicMatRep hd hσ (X_D i) = ∑ rs : Fin d × Fin d, c₀ (i, rs) • B rs :=
    (map_sum _ _ _).trans <| Finset.sum_congr rfl fun rs _ => Matrix.ext fun a b' => by
      rw [map_mul, cyclicMatRep_embedE_mem_centralSubfieldE hd hζ0 hζ.pow_eq_one (hc₀_mem (i, rs)),
        Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      exact congrArg (c₀ (i, rs) * ·)
        (congrFun (congrFun (cyclicMatRepBasis_apply hd hζ rs.1 rs.2).symm a) b')
  let eα : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let M_D : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) D := Matrix.of fun x y =>
    ∑ i : ι, embedE hd hσ (ιK (A i (eα x) (eα y))) * X_D i
  let idx : Fin d × α ≃ Fin (Fintype.card α) × Fin d :=
    (Equiv.prodCongr (Equiv.refl (Fin d)) eα.symm).trans (Equiv.prodComm _ _)
  have hblk : (blockMat hd hσ M_D).submatrix idx idx =
      blowUp A_E fun i => cyclicMatRep hd hσ (X_D i) := Matrix.ext fun ⟨a, x⟩ ⟨b', y⟩ => by
    simp only [Matrix.submatrix_apply, idx, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, blockMat_apply,
      M_D, Matrix.of_apply, Equiv.apply_symm_apply, map_sum, map_mul, blowUp_apply,
      Matrix.sum_apply, ιK, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [cyclicMatRep_embedE_mem_centralSubfieldE hd hζ0 hζ.pow_eq_one
        (C_C_mem_centralSubfieldE hd (A i x y)), Matrix.scalar_apply, Matrix.diagonal_mul, mul_comm]
      rfl
  have hrk_eq : (blockMat hd hσ M_D).rank = blowUpRank A_E d d := by
    rw [← Matrix.rank_submatrix (blockMat hd hσ M_D) idx idx, hblk]
    exact le_antisymm (rank_blowUp_le_blowUpRank A_E _)
      (hT ▸ le_rank_of_submatrix_det_ne_zero _ row col (by
        simpa [hrep_X] using (hev_det c₀).symm ▸ hc₀_ne))
  exact hrk_eq ▸ dvd_rank_blockMat hd hσ M_D

/-- **IQS Blow-up Regularity Lemma** ([IvanyosQiaoSubrahmanyam2017, Lemma 5.6, arXiv:1508.00690v2
p. 17] and [DerksenMakam2017, Proposition 2.3, arXiv:1512.03393v1 p. 5]): over any infinite field
`K` with `(d : K) ≠ 0`, `d` divides `blowUpRank A d d`. -/
theorem dvd_blowUpRank_of_natCast_ne_zero {K : Type u} [Field K] [Infinite K] {ι α : Type*}
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K) {d : ℕ} (hd : (d : K) ≠ 0) :
    d ∣ blowUpRank A d d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hd (by simp [h0])
  let _ : NeZero (d : K) := ⟨hd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) d
  let E := LaurentSeries (LaurentSeries (AlgebraicClosure K))
  let ιKbar : AlgebraicClosure K →+* E :=
    (HahnSeries.C : LaurentSeries (AlgebraicClosure K) →+* E).comp HahnSeries.C
  let φ : K →+* E := ιKbar.comp (algebraMap K (AlgebraicClosure K))
  have hmap : (fun i => ((A i).map (algebraMap K (AlgebraicClosure K))).map ιKbar) =
      fun i => (A i).map φ := funext fun i => Matrix.ext fun _ _ => rfl
  rw [← blowUpRank_map_eq φ A d d, ← hmap]
  exact dvd_blowUpRank_over_E hd_pos hζ (fun i => (A i).map (algebraMap K (AlgebraicClosure K)))

/-- **IQS Blow-up Regularity Lemma in characteristic zero**: over any characteristic-zero field,
`d ∣ blowUpRank A d d` for every `d : ℕ`. -/
theorem dvd_blowUpRank {K : Type u} [Field K] [CharZero K] {ι α : Type*}
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (d : ℕ) :
    d ∣ blowUpRank A d d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact dvd_blowUpRank_of_natCast_ne_zero A (Nat.cast_ne_zero.mpr hd.ne')

end BlowUpRegularity

/-! ### Derksen-Makam Lemma 2.9, Proposition 2.10, Theorem 1.8, and `ncRank` field invariance -/

section DerksenMakamUpper

/-- Discrete concavity secant inequality and equality rigidity for monotone concave `f : ℕ → ℕ`
with `f 0 = 0`: `a ≤ b → a * f b ≤ b * f a`, and if `1 ≤ b` and `b * (f (b + 1) - f b) = f b`
then `f 1 = f (b + 1) - f b`. -/
private theorem discrete_concave_secant_and_rigid {f : ℕ → ℕ} (h0 : f 0 = 0) (hmono : Monotone f)
    (hconc : ∀ k, f k + f (k + 2) ≤ 2 * f (k + 1)) :
    (∀ a b, a ≤ b → a * f b ≤ b * f a) ∧
    (∀ b, 1 ≤ b → b * (f (b + 1) - f b) = f b → f 1 = f (b + 1) - f b) := by
  let Δ : ℕ → ℕ := fun k => f (k + 1) - f k
  have hΔ_anti : Antitone Δ := antitone_nat_of_succ_le fun k => by
    have : f k ≤ f (k + 1) := hmono (Nat.le_succ k)
    have : f (k + 1) ≤ f (k + 2) := hmono (Nat.le_succ (k + 1))
    have := hconc k
    change f (k + 2) - f (k + 1) ≤ f (k + 1) - f k
    omega
  have hsum (m : ℕ) : f m = ∑ i ∈ Finset.range m, Δ i := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have : f m ≤ f (m + 1) := hmono (Nat.le_succ m)
      change f (m + 1) = f m + (f (m + 1) - f m)
      omega
  refine ⟨fun a b hab => ?_, fun b hb heq => ?_⟩
  · rw [hsum a, hsum b, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab, Finset.sum_union
      (Finset.disjoint_left.mpr fun _ h1 h2 =>
        Nat.not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_Ico.mp h1).2), Nat.mul_add]
    have hcross : a * ∑ j ∈ Finset.Ico a b, Δ j ≤ (b - a) * ∑ i ∈ Finset.Ico 0 a, Δ i :=
      calc a * ∑ j ∈ Finset.Ico a b, Δ j
          = ∑ _i ∈ Finset.Ico 0 a, ∑ j ∈ Finset.Ico a b, Δ j := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico 0 a, ∑ _j ∈ Finset.Ico a b, Δ i :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
              hΔ_anti (le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) (Finset.mem_Ico.mp hj).1)
        _ = (b - a) * ∑ i ∈ Finset.Ico 0 a, Δ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hmul : b * ∑ i ∈ Finset.Ico 0 a, Δ i =
        a * ∑ i ∈ Finset.Ico 0 a, Δ i + (b - a) * ∑ i ∈ Finset.Ico 0 a, Δ i := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hab]
    omega
  · have hsum_eq : ∑ _i ∈ Finset.range b, Δ b = ∑ i ∈ Finset.range b, Δ i := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← hsum b]
      exact heq
    have hall := (Finset.sum_eq_sum_iff_of_le fun i hi =>
      hΔ_anti (Nat.le_of_lt (Finset.mem_range.mp hi))).mp hsum_eq 0 (Finset.mem_range.mpr hb)
    rw [show f 1 = Δ 0 by simp [Δ, h0], ← hall]

private theorem rank_one_eq_vecMulVec {K α : Type*} [Field K] [Finite α]
    {M : Matrix α α K} (hMr : M.rank = 1) :
    ∃ u v : α → K, u ≠ 0 ∧ v ≠ 0 ∧ M = Matrix.vecMulVec u v := by
  have := Fintype.ofFinite α
  obtain ⟨C, D, hCD⟩ := M.exists_eq_mul_rank
  let u : α → K := fun x => C x ⟨0, by omega⟩
  let v : α → K := fun y => D ⟨0, by omega⟩ y
  have hM : M = Matrix.vecMulVec u v := Matrix.ext fun x y => by
    rw [hCD, Matrix.mul_apply, show (Finset.univ : Finset (Fin M.rank)) = {⟨0, by omega⟩} from
      Finset.ext fun k => by simpa [Fin.ext_iff] using (by omega : k.val = 0)]
    simp [u, v, Matrix.vecMulVec_apply]
  have hne : M ≠ 0 := fun h0 => Nat.zero_ne_one (hMr ▸ h0 ▸ Matrix.rank_zero.symm)
  exact ⟨u, v, fun hu => hne (Matrix.ext fun _ _ => by simp [hM, hu]),
    fun hv => hne (Matrix.ext fun _ _ => by simp [hM, hv]), hM⟩

private theorem exists_cross_ne_zero {K α : Type*} [Field K] {u w : α → K}
    (hu : u ≠ 0) (hw : ¬ ∃ a : K, a • u = w) :
    ∃ a b : α, u a * w b - u b * w a ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have ha' : u a ≠ 0 := ha
  by_contra h
  push Not at h
  refine hw ⟨w a * (u a)⁻¹, funext fun b => ?_⟩
  have hb := sub_eq_zero.mp (h a b)
  calc w a * (u a)⁻¹ * u b = (u b * w a) * (u a)⁻¹ := by ring
    _ = (u a * w b) * (u a)⁻¹ := by rw [hb]
    _ = w b := by field_simp [ha']

/-- Rank-1 matrix spaces decompose into either a common column line or a common row line
(classic Atkinson-Lloyd / Dieudonné dichotomy, yielding `ncRank A = 1`). -/
theorem ncRank_eq_one_of_maxRank_eq_one {K ι α : Type*} [Field K] [Fintype ι] [Fintype α]
    (A : ι → Matrix α α K) (h1 : maxRank A = 1) : ncRank A = 1 := by
  classical
  refine le_antisymm ?_ (h1 ▸ maxRank_le_ncRank A)
  obtain ⟨c0, hc0⟩ := exists_rank_sum_smul_eq_maxRank A
  obtain ⟨u₀, v₀, hu₀, hv₀, hM₀⟩ := rank_one_eq_vecMulVec (h1 ▸ hc0)
  have hline (B : ι → Matrix α α K) (w₀ : α → K) (hw₀ : w₀ ≠ 0)
      (h : ∀ i, ∃ v, B i = Matrix.vecMulVec w₀ v) : ncRank B ≤ 1 :=
    (ncRank_le_iff_hasShrunkSubspace B 1).mpr <| (hasShrunkSubspace_iff B _).mpr ⟨⊤, by
      rw [isShrunkSubspace_iff, finrank_top, Module.finrank_fintype_fun_eq_card]
      have himg : imageSubspace B ⊤ ≤ Submodule.span K ({w₀} : Set (α → K)) :=
        (imageSubspace_le_iff B ⊤ _).mpr fun i _ ⟨x, _, hx⟩ =>
          let ⟨v, hv⟩ := h i
          Submodule.mem_span_singleton.mpr ⟨v ⬝ᵥ x, hx ▸ funext fun a => by
            simp [hv, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
              mul_left_comm]⟩
      have := (Submodule.finrank_mono himg).trans_eq (finrank_span_singleton hw₀)
      have := Matrix.rank_le_card_height (∑ i, c0 i • A i)
      omega⟩
  have hrk1 (i : ι) (hne : A i ≠ 0) : (A i).rank = 1 := le_antisymm
    (h1 ▸ by simpa using rank_sum_smul_le_maxRank A (Pi.single i 1))
    (Nat.pos_of_ne_zero fun h0 => hne (Matrix.rank_eq_zero_iff.mp h0))
  have hpair {u₁ v₁ u₂ v₂ : α → K} {c₁ c₂ : ι → K} (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0)
      (hc₁ : ∑ j, c₁ j • A j = Matrix.vecMulVec u₁ v₁)
      (hc₂ : ∑ j, c₂ j • A j = Matrix.vecMulVec u₂ v₂) :
      (∃ a : K, a • u₁ = u₂) ∨ (∃ b : K, b • v₁ = v₂) :=
    or_iff_not_imp_left.mpr fun hu₂ => by_contra fun hv₂ => by
      obtain ⟨a₁, a₂, ha⟩ := exists_cross_ne_zero hu₁ hu₂
      obtain ⟨b₁, b₂, hb⟩ := exists_cross_ne_zero hv₁ hv₂
      have hdet : ((Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).submatrix
          ![a₁, a₂] ![b₁, b₂]).det =
          (u₁ a₁ * u₂ a₂ - u₁ a₂ * u₂ a₁) * (v₁ b₁ * v₂ b₂ - v₁ b₂ * v₂ b₁) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hle : (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).rank ≤ 1 := h1 ▸
        (show ∑ j, (c₁ + c₂) j • A j = Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂ by
          simp [add_smul, Finset.sum_add_distrib, hc₁, hc₂]) ▸ rank_sum_smul_le_maxRank A (c₁ + c₂)
      linarith [le_rank_of_submatrix_det_ne_zero _ ![a₁, a₂] ![b₁, b₂] (hdet ▸ mul_ne_zero ha hb)]
  have hsingle (j : ι) : ∑ k, (Pi.single j (1 : K) : ι → K) k • A k = A j := by simp
  by_cases hcol : ∀ i, ∃ v, A i = Matrix.vecMulVec u₀ v
  · exact hline A u₀ hu₀ hcol
  · obtain ⟨i₁, hi₁⟩ := not_forall.mp hcol
    obtain ⟨u₁, v₁, hu₁, hv₁, hA₁⟩ := rank_one_eq_vecMulVec
      (hrk1 i₁ fun h0 => hi₁ ⟨0, Matrix.ext fun _ _ => by simp [h0, Matrix.vecMulVec_apply]⟩)
    have hu₁_nmem : ¬ ∃ a : K, a • u₀ = u₁ := fun ⟨a, ha⟩ => hi₁ ⟨a • v₁, Matrix.ext fun r c => by
      simp [hA₁, ← ha, Matrix.vecMulVec_apply, mul_assoc, mul_left_comm]⟩
    obtain ⟨b, hb⟩ := (hpair hu₀ hv₀ hM₀ ((hsingle i₁).trans hA₁)).resolve_left hu₁_nmem
    rw [← ncRank_transpose]
    refine hline (fun i => (A i)ᵀ) v₀ hv₀ fun i => ?_
    by_cases hAi0 : A i = 0
    · exact ⟨0, Matrix.ext fun _ _ => by simp [hAi0, Matrix.vecMulVec_apply]⟩
    · obtain ⟨u, v, hu, hv, hAi⟩ := rank_one_eq_vecMulVec (hrk1 i hAi0)
      obtain ⟨c, hc⟩ : ∃ c : K, c • v₀ = v := (hpair hu₀ hv₀ hM₀ ((hsingle i).trans hAi)).elim
        (fun ⟨a, ha⟩ =>
          let ⟨t, ht⟩ := (hpair hu₁ hv₁ ((hsingle i₁).trans hA₁)
            ((hsingle i).trans hAi)).resolve_left fun ⟨t, ht⟩ => hu₁_nmem ⟨t⁻¹ * a, by
              rw [mul_smul, ha, ← ht, inv_smul_smul₀ fun h0 => hu (by rw [← ht, h0, zero_smul])]⟩
          ⟨t * b, by rw [mul_smul, hb, ht]⟩) id
      exact ⟨c • u, Matrix.ext fun r c' => by
        simp [hAi, ← hc, Matrix.vecMulVec_apply, mul_comm, mul_left_comm]⟩

/-- **Derksen-Makam Lemma 2.9** ([DerksenMakam2017, arXiv:1512.03393v1 p. 6]):
if `blowUpRank A 1 1 = 1`, then `blowUpRank A d d = d` for every `d : ℕ`. -/
theorem blowUpRank_eq_of_blowUpRank_one_one_eq_one {K ι α : Type*} [Field K]
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (h1 : blowUpRank A 1 1 = 1) (d : ℕ) :
    blowUpRank A d d = d := by
  have hnc : ncRank A = 1 := ncRank_eq_one_of_maxRank_eq_one A (blowUpRank_one_one A ▸ h1)
  refine le_antisymm ?_ ?_
  · simpa [hnc] using blowUpRank_le_ncRank_mul A d
  · simpa [h1] using mul_blowUpRank_le A d 1 1

/-- **Derksen-Makam Proposition 2.10** ([DerksenMakam2017, arXiv:1512.03393v1 pp. 6-7]):
over an infinite field `K` with `(d : K) ≠ 0`, if `|α| ≤ d + 1` and
`blowUpRank A (d + 1) (d + 1) = |α| * (d + 1)`, then `blowUpRank A d d = |α| * d`. -/
theorem blowUpRank_step_down {K : Type u} [Field K] [Infinite K] {ι α : Type*}
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K) {d : ℕ} (hd : (d : K) ≠ 0)
    (hdn : Fintype.card α ≤ d + 1)
    (hfull : blowUpRank A (d + 1) (d + 1) = Fintype.card α * (d + 1)) :
    blowUpRank A d d = Fintype.card α * d := by
  set n := Fintype.card α
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hd (by simp [h0])
  have hright (p : ℕ) := discrete_concave_secant_and_rigid (blowUpRank_zero_right A p)
    (blowUpRank_mono_right A p) (fun k => blowUpRank_concave_right A p k)
  have hleft (q : ℕ) := discrete_concave_secant_and_rigid (blowUpRank_zero_left A q)
    (blowUpRank_mono_left A q) (fun k => blowUpRank_concave_left A k q)
  have hr_d_d1 : blowUpRank A d (d + 1) = n * d := by
    refine le_antisymm (by simpa [Nat.mul_comm] using blowUpRank_le_left A d (d + 1)) ?_
    have hsec := (hleft (d + 1)).1 d (d + 1) (Nat.le_succ d)
    rw [hfull] at hsec
    exact Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.succ_pos d)
  have hr_d1_1 : blowUpRank A (d + 1) 1 = n := by
    refine le_antisymm (by simpa using blowUpRank_le_right A (d + 1) 1) ?_
    have hsec := (hright (d + 1)).1 1 (d + 1) (Nat.succ_le_succ (Nat.zero_le d))
    rw [hfull] at hsec
    exact Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.succ_pos d)
  have hsec_dd : d * (n * d) ≤ (d + 1) * blowUpRank A d d := by
    simpa [hr_d_d1] using (hright d).1 d (d + 1) (Nat.le_succ d)
  obtain ⟨k, hk⟩ := dvd_blowUpRank_of_natCast_ne_zero A hd
  have hk_le : k ≤ n := Nat.le_of_mul_le_mul_left (by
    simpa [hk] using blowUpRank_le_left A d d) hd_pos
  by_contra hne
  have hk_lt : k < n := lt_of_le_of_ne hk_le fun heq => hne (by rw [hk, heq, Nat.mul_comm])
  have hkd : d * n ≤ (d + 1) * k := by
    rw [hk] at hsec_dd
    exact Nat.le_of_mul_le_mul_left (by nlinarith) hd_pos
  have hdn_eq : d + 1 = n := by nlinarith
  have hk_eq : k = d := by nlinarith
  have hdd : blowUpRank A d d = d * d := by rw [hk, hk_eq]
  have hd_sub : (d + 1) * d - d * d = d := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hd_1 : blowUpRank A d 1 = d := by
    have hstep := (hright d).2 d hd_pos (by rw [hr_d_d1, hdd, ← hdn_eq, hd_sub])
    rwa [hr_d_d1, hdd, ← hdn_eq, hd_sub] at hstep
  have h11 : blowUpRank A 1 1 = 1 := by
    have hstep := (hleft 1).2 d hd_pos
      (by rw [hr_d1_1, hd_1, ← hdn_eq, Nat.add_sub_cancel_left, mul_one])
    rwa [hr_d1_1, hd_1, ← hdn_eq, Nat.add_sub_cancel_left] at hstep
  have hcontra := blowUpRank_eq_of_blowUpRank_one_one_eq_one A h11 (d + 1)
  rw [hfull] at hcontra
  nlinarith

/-- **Non-algorithmic existential blow-up rank characterization of `ncRank`** over characteristic
zero (existential characterization only from [IvanyosQiaoSubrahmanyam2017, Theorem 5.11,
arXiv:1508.00690v2 p. 20]): there exists `d > 0` whose `d × d` blow-up attains rank
`ncRank A * d`. The deterministic algorithm, the explicit `d' ≤ (n + 1)! / (s + 1)!` bound, the
`(n - r)`-shrunk subspace output when `r < n`, and the arithmetic/bit-complexity bounds of
Theorem 5.11 are not formalized here. -/
theorem exists_blowUpRank_eq_ncRank_mul {K : Type u} [Field K] [CharZero K] {ι α : Type*}
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K) :
    ∃ d : ℕ, 0 < d ∧ blowUpRank A d d = ncRank A * d := by
  have hstep : ∀ r ≤ ncRank A, ∃ d : ℕ, 0 < d ∧ r * d ≤ blowUpRank A d d := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨1, one_pos, Nat.zero_le _⟩
    | succ r ih =>
      intro hr
      obtain ⟨d, hd, hge⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨q, hq⟩ := dvd_blowUpRank A d
      by_cases hqr : r + 1 ≤ q
      · refine ⟨d, hd, ?_⟩
        rw [hq, Nat.mul_comm d q]
        exact Nat.mul_le_mul_right d hqr
      · have hq_eq : q = r := by
          rw [hq, Nat.mul_comm r d] at hge
          have : r ≤ q := Nat.le_of_mul_le_mul_left hge hd
          omega
        obtain ⟨T₀, hT₀⟩ := exists_rank_blowUp_eq_blowUpRank A d d
        have hT₀_rk : (blowUp A T₀).rank = r * d := by rw [hT₀, hq, hq_eq, Nat.mul_comm]
        have hnot : ¬ wongSeqLimit (blowUpBasis A d) (blowUp A T₀) ≤
            LinearMap.range (blowUp A T₀).mulVecLin := fun hle => by
          have hsh := (wongSeqLimit_le_range_iff (blowUp_mem_span_blowUpBasis A T₀)).mp hle
          have hle_nc := (hasShrunkSubspace_iff_ncRank_add_le (blowUpBasis A d) _).mp hsh
          rw [ncRank_blowUpBasis, hT₀_rk, Fintype.card_prod, Fintype.card_fin] at hle_nc
          have hmul_le : r * d ≤ d * Fintype.card α := by
            rw [Nat.mul_comm d]
            exact Nat.mul_le_mul_right d ((Nat.le_of_succ_le hr).trans (ncRank_le_card A))
          have := Nat.le_of_mul_le_mul_right (by omega : ncRank A * d ≤ r * d) hd
          omega
        have hcard : ((r * d * (r + 1) + 1 : ℕ) : ℕ∞) < ENat.card K := by
          rw [ENat.card_eq_top_of_infinite]
          exact WithTop.coe_lt_top _
        obtain ⟨T'', hT''⟩ := exists_blowUp_rank_gt_of_not_wongSeqLimit_le A (Nat.lt_succ_self r)
          T₀ hT₀_rk hnot hcard
        let D := d * (r + 1)
        obtain ⟨q', hq'⟩ := dvd_blowUpRank A D
        have hgt : r * D < q' * D := by
          have hle := hT''.trans_le (rank_blowUp_le_blowUpRank A T'')
          rw [hq', Nat.mul_comm D q'] at hle
          simpa [D, Nat.mul_assoc] using hle
        exact ⟨D, Nat.mul_pos hd (Nat.succ_pos r), by
          rw [hq', Nat.mul_comm D q']
          exact Nat.mul_le_mul_right D (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right hgt))⟩
  obtain ⟨d, hd, hge⟩ := hstep (ncRank A) le_rfl
  exact ⟨d, hd, le_antisymm (blowUpRank_le_ncRank_mul A d) hge⟩

/-- **Non-algorithmic existential full-rank blow-up equivalence** (existential characterization
only from [IvanyosQiaoSubrahmanyam2017, Theorem 5.11, arXiv:1508.00690v2 p. 20]): over any
characteristic-zero field, `A` has full noncommutative rank if and only if some `d × d` blow-up
(`d > 0`) achieves full rank `|α| * d`. The deterministic algorithm, explicit
`d' ≤ (n + 1)! / (s + 1)!` bound, `(n - r)`-shrunk subspace output, and arithmetic/bit-complexity
bounds of Theorem 5.11 are not formalized here. -/
theorem isFullNCRank_iff_exists_blowUpRank_eq {K : Type u} [Field K] [CharZero K] {ι α : Type*}
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K) :
    IsFullNCRank A ↔ ∃ d : ℕ, 0 < d ∧ blowUpRank A d d = Fintype.card α * d := by
  constructor
  · intro hfull
    rw [isFullNCRank_iff] at hfull
    obtain ⟨d, hd, hbd⟩ := exists_blowUpRank_eq_ncRank_mul A
    exact ⟨d, hd, hfull ▸ hbd⟩
  · rintro ⟨d, hd, hbd⟩
    rw [isFullNCRank_iff]
    refine le_antisymm (ncRank_le_card A) ?_
    exact Nat.le_of_mul_le_mul_right (hbd ▸ blowUpRank_le_ncRank_mul A d) hd

/-- **Derksen-Makam Theorem 1.8 (blow-up rank witness form)**
([DerksenMakam2017, arXiv:1512.03393v1 p. 3]): over any characteristic-zero field, for `0 < d`
with `|α| - 1 ≤ d`, `A` has full noncommutative rank if and only if `blowUpRank A d d = |α| * d`.
(Invariant-ring and null-cone degree claims are not formalized here.) -/
theorem isFullNCRank_iff_blowUpRank_eq {K : Type u} [Field K] [CharZero K] {ι α : Type*}
    [Fintype ι] [Fintype α] (A : ι → Matrix α α K)
    {d : ℕ} (hd0 : 0 < d) (hd : Fintype.card α - 1 ≤ d) :
    IsFullNCRank A ↔ blowUpRank A d d = Fintype.card α * d := by
  refine ⟨fun hfull => ?_, fun h => (isFullNCRank_iff_exists_blowUpRank_eq A).mpr ⟨d, hd0, h⟩⟩
  obtain ⟨D, hD_pos, hD⟩ := (isFullNCRank_iff_exists_blowUpRank_eq A).mp hfull
  let D' := (d + 1) * D
  have hD' : blowUpRank A D' D' = Fintype.card α * D' := by
    refine le_antisymm (by simpa [Nat.mul_comm] using blowUpRank_le_left A D' D') ?_
    have hmul := mul_blowUpRank_le A (d + 1) D D
    rw [hD] at hmul
    simpa [D', Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hmul
  have hd_le_D' : d ≤ D' := by
    have : d + 1 ≤ (d + 1) * D := Nat.le_mul_of_pos_right _ hD_pos
    omega
  have hdown : ∀ k, blowUpRank A (d + k) (d + k) = Fintype.card α * (d + k) →
      blowUpRank A d d = Fintype.card α * d := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      exact ih (blowUpRank_step_down A (Nat.cast_ne_zero.mpr (by omega)) (by omega) hk)
  exact hdown (D' - d) (by rwa [Nat.add_sub_of_le hd_le_D'])

/-- **Derksen-Makam Theorem 1.8 (blow-up determinant witness form)**
([DerksenMakam2017, arXiv:1512.03393v1 p. 3]): for `0 < d` with `|α| - 1 ≤ d` over a
characteristic-zero field, `IsFullNCRank A` holds if and only if `blowUp A T` has nonzero
determinant for some `T : ι → Matrix (Fin d) (Fin d) K`. (Invariant-ring and null-cone degree
claims are not formalized here.) -/
theorem isFullNCRank_iff_exists_blowUp_det_ne_zero {K : Type u} [Field K] [CharZero K]
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (A : ι → Matrix α α K)
    {d : ℕ} (hd0 : 0 < d) (hd : Fintype.card α - 1 ≤ d) :
    IsFullNCRank A ↔ ∃ T : ι → Matrix (Fin d) (Fin d) K, (blowUp A T).det ≠ 0 := by
  rw [isFullNCRank_iff_blowUpRank_eq A hd0 hd]
  constructor
  · intro hrk
    obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A d d
    refine ⟨T, (Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card _).mpr ?_⟩
    rw [hT, hrk, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  · rintro ⟨T, hT⟩
    refine le_antisymm (by simpa [Nat.mul_comm] using blowUpRank_le_left A d d) ?_
    have hrk : (blowUp A T).rank = Fintype.card α * d := by
      rw [Matrix.rank_of_det_ne_zero hT, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    exact hrk ▸ rank_blowUp_le_blowUpRank A T

/-- Uniform blow-up witness size `d = max 1 (|α| - 1)` handling all `|α| ≥ 0`
(including `|α| = 0, 1`) over any characteristic-zero field. -/
theorem exists_blowUp_det_ne_zero_of_isFullNCRank {K : Type u} [Field K] [CharZero K]
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (A : ι → Matrix α α K)
    (hfull : IsFullNCRank A) :
    ∃ T : ι → Matrix (Fin (max 1 (Fintype.card α - 1))) (Fin (max 1 (Fintype.card α - 1))) K,
      (blowUp A T).det ≠ 0 :=
  (isFullNCRank_iff_exists_blowUp_det_ne_zero A (Nat.lt_of_lt_of_le one_pos (le_max_left 1 _))
    (le_max_right 1 _)).mp hfull

/-- Passing to a field extension never increases `ncRank`. -/
theorem ncRank_map_le {K L ι α : Type*} [Field K] [Field L] [Fintype α]
    (φ : K →+* L) (A : ι → Matrix α α K) :
    ncRank (fun i => (A i).map φ) ≤ ncRank A := by
  classical
  rw [ncRank_le_iff_exists_zeroBlock]
  obtain ⟨P, Q, hP, hQ, R, C, hcard, hzero⟩ :=
    (ncRank_le_iff_exists_zeroBlock A (ncRank A)).mp le_rfl
  refine ⟨P.map φ, Q.map φ, ?_, ?_, R, C, hcard, fun i a ha b hb => ?_⟩
  · obtain ⟨u, rfl⟩ := hP
    exact ⟨⟨(u : Matrix α α K).map φ, (↑u⁻¹ : Matrix α α K).map φ,
      by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one],
      by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ φ.map_zero φ.map_one]⟩, rfl⟩
  · obtain ⟨u, rfl⟩ := hQ
    exact ⟨⟨(u : Matrix α α K).map φ, (↑u⁻¹ : Matrix α α K).map φ,
      by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one],
      by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ φ.map_zero φ.map_one]⟩, rfl⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, hzero i a ha b hb, map_zero]

/-- **Field-extension invariance of `ncRank`** ([IvanyosQiaoSubrahmanyam2018, Lemma 5.3,
arXiv:1512.03531v6 p. 16]): over any characteristic-zero field `K` and any field extension
`φ : K →+* L` (for example `ℚ → ℝ → ℂ`), `ncRank` is preserved. -/
theorem ncRank_map_eq {K : Type u} {L : Type*} [Field K] [CharZero K] [Field L]
    {ι α : Type*} [Finite ι] [Fintype α] (φ : K →+* L) (A : ι → Matrix α α K) :
    ncRank (fun i => (A i).map φ) = ncRank A := by
  have := Fintype.ofFinite ι
  refine le_antisymm (ncRank_map_le φ A) ?_
  obtain ⟨d, hd, hbd⟩ := exists_blowUpRank_eq_ncRank_mul A
  have hle := blowUpRank_le_ncRank_mul (fun i => (A i).map φ) d
  rw [blowUpRank_map_eq φ A d d, hbd] at hle
  exact Nat.le_of_mul_le_mul_right hle hd

end DerksenMakamUpper

/-! ### Derksen-Makam Lemma 4.2 and Theorem 1.10 blow-up witness lower bound (`⌊√(n + 1)⌋`) -/

section DerksenMakamLower

/-- **Derksen-Makam Lemma 4.2** ([DerksenMakam2017, arXiv:1512.03393v1 p. 8]): over an infinite
field, if a `k × k` blow-up of `A` is invertible, then some `k × k` blow-up with `T 0 = 1` is
invertible. -/
theorem exists_blowUp_det_ne_zero_with_first_one {K : Type*} [Field K] [Infinite K]
    {m k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Fin (m + 1) → Matrix α α K)
    (h : ∃ T : Fin (m + 1) → Matrix (Fin k) (Fin k) K, (blowUp A T).det ≠ 0) :
    ∃ T : Fin (m + 1) → Matrix (Fin k) (Fin k) K, T 0 = 1 ∧ (blowUp A T).det ≠ 0 := by
  obtain ⟨T₀, hT₀⟩ := h
  let e : Fin (Fintype.card (Fin k × α)) ≃ Fin k × α := (Fintype.equivFin _).symm
  let P₁ : MvPolynomial (Fin (m + 1) × Fin k × Fin k) K := ((genericBlowUp A k k).submatrix e e).det
  let P₂ : MvPolynomial (Fin (m + 1) × Fin k × Fin k) K :=
    (Matrix.of fun a b : Fin k => MvPolynomial.X ((0 : Fin (m + 1)), a, b)).det
  have hP₁ : P₁ ≠ 0 := fun h0 => hT₀ <| by
    have hev := eval_submatrix_det_genericBlowUp A e e T₀
    change MvPolynomial.eval _ P₁ = _ at hev
    rw [h0, map_zero, Matrix.det_submatrix_equiv_self] at hev
    exact hev.symm
  have hP₂ : P₂ ≠ 0 := fun h0 => one_ne_zero (α := K) <| by
    have hev := congrArg (MvPolynomial.eval fun v : Fin (m + 1) × Fin k × Fin k =>
      (1 : Matrix (Fin k) (Fin k) K) v.2.1 v.2.2) h0
    rw [map_zero, RingHom.map_det] at hev
    have h1 : (MvPolynomial.eval fun v : Fin (m + 1) × Fin k × Fin k =>
        (1 : Matrix (Fin k) (Fin k) K) v.2.1 v.2.2).mapMatrix
        (Matrix.of fun a b : Fin k => MvPolynomial.X ((0 : Fin (m + 1)), a, b)) = 1 :=
      Matrix.ext fun a b => by simp
    simpa [P₂, h1] using hev.symm
  obtain ⟨x, -, hx⟩ := exists_eval_ne_zero_in_infinite (mul_ne_zero hP₁ hP₂) Set.infinite_univ
  have hx' := mul_ne_zero_iff.mp (map_mul (MvPolynomial.eval x) _ _ ▸ hx)
  let T : Fin (m + 1) → Matrix (Fin k) (Fin k) K := fun i => Matrix.of fun a b => x (i, a, b)
  have hdetT : (blowUp A T).det ≠ 0 :=
    ((eval_submatrix_det_genericBlowUp A e e T).trans
      (Matrix.det_submatrix_equiv_self e (blowUp A T))) ▸ hx'.1
  have hdet0 : (T 0).det ≠ 0 := by
    have heq : MvPolynomial.eval x P₂ = (T 0).det := by
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp [T]
    rw [← heq]
    exact hx'.2
  refine ⟨fun i => (T 0)⁻¹ * T i, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), ?_⟩
  have hfac : blowUp A (fun i => (T 0)⁻¹ * T i) =
      ((T 0)⁻¹ ⊗ₖ (1 : Matrix α α K)) * blowUp A T := by
    rw [blowUp_eq, blowUp_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hdet0)) hdetT

private abbrev DMRow (d : ℕ) := (Fin (d - 1) × Fin d) ⊕ Fin (d - 1)
private abbrev DMCol (d : ℕ) := (Fin (d - 1) × Fin (d - 1)) ⊕ Fin (d - 2) ⊕ Fin d

private theorem dmRow_card {d : ℕ} (hd : 2 ≤ d) : (d - 1) * d + (d - 1) = d * d - 1 := by
  zify [show 1 ≤ d by omega, show 1 ≤ d * d by nlinarith]
  ring

private theorem dmCol_card {d : ℕ} (hd : 2 ≤ d) :
    (d - 1) * (d - 1) + ((d - 2) + d) = d * d - 1 := by
  zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 1 ≤ d * d by nlinarith]
  ring

private def dmRowEquiv {d : ℕ} (hd : 2 ≤ d) : DMRow d ≃ Fin (d * d - 1) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (dmRow_card hd)))

private def dmColEquiv {d : ℕ} (hd : 2 ≤ d) : DMCol d ≃ Fin (d * d - 1) :=
  (finProdFinEquiv.sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (dmCol_card hd)))

/-- Explicit `(d + 1)`-tuple of `(d² - 1) × (d² - 1)` matrices realizing Derksen and Makam's linear
matrix `F_d` ([DerksenMakam2017, §4, arXiv:1512.03393v1 pp. 10-12]). -/
@[expose] def derksenMakamTuple (R : Type*) [Ring R] (d : ℕ) :
    Fin (d + 1) → Matrix (Fin (d * d - 1)) (Fin (d * d - 1)) R :=
  if hd : 2 ≤ d then
    let eR : (Fin (d - 1) × Fin d) ⊕ Fin (d - 1) ≃ Fin (d * d - 1) :=
      (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
        (finSumFinEquiv.trans (finCongr (by
          zify [show 1 ≤ d by omega, show 1 ≤ d * d by nlinarith]
          ring)))
    let eC : (Fin (d - 1) × Fin (d - 1)) ⊕ Fin (d - 2) ⊕ Fin d ≃ Fin (d * d - 1) :=
      (finProdFinEquiv.sumCongr finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by
          zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 1 ≤ d * d by nlinarith]
          ring)))
    fun idx => Matrix.of fun a b =>
      match idx.val, eR.symm a, eC.symm b with
      | 0, Sum.inl (p, i), Sum.inl (q, j) => if p = q ∧ i.val = j.val then 1 else 0
      | 0, Sum.inr i, Sum.inr (Sum.inl j) => if i.val = j.val then 1 else 0
      | 0, Sum.inr i, Sum.inr (Sum.inr s) => if i.val = d - 2 ∧ s.val = d - 1 then 1 else 0
      | 1, Sum.inl (p, i), Sum.inl (q, j) => if p = q ∧ i.val = j.val + 1 then -1 else 0
      | 1, Sum.inr i, Sum.inr (Sum.inl j) => if i.val = j.val + 1 then -1 else 0
      | 1, Sum.inr i, Sum.inr (Sum.inr s) => if i.val = s.val then 1 else 0
      | t + 2, Sum.inl (p, i), Sum.inr (Sum.inr s) => if p.val = t ∧ i = s then 1 else 0
      | _, _, _ => 0
  else 0

private theorem derksenMakamTuple_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (d : ℕ) :
    (fun i => (derksenMakamTuple R d i).map φ) = derksenMakamTuple S d := by
  funext idx
  ext a b
  dsimp only [derksenMakamTuple, Matrix.map_apply]
  split_ifs with hd
  · dsimp only [Matrix.of_apply]
    split <;> simp [apply_ite φ]
  · simp

/-- Linear shift operator `(P_{r+1}(A) * u)_i = u_i - A u_{i-1}` shared by all blocks of `F_d`. -/
private def pShift {K : Type*} [Ring K] {r k : ℕ} (A : Matrix (Fin k) (Fin k) K)
    (u : Fin r → Fin k → K) (i : Fin (r + 1)) : Fin k → K :=
  (if h : i.val < r then u ⟨i.val, h⟩ else 0) +
  (if h : 0 < i.val then -(A *ᵥ u ⟨i.val - 1, by omega⟩) else 0)

private theorem pShift_telescope {K : Type*} [Ring K] {r k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (u : Fin r → Fin k → K) :
    ∑ i : Fin (r + 1), A ^ (r - i.val) *ᵥ pShift A u i = 0 := by
  simp_rw [pShift, Matrix.mulVec_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (r + 1), A ^ (r - i.val) *ᵥ
      (if h : i.val < r then u ⟨i.val, h⟩ else 0) =
      ∑ j : Fin r, A ^ (r - j.val) *ᵥ u j := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : ∑ i : Fin (r + 1), A ^ (r - i.val) *ᵥ
      (if h : 0 < i.val then -(A *ᵥ u ⟨i.val - 1, by omega⟩) else 0) =
      -∑ j : Fin r, A ^ (r - j.val) *ᵥ u j := by
    rw [Fin.sum_univ_succ, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Matrix.mulVec_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← pow_succ, Nat.add_sub_cancel, show r - (j.val + 1) + 1 = r - j.val by omega]
  rw [h1, h2, add_neg_cancel]

private theorem pShift_injective {K : Type*} [Ring K] {r k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) {u : Fin r → Fin k → K} (h : ∀ i, pShift A u i = 0) :
    u = 0 := by
  have hall : ∀ (j : ℕ) (hj : j < r), u ⟨j, hj⟩ = 0 := fun j =>
    Nat.rec (fun hj => by simpa [pShift, hj] using h ⟨0, by omega⟩)
      (fun j ih hj => by
        simpa [pShift, hj, Nat.succ_pos j, ih (by omega)] using h ⟨j + 1, by omega⟩) j
  exact funext fun j => hall j.val j.isLt

private theorem exists_pShift_add_eq_zero {K : Type*} [Ring K] {r k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (f : Fin (r + 1) → Fin k → K)
    (hsum : ∑ i : Fin (r + 1), A ^ (r - i.val) *ᵥ f i = 0) :
    ∃ u : Fin r → Fin k → K, ∀ i : Fin (r + 1), pShift A u i + f i = 0 := by
  let g : ℕ → Fin k → K := Nat.rec 0 fun m prev =>
    if hm : m < r + 1 then A *ᵥ prev + f ⟨m, hm⟩ else 0
  let u : Fin r → Fin k → K := fun j => -g (j.val + 1)
  have hlt (j : Fin r) : pShift A u j.castSucc + f j.castSucc = 0 := by
    have hprev :
        (if h : 0 < j.val then -(A *ᵥ u ⟨j.val - 1, by omega⟩) else 0) = A *ᵥ g j.val := by
      split_ifs with hpos
      · simp [u, Nat.sub_add_cancel hpos, Matrix.mulVec_neg]
      · simp [show j.val = 0 by omega, show g 0 = 0 from rfl]
    have hgj : g (j.val + 1) = A *ᵥ g j.val + f j.castSucc := dite_eq_left (by omega)
    simp only [pShift, Fin.val_castSucc, j.isLt, ↓reduceDIte, hprev, u, hgj]
    abel
  refine ⟨u, Fin.lastCases ?_ hlt⟩
  have htot : ∑ j : Fin (r + 1), A ^ (r - j.val) *ᵥ (pShift A u j + f j) = 0 := by
    simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib, pShift_telescope, hsum, add_zero]
  simpa [Fin.sum_univ_castSucc, hlt] using htot

private theorem sum_pShift_kernel {K : Type*} [CommRing K] {r k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (w : Fin r → Fin k → K) (i : Fin (r + 1)) (x : Fin k) :
    ∑ j : Fin r, ∑ y : Fin k,
      ((1 : Matrix (Fin k) (Fin k) K) x y * (if i.val = j.val then 1 else 0) +
        A x y * (if i.val = j.val + 1 then -1 else 0)) * w j y =
      pShift A w i x := by
  classical
  simp_rw [add_mul, Finset.sum_add_distrib]
  simp only [pShift, Pi.add_apply]
  congr 1
  · by_cases hi : i.val < r
    · rw [dite_eq_left hi, Finset.sum_eq_single_of_mem ⟨i.val, hi⟩ (Finset.mem_univ _)]
      · simp [Matrix.one_apply]
      · intro j _ hj
        exact Finset.sum_eq_zero fun y _ => by
          simp [show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => ?_
      have := j.isLt
      simp [show i.val ≠ j.val by omega]
  · by_cases hi : 0 < i.val
    · rw [dite_eq_left hi, Finset.sum_eq_single_of_mem ⟨i.val - 1, by omega⟩ (Finset.mem_univ _)]
      · simp [Nat.sub_add_cancel hi, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
      · intro j _ hj
        have hne : i.val ≠ j.val + 1 := fun h => hj (Fin.ext (by
          dsimp
          omega))
        exact Finset.sum_eq_zero fun y _ => by simp [hne]
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => by
        simp [show i.val ≠ j.val + 1 by omega]

private theorem derksenMakamTuple_dmEquiv {R : Type*} [Ring R] {d : ℕ} (hd : 2 ≤ d)
    (idx : Fin (d + 1)) (r : DMRow d) (c : DMCol d) :
    derksenMakamTuple R d idx (dmRowEquiv hd r) (dmColEquiv hd c) =
      match idx.val, r, c with
      | 0, Sum.inl (p, i), Sum.inl (q, j) => if p = q ∧ i.val = j.val then 1 else 0
      | 0, Sum.inr i, Sum.inr (Sum.inl j) => if i.val = j.val then 1 else 0
      | 0, Sum.inr i, Sum.inr (Sum.inr s) => if i.val = d - 2 ∧ s.val = d - 1 then 1 else 0
      | 1, Sum.inl (p, i), Sum.inl (q, j) => if p = q ∧ i.val = j.val + 1 then -1 else 0
      | 1, Sum.inr i, Sum.inr (Sum.inl j) => if i.val = j.val + 1 then -1 else 0
      | 1, Sum.inr i, Sum.inr (Sum.inr s) => if i.val = s.val then 1 else 0
      | t + 2, Sum.inl (p, i), Sum.inr (Sum.inr s) => if p.val = t ∧ i = s then 1 else 0
      | _, _, _ => 0 := by
  dsimp only [derksenMakamTuple, dmRowEquiv, dmColEquiv]
  rw [dite_eq_left hd]
  dsimp only [Matrix.of_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private def dmTupleOf {K : Type*} [Ring K] {d k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (B : Fin (d - 1) → Matrix (Fin k) (Fin k) K) :
    Fin (d + 1) → Matrix (Fin k) (Fin k) K := fun idx =>
  if h0 : idx.val = 0 then 1
  else if h1 : idx.val = 1 then A
  else B ⟨idx.val - 2, by omega⟩

/-- Block evaluation of `derksenMakamTuple K d` at `(1, A, B_0, ..., B_{d-2})` in `(DMRow, DMCol)`
coordinates. -/
private def dmEvalMat {K : Type*} [CommRing K] {d k : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin k) (Fin k) K) (B : Fin (d - 1) → Matrix (Fin k) (Fin k) K) :
    Matrix (DMRow d × Fin k) (DMCol d × Fin k) K :=
  let eR : DMRow d × Fin k ≃ Fin k × Fin (d * d - 1) :=
    (Equiv.prodCongr (dmRowEquiv hd) (Equiv.refl _)).trans (Equiv.prodComm _ _)
  let eC : DMCol d × Fin k ≃ Fin k × Fin (d * d - 1) :=
    (Equiv.prodCongr (dmColEquiv hd) (Equiv.refl _)).trans (Equiv.prodComm _ _)
  (blowUp (derksenMakamTuple K d) (dmTupleOf A B)).submatrix eR eC

private theorem dmEvalMat_sum_idx {K : Type*} [AddCommMonoid K] {d : ℕ} (hd : 2 ≤ d)
    (f : Fin (d + 1) → K) :
    ∑ idx : Fin (d + 1), f idx =
      f 0 + f ⟨1, by omega⟩ + ∑ t : Fin (d - 1), f ⟨t.val + 2, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

private theorem dmEvalMat_mulVec_inl {K : Type*} [CommRing K] {d k : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin k) (Fin k) K) (B : Fin (d - 1) → Matrix (Fin k) (Fin k) K)
    (v : DMCol d × Fin k → K) (p : Fin (d - 1)) (i : Fin d) :
    (fun x => (dmEvalMat hd A B *ᵥ v) (Sum.inl (p, i), x)) =
      pShift A (fun j x => v (Sum.inl (p, j), x)) ⟨i.val, by omega⟩ +
        B p *ᵥ fun x => v (Sum.inr (Sum.inr i), x) := by
  classical
  funext x
  simp only [dmEvalMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, blowUp_apply, dmEvalMat_sum_idx hd,
    derksenMakamTuple_dmEquiv hd, dmTupleOf, Fin.val_zero, Nat.one_ne_zero, ↓reduceDIte,
    Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, show ∀ t : ℕ, t + 2 ≠ 1 by omega,
    Nat.add_sub_cancel, Fin.eta, mul_zero, add_zero, zero_add, Finset.sum_const_zero, zero_mul,
    Pi.add_apply]
  congr 1
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · simpa only [true_and] using
        sum_pShift_kernel A (fun j x => v (Sum.inl (p, j), x)) ⟨i.val, by omega⟩ x
    · intro q _ hq
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq.symm]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
      · simp
      · intro t _ htp
        simp [show p.val ≠ t.val from fun h => htp (Fin.ext h.symm)]
    · intro s _ hsi
      exact Finset.sum_eq_zero fun _ _ => by simp [hsi.symm]

private theorem dmEvalMat_mulVec_inr {K : Type*} [CommRing K] {d k : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin k) (Fin k) K) (B : Fin (d - 1) → Matrix (Fin k) (Fin k) K)
    (v : DMCol d × Fin k → K) (i : Fin (d - 1)) :
    (fun x => (dmEvalMat hd A B *ᵥ v) (Sum.inr i, x)) =
      pShift A (fun j x => v (Sum.inr (Sum.inl j), x)) ⟨i.val, by omega⟩ +
        ((A *ᵥ fun x => v (Sum.inr (Sum.inr ⟨i.val, by omega⟩), x)) +
          (if i.val = d - 2 then fun x => v (Sum.inr (Sum.inr ⟨d - 1, by omega⟩), x) else 0)) := by
  classical
  funext x
  simp only [dmEvalMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, blowUp_apply, dmEvalMat_sum_idx hd,
    derksenMakamTuple_dmEquiv hd, dmTupleOf, Fin.val_zero, Nat.one_ne_zero, ↓reduceDIte, mul_zero,
    add_zero, zero_add, Finset.sum_const_zero, zero_mul, Pi.add_apply]
  congr 1
  · exact sum_pShift_kernel A (fun j x => v (Sum.inr (Sum.inl j), x)) ⟨i.val, by omega⟩ x
  · simp_rw [add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem ⟨i.val, by omega⟩ (Finset.mem_univ _)]
      · simp
      · intro s _ hs
        exact Finset.sum_eq_zero fun _ _ => by
          simp [show i.val ≠ s.val from fun h => hs (Fin.ext h.symm)]
    · by_cases hi : i.val = d - 2
      · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem ⟨d - 1, by omega⟩ (Finset.mem_univ _)]
        · simp [hi, Matrix.one_apply]
        · intro s _ hs
          exact Finset.sum_eq_zero fun _ _ => by
            simp [show s.val ≠ d - 1 from fun h => hs (Fin.ext h)]
      · rw [ite_eq_right hi]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hi]

/-- Bottom-block telescoping identity relating `Q_d(A)` to `∑ s, A^{d - 1 - s} *ᵥ z s`. -/
private theorem dmBot_telescope {K : Type*} [Ring K] {d k : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin k) (Fin k) K) (z : Fin d → Fin k → K) :
    ∑ i : Fin (d - 2 + 1), A ^ (d - 2 - i.val) *ᵥ
      (A *ᵥ z ⟨i.val, by omega⟩ + if i.val = d - 2 then z ⟨d - 1, by omega⟩ else 0) =
      ∑ s : Fin d, A ^ (d - 1 - s.val) *ᵥ z s := by
  simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (d - 2 + 1), A ^ (d - 2 - i.val) *ᵥ (A *ᵥ z ⟨i.val, by omega⟩) =
      ∑ i : Fin (d - 2 + 1), A ^ (d - 1 - i.val) *ᵥ z ⟨i.val, by omega⟩ :=
    Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mulVec_mulVec, ← pow_succ, show d - 2 - i.val + 1 = d - 1 - i.val by omega]
  have h2 : ∑ i : Fin (d - 2 + 1), A ^ (d - 2 - i.val) *ᵥ
      (if i.val = d - 2 then z ⟨d - 1, by omega⟩ else 0) = z ⟨d - 1, by omega⟩ := by
    rw [Finset.sum_eq_single_of_mem ⟨d - 2, by omega⟩ (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      have : i.val ≠ d - 2 := fun h => hi (Fin.ext h)
      simp [this]
  rw [h1, h2]
  have heq := Fintype.sum_equiv (finCongr (show d = (d - 2 + 1) + 1 by omega))
    (fun s : Fin d => A ^ (d - 1 - s.val) *ᵥ z s)
    (fun s : Fin ((d - 2 + 1) + 1) => A ^ (d - 1 - s.val) *ᵥ z ⟨s.val, by omega⟩) (fun _ => rfl)
  conv_rhs => rw [heq, Fin.sum_univ_castSucc]
  simp [show d - 2 + 1 = d - 1 by omega]

/-- For `1 ≤ k < d`, `dmEvalMat hd A B` has a nontrivial kernel vector via Cayley-Hamilton and
`exists_pShift_add_eq_zero`. -/
private theorem dmEvalMat_exists_ker_ne_zero {K : Type*} [Field K] {d k : ℕ} (hd : 2 ≤ d)
    (hk1 : 1 ≤ k) (hkd : k < d) (A : Matrix (Fin k) (Fin k) K)
    (B : Fin (d - 1) → Matrix (Fin k) (Fin k) K) :
    ∃ v : DMCol d × Fin k → K, v ≠ 0 ∧ dmEvalMat hd A B *ᵥ v = 0 := by
  let p := A.charpoly
  have hmat : ∑ s : Fin d, p.coeff (d - 1 - s.val) • A ^ (d - 1 - s.val) = 0 := by
    have hdeg : p.natDegree < d :=
      (Matrix.charpoly_natDegree_eq_dim A).trans_lt (by simpa using hkd)
    rw [Fintype.sum_equiv Fin.revPerm _ (fun j : Fin d => p.coeff j.val • A ^ j.val) fun s => by
        simp [Fin.val_rev, show d - 1 - s.val = d - (s.val + 1) by omega],
      Fin.sum_univ_eq_sum_range (fun j => p.coeff j • A ^ j)]
    simpa [p, Polynomial.aeval_eq_sum_range' hdeg, Algebra.smul_def] using
      Matrix.aeval_self_charpoly A
  have hCH_vec (w : Fin k → K) :
      ∑ s : Fin d, A ^ (d - 1 - s.val) *ᵥ (p.coeff (d - 1 - s.val) • w) = 0 := by
    simpa [Matrix.sum_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec] using congrArg (· *ᵥ w) hmat
  let v₀ : Fin k → K := Pi.single ⟨0, hk1⟩ 1
  let z : Fin d → Fin k → K := fun s => p.coeff (d - 1 - s.val) • v₀
  have hu_ex (r : Fin (d - 1)) : ∃ u : Fin (d - 1) → Fin k → K,
      ∀ i : Fin d, pShift A u ⟨i.val, by omega⟩ + B r *ᵥ z i = 0 :=
    let ⟨u, hu⟩ := exists_pShift_add_eq_zero A (fun i : Fin (d - 1 + 1) =>
      B r *ᵥ z ⟨i.val, by omega⟩) (by
        rw [Fintype.sum_equiv (finCongr (show d - 1 + 1 = d by omega)) _
          (fun s : Fin d => A ^ (d - 1 - s.val) *ᵥ (p.coeff (d - 1 - s.val) • (B r *ᵥ v₀)))
          fun i => by simp [z, Matrix.mulVec_smul]]
        exact hCH_vec (B r *ᵥ v₀))
    ⟨u, fun i => hu ⟨i.val, by omega⟩⟩
  choose u hu using hu_ex
  obtain ⟨w, hw⟩ := exists_pShift_add_eq_zero A (fun i : Fin (d - 2 + 1) =>
      A *ᵥ z ⟨i.val, by omega⟩ + if i.val = d - 2 then z ⟨d - 1, by omega⟩ else 0)
    ((dmBot_telescope hd A z).trans (hCH_vec v₀))
  let v : DMCol d × Fin k → K := fun ⟨c, x⟩ => c.elim (fun ⟨r, j⟩ => u r j x)
    (Sum.elim (w · x) (z · x))
  refine ⟨v, fun h0 => ?_, funext fun ⟨r, x⟩ => match r with
    | Sum.inl (r, i) => congrFun ((dmEvalMat_mulVec_inl hd A B v r i).trans (hu r i)) x
    | Sum.inr i => congrFun ((dmEvalMat_mulVec_inr hd A B v i).trans (hw ⟨i.val, by omega⟩)) x⟩
  have hcoeff : p.coeff k = 1 := by
    simpa [Polynomial.Monic, Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim] using
      Matrix.charpoly_monic A
  simpa [v, z, v₀, show d - 1 - (d - 1 - k) = k by omega, hcoeff] using
    congrFun h0 (Sum.inr (Sum.inr ⟨d - 1 - k, by omega⟩), ⟨0, hk1⟩)

/-- **Derksen-Makam Theorem 1.10 (singularity below `d`)** ([DerksenMakam2017, §4,
arXiv:1512.03393v1 pp. 8-12]): over any field `K`, for `2 ≤ d` and `1 ≤ k < d`, no
`k × k` blow-up of `derksenMakamTuple K d` has full rank `(d² - 1) * k`. -/
theorem blowUpRank_derksenMakamTuple_lt {K : Type*} [Field K] {d k : ℕ}
    (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d) :
    blowUpRank (derksenMakamTuple K d) k k < (d * d - 1) * k := by
  let L := AlgebraicClosure K
  refine (blowUpRank_le_blowUpRank_map (algebraMap K L) (derksenMakamTuple K d) k k).trans_lt ?_
  rw [derksenMakamTuple_map]
  refine lt_of_le_of_ne
    (by simpa [Nat.mul_comm] using blowUpRank_le_left (derksenMakamTuple L d) k k) fun hfull => ?_
  obtain ⟨T₀, hT₀⟩ := exists_rank_blowUp_eq_blowUpRank (derksenMakamTuple L d) k k
  obtain ⟨T, hT0, hTdet⟩ := exists_blowUp_det_ne_zero_with_first_one (derksenMakamTuple L d)
    ⟨T₀, (Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card _).mpr (by
      rw [hT₀, hfull, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm])⟩
  let A : Matrix (Fin k) (Fin k) L := T ⟨1, by omega⟩
  let B : Fin (d - 1) → Matrix (Fin k) (Fin k) L := fun t => T ⟨t.val + 2, by omega⟩
  have hTeq : T = dmTupleOf A B := funext fun idx => by
    dsimp only [dmTupleOf]
    split_ifs with h0 h1
    · rw [show idx = 0 from Fin.ext h0, hT0]
    · rw [show idx = ⟨1, by omega⟩ from Fin.ext h1]
    · exact congrArg T (Fin.ext (Nat.sub_add_cancel (by omega)).symm)
  obtain ⟨v, hv_ne, hv_ker⟩ := dmEvalMat_exists_ker_ne_zero hd hk1 hkd A B
  have hrk : (dmEvalMat hd A B).rank = Fintype.card (DMCol d × Fin k) := by
    rw [dmEvalMat, ← hTeq, Matrix.rank_submatrix, Matrix.rank_of_det_ne_zero hTdet,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_congr (dmColEquiv hd), Nat.mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dmEvalMat hd A B).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hrk, Module.finrank_fintype_fun_eq_card] at hrn
  have hker0 : LinearMap.ker (dmEvalMat hd A B).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact hv_ne ((Submodule.eq_bot_iff _).mp hker0 v hv_ker)

/-- Injectivity of `dmEvalMat` at `k = d` for diagonal `A = diag(lam)` with distinct entries and
cyclic shift permutations `B`, proved via `pShift_telescope`, `pShift_injective`, and Vandermonde
invertibility. -/
private theorem dmEvalMat_ker_eq_bot_vandermonde {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (lam : Fin d → K) (hlam : Function.Injective lam) :
    LinearMap.ker (dmEvalMat hd (Matrix.diagonal lam) (fun r : Fin (d - 1) =>
      Matrix.of fun a b : Fin d => if (a.val + r.val + 1) % d = b.val then 1 else 0)).mulVecLin =
      ⊥ := by
  let A := Matrix.diagonal lam
  let B : Fin (d - 1) → Matrix (Fin d) (Fin d) K := fun r =>
    Matrix.of fun a b => if (a.val + r.val + 1) % d = b.val then 1 else 0
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  let z : Fin d → Fin d → K := fun s x => v (Sum.inr (Sum.inr s), x)
  have hL0 (p : Fin (d - 1)) (i : Fin d) :
      pShift A (fun j x => v (Sum.inl (p, j), x)) ⟨i.val, by omega⟩ + B p *ᵥ z i = 0 :=
    (dmEvalMat_mulVec_inl hd A B v p i).symm.trans (funext fun x => congrFun hv (Sum.inl (p, i), x))
  have hR0 (i : Fin (d - 2 + 1)) :
      pShift A (fun j x => v (Sum.inr (Sum.inl j), x)) i +
        (A *ᵥ z ⟨i.val, by omega⟩ + if i.val = d - 2 then z ⟨d - 1, by omega⟩ else 0) = 0 :=
    (dmEvalMat_mulVec_inr hd A B v ⟨i.val, by omega⟩).symm.trans
      (funext fun x => congrFun hv (Sum.inr ⟨i.val, by omega⟩, x))
  have htele {r : ℕ} (u : Fin r → Fin d → K) (g : Fin (r + 1) → Fin d → K)
      (h : ∀ i, pShift A u i + g i = 0) : ∑ i : Fin (r + 1), A ^ (r - i.val) *ᵥ g i = 0 := by
    have h0 : ∑ i : Fin (r + 1), A ^ (r - i.val) *ᵥ (pShift A u i + g i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h i, Matrix.mulVec_zero]
    rwa [Finset.sum_congr rfl fun _ _ => Matrix.mulVec_add _ _ _, Finset.sum_add_distrib,
      pShift_telescope, zero_add] at h0
  have hN_shift (p : Fin (d - 1)) (a c : Fin d) (hmod : (a.val + p.val + 1) % d = c.val) :
      ∑ s : Fin d, lam a ^ (d - 1 - s.val) * z s c = 0 := by
    have hsum := congrFun (htele _ _ fun i => hL0 p ⟨i.val, by omega⟩) a
    rw [Fintype.sum_equiv (finCongr (show d = d - 1 + 1 by omega)) _
      (fun i : Fin (d - 1 + 1) => (A ^ (d - 1 - i.val) *ᵥ (B p *ᵥ z ⟨i.val, by omega⟩)) a)
      fun s => by
        rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal]
        refine congrArg _ ?_
        simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, hmod]
        rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) fun b _ hb => by
          simp [show c.val ≠ b.val from fun h => hb (Fin.ext h.symm)]]
        simp]
    simpa [Finset.sum_apply] using hsum
  have hz0 : ∀ s c : Fin d, z s c = 0 := fun s c => by
    have hV : Matrix.vandermonde lam *ᵥ (fun j => z j.rev c) = 0 := funext fun a => by
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      rw [Fintype.sum_equiv Fin.revPerm _ (fun s : Fin d => lam a ^ (d - 1 - s.val) * z s c)
        fun j => by simp [Fin.val_rev, show d - 1 - (d - (j.val + 1)) = j.val by omega]]
      rcases lt_trichotomy a.val c.val with hlt | heq | hgt
      · exact hN_shift ⟨c.val - a.val - 1, by omega⟩ a c (by
          rw [show a.val + (c.val - a.val - 1) + 1 = c.val by omega, Nat.mod_eq_of_lt c.isLt])
      · simpa [A, Fin.ext heq, Finset.sum_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal] using
          congrFun ((dmBot_telescope hd A z).symm.trans (htele _ _ hR0)) a
      · exact hN_shift ⟨c.val + d - a.val - 1, by omega⟩ a c (by
          rw [show a.val + (c.val + d - a.val - 1) + 1 = c.val + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt c.isLt])
    have hvec0 := congrArg ((Matrix.vandermonde lam)⁻¹ *ᵥ ·) hV
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)),
      Fin.rev_rev] using congrFun hvec0 s.rev
  funext ⟨c, x⟩
  rcases c with ⟨p, j⟩ | (j | s)
  · exact congrFun (congrFun (pShift_injective A fun i => by
      simpa [show z ⟨i.val, by omega⟩ = 0 from funext (hz0 _)] using hL0 p ⟨i.val, by omega⟩) j) x
  · exact congrFun (congrFun (pShift_injective A fun i => by
      simpa [show z ⟨i.val, by omega⟩ = 0 from funext (hz0 _),
        show z ⟨d - 1, by omega⟩ = 0 from funext (hz0 _)] using hR0 i) j) x
  · exact hz0 s x

/-- **Derksen-Makam Theorem 1.10 (invertibility at `d`)** ([DerksenMakam2017, §4,
arXiv:1512.03393v1 pp. 8-12]): over any infinite field `K`, for `2 ≤ d`, the `d × d` blow-up of
`derksenMakamTuple K d` attains full rank `(d² - 1) * d`. -/
theorem blowUpRank_derksenMakamTuple_eq {K : Type*} [Field K] [Infinite K] {d : ℕ} (hd : 2 ≤ d) :
    blowUpRank (derksenMakamTuple K d) d d = (d * d - 1) * d := by
  refine le_antisymm
    (by simpa [Nat.mul_comm] using blowUpRank_le_left (derksenMakamTuple K d) d d) ?_
  let lam : Fin d → K := fun j => Infinite.natEmbedding K j.val
  let A : Matrix (Fin d) (Fin d) K := Matrix.diagonal lam
  let B : Fin (d - 1) → Matrix (Fin d) (Fin d) K := fun r =>
    Matrix.of fun a b => if (a.val + r.val + 1) % d = b.val then 1 else 0
  have hker := dmEvalMat_ker_eq_bot_vandermonde hd lam fun a b h =>
    Fin.ext ((Infinite.natEmbedding K).injective h)
  have hrn := LinearMap.finrank_range_add_finrank_ker (dmEvalMat hd A B).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hker, finrank_bot, add_zero, dmEvalMat, Matrix.rank_submatrix,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_congr (dmColEquiv hd), Fintype.card_fin] at hrn
  exact hrn ▸ rank_blowUp_le_blowUpRank (derksenMakamTuple K d) (dmTupleOf A B)

/-- `derksenMakamTuple K d` has full noncommutative rank over any field `K` (`2 ≤ d`). -/
theorem isFullNCRank_derksenMakamTuple {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) :
    IsFullNCRank (derksenMakamTuple K d) := by
  let L := AlgebraicClosure K
  rw [isFullNCRank_iff, Fintype.card_fin]
  refine le_antisymm (by simpa using ncRank_le_card (derksenMakamTuple K d)) ?_
  have hle := blowUpRank_le_ncRank_mul (derksenMakamTuple L d) d
  rw [blowUpRank_derksenMakamTuple_eq hd, ← derksenMakamTuple_map (algebraMap K L) d] at hle
  exact (Nat.le_of_mul_le_mul_right hle (by omega)).trans
    (ncRank_map_le (algebraMap K L) (derksenMakamTuple K d))

/-- **Derksen-Makam Theorem 1.10 (blow-up witness lower bound)** ([DerksenMakam2017, Theorem 1.10
and §4, arXiv:1512.03393v1 pp. 3, 8-12]): over any infinite field `K` and for every `n : ℕ`, there
exists an `n × n` matrix tuple of full noncommutative rank whose `d × d` blow-up at
`d = ⌊√(n + 1)⌋` is invertible, while every `k × k` blow-up with `1 ≤ k < d` is singular.
(Invariant-ring and null-cone degree claims are not formalized here.) -/
theorem exists_fullNCRank_blowUp_lower_bound {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) K),
      IsFullNCRank A ∧
      blowUpRank A (Nat.sqrt (n + 1)) (Nat.sqrt (n + 1)) = n * Nat.sqrt (n + 1) ∧
      ∀ k, 1 ≤ k → k < Nat.sqrt (n + 1) → blowUpRank A k k < n * k := by
  set d := Nat.sqrt (n + 1)
  by_cases hd2 : 2 ≤ d
  · have hle_n : d * d - 1 ≤ n := Nat.sub_le_of_le_add (Nat.sqrt_le (n + 1))
    let r := n - (d * d - 1)
    let e : Fin (d * d - 1) ⊕ Fin r ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle_n))
    let F := derksenMakamTuple K d
    let A : Fin (d + 1) → Matrix (Fin n) (Fin n) K := fun idx =>
      (Matrix.fromBlocks (F idx) 0 0
        (if idx = 0 then (1 : Matrix (Fin r) (Fin r) K) else 0)).submatrix e.symm e.symm
    have hsplit (k : ℕ) (T : Fin (d + 1) → Matrix (Fin k) (Fin k) K) :
        (blowUp A T).rank = (blowUp F T).rank + (T 0 ⊗ₖ (1 : Matrix (Fin r) (Fin r) K)).rank := by
      let idxE : (Fin k × Fin (d * d - 1)) ⊕ (Fin k × Fin r) ≃ Fin k × Fin n :=
        (Equiv.prodSumDistrib (Fin k) (Fin (d * d - 1)) (Fin r)).symm.trans
          (Equiv.prodCongr (Equiv.refl _) e)
      have hsub : (blowUp A T).submatrix idxE idxE =
          Matrix.fromBlocks (blowUp F T) 0 0 (T 0 ⊗ₖ (1 : Matrix (Fin r) (Fin r) K)) :=
        Matrix.ext fun p q => by
          rcases p with ⟨a, x⟩ | ⟨a, x⟩
          · rcases q with ⟨b, y⟩ | ⟨b, y⟩
            · simp [idxE, A, blowUp_apply]
            · simp [idxE, A, blowUp_apply]
          · rcases q with ⟨b, y⟩ | ⟨b, y⟩
            · simp [idxE, A, blowUp_apply]
            · simp [idxE, A, blowUp_apply, apply_ite (fun M : Matrix (Fin r) (Fin r) K => M x y),
                mul_ite]
      rw [← Matrix.rank_submatrix (blowUp A T) idxE idxE, hsub, Matrix.rank_fromBlocks_zero_zero]
    have hfull_d : blowUpRank A d d = n * d := by
      refine le_antisymm (by simpa [Nat.mul_comm] using blowUpRank_le_left A d d) ?_
      obtain ⟨T₀, hT₀⟩ := exists_rank_blowUp_eq_blowUpRank F d d
      obtain ⟨T, hT0, hTdet⟩ := exists_blowUp_det_ne_zero_with_first_one F ⟨T₀,
        (Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card _).mpr (by
          rw [hT₀, blowUpRank_derksenMakamTuple_eq hd2, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, Nat.mul_comm])⟩
      refine le_trans ?_ (rank_blowUp_le_blowUpRank A T)
      rw [hsplit d T, Matrix.rank_of_det_ne_zero hTdet, hT0, Matrix.rank_kronecker,
        Matrix.rank_one, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.add_sub_of_le hle_n]
    refine ⟨d + 1, A, (isFullNCRank_iff A).mpr <| (le_antisymm (by simpa using ncRank_le_card A)
        (Nat.le_of_mul_le_mul_right (hfull_d ▸ blowUpRank_le_ncRank_mul A d)
          (show 0 < d by omega))).trans (Fintype.card_fin n).symm,
      hfull_d, fun k hk1 hkd => ?_⟩
    obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A k k
    rw [← hT, hsplit k T]
    have hF := (rank_blowUp_le_blowUpRank F T).trans_lt
      (blowUpRank_derksenMakamTuple_lt hd2 hk1 hkd)
    have hR : (T 0 ⊗ₖ (1 : Matrix (Fin r) (Fin r) K)).rank ≤ r * k := by
      simpa [Nat.mul_comm] using
        Matrix.rank_le_card_height (T 0 ⊗ₖ (1 : Matrix (Fin r) (Fin r) K))
    nlinarith [Nat.add_sub_of_le hle_n]
  · have hd1 : d = 1 := le_antisymm (by omega) (Nat.le_sqrt.mpr (by omega))
    let I1 : Fin 1 → Matrix (Fin n) (Fin n) K := fun _ => 1
    have hmax1 : maxRank I1 = n := le_antisymm (by simpa using maxRank_le_card I1)
      (by simpa [I1] using rank_sum_smul_le_maxRank I1 (fun _ => 1))
    refine ⟨1, I1, (isFullNCRank_iff I1).mpr <| (le_antisymm (by simpa using ncRank_le_card I1)
      (hmax1.symm.le.trans (maxRank_le_ncRank I1))).trans (Fintype.card_fin n).symm,
      by rw [hd1, blowUpRank_one_one, mul_one, hmax1], fun _ _ _ => by omega⟩

end DerksenMakamLower

/-! ### Concrete non-vacuity witness (`d = 2` Derksen-Makam `3 × 3` tuple over `ℚ`) -/

private example :
    IsFullNCRank (derksenMakamTuple ℚ 2) ∧
    blowUpRank (derksenMakamTuple ℚ 2) 1 1 < 3 ∧
    blowUpRank (derksenMakamTuple ℚ 2) 2 2 = 6 :=
  ⟨isFullNCRank_derksenMakamTuple (by decide : 2 ≤ 2),
    blowUpRank_derksenMakamTuple_lt (by decide) (by decide) (by decide),
    blowUpRank_derksenMakamTuple_eq (by decide)⟩

end Cslib.NoncommutativeRank
