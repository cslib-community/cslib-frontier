/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.InnerSize
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Open conjectures in algebraic circuit, formula, and determinantal complexity

This module formalizes five open algebraic complexity conjectures on the library's canonical
`genericMatrix`, determinantal complexity, formula leaf size, arithmetic circuit `innerSize`, and
depth-3 models, together with unconditional structural facts contrasting or bounding them:

* `Cslib.Circuits.Arithmetic.determinantalComplexity_rename`,
  `Cslib.Circuits.Arithmetic.determinantalComplexity_permanent_mono` (proved over every commutative
  ring), and `Cslib.Circuits.Arithmetic.determinantalComplexity_permanent_one` (proved over every
  nontrivial commutative ring), contrasted with the open strict-monotonicity conjecture
  `Cslib.Circuits.Arithmetic.DeterminantalComplexityPermanentStrictMono` (`dc(perm_n) + 1 ≤
  dc(perm_{n+1})` over algebraically closed fields of characteristic zero).
* `Cslib.Circuits.Arithmetic.LandsbergRessayreEquivariantConjecture`: the open torus-free
  `S_n × S_n`-equivariant `2ⁿ - 1` lower-bound conjecture for affine determinantal representations
  of `perm_n` (`n ≥ 3`) over algebraically closed fields of characteristic zero, motivated by
  [LandsbergRessayre2017] (dropping the diagonal-torus action). Note that [LandsbergRessayre2017]
  proves `edc(perm_n) = C(2n, n) - 1` under the full symmetry group `G_{perm_n}` (including
  diagonal tori and transposition), while Grenet's `2ⁿ - 1` representation [Grenet2011] is
  equivariant under one-sided column permutations plus diagonal tori (admitting no nontrivial row
  permutations, for which [LandsbergRessayre2017] proves `2ⁿ - 1` optimality); whether `S_n × S_n`
  permutation symmetry alone forces size `≥ 2ⁿ - 1` remains open. Characteristic `≠ 2` is essential
  (`perm_3 = det_3` in characteristic `2`), and `.le_of_hom` specializes orbit invariance to group
  homomorphisms into `GL_m(K)`.
* `Cslib.Circuits.Arithmetic.DeterminantFormulaLeafLowerBound`: `Ω(n⁴ / log₂ n)` variable-leaf
  formula lower bound (`Cslib.Circuits.Formula.leafSize`) for the `n × n` determinant over `ℂ`
  (strengthening Kalorkoti's `Ω(n³)` bound).
* `Cslib.Circuits.Arithmetic.DeterminantCircuitSuperquadratic`: superquadratic (`ω(n²)`)
  arithmetic circuit lower bound (`Cslib.Circuits.Circuit.innerSize`) for the `n × n` determinant
  over `ℂ`.
* `Cslib.Circuits.Arithmetic.HasSigmaPiSigmaRepresentation`,
  `Cslib.Circuits.Arithmetic.sigmaPiSigmaSize` (counting top fan-in plus multiplication fan-ins
  `s + ∑ i, d i`), and `Cslib.Circuits.Arithmetic.NonhomogeneousDepthThreeExpPermanent`: exponential
  size lower bound for unrestricted (nonhomogeneous) depth-3 `ΣΠΣ` circuits computing `perm_n` in
  characteristic zero [ShpilkaWigderson2001], with upper and lower bound lemmas and a bridge to
  `Cslib.Circuits.DepthThree.Term`.

## Main definitions

* `Cslib.Circuits.Arithmetic.DeterminantalComplexityPermanentStrictMono`: strict monotonicity of
  `dc(perm_n)` over algebraically closed fields of characteristic zero.
* `Cslib.Circuits.Arithmetic.LandsbergRessayreEquivariantConjecture`: `2ⁿ - 1` lower bound for
  `S_n × S_n`-equivariant determinantal representations of `perm_n` [LandsbergRessayre2017].
* `Cslib.Circuits.Arithmetic.DeterminantFormulaLeafLowerBound`: `Ω(n⁴ / log₂ n)` formula leaf-size
  lower bound for `det_n` over `ℂ`.
* `Cslib.Circuits.Arithmetic.DeterminantCircuitSuperquadratic`: `ω(n²)` `innerSize` lower bound for
  `det_n` over `ℂ`.
* `Cslib.Circuits.Arithmetic.HasSigmaPiSigmaRepresentation`,
  `Cslib.Circuits.Arithmetic.sigmaPiSigmaSize`: nonhomogeneous depth-3 (`ΣΠΣ`) representations and
  size `s + ∑ i, d i` [ShpilkaWigderson2001].
* `Cslib.Circuits.Arithmetic.NonhomogeneousDepthThreeExpPermanent`: exponential `sigmaPiSigmaSize`
  lower bound for `perm_n` over fields of characteristic zero [ShpilkaWigderson2001].

## Main results

* `Cslib.Circuits.Arithmetic.determinantalComplexity_rename`: bijective variable renaming preserves
  `determinantalComplexity`.
* `Cslib.Circuits.Arithmetic.determinantalComplexity_permanent_one`: `dc(perm_1) = 1` over every
  nontrivial commutative ring.
* `Cslib.Circuits.Arithmetic.determinantalComplexity_permanent_mono`: `dc(perm_n) ≤ dc(perm_{n+1})`
  over every commutative ring.
* `Cslib.Circuits.Arithmetic.DeterminantalComplexityPermanentStrictMono.linear_le`: direct
  inductive consequence `n ≤ dc(perm_n)` (`n ≥ 1`) of strict monotonicity alone (note that this
  conclusion already holds unconditionally in characteristic zero from Mignon–Ressayre's `n² / 2`
  bound [MignonRessayre2004] (`sq_le_two_mul_determinantalComplexity_permanent_of_charZero`) and
  `determinantalComplexity_permanent_one`; the open content of the conjecture is the strict
  step-by-step increment `dc(perm_n) + 1 ≤ dc(perm_{n+1})`).
* `Cslib.Circuits.Arithmetic.LandsbergRessayreEquivariantConjecture.le_of_hom`: specialization of
  `LandsbergRessayreEquivariantConjecture` to group homomorphisms into `GL_m(K)`.
* `Cslib.Circuits.Arithmetic.sigmaPiSigmaSize_zero`,
  `Cslib.Circuits.Arithmetic.one_le_sigmaPiSigmaSize_of_ne_zero`,
  `Cslib.Circuits.Arithmetic.sigmaPiSigmaSize_le_of_sum_terms`: basic bounds and `DepthThree.Term`
  bridge for `sigmaPiSigmaSize`.

## References

* [B. Grenet, *An upper bound for the permanent versus determinant problem*][Grenet2011]
* [J. M. Landsberg, N. Ressayre, *Permanent v. determinant: An exponential lower bound assuming
  symmetry, and a potential path towards Valiant's conjecture*][LandsbergRessayre2017]
* [T. Mignon, N. Ressayre, *A quadratic bound for the determinant and permanent
  problem*][MignonRessayre2004]
* [A. Shpilka, A. Wigderson, *Depth-3 arithmetic circuits over fields of characteristic
  zero*][ShpilkaWigderson2001]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

/-! ### Renaming invariance, base case, and monotonicity for `dc(perm_n)` -/

/-- Bijective variable renaming preserves `HasDeterminantalRepresentation`. -/
theorem hasDeterminantalRepresentation_rename_iff {K σ τ : Type*} [CommRing K] (e : σ ≃ τ)
    (f : MvPolynomial σ K) (m : ℕ) :
    HasDeterminantalRepresentation (rename e f) m ↔ HasDeterminantalRepresentation f m := by
  constructor
  · rintro ⟨A, hdeg, hdet⟩
    refine ⟨A.map (rename e.symm),
      fun i j => (totalDegree_rename_le _ _).trans (hdeg i j), ?_⟩
    have hmap : (A.map (rename e.symm)).det = rename e.symm A.det := by
      rw [AlgHom.map_det]
      rfl
    rw [hmap, hdet, rename_rename, Equiv.symm_comp_self, rename_id_apply]
  · rintro ⟨A, hdeg, hdet⟩
    refine ⟨A.map (rename e),
      fun i j => (totalDegree_rename_le _ _).trans (hdeg i j), ?_⟩
    rw [← hdet, AlgHom.map_det]
    rfl

/-- Bijective variable renaming preserves `determinantalComplexity`. -/
theorem determinantalComplexity_rename {K σ τ : Type*} [CommRing K] (e : σ ≃ τ)
    (f : MvPolynomial σ K) :
    determinantalComplexity (rename e f) = determinantalComplexity f := by
  apply le_antisymm
  · exact le_determinantalComplexity_iff.2 fun m hm =>
      determinantalComplexity_le ((hasDeterminantalRepresentation_rename_iff e f m).2 hm)
  · exact le_determinantalComplexity_iff.2 fun m hm =>
      determinantalComplexity_le ((hasDeterminantalRepresentation_rename_iff e f m).1 hm)

private theorem genericMatrix_permanent_eq_rename {K : Type*} [CommRing K] (n : ℕ) :
    (genericMatrix K n).permanent =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent := by
  rw [AlgHom.map_permanent, genericMatrix_eq_map_rename]

/-- `dc(perm_1) = 1` over any nontrivial commutative ring. -/
theorem determinantalComplexity_permanent_one {K : Type*} [CommRing K] [Nontrivial K] :
    determinantalComplexity (genericMatrix K 1).permanent = 1 := by
  rw [genericMatrix_permanent_eq_rename, determinantalComplexity_rename]
  have hperm1 : (Matrix.mvPolynomialX (Fin 1) (Fin 1) K).permanent =
      X ((0 : Fin 1), (0 : Fin 1)) := by
    simp only [Matrix.permanent, Finset.univ_unique, Finset.sum_singleton,
      Finset.prod_singleton, Matrix.mvPolynomialX_apply]
    rw [Subsingleton.elim ((default : Equiv.Perm (Fin 1)) (default : Fin 1)) (0 : Fin 1),
      Subsingleton.elim (default : Fin 1) (0 : Fin 1)]
  apply le_antisymm
  · refine determinantalComplexity_le ⟨Matrix.mvPolynomialX (Fin 1) (Fin 1) K, fun _ _ => ?_, ?_⟩
    · exact totalDegree_X_le _
    · rw [Matrix.det_fin_one, Matrix.mvPolynomialX_apply, hperm1]
  · refine le_determinantalComplexity_iff.2 fun m ⟨M, _, hdet⟩ => ?_
    by_contra hlt
    rw [← Nat.cast_one, Nat.cast_le] at hlt
    have hm : m = 0 := by omega
    subst hm
    have h1 : (1 : MvPolynomial (Fin 1 × Fin 1) K) = X ((0 : Fin 1), (0 : Fin 1)) := by
      simpa only [Matrix.det_fin_zero, hperm1] using hdet
    have hev := congrArg (MvPolynomial.eval fun _ : Fin 1 × Fin 1 => (0 : K)) h1
    simp only [map_one, eval_X, one_ne_zero] at hev

/-- Specializing entry `(n, n)` to `1` and the rest of the last row and column to `0` reduces
`perm_{n+1}` to `perm_n`. -/
private theorem aeval_permanent_extend_one {K : Type*} [CommRing K] (n : ℕ) :
    let φ : Fin (n + 1) × Fin (n + 1) → MvPolynomial (Fin n × Fin n) K := fun pq =>
      if h1 : pq.1.val < n then
        if h2 : pq.2.val < n then X (⟨pq.1.val, h1⟩, ⟨pq.2.val, h2⟩) else 0
      else if pq.2 = Fin.last n then 1 else 0
    MvPolynomial.aeval φ (Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) K).permanent =
      (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent := by
  intro φ
  rw [AlgHom.map_permanent]
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have hblk : ((Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) K).map
      (MvPolynomial.aeval φ)).submatrix e e =
      Matrix.fromBlocks (Matrix.mvPolynomialX (Fin n) (Fin n) K) 0 0
        (1 : Matrix (Fin 1) (Fin 1) _) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
        Matrix.fromBlocks_apply₁₁, aeval_X, e, finSumFinEquiv_apply_left, φ,
        Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, aeval_X, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, φ, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.val_natAdd,
        Fin.val_eq_zero, add_zero, lt_self_iff_false]
    · have hne : (finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin 1)) ≠ Fin.last n := by
        intro h
        have hv := congrArg Fin.val h
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_last] at hv
        exact Nat.ne_of_lt j.isLt hv
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, aeval_X, e, finSumFinEquiv_apply_right,
        φ, Fin.val_natAdd, Fin.val_eq_zero, add_zero, lt_self_iff_false, ↓reduceDIte, hne,
        ↓reduceIte]
    · have hj : finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin 1) = Fin.last n := by
        ext
        simp [finSumFinEquiv_apply_right]
      have hij : i = j := Subsingleton.elim i j
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, aeval_X, e, hj, φ, Fin.val_last,
        lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hij]
  have hsub := (Matrix.permanent_submatrix_equiv e
    ((Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) K).map (MvPolynomial.aeval φ))).symm
  have hone : (1 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin n × Fin n) K)).permanent = 1 := by
    simp only [Matrix.permanent, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    rw [Subsingleton.elim ((default : Equiv.Perm (Fin 1)) (default : Fin 1)) (default : Fin 1),
      Matrix.one_apply_eq]
  rw [hsub, hblk, Matrix.permanent_fromBlocks_zero₂₁, hone, mul_one]

/-- **Weak monotonicity of determinantal complexity of the permanent**: over every commutative ring
`K`, `dc(perm_n) ≤ dc(perm_{n+1})`, by specializing entry `(n, n)` to `1` and the rest of the last
row and column to `0`. -/
theorem determinantalComplexity_permanent_mono {K : Type*} [CommRing K] (n : ℕ) :
    determinantalComplexity (genericMatrix K n).permanent ≤
      determinantalComplexity (genericMatrix K (n + 1)).permanent := by
  rw [genericMatrix_permanent_eq_rename n, genericMatrix_permanent_eq_rename (n + 1),
    determinantalComplexity_rename, determinantalComplexity_rename]
  let φ : Fin (n + 1) × Fin (n + 1) → MvPolynomial (Fin n × Fin n) K := fun pq =>
    if h1 : pq.1.val < n then
      if h2 : pq.2.val < n then X (⟨pq.1.val, h1⟩, ⟨pq.2.val, h2⟩) else 0
    else if pq.2 = Fin.last n then 1 else 0
  have hφ : ∀ pq, (φ pq).totalDegree ≤ 1 := by
    intro pq
    dsimp only [φ]
    split_ifs
    · exact totalDegree_X_le _
    · simp
    · simp
    · simp
  obtain ⟨m, ⟨M, hdeg, hdet⟩, hmeq⟩ :=
    exists_hasDeterminantalRepresentation_eq_determinantalComplexity
      (Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) K).permanent
  rw [← hmeq]
  refine determinantalComplexity_le ⟨M.map (MvPolynomial.aeval φ),
    fun i j => (totalDegree_aeval_le hφ (M i j)).trans (hdeg i j), ?_⟩
  exact ((RingHom.map_det (MvPolynomial.aeval φ).toRingHom M).symm).trans (by
    change (MvPolynomial.aeval φ) M.det = _
    rw [hdet, aeval_permanent_extend_one n])

/-! ### Determinantal complexity conjectures -/

/-- **Strict monotonicity of `dc(perm_n)`**, as a hypothesis over algebraically closed fields of
characteristic zero: for every `n ≥ 1`, `dc(perm_n) + 1 ≤ dc(perm_{n+1})`. -/
@[expose] def DeterminantalComplexityPermanentStrictMono : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ), 1 ≤ n →
    determinantalComplexity (genericMatrix K n).permanent + 1 ≤
      determinantalComplexity (genericMatrix K (n + 1)).permanent

/-- Direct inductive consequence of strict monotonicity alone: `n ≤ dc(perm_n)` for all `n ≥ 1`
over every algebraically closed field of characteristic zero.

Note: the conclusion `n ≤ dc(perm_n)` requires no hypothesis and is matched at `n = 2` and strictly
dominated for `n ≥ 3` by Mignon–Ressayre's unconditional quadratic bound `n² ≤ 2 * dc(perm_n)`
[MignonRessayre2004] (`sq_le_two_mul_determinantalComplexity_permanent_of_charZero`, together with
`determinantalComplexity_permanent_one` at `n = 1`); the open content of
`DeterminantalComplexityPermanentStrictMono` is the strict per-step increment
`dc(perm_n) + 1 ≤ dc(perm_{n+1})`. -/
theorem DeterminantalComplexityPermanentStrictMono.linear_le
    (h : DeterminantalComplexityPermanentStrictMono)
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ determinantalComplexity (genericMatrix K n).permanent
  | 0, hn => nomatch hn
  | 1, _ => by rw [determinantalComplexity_permanent_one]; exact le_rfl
  | n + 2, _ => by
    have ih := linear_le h K (n + 1) (by omega)
    have hstep := h K (n + 1) (by omega)
    have hcast : ((n + 2 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) + 1 := by
      norm_cast
    rw [hcast]
    exact (add_le_add ih le_rfl).trans hstep

/-- **Torus-free `S_n × S_n`-equivariant permanent conjecture** (open variant motivated by
[LandsbergRessayre2017], dropping diagonal-torus scaling), as a hypothesis over algebraically
closed fields of characteristic zero: every affine determinantal representation `M` of `perm_n`
(`n ≥ 3`) that is orbit-invariant under independent row and column permutations `(σ, τ) ∈ S_n × S_n`
up to invertible left/right multipliers `A, B ∈ GL_m(K)` has dimension `m ≥ 2ⁿ - 1`.
([LandsbergRessayre2017] proves `edc(perm_n) = C(2n, n) - 1` under the full symmetry group
`G_{perm_n}`, whereas Grenet's `2ⁿ - 1` matrix [Grenet2011] is equivariant under column
permutations and diagonal tori with no nontrivial row permutations.) -/
@[expose] def LandsbergRessayreEquivariantConjecture : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] {n m : ℕ}, 3 ≤ n →
    ∀ M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) K),
      (∀ i j, (M i j).totalDegree ≤ 1) →
      M.det = (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent →
      (∀ σ τ : Equiv.Perm (Fin n), ∃ A B : Matrix (Fin m) (Fin m) K,
        IsUnit A.det ∧ IsUnit B.det ∧
        M.map (MvPolynomial.rename fun pq : Fin n × Fin n => (σ pq.1, τ pq.2)) =
          A.map C * M * B.map C) →
      2 ^ n - 1 ≤ m

/-- `LandsbergRessayreEquivariantConjecture` applies in particular to representations equivariant
via group homomorphisms `ρ₁, ρ₂ : S_n × S_n →* GL_m(K)`. -/
theorem LandsbergRessayreEquivariantConjecture.le_of_hom
    (h : LandsbergRessayreEquivariantConjecture)
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K] {n m : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) K))
    (hdeg : ∀ i j, (M i j).totalDegree ≤ 1)
    (hdet : M.det = (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent)
    (ρ₁ ρ₂ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin m) K)
    (heq : ∀ σ τ : Equiv.Perm (Fin n),
      M.map (MvPolynomial.rename fun pq : Fin n × Fin n => (σ pq.1, τ pq.2)) =
        (ρ₁ (σ, τ) : Matrix (Fin m) (Fin m) K).map C * M *
          (ρ₂ (σ, τ) : Matrix (Fin m) (Fin m) K).map C) :
    2 ^ n - 1 ≤ m :=
  h K hn M hdeg hdet fun σ τ =>
    ⟨ρ₁ (σ, τ), ρ₂ (σ, τ), (ρ₁ (σ, τ)).isUnit.map Matrix.detMonoidHom,
      (ρ₂ (σ, τ)).isUnit.map Matrix.detMonoidHom, heq σ τ⟩

/-! ### Formula and circuit lower bound conjectures for the determinant -/

/-- **Quartic-over-log formula leaf-size lower bound for the determinant**, as a hypothesis over
`ℂ`: every division-free arithmetic formula computing `det_n` has `Ω(n⁴ / log₂ n)` variable
leaves (`Cslib.Circuits.Formula.leafSize`). -/
@[expose] def DeterminantFormulaLeafLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ F : Formula (arithSignature ℂ) (n * n),
      F.eval (arithInterpretationWith ℂ (C : ℂ → MvPolynomial (Fin (n * n)) ℂ)) X =
        (detFamily ℂ).poly n →
      c * (n : ℝ) ^ 4 / Real.logb 2 (n : ℝ) ≤ (F.leafSize : ℝ)

/-- **Superquadratic arithmetic circuit lower bound for the determinant**, as a hypothesis over `ℂ`:
the number of inner (`+` and `×`) gates (`Cslib.Circuits.Circuit.innerSize`) needed to compute
`det_n` is `ω(n²)`. -/
@[expose] def DeterminantCircuitSuperquadratic : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
    ∀ c : Circuit (arithSignature ℂ) (n * n) 1,
      c.polynomial 0 = (detFamily ℂ).poly n →
      C * (n : ℝ) ^ 2 ≤ (c.innerSize : ℝ)

/-! ### Nonhomogeneous depth-3 (`ΣΠΣ`) circuits -/

/-- `p` has a **nonhomogeneous depth-3 (`ΣΠΣ`) representation of size at most `S`**
[ShpilkaWigderson2001] if `p` is a sum of `s` products of affine-linear forms (polynomials of total
degree at most `1`) with product fan-ins `d₀, …, d_{s-1}` satisfying `s + ∑ i, d i ≤ S`. Counting
multiplication fan-ins alongside top fan-in prevents degenerate `s = 1` representations of high
degree. -/
@[expose] def HasSigmaPiSigmaRepresentation {K σ : Type*} [CommRing K]
    (p : MvPolynomial σ K) (S : ℕ) : Prop :=
  ∃ (s : ℕ) (d : Fin s → ℕ) (L : (i : Fin s) → Fin (d i) → MvPolynomial σ K),
    s + (∑ i : Fin s, d i) ≤ S ∧
    (∀ i j, (L i j).totalDegree ≤ 1) ∧
    (∑ i : Fin s, ∏ j : Fin (d i), L i j) = p

/-- **Nonhomogeneous depth-3 (`ΣΠΣ`) circuit size** of a polynomial `p` [ShpilkaWigderson2001]: the
least `S` such that `HasSigmaPiSigmaRepresentation p S` holds. -/
noncomputable def sigmaPiSigmaSize {K σ : Type*} [CommRing K]
    (p : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (S : ℕ) (_ : HasSigmaPiSigmaRepresentation p S), (S : ℕ∞)

/-- Every `ΣΠΣ` representation of size `S` bounds `sigmaPiSigmaSize p` above by `S`. -/
theorem sigmaPiSigmaSize_le {K σ : Type*} [CommRing K] {p : MvPolynomial σ K} {S : ℕ}
    (h : HasSigmaPiSigmaRepresentation p S) : sigmaPiSigmaSize p ≤ S :=
  iInf₂_le S h

/-- `k ≤ sigmaPiSigmaSize p` holds iff every `ΣΠΣ` representation of `p` has size at least `k`. -/
theorem le_sigmaPiSigmaSize_iff {K σ : Type*} [CommRing K] {p : MvPolynomial σ K} {k : ℕ∞} :
    k ≤ sigmaPiSigmaSize p ↔ ∀ S : ℕ, HasSigmaPiSigmaRepresentation p S → k ≤ S :=
  le_iInf₂_iff

/-- The zero polynomial has `sigmaPiSigmaSize 0 = 0` (via the empty sum `s = 0`). -/
@[simp] theorem sigmaPiSigmaSize_zero {K σ : Type*} [CommRing K] :
    sigmaPiSigmaSize (0 : MvPolynomial σ K) = 0 := by
  refine le_antisymm ?_ zero_le
  simpa only [Nat.cast_zero] using
    sigmaPiSigmaSize_le (S := 0) ⟨0, Fin.elim0, fun i => i.elim0, by simp,
      fun i => i.elim0, by simp⟩

/-- Every nonzero polynomial has `1 ≤ sigmaPiSigmaSize p` (size `0` forces `s = 0` and sum `0`). -/
theorem one_le_sigmaPiSigmaSize_of_ne_zero {K σ : Type*} [CommRing K] {p : MvPolynomial σ K}
    (hp : p ≠ 0) : (1 : ℕ∞) ≤ sigmaPiSigmaSize p := by
  refine le_sigmaPiSigmaSize_iff.2 fun S ⟨s, d, L, hS, _, heq⟩ => ?_
  by_contra hlt
  rw [← Nat.cast_one, Nat.cast_le] at hlt
  have hS0 : S = 0 := by omega
  have hs0 : s = 0 := by omega
  subst hs0
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
  exact hp heq.symm

/-- Any sum of `s` `DepthThree.Term`s of degree `d` yields `sigmaPiSigmaSize ≤ s + s * d`. -/
theorem sigmaPiSigmaSize_le_of_sum_terms {K σ : Type*} [CommRing K] [Fintype σ] {s d : ℕ}
    (ts : Fin s → DepthThree.Term K σ d) :
    sigmaPiSigmaSize (∑ i : Fin s, (ts i).polynomial) ≤ (s + s * d : ℕ) := by
  refine sigmaPiSigmaSize_le ⟨s, fun _ => d, fun i j =>
    ∑ v, (ts i).coefficients j v • X v + C ((ts i).constants j), ?_, fun i j => ?_, rfl⟩
  · simp
  · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine totalDegree_finsetSum_le fun v _ => ?_
    rw [smul_eq_C_mul]
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_le])

/-- **Exponential nonhomogeneous depth-3 (`ΣΠΣ`) size lower bound for the permanent**, as a
hypothesis over fields of characteristic zero [ShpilkaWigderson2001]:
`sigmaPiSigmaSize (genericMatrix K n).permanent ≥ 2 ^ (n / c)` for some constant `c > 0` and all
`n ≥ c`. -/
@[expose] def NonhomogeneousDepthThreeExpPermanent : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], ∃ c : ℕ, 0 < c ∧ ∀ n ≥ c,
    ((2 ^ (n / c) : ℕ) : ℕ∞) ≤ sigmaPiSigmaSize (genericMatrix K n).permanent

end Cslib.Circuits.Arithmetic
