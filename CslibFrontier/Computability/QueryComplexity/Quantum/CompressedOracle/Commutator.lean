/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.TableRegister
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal sums, controlled operators, and the first-hit measurement

The commutator bound of [Don, Fehr, Majenz, Schaffner][DonFehrMajenzSchaffner2022], local part.
Operators are matrices acting through `Matrix.toEuclideanLin`, and an operator bound is stated
pointwise: `NormBound A c` says `‖A φ‖ ≤ c ‖φ‖` for every vector `φ`. Nothing in this file mentions
the database; `Database.lean` applies it to the compressed oracle.

* **Controlled operators.** `controlled A = ∑ k, |k⟩⟨k| ⊗ A k`, with the control first, is
  Mathlib's `Matrix.blockDiagonal` with the factors swapped (`controlled_submatrix_swap`), and
  `Cslib.Quantum.TableRegister.ctrl`, the control by a table, is the same with the control second
  (`Cslib.Quantum.CompressedOracle.ctrl_eq_controlled_submatrix_swap`). Controlled operators
  multiply, subtract and tensor block by block.

* **Lemma 2.1.** Operators with pairwise orthogonal images and pairwise orthogonal supports
  (`(A i)ᴴ * A j = 0` and `A i * (A j)ᴴ = 0` for `i ≠ j`) have a sum bounded by the largest of
  their bounds (`Cslib.Quantum.CompressedOracle.NormBound.sum_of_orthogonal`,
  `Cslib.Quantum.CompressedOracle.NormBound.add_of_orthogonal`).
* **Corollary 2.2.** A controlled operator `∑ k, |k⟩⟨k| ⊗ A k` is bounded by the bound of its
  blocks (`Cslib.Quantum.CompressedOracle.normBound_controlled`).
* **Lemma 3.4.** Let `hit x b` say that the basis state `b` *hits* the address `x`, for addresses in
  a finite linear order. The first-hit measurement has the outcome `some ξ` when `ξ` is the first
  address hit, and `none` when none is; its projectors are diagonal. Purify it with unitaries
  `U ξ` on an extra register: `M = ∑ ξ, Σ ξ ⊗ U ξ`. If an operator `O` commutes with the hit
  projectors `Π ξ` of every address but `x`, then
  `‖[O ⊗ 1, M]‖ ≤ 3 ‖[O, Π x]‖ + ‖[O, Σ none]‖`
  (`Cslib.Quantum.CompressedOracle.normBound_commutator_purifiedMeas`). The proof follows the
  blocks of the paper's §3.2: the block of the outcome `x` gives one `‖[O, Π x]‖`, and the blocks
  `N_ξ = Σ ξ O Δ ξ` of the later outcomes, with their adjoint-side counterparts, give one each.
  Here the sum over the later outcomes is factored exactly as `(Π̄ x [O, Π x] ⊗ 1) G`, with `G` a
  controlled contraction, which gives the bound of the paper's appeal to Lemma 2.1.
* **The sum-of-squares form.** If the `U ξ` send a fixed vector to orthonormal vectors, then
  `∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (3 ‖[O, Π x]‖ + ‖[O, Σ none]‖)² ‖φ‖²`
  (`Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_outcomeProj_le`); with the
  transpositions `none ↔ ξ` of `Option X` it holds with no purifying register at all
  (`Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_outcomeProj_le'`).
* **A measurement that ignores the control.** If every block `A k` of a controlled operator almost
  commutes with a purified first-hit measurement, so does `controlled A`, against the measurement of
  the same hit predicate lifted to `κ × ι`
  (`Cslib.Quantum.CompressedOracle.normBound_commutator_controlled_purifiedMeas`): the controlled
  step of the paper's Theorem 3.1.
* **No hit off one address.** `Σ none = (1 - Π x) N`, for `N` the projector onto *no hit off `x`*
  (`Cslib.Quantum.CompressedOracle.noHitProj_eq_mul`); so an operator that commutes with `N` has
  `‖[O, Σ none]‖ ≤ ‖[O, Π x]‖` (`Cslib.Quantum.CompressedOracle.normBound_commutator_noHitProj`),
  the step from the paper's Lemma 3.3 (b) to Lemma 3.3 (c).

## Main definitions

* `Cslib.Quantum.CompressedOracle.NormBound`: the pointwise operator bound `‖A φ‖ ≤ c ‖φ‖`.
* `Cslib.Quantum.CompressedOracle.controlled`: the block-diagonal operator `∑ k, |k⟩⟨k| ⊗ A k`.
* `Cslib.Quantum.CompressedOracle.hitProj`, `Cslib.Quantum.CompressedOracle.firstHitProj`,
  `Cslib.Quantum.CompressedOracle.noHitProj`, `Cslib.Quantum.CompressedOracle.outcomeProj`: the
  projectors `Π x`, `Σ ξ`, `Σ none` of a hit predicate.
* `Cslib.Quantum.CompressedOracle.firstHit`: the first address hit by a basis state.
* `Cslib.Quantum.CompressedOracle.purifiedMeas`: the purified first-hit measurement
  `∑ ξ, Σ ξ ⊗ U ξ`.
* `Cslib.Quantum.CompressedOracle.noHitOffProj`: the projector onto *no hit off `x`*.

## Main results

* `Cslib.Quantum.CompressedOracle.controlled_submatrix_swap`,
  `Cslib.Quantum.CompressedOracle.ctrl_eq_controlled_submatrix_swap`: `controlled` against
  Mathlib's `Matrix.blockDiagonal` and `Cslib.Quantum.TableRegister.ctrl`.
* `Cslib.Quantum.CompressedOracle.controlled_mul_controlled`,
  `Cslib.Quantum.CompressedOracle.controlled_sub_controlled`,
  `Cslib.Quantum.CompressedOracle.controlled_kronecker_one`,
  `Cslib.Quantum.CompressedOracle.controlled_diagonal`: controlled operators block by block.
* `Cslib.Quantum.CompressedOracle.mul_diagonal_eq_diagonal_mul_of_apply_ne_zero`: when a matrix
  commutes with a diagonal one.
* `Cslib.Quantum.CompressedOracle.NormBound.sum_of_orthogonal`: Lemma 2.1, for a finite family.
* `Cslib.Quantum.CompressedOracle.normBound_controlled`: Corollary 2.2.
* `Cslib.Quantum.CompressedOracle.NormBound.submatrix`: reindexing keeps a bound.
* `Cslib.Quantum.CompressedOracle.normBound_vecMulVec_sub_vecMulVec`: the bound `‖w‖ ‖r‖` for
  `|w⟩⟨r| - |r⟩⟨w|` with `w ⊥ r`, the case of the paper's eq. (1) that Lemma 3.3 uses.
* `Cslib.Quantum.CompressedOracle.normBound_commutator_purifiedMeas`: Lemma 3.4.
* `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_outcomeProj_le`,
  `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_outcomeProj_le'`: the sum-of-squares
  form; `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_outcomeProj_le_of_normBound`
  derives it from any bound on `[O ⊗ 1, M]`.
* `Cslib.Quantum.CompressedOracle.normBound_commutator_controlled_purifiedMeas`: the controlled
  step of Theorem 3.1.
* `Cslib.Quantum.CompressedOracle.noHitProj_eq_mul`,
  `Cslib.Quantum.CompressedOracle.normBound_commutator_noHitProj`: from `Π x` to `Σ none`.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Pointwise operator bounds -/

/-- The operator `A` has norm at most `c`, in pointwise form: `‖A φ‖ ≤ c ‖φ‖` for every `φ`. -/
def NormBound (A : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℂ ι, ‖A.toEuclideanLin φ‖ ≤ c * ‖φ‖

theorem inner_toEuclideanLin_left (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- A unitary matrix preserves norms. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) : ‖U.toEuclideanLin φ‖ = ‖φ‖ := by
  have h : ⟪U.toEuclideanLin φ, U.toEuclideanLin φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hU, Matrix.toLpLin_one, LinearMap.id_apply]
  have h2 : ‖U.toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

private theorem le_mul_of_sq_le {x y c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ c ^ 2 * y ^ 2) : x ≤ c * y := by
  rw [← mul_pow] at h
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg hc hy) two_ne_zero).mp h

namespace NormBound

variable {A B : Matrix ι ι ℂ} {a b c : ℝ}

/-- A negative bound holds only on the zero space. -/
theorem isEmpty_of_neg (h : NormBound A c) (hc : c < 0) : IsEmpty ι := by
  refine ⟨fun i => ?_⟩
  have h1 := h (EuclideanSpace.single i 1)
  have hn : ‖(EuclideanSpace.single i (1 : ℂ))‖ = 1 := by simp
  rw [hn, mul_one] at h1
  linarith [norm_nonneg (A.toEuclideanLin (EuclideanSpace.single i 1))]

theorem of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) (c : ℝ) : NormBound A c := fun φ => by
  have hφ : φ = 0 := by
    ext i
    exact isEmptyElim i
  simp [hφ]

theorem mono (h : NormBound A a) (hab : a ≤ b) : NormBound A b := fun φ =>
  (h φ).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg φ))

theorem add (hA : NormBound A a) (hB : NormBound B b) : NormBound (A + B) (a + b) := fun φ => by
  rw [map_add, LinearMap.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA φ) (hB φ))

theorem neg (hA : NormBound A a) : NormBound (-A) a := fun φ => by
  rw [map_neg, LinearMap.neg_apply, norm_neg]
  exact hA φ

theorem sub (hA : NormBound A a) (hB : NormBound B b) : NormBound (A - B) (a + b) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem mul (hA : NormBound A a) (hB : NormBound B b) : NormBound (A * B) (a * b) := by
  rcases lt_or_ge a 0 with ha | ha
  · have := hA.isEmpty_of_neg ha
    exact of_isEmpty _ _
  intro φ
  rw [toEuclideanLin_mul_apply, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB φ) ha)

/-- The squared form of a bound. -/
theorem norm_sq_le (h : NormBound A c) (φ : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h φ) 2

end NormBound

theorem normBound_zero {c : ℝ} (hc : 0 ≤ c) : NormBound (0 : Matrix ι ι ℂ) c := fun φ => by
  simp only [map_zero, LinearMap.zero_apply, norm_zero]
  exact mul_nonneg hc (norm_nonneg φ)

theorem normBound_of_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    NormBound U 1 := fun φ => by
  rw [norm_toEuclideanLin_of_mem_unitaryGroup hU, one_mul]

theorem normBound_one : NormBound (1 : Matrix ι ι ℂ) 1 :=
  normBound_of_mem_unitaryGroup (one_mem _)

/-- A diagonal matrix with entries of modulus at most `1` is a contraction. -/
theorem normBound_diagonal {d : ι → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) : NormBound (diagonal d) 1 :=
  fun φ => by
    refine le_mul_of_sq_le (norm_nonneg _) zero_le_one (norm_nonneg _) ?_
    rw [one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_le_sum fun i _ => ?_
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hd i))

/-- A diagonal `0`/`1` matrix is a contraction. -/
theorem normBound_diagonal_ite (p : ι → Prop) [DecidablePred p] :
    NormBound (diagonal fun i => if p i then (1 : ℂ) else 0) 1 :=
  normBound_diagonal fun i => by split_ifs <;> simp

/-! ### Tensor products and controlled operators -/

/-- The slice `φ(k, ·)` of a vector on a product space. -/
private def row (φ : EuclideanSpace ℂ (κ × ι)) (k : κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => φ.ofLp (k, i)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_sq_eq_sum_row (φ : EuclideanSpace ℂ (κ × ι)) :
    ‖φ‖ ^ 2 = ∑ k, ‖row φ k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, row]

/-- The **controlled operator** `∑ k, |k⟩⟨k| ⊗ A k`: block diagonal, with the control `k` first.
It is Mathlib's `Matrix.blockDiagonal`, which puts the control second, with the factors swapped
(`controlled_submatrix_swap`); `Cslib.Quantum.TableRegister.ctrl` is `blockDiagonal` for a control
by a table (`ctrl_eq_controlled_submatrix_swap`). -/
def controlled (A : κ → Matrix ι ι ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  (blockDiagonal A).submatrix Prod.swap Prod.swap

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
@[simp] theorem controlled_apply (A : κ → Matrix ι ι ℂ) (i j : κ × ι) :
    controlled A i j = if i.1 = j.1 then A i.1 i.2 j.2 else 0 :=
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Swapping the factors back gives Mathlib's `blockDiagonal`, with the control second. -/
theorem controlled_submatrix_swap (A : κ → Matrix ι ι ℂ) :
    (controlled A).submatrix Prod.swap Prod.swap = blockDiagonal A :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The controlled operator is `∑ k, |k⟩⟨k| ⊗ A k`. -/
theorem controlled_eq_sum (A : κ → Matrix ι ι ℂ) :
    controlled A = ∑ k, Matrix.single k k 1 ⊗ₖ A k := by
  ext ⟨k, i⟩ ⟨k', i'⟩
  simp only [controlled_apply, Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
  by_cases h : k = k'
  · subst h
    simp
  · simp only [h, ite_false]
    refine (sum_eq_zero fun x _ => ?_).symm
    split_ifs with hx
    · exact absurd (hx.1.symm.trans hx.2) h
    · exact zero_mul _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- `1 ⊗ A` is controlled in the trivial way: Mathlib's `Matrix.one_kronecker`. -/
theorem one_kronecker_eq_controlled (A : Matrix ι ι ℂ) :
    (1 : Matrix κ κ ℂ) ⊗ₖ A = controlled fun _ => A := by
  rw [Matrix.one_kronecker]
  rfl

omit [DecidableEq ι] in
theorem controlled_mul_controlled (A B : κ → Matrix ι ι ℂ) :
    controlled A * controlled B = controlled fun k => A k * B k := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, controlled_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  by_cases hk : k = k'
  · subst hk
    simp
  · simp only [hk, ite_false]
    refine sum_eq_zero fun k'' _ => sum_eq_zero fun i'' _ => ?_
    split_ifs <;> simp_all

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem controlled_sub_controlled (A B : κ → Matrix ι ι ℂ) :
    controlled A - controlled B = controlled fun k => A k - B k := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [Matrix.sub_apply, controlled_apply]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
/-- A controlled diagonal operator is diagonal. -/
theorem controlled_diagonal (g : κ → ι → ℂ) :
    controlled (fun k => diagonal (g k)) = diagonal fun p : κ × ι => g p.1 p.2 := by
  ext ⟨k, i⟩ ⟨k', i'⟩
  simp only [controlled_apply, diagonal_apply, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    simp
  · simp [hk]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- `(∑ k, |k⟩⟨k| ⊗ A k) ⊗ 1 = ∑ k, |k⟩⟨k| ⊗ (A k ⊗ 1)`, up to the associator. -/
theorem controlled_kronecker_one {P : Type*} [DecidableEq P] (A : κ → Matrix ι ι ℂ) :
    controlled A ⊗ₖ (1 : Matrix P P ℂ) =
      (controlled fun k => A k ⊗ₖ (1 : Matrix P P ℂ)).submatrix (Equiv.prodAssoc κ ι P)
        (Equiv.prodAssoc κ ι P) := by
  ext ⟨⟨k, i⟩, p⟩ ⟨⟨k', j⟩, q⟩
  simp only [kronecker_apply, controlled_apply, submatrix_apply, Equiv.prodAssoc_apply, ite_mul,
    zero_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **The bridge to the table register**: `Cslib.Quantum.TableRegister.ctrl` is the controlled
operator with the factors swapped. -/
theorem ctrl_eq_controlled_submatrix_swap {X : Type*} [Fintype X] {W : X → Type*}
    [∀ x, DecidableEq (W x)] (K : TableRegister.Table W → Matrix ι ι ℂ) :
    TableRegister.ctrl K = (controlled K).submatrix Prod.swap Prod.swap :=
  rfl

/-- A matrix commutes with `diagonal d` if `d` takes the same value at the two ends of each of its
nonzero entries. -/
theorem mul_diagonal_eq_diagonal_mul_of_apply_ne_zero {O : Matrix ι ι ℂ} {d : ι → ℂ}
    (h : ∀ i j, O i j ≠ 0 → d i = d j) : O * diagonal d = diagonal d * O := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hO : O i j = 0
  · simp [hO]
  · rw [h i j hO, mul_comm]

/-- **Reindexing along an equivalence preserves a bound.** -/
theorem NormBound.submatrix {A : Matrix ι ι ℂ} {c : ℝ} (h : NormBound A c) (e : κ ≃ ι) :
    NormBound (A.submatrix e e) c := by
  intro v
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (v.ofLp ∘ e.symm)
  have hnorm (u : ι → ℂ) : ‖(WithLp.toLp 2 (u ∘ e) : EuclideanSpace ℂ κ)‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
    simp only [EuclideanSpace.norm_eq, Function.comp_apply]
    congr 1
    exact e.sum_comp fun i => ‖u i‖ ^ 2
  have hv : ‖v‖ = ‖w‖ := by
    simpa [w, Function.comp_def] using hnorm (v.ofLp ∘ e.symm)
  rw [Matrix.toLpLin_apply, submatrix_mulVec_equiv, hnorm, hv]
  exact h w

/-- **Corollary 2.2.** A controlled operator is bounded by the common bound of its blocks. -/
theorem normBound_controlled {A : κ → Matrix ι ι ℂ} {c : ℝ} (h : ∀ k, NormBound (A k) c) :
    NormBound (controlled A) c := by
  rcases lt_or_ge c 0 with hc | hc
  · rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
    · exact NormBound.of_isEmpty _ _
    · have := (h k).isEmpty_of_neg hc
      exact NormBound.of_isEmpty _ _
  intro φ
  have hrow (k : κ) : row ((controlled A).toEuclideanLin φ) k = (A k).toEuclideanLin (row φ k) := by
    ext i
    simp only [row, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
      Fintype.sum_prod_type, controlled_apply, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero,
      sum_ite_eq, mem_univ, ite_true]
  refine le_mul_of_sq_le (norm_nonneg _) hc (norm_nonneg _) ?_
  rw [norm_sq_eq_sum_row, norm_sq_eq_sum_row φ, mul_sum]
  exact sum_le_sum fun k _ => by rw [hrow]; exact (h k).norm_sq_le _

namespace NormBound

variable {A B : Matrix ι ι ℂ} {a b c : ℝ}

theorem one_kronecker (h : NormBound A c) : NormBound ((1 : Matrix κ κ ℂ) ⊗ₖ A) c := by
  rw [one_kronecker_eq_controlled]
  exact normBound_controlled fun _ => h

theorem kronecker_one (h : NormBound A c) : NormBound (A ⊗ₖ (1 : Matrix κ κ ℂ)) c := by
  rw [Matrix.kronecker_one, ← controlled_submatrix_swap]
  exact (normBound_controlled fun _ => h).submatrix (Equiv.prodComm ι κ)

theorem kronecker {B : Matrix κ κ ℂ} (hA : NormBound A a) (hB : NormBound B b) :
    NormBound (A ⊗ₖ B) (a * b) := by
  have h : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [h]
  exact hA.kronecker_one.mul hB.one_kronecker

end NormBound

/-! ### Lemma 2.1: orthogonal images and orthogonal supports -/

/-- Pythagoras for a pairwise orthogonal finite family. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero {N E : Type*} [Fintype N] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : N → E) (h : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i (fun j _ hji => h (Ne.symm hji)) (by simp),
    inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- **Lemma 2.1**, for a finite family: operators with pairwise orthogonal images
(`(A i)ᴴ * A j = 0`) and pairwise orthogonal supports (`A i * (A j)ᴴ = 0`) have a sum bounded by
their common bound. -/
theorem NormBound.sum_of_orthogonal {N : Type*} [Fintype N] {A : N → Matrix ι ι ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i, NormBound (A i) c)
    (himg : Pairwise fun i j => (A i)ᴴ * A j = 0)
    (hsupp : Pairwise fun i j => A i * (A j)ᴴ = 0) :
    NormBound (∑ i, A i) c := by
  intro φ
  -- `K i` is the support of `A i`, and `ψ i` the projection of `φ` onto it.
  set K : N → Submodule ℂ (EuclideanSpace ℂ ι) := fun i => LinearMap.range (A i)ᴴ.toEuclideanLin
  set ψ : N → EuclideanSpace ℂ ι := fun i => (K i).starProjection φ
  have hker (i : N) (v : EuclideanSpace ℂ ι) (hv : v ∈ (K i)ᗮ) : (A i).toEuclideanLin v = 0 := by
    have h0 : ⟪(A i).toEuclideanLin v, (A i).toEuclideanLin v⟫_ℂ = 0 := by
      rw [inner_toEuclideanLin_left]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hv
    exact inner_self_eq_zero.mp h0
  have happ (i : N) : (A i).toEuclideanLin φ = (A i).toEuclideanLin (ψ i) := by
    have h := hker i _ ((K i).sub_starProjection_mem_orthogonal φ)
    rwa [map_sub, sub_eq_zero] at h
  have himg' : Pairwise fun i j =>
      ⟪(A i).toEuclideanLin φ, (A j).toEuclideanLin φ⟫_ℂ = 0 := by
    intro i j hij
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, himg hij, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hψ : Pairwise fun i j => ⟪ψ i, ψ j⟫_ℂ = 0 := by
    intro i j hij
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ((K i).starProjection_apply_mem φ)
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp ((K j).starProjection_apply_mem φ)
    simp only [ψ]
    rw [← hu, ← hw, inner_toEuclideanLin_left, conjTranspose_conjTranspose,
      ← toEuclideanLin_mul_apply, hsupp hij, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hbessel : ∑ i, ‖ψ i‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have horth : ⟪∑ i, ψ i, φ - ∑ i, ψ i⟫_ℂ = 0 := by
      rw [sum_inner]
      refine sum_eq_zero fun j _ => ?_
      rw [inner_sub_right, inner_sum,
        sum_eq_single j (fun i _ hij => hψ (Ne.symm hij)) (by simp), ← inner_sub_right,
        ← inner_conj_symm,
        (K j).starProjection_inner_eq_zero φ (ψ j) ((K j).starProjection_apply_mem φ), map_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [add_sub_cancel] at h
    rw [← norm_sum_sq_of_pairwise_inner_eq_zero ψ hψ, sq, sq, h]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  refine le_mul_of_sq_le (norm_nonneg _) hc (norm_nonneg _) ?_
  rw [map_sum, LinearMap.sum_apply, norm_sum_sq_of_pairwise_inner_eq_zero _ himg']
  calc ∑ i, ‖(A i).toEuclideanLin φ‖ ^ 2 = ∑ i, ‖(A i).toEuclideanLin (ψ i)‖ ^ 2 :=
        sum_congr rfl fun i _ => by rw [happ i]
    _ ≤ ∑ i, c ^ 2 * ‖ψ i‖ ^ 2 := sum_le_sum fun i _ => (hA i).norm_sq_le _
    _ = c ^ 2 * ∑ i, ‖ψ i‖ ^ 2 := (mul_sum _ _ _).symm
    _ ≤ c ^ 2 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg c)

/-- **Lemma 2.1.** Two operators with orthogonal images (`Aᴴ * B = 0`) and orthogonal supports
(`A * Bᴴ = 0`) have a sum bounded by the larger of their bounds. -/
theorem NormBound.add_of_orthogonal {A B : Matrix ι ι ℂ} {a b : ℝ} (hA : NormBound A a)
    (hB : NormBound B b) (himg : Aᴴ * B = 0) (hsupp : A * Bᴴ = 0) :
    NormBound (A + B) (max a b) := by
  rcases lt_or_ge (max a b) 0 with hm | hm
  · have := hA.isEmpty_of_neg (lt_of_le_of_lt (le_max_left a b) hm)
    exact NormBound.of_isEmpty _ _
  have himg' : Bᴴ * A = 0 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose himg
  have hsupp' : B * Aᴴ = 0 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose hsupp
  have h := NormBound.sum_of_orthogonal (A := fun i : Bool => if i then A else B) hm
    (fun i => by
      cases i
      · exact hB.mono (le_max_right a b)
      · exact hA.mono (le_max_left a b))
    (by
      intro i j hij
      cases i <;> cases j <;> simp_all)
    (by
      intro i j hij
      cases i <;> cases j <;> simp_all)
  simpa [Fintype.sum_bool] using h

/-- A rank-one operator `|u⟩⟨v|` applied to `φ`. -/
theorem vecMulVec_toEuclideanLin (u v φ : EuclideanSpace ℂ ι) :
    (vecMulVec u.ofLp (star v.ofLp)).toEuclideanLin φ = ⟪v, φ⟫_ℂ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, vecMulVec_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    Pi.star_apply, sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- The rank-one operator `|u⟩⟨v|` has norm at most `‖u‖ ‖v‖`. -/
theorem normBound_vecMulVec (u v : EuclideanSpace ℂ ι) :
    NormBound (vecMulVec u.ofLp (star v.ofLp)) (‖u‖ * ‖v‖) := fun φ => by
  rw [vecMulVec_toEuclideanLin, norm_smul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm v φ) (norm_nonneg u)

omit [DecidableEq ι] in
private theorem star_dotProduct_eq_inner (u v : EuclideanSpace ℂ ι) :
    star u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- **The paper's eq. (1), for orthogonal vectors**: if `w ⊥ r`, then `|w⟩⟨r| - |r⟩⟨w|` has norm at
most `‖w‖ ‖r‖`. It follows from Lemma 2.1. -/
theorem normBound_vecMulVec_sub_vecMulVec (w r : EuclideanSpace ℂ ι) (h : ⟪w, r⟫_ℂ = 0) :
    NormBound (vecMulVec w.ofLp (star r.ofLp) - vecMulVec r.ofLp (star w.ofLp)) (‖w‖ * ‖r‖) := by
  have h' : ⟪r, w⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  have hsum := (normBound_vecMulVec w r).add_of_orthogonal (normBound_vecMulVec r w).neg ?_ ?_
  · rw [sub_eq_add_neg]
    rwa [mul_comm ‖r‖ ‖w‖, max_self] at hsum
  · rw [conjTranspose_vecMulVec, star_star, mul_neg, vecMulVec_mul_vecMulVec,
      star_dotProduct_eq_inner, h, zero_smul, neg_eq_zero]
    ext i j
    simp
  · rw [conjTranspose_neg, conjTranspose_vecMulVec, star_star, mul_neg, vecMulVec_mul_vecMulVec,
      star_dotProduct_eq_inner, h', zero_smul, neg_eq_zero]
    ext i j
    simp

/-! ### The first-hit measurement -/

section Measurement

variable {β X P : Type*} [Fintype β] [DecidableEq β] [Fintype X] [LinearOrder X]
  [Fintype P] [DecidableEq P] (hit : X → β → Prop) [∀ x b, Decidable (hit x b)]

/-- The projector `Π x` onto the basis states that hit the address `x`. -/
def hitProj (x : X) : Matrix β β ℂ :=
  diagonal fun b => if hit x b then 1 else 0

/-- The projector `Σ ξ` onto the basis states whose first hit is the address `ξ`. -/
def firstHitProj (ξ : X) : Matrix β β ℂ :=
  diagonal fun b => if hit ξ b ∧ ∀ ξ' < ξ, ¬ hit ξ' b then 1 else 0

/-- The projector `Σ none` onto the basis states that hit no address. -/
def noHitProj : Matrix β β ℂ :=
  diagonal fun b => if ∀ ξ, ¬ hit ξ b then 1 else 0

/-- The projectors of the first-hit measurement: `Σ (some ξ) = firstHitProj ξ` and
`Σ none = noHitProj`. -/
def outcomeProj : Option X → Matrix β β ℂ
  | none => noHitProj hit
  | some ξ => firstHitProj hit ξ

/-- The **purified first-hit measurement** `M = ∑ ξ, Σ ξ ⊗ U ξ`, for unitaries `U ξ` on a
purifying register `P`. -/
def purifiedMeas (U : Option X → Matrix P P ℂ) : Matrix (β × P) (β × P) ℂ :=
  ∑ ξ, outcomeProj hit ξ ⊗ₖ U ξ

/-- The first address that the basis state `b` hits, or `none` if it hits none. -/
def firstHit (b : β) : Option X :=
  if h : ∃ ξ, hit ξ b then
    some ((univ.filter (hit · b)).min' (by
      obtain ⟨ξ, hξ⟩ := h
      exact ⟨ξ, mem_filter.mpr ⟨mem_univ _, hξ⟩⟩))
  else none

variable {hit}

omit [Fintype β] [DecidableEq β] in
private theorem hit_min' {b : β} (hne : (univ.filter (hit · b)).Nonempty) :
    hit ((univ.filter (hit · b)).min' hne) b :=
  (mem_filter.mp (min'_mem _ hne)).2

omit [Fintype β] [DecidableEq β] in
theorem firstHit_eq_some_iff {b : β} {ξ : X} :
    firstHit hit b = some ξ ↔ hit ξ b ∧ ∀ ξ' < ξ, ¬ hit ξ' b := by
  unfold firstHit
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hit_min' _, fun ξ' hlt hξ' => ?_⟩
      exact absurd (min'_le _ ξ' (mem_filter.mpr ⟨mem_univ _, hξ'⟩)) (not_le.mpr hlt)
    · rintro ⟨hξ, hmin⟩
      refine le_antisymm (min'_le _ ξ (mem_filter.mpr ⟨mem_univ _, hξ⟩)) ?_
      by_contra hlt
      exact hmin _ (not_le.mp hlt) (hit_min' _)
  · simp only [false_iff, not_and]
    exact fun hξ _ => h ⟨ξ, hξ⟩

omit [Fintype β] [DecidableEq β] in
theorem firstHit_eq_none_iff {b : β} : firstHit hit b = none ↔ ∀ ξ, ¬ hit ξ b := by
  unfold firstHit
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simpa using h

omit [Fintype β] [DecidableEq β] in
/-- If `b'` hits the same addresses under `hit'` as `b` under `hit`, their first hits agree. -/
theorem firstHit_eq_of_iff {β' : Type*} {hit' : X → β' → Prop} [∀ x b, Decidable (hit' x b)]
    {b : β} {b' : β'} (h : ∀ ξ, hit' ξ b' ↔ hit ξ b) : firstHit hit' b' = firstHit hit b := by
  cases hb : firstHit hit b with
  | none =>
    rw [firstHit_eq_none_iff] at hb ⊢
    exact fun ξ hξ => hb ξ ((h ξ).mp hξ)
  | some ξ =>
    rw [firstHit_eq_some_iff] at hb ⊢
    exact ⟨(h ξ).mpr hb.1, fun ξ' hlt hξ' => hb.2 ξ' hlt ((h ξ').mp hξ')⟩

omit [Fintype β] [DecidableEq β] in
/-- The first hit depends only on which addresses are hit. -/
theorem firstHit_congr {b b' : β} (h : ∀ ξ, hit ξ b ↔ hit ξ b') :
    firstHit hit b = firstHit hit b' :=
  firstHit_eq_of_iff h

omit [Fintype β] in
variable (hit) in
/-- The projector of the outcome `ξ` is the indicator of `firstHit hit b = ξ`. -/
theorem outcomeProj_eq (ξ : Option X) :
    outcomeProj hit ξ = diagonal fun b => if firstHit hit b = ξ then 1 else 0 := by
  cases ξ with
  | none =>
    simp only [outcomeProj, noHitProj]
    congr 1
    funext b
    exact if_congr firstHit_eq_none_iff.symm rfl rfl
  | some ξ =>
    simp only [outcomeProj, firstHitProj]
    congr 1
    funext b
    exact if_congr firstHit_eq_some_iff.symm rfl rfl

omit [Fintype β] [Fintype P] [DecidableEq P] in
variable (hit) in
/-- The purified measurement is the controlled operator `∑ b, |b⟩⟨b| ⊗ U (firstHit b)`. -/
theorem purifiedMeas_eq_controlled (U : Option X → Matrix P P ℂ) :
    purifiedMeas hit U = controlled fun b => U (firstHit hit b) := by
  ext ⟨b, p⟩ ⟨b', p'⟩
  simp only [purifiedMeas, Matrix.sum_apply, kronecker_apply, outcomeProj_eq, diagonal_apply,
    controlled_apply]
  split_ifs with hbb
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  · simp

private theorem kronecker_one_mul_controlled (A : Matrix β β ℂ) (W : β → Matrix P P ℂ) :
    (A ⊗ₖ (1 : Matrix P P ℂ)) * controlled W = Matrix.of fun i j => A i.1 j.1 * W j.1 i.2 j.2 := by
  ext ⟨b, p⟩ ⟨b', p'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    controlled_apply, Matrix.of_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]

private theorem controlled_mul_kronecker_one (A : Matrix β β ℂ) (W : β → Matrix P P ℂ) :
    controlled W * (A ⊗ₖ (1 : Matrix P P ℂ)) = Matrix.of fun i j => W i.1 i.2 j.2 * A i.1 j.1 := by
  ext ⟨b, p⟩ ⟨b', p'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    controlled_apply, Matrix.of_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]

/-- The first address other than `x` that `b` hits. -/
private def firstHitOff (x : X) (b : β) : Option X :=
  firstHit (fun η b => η ≠ x ∧ hit η b) b

omit [Fintype β] [DecidableEq β] in
private theorem firstHitOff_ne (x : X) (b : β) : firstHitOff (hit := hit) x b ≠ some x := by
  intro h
  rw [firstHitOff, firstHit_eq_some_iff] at h
  exact h.1.1 rfl

omit [Fintype β] [DecidableEq β] in
private theorem forall_not_hit_iff (x : X) (b : β) :
    (∀ ξ, ¬ hit ξ b) ↔ ¬ hit x b ∧ firstHitOff (hit := hit) x b = none := by
  rw [firstHitOff, firstHit_eq_none_iff]
  constructor
  · intro h
    exact ⟨h x, fun η hη => h η hη.2⟩
  · rintro ⟨hx, h⟩ η hη
    by_cases hηx : η = x
    · rw [hηx] at hη
      exact hx hη
    · exact h η ⟨hηx, hη⟩

omit [Fintype β] [DecidableEq β] in
private theorem noHitBefore_iff (x : X) (b : β) :
    (∀ ξ < x, ¬ hit ξ b) ↔ ∀ ξ, firstHitOff (hit := hit) x b = some ξ → x < ξ := by
  constructor
  · intro h ξ hξ
    rw [firstHitOff, firstHit_eq_some_iff] at hξ
    obtain ⟨⟨hne, hhit⟩, -⟩ := hξ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hhit (h ξ hlt)
    · exact hgt
  · intro h ξ hξx hhit
    cases hG : firstHitOff (hit := hit) x b with
    | none =>
      rw [firstHitOff, firstHit_eq_none_iff] at hG
      exact hG ξ ⟨hξx.ne, hhit⟩
    | some ξ0 =>
      have hx0 := h ξ0 hG
      rw [firstHitOff, firstHit_eq_some_iff] at hG
      exact hG.2 ξ (hξx.trans hx0) ⟨hξx.ne, hhit⟩

omit [Fintype β] [DecidableEq β] in
private theorem firstHit_eq_ite (x : X) (b : β) :
    firstHit hit b = if hit x b ∧ ∀ ξ, firstHitOff (hit := hit) x b = some ξ → x < ξ then some x
      else firstHitOff (hit := hit) x b := by
  split_ifs with hc
  · rw [firstHit_eq_some_iff]
    exact ⟨hc.1, (noHitBefore_iff x b).mpr hc.2⟩
  · cases hG : firstHitOff (hit := hit) x b with
    | none =>
      rw [firstHit_eq_none_iff]
      exact (forall_not_hit_iff x b).mpr ⟨fun hx => hc ⟨hx, by simp [hG]⟩, hG⟩
    | some ξ0 =>
      have hG' := hG
      rw [firstHitOff, firstHit_eq_some_iff] at hG'
      obtain ⟨⟨-, hhit⟩, hmin⟩ := hG'
      rw [firstHit_eq_some_iff]
      refine ⟨hhit, fun η hη hhη => ?_⟩
      by_cases hηx : η = x
      · rw [hηx] at hη hhη
        exact hc ⟨hhη, fun ξ hξ => by
          rw [hG, Option.some.injEq] at hξ
          exact hξ ▸ hη⟩
      · exact hmin η hη ⟨hηx, hhη⟩

omit [Fintype X] [LinearOrder X] in
/-- An operator that commutes with `Π ξ` has nonzero entries only between basis states that agree
on whether they hit `ξ`. -/
private theorem hit_iff_of_commute {O : Matrix β β ℂ} {ξ : X}
    (h : O * hitProj hit ξ = hitProj hit ξ * O) {b b' : β} (hO : O b b' ≠ 0) :
    hit ξ b ↔ hit ξ b' := by
  have hbb := congrFun (congrFun h b) b'
  simp only [hitProj, mul_diagonal, diagonal_mul] at hbb
  by_cases h1 : hit ξ b <;> by_cases h2 : hit ξ b' <;> simp only [h1, h2, ite_true, ite_false,
    mul_one, mul_zero, one_mul, zero_mul] at hbb ⊢
  · exact absurd hbb.symm hO
  · exact absurd hbb hO

/-- The purifying unitary of the outcome `ξ` if `ξ` comes after `x`, and `0` otherwise. -/
private def laterUnitary (U : Option X → Matrix P P ℂ) (x : X) : Option X → Matrix P P ℂ
  | none => 0
  | some ξ => if x < ξ then U (some ξ) else 0

omit [Fintype X] in
private theorem normBound_laterUnitary {U : Option X → Matrix P P ℂ}
    (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) (x : X) (G : Option X) :
    NormBound (laterUnitary U x G) 1 := by
  cases G with
  | none => exact normBound_zero zero_le_one
  | some ξ =>
    simp only [laterUnitary]
    split_ifs
    · exact normBound_of_mem_unitaryGroup (hU _)
    · exact normBound_zero zero_le_one

/-- **DFMS Lemma 3.4**, abstract and diagonal. Let `O` commute with the hit projector `Π ξ` of every
address `ξ ≠ x`. If `‖[O, Π x] φ‖ ≤ a ‖φ‖` and `‖[O, Σ none] φ‖ ≤ b ‖φ‖`, then the purified
first-hit measurement satisfies `‖[O ⊗ 1, M] φ‖ ≤ (3 a + b) ‖φ‖`. -/
theorem normBound_commutator_purifiedMeas (O : Matrix β β ℂ) (x : X)
    (hcomm : ∀ ξ, ξ ≠ x → O * hitProj hit ξ = hitProj hit ξ * O)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) {a b : ℝ}
    (ha : NormBound (O * hitProj hit x - hitProj hit x * O) a)
    (hb : NormBound (O * noHitProj hit - noHitProj hit * O) b) :
    NormBound ((O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ))) (3 * a + b) := by
  set Cx := O * hitProj hit x - hitProj hit x * O with hCx
  set C0 := O * noHitProj hit - noHitProj hit * O with hC0
  -- `dd` checks that no address before `x` is hit, `πc` that `x` is not hit.
  set dd : Matrix β β ℂ := diagonal fun b => if ∀ ξ < x, ¬ hit ξ b then 1 else 0 with hdd
  set πc : Matrix β β ℂ := diagonal fun b => if hit x b then 0 else 1 with hπc
  set W : β → Matrix P P ℂ := fun b => laterUnitary U x (firstHitOff (hit := hit) x b) with hW
  have hdecomp : (O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ)) =
      C0 ⊗ₖ U none + (dd * Cx * dd) ⊗ₖ U (some x) -
        ((πc * Cx) ⊗ₖ (1 : Matrix P P ℂ)) * controlled W -
        controlled W * ((hitProj hit x * Cx) ⊗ₖ (1 : Matrix P P ℂ)) := by
    rw [purifiedMeas_eq_controlled, kronecker_one_mul_controlled, controlled_mul_kronecker_one,
      kronecker_one_mul_controlled, controlled_mul_kronecker_one]
    ext ⟨c, p⟩ ⟨c', p'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, kronecker_apply, hCx, hC0,
      hdd, hπc, hW, hitProj, noHitProj, mul_diagonal, diagonal_mul]
    by_cases hO : O c c' = 0
    · simp [hO]
    -- `c` and `c'` agree on every address but `x`.
    have hagree : ∀ η, η ≠ x → (hit η c ↔ hit η c') := fun η hη =>
      hit_iff_of_commute (hcomm η hη) hO
    have hG : firstHitOff (hit := hit) x c' = firstHitOff (hit := hit) x c := by
      unfold firstHitOff
      exact (firstHit_congr (hit := fun (η : X) (b : β) => η ≠ x ∧ hit η b)
        fun η => and_congr_right fun hη => hagree η hη).symm
    have hGx := firstHitOff_ne (hit := hit) x c
    rw [if_congr (forall_not_hit_iff x c) rfl rfl, if_congr (forall_not_hit_iff x c') rfl rfl,
      if_congr (noHitBefore_iff x c) rfl rfl, if_congr (noHitBefore_iff x c') rfl rfl,
      firstHit_eq_ite x c, firstHit_eq_ite x c', hG]
    generalize firstHitOff (hit := hit) x c = G at hGx ⊢
    rcases G with _ | ξ
    · by_cases hx : hit x c <;> by_cases hx' : hit x c' <;> simp [hx, hx', laterUnitary] <;> ring1
    · rcases lt_trichotomy ξ x with hlt | heq | hgt
      · by_cases hx : hit x c <;> by_cases hx' : hit x c' <;>
          simp [hx, hx', laterUnitary, not_lt_of_gt hlt] <;> ring1
      · exact absurd (congrArg some heq) hGx
      · by_cases hx : hit x c <;> by_cases hx' : hit x c' <;>
          simp [hx, hx', laterUnitary, hgt] <;> ring1
  rw [hdecomp]
  have hdd1 : NormBound dd 1 := normBound_diagonal_ite _
  have hπc1 : NormBound πc 1 := normBound_diagonal fun c => by split_ifs <;> simp
  have hπ1 : NormBound (hitProj hit x) 1 := normBound_diagonal_ite _
  have hW1 : NormBound (controlled W) 1 :=
    normBound_controlled fun c => normBound_laterUnitary hU x _
  have h1 : NormBound (C0 ⊗ₖ U none) b := by
    simpa using hb.kronecker (normBound_of_mem_unitaryGroup (hU none))
  have h2 : NormBound ((dd * Cx * dd) ⊗ₖ U (some x)) a := by
    simpa using ((hdd1.mul ha).mul hdd1).kronecker (normBound_of_mem_unitaryGroup (hU (some x)))
  have h3 : NormBound (((πc * Cx) ⊗ₖ (1 : Matrix P P ℂ)) * controlled W) a := by
    simpa using (hπc1.mul ha).kronecker_one.mul hW1
  have h4 : NormBound (controlled W * ((hitProj hit x * Cx) ⊗ₖ (1 : Matrix P P ℂ))) a := by
    simpa using hW1.mul (hπ1.mul ha).kronecker_one
  exact (((h1.add h2).sub h3).sub h4).mono (le_of_eq (by ring))

/-! ### The sum-of-squares form -/

/-- The product vector `v ⊗ u`. -/
private def tensorVec (v : EuclideanSpace ℂ β) (u : EuclideanSpace ℂ P) :
    EuclideanSpace ℂ (β × P) :=
  WithLp.toLp 2 fun i => v.ofLp i.1 * u.ofLp i.2

omit [DecidableEq β] [DecidableEq P] in
private theorem inner_tensorVec (v v' : EuclideanSpace ℂ β) (u u' : EuclideanSpace ℂ P) :
    ⟪tensorVec v u, tensorVec v' u'⟫_ℂ = ⟪v, v'⟫_ℂ * ⟪u, u'⟫_ℂ := by
  simp only [tensorVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq β] [DecidableEq P] in
private theorem norm_tensorVec (v : EuclideanSpace ℂ β) (u : EuclideanSpace ℂ P) :
    ‖tensorVec v u‖ = ‖v‖ * ‖u‖ := by
  have h : ‖tensorVec v u‖ ^ 2 = (‖v‖ * ‖u‖) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_tensorVec, mul_pow,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

private theorem kronecker_toEuclideanLin_tensorVec (A : Matrix β β ℂ) (B : Matrix P P ℂ)
    (v : EuclideanSpace ℂ β) (u : EuclideanSpace ℂ P) :
    (A ⊗ₖ B).toEuclideanLin (tensorVec v u) =
      tensorVec (A.toEuclideanLin v) (B.toEuclideanLin u) := by
  ext ⟨c, p⟩
  simp only [tensorVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
    Fintype.sum_prod_type, kronecker_apply, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable (hit) in
/-- The commutator with the purified measurement, block by block. -/
theorem commutator_purifiedMeas_eq_sum (O : Matrix β β ℂ) (U : Option X → Matrix P P ℂ) :
    (O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
        purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ)) =
      ∑ ξ, (O * outcomeProj hit ξ - outcomeProj hit ξ * O) ⊗ₖ U ξ := by
  simp only [purifiedMeas, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  ext ⟨c, p⟩ ⟨c', p'⟩
  simp only [Matrix.sub_apply, kronecker_apply, sub_mul]

/-- **From a purified bound to a sum of squares.** If the purifying unitaries send a fixed basis
vector `|p₀⟩` to orthonormal vectors and `‖[O ⊗ 1, M] ψ‖ ≤ c ‖ψ‖`, then the commutators with the
outcome projectors satisfy `∑ ξ, ‖[O, Σ ξ] φ‖² ≤ c² ‖φ‖²`. -/
theorem sum_norm_sq_commutator_outcomeProj_le_of_normBound (O : Matrix β β ℂ)
    (U : Option X → Matrix P P ℂ) (p₀ : P)
    (hU₀ : Orthonormal ℂ fun ξ => (U ξ).toEuclideanLin (EuclideanSpace.single p₀ 1)) {c : ℝ}
    (h : NormBound ((O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ))) c) (φ : EuclideanSpace ℂ β) :
    ∑ ξ, ‖(O * outcomeProj hit ξ - outcomeProj hit ξ * O).toEuclideanLin φ‖ ^ 2 ≤
      c ^ 2 * ‖φ‖ ^ 2 := by
  set e : EuclideanSpace ℂ P := EuclideanSpace.single p₀ 1
  have hψ : ‖tensorVec φ e‖ = ‖φ‖ := by
    rw [norm_tensorVec]
    simp [e]
  have h2 := h.norm_sq_le (tensorVec φ e)
  rw [commutator_purifiedMeas_eq_sum, map_sum, LinearMap.sum_apply, hψ] at h2
  simp only [kronecker_toEuclideanLin_tensorVec] at h2
  rw [norm_sum_sq_of_pairwise_inner_eq_zero] at h2
  · refine le_of_eq_of_le (sum_congr rfl fun ξ _ => ?_) h2
    rw [norm_tensorVec, hU₀.1 ξ, mul_one]
  · intro ξ η hξη
    rw [inner_tensorVec, hU₀.2 hξη, mul_zero]

/-- **The sum-of-squares form of Lemma 3.4.** If the purifying unitaries send a fixed basis vector
`|p₀⟩` to orthonormal vectors, the commutators with the outcome projectors satisfy
`∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (3 a + b)² ‖φ‖²`. -/
theorem sum_norm_sq_commutator_outcomeProj_le (O : Matrix β β ℂ) (x : X)
    (hcomm : ∀ ξ, ξ ≠ x → O * hitProj hit ξ = hitProj hit ξ * O)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) (p₀ : P)
    (hU₀ : Orthonormal ℂ fun ξ => (U ξ).toEuclideanLin (EuclideanSpace.single p₀ 1)) {a b : ℝ}
    (ha : NormBound (O * hitProj hit x - hitProj hit x * O) a)
    (hb : NormBound (O * noHitProj hit - noHitProj hit * O) b) (φ : EuclideanSpace ℂ β) :
    ∑ ξ, ‖(O * outcomeProj hit ξ - outcomeProj hit ξ * O).toEuclideanLin φ‖ ^ 2 ≤
      (3 * a + b) ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_commutator_outcomeProj_le_of_normBound O U p₀ hU₀
    (normBound_commutator_purifiedMeas O x hcomm U hU ha hb) φ

/-- The transposition `none ↔ ξ` of `Option X`, as a permutation matrix. -/
def swapNone (ξ : Option X) : Matrix (Option X) (Option X) ℂ :=
  (Equiv.swap none ξ).permMatrix ℂ

theorem swapNone_mem_unitaryGroup (ξ : Option X) : swapNone ξ ∈ unitaryGroup (Option X) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, swapNone, conjTranspose_permMatrix,
    ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem swapNone_toEuclideanLin_single (ξ : Option X) :
    (swapNone ξ).toEuclideanLin (EuclideanSpace.single none 1) = EuclideanSpace.single ξ 1 := by
  ext o
  simp only [swapNone, Matrix.toLpLin_apply, WithLp.ofLp_toLp, permMatrix_mulVec,
    Function.comp_apply, PiLp.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- **The sum-of-squares form, with no purifying register.** If `O` commutes with the hit projector
of every address but `x`, then `∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (3 a + b)² ‖φ‖²`, the sum over the outcomes
`ξ : Option X` of the first-hit measurement. -/
theorem sum_norm_sq_commutator_outcomeProj_le' (O : Matrix β β ℂ) (x : X)
    (hcomm : ∀ ξ, ξ ≠ x → O * hitProj hit ξ = hitProj hit ξ * O) {a b : ℝ}
    (ha : NormBound (O * hitProj hit x - hitProj hit x * O) a)
    (hb : NormBound (O * noHitProj hit - noHitProj hit * O) b) (φ : EuclideanSpace ℂ β) :
    ∑ ξ, ‖(O * outcomeProj hit ξ - outcomeProj hit ξ * O).toEuclideanLin φ‖ ^ 2 ≤
      (3 * a + b) ^ 2 * ‖φ‖ ^ 2 := by
  refine sum_norm_sq_commutator_outcomeProj_le O x hcomm swapNone swapNone_mem_unitaryGroup none
    ?_ ha hb φ
  simp only [swapNone_toEuclideanLin_single]
  exact EuclideanSpace.orthonormal_single

end Measurement

/-! ### A controlled operator against a measurement that ignores its control -/

section Controlled

variable {X P : Type*} [Fintype X] [LinearOrder X] [Fintype P] [DecidableEq P]

omit [Fintype ι] [Fintype κ] [Fintype P] [DecidableEq P] in
/-- The purified measurement of a hit predicate that ignores a control register `κ` is
`∑ k, |k⟩⟨k| ⊗ M`, up to the associator. -/
theorem purifiedMeas_eq_controlled_submatrix {hit : X → ι → Prop} [∀ x b, Decidable (hit x b)]
    {hit' : X → κ × ι → Prop} [∀ x b, Decidable (hit' x b)]
    (hlift : ∀ x k i, hit' x (k, i) ↔ hit x i) (U : Option X → Matrix P P ℂ) :
    purifiedMeas hit' U =
      (controlled fun _ : κ => purifiedMeas hit U).submatrix (Equiv.prodAssoc κ ι P)
        (Equiv.prodAssoc κ ι P) := by
  rw [purifiedMeas_eq_controlled, purifiedMeas_eq_controlled]
  ext ⟨⟨k, i⟩, p⟩ ⟨⟨k', j⟩, q⟩
  have hf : firstHit hit' (k, i) = firstHit hit i := firstHit_eq_of_iff fun ξ => hlift ξ k i
  simp only [controlled_apply, submatrix_apply, Equiv.prodAssoc_apply]
  by_cases hk : k = k'
  · subst hk
    by_cases hi : i = j
    · subst hi
      simp [hf]
    · simp [hi]
  · simp [hk]

/-- **The controlled step of Theorem 3.1.** If each block `A k` of a controlled operator satisfies
`‖[A k ⊗ 1, M] φ‖ ≤ c ‖φ‖` for a purified first-hit measurement `M`, then so does the controlled
operator, against the measurement of the same hit predicate on `κ × ι`, which ignores the control.
-/
theorem normBound_commutator_controlled_purifiedMeas {hit : X → ι → Prop}
    [∀ x b, Decidable (hit x b)] {hit' : X → κ × ι → Prop} [∀ x b, Decidable (hit' x b)]
    (hlift : ∀ x k i, hit' x (k, i) ↔ hit x i) (A : κ → Matrix ι ι ℂ)
    (U : Option X → Matrix P P ℂ) {c : ℝ}
    (h : ∀ k, NormBound ((A k ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (A k ⊗ₖ (1 : Matrix P P ℂ))) c) :
    NormBound ((controlled A ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit' U -
      purifiedMeas hit' U * (controlled A ⊗ₖ (1 : Matrix P P ℂ))) c := by
  have hsub (M N : Matrix (κ × (ι × P)) (κ × (ι × P)) ℂ) :
      M.submatrix (Equiv.prodAssoc κ ι P) (Equiv.prodAssoc κ ι P) -
        N.submatrix (Equiv.prodAssoc κ ι P) (Equiv.prodAssoc κ ι P) =
      (M - N).submatrix (Equiv.prodAssoc κ ι P) (Equiv.prodAssoc κ ι P) :=
    rfl
  rw [controlled_kronecker_one, purifiedMeas_eq_controlled_submatrix hlift, submatrix_mul_equiv,
    submatrix_mul_equiv, controlled_mul_controlled, controlled_mul_controlled, hsub,
    controlled_sub_controlled]
  exact (normBound_controlled h).submatrix _

end Controlled

/-! ### No hit off one address -/

section NoHitOff

variable {β X : Type*} [Fintype β] [DecidableEq β] [Fintype X] [LinearOrder X]
  (hit : X → β → Prop) [∀ x b, Decidable (hit x b)]

/-- The projector onto the basis states that hit no address other than `x`. -/
def noHitOffProj (x : X) : Matrix β β ℂ :=
  diagonal fun b => if ∀ ξ, ξ ≠ x → ¬ hit ξ b then 1 else 0

/-- *No hit* is *`x` not hit* and *no hit off `x`*: `Σ none = (1 - Π x) N`. -/
theorem noHitProj_eq_mul (x : X) : noHitProj hit = (1 - hitProj hit x) * noHitOffProj hit x := by
  rw [noHitProj, hitProj, noHitOffProj, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
  congr 1
  funext b
  by_cases hx : hit x b
  · rw [ite_eq_right fun h => h x hx]
    simp [hx]
  · rw [ite_eq_right hx, sub_zero, one_mul]
    refine if_congr ⟨fun h ξ _ => h ξ, fun h ξ hξ => ?_⟩ rfl rfl
    by_cases hξx : ξ = x
    · exact hx (hξx ▸ hξ)
    · exact h ξ hξx hξ

/-- If `O` commutes with the projector onto *no hit off `x`*, then
`[O, Σ none] = -[O, Π x] N`. -/
theorem commutator_noHitProj_eq (O : Matrix β β ℂ) (x : X)
    (h : O * noHitOffProj hit x = noHitOffProj hit x * O) :
    O * noHitProj hit - noHitProj hit * O =
      -((O * hitProj hit x - hitProj hit x * O) * noHitOffProj hit x) := by
  rw [noHitProj_eq_mul hit x, mul_assoc (1 - hitProj hit x), ← h]
  simp only [sub_mul, mul_sub, one_mul, mul_assoc]
  abel

/-- If `O` commutes with the projector onto *no hit off `x`*, then `‖[O, Σ none]‖ ≤ ‖[O, Π x]‖`,
the step from Lemma 3.3 (b) to Lemma 3.3 (c). -/
theorem normBound_commutator_noHitProj (O : Matrix β β ℂ) (x : X)
    (h : O * noHitOffProj hit x = noHitOffProj hit x * O) {a : ℝ}
    (ha : NormBound (O * hitProj hit x - hitProj hit x * O) a) :
    NormBound (O * noHitProj hit - noHitProj hit * O) a := by
  have hN : NormBound (noHitOffProj hit x) 1 := normBound_diagonal_ite _
  rw [commutator_noHitProj_eq hit O x h]
  exact (ha.mul hN).neg.mono (mul_one a).le

end NoHitOff

end Cslib.Quantum.CompressedOracle
