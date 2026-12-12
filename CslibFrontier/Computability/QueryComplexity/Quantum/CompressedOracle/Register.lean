/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Commutator
public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleLocal

/-!
# One register of the compressed oracle

One register of Zhandry's compressed oracle [Zhandry2019], in the variant of
[Don, Fehr, Majenz, Schaffner, §2.2][DonFehrMajenzSchaffner2022], over a finite nonempty value
type `V` in place of `{0,1}ⁿ`. The register has the basis `Option V`, with `none` the empty
symbol `⊥`.

* We use the uniform vector `uniformSome` and reflection axis `decompDiff` from
  `Cslib.Crypto.QROM`. The matrix `F` acts as the single-slot isometry `localDecomp`
  (`Cslib.Quantum.CompressedOracle.F_toEuclideanLin`). Its matrix entries let us form
  tensor products over registers with different value types and bound commutators entrywise.
* **Eq. (8).** `⟨some h| F |some h⟩ = 1 - |V|⁻¹`, so its squared modulus is at least `1 - 2/|V|`.
* **Lemma 3.3 (a).** For a set `Rx` of values and `Π` the projector onto the `|some v⟩` with
  `v ∈ Rx`, `‖[F, Π] φ‖ ≤ √(2 |Rx| / |V|) ‖φ‖`. As in App. C.1, `[F, Π]` is the antisymmetric
  rank-two operator `|w⟩⟨r| - |r⟩⟨w|` with `w = Π delta` and `r = (1 - Π) delta` orthogonal, and
  `‖w‖ ‖r‖ ≤ √(|Rx|/|V|) √2`.
* **Lemma 3.3 (b).** A query is `O = (1 ⊗ F) C (1 ⊗ F)` on `Dev × Option V`, for a controlled
  operator `C = ∑ o, C o ⊗ |o⟩⟨o|` with unitaries `C o` (the paper's CNOT, with `C none = 1`).
  Then `‖[O, 1 ⊗ Π] φ‖ ≤ 2 √(2 |Rx| / |V|) ‖φ‖`: `C` commutes with `1 ⊗ Π`, and the bound of
  (a) is used twice.

## Main definitions

* `Cslib.Quantum.CompressedOracle.F`: the single-register reflection in matrix form.
* `Cslib.Quantum.CompressedOracle.valueProj`: the projector onto the `|some v⟩` with `v ∈ Rx`.
* `Cslib.Quantum.CompressedOracle.valueControlled`: the controlled operator `∑ o, C o ⊗ |o⟩⟨o|`.
* `Cslib.Quantum.CompressedOracle.compressedQuery`: the query `(1 ⊗ F) C (1 ⊗ F)`.

## Main results

* `Cslib.Quantum.CompressedOracle.F_conjTranspose`, `Cslib.Quantum.CompressedOracle.F_mul_self`,
  `Cslib.Quantum.CompressedOracle.F_mem_unitaryGroup`: `F` is self-adjoint, an involution and
  unitary.
* `Cslib.Quantum.CompressedOracle.F_toEuclideanLin`: agreement with `Cslib.Crypto.QROM.localDecomp`.
* `Cslib.Quantum.CompressedOracle.F_apply_some_self`,
  `Cslib.Quantum.CompressedOracle.one_sub_two_div_card_le_norm_F_apply_some_self_sq`: eq. (8).
* `Cslib.Quantum.CompressedOracle.normBound_commutator_F_valueProj`: Lemma 3.3 (a).
* `Cslib.Quantum.CompressedOracle.normBound_commutator_compressedQuery_valueProj`:
  Lemma 3.3 (b).

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open Cslib.Crypto.QROM (decompDiff decompDiff_eq localDecomp)
open scoped Kronecker InnerProductSpace ComplexConjugate

variable (V : Type*) [Fintype V] [DecidableEq V]

/-! ### The single-register reflection -/

/-- The amplitude `|V|^{-1/2}` of the uniform vector. -/
noncomputable def amp : ℂ :=
  ((Real.sqrt (Fintype.card V))⁻¹ : ℝ)

/-- The matrix of the reflection about the hyperplane orthogonal to `decompDiff V`.
The entry formula also makes sense for an empty value type. -/
noncomputable def F : Matrix (Option V) (Option V) ℂ :=
  1 - vecMulVec (decompDiff V).ofLp (star (decompDiff V).ofLp)

variable {V}

omit [DecidableEq V] in
@[simp] theorem star_amp : star (amp V) = amp V := by
  simp [amp]

omit [DecidableEq V] in
@[simp] theorem conj_amp : conj (amp V) = amp V :=
  Complex.conj_ofReal _

omit [DecidableEq V] in
theorem amp_mul_amp : amp V * amp V = ((Fintype.card V : ℝ)⁻¹ : ℝ) := by
  rw [amp, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq V] in
theorem norm_amp_sq : ‖amp V‖ ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
  rw [amp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

@[simp] theorem decompDiff_none : (decompDiff V).ofLp none = 1 := by
  simp [decompDiff_eq]

@[simp] theorem decompDiff_some (v : V) : (decompDiff V).ofLp (some v) = -amp V := by
  simp [decompDiff_eq, amp]

theorem F_apply (i j : Option V) :
    F V i j = (if i = j then 1 else 0) - (decompDiff V).ofLp i * (decompDiff V).ofLp j := by
  rw [F, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply]
  cases j <;> simp

/-- `F` is self-adjoint. -/
theorem F_conjTranspose : (F V)ᴴ = F V := by
  rw [F, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

/-- The matrix used by the database acts as the QROM single-slot compression isometry. -/
theorem F_toEuclideanLin [Nonempty V] (φ : EuclideanSpace ℂ (Option V)) :
    (F V).toEuclideanLin φ = localDecomp V φ := by
  rw [F, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    vecMulVec_toEuclideanLin, Cslib.Crypto.QROM.localDecomp_apply_eq]

/-- The matrix inherits involutivity from the single-slot isometry. -/
theorem F_mul_self [Nonempty V] : F V * F V = 1 := by
  apply Matrix.toEuclideanLin.injective
  ext1 φ
  rw [toEuclideanLin_mul_apply, F_toEuclideanLin, F_toEuclideanLin,
    Cslib.Crypto.QROM.localDecomp_involutive, Matrix.toLpLin_one, LinearMap.id_apply]

/-- `F` is unitary. -/
theorem F_mem_unitaryGroup [Nonempty V] : F V ∈ unitaryGroup (Option V) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, F_conjTranspose, F_mul_self]

/-- **The paper's eq. (8)**, the amplitude: `⟨some h| F |some h⟩ = 1 - |V|⁻¹`. -/
theorem F_apply_some_self (h : V) : F V (some h) (some h) = 1 - (Fintype.card V : ℂ)⁻¹ := by
  rw [F_apply, decompDiff_some, neg_mul_neg, amp_mul_amp]
  simp

/-- **The paper's eq. (8)**: a classical query to a register in the state `|some h⟩` answers `h`
with probability `‖⟨some h| F |some h⟩‖² = (1 - |V|⁻¹)² ≥ 1 - 2 / |V|`. -/
theorem one_sub_two_div_card_le_norm_F_apply_some_self_sq (h : V) :
    1 - 2 / (Fintype.card V : ℝ) ≤ ‖F V (some h) (some h)‖ ^ 2 := by
  have hF : F V (some h) (some h) = ((1 - (Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [F_apply_some_self]
    push_cast
    rfl
  rw [hF, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
  nlinarith [sq_nonneg ((Fintype.card V : ℝ)⁻¹)]

/-! ### Lemma 3.3 (a): `F` almost commutes with a value projector -/

/-- The projector `Π = ∑ v ∈ Rx, |some v⟩⟨some v|` onto the values in `Rx`. -/
def valueProj (Rx : Finset V) : Matrix (Option V) (Option V) ℂ :=
  diagonal fun o => o.elim 0 fun v => if v ∈ Rx then 1 else 0

/-- `w = Π delta`. -/
private noncomputable def wVec (Rx : Finset V) : EuclideanSpace ℂ (Option V) :=
  WithLp.toLp 2 fun o => o.elim 0 fun v => if v ∈ Rx then -amp V else 0

/-- `r = (1 - Π) delta`. -/
private noncomputable def rVec (Rx : Finset V) : EuclideanSpace ℂ (Option V) :=
  WithLp.toLp 2 fun o => o.elim 1 fun v => if v ∈ Rx then 0 else -amp V

private theorem commutator_F_valueProj_eq (Rx : Finset V) :
    F V * valueProj Rx - valueProj Rx * F V =
      vecMulVec (wVec Rx).ofLp (star (rVec Rx).ofLp) -
        vecMulVec (rVec Rx).ofLp (star (wVec Rx).ofLp) := by
  ext i j
  simp only [Matrix.sub_apply, valueProj, mul_diagonal, diagonal_mul, F_apply, vecMulVec_apply,
    wVec, rVec, Pi.star_apply]
  rcases i with _ | u <;> rcases j with _ | v
  · simp
  · by_cases hv : v ∈ Rx <;> simp [hv]
  · by_cases hu : u ∈ Rx <;> simp [hu]
  · by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ Rx <;> simp [hu]
    · by_cases hu : u ∈ Rx <;> by_cases hv : v ∈ Rx <;> simp [hu, hv, huv]

private theorem inner_wVec_rVec (Rx : Finset V) : ⟪wVec Rx, rVec Rx⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
  simp only [wVec, rVec, Option.elim_none, Option.elim_some, Pi.star_apply, star_zero, mul_zero,
    zero_add]
  refine sum_eq_zero fun v _ => ?_
  split_ifs <;> simp

private theorem norm_wVec_sq (Rx : Finset V) :
    ‖wVec Rx‖ ^ 2 = Rx.card / (Fintype.card V : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  have h (v : V) : ‖(wVec Rx).ofLp (some v)‖ ^ 2 =
      if v ∈ Rx then (Fintype.card V : ℝ)⁻¹ else 0 := by
    simp only [wVec, Option.elim_some]
    split_ifs
    · rw [norm_neg, norm_amp_sq]
    · simp
  simp only [h, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  simp [wVec]

private theorem norm_rVec_sq_le (Rx : Finset V) : ‖rVec Rx‖ ^ 2 ≤ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  have h (v : V) : ‖(rVec Rx).ofLp (some v)‖ ^ 2 ≤ (Fintype.card V : ℝ)⁻¹ := by
    simp only [rVec, Option.elim_some]
    split_ifs
    · simp
    · rw [norm_neg, norm_amp_sq]
  have hsum : ∑ v, ‖(rVec Rx).ofLp (some v)‖ ^ 2 ≤ 1 := by
    refine (sum_le_sum fun v _ => h v).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · rw [mul_inv_cancel₀ (by positivity)]
  have h1 : ‖(rVec Rx).ofLp none‖ ^ 2 = 1 := by simp [rVec]
  linarith

/-- **DFMS Lemma 3.3 (a)**: `‖[F, Π] φ‖ ≤ √(2 |Rx| / |V|) ‖φ‖`. -/
theorem normBound_commutator_F_valueProj (Rx : Finset V) :
    NormBound (F V * valueProj Rx - valueProj Rx * F V)
      (Real.sqrt (2 * Rx.card / Fintype.card V)) := by
  rw [commutator_F_valueProj_eq]
  refine (normBound_vecMulVec_sub_vecMulVec _ _ (inner_wVec_rVec Rx)).mono ?_
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg (wVec Rx)) (norm_nonneg (rVec Rx)))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, norm_wVec_sq, mul_comm (2 : ℝ), mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (norm_rVec_sq_le Rx) (by positivity)

/-! ### Lemma 3.3 (b): the query almost commutes with a value projector -/

variable {Dev : Type*} [Fintype Dev] [DecidableEq Dev]

variable (V) in
/-- The controlled operator `C = ∑ o, C o ⊗ |o⟩⟨o|` on `Dev × Option V`: the value `o` of the
register controls the operator `C o` on the device. It is Mathlib's `Matrix.blockDiagonal`, with the
control second, and `controlled C` with the factors swapped (`valueControlled_eq_submatrix`). -/
def valueControlled (C : Option V → Matrix Dev Dev ℂ) :
    Matrix (Dev × Option V) (Dev × Option V) ℂ :=
  blockDiagonal C

variable (V) in
/-- The compressed-oracle query `O = (1 ⊗ F) C (1 ⊗ F)`, the paper's eq. (7) with the CNOT
replaced by the controlled operator `C`. -/
noncomputable def compressedQuery (C : Option V → Matrix Dev Dev ℂ) :
    Matrix (Dev × Option V) (Dev × Option V) ℂ :=
  ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) * valueControlled V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V)

omit [Fintype V] [Fintype Dev] [DecidableEq Dev] in
theorem valueControlled_eq_submatrix (C : Option V → Matrix Dev Dev ℂ) :
    valueControlled V C =
      (controlled C).submatrix (Equiv.prodComm Dev (Option V)) (Equiv.prodComm Dev (Option V)) := by
  ext ⟨d, o⟩ ⟨d', o'⟩
  rfl

theorem normBound_valueControlled {C : Option V → Matrix Dev Dev ℂ}
    (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) : NormBound (valueControlled V C) 1 := by
  rw [valueControlled_eq_submatrix]
  exact (normBound_controlled fun o => normBound_of_mem_unitaryGroup (hC o)).submatrix _

/-- The controlled operator commutes with a projector on its control register. -/
theorem valueControlled_mul_one_kronecker_valueProj (C : Option V → Matrix Dev Dev ℂ)
    (Rx : Finset V) :
    valueControlled V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) * valueControlled V C := by
  rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal]
  ext ⟨d, o⟩ ⟨d', o'⟩
  simp only [mul_diagonal, diagonal_mul, valueControlled, blockDiagonal_apply, one_mul]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

private theorem commutator_conj {R : Type*} [Ring R] (f c p : R) (hcp : c * p = p * c) :
    f * c * f * p - p * (f * c * f) = f * c * (f * p - p * f) + (f * p - p * f) * c * f := by
  have h : f * (c * (p * f)) = f * (p * (c * f)) := by rw [← mul_assoc c, hcp, mul_assoc]
  simp only [mul_sub, sub_mul, mul_assoc, h]
  abel

omit [Fintype V] [DecidableEq V] [Fintype Dev] [DecidableEq Dev] in
private theorem kronecker_sub_right (A : Matrix Dev Dev ℂ) (B B' : Matrix (Option V) (Option V) ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext ⟨d, o⟩ ⟨d', o'⟩
  simp only [kronecker_apply, Matrix.sub_apply, mul_sub]

/-- **DFMS Lemma 3.3 (b)**: the query `O = (1 ⊗ F) C (1 ⊗ F)` satisfies
`‖[O, 1 ⊗ Π] φ‖ ≤ 2 √(2 |Rx| / |V|) ‖φ‖`. -/
theorem normBound_commutator_compressedQuery_valueProj [Nonempty V]
    {C : Option V → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) (Rx : Finset V) :
    NormBound (compressedQuery V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) -
        ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) * compressedQuery V C)
      (2 * Real.sqrt (2 * Rx.card / Fintype.card V)) := by
  have hK : ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) -
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj Rx) * ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) =
      (1 : Matrix Dev Dev ℂ) ⊗ₖ (F V * valueProj Rx - valueProj Rx * F V) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, kronecker_sub_right]
  rw [compressedQuery,
    commutator_conj _ _ _ (valueControlled_mul_one_kronecker_valueProj C Rx), hK]
  have hF : NormBound ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) 1 :=
    (normBound_of_mem_unitaryGroup F_mem_unitaryGroup).one_kronecker
  have hk := (normBound_commutator_F_valueProj Rx).one_kronecker (κ := Dev)
  have h := ((hF.mul (normBound_valueControlled hC)).mul hk).add
    ((hk.mul (normBound_valueControlled hC)).mul hF)
  simpa [two_mul] using h

end Cslib.Quantum.CompressedOracle
