/-
Copyright (c) 2026 Swarat Chaudhuri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingDecision
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Rat.Floor
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GGOW2016 Operator Scaling: Exact Rational Recurrence and Dyadic Truncation (Algorithm G')

Formalization of the rational reformulation and dyadic-truncation analysis of Algorithm `G'` from
[GargGurvitsOliveiraWigderson2020, Sec. 4.1-4.2, pp. 34-42], built read-only on
`OperatorScaling.lean`, `OperatorScalingDecision.lean`, and the `Foundations/LinearAlgebra/Matrix/`
modules (`NonsingularInverse.lean`, `Order.lean`, `EuclideanOpNorm.lean`, `Spectral.lean`):

1. **Exact rational recurrence and similarity-trace identity (Eqs. 19a-19b).** `seqS A` alternates
   `cpOp A (·)⁻¹` and `cpDual A (·)⁻¹` from `seqS A 0 = 1`, `seqS A 1 = cpDual A 1`. It commutes
   unconditionally with `Rat.cast : ℚ → ℝ`. Whenever `cpOp A 1` and `cpDual A 1` are positive
   definite, every `seqS A j` is positive definite and
   `dsDist (exactIter A j) = (((seqS A j)⁻¹ * seqS A (j + 2) - 1) ^ 2).trace`.
2. **Condition-number bounds (Prop. 4.1, with the `n = 1` fix).**
   [GargGurvitsOliveiraWigderson2020, Prop. 4.1, p. 35] writes `α = (M² n² m)^(n - 1)`, which
   evaluates to `1` at `n = 1` and fails `T(I) ≼ α I` when `M² m > 1`. Setting
   `ggowAlpha n m M := max 2 ((M² n² m : ℝ) ^ n)` holds for every dimension, preserves
   `log α = O(n log(M n m))`, and yields `α⁻ʲ • 1 ≤ seqS A j ≤ αʲ • 1` and `‖cpOp A X‖ ≤ α ‖X‖`
   for every real matrix `X`.
3. **Dyadic truncation and stability (Lemmas 4.2-4.4).** Entrywise truncation
   `truncRat P q := ⌊q * 2^P⌋ / 2^P` defines `truncSeqU A P j` and `truncDsDist A P j`. Using the
   direct trace bound `|tr X| ≤ n * ‖X‖` (avoiding Frobenius norms and `√n`), `ggowTruncBits n m M`
   yields positive definiteness of `truncSeqU A P j`, `‖seqS A j - truncSeqU A P j‖ ≤ (2 α)^(j²) *
   (n * 2^(-P))`, and `|dsDist (exactIter A j) - truncDsDist A P j| ≤ 1 / (12 n)`.
4. **Bit-length bounds and Algorithm `G'`.** Every entry of `truncSeqU A P j` has denominator
   dividing `2 ^ P` and numerator at most `2 ^ (j * (1 + n * clog 2 (M² n² m + 2)) + P)`. The
   mathematical rational decision specification `algGPrimeDecide` (using Mathlib's `noncomputable`
   matrix inverse) is unconditionally sound, transfers completeness unconditionally from exact
   Algorithm `G`, and yields a conditional decision equivalence from a small-norm blow-up witness
   (tracked on [#11594](https://github.com/cslib-community/cslib-frontier/issues/11594)).

## Main definitions

* `seqS`: exact alternating inverse-operator recurrence over any `[CommRing R]`.
* `ggowAlpha`: corrected condition-number base `max 2 ((M² n² m : ℝ) ^ n)`.
* `truncRat`, `truncSeqU`, `truncDsDist`: dyadic rational truncation, truncated scaling
  recurrence, and rational doubly-stochastic distance estimator.
* `ggowTruncBits`: explicit polynomial precision bit-count for Algorithm `G'`.
* `algGPrimeDecide`: mathematical rational decision specification of Algorithm `G'`.

## Main results

* `seqS_posDef`, `seqS_map_ratCast`, `dsDist_exactIter_eq_trace_seqS`: positive definiteness,
  unconditional rational-to-real coherence, and similarity-trace identity
  ([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Eqs. 19a-19b, pp. 38-39]).
* `opNorm_cpOp_le_ggowAlpha`, `opNorm_cpDual_le_ggowAlpha`, `seqS_loewner_bounds`,
  `abs_seqS_entry_le`: general real-matrix operator-norm, Loewner, and entry bounds
  ([GargGurvitsOliveiraWigderson2020, Sec. 4.1, Prop. 4.1, pp. 35-36], with the `n = 1` fix).
* `truncRat_den_dvd`, `abs_sub_truncRat_lt`, `opNorm_sub_map_truncRat_le`,
  `truncSeqU_posDef_and_loewner_bounds`, `truncSeqU_det_ne_zero`, `opNorm_seqS_sub_truncSeqU_le`,
  `delta_ggowTruncBits_le`, `abs_dsDist_sub_truncDsDist_le`: dyadic truncation, spectral
  preservation, perturbation stability, and distance approximation
  ([GargGurvitsOliveiraWigderson2020, Sec. 4.1-4.2, Lemmas 4.2-4.4, pp. 36-42]).
* `truncSeqU_den_dvd`, `truncSeqU_num_natAbs_le`: polynomial rational entry size bounds.
* `not_isRankDecreasing_of_algGPrimeDecide`,
  `algGPrimeDecide_eq_true_of_exists_exactIter_dsDist_lt`: unconditional soundness and
  exact-to-truncated completeness transfer for Algorithm `G'`
  ([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2 (G'), pp. 40-42]).

## Conditional steps (not the cited unconditional theorems)

* `algGPrimeDecide_eq_true_iff_of_blowup`: conditional decision-equivalence step for Algorithm `G'`
  (not the unconditional [GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2 (G'), pp. 40-42]),
  parameterized over an explicit small-norm blow-up witness hypothesis `hwit`, matching
  `exists_exactIter_dsDist_lt_iff_of_blowup` in `OperatorScalingDecision.lean`. Unconditional
  blow-up witness construction and capacity lower bounds (Theorems 2.18 and 2.20) remain open on
  [#11594](https://github.com/cslib-community/cslib-frontier/issues/11594).

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Foundations of Computational Mathematics 20(2),
  2020, pp. 223-290 (arXiv:1511.03730v4, Sec. 4.1-4.2, pp. 34-42).
* [L. Gurvits, *Classical complexity and quantum entanglement*][Gurvits2004], Journal of Computer
  and System Sciences 69(3), 2004, pp. 448-484.
* Builds read-only on `https://github.com/cslib-community/cslib-frontier` at commit
  `10a7685dc220007bbe01e576ec19595cb1f414e9` (Apache-2.0):
  `CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/OperatorScaling.lean` and
  `OperatorScalingDecision.lean` (Swarat Chaudhuri),
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/NonsingularInverse.lean` (Matthew Doty,
  Samuel Schlesinger), `CslibFrontier/Foundations/LinearAlgebra/Matrix/Order.lean`
  (Christian Reitwiessner), and
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/EuclideanOpNorm.lean` and `Spectral.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder Matrix.Norms.L2Operator

/-! ### Private matrix, Loewner-order, and operator-norm helpers -/

section Helpers

private theorem cpOp_transpose {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (cpOp A X)ᵀ = cpOp A Xᵀ := by
  simp only [cpOp, transpose_sum, transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem cpDual_transpose {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (cpDual A X)ᵀ = cpDual A Xᵀ := by
  simp only [cpDual_eq_cpOp_transpose, cpOp_transpose]

private theorem cpDual_smul {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (a : R) (X : Matrix (Fin n) (Fin n) R) :
    cpDual A (a • X) = a • cpDual A X := by
  rw [cpDual_eq_cpOp_transpose, cpOp_smul, ← cpDual_eq_cpOp_transpose]

private theorem map_one_hom {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {n : ℕ} : (1 : Matrix (Fin n) (Fin n) R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

private theorem cpOp_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (cpOp A X).map f = cpOp (fun i => (A i).map f) (X.map f) := by
  ext r c
  simp only [cpOp, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.mul_apply, map_mul,
    Matrix.transpose_apply]

private theorem cpDual_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (cpDual A X).map f = cpDual (fun i => (A i).map f) (X.map f) := by
  simp only [cpDual_eq_cpOp_transpose, cpOp_map, transpose_map]

private theorem map_ratCast_intCast {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) :
    (X.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = X.map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [Matrix.map_apply, Rat.cast_intCast]

private theorem det_map_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

private theorem cpOp_sub {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    cpOp A (X - Y) = cpOp A X - cpOp A Y := by
  simp only [cpOp, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

private theorem cpOp_mono {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (h : X ≤ Y) : cpOp A X ≤ cpOp A Y := by
  rw [Matrix.le_iff, ← cpOp_sub]
  exact cpOp_posSemidef A (Matrix.le_iff.mp h)

private theorem cpDual_mono {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (h : X ≤ Y) : cpDual A X ≤ cpDual A Y := by
  rw [cpDual_eq_cpOp_transpose, cpDual_eq_cpOp_transpose]
  exact cpOp_mono _ h

private theorem cpOp_posDef_of_posDef {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h1 : (cpOp A 1).PosDef) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (cpOp A X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(cpOp_posSemidef A hX.posSemidef).isHermitian, fun v hv => ?_⟩
  have hsum (Y : Matrix (Fin n) (Fin n) ℝ) :
      star v ⬝ᵥ (cpOp A Y *ᵥ v) = ∑ i : Fin m, ((A i)ᵀ *ᵥ v) ⬝ᵥ (Y *ᵥ ((A i)ᵀ *ᵥ v)) := by
    simp only [cpOp, star_trivial, sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun i _ => by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have h1pos : 0 < ∑ i : Fin m, ((A i)ᵀ *ᵥ v) ⬝ᵥ ((A i)ᵀ *ᵥ v) := by
    simpa only [hsum 1, one_mulVec] using (Matrix.posDef_iff_dotProduct_mulVec.mp h1).2 hv
  obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (univ : Finset (Fin m)), 0 < ((A i)ᵀ *ᵥ v) ⬝ᵥ ((A i)ᵀ *ᵥ v) := by
    by_contra hall
    push Not at hall
    linarith [sum_nonpos hall]
  rw [hsum X]
  exact Finset.sum_pos'
    (fun i _ => by simpa only [star_trivial] using hX.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i₀, mem_univ i₀, by
      simpa only [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 fun h0 => by simp [h0] at hi₀⟩

private theorem cpDual_posDef_of_posDef {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h1 : (cpDual A 1).PosDef) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (cpDual A X).PosDef := by
  rw [cpDual_eq_cpOp_transpose] at h1 ⊢
  exact cpOp_posDef_of_posDef h1 hX

private theorem posDef_and_inv_loewner {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (ha : 0 < a) (hlo : a • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X)
    (hhi : X ≤ b • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X.PosDef ∧ X⁻¹.PosDef ∧ b⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X⁻¹ ∧
      X⁻¹ ≤ a⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hX := Cslib.ForMathlib.Matrix.posDef_of_le (PosDef.one.smul ha) hlo
  have hsmul_inv {c : ℝ} (hc : c ≠ 0) :
      (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, hc])
  refine ⟨hX, hX.inv, ?_, (Cslib.ForMathlib.Matrix.inv_le_inv_of_le
    (PosDef.one.smul ha) hlo).trans_eq (hsmul_inv ha.ne')⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_of_eq (Subsingleton.elim _ _)
  · have hb : 0 < b := by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
        (Cslib.ForMathlib.Matrix.posDef_of_le hX hhi)).2 (x := Pi.single ⟨0, hn⟩ (1 : ℝ))
        (by simp)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hpos
    exact (hsmul_inv hb.ne').symm.le.trans (Cslib.ForMathlib.Matrix.inv_le_inv_of_le hX hhi)

private theorem opNorm_le_iff_loewner {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖X‖ ≤ c ↔ (-c) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X ∧
      X ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,
    Cslib.ForMathlib.Matrix.IsHermitian.opNorm_toEuclideanCLM_le_iff hX hc,
    hX.smul_one_le_iff_le_eigenvalues, hX.le_smul_one_iff_eigenvalues_le, ← forall_and]
  exact forall_congr' fun _ => abs_le

private theorem opNorm_le_of_posDef_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (hle : X ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) : ‖X‖ ≤ c := by
  rw [opNorm_le_iff_loewner hX.isHermitian hc]
  exact ⟨hX.isHermitian.smul_one_le_iff_le_eigenvalues.mpr fun i =>
    (neg_nonpos.mpr hc).trans (hX.eigenvalues_pos i).le, hle⟩

private theorem opNorm_mul_sub_mul_le {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * B - C * D‖ ≤ ‖A‖ * ‖B - D‖ + ‖A - C‖ * ‖D‖ := by
  have hdec : A * B - C * D = A * (B - D) + (A - C) * D := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hdec]
  exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))

private theorem opNorm_inv_sub_inv_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit X.det) (hY : IsUnit Y.det) :
    ‖X⁻¹ - Y⁻¹‖ ≤ ‖X⁻¹‖ * ‖Y⁻¹‖ * ‖X - Y‖ := by
  rw [show X⁻¹ - Y⁻¹ = X⁻¹ * (Y - X) * Y⁻¹ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc X⁻¹ Y Y⁻¹, mul_nonsing_inv _ hY,
      Matrix.mul_one, nonsing_inv_mul _ hX, Matrix.one_mul]]
  exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
    (norm_nonneg _))).trans_eq (by rw [norm_sub_rev, mul_right_comm])

private theorem smul_le_smul_one {n : ℕ} {a b : ℝ} (h : a ≤ b) :
    a • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr h)

private theorem smul_loewner_mono {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (h : X ≤ Y) : c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

end Helpers

/-! ### Section 1: Exact rational recurrence `seqS` and similarity-trace identity -/

/-- Exact alternating inverse-operator recurrence `S_0 = 1`, `S_1 = T*(1)`,
`S_{j+2} = T(S_{j+1}⁻¹)` for even `j`, and `S_{j+2} = T*(S_{j+1}⁻¹)` for odd `j`. -/
noncomputable def seqS {R : Type*} [CommRing R] {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | 1 => cpDual A 1
  | j + 2 => if j % 2 = 0 then cpOp A (seqS A (j + 1))⁻¹ else cpDual A (seqS A (j + 1))⁻¹

/-- Initial iterate `seqS A 0 = 1`. -/
@[simp, scoped grind =]
theorem seqS_zero {R : Type*} [CommRing R] {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R) :
    seqS A 0 = 1 := by conv_lhs => unfold seqS

/-- First iterate `seqS A 1 = cpDual A 1`. -/
@[simp, scoped grind =]
theorem seqS_one {R : Type*} [CommRing R] {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R) :
    seqS A 1 = cpDual A 1 := by conv_lhs => unfold seqS

/-- Recurrence step for `seqS A (j + 2)`. -/
@[scoped grind =]
theorem seqS_add_two {R : Type*} [CommRing R] {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R)
    (j : ℕ) :
    seqS A (j + 2) =
      if j % 2 = 0 then cpOp A (seqS A (j + 1))⁻¹ else cpDual A (seqS A (j + 1))⁻¹ := by
  conv_lhs => unfold seqS

/-- Every iterate `seqS A j` is positive definite when `cpOp A 1` and `cpDual A 1` are positive
definite. -/
theorem seqS_posDef {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hL : (cpOp A 1).PosDef) (hR : (cpDual A 1).PosDef) (j : ℕ) :
    (seqS A j).PosDef := by
  induction j using Nat.twoStepInduction with
  | zero => simpa only [seqS_zero] using PosDef.one
  | one => simpa only [seqS_one] using hR
  | more j _ ih1 =>
    rw [seqS_add_two]
    split_ifs
    · exact cpOp_posDef_of_posDef hL ih1.inv
    · exact cpDual_posDef_of_posDef hR ih1.inv

/-- Exact rational recurrence commutes unconditionally with `Rat.cast : ℚ → ℝ`. -/
theorem seqS_map_ratCast {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (j : ℕ) :
    (seqS A j).map (Rat.cast : ℚ → ℝ) = seqS (fun i => (A i).map (Rat.cast : ℚ → ℝ)) j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [seqS_zero, seqS_zero]
    exact map_one_hom (Rat.castHom ℝ)
  | one =>
    rw [seqS_one, seqS_one]
    have h := cpDual_map (Rat.castHom ℝ) A 1
    rw [map_one_hom] at h
    exact h
  | more j _ ih1 =>
    rw [seqS_add_two, seqS_add_two]
    have hinv : (seqS A (j + 1))⁻¹.map (Rat.cast : ℚ → ℝ) =
        (seqS (fun i => (A i).map (Rat.cast : ℚ → ℝ)) (j + 1))⁻¹ := by
      rw [← ih1]
      exact Cslib.ForMathlib.Matrix.map_nonsing_inv (Rat.castHom ℝ) _
    split_ifs
    · simpa only [Rat.coe_castHom, hinv] using cpOp_map (Rat.castHom ℝ) A (seqS A (j + 1))⁻¹
    · simpa only [Rat.coe_castHom, hinv] using cpDual_map (Rat.castHom ℝ) A (seqS A (j + 1))⁻¹

private theorem cpDual_scale_one {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (L R : Matrix (Fin n) (Fin n) ℝ) :
    cpDual (fun i => L * A i * R) 1 = Rᵀ * cpDual A (Lᵀ * L) * R := by
  rw [cpDual_eq_cpOp_transpose,
    show (fun i => (L * A i * R)ᵀ) = fun i => Rᵀ * (A i)ᵀ * Lᵀ from
      funext fun i => by simp only [transpose_mul, Matrix.mul_assoc],
    cpOp_scale, Matrix.mul_one, transpose_transpose, transpose_transpose,
    ← cpDual_eq_cpOp_transpose]

private theorem inv_sqrt_conj_mul_self {n : ℕ} {P S : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hS : S.PosDef) :
    IsUnit ((CFC.sqrt (P * S * Pᵀ))⁻¹ * P).det ∧
      ((CFC.sqrt (P * S * Pᵀ))⁻¹ * P)ᵀ * ((CFC.sqrt (P * S * Pᵀ))⁻¹ * P) = S⁻¹ := by
  set M := P * S * Pᵀ
  have hM : M.PosDef := by
    simpa only [M, conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same
      fun u v huv => by
        simpa only [vecMul_vecMul, mul_nonsing_inv _ hP, vecMul_one] using congrArg (· ᵥ* P⁻¹) huv
  have hst : (CFC.sqrt M)ᵀ = CFC.sqrt M := (CFC.sqrt_nonneg _).posSemidef.isHermitian.isSymm.eq
  have hPtu : IsUnit Pᵀ.det := by rwa [det_transpose]
  refine ⟨?_, ?_⟩
  · rw [det_mul]
    exact (isUnit_nonsing_inv_det _ hM.isStrictlyPositive.sqrt.posDef.det_pos.ne'.isUnit).mul hP
  · rw [transpose_mul, transpose_nonsing_inv, hst, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt M)⁻¹, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
    simp only [M, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.mul_one]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hPtu, Matrix.one_mul]

private theorem exactIter_factor_seqS {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hL : (cpOp A 1).PosDef) (hR : (cpDual A 1).PosDef) (j : ℕ) :
    ∃ L R : Matrix (Fin n) (Fin n) ℝ, IsUnit L.det ∧ IsUnit R.det ∧
      exactIter A j = (fun i => L * A i * R) ∧
      (if j % 2 = 0 then Lᵀ * L = (seqS A j)⁻¹ ∧ R * Rᵀ = (seqS A (j + 1))⁻¹
       else Lᵀ * L = (seqS A (j + 1))⁻¹ ∧ R * Rᵀ = (seqS A j)⁻¹) := by
  have hRstep (L R S : Matrix (Fin n) (Fin n) ℝ) (hRu : IsUnit R.det) (hS : S.PosDef)
      (hcp : cpDual (fun i => L * A i * R) 1 = Rᵀ * S * R) :
      let R' := R * (CFC.sqrt (Rᵀ * S * R))⁻¹
      IsUnit R'.det ∧ rightNorm (fun i => L * A i * R) = (fun i => L * A i * R') ∧
        R' * R'ᵀ = S⁻¹ := by
    obtain ⟨hu, hprod⟩ := inv_sqrt_conj_mul_self (P := Rᵀ) (by rwa [det_transpose]) hS
    have htr : (R * (CFC.sqrt (Rᵀ * S * R))⁻¹)ᵀ = (CFC.sqrt (Rᵀ * S * R))⁻¹ * Rᵀ := by
      simp only [transpose_mul, transpose_nonsing_inv,
        (CFC.sqrt_nonneg (Rᵀ * S * R)).posSemidef.isHermitian.isSymm.eq]
    rw [transpose_transpose] at hu hprod
    exact ⟨by rwa [← det_transpose, htr],
      funext fun i => by rw [rightNorm, hcp, Matrix.mul_assoc, Matrix.mul_assoc],
      by simpa only [← htr, transpose_transpose] using hprod⟩
  induction j with
  | zero =>
    obtain ⟨hRu, hnorm, hprod⟩ := hRstep 1 1 (seqS A 1) (by simp) hR (by simp [seqS_one])
    exact ⟨1, _, by simp, hRu,
      by simpa only [exactIter, Matrix.one_mul, Matrix.mul_one] using hnorm,
      by simpa only [Nat.zero_mod, ↓reduceIte, seqS_zero] using ⟨by simp, hprod⟩⟩
  | succ j ih =>
    obtain ⟨L, R, hLu, hRu, hEq, hfac⟩ := ih
    rw [exactIter]
    by_cases hmod : j % 2 = 0
    · simp only [hmod, ↓reduceIte] at hfac ⊢
      have hcp : cpOp (fun i => L * A i * R) 1 = L * seqS A (j + 2) * Lᵀ := by
        rw [cpOp_scale, Matrix.mul_one, hfac.2, seqS_add_two, ite_eq_left hmod]
      obtain ⟨hL'u, hprod⟩ := inv_sqrt_conj_mul_self hLu (seqS_posDef hL hR (j + 2))
      exact ⟨(CFC.sqrt (L * seqS A (j + 2) * Lᵀ))⁻¹ * L, R, hL'u, hRu,
        hEq.symm ▸ funext fun i => by
          rw [leftNorm, hcp]
          simp only [Matrix.mul_assoc],
        by simpa only [show (j + 1) % 2 ≠ 0 by omega, ↓reduceIte] using ⟨hprod, hfac.2⟩⟩
    · simp only [hmod, ↓reduceIte] at hfac ⊢
      have hcp : cpDual (fun i => L * A i * R) 1 = Rᵀ * seqS A (j + 2) * R := by
        rw [cpDual_scale_one, hfac.1, seqS_add_two, ite_eq_right hmod]
      obtain ⟨hR'u, hnorm, hprod⟩ := hRstep L R (seqS A (j + 2)) hRu (seqS_posDef hL hR (j + 2)) hcp
      exact ⟨L, _, hLu, hR'u, by rw [hEq, hnorm],
        by simpa only [show (j + 1) % 2 = 0 by omega, ↓reduceIte] using ⟨hfac.1, hprod⟩⟩

private theorem trace_sq_sub_one_conj {n : ℕ} (P X Y : Matrix (Fin n) (Fin n) ℝ) :
    ((P * X * Y - 1) ^ 2).trace = ((Y * P * X - 1) ^ 2).trace := by
  simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, trace_sub]
  rw [Matrix.trace_mul_cycle P X Y, show (P * X * Y * (P * X * Y)).trace =
    (Y * P * X * (Y * P * X)).trace by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (P * X * Y * (P * X)) Y]

/-- **GGOW similarity-trace identity** ([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Eqs. 19a-19b,
pp. 38-39]): whenever `cpOp A 1` and `cpDual A 1` are positive definite, the doubly-stochastic
distance of every exact Algorithm `G` iterate equals `tr(((S_j⁻¹ S_{j+2}) - 1)²)`. -/
theorem dsDist_exactIter_eq_trace_seqS {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hL : (cpOp A 1).PosDef) (hR : (cpDual A 1).PosDef) (j : ℕ) :
    dsDist (exactIter A j) = (((seqS A j)⁻¹ * seqS A (j + 2) - 1) ^ 2).trace := by
  obtain ⟨L, R, hLu, hRu, hEq, hfac⟩ := exactIter_factor_seqS hL hR j
  have hcancel (P Q S : Matrix (Fin n) (Fin n) ℝ) (hPu : IsUnit P.det) (hQu : IsUnit Q.det)
      (hSu : IsUnit S.det) (hPQ : P * Q = S⁻¹) : Q * S * P = 1 := by
    rw [← nonsing_inv_nonsing_inv S hSu, ← hPQ, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hQu, Matrix.one_mul, nonsing_inv_mul _ hPu]
  have hSu := (seqS_posDef hL hR (j + 1)).det_pos.ne'.isUnit
  by_cases hmod : j % 2 = 0
  · simp only [hmod, ↓reduceIte] at hfac
    have hR1 : cpDual (exactIter A j) 1 = 1 := by
      rw [hEq, cpDual_scale_one, hfac.1, show cpDual A (seqS A j)⁻¹ = seqS A (j + 1) by
        cases j with
        | zero => simp [seqS_zero, seqS_one]
        | succ k => rw [seqS_add_two, ite_eq_right (by omega)]]
      exact hcancel R Rᵀ _ hRu (by rwa [det_transpose]) hSu hfac.2
    rw [dsDist, hR1, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, add_zero, hEq, cpOp_scale,
      Matrix.mul_one, hfac.2, seqS_add_two, ite_eq_left hmod, trace_sq_sub_one_conj, hfac.1]
  · simp only [hmod, ↓reduceIte] at hfac
    have hL1 : cpOp (exactIter A j) 1 = 1 := by
      rw [hEq, cpOp_scale, Matrix.mul_one, hfac.2, show cpOp A (seqS A j)⁻¹ = seqS A (j + 1) by
        cases j with
        | zero => omega
        | succ k => rw [seqS_add_two, ite_eq_left (by omega)]]
      exact hcancel Lᵀ L _ (by rwa [det_transpose]) hLu hSu hfac.1
    rw [dsDist, hL1, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, zero_add, hEq,
      cpDual_scale_one, hfac.1, seqS_add_two, ite_eq_right hmod, trace_sq_sub_one_conj, hfac.2]

/-! ### Section 2: GGOW Proposition 4.1 with the `n = 1` exponent fix -/

/-- Condition-number base `max 2 ((M² n² m : ℝ) ^ n)` for GGOW Proposition 4.1, fixing the
printed `(M² n² m)^(n - 1)` edge case at `n = 1`. -/
noncomputable def ggowAlpha (n m M : ℕ) : ℝ :=
  max 2 (((M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ)) ^ n)

/-- Defining equation for `ggowAlpha`. -/
theorem ggowAlpha_eq (n m M : ℕ) :
    ggowAlpha n m M = max 2 (((M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ)) ^ n) := by
  unfold ggowAlpha
  rfl

/-- `ggowAlpha n m M` is always at least `2`. -/
theorem two_le_ggowAlpha (n m M : ℕ) : 2 ≤ ggowAlpha n m M :=
  le_max_left _ _

scoped grind_pattern two_le_ggowAlpha => ggowAlpha n m M

private theorem trace_cpOp_one_le {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) :
    (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).trace ≤
      (M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) := by
  simp only [cpOp, Matrix.mul_one, trace_sum]
  refine (sum_le_sum (g := fun _ : Fin m => ∑ _r : Fin n, ∑ _c : Fin n, (M : ℝ) ^ 2)
    fun i _ => ?_).trans_eq (by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply]
  exact sum_le_sum fun r _ => sum_le_sum fun c _ => by
    have habs : |(A i r c : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hA i r c
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private theorem cpOp_one_le_ggowAlpha {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) :
    cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 ≤ ggowAlpha n m M • 1 := by
  let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
  have hpsd := cpOp_posSemidef AR PosSemidef.one
  rw [hpsd.isHermitian.le_smul_one_iff_eigenvalues_le]
  intro k
  have hev_le : hpsd.isHermitian.eigenvalues k ≤ (M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) :=
    (single_le_sum (fun i _ => hpsd.eigenvalues_nonneg i) (mem_univ k)).trans
      ((show ∑ i : Fin n, hpsd.isHermitian.eigenvalues i = (cpOp AR 1).trace by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          hpsd.isHermitian.trace_eq_sum_eigenvalues.symm).le.trans (trace_cpOp_one_le A hA))
  by_cases hK : (M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) ≤ 1
  · exact hev_le.trans (hK.trans (by linarith [two_le_ggowAlpha n m M]))
  · exact hev_le.trans ((le_self_pow₀ (by linarith)
      (Nat.pos_of_ne_zero (Fin.pos k).ne').ne').trans (le_max_right _ _))

private theorem inv_ggowAlpha_le_cpOp_one {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef) :
    (ggowAlpha n m M)⁻¹ • 1 ≤ cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
  let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
  set K : ℝ := (M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ)
  rw [hL.isHermitian.smul_one_le_iff_le_eigenvalues]
  intro k
  have hdet_eq : (cpOp AR 1).det = ((cpOp A 1).det : ℝ) := by
    have h := cpOp_map (Int.castRingHom ℝ) A 1
    rw [map_one_hom] at h
    have h' : (cpOp A 1).map (Int.castRingHom ℝ) = cpOp AR 1 := h
    rw [← h', det_map_hom, Int.coe_castRingHom]
  have hdet_ge : (1 : ℝ) ≤ (cpOp AR 1).det := by
    have hpos : (0 : ℤ) < (cpOp A 1).det := by exact_mod_cast (hdet_eq ▸ hL.det_pos)
    rw [hdet_eq]
    exact_mod_cast hpos
  have hev_le (i : Fin n) : hL.isHermitian.eigenvalues i ≤ K :=
    (single_le_sum (fun j _ => (hL.eigenvalues_pos j).le) (mem_univ i)).trans
      ((show ∑ j : Fin n, hL.isHermitian.eigenvalues j = (cpOp AR 1).trace by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          hL.isHermitian.trace_eq_sum_eigenvalues.symm).le.trans (trace_cpOp_one_le A hA))
  have hprod_le : (cpOp AR 1).det ≤ hL.isHermitian.eigenvalues k * K ^ (n - 1) := by
    rw [show (cpOp AR 1).det = ∏ i : Fin n, hL.isHermitian.eigenvalues i by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hL.isHermitian.det_eq_prod_eigenvalues,
      ← Finset.mul_prod_erase univ _ (mem_univ k)]
    exact mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun i _ => (hL.eigenvalues_pos i).le)
      fun i _ => hev_le i).trans_eq (by
        rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]))
      (hL.eigenvalues_pos k).le
  have hKn_le : K ^ (n - 1) ≤ ggowAlpha n m M := by
    by_cases hK1 : K ≤ 1
    · exact (pow_le_one₀ (by positivity) hK1).trans (by linarith [two_le_ggowAlpha n m M])
    · exact (pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1)).trans (le_max_right _ _)
  rw [inv_le_iff_one_le_mul₀' (by linarith [two_le_ggowAlpha n m M])]
  linarith [hdet_ge.trans (hprod_le.trans
    (mul_le_mul_of_nonneg_left hKn_le (hL.eigenvalues_pos k).le))]

private theorem cpDual_one_bounds {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef) :
    (ggowAlpha n m M)⁻¹ • 1 ≤ cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 ∧
      cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 ≤ ggowAlpha n m M • 1 := by
  have hAt : ∀ i r c, |(A i)ᵀ r c| ≤ (M : ℤ) := fun i r c => hA i c r
  rw [cpDual_eq_cpOp_transpose] at hR ⊢
  exact ⟨by simpa only [transpose_map] using
      inv_ggowAlpha_le_cpOp_one (fun i => (A i)ᵀ) hAt (by simpa only [transpose_map] using hR),
    by simpa only [transpose_map] using cpOp_one_le_ggowAlpha (fun i => (A i)ᵀ) hAt⟩

private theorem cpOp_or_cpDual_inv_loewner {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    {X : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : c⁻¹ • 1 ≤ X) (hhi : X ≤ c • 1) (useOp : Bool) :
    let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
    let V := if useOp then cpOp AR X⁻¹ else cpDual AR X⁻¹
    (c * ggowAlpha n m M)⁻¹ • 1 ≤ V ∧ V ≤ (c * ggowAlpha n m M) • 1 := by
  let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
  set α := ggowAlpha n m M
  obtain ⟨_, _, hinv_lo, hinv_hi⟩ := posDef_and_inv_loewner (inv_pos.mpr hc) hlo hhi
  rw [inv_inv] at hinv_hi
  have hstep (op : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (hmono : ∀ {Y Z}, Y ≤ Z → op Y ≤ op Z)
      (hsmul : ∀ (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ), op (r • Y) = r • op Y)
      (ho_lo : α⁻¹ • 1 ≤ op 1) (ho_hi : op 1 ≤ α • 1) :
      (c * α)⁻¹ • 1 ≤ op X⁻¹ ∧ op X⁻¹ ≤ (c * α) • 1 :=
    ⟨(by rw [mul_inv, ← smul_smul] : (c * α)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        c⁻¹ • (α⁻¹ • 1)).le.trans
        ((smul_loewner_mono (by positivity) ho_lo).trans_eq (hsmul c⁻¹ 1).symm |>.trans
          (hmono hinv_lo)),
     (hmono hinv_hi).trans_eq (hsmul c 1) |>.trans
        ((smul_loewner_mono hc.le ho_hi).trans_eq (smul_smul c α 1))⟩
  cases useOp
  · exact hstep (cpDual AR) (cpDual_mono AR) (cpDual_smul AR)
      (cpDual_one_bounds A hA hR).1 (cpDual_one_bounds A hA hR).2
  · exact hstep (cpOp AR) (cpOp_mono AR) (cpOp_smul AR)
      (inv_ggowAlpha_le_cpOp_one A hA hL) (cpOp_one_le_ggowAlpha A hA)

/-- **GGOW Proposition 4.1 operator-norm bound for `cpOp`**
([GargGurvitsOliveiraWigderson2020, Sec. 4.1, Prop. 4.1, pp. 35-36], with the `n = 1` fix):
for every real matrix `X`, `‖cpOp A X‖ ≤ ggowAlpha n m M * ‖X‖`. -/
theorem opNorm_cpOp_le_ggowAlpha {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) X‖ ≤ ggowAlpha n m M * ‖X‖ := by
  let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
  have hα_nn : 0 ≤ ggowAlpha n m M := by linarith [two_le_ggowAlpha n m M]
  have hT1 := cpOp_one_le_ggowAlpha A hA
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ (mul_nonneg hα_nn (norm_nonneg X))
    fun u v hu hv => ?_
  let p (w : EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((AR i)ᵀ *ᵥ w.ofLp)
  have hquad (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ ≤ 1) :
      ∑ i : Fin m, ‖p w i‖ ^ 2 ≤ ggowAlpha n m M := by
    have hsum : ∑ i : Fin m, ‖p w i‖ ^ 2 = w.ofLp ⬝ᵥ (cpOp AR 1 *ᵥ w.ofLp) := by
      simp only [cpOp, Matrix.mul_one, sum_mulVec, dotProduct_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp only [p, dotProduct, sq]
    have hpsd := (Matrix.le_iff.mp hT1).dotProduct_mulVec_nonneg w.ofLp
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
    have hw_sq : w.ofLp ⬝ᵥ w.ofLp ≤ 1 := by
      simpa only [dotProduct, sq] using (EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).mp hw
    exact hsum.le.trans (hpsd.trans ((mul_le_mul_of_nonneg_left hw_sq hα_nn).trans_eq (mul_one _)))
  have hinner : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (cpOp AR X) v) =
      ∑ i : Fin m, inner ℝ (p u i) (Matrix.toEuclideanCLM (𝕜 := ℝ) X (p v i)) := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [cpOp, sum_mulVec, dotProduct_sum, Matrix.inner_toEuclideanCLM, p]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hterm (i : Fin m) :
      inner ℝ (p u i) (Matrix.toEuclideanCLM (𝕜 := ℝ) X (p v i)) ≤ ‖X‖ * (‖p u i‖ * ‖p v i‖) := by
    calc inner ℝ (p u i) (Matrix.toEuclideanCLM (𝕜 := ℝ) X (p v i))
        ≤ ‖p u i‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X (p v i)‖ := real_inner_le_norm _ _
      _ ≤ ‖p u i‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ * ‖p v i‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) X).le_opNorm _)
            (norm_nonneg _)
      _ = ‖X‖ * (‖p u i‖ * ‖p v i‖) := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          ring
  have hcs : ∑ i : Fin m, ‖p u i‖ * ‖p v i‖ ≤ ggowAlpha n m M :=
    (sq_le_sq₀ (sum_nonneg fun _ _ => by positivity) hα_nn).mp <|
      (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖p u i‖) (fun i => ‖p v i‖)).trans <|
        (mul_le_mul (hquad u hu) (hquad v hv) (sum_nonneg fun _ _ => sq_nonneg _) hα_nn).trans_eq
          (sq _).symm
  rw [hinner]
  exact ((sum_le_sum fun i _ => hterm i).trans_eq (mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hcs (norm_nonneg X)).trans_eq (mul_comm _ _))

/-- **GGOW Proposition 4.1 operator-norm bound for `cpDual`**: for every real matrix `X`,
`‖cpDual A X‖ ≤ ggowAlpha n m M * ‖X‖`. -/
theorem opNorm_cpDual_le_ggowAlpha {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) X‖ ≤ ggowAlpha n m M * ‖X‖ := by
  rw [cpDual_eq_cpOp_transpose]
  simpa only [transpose_map] using
    opNorm_cpOp_le_ggowAlpha (fun i => (A i)ᵀ) (fun i r c => hA i c r) X

/-- **GGOW Proposition 4.1 spectral bounds on `seqS`**
([GargGurvitsOliveiraWigderson2020, Sec. 4.1, Prop. 4.1, pp. 35-36], with the `n = 1` fix):
for every `j : ℕ`, `α⁻ʲ • 1 ≤ seqS A j ≤ αʲ • 1`. -/
theorem seqS_loewner_bounds {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef) (j : ℕ) :
    (ggowAlpha n m M ^ j)⁻¹ • 1 ≤ seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j ∧
      seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j ≤ (ggowAlpha n m M ^ j) • 1 := by
  have hα_pos : 0 < ggowAlpha n m M := by linarith [two_le_ggowAlpha n m M]
  induction j using Nat.twoStepInduction with
  | zero => simp [seqS_zero]
  | one => simpa only [seqS_one, pow_one] using cpDual_one_bounds A hA hR
  | more k _ ih1 =>
    rw [seqS_add_two]
    have hstep := cpOp_or_cpDual_inv_loewner A hA hL hR (pow_pos hα_pos (k + 1))
      ih1.1 ih1.2 (decide (k % 2 = 0))
    simpa only [pow_succ, decide_eq_true_eq] using hstep

/-- **GGOW Proposition 4.1 entrywise magnitude bound on `seqS`**:
`|seqS A j r c| ≤ ggowAlpha n m M ^ j`. -/
theorem abs_seqS_entry_le {m n M : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef) (j : ℕ) (r c : Fin n) :
    |seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j r c| ≤ ggowAlpha n m M ^ j := by
  have hop := opNorm_le_of_posDef_le (seqS_posDef hL hR j)
    (pow_nonneg (by linarith [two_le_ggowAlpha n m M]) j) (seqS_loewner_bounds A hA hL hR j).2
  have hent := Matrix.norm_apply_le_l2_opNorm
    (seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) r c
  rw [Real.norm_eq_abs] at hent
  exact hent.trans hop

/-! ### Section 3: Dyadic truncation `truncRat`, `truncSeqU`, and `truncDsDist` -/

/-- Dyadic rational truncation to `P` fractional bits: `⌊q * 2^P⌋ / 2^P`. -/
def truncRat (P : ℕ) (q : ℚ) : ℚ :=
  (Rat.floor (q * (2 : ℚ) ^ P) : ℚ) / (2 : ℚ) ^ P

/-- Defining equation for `truncRat`. -/
@[scoped grind =]
theorem truncRat_eq (P : ℕ) (q : ℚ) :
    truncRat P q = (Rat.floor (q * (2 : ℚ) ^ P) : ℚ) / (2 : ℚ) ^ P := by
  unfold truncRat
  rfl

/-- Truncating an integer-valued rational leaves it unchanged. -/
@[simp, scoped grind =]
theorem truncRat_intCast (P : ℕ) (z : ℤ) : truncRat P (z : ℚ) = z := by
  have hmul : (z : ℚ) * (2 : ℚ) ^ P = ((z * (2 : ℤ) ^ P : ℤ) : ℚ) := by
    push_cast
    ring
  rw [truncRat_eq, hmul,
    show Rat.floor ((z * (2 : ℤ) ^ P : ℤ) : ℚ) = z * (2 : ℤ) ^ P by
      rw [Rat.floor_def, Rat.num_intCast, Rat.den_intCast, Nat.cast_one, Int.ediv_one]]
  push_cast
  field_simp

/-- Truncating a natural-valued rational leaves it unchanged. -/
@[simp, scoped grind =]
theorem truncRat_natCast (P : ℕ) (k : ℕ) : truncRat P (k : ℚ) = k := by
  simpa only [Int.cast_natCast] using truncRat_intCast P (k : ℤ)

/-- Truncating `0` gives `0`. -/
@[simp, scoped grind =]
theorem truncRat_zero (P : ℕ) : truncRat P 0 = 0 := by
  simpa only [Nat.cast_zero] using truncRat_natCast P 0

/-- Truncating `1` gives `1`. -/
@[simp, scoped grind =]
theorem truncRat_one (P : ℕ) : truncRat P 1 = 1 := by
  simpa only [Nat.cast_one] using truncRat_natCast P 1

/-- The denominator of `truncRat P q` divides `2 ^ P`. -/
theorem truncRat_den_dvd (P : ℕ) (q : ℚ) : (truncRat P q).den ∣ 2 ^ P := by
  rw [truncRat_eq, show (Rat.floor (q * (2 : ℚ) ^ P) : ℚ) / (2 : ℚ) ^ P =
      Rat.divInt (Rat.floor (q * (2 : ℚ) ^ P)) ((2 ^ P : ℕ) : ℤ) by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

scoped grind_pattern truncRat_den_dvd => truncRat P q

/-- Dyadic truncation error is strictly less than `2 ^ (-P)`. -/
theorem abs_sub_truncRat_lt (P : ℕ) (q : ℚ) : |q - truncRat P q| < ((2 : ℚ) ^ P)⁻¹ := by
  rw [truncRat_eq]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hlo : (Rat.floor (q * (2 : ℚ) ^ P) : ℚ) ≤ q * (2 : ℚ) ^ P := Int.floor_le _
  have hhi : q * (2 : ℚ) ^ P < (Rat.floor (q * (2 : ℚ) ^ P) : ℚ) + 1 := Int.lt_floor_add_one _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h2pos).mpr hlo)), ← one_div,
    sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]
  linarith

scoped grind_pattern abs_sub_truncRat_lt => truncRat P q

/-- Operator-norm error of entrywise dyadic truncation on `n × n` rational matrices:
`‖X - X.map (truncRat P)‖ ≤ n * 2 ^ (-P)`. -/
theorem opNorm_sub_map_truncRat_le {n : ℕ} (P : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) :
    ‖X.map (Rat.cast : ℚ → ℝ) - (X.map (truncRat P)).map (Rat.cast : ℚ → ℝ)‖ ≤
      (n : ℝ) * ((2 : ℝ) ^ P)⁻¹ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.opNorm_toEuclideanCLM_le_of_abs_entry
    (E := X.map (Rat.cast : ℚ → ℝ) - (X.map (truncRat P)).map (Rat.cast : ℚ → ℝ))
    (b := ((2 : ℝ) ^ P)⁻¹) fun r c => ?_).trans_eq (by simp only [Fintype.card_fin])
  simp only [Matrix.sub_apply, Matrix.map_apply]
  have hR := Rat.cast_le (K := ℝ).mpr (abs_sub_truncRat_lt P (X r c)).le
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using hR

/-- Dyadic-truncated rational scaling sequence `U_0 = 1`, `U_1 = trunc(T*(1))`,
`U_{j+2} = trunc(T(U_{j+1}⁻¹))` for even `j`, `U_{j+2} = trunc(T*(U_{j+1}⁻¹))` for odd `j`. -/
noncomputable def truncSeqU {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P : ℕ) :
    ℕ → Matrix (Fin n) (Fin n) ℚ
  | 0 => 1
  | 1 => (cpDual A 1).map (truncRat P)
  | j + 2 =>
    (if j % 2 = 0 then cpOp A (truncSeqU A P (j + 1))⁻¹
     else cpDual A (truncSeqU A P (j + 1))⁻¹).map (truncRat P)

/-- Initial truncated iterate `truncSeqU A P 0 = 1`. -/
@[simp, scoped grind =]
theorem truncSeqU_zero {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P : ℕ) :
    truncSeqU A P 0 = 1 := by conv_lhs => unfold truncSeqU

/-- First truncated iterate `truncSeqU A P 1 = (cpDual A 1).map (truncRat P)`. -/
@[simp, scoped grind =]
theorem truncSeqU_one {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P : ℕ) :
    truncSeqU A P 1 = (cpDual A 1).map (truncRat P) := by conv_lhs => unfold truncSeqU

/-- Recurrence step for `truncSeqU A P (j + 2)`. -/
@[scoped grind =]
theorem truncSeqU_add_two {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P j : ℕ) :
    truncSeqU A P (j + 2) =
      (if j % 2 = 0 then cpOp A (truncSeqU A P (j + 1))⁻¹
       else cpDual A (truncSeqU A P (j + 1))⁻¹).map (truncRat P) := by
  conv_lhs => unfold truncSeqU

/-- Every truncated iterate `truncSeqU A P j` is symmetric. -/
@[simp, scoped grind =]
theorem truncSeqU_transpose {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P j : ℕ) :
    (truncSeqU A P j)ᵀ = truncSeqU A P j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [truncSeqU_zero]
  | one => rw [truncSeqU_one, ← transpose_map, cpDual_transpose, transpose_one]
  | more j _ ih1 =>
    rw [truncSeqU_add_two, ← transpose_map]
    split_ifs
    · rw [cpOp_transpose, transpose_nonsing_inv, ih1]
    · rw [cpDual_transpose, transpose_nonsing_inv, ih1]

/-- Every entry of `truncSeqU A P j` has denominator dividing `2 ^ P`. -/
theorem truncSeqU_den_dvd {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P j : ℕ)
    (r c : Fin n) : (truncSeqU A P j r c).den ∣ 2 ^ P := by
  match j with
  | 0 =>
    rw [truncSeqU_zero, Matrix.one_apply]
    split_ifs <;> simp
  | 1 => simpa only [truncSeqU_one, Matrix.map_apply] using truncRat_den_dvd P _
  | j' + 2 => simpa only [truncSeqU_add_two, Matrix.map_apply] using truncRat_den_dvd P _

scoped grind_pattern truncSeqU_den_dvd => truncSeqU A P j r c

/-- Rational doubly-stochastic distance estimator `tr(((U_j⁻¹ U_{j+2}) - 1)²)`. -/
noncomputable def truncDsDist {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P j : ℕ) : ℚ :=
  (((truncSeqU A P j)⁻¹ * truncSeqU A P (j + 2) - 1) ^ 2).trace

/-- Defining equation for `truncDsDist`. -/
@[scoped grind =]
theorem truncDsDist_eq {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P j : ℕ) :
    truncDsDist A P j = (((truncSeqU A P j)⁻¹ * truncSeqU A P (j + 2) - 1) ^ 2).trace := by
  unfold truncDsDist
  rfl

/-! ### Section 4: GGOW Lemmas 4.2, 4.3, and 4.4 -/

private theorem truncSeqU_zero_real {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (P : ℕ) :
    (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P 0).map (Rat.cast : ℚ → ℝ) = 1 := by
  rw [truncSeqU_zero]
  exact map_one_hom (Rat.castHom ℝ)

private theorem truncSeqU_one_real {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (P : ℕ) :
    (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P 1).map (Rat.cast : ℚ → ℝ) =
      cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
  have hQ : cpDual (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1 =
      (cpDual A 1).map (Int.cast : ℤ → ℚ) := by
    have h := (cpDual_map (Int.castRingHom ℚ) A 1).symm
    rw [map_one_hom] at h
    exact h
  have hU1 : truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P 1 =
      (cpDual A 1).map (Int.cast : ℤ → ℚ) := by
    rw [truncSeqU_one, hQ]
    ext r c
    simp only [Matrix.map_apply, truncRat_intCast]
  rw [hU1, map_ratCast_intCast]
  have hR := cpDual_map (Int.castRingHom ℝ) A 1
  rw [map_one_hom] at hR
  exact hR

private noncomputable def truncPreStep {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (P k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  if k % 2 = 0 then cpOp A (truncSeqU A P (k + 1))⁻¹ else cpDual A (truncSeqU A P (k + 1))⁻¹

private theorem truncPreStep_props {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (P k : ℕ) :
    let AQ := fun i => (A i).map (Int.cast : ℤ → ℚ)
    let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
    let V := (truncPreStep AQ P k).map (Rat.cast : ℚ → ℝ)
    let U2 := (truncSeqU AQ P (k + 2)).map (Rat.cast : ℚ → ℝ)
    V = (if decide (k % 2 = 0) then cpOp AR ((truncSeqU AQ P (k + 1)).map (Rat.cast : ℚ → ℝ))⁻¹
         else cpDual AR ((truncSeqU AQ P (k + 1)).map (Rat.cast : ℚ → ℝ))⁻¹) ∧
      (V - U2).IsHermitian ∧ ‖V - U2‖ ≤ (n : ℝ) * ((2 : ℝ) ^ P)⁻¹ := by
  let AQ := fun i => (A i).map (Int.cast : ℤ → ℚ)
  let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
  have hinvR : (truncSeqU AQ P (k + 1))⁻¹.map (Rat.cast : ℚ → ℝ) =
      ((truncSeqU AQ P (k + 1)).map (Rat.cast : ℚ → ℝ))⁻¹ :=
    Cslib.ForMathlib.Matrix.map_nonsing_inv (Rat.castHom ℝ) _
  have hAQ_R : (fun i => (AQ i).map (Rat.cast : ℚ → ℝ)) = AR :=
    funext fun i => map_ratCast_intCast (A i)
  have hVt : (truncPreStep AQ P k)ᵀ = truncPreStep AQ P k := by
    dsimp only [truncPreStep]
    split_ifs <;> simp only [cpOp_transpose, cpDual_transpose, transpose_nonsing_inv,
      truncSeqU_transpose]
  refine ⟨?_, ?_, by simpa only [truncSeqU_add_two, truncPreStep] using
      opNorm_sub_map_truncRat_le P (truncPreStep AQ P k)⟩
  · dsimp only [truncPreStep]
    by_cases hmod : k % 2 = 0 <;> simp only [hmod, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    · simpa only [Rat.coe_castHom, hinvR, hAQ_R] using
        cpOp_map (Rat.castHom ℝ) AQ (truncSeqU AQ P (k + 1))⁻¹
    · simpa only [Rat.coe_castHom, hinvR, hAQ_R] using
        cpDual_map (Rat.castHom ℝ) AQ (truncSeqU AQ P (k + 1))⁻¹
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      ← transpose_map, ← transpose_map, hVt, truncSeqU_transpose]

/-- **GGOW Lemma 4.2** ([GargGurvitsOliveiraWigderson2020, Sec. 4.1, Lemma 4.2, pp. 36-37]):
when `n * 2 ^ (-P) ≤ ((2 * ggowAlpha n m M) ^ T)⁻¹`, every truncated iterate `j ≤ T` is positive
definite and satisfies `((2 α)^j)⁻¹ • 1 ≤ U_j ≤ (2 α)^j • 1`. -/
theorem truncSeqU_posDef_and_loewner_bounds {m n M P T : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hP : (n : ℝ) * ((2 : ℝ) ^ P)⁻¹ ≤ ((2 * ggowAlpha n m M) ^ T)⁻¹) {j : ℕ} (hj : j ≤ T) :
    let U := (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P j).map (Rat.cast : ℚ → ℝ)
    U.PosDef ∧ ((2 * ggowAlpha n m M) ^ j)⁻¹ • 1 ≤ U ∧
      U ≤ ((2 * ggowAlpha n m M) ^ j) • 1 := by
  set α := ggowAlpha n m M
  set β := 2 * α
  set δ := (n : ℝ) * ((2 : ℝ) ^ P)⁻¹
  have hα2 : 2 ≤ α := two_le_ggowAlpha n m M
  have hβ4 : 4 ≤ β := by linarith
  induction j using Nat.twoStepInduction with
  | zero =>
    simpa only [truncSeqU_zero_real, pow_zero, inv_one, one_smul] using
      ⟨PosDef.one, le_rfl, le_rfl⟩
  | one =>
    simpa only [truncSeqU_one_real, pow_one] using
      ⟨hR, (smul_le_smul_one (inv_anti₀ (by linarith) (by linarith))).trans
          (cpDual_one_bounds A hA hR).1,
        (cpDual_one_bounds A hA hR).2.trans (smul_le_smul_one (by linarith))⟩
  | more k _ ih1 =>
    obtain ⟨_, hUk_lo, hUk_hi⟩ := ih1 (by omega)
    obtain ⟨hVR, hE_herm, hE_norm⟩ := truncPreStep_props A P k
    have hV := cpOp_or_cpDual_inv_loewner A hA hL hR
      (pow_pos (by linarith : 0 < β) (k + 1)) hUk_lo hUk_hi (decide (k % 2 = 0))
    dsimp only at hV
    rw [← hVR] at hV
    obtain ⟨hE_lo, hE_hi⟩ := (opNorm_le_iff_loewner hE_herm (by positivity)).mp hE_norm
    have hδ_le : δ ≤ (β ^ (k + 2))⁻¹ :=
      hP.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hj))
    have hβ_pow : β ^ (k + 2) = 2 * (β ^ (k + 1) * α) := by
      rw [pow_succ, show β = 2 * α from rfl]
      ring
    have hlo_sc : (β ^ (k + 2))⁻¹ ≤ (β ^ (k + 1) * α)⁻¹ - δ := by
      have : (β ^ (k + 1) * α)⁻¹ = 2 * (β ^ (k + 2))⁻¹ := by
        rw [hβ_pow, mul_inv]
        ring
      linarith
    have hhi_sc : β ^ (k + 1) * α + δ ≤ β ^ (k + 2) := by
      nlinarith [one_le_pow₀ (a := β) (n := k + 1) (by linarith),
        hδ_le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (a := β) (n := k + 2) (by linarith)))]
    let V := (truncPreStep (fun i => (A i).map (Int.cast : ℤ → ℚ)) P k).map (Rat.cast : ℚ → ℝ)
    let U2 := (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P (k + 2)).map (Rat.cast : ℚ → ℝ)
    have hlo : (β ^ (k + 2))⁻¹ • 1 ≤ U2 := (smul_le_smul_one hlo_sc).trans <| by
      rw [Matrix.le_iff, sub_smul, show U2 - ((β ^ (k + 1) * α)⁻¹ • 1 - δ • 1) =
        (V - (β ^ (k + 1) * α)⁻¹ • 1) + (δ • 1 - (V - U2)) by abel]
      exact (Matrix.le_iff.mp hV.1).add (Matrix.le_iff.mp hE_hi)
    have hhi : U2 ≤ (β ^ (k + 2)) • 1 := (by
      rw [Matrix.le_iff, add_smul, show (β ^ (k + 1) * α) • 1 + δ • 1 - U2 =
        ((β ^ (k + 1) * α) • 1 - V) + ((V - U2) - (-δ) • 1) by
          rw [neg_smul]
          abel]
      exact (Matrix.le_iff.mp hV.2).add (Matrix.le_iff.mp hE_lo) :
        U2 ≤ (β ^ (k + 1) * α + δ) • 1).trans (smul_le_smul_one hhi_sc)
    exact ⟨Cslib.ForMathlib.Matrix.posDef_of_le
      (PosDef.one.smul (inv_pos.mpr (pow_pos (by linarith) (k + 2)))) hlo, hlo, hhi⟩

/-- Rational invertibility of every truncated iterate `j ≤ T` under the Lemma 4.2 precision
condition. -/
theorem truncSeqU_det_ne_zero {m n M P T : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hP : (n : ℝ) * ((2 : ℝ) ^ P)⁻¹ ≤ ((2 * ggowAlpha n m M) ^ T)⁻¹) {j : ℕ} (hj : j ≤ T) :
    (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P j).det ≠ 0 := by
  intro h0
  refine (truncSeqU_posDef_and_loewner_bounds A hA hL hR hP hj).1.det_pos.ne' ?_
  change ((truncSeqU _ P j).map (Rat.castHom ℝ)).det = 0
  rw [det_map_hom, h0, map_zero]

private theorem opNorm_seqS_and_truncSeqU_le {m n M P T : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hP : (n : ℝ) * ((2 : ℝ) ^ P)⁻¹ ≤ ((2 * ggowAlpha n m M) ^ T)⁻¹) {j : ℕ} (hj : j ≤ T) :
    let Sj := seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j
    let Uj := (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P j).map (Rat.cast : ℚ → ℝ)
    ‖Sj‖ ≤ ggowAlpha n m M ^ j ∧ ‖Sj⁻¹‖ ≤ ggowAlpha n m M ^ j ∧
      ‖Uj‖ ≤ (2 * ggowAlpha n m M) ^ j ∧ ‖Uj⁻¹‖ ≤ (2 * ggowAlpha n m M) ^ j := by
  have hα_pos : 0 < ggowAlpha n m M := by linarith [two_le_ggowAlpha n m M]
  have hS := seqS_loewner_bounds A hA hL hR j
  obtain ⟨hS_pd, hSi_pd, _, hSi_hi⟩ :=
    posDef_and_inv_loewner (inv_pos.mpr (pow_pos hα_pos j)) hS.1 hS.2
  obtain ⟨hU_pd, hU_lo, hU_hi⟩ := truncSeqU_posDef_and_loewner_bounds A hA hL hR hP hj
  obtain ⟨_, hUi_pd, _, hUi_hi⟩ :=
    posDef_and_inv_loewner (inv_pos.mpr (pow_pos (by linarith) j)) hU_lo hU_hi
  rw [inv_inv] at hSi_hi hUi_hi
  exact ⟨opNorm_le_of_posDef_le hS_pd (by positivity) hS.2,
    opNorm_le_of_posDef_le hSi_pd (by positivity) hSi_hi,
    opNorm_le_of_posDef_le hU_pd (by positivity) hU_hi,
    opNorm_le_of_posDef_le hUi_pd (by positivity) hUi_hi⟩

/-- **GGOW Lemma 4.3** ([GargGurvitsOliveiraWigderson2020, Sec. 4.1, Lemma 4.3, p. 37]):
under the Lemma 4.2 precision condition,
`‖seqS A j - truncSeqU A P j‖ ≤ (2 * ggowAlpha n m M) ^ (j ^ 2) * (n * 2 ^ (-P))`. -/
theorem opNorm_seqS_sub_truncSeqU_le {m n M P T : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hP : (n : ℝ) * ((2 : ℝ) ^ P)⁻¹ ≤ ((2 * ggowAlpha n m M) ^ T)⁻¹) {j : ℕ} (hj : j ≤ T) :
    ‖seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j -
        (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P j).map (Rat.cast : ℚ → ℝ)‖ ≤
      (2 * ggowAlpha n m M) ^ (j ^ 2) * ((n : ℝ) * ((2 : ℝ) ^ P)⁻¹) := by
  let AR := fun i => (A i).map (Int.cast : ℤ → ℝ)
  set α := ggowAlpha n m M
  set β := 2 * α
  set δ := (n : ℝ) * ((2 : ℝ) ^ P)⁻¹
  have hα2 : 2 ≤ α := two_le_ggowAlpha n m M
  have hβ4 : 4 ≤ β := by linarith
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [seqS_zero, truncSeqU_zero_real, sub_self, norm_zero]
    positivity
  | one =>
    rw [seqS_one, truncSeqU_one_real, sub_self, norm_zero]
    positivity
  | more k _ ih1 =>
    have hk1 : k + 1 ≤ T := by omega
    have hih := ih1 hk1
    let S1 := seqS AR (k + 1)
    let U1 := (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P (k + 1)).map (Rat.cast : ℚ → ℝ)
    let V := (truncPreStep (fun i => (A i).map (Int.cast : ℤ → ℚ)) P k).map (Rat.cast : ℚ → ℝ)
    have hU1_pd := (truncSeqU_posDef_and_loewner_bounds A hA hL hR hP hk1).1
    obtain ⟨_, hS1i_norm, _, hU1i_norm⟩ :=
      opNorm_seqS_and_truncSeqU_le A hA hL hR hP hk1
    obtain ⟨hVR, _, htrunc_err⟩ := truncPreStep_props A P k
    have hinv_diff : ‖S1⁻¹ - U1⁻¹‖ ≤ α ^ (k + 1) * β ^ (k + 1) * ‖S1 - U1‖ :=
      (opNorm_inv_sub_inv_le (seqS_posDef hL hR (k + 1)).det_pos.ne'.isUnit
        hU1_pd.det_pos.ne'.isUnit).trans (by gcongr)
    have hop_diff : ‖seqS AR (k + 2) - V‖ ≤ α * ‖S1⁻¹ - U1⁻¹‖ := by
      dsimp only [V]
      rw [seqS_add_two, hVR]
      by_cases hmod : k % 2 = 0 <;> simp only [hmod, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      · rw [← cpOp_sub]
        exact opNorm_cpOp_le_ggowAlpha A hA _
      · rw [cpDual_eq_cpOp_transpose, cpDual_eq_cpOp_transpose, ← cpOp_sub,
          ← cpDual_eq_cpOp_transpose]
        exact opNorm_cpDual_le_ggowAlpha A hA _
    have hadd := sub_add_sub_cancel (seqS AR (k + 2)) V _ ▸
      norm_add_le (seqS AR (k + 2) - V)
        (V - (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P (k + 2)).map (Rat.cast : ℚ → ℝ))
    have h2α : 2 * α ^ (k + 2) ≤ β ^ (k + 2) :=
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega))
        (by positivity)).trans_eq (mul_pow _ _ _).symm
    have hhalf : 2 * (α * (α ^ (k + 1) * β ^ (k + 1) * ‖S1 - U1‖)) ≤ β ^ ((k + 2) ^ 2) * δ :=
      (by ring : 2 * (α * (α ^ (k + 1) * β ^ (k + 1) * ‖S1 - U1‖)) =
          (2 * α ^ (k + 2)) * β ^ (k + 1) * ‖S1 - U1‖).le.trans <|
        ((by gcongr : _ ≤ β ^ (k + 2) * β ^ (k + 1) * (β ^ ((k + 1) ^ 2) * δ)).trans_eq (by
          rw [← mul_assoc, ← pow_add, ← pow_add,
            show k + 2 + (k + 1) + (k + 1) ^ 2 = (k + 2) ^ 2 by ring]))
    have h2δ : 2 * δ ≤ β ^ ((k + 2) ^ 2) * δ := mul_le_mul_of_nonneg_right
      ((by linarith : (2 : ℝ) ≤ β).trans (le_self_pow₀ (by linarith) (by positivity)))
      (by positivity)
    have hα_mul : α * ‖S1⁻¹ - U1⁻¹‖ ≤ α * (α ^ (k + 1) * β ^ (k + 1) * ‖S1 - U1‖) := by gcongr
    linarith

/-- Explicit polynomial precision bit-count for GGOW Algorithm `G'`. -/
def ggowTruncBits (n m M : ℕ) : ℕ :=
  12 * (ggowIterBound n m M + 1) ^ 2 * (1 + n * Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)) +
    3 * Nat.clog 2 (n + 2) + 8

/-- Defining equation for `ggowTruncBits`. -/
theorem ggowTruncBits_eq (n m M : ℕ) :
    ggowTruncBits n m M =
      12 * (ggowIterBound n m M + 1) ^ 2 * (1 + n * Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)) +
        3 * Nat.clog 2 (n + 2) + 8 := by
  unfold ggowTruncBits
  rfl

private theorem two_mul_ggowAlpha_le_two_pow {n m M : ℕ} (hn : 1 ≤ n) :
    2 * ggowAlpha n m M ≤ (2 : ℝ) ^ (1 + n * Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)) := by
  set c := Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)
  have hc1 : 1 ≤ c := Nat.clog_pos (by norm_num) (by omega)
  have hK_le : (M : ℝ) ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by norm_num) _)
  have hα_le : ggowAlpha n m M ≤ (2 : ℝ) ^ (n * c) := by
    rw [ggowAlpha_eq, max_le_iff]
    exact ⟨le_self_pow₀ (by norm_num) (Nat.ne_of_gt (Nat.mul_pos hn hc1)),
      (pow_le_pow_left₀ (by positivity) hK_le n).trans_eq (by rw [← pow_mul, mul_comm])⟩
  rw [pow_add, pow_one]
  exact mul_le_mul_of_nonneg_left hα_le (by norm_num)

private theorem ggowTruncBits_sufficient {n m M : ℕ} (hn : 1 ≤ n) :
    12 * (n : ℝ) ^ 3 * (2 * ggowAlpha n m M) ^
        (ggowIterBound n m M ^ 2 + 7 * ggowIterBound n m M + 8) ≤
      (2 : ℝ) ^ ggowTruncBits n m M := by
  set t := ggowIterBound n m M
  set b := 1 + n * Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)
  have hβ_nn : 0 ≤ 2 * ggowAlpha n m M := by linarith [two_le_ggowAlpha n m M]
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
    exact_mod_cast (Nat.le_add_right n 2).trans (Nat.le_pow_clog (by norm_num) _)
  have hβpow : (2 * ggowAlpha n m M) ^ (t ^ 2 + 7 * t + 8) ≤ ((2 : ℝ) ^ b) ^ (12 * (t + 1) ^ 2) :=
    (pow_le_pow_left₀ hβ_nn (two_mul_ggowAlpha_le_two_pow hn) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by nlinarith))
  exact (mul_le_mul (mul_le_mul (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ 8)
    (pow_le_pow_left₀ (by positivity) hn_le 3) (by positivity) (by positivity))
    hβpow (pow_nonneg hβ_nn _) (by positivity)).trans_eq (by
      rw [ggowTruncBits_eq, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring)

/-- `ggowTruncBits n m M` satisfies the Lemma 4.2-4.3 precision threshold through step
`ggowIterBound n m M + 2`. -/
theorem delta_ggowTruncBits_le (n m M : ℕ) :
    (n : ℝ) * ((2 : ℝ) ^ ggowTruncBits n m M)⁻¹ ≤
      ((2 * ggowAlpha n m M) ^ (ggowIterBound n m M + 2))⁻¹ := by
  have hβ_pos : 0 < 2 * ggowAlpha n m M := by linarith [two_le_ggowAlpha n m M]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.cast_zero, zero_mul] using inv_nonneg.mpr (pow_nonneg hβ_pos.le _)
  · have hbp : 0 < (2 * ggowAlpha n m M) ^ (ggowIterBound n m M + 2) := pow_pos hβ_pos _
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := (mul_le_mul (by nlinarith [sq_nonneg ((n : ℝ) - 1)] : (n : ℝ) ≤ 12 * (n : ℝ) ^ 3)
      (pow_le_pow_right₀ (by linarith [two_le_ggowAlpha n m M])
        (by nlinarith : ggowIterBound n m M + 2 ≤
          ggowIterBound n m M ^ 2 + 7 * ggowIterBound n m M + 8))
      (pow_nonneg hβ_pos.le _) (by positivity)).trans (ggowTruncBits_sufficient hn)
    rw [mul_inv_le_iff₀ (by positivity), ← mul_le_mul_iff_left₀ hbp]
    exact h1.trans_eq (by rw [mul_right_comm, inv_mul_cancel₀ hbp.ne', one_mul])

private theorem abs_trace_sq_sub_one_diff_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    |((M - 1) ^ 2).trace - ((N - 1) ^ 2).trace| ≤ (n : ℝ) * (‖M‖ + ‖N‖ + 2) * ‖M - N‖ := by
  have htr_le (X : Matrix (Fin n) (Fin n) ℝ) : |X.trace| ≤ (n : ℝ) * ‖X‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => by
      simpa only [Matrix.diag_apply, Real.norm_eq_abs] using
        Matrix.norm_apply_le_l2_opNorm X i i).trans_eq (by simp [nsmul_eq_mul]))
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  rw [← Matrix.trace_sub, mul_assoc]
  refine (htr_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  rw [sq, sq]
  exact ((opNorm_mul_sub_mul_le (M - 1) (M - 1) (N - 1) (N - 1)).trans_eq
    (show ‖M - 1‖ * ‖M - 1 - (N - 1)‖ + ‖M - 1 - (N - 1)‖ * ‖N - 1‖ =
        (‖M - 1‖ + ‖N - 1‖) * ‖M - N‖ by
      rw [sub_sub_sub_cancel_right]
      ring)).trans (mul_le_mul_of_nonneg_right (by linarith [norm_sub_le M 1, norm_sub_le N 1])
      (norm_nonneg _))

private theorem truncDsDist_cast_eq {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (P j : ℕ) :
    (truncDsDist A P j : ℝ) =
      ((((truncSeqU A P j).map (Rat.cast : ℚ → ℝ))⁻¹ *
        (truncSeqU A P (j + 2)).map (Rat.cast : ℚ → ℝ) - 1) ^ 2).trace := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have htr (X : Matrix (Fin n) (Fin n) ℚ) : f X.trace = (X.map f).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]
  rw [truncDsDist_eq, ← Rat.coe_castHom, htr, sq, sq, Matrix.map_mul,
    Matrix.map_sub _ (map_sub f), Matrix.map_mul, Cslib.ForMathlib.Matrix.map_nonsing_inv f,
    map_one_hom f]

/-- **GGOW Lemma 4.4** ([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Lemma 4.4, pp. 40-42]):
at precision `ggowTruncBits n m M`, the rational distance estimator `truncDsDist` approximates
`dsDist (exactIter A j)` within `1 / (12 * n)` for every `j ≤ ggowIterBound n m M`. -/
theorem abs_dsDist_sub_truncDsDist_le {m n M : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    {j : ℕ} (hj : j ≤ ggowIterBound n m M) :
    |dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) -
        (truncDsDist (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits n m M) j : ℝ)| ≤
      1 / (12 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dsDist, truncDsDist]
  set P := ggowTruncBits n m M
  set β := 2 * ggowAlpha n m M
  set δ := (n : ℝ) * ((2 : ℝ) ^ P)⁻¹
  have hP := delta_ggowTruncBits_le n m M
  have hβ4 : 4 ≤ β := by linarith [two_le_ggowAlpha n m M]
  let AQ := fun i => (A i).map (Int.cast : ℤ → ℚ)
  let Sj := seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) j
  let Sj2 := seqS (fun i => (A i).map (Int.cast : ℤ → ℝ)) (j + 2)
  let Uj := (truncSeqU AQ P j).map (Rat.cast : ℚ → ℝ)
  let Uj2 := (truncSeqU AQ P (j + 2)).map (Rat.cast : ℚ → ℝ)
  obtain ⟨_, hSji_a, _, hUji_n⟩ :=
    opNorm_seqS_and_truncSeqU_le A hA hL hR hP (j := j) (by omega)
  obtain ⟨hSj2_a, _, hUj2_n, _⟩ :=
    opNorm_seqS_and_truncSeqU_le A hA hL hR hP (j := j + 2) (by omega)
  have hSji_n : ‖Sj⁻¹‖ ≤ β ^ j :=
    hSji_a.trans (pow_le_pow_left₀ (by linarith [two_le_ggowAlpha n m M]) (by linarith) j)
  have hSj2_n : ‖Sj2‖ ≤ β ^ (j + 2) :=
    hSj2_a.trans (pow_le_pow_left₀ (by linarith [two_le_ggowAlpha n m M]) (by linarith) (j + 2))
  have hUj_pd := (truncSeqU_posDef_and_loewner_bounds A hA hL hR hP (j := j) (by omega)).1
  have hmul (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : ‖X‖ ≤ β ^ j) (hY : ‖Y‖ ≤ β ^ (j + 2)) :
      ‖X * Y‖ ≤ β ^ (2 * j + 2) :=
    (l2_opNorm_mul _ _).trans ((by gcongr : _ ≤ β ^ j * β ^ (j + 2)).trans_eq
      (by rw [← pow_add, show j + (j + 2) = 2 * j + 2 by omega]))
  have hsum : ‖Sj⁻¹ * Sj2‖ + ‖Uj⁻¹ * Uj2‖ + 2 ≤ β ^ (2 * j + 3) :=
    (by nlinarith [hmul Sj⁻¹ Sj2 hSji_n hSj2_n, hmul Uj⁻¹ Uj2 hUji_n hUj2_n,
      (by linarith : (2 : ℝ) ≤ β).trans (le_self_pow₀ (a := β) (n := 2 * j + 2) (by linarith)
        (by omega))] : _ ≤ β * β ^ (2 * j + 2)).trans_eq (pow_succ' β _).symm
  have he2 := opNorm_seqS_sub_truncSeqU_le A hA hL hR hP (j := j + 2) (by omega)
  have he0 := opNorm_seqS_sub_truncSeqU_le A hA hL hR hP (j := j) (by omega)
  have hinv_e : ‖Sj⁻¹ - Uj⁻¹‖ ≤ β ^ (j ^ 2 + 2 * j) * δ :=
    ((opNorm_inv_sub_inv_le (seqS_posDef hL hR j).det_pos.ne'.isUnit
      hUj_pd.det_pos.ne'.isUnit).trans (by gcongr : _ ≤ β ^ j * β ^ j * (β ^ (j ^ 2) * δ))).trans_eq
      (by rw [← mul_assoc, ← pow_add, ← pow_add, show j + j + j ^ 2 = j ^ 2 + 2 * j by ring])
  have hdiff : ‖Sj⁻¹ * Sj2 - Uj⁻¹ * Uj2‖ ≤ β ^ (j ^ 2 + 5 * j + 5) * δ := by
    have hadd : ‖Sj⁻¹ * Sj2 - Uj⁻¹ * Uj2‖ ≤
        β ^ j * (β ^ ((j + 2) ^ 2) * δ) + β ^ (j ^ 2 + 2 * j) * δ * β ^ (j + 2) :=
      (opNorm_mul_sub_mul_le Sj⁻¹ Sj2 Uj⁻¹ Uj2).trans (by gcongr)
    have h1 : β ^ j * (β ^ ((j + 2) ^ 2) * δ) = β ^ (j ^ 2 + 5 * j + 4) * δ := by
      rw [← mul_assoc, ← pow_add, show j + (j + 2) ^ 2 = j ^ 2 + 5 * j + 4 by ring]
    have h2 : β ^ (j ^ 2 + 2 * j) * δ * β ^ (j + 2) ≤ β ^ (j ^ 2 + 5 * j + 4) * δ :=
      (by rw [mul_right_comm, ← pow_add] : _ = β ^ (j ^ 2 + 2 * j + (j + 2)) * δ).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity))
    exact (by nlinarith [show (0 : ℝ) ≤ β ^ (j ^ 2 + 5 * j + 4) * δ by positivity] :
      _ ≤ β * (β ^ (j ^ 2 + 5 * j + 4) * δ)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
  rw [dsDist_exactIter_eq_trace_seqS hL hR j,
    truncDsDist_cast_eq AQ P j,
    le_div_iff₀ (by positivity : (0 : ℝ) < 12 * n)]
  refine ((mul_le_mul_of_nonneg_right ((abs_trace_sq_sub_one_diff_le _ _).trans
    (by gcongr : _ ≤ (n : ℝ) * β ^ (2 * j + 3) * (β ^ (j ^ 2 + 5 * j + 5) * δ)))
    (by positivity)).trans_eq (by
      rw [show (n : ℝ) * β ^ (2 * j + 3) * (β ^ (j ^ 2 + 5 * j + 5) * ((n : ℝ) *
        ((2 : ℝ) ^ P)⁻¹)) * (12 * (n : ℝ)) =
        12 * (n : ℝ) ^ 3 * (β ^ (2 * j + 3) * β ^ (j ^ 2 + 5 * j + 5)) * ((2 : ℝ) ^ P)⁻¹ by ring,
        ← pow_add, show 2 * j + 3 + (j ^ 2 + 5 * j + 5) = j ^ 2 + 7 * j + 8 by ring])).trans ?_
  rw [mul_inv_le_iff₀ (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by nlinarith))
    (by positivity)).trans (ggowTruncBits_sufficient hn)

/-! ### Section 5: Polynomial entry bit-length bounds and Algorithm `G'` -/

/-- Explicit polynomial numerator bound for every entry of `truncSeqU A (ggowTruncBits n m M) j`
for `j ≤ ggowIterBound n m M + 2`, ready for multi-tape TM encoding-length invariants. -/
theorem truncSeqU_num_natAbs_le {m n M : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hL : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    (hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef)
    {j : ℕ} (hj : j ≤ ggowIterBound n m M + 2) (r c : Fin n) :
    (truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits n m M) j r c).num.natAbs ≤
      2 ^ (j * (1 + n * Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)) + ggowTruncBits n m M) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos r).ne'
  set P := ggowTruncBits n m M
  set b := 1 + n * Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2)
  set q := truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P j r c
  obtain ⟨_, _, hnorm, _⟩ :=
    opNorm_seqS_and_truncSeqU_le A hA hL hR (delta_ggowTruncBits_le n m M) hj
  have habs_R : |(q : ℝ)| ≤ (2 : ℝ) ^ (j * b) := by
    have hent := Matrix.norm_apply_le_l2_opNorm
      ((truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) P j).map (Rat.cast : ℚ → ℝ)) r c
    rw [Real.norm_eq_abs, Matrix.map_apply] at hent
    exact (hent.trans hnorm).trans
      ((pow_le_pow_left₀ (by linarith [two_le_ggowAlpha n m M])
        (two_mul_ggowAlpha_le_two_pow hn) j).trans_eq (by rw [← pow_mul, mul_comm]))
  have habs_Q : |q| ≤ (2 : ℚ) ^ (j * b) := by exact_mod_cast habs_R
  have hden_le : q.den ≤ 2 ^ P := Nat.le_of_dvd (by positivity) (truncSeqU_den_dvd _ P j r c)
  have hd_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hnum_eq : (q.num.natAbs : ℚ) = |q| * (q.den : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
      ← div_mul_cancel₀ |(q.num : ℚ)| hd_pos.ne', ← abs_of_pos hd_pos, ← abs_div, Rat.num_div_den]
  exact_mod_cast (hnum_eq.le.trans <| (mul_le_mul habs_Q (by exact_mod_cast hden_le)
    (by positivity) (by positivity)).trans_eq (pow_add _ _ _).symm)

/-- Mathematical rational decision specification of GGOW Algorithm `G'`: checks nonsingularity of
`T(1)` and `T*(1)` over `ℚ`, then tests `6 * n * truncDsDist < 1` across `j ≤ ggowIterBound n m M`.
The division-free comparison `6 * n * truncDsDist < 1` automatically accepts the vacuous `n = 0`
case. -/
noncomputable def algGPrimeDecide {m n : ℕ} (M : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℤ) : Bool :=
  let AQ : Fin m → Matrix (Fin n) (Fin n) ℚ := fun i => (A i).map (Int.cast : ℤ → ℚ)
  decide ((cpOp AQ 1).det ≠ 0) && decide ((cpDual AQ 1).det ≠ 0) &&
    (List.range (ggowIterBound n m M + 1)).any fun j =>
      decide (6 * (n : ℚ) * truncDsDist AQ (ggowTruncBits n m M) j < 1)

/-- Defining equivalence for `algGPrimeDecide M A = true`. -/
theorem algGPrimeDecide_eq_true_iff {m n : ℕ} (M : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    algGPrimeDecide M A = true ↔
      (cpOp (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1).det ≠ 0 ∧
      (cpDual (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1).det ≠ 0 ∧
      ∃ j ≤ ggowIterBound n m M,
        6 * (n : ℚ) *
          truncDsDist (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits n m M) j < 1 := by
  simp only [algGPrimeDecide, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Nat.lt_succ_iff, and_assoc]

private theorem cpOp_posDef_iff_det_rat_ne_zero {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    (cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef ↔
      (cpOp (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1).det ≠ 0 := by
  have hmap : (cpOp (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1).map (Rat.castHom ℝ) =
      cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
    have h := cpOp_map (Rat.castHom ℝ) (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1
    rw [map_one_hom] at h
    simpa only [Rat.coe_castHom, map_ratCast_intCast] using h
  rw [(cpOp_posSemidef _ PosSemidef.one).posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, ← hmap, det_map_hom, Rat.coe_castHom, Rat.cast_ne_zero]

private theorem cpDual_posDef_iff_det_rat_ne_zero {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef ↔
      (cpDual (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1).det ≠ 0 := by
  rw [cpDual_eq_cpOp_transpose, cpDual_eq_cpOp_transpose]
  simpa only [transpose_map] using cpOp_posDef_iff_det_rat_ne_zero (fun i => (A i)ᵀ)

/-- **Unconditional soundness of GGOW Algorithm `G'`**
([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2 (G'), pp. 40-42]): if
`algGPrimeDecide M A = true` for an `M`-bounded integer Kraus tuple `A`, then `A` is rank
non-decreasing. -/
theorem not_isRankDecreasing_of_algGPrimeDecide {m n M : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hacc : algGPrimeDecide M A = true) :
    ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rintro ⟨X, _, hr⟩
    have : X.rank ≤ 0 := by simpa only [Fintype.card_fin] using rank_le_card_height X
    omega
  obtain ⟨hLdet, hRdet, j, hj, hltQ⟩ := (algGPrimeDecide_eq_true_iff M A).mp hacc
  have hdiff := (abs_le.mp (abs_dsDist_sub_truncDsDist_le A hA
    ((cpOp_posDef_iff_det_rat_ne_zero A).mpr hLdet)
    ((cpDual_posDef_iff_det_rat_ne_zero A).mpr hRdet) hj)).2
  have htrunc_lt :
      (truncDsDist (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits n m M) j : ℝ) <
        1 / (6 * (n : ℝ)) :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < 6 * n)).mpr (by exact_mod_cast hltQ)
  have hds_lt : dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (n : ℝ) := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h4 : 1 / (6 * (n : ℝ)) + 1 / (12 * (n : ℝ)) < 1 / (n : ℝ) := by
      rw [lt_div_iff₀ hnR]
      field_simp
      norm_num
    linarith
  exact not_isRankDecreasing_of_exactIter_dsDist_lt hn _ j hds_lt

/-- **Unconditional exact-to-truncated completeness transfer for Algorithm `G'`**: whenever some
exact Algorithm `G` iterate `j ≤ ggowIterBound n m M` satisfies `dsDist < 1 / (12 * n)`, the
truncated rational Algorithm `G'` accepts. -/
theorem algGPrimeDecide_eq_true_of_exists_exactIter_dsDist_lt {m n M : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hex : ∃ j ≤ ggowIterBound n m M,
      dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ))) :
    algGPrimeDecide M A = true := by
  rw [algGPrimeDecide_eq_true_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simp, by simp, 0, Nat.zero_le _, by norm_num⟩
  obtain ⟨j, hj, hds⟩ := hex
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnd : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 :=
    not_isRankDecreasing_of_exactIter_dsDist_lt hn _ j
      (hds.trans (one_div_lt_one_div_of_lt hnR (by linarith)))
  have hL := cpOp_posDef_of_not_isRankDecreasing hnd PosDef.one
  have hR : (cpDual (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1).PosDef := by
    rw [cpDual_eq_cpOp_transpose]
    exact cpOp_posDef_of_not_isRankDecreasing
      (fun h => hnd ((isRankDecreasing_one_iff_transpose _).mpr h)) PosDef.one
  refine ⟨(cpOp_posDef_iff_det_rat_ne_zero A).mp hL,
    (cpDual_posDef_iff_det_rat_ne_zero A).mp hR, j, hj, ?_⟩
  have hdiff := (abs_le.mp (abs_dsDist_sub_truncDsDist_le A hA hL hR hj)).1
  have hsum : 1 / (12 * (n : ℝ)) + 1 / (12 * (n : ℝ)) = 1 / (6 * (n : ℝ)) := by
    field_simp
    ring
  have hltR : 6 * (n : ℝ) *
      (truncDsDist (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits n m M) j : ℝ) < 1 :=
    (lt_div_iff₀' (by positivity)).mp (by linarith)
  exact_mod_cast hltR

/-- Conditional decision-equivalence step for Algorithm `G'` (not the unconditional
[GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2 (G'), pp. 40-42]; unconditional capacity
lower bounds and blow-up witness construction discharging `hwit` remain open on
[#11594](https://github.com/cslib-community/cslib-frontier/issues/11594)): given a caller-supplied
hypothesis producing a small-norm blow-up witness on rank non-decreasing inputs,
`algGPrimeDecide M A = true` holds if and only if `A` is rank non-decreasing. -/
theorem algGPrimeDecide_eq_true_iff_of_blowup {m n M : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hwit : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 →
      ∃ d, 1 ≤ d ∧ ∃ D : Fin m → Matrix (Fin d) (Fin d) ℕ,
        (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0 ∧
          ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d) :
    algGPrimeDecide M A = true ↔ ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
  refine ⟨not_isRankDecreasing_of_algGPrimeDecide A hA, fun hnd => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [algGPrimeDecide_eq_true_iff]
    exact ⟨by simp, by simp, 0, Nat.zero_le _, by norm_num⟩
  · exact algGPrimeDecide_eq_true_of_exists_exactIter_dsDist_lt A hA
      ((exists_exactIter_dsDist_lt_iff_of_blowup hn A hA hwit).mpr hnd)

/-! ### Concrete `n = 1` and `n = 2` boundary witnesses -/

/-- `n = 1` witness exercising the `ggowAlpha` exponent fix (`A 0 = !![3]`, `M = 3`,
`ggowAlpha 1 1 3 = 9` whereas `(M² n² m)^(n - 1) = 1 < 9`, accepted at `j = 0`). -/
private example :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℤ := fun _ => Matrix.of fun _ _ => 3
    ggowAlpha 1 1 3 = 9 ∧ algGPrimeDecide 3 A = true := by
  intro A
  refine ⟨?_, ?_⟩
  · rw [ggowAlpha_eq]
    norm_num
  · rw [algGPrimeDecide_eq_true_iff]
    have hcp : cpOp (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1 = (9 : ℚ) • 1 := by
      ext r c
      simp [A, cpOp, Matrix.mul_apply, Subsingleton.elim r c]
      norm_num
    have hdu : cpDual (fun i => (A i).map (Int.cast : ℤ → ℚ)) 1 = (9 : ℚ) • 1 := by
      simpa only [cpDual_eq_cpOp_transpose, show (fun i => ((A i).map (Int.cast : ℤ → ℚ))ᵀ) =
        fun i => (A i).map (Int.cast : ℤ → ℚ) from rfl] using hcp
    refine ⟨?_, ?_, 0, Nat.zero_le _, ?_⟩
    · rw [hcp]
      norm_num
    · rw [hdu]
      norm_num
    · have hU1 : truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits 1 1 3) 1 =
          (9 : ℚ) • 1 := by
        rw [truncSeqU_one, hdu]
        ext r c
        simpa only [Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim r c, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, Nat.cast_ofNat] using truncRat_natCast (ggowTruncBits 1 1 3) 9
      have hinv : ((9 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))⁻¹ = (9 : ℚ)⁻¹ • 1 :=
        Matrix.inv_eq_right_inv <| by simp [smul_smul]
      have hU2 : truncSeqU (fun i => (A i).map (Int.cast : ℤ → ℚ)) (ggowTruncBits 1 1 3) 2 = 1 := by
        rw [truncSeqU_add_two]
        simp only [Nat.zero_mod, ↓reduceIte, hU1, hinv, cpOp_smul, hcp, smul_smul,
          inv_mul_cancel₀ (by norm_num : (9 : ℚ) ≠ 0), one_smul]
        ext r c
        obtain rfl := Subsingleton.elim r c
        simp
      rw [truncDsDist_eq, truncSeqU_zero, inv_one, Matrix.one_mul, hU2]
      norm_num

/-- `n = 2` diagonal witness (`A 0 = diagonal ![1, 2]`, accepted at `j = 0`) alongside the
singular `n = 2` zero tuple (rejected at Step 1). -/
private example :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ := fun _ => Matrix.diagonal ![1, 2]
    let Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ := fun _ => 0
    algGPrimeDecide 2 A = true ∧ algGPrimeDecide 1 Z = false := by
  intro A Z
  let D : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := fun _ => Matrix.diagonal ![1, 2]
  refine ⟨?_, ?_⟩
  · rw [algGPrimeDecide_eq_true_iff]
    have hAQ : (fun i => (A i).map (Int.cast : ℤ → ℚ)) = D := funext fun _ => by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A, D]
    have hcp : cpOp D 1 = Matrix.diagonal ![1, 4] := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [D, cpOp]
      norm_num
    have hdu : cpDual D 1 = Matrix.diagonal ![1, 4] := by
      simpa only [cpDual_eq_cpOp_transpose, D, diagonal_transpose] using hcp
    rw [hAQ]
    refine ⟨?_, ?_, 0, Nat.zero_le _, ?_⟩
    · rw [hcp, det_diagonal]
      norm_num
    · rw [hdu, det_diagonal]
      norm_num
    · set P := ggowTruncBits 2 1 2
      have h4 : truncRat P 4 = 4 := by simpa only [Nat.cast_ofNat] using truncRat_natCast P 4
      have hU1 : truncSeqU D P 1 = Matrix.diagonal ![1, 4] := by
        rw [truncSeqU_one, hdu]
        ext r c
        fin_cases r <;> fin_cases c <;> simp [h4]
      have hinv : (Matrix.diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ =
          Matrix.diagonal ![1, (4 : ℚ)⁻¹] := Matrix.inv_eq_right_inv <| by
        ext r c
        fin_cases r <;> fin_cases c <;> simp
      have hU2 : truncSeqU D P 2 = 1 := by
        rw [truncSeqU_add_two]
        simp only [Nat.zero_mod, ↓reduceIte, hU1, hinv,
          show cpOp D (Matrix.diagonal ![1, (4 : ℚ)⁻¹]) = 1 by
            ext r c
            fin_cases r <;> fin_cases c <;> simp [D, cpOp]
            norm_num]
        ext r c
        fin_cases r <;> fin_cases c <;> simp
      rw [truncDsDist_eq, truncSeqU_zero, inv_one, Matrix.one_mul, hU2]
      norm_num
  · rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨hdet, -⟩ := (algGPrimeDecide_eq_true_iff 1 Z).mp htrue
    exact hdet (by simp [Z, cpOp])

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
