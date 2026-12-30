/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredPreparedState
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Analysis.Normed.Module.Normalize
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Product.Split

/-!
# Single-round strategy extraction for anchored parallel repetition

From the local unitaries and prepared two-anchor state of `AnchoredPreparedState`, each prover
defines a single-round POVM on their original local Hilbert space by conjugating the coordinate-`j`
sub-effects of the averaged checked measurement by the pseudoinverse square root of the checked
effect, completing on the kernel with a default outcome. Measuring the actual checked branch
reproduces the exact joint winning probability of `C ∪ {j}` without dilating the local dimensions.
Comparing the actual branch with the prepared state bounds the winning probability of `C ∪ {j}` in
terms of the best single-round winning probability on the same spaces, the preparation error, the
two-anchor win-mass deviation, and the kernel `L¹` error.

## Main definitions

* `Cslib.PCP.AnchoredDependency.quantumWinProbOn`: probability that a repeated quantum strategy
  wins every coordinate in a subset `C`.
* `Cslib.PCP.AnchoredDependency.aliceSinglePOVM` and `Cslib.PCP.AnchoredDependency.bobSinglePOVM`:
  the pseudoinverse-conjugated coordinate-`j` POVMs on the original local Hilbert spaces.
* `Cslib.PCP.AnchoredDependency.anchoredSingleRoundStrategy`: the extracted single-round strategy
  on the original local Hilbert spaces from a winning two-anchor remaining transcript.

## Main results

* `Cslib.PCP.AnchoredDependency.checkedWinProb_eq_quantumWinProbOn`: the checked-win event in
  `transcriptLaw` has probability `quantumWinProbOn`.
* `Cslib.PCP.AnchoredDependency.quantumWinProbOn_singleton_le`: winning a single coordinate is at
  most the best single-round winning probability on the same local spaces.
* `Cslib.PCP.AnchoredDependency.pi_anchored_questions_eq_bind_questionsGivenRest`: disintegration
  of the product anchored question law along `restQuestionsLaw` and `questionsGivenRest`.
* `Cslib.PCP.AnchoredDependency.prob_singlePOVM_checkedVector` and
  `Cslib.PCP.AnchoredDependency.quantumWinProbOn_insert_eq_sum`: measuring the actual checked
  branch with `aliceSinglePOVM` and `bobSinglePOVM` reproduces the winning probability of
  `insert j C`.
* `Cslib.PCP.AnchoredDependency.anchoredPairRestScore_prepared_le`: the prepared-state winning
  score of `anchoredSingleRoundStrategy` is bounded by the single-round value `v`.
* `Cslib.PCP.AnchoredDependency.quantumWinProbOn_insert_le_of_prepared`: the single-round score
  comparison for `insert j C` from a prepared-state error bound.

## References

* [Bavarian, Vidick and Yuen, §6.1, Claim 6.3 and Claim 6.4][BavarianVidickYuen2022]
  (arXiv:1509.07466v2, printed pp. 34-36).
* Built on the anchored repetition, POVM, normalization, and `PMF` infrastructure by
  Christian Reitwiessner (`@chris-ai1`), Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth,
  and Renfei Zhou in `https://github.com/cslib-community/cslib-frontier`
  (commit `693aa445216e4802933f3b067350418b02cda47b`, Apache-2.0).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Matrix Quantum Finset Cslib.Probability.PMF
open ParallelRepetition (Revealed Shared)
open scoped unitInterval Kronecker MatrixOrder ComplexOrder

section QuotientPOVM

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

private noncomputable def invSqrtMat (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) M

private noncomputable def kerProjMat (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (0 : ℝ) else 1) M

private noncomputable def suppProjMat (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) M

private theorem isHermitian_invSqrtMat (M : Matrix ι ι ℂ) :
    (invSqrtMat M).IsHermitian := by
  rw [invSqrtMat, isHermitian_iff_isSelfAdjoint]
  exact cfc_predicate _ M

private theorem isHermitian_kerProjMat (M : Matrix ι ι ℂ) :
    (kerProjMat M).IsHermitian := by
  rw [kerProjMat, isHermitian_iff_isSelfAdjoint]
  exact cfc_predicate _ M

private theorem posSemidef_kerProjMat {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (kerProjMat M).PosSemidef := by
  rw [kerProjMat, ← Matrix.nonneg_iff_posSemidef, ← cfc_zero ℝ M]
  exact hM.cfc_le_cfc_iff.mpr fun _ => by split_ifs <;> norm_num

private theorem invSqrtMat_mul_self_add_kerProj {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    invSqrtMat M * M * invSqrtMat M + kerProjMat M = 1 := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  have h1 : invSqrtMat M * M =
      cfc (fun x : ℝ => (if 0 < x then (Real.sqrt x)⁻¹ else 0) * x) M := by
    conv_lhs =>
      rhs
      rw [← cfc_id ℝ M (ha := hH.isSelfAdjoint)]
    exact (cfc_mul _ id M (hc _) continuousOn_id).symm
  have h2 : invSqrtMat M * M * invSqrtMat M =
      cfc (fun x : ℝ => (if 0 < x then (Real.sqrt x)⁻¹ else 0) * x *
        (if 0 < x then (Real.sqrt x)⁻¹ else 0)) M := by
    rw [h1]
    exact (cfc_mul _ _ M (hc _) (hc _)).symm
  rw [h2, kerProjMat]
  rw [← cfc_add (R := ℝ) (a := M) (hf := hc _) (hg := hc _)]
  refine (cfc_congr fun x hx => ?_).trans (cfc_const_one ℝ M (ha := hH.isSelfAdjoint))
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  by_cases hpos : 0 < hH.eigenvalues i
  · simp only [hpos, ↓reduceIte, add_zero]
    rw [mul_right_comm, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [hpos]

private theorem sqrt_mul_invSqrtMat {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * invSqrtMat M = suppProjMat M := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    invSqrtMat, suppProjMat, ← cfc_mul _ _ M (hc _) (hc _)]
  refine cfc_congr fun x hx => ?_
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  by_cases hpos : 0 < hH.eigenvalues i
  · simp only [hpos, ↓reduceIte, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
  · simp [hpos]

private theorem invSqrtMat_mul_sqrt {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    invSqrtMat M * CFC.sqrt M = suppProjMat M := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    invSqrtMat, suppProjMat, ← cfc_mul _ _ M (hc _) (hc _)]
  refine cfc_congr fun x hx => ?_
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  by_cases hpos : 0 < hH.eigenvalues i
  · simp only [hpos, ↓reduceIte, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
  · simp [hpos]

private theorem sqrt_mul_kerProjMat {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * kerProjMat M = 0 := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    kerProjMat, ← cfc_mul _ _ M (hc _) (hc _)]
  refine (cfc_congr fun x hx => ?_).trans (cfc_zero ℝ M)
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  have hnn := hM.eigenvalues_nonneg i
  by_cases hpos : 0 < hH.eigenvalues i
  · simp [hpos]
  · have hzero : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hnn
    simp [hzero]

private theorem suppProjMat_add_kerProjMat {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    suppProjMat M + kerProjMat M = 1 := by
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [suppProjMat, kerProjMat, ← cfc_add (R := ℝ) (a := M) (hf := hc _) (hg := hc _)]
  refine (cfc_congr fun x _ => ?_).trans (cfc_const_one ℝ M (ha := hM.isSelfAdjoint))
  by_cases hpos : 0 < x <;> simp [hpos]

private theorem kerProjMat_mul_self_mul {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    kerProjMat M * M * kerProjMat M = 0 := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  have h1 : kerProjMat M * M = cfc (fun x : ℝ => (if 0 < x then (0 : ℝ) else 1) * x) M := by
    conv_lhs =>
      rhs
      rw [← cfc_id ℝ M (ha := hH.isSelfAdjoint)]
    exact (cfc_mul _ id M (hc _) continuousOn_id).symm
  rw [h1, kerProjMat, ← cfc_mul _ _ M (hc _) (hc _)]
  refine (cfc_congr fun x hx => ?_).trans (cfc_zero ℝ M)
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  have hnn := hM.eigenvalues_nonneg i
  by_cases hpos : 0 < hH.eigenvalues i
  · simp [hpos]
  · have hzero : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hnn
    simp [hzero]

private theorem suppProjMat_mul_eq_of_le {E M : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hM : M.PosSemidef) (hEM : E ≤ M) :
    suppProjMat M * E * suppProjMat M = E := by
  set P := kerProjMat M
  have hPh : Pᴴ = P := (isHermitian_kerProjMat M).eq
  have hP0 : P * M * P = 0 := kerProjMat_mul_self_mul hM
  have hPEP0 : P * E * P = 0 := by
    have hlow : 0 ≤ P * E * P := by
      simpa only [hPh] using (hE.conjTranspose_mul_mul_same P).nonneg
    have hhigh : P * E * P ≤ 0 := by
      rw [← hP0]
      have hdiff := (Matrix.le_iff.mp hEM).conjTranspose_mul_mul_same P
      rw [hPh, Matrix.mul_sub, Matrix.sub_mul] at hdiff
      exact Matrix.le_iff.mpr hdiff
    exact le_antisymm hhigh hlow
  have hEP : E * P = 0 := by
    set L := CFC.sqrt E
    have hLh : Lᴴ = L := (CFC.sqrt_nonneg E).posSemidef.isHermitian.eq
    have hL2 : L * L = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
    have hLP0 : (L * P)ᴴ * (L * P) = 0 := by
      rw [conjTranspose_mul, hPh, hLh, Matrix.mul_assoc, ← Matrix.mul_assoc L L, hL2,
        ← Matrix.mul_assoc, hPEP0]
    have hLP : L * P = 0 :=
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hLP0, trace_zero])
    rw [← hL2, Matrix.mul_assoc, hLP, Matrix.mul_zero]
  have hPE : P * E = 0 := by
    rw [← conjTranspose_conjTranspose (P * E), conjTranspose_mul, hPh, hE.isHermitian.eq, hEP,
      conjTranspose_zero]
  have hS : suppProjMat M = 1 - P := eq_sub_of_add_eq (suppProjMat_add_kerProjMat hM.isHermitian)
  rw [hS, sub_mul, one_mul, hPE, sub_zero, mul_sub, mul_one, hEP, sub_zero]

private noncomputable def quotientPOVM [DecidableEq α] (E : α → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (a₀ : α) : POVM α ι where
  effect a :=
    let M := ∑ b, E b
    invSqrtMat M * E a * invSqrtMat M + if a = a₀ then kerProjMat M else 0
  posSemidef a := by
    set M := ∑ b, E b
    have hM : M.PosSemidef := posSemidef_sum _ fun b _ => hE b
    have hinv : (invSqrtMat M)ᴴ = invSqrtMat M := (isHermitian_invSqrtMat M).eq
    refine PosSemidef.add ?_ ?_
    · simpa only [hinv] using (hE a).conjTranspose_mul_mul_same (invSqrtMat M)
    · split_ifs
      · exact posSemidef_kerProjMat hM.isHermitian
      · exact PosSemidef.zero
  sum_effect := by
    set M := ∑ b, E b
    have hM : M.PosSemidef := posSemidef_sum _ fun b _ => hE b
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact invSqrtMat_mul_self_add_kerProj hM

private theorem sqrt_mul_quotientPOVM_mul_sqrt [DecidableEq α] (E : α → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (a₀ a : α) :
    let M := ∑ b, E b
    CFC.sqrt M * (quotientPOVM E hE a₀).effect a * CFC.sqrt M = E a := by
  intro M
  have hM : M.PosSemidef := posSemidef_sum _ fun b _ => hE b
  have hEM : E a ≤ M :=
    Finset.single_le_sum (fun b _ => (hE b).nonneg) (Finset.mem_univ a)
  change CFC.sqrt M * (invSqrtMat M * E a * invSqrtMat M +
      if a = a₀ then kerProjMat M else 0) * CFC.sqrt M = E a
  rw [Matrix.mul_add, Matrix.add_mul]
  have hker : CFC.sqrt M * (if a = a₀ then kerProjMat M else 0) * CFC.sqrt M = 0 := by
    split_ifs
    · rw [sqrt_mul_kerProjMat hM, Matrix.zero_mul]
    · simp
  rw [hker, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sqrt_mul_invSqrtMat hM,
    Matrix.mul_assoc (suppProjMat M * E a), invSqrtMat_mul_sqrt hM]
  exact suppProjMat_mul_eq_of_le (hE a) hM hEM

private theorem sum_prob_sub_le_two_mul_norm_sub {D : Type*} [Fintype D] [DecidableEq D]
    (M : POVM α D) (S : Finset α) {u v : EuclideanSpace ℂ D}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (∑ a ∈ S, M.prob v a) - (∑ a ∈ S, M.prob u a) ≤ 2 * ‖u - v‖ := by
  set Q : Matrix D D ℂ := ∑ a ∈ S, M.effect a
  have hQ : Q.PosSemidef := posSemidef_sum _ fun a _ => M.posSemidef a
  set R : Matrix D D ℂ := CFC.sqrt Q
  have hRh : Rᴴ = R := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  have hR2 : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  let f := toEuclideanCLM (𝕜 := ℂ) R
  have hprob (w : EuclideanSpace ℂ D) : ∑ a ∈ S, M.prob w a = ‖f w‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [POVM.ofReal_prob]
    rw [← dotProduct_sum, ← sum_mulVec]
    change star w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp) = (‖f w‖ : ℂ) ^ 2
    rw [← hR2, ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq]
    change star w.ofLp ⬝ᵥ ((R * R) *ᵥ w.ofLp) = star (R *ᵥ w.ofLp) ⬝ᵥ (R *ᵥ w.ofLp)
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRh]
  have hle (w : EuclideanSpace ℂ D) : ‖f w‖ ≤ ‖w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← hprob w, ← M.sum_prob w]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ => POVM.prob_nonneg _ _ _
  rw [hprob v, hprob u]
  have hsub : ‖f v‖ - ‖f u‖ ≤ ‖u - v‖ :=
    (norm_sub_norm_le _ _).trans <| (by rw [← map_sub] : ‖f v - f u‖ = ‖f (v - u)‖).trans_le <|
      (hle (v - u)).trans_eq (norm_sub_rev v u)
  have hadd : ‖f v‖ + ‖f u‖ ≤ 2 := by linarith [hle v, hle u]
  nlinarith [norm_nonneg (f v), norm_nonneg (f u), norm_nonneg (u - v)]

end QuotientPOVM

section SingleRound

variable {X Y A B ι κ : Type*} {n : ℕ}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "PairQ" => (Option X × Option Y)
local notation "Saved" => RestQuestions (Option X) (Option Y) C
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ
local notation "act" => toEuclideanCLM (𝕜 := ℂ)

private noncomputable def roundLaw (S : RepeatedStrategy) :
    PMF (((Fin n → Option X) × (Fin n → Option Y)) × (Fin n → A) × (Fin n → B)) :=
  ((G.anchored α).pow n).questions.bind fun q => (S.answers q.1 q.2).map (q, ·)

/-- The probability that a strategy for `(G.anchored α).pow n` wins every coordinate in `C`. -/
noncomputable def quantumWinProbOn (S : RepeatedStrategy) : ℝ :=
  ((roundLaw G α S).toOuterMeasure
    {((x, y), (a, b)) | ∀ i ∈ C, (G.anchored α).accepts (x i) (y i) (a i) (b i)}).toReal

/-- Checked winning probabilities are nonnegative. -/
theorem quantumWinProbOn_nonneg (S : RepeatedStrategy) :
    0 ≤ quantumWinProbOn G α C S :=
  ENNReal.toReal_nonneg

/-- Checked winning probabilities are at most one. -/
theorem quantumWinProbOn_le_one (S : RepeatedStrategy) :
    quantumWinProbOn G α C S ≤ 1 :=
  toOuterMeasure_toReal_le_one _ _

/-- Winning the empty coordinate set has probability one. -/
@[simp] theorem quantumWinProbOn_empty (S : RepeatedStrategy) :
    quantumWinProbOn G α (∅ : Finset (Fin n)) S = 1 := by
  unfold quantumWinProbOn
  have huniv : {((x, y), (a, b)) :
      ((Fin n → Option X) × (Fin n → Option Y)) × (Fin n → A) × (Fin n → B) |
      ∀ i ∈ (∅ : Finset (Fin n)), (G.anchored α).accepts (x i) (y i) (a i) (b i)} = Set.univ := by
    ext ⟨⟨x, y⟩, a, b⟩
    simp
  rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), ENNReal.toReal_one]

/-- Winning every coordinate is winning the `n`-fold repeated game. -/
@[simp] theorem quantumWinProbOn_univ (S : RepeatedStrategy) :
    quantumWinProbOn G α (Finset.univ : Finset (Fin n)) S =
      ((G.anchored α).pow n).quantumWinProb S := by
  rw [quantumWinProbOn, TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb_eq]
  exact congrArg (fun E => ((roundLaw G α S).toOuterMeasure E).toReal) <| by
    ext ⟨⟨x, y⟩, a, b⟩
    simp only [Set.mem_ofPred_eq, TwoProverGame.acceptsRound_eq, TwoProverGame.pow,
      Finset.mem_univ, forall_true_left]

/-- Winning a larger coordinate set cannot increase the winning probability. -/
theorem quantumWinProbOn_anti (S : RepeatedStrategy) :
    Antitone (fun D : Finset (Fin n) => quantumWinProbOn G α D S) := fun _ _ hCD =>
  toOuterMeasure_toReal_mono _ fun ⟨⟨_, _⟩, _, _⟩ hz i hi => hz i (hCD hi)

/-- The checked-win probability in `transcriptLaw` equals `quantumWinProbOn`. -/
theorem checkedWinProb_eq_quantumWinProbOn (S : RepeatedStrategy) :
    ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal =
      quantumWinProbOn G α C S := by
  classical
  let projT : ((Revealed (Option X) (Option Y) C × (C → A × B)) × (Free → PairQ)) →
      (C → PairQ) × (C → A × B) := fun r => (r.1.1.questions, r.1.2)
  let projR : (((Fin n → Option X) × (Fin n → Option Y)) × (Fin n → A) × (Fin n → B)) →
      (C → PairQ) × (C → A × B) :=
    fun z => (fun i => (z.1.1 i, z.1.2 i), fun i => (z.2.1 i, z.2.2 i))
  let W : Set ((C → PairQ) × (C → A × B)) :=
    {z | ∀ i : C, (G.anchored α).accepts (z.1 i).1 (z.1 i).2 (z.2 i).1 (z.2 i).2}
  have hL : (transcriptLaw G α C S).map projT =
      (pi fun _ : Fin n => (G.anchored α).questions).bind fun q =>
        (checkedAnswerLaw C S q).map (fun i : C => q i, ·) := by
    let split := Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => PairQ
    have hsplit : (pi fun _ : C => (G.anchored α).questions).bind (fun checked =>
        (pi fun _ : Free => (G.anchored α).questions).map fun free => split.symm (checked, free)) =
        pi fun _ : Fin n => (G.anchored α).questions := by
      have h := congrArg (PMF.map split.symm)
        (pi_map_piEquivPiSubtypeProd (· ∈ C) (fun _ : Fin n => (G.anchored α).questions)).symm
      rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id, PMF.map_bind] at h
      simp only [PMF.map_comp, Function.comp_def] at h
      convert h
    rw [← hsplit]
    simp only [transcriptLaw_eq_complete, completeTranscript, projT, pmf_norm]
    congr 1 with checked : 1
    have hsnd : (pi fun _ : Free => law G.questions α).map (fun u => Prod.snd ∘ u) =
        pi fun _ : Free => (G.anchored α).questions :=
      (pi_map _ _).symm.trans (by simp only [map_snd_law, TwoProverGame.anchored_questions])
    rw [← hsnd, PMF.bind_map]
    congr 1 with u : 1
    have hcomb : ({ questions := checked, halves := fun x => (u x).1 } :
        Revealed (Option X) (Option Y) C).combine (fun x => (u x).2) =
        split.symm (checked, fun x => (u x).2) := rfl
    rw [hcomb]
    congr 1
    funext v
    refine Prod.ext (funext fun i => ?_) rfl
    simp [split, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hR : (roundLaw G α S).map projR =
      (pi fun _ : Fin n => (G.anchored α).questions).bind fun q =>
        (checkedAnswerLaw C S q).map (fun i : C => q i, ·) := by
    simp only [roundLaw, TwoProverGame.pow, checkedAnswerLaw, projR, pmf_norm]
  have hpreT : projT ⁻¹' W = winsOnChecked G α C := rfl
  have hpreR : projR ⁻¹' W =
      {((x, y), (a, b)) | ∀ i ∈ C, (G.anchored α).accepts (x i) (y i) (a i) (b i)} := by
    ext ⟨⟨x, y⟩, a, b⟩
    simp [projR, W]
  rw [← hpreT, ← PMF.toOuterMeasure_map_apply, hL, ← hR, PMF.toOuterMeasure_map_apply, hpreR]
  rfl

/-- Winning a single coordinate `j` is bounded by the best single-round winning probability on the
same local Hilbert spaces `ι` and `κ`. -/
theorem quantumWinProbOn_singleton_le (S : RepeatedStrategy) (j : Fin n) {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    quantumWinProbOn G α {j} S ≤ v := by
  classical
  let strat (q : Fin n → PairQ) : QuantumStrategy (Option X) (Option Y) A B ι κ :=
    { state := S.state
      norm_state := S.norm_state
      alice := fun x => (S.alice (Function.update (Prod.fst ∘ q) j x)).map (· j)
      bob := fun y => (S.bob (Function.update (Prod.snd ∘ q) j y)).map (· j) }
  have hvn : 0 ≤ v :=
    ((G.anchored α).quantumWinProb_nonneg (strat (fun _ => (none, none)))).trans (hv _)
  have hans (q : Fin n → PairQ) (x : Option X) (y : Option Y) :
      (strat q).answers x y =
        (S.answers (Function.update (Prod.fst ∘ q) j x)
          (Function.update (Prod.snd ∘ q) j y)).map (Prod.map (· j) (· j)) := by
    simp only [QuantumStrategy.answers, strat, POVM.kronecker_map, POVM.measure_map]
  let P := pi fun _ : Fin n => (G.anchored α).questions
  let proj (z : ((Fin n → Option X) × (Fin n → Option Y)) × (Fin n → A) × (Fin n → B)) :
      PairQ × A × B := ((z.1.1 j, z.1.2 j), (z.2.1 j, z.2.2 j))
  have hlaw : (roundLaw G α S).map proj =
      P.bind fun q => (G.anchored α).questions.bind fun qj =>
        ((strat q).answers qj.1 qj.2).map (qj, ·) := by
    have hres : P = P.bind fun q => (G.anchored α).questions.map (Function.update q j) := by
      dsimp only [P]
      conv_lhs => rw [← pi_bind_update (fun _ : Fin n => (G.anchored α).questions) j]
      simp only [pi_update_pure, ← PMF.bind_pure_comp]
      exact PMF.bind_comm _ _ _
    rw [roundLaw, TwoProverGame.pow, PMF.bind_map]
    dsimp only [P] at hres
    conv_lhs => rw [hres]
    rw [PMF.bind_bind, PMF.map_bind]
    congr 1 with q : 1
    rw [PMF.bind_map, PMF.map_bind]
    congr 1 with qj : 1
    have hf : (fun i => (Function.update q j qj i).1) = Function.update (Prod.fst ∘ q) j qj.1 := by
      funext i
      by_cases h : i = j <;> simp [h]
    have hs : (fun i => (Function.update q j qj i).2) = Function.update (Prod.snd ∘ q) j qj.2 := by
      funext i
      by_cases h : i = j <;> simp [h]
    simp only [hans, PMF.map_comp, Function.comp_def, proj, hf, hs, Function.update_self]
    rfl
  have hpre : proj ⁻¹' {w | (G.anchored α).AcceptsRound w} =
      {((x, y), (a, b)) |
        ∀ i ∈ ({j} : Finset (Fin n)), (G.anchored α).accepts (x i) (y i) (a i) (b i)} := by
    ext ⟨⟨x, y⟩, a, b⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, proj, TwoProverGame.acceptsRound_eq,
      Finset.mem_singleton, forall_eq]
  rw [quantumWinProbOn, ← hpre, ← PMF.toOuterMeasure_map_apply, hlaw]
  refine ENNReal.toReal_le_of_le_ofReal hvn ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_mul_le_of_forall_le P fun q => ?_
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hv (strat q))

omit [Fintype A] [Fintype B] in
/-- The `n`-fold anchored question distribution disintegrates into the selected coordinate's
anchored question pair, the retained question information `restQuestionsLaw`, and the conditional
completion `questionsGivenRest`. -/
theorem pi_anchored_questions_eq_bind_questionsGivenRest (j : Free) :
    (pi fun _ : Fin n => (G.anchored α).questions) =
      (G.anchored α).questions.bind fun q =>
        (restQuestionsLaw G α C j).bind fun t =>
          questionsGivenRest G α C j t q := by
  classical
  let split := Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => PairQ
  have hfree (q : PairQ) :
      ((pi fun _ : Free => (law G.questions α).map Prod.fst).bind fun msgs =>
        pi (Function.update (fun i => conditionalSnd (law G.questions α) (msgs i)) j
          (PMF.pure q))) =
        pi (Function.update (fun _ : Free => (G.anchored α).questions) j (PMF.pure q)) := by
    have h1 := congrArg (PMF.map fun (p : (Free → Option X ⊕ Option Y) × (Free → PairQ)) =>
      Function.update p.2 j q) (pi_joint_eq_bind_conditionalSnd (fun _ : Free => law G.questions α))
    have h2 : ((pi fun _ : Free => law G.questions α).map
        (fun outcome => (fun i => (outcome i).1, fun i => (outcome i).2))).map
          (fun p => Function.update p.2 j q) =
        pi (Function.update (fun _ : Free => (G.anchored α).questions) j (PMF.pure q)) := by
      rw [PMF.map_comp, pi_update_pure]
      have hsnd : (pi fun _ : Free => law G.questions α).map (fun u => Prod.snd ∘ u) =
          pi fun _ : Free => (G.anchored α).questions :=
        (pi_map _ _).symm.trans (by simp only [map_snd_law, TwoProverGame.anchored_questions])
      rw [← hsnd, PMF.map_comp]
      rfl
    rw [h2, PMF.map_bind] at h1
    refine Eq.trans ?_ h1.symm
    congr 1 with msgs : 1
    rw [PMF.map_comp, pi_update_pure]
    rfl
  have hbind : ((G.anchored α).questions.bind fun q =>
      pi (Function.update (fun _ : Free => (G.anchored α).questions) j (PMF.pure q))) =
      pi fun _ : Free => (G.anchored α).questions :=
    pi_bind_update (fun _ : Free => (G.anchored α).questions) j
  simp only [restQuestionsLaw_eq, PMF.bind_map, Function.comp_def, questionsGivenRest_omit]
  simp only [infoLaw, pmf_norm, pairGiven]
  rw [PMF.bind_comm]
  have hcomb : ((pi fun _ : C => (G.anchored α).questions).bind fun checked =>
      (G.anchored α).questions.bind fun q =>
        (pi fun _ : Free => (law G.questions α).map Prod.fst).bind fun msgs =>
          (pi (Function.update (fun i => conditionalSnd (law G.questions α) (msgs i)) j
            (PMF.pure q))).map (Revealed.mk checked msgs).combine) =
      (pi fun _ : C => (G.anchored α).questions).bind fun checked =>
        (pi fun _ : Free => (G.anchored α).questions).map fun u => split.symm (checked, u) := by
    congr 1 with checked : 1
    rw [← hbind, PMF.map_bind]
    congr 1 with q : 1
    rw [← hfree q, PMF.map_bind]
    rfl
  rw [hcomb]
  have hsplit := congrArg (PMF.map split.symm)
    (pi_map_piEquivPiSubtypeProd (· ∈ C) (fun _ : Fin n => (G.anchored α).questions)).symm
  rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id, PMF.map_bind] at hsplit
  simp only [PMF.map_comp, Function.comp_def] at hsplit
  convert hsplit.symm

private noncomputable def aliceSubEffect [DecidableEq A] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (x : Option X) (aC : C → A) (a : A) : Matrix ι ι ℂ :=
  let PA := aliceQuestionsGivenRest G α C j t (x, none)
  ∑ xFull, (PA xFull).toReal •
    ∑ aFull with (fun i : C => aFull i) = aC ∧ aFull j.val = a, (S.alice xFull).effect aFull

private noncomputable def bobSubEffect [DecidableEq B] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (y : Option Y) (bC : C → B) (b : B) : Matrix κ κ ℂ :=
  let PB := bobQuestionsGivenRest G α C j t (none, y)
  ∑ yFull, (PB yFull).toReal •
    ∑ bFull with (fun i : C => bFull i) = bC ∧ bFull j.val = b, (S.bob yFull).effect bFull

private theorem posSemidef_aliceSubEffect [DecidableEq A] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (x : Option X) (aC : C → A) (a : A) :
    (aliceSubEffect G α C S j t x aC a).PosSemidef :=
  posSemidef_sum _ fun _ _ =>
    (posSemidef_sum _ fun _ _ => (S.alice _).posSemidef _).smul ENNReal.toReal_nonneg

private theorem posSemidef_bobSubEffect [DecidableEq B] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (y : Option Y) (bC : C → B) (b : B) :
    (bobSubEffect G α C S j t y bC b).PosSemidef :=
  posSemidef_sum _ fun _ _ =>
    (posSemidef_sum _ fun _ _ => (S.bob _).posSemidef _).smul ENNReal.toReal_nonneg

private theorem sum_filter_coord_eq {γ M : Type*} [Fintype γ] [DecidableEq γ] [AddCommMonoid M]
    (j : Free) (aC : C → γ) (f : (Fin n → γ) → M) :
    (∑ a : γ, ∑ aFull with (fun i : C => aFull i) = aC ∧ aFull j.val = a, f aFull) =
      ∑ aFull with (fun i : C => aFull i) = aC, f aFull := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun aFull : Fin n → γ => (fun i : C => aFull i) = aC)
    (t := Finset.univ) (g := fun aFull => aFull j.val) (f := f) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext aFull
  simp

private theorem sum_aliceSubEffect [DecidableEq A] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (x : Option X) (aC : C → A) :
    ∑ a, aliceSubEffect G α C S j t x aC a =
      (POVM.mixture (aliceQuestionsGivenRest G α C j t (x, none))
        (S.checkedAlice C)).effect aC := by
  simp only [aliceSubEffect, POVM.mixture_effect, QuantumStrategy.checkedAlice_effect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xFull _ => ?_
  rw [← Finset.smul_sum, sum_filter_coord_eq]

private theorem sum_bobSubEffect [DecidableEq B] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (y : Option Y) (bC : C → B) :
    ∑ b, bobSubEffect G α C S j t y bC b =
      (POVM.mixture (bobQuestionsGivenRest G α C j t (none, y)) (S.checkedBob C)).effect bC := by
  simp only [bobSubEffect, POVM.mixture_effect, QuantumStrategy.checkedBob_effect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun yFull _ => ?_
  rw [← Finset.smul_sum, sum_filter_coord_eq]

/-- Alice's pseudoinverse-conjugated single-round POVM at coordinate `j` on her original space `ι`.
-/
noncomputable def aliceSinglePOVM [DecidableEq A] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (x : Option X) (aC : C → A) (a₀ : A) : POVM A ι :=
  quotientPOVM (aliceSubEffect G α C S j t x aC)
    (posSemidef_aliceSubEffect G α C S j t x aC) a₀

/-- Bob's pseudoinverse-conjugated single-round POVM at coordinate `j` on his original space `κ`. -/
noncomputable def bobSinglePOVM [DecidableEq B] (S : RepeatedStrategy) (j : Free)
    (t : Saved j) (y : Option Y) (bC : C → B) (b₀ : B) : POVM B κ :=
  quotientPOVM (bobSubEffect G α C S j t y bC)
    (posSemidef_bobSubEffect G α C S j t y bC) b₀

private theorem kronecker_subEffect_eq [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free) (t : Saved j) (q : PairQ) (aC : C → A) (bC : C → B)
    (a : A) (b : B) :
    aliceSubEffect G α C S j t q.1 aC a ⊗ₖ bobSubEffect G α C S j t q.2 bC b =
      ∑ xFull, (aliceQuestionsGivenRest G α C j t q xFull).toReal •
        ∑ yFull, (bobQuestionsGivenRest G α C j t q yFull).toReal •
          ∑ aFull with (fun i : C => aFull i) = aC ∧ aFull j.val = a,
            ∑ bFull with (fun i : C => bFull i) = bC ∧ bFull j.val = b,
              (S.alice xFull).effect aFull ⊗ₖ (S.bob yFull).effect bFull := by
  rw [aliceSubEffect, bobSubEffect,
    aliceQuestionsGivenRest_congr G α C j t q (q.1, none) rfl,
    bobQuestionsGivenRest_congr G α C j t q (none, q.2) rfl]
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv_lhs => rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Measuring the unnormalized checked branch with `aliceSinglePOVM ⊗ bobSinglePOVM` reproduces
the averaged probability of full answers matching `(aC, bC)` on `C` and `(a, b)` at `j`. -/
theorem prob_singlePOVM_checkedVector [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free) (t : Saved j) (q : PairQ) (aC : C → A) (bC : C → B)
    (a₀ a : A) (b₀ b : B) :
    ((aliceSinglePOVM G α C S j t q.1 aC a₀).kronecker
        (bobSinglePOVM G α C S j t q.2 bC b₀)).prob
      (checkedVectorGivenRest G α C S j t q aC bC) (a, b) =
      ∑ xFull, (aliceQuestionsGivenRest G α C j t q xFull).toReal *
        ∑ yFull, (bobQuestionsGivenRest G α C j t q yFull).toReal *
          ∑ aFull with (fun i : C => aFull i) = aC ∧ aFull j.val = a,
            ∑ bFull with (fun i : C => bFull i) = bC ∧ bFull j.val = b,
              S.prob xFull yFull aFull bFull := by
  let MA := POVM.mixture (aliceQuestionsGivenRest G α C j t (q.1, none)) (S.checkedAlice C)
  let MB := POVM.mixture (bobQuestionsGivenRest G α C j t (none, q.2)) (S.checkedBob C)
  have hvec : checkedVectorGivenRest G α C S j t q aC bC =
      act (MA.sqrtEffect aC ⊗ₖ MB.sqrtEffect bC) S.state := by
    rw [checkedVectorGivenRest, QuantumStrategy.averagedCheckedVector_eq,
      aliceQuestionsGivenRest_congr G α C j t q (q.1, none) rfl,
      bobQuestionsGivenRest_congr G α C j t q (none, q.2) rfl]
    rfl
  have hA : MA.sqrtEffect aC * (aliceSinglePOVM G α C S j t q.1 aC a₀).effect a *
      MA.sqrtEffect aC = aliceSubEffect G α C S j t q.1 aC a := by
    simpa only [MA, POVM.sqrtEffect, aliceSinglePOVM, sum_aliceSubEffect] using
      sqrt_mul_quotientPOVM_mul_sqrt (aliceSubEffect G α C S j t q.1 aC)
        (posSemidef_aliceSubEffect G α C S j t q.1 aC) a₀ a
  have hB : MB.sqrtEffect bC * (bobSinglePOVM G α C S j t q.2 bC b₀).effect b *
      MB.sqrtEffect bC = bobSubEffect G α C S j t q.2 bC b := by
    simpa only [MB, POVM.sqrtEffect, bobSinglePOVM, sum_bobSubEffect] using
      sqrt_mul_quotientPOVM_mul_sqrt (bobSubEffect G α C S j t q.2 bC)
        (posSemidef_bobSubEffect G α C S j t q.2 bC) b₀ b
  have hstep : ((aliceSinglePOVM G α C S j t q.1 aC a₀).kronecker
      (bobSinglePOVM G α C S j t q.2 bC b₀)).prob
      (checkedVectorGivenRest G α C S j t q aC bC) (a, b) =
      (star S.state.ofLp ⬝ᵥ
        ((aliceSubEffect G α C S j t q.1 aC a ⊗ₖ bobSubEffect G α C S j t q.2 bC b) *ᵥ
          S.state.ofLp)).re := by
    rw [POVM.prob, hvec]
    change (star ((MA.sqrtEffect aC ⊗ₖ MB.sqrtEffect bC) *ᵥ S.state.ofLp) ⬝ᵥ
      (((aliceSinglePOVM G α C S j t q.1 aC a₀).effect a ⊗ₖ
        (bobSinglePOVM G α C S j t q.2 bC b₀).effect b) *ᵥ
          ((MA.sqrtEffect aC ⊗ₖ MB.sqrtEffect bC) *ᵥ S.state.ofLp))).re = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      MA.conjTranspose_sqrtEffect, MB.conjTranspose_sqrtEffect, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hA, hB]
  rw [hstep, kronecker_subEffect_eq]
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul, QuantumStrategy.prob_eq]

private theorem prob_singlePOVM_eq_norm_sq_mul
    (M : POVM (A × B) (ι × κ)) (v : EuclideanSpace ℂ (ι × κ)) (ab : A × B) :
    M.prob v ab = ‖v‖ ^ 2 * M.prob (NormedSpace.normalize v) ab := by
  have hsmul : v.ofLp = (‖v‖ : ℂ) • (NormedSpace.normalize v).ofLp := by
    funext p
    have h := congrFun (congrArg WithLp.ofLp (NormedSpace.norm_smul_normalize v).symm) p
    simpa only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using h
  rw [POVM.prob, hsmul, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, POVM.prob]
  ring

private def restEquiv (j : Free) : Rest j ≃ Saved j × (C → A × B) where
  toFun r := (restQuestions C j r, r.answers)
  invFun p := ⟨p.1.questions, p.1.halves, p.2⟩
  left_inv := fun ⟨_, _, _⟩ => by simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp

omit [Fintype A] [Fintype B] in
private theorem mem_support_questionsGivenRest_coords (j : Free) (t : Saved j) (q : PairQ)
    (u : Fin n → PairQ) (hu : u ∈ (questionsGivenRest G α C j t q).support) :
    (∀ i : C, u i = t.questions i) ∧ u j.val = q := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  have hwj := (mem_support_pi_iff _ _).mp hw j
  simp only [Function.update_self, PMF.support_pure, Set.mem_singleton_iff] at hwj
  refine ⟨fun i => ?_, ?_⟩
  · simp [Revealed.combine, restoreMessage, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  · simp [Revealed.combine, Equiv.piEquivPiSubtypeProd_symm_apply, j.property, hwj]

omit [Fintype A] [Fintype B] in
private theorem mem_support_aliceQuestions_coords (j : Free) (t : Saved j) (q : PairQ)
    (xFull : Fin n → Option X) (hx : xFull ∈ (aliceQuestionsGivenRest G α C j t q).support) :
    (∀ i : C, xFull i = (t.questions i).1) ∧ xFull j.val = q.1 := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  obtain ⟨hC, hj⟩ := mem_support_questionsGivenRest_coords G α C j t q u hu
  exact ⟨fun i => congrArg Prod.fst (hC i), congrArg Prod.fst hj⟩

omit [Fintype A] [Fintype B] in
private theorem mem_support_bobQuestions_coords (j : Free) (t : Saved j) (q : PairQ)
    (yFull : Fin n → Option Y) (hy : yFull ∈ (bobQuestionsGivenRest G α C j t q).support) :
    (∀ i : C, yFull i = (t.questions i).2) ∧ yFull j.val = q.2 := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨hC, hj⟩ := mem_support_questionsGivenRest_coords G α C j t q u hu
  exact ⟨fun i => congrArg Prod.snd (hC i), congrArg Prod.snd hj⟩

private theorem quantumWinProbOn_insert_eq_nested_sum (S : RepeatedStrategy) (j : Free) :
    open Classical in
    quantumWinProbOn G α (insert j.val C) S =
      ∑ q, ((G.anchored α).questions q).toReal *
        ∑ t, (restQuestionsLaw G α C j t).toReal *
          ∑ xFull, (aliceQuestionsGivenRest G α C j t q xFull).toReal *
            ∑ yFull, (bobQuestionsGivenRest G α C j t q yFull).toReal *
              ∑ aFull, ∑ bFull,
                if (∀ i : C, (G.anchored α).accepts (t.questions i).1 (t.questions i).2
                    (aFull i) (bFull i)) ∧
                  (G.anchored α).accepts q.1 q.2 (aFull j.val) (bFull j.val)
                then S.prob xFull yFull aFull bFull else 0 := by
  classical
  rw [quantumWinProbOn, roundLaw, TwoProverGame.pow,
    pi_anchored_questions_eq_bind_questionsGivenRest G α C j,
    PMF.map_bind, PMF.bind_bind, toOuterMeasure_bind_toReal]
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  rw [PMF.map_bind, PMF.bind_bind, toOuterMeasure_bind_toReal]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ (restQuestionsLaw G α C j).support
  · rw [questionsGivenRest_eq_bind G α C j t q ht, PMF.map_bind, PMF.bind_bind,
      toOuterMeasure_bind_toReal]
    refine congrArg _ (Finset.sum_congr rfl fun xFull _ => ?_)
    by_cases hx : xFull ∈ (aliceQuestionsGivenRest G α C j t q).support
    · rw [PMF.map_comp, PMF.bind_map, toOuterMeasure_bind_toReal]
      refine congrArg _ (Finset.sum_congr rfl fun yFull _ => ?_)
      by_cases hy : yFull ∈ (bobQuestionsGivenRest G α C j t q).support
      · obtain ⟨hqA, hqAj⟩ := mem_support_aliceQuestions_coords G α C j t q xFull hx
        obtain ⟨hqB, hqBj⟩ := mem_support_bobQuestions_coords G α C j t q yFull hy
        refine congrArg _ ?_
        simp only [Function.comp_apply, PMF.toOuterMeasure_map_apply, toOuterMeasure_apply_toReal,
          ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun aFull _ => Finset.sum_congr rfl fun bFull _ => ?_
        have hiff : (∀ i ∈ insert j.val C,
            (G.anchored α).accepts (xFull i) (yFull i) (aFull i) (bFull i)) ↔
            (∀ i : C, (G.anchored α).accepts (t.questions i).1 (t.questions i).2
              (aFull i) (bFull i)) ∧
            (G.anchored α).accepts q.1 q.2 (aFull j.val) (bFull j.val) := by
          simp only [Finset.mem_insert, forall_eq_or_imp, hqAj, hqBj, Subtype.forall]
          rw [and_comm]
          exact and_congr (forall₂_congr fun i hi => by rw [hqA ⟨i, hi⟩, hqB ⟨i, hi⟩]) Iff.rfl
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hiff, QuantumStrategy.answers_apply,
          ← QuantumStrategy.prob_eq, ENNReal.toReal_ofReal (S.prob_nonneg _ _ _ _)]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]

omit [Fintype X] [Fintype Y] in
private theorem sum_answers_partition [DecidableEq A] [DecidableEq B] (j : Free) (t : Saved j)
    (q : PairQ) (f : (Fin n → A) → (Fin n → B) → ℝ) :
    open Classical in
    (∑ aFull, ∑ bFull,
      if (∀ i : C, (G.anchored α).accepts (t.questions i).1 (t.questions i).2
          (aFull i) (bFull i)) ∧
        (G.anchored α).accepts q.1 q.2 (aFull j.val) (bFull j.val)
      then f aFull bFull else 0) =
    ∑ v ∈ Finset.univ.filter (fun v : C → A × B =>
        ∀ i : C, (G.anchored α).accepts (t.questions i).1 (t.questions i).2 (v i).1 (v i).2),
      ∑ a, ∑ b, if (G.anchored α).accepts q.1 q.2 a b then
        ∑ aFull with (fun i : C => aFull i) = Prod.fst ∘ v ∧ aFull j.val = a,
          ∑ bFull with (fun i : C => bFull i) = Prod.snd ∘ v ∧ bFull j.val = b,
            f aFull bFull
      else 0 := by
  classical
  let proj : (Fin n → A) × (Fin n → B) → (C → A × B) × (A × B) :=
    fun p => (fun i => (p.1 i, p.2 i), (p.1 j.val, p.2 j.val))
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _),
    Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  split_ifs with hv
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hfib : Finset.univ.filter (fun p : (Fin n → A) × (Fin n → B) => proj p = (v, (a, b))) =
        (Finset.univ.filter fun aF : Fin n → A =>
          (fun i : C => aF i) = Prod.fst ∘ v ∧ aF j.val = a) ×ˢ
        (Finset.univ.filter fun bF : Fin n → B =>
          (fun i : C => bF i) = Prod.snd ∘ v ∧ bF j.val = b) := by
      ext ⟨aF, bF⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, proj,
        funext_iff, Prod.ext_iff, forall_and, Function.comp_apply]
      tauto
    rw [hfib, Finset.sum_product]
    have hpt : (∑ aF with (fun i : C => aF i) = Prod.fst ∘ v ∧ aF j.val = a,
        ∑ bF with (fun i : C => bF i) = Prod.snd ∘ v ∧ bF j.val = b,
          if (∀ i : C, (G.anchored α).accepts (t.questions i).1 (t.questions i).2 (aF i) (bF i)) ∧
            (G.anchored α).accepts q.1 q.2 (aF j.val) (bF j.val) then f aF bF else 0) =
        ∑ aF with (fun i : C => aF i) = Prod.fst ∘ v ∧ aF j.val = a,
          ∑ bF with (fun i : C => bF i) = Prod.snd ∘ v ∧ bF j.val = b,
            if (G.anchored α).accepts q.1 q.2 a b then f aF bF else 0 :=
      Finset.sum_congr rfl fun aF ha => Finset.sum_congr rfl fun bF hb => by
        obtain ⟨haC, haj⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨hbC, hbj⟩ := (Finset.mem_filter.mp hb).2
        refine if_congr ?_ rfl rfl
        simp only [haj, hbj, and_iff_right_iff_imp]
        exact fun _ i => by
          simpa only [congrFun haC i, congrFun hbC i, Function.comp_apply] using hv i
    rw [hpt]
    split_ifs <;> simp
  · refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun p hp => ?_
    have hpv : (fun i : C => (p.1 i, p.2 i)) = v := congrArg Prod.fst (Finset.mem_filter.mp hp).2
    exact ite_eq_right fun h => hv fun i => by simpa only [← congrFun hpv i] using h.1 i

/-- Exact expression for the probability of winning `insert j C`: average over the prior
question pair `q` and winning remaining transcripts `r`, measuring the normalized checked branch
with `aliceSinglePOVM` and `bobSinglePOVM`. -/
theorem quantumWinProbOn_insert_eq_sum [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free) (a₀ : A) (b₀ : B) :
    open Classical in
    quantumWinProbOn G α (insert j.val C) S =
      ∑ q, ((G.anchored α).questions q).toReal *
        ∑ r ∈ Finset.univ.filter (· ∈ winsOnRest G α C j),
          (restKernel G α C S j q r).toReal *
            ∑ a, ∑ b, if (G.anchored α).accepts q.1 q.2 a b then
              ((aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers)
                a₀).kronecker
                (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers)
                  b₀)).prob
                (NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
                  q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))) (a, b)
            else 0 := by
  classical
  rw [quantumWinProbOn_insert_eq_nested_sum]
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  conv_rhs => rw [Finset.sum_filter, ← (restEquiv C j).symm.sum_comp, Fintype.sum_prod_type]
  simp only [restEquiv, Equiv.coe_fn_symm_mk, mem_winsOnRest_iff]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => simp only [sum_answers_partition, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : (G.anchored α).accepts q.1 q.2 a b
    · simp only [hab, ↓reduceIte, restKernel_apply_toReal_eq_norm_sq, restQuestions_mk]
      rw [mul_assoc, ← prob_singlePOVM_eq_norm_sq_mul, prob_singlePOVM_checkedVector]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    · simp [hab]
  · simp

/-- The single-round quantum strategy extracted from a supported winning two-anchor transcript `r`
and local unitaries `(U, V)`. Both players act on their original local Hilbert spaces `ι` and `κ`.
-/
noncomputable def anchoredSingleRoundStrategy [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free) (r : Rest j)
    (hpos : 0 < ‖checkedVectorGivenRest G α C S j (restQuestions C j r) (none, none)
      (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)‖)
    (U : Option X → Matrix ι ι ℂ) (V : Option Y → Matrix κ κ ℂ)
    (hU : ∀ x, U x ∈ unitaryGroup ι ℂ) (hV : ∀ y, V y ∈ unitaryGroup κ ℂ)
    (a₀ : A) (b₀ : B) :
    QuantumStrategy (Option X) (Option Y) A B ι κ where
  state := NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
    (none, none) (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))
  norm_state := NormedSpace.norm_normalize (norm_pos_iff.mp hpos)
  alice x := (aliceSinglePOVM G α C S j (restQuestions C j r) x (Prod.fst ∘ r.answers) a₀).comap
    (U x) (hU x)
  bob y := (bobSinglePOVM G α C S j (restQuestions C j r) y (Prod.snd ∘ r.answers) b₀).comap
    (V y) (hV y)

/-- The outcome probabilities of `anchoredSingleRoundStrategy` equal those of measuring
`preparedCheckedVector` with `aliceSinglePOVM ⊗ bobSinglePOVM`. -/
theorem prob_anchoredSingleRoundStrategy [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free) (r : Rest j)
    (hpos : 0 < ‖checkedVectorGivenRest G α C S j (restQuestions C j r) (none, none)
      (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)‖)
    (U : Option X → Matrix ι ι ℂ) (V : Option Y → Matrix κ κ ℂ)
    (hU : ∀ x, U x ∈ unitaryGroup ι ℂ) (hV : ∀ y, V y ∈ unitaryGroup κ ℂ)
    (a₀ : A) (b₀ : B) (q : PairQ) (a : A) (b : B) :
    (anchoredSingleRoundStrategy G α C S j r hpos U V hU hV a₀ b₀).prob q.1 q.2 a b =
      ((aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers) a₀).kronecker
        (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers) b₀)).prob
        (preparedCheckedVector G α C S j r (U q.1) (V q.2)) (a, b) := by
  let ψ := NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
    (none, none) (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))
  let EA := (aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers) a₀).effect a
  let EB := (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers) b₀).effect b
  change (star ψ.ofLp ⬝ᵥ ((((U q.1)ᴴ * EA * U q.1) ⊗ₖ ((V q.2)ᴴ * EB * V q.2)) *ᵥ ψ.ofLp)).re =
    (star ((U q.1 ⊗ₖ V q.2) *ᵥ ψ.ofLp) ⬝ᵥ ((EA ⊗ₖ EB) *ᵥ ((U q.1 ⊗ₖ V q.2) *ᵥ ψ.ofLp))).re
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul]

private theorem nonempty_of_povm {γ D : Type*} [Fintype γ] [Fintype D] [DecidableEq D]
    (M : POVM γ D) (d : D) : Nonempty γ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := congrFun (congrFun M.sum_effect d) d
  simp [Finset.univ_eq_empty] at hsum

omit [Fintype X] [Fintype Y] in
private theorem nonempty_answers_of_free (S : RepeatedStrategy) (j : Free) :
    Nonempty A ∧ Nonempty B := by
  have hne : Nonempty (ι × κ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := S.norm_state
    rw [Subsingleton.elim S.state (0 : EuclideanSpace ℂ (ι × κ)), norm_zero] at h1
    norm_num at h1
  obtain ⟨i₀, k₀⟩ := hne
  exact ⟨⟨Classical.choice (nonempty_of_povm (S.alice fun _ => none) i₀) j.val⟩,
    ⟨Classical.choice (nonempty_of_povm (S.bob fun _ => none) k₀) j.val⟩⟩

/-- Measuring the prepared two-anchor state with `aliceSinglePOVM ⊗ bobSinglePOVM` wins at most
the best single-round winning probability `v` on the same local Hilbert spaces `(ι, κ)`. -/
theorem anchoredPairRestScore_prepared_le [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free)
    (U : Rest j → Option X → Matrix ι ι ℂ) (V : Rest j → Option Y → Matrix κ κ ℂ)
    (hU : ∀ r x, U r x ∈ unitaryGroup ι ℂ) (hV : ∀ r y, V r y ∈ unitaryGroup κ ℂ)
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support)
    (a₀ : A) (b₀ : B) {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    open Classical in
    let R := (restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin
    anchoredPairRestScore C G α j R (fun q r =>
      ∑ ab ∈ Finset.univ.filter (fun ab : A × B => (G.anchored α).accepts q.1 q.2 ab.1 ab.2),
        ((aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers) a₀).kronecker
          (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers) b₀)).prob
          (preparedCheckedVector G α C S j r (U r q.1) (V r q.2)) ab) ≤ v := by
  classical
  intro R
  let wPrep (q : PairQ) (r : Rest j) : ℝ :=
    ∑ ab ∈ Finset.univ.filter (fun ab : A × B => (G.anchored α).accepts q.1 q.2 ab.1 ab.2),
      ((aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers) a₀).kronecker
        (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers) b₀)).prob
        (preparedCheckedVector G α C S j r (U r q.1) (V r q.2)) ab
  change anchoredPairRestScore C G α j R wPrep ≤ v
  rw [anchoredPairRestScore]
  have hswap : (∑ q, ((G.anchored α).questions q).toReal * ∑ r, (R r).toReal * wPrep q r) =
      ∑ r, (R r).toReal * ∑ q, ((G.anchored α).questions q).toReal * wPrep q r := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hswap]
  refine (Finset.sum_le_sum (g := fun r => (R r).toReal * v) fun r _ => ?_).trans
    (by rw [← Finset.sum_mul, sum_toReal, one_mul])
  by_cases hr : r ∈ R.support
  · have hpos := anchorBranchNorm_pos_of_mem_support G α C S j hwin r hr
    let T := anchoredSingleRoundStrategy G α C S j r hpos (U r) (V r) (hU r) (hV r) a₀ b₀
    have hwinT : ∑ q, ((G.anchored α).questions q).toReal * wPrep q r =
        (G.anchored α).quantumWinProb T := by
      rw [TwoProverGame.quantumWinProb_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg _ ?_
      simp only [wPrep, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : (G.anchored α).accepts x y a b
      · simp only [hab, ↓reduceIte]
        exact (prob_anchoredSingleRoundStrategy G α C S j r hpos (U r) (V r) (hU r) (hV r)
          a₀ b₀ (x, y) a b).symm
      · simp [hab]
    rw [hwinT]
    exact mul_le_mul_of_nonneg_left (hv T) ENNReal.toReal_nonneg
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]

private theorem quantumWinProbOn_insert_le_weighted_add_L1 [DecidableEq A] [DecidableEq B]
    (S : RepeatedStrategy) (j : Free) (a₀ : A) (b₀ : B) :
    open Classical in
    let wAct (q : PairQ) (r : Rest j) : ℝ :=
      ∑ ab ∈ Finset.univ.filter (fun ab : A × B => (G.anchored α).accepts q.1 q.2 ab.1 ab.2),
        ((aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers) a₀).kronecker
          (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers) b₀)).prob
          (NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
            q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))) ab
    quantumWinProbOn G α (insert j.val C) S ≤
      weightedAnchorRestScore G α C S j wAct + restKernelWinL1 G α C S j := by
  classical
  intro wAct
  rw [quantumWinProbOn_insert_eq_sum G α C S j a₀ b₀]
  simp_rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  unfold weightedAnchorRestScore restKernelWinL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [TwoProverGame.anchored_questions, ← map_snd_law, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) ENNReal.toReal_nonneg
  have hw_nn : 0 ≤ wAct q r := Finset.sum_nonneg fun _ _ => POVM.prob_nonneg _ _ _
  have hw_le : wAct q r ≤ 1 := by
    have hnorm := Cslib.ForMathlib.NormedSpace.norm_normalize_le_one
      (checkedVectorGivenRest G α C S j (restQuestions C j r) q
        (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => POVM.prob_nonneg _ _ _).trans ?_
    rw [POVM.sum_prob]
    nlinarith [norm_nonneg (NormedSpace.normalize (checkedVectorGivenRest G α C S j
      (restQuestions C j r) q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)))]
  set d := (restKernel G α C S j q r).toReal - (restKernel G α C S j (none, none) r).toReal
  nlinarith [le_abs_self d, abs_nonneg d]

/-- Comparing the actual checked branch with the prepared state bounds the winning probability of
`insert j C` in terms of the best single-round winning probability `v` on the same local Hilbert
spaces `ι` and `κ`, twice the preparation error, the two-anchor win-mass deviation, and the kernel
`L¹` error. -/
theorem quantumWinProbOn_insert_le_of_prepared (S : RepeatedStrategy) (j : Free)
    (U : Rest j → Option X → Matrix ι ι ℂ) (V : Rest j → Option Y → Matrix κ κ ℂ)
    (hU : ∀ r x, U r x ∈ unitaryGroup ι ℂ) (hV : ∀ r y, V r y ∈ unitaryGroup κ ℂ)
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support)
    {v prepErr : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    let R := (restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin
    anchoredPairRestScore C G α j R (fun q r =>
      ‖preparedCheckedVector G α C S j r (U r q.1) (V r q.2) -
        NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
          q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖) ≤ prepErr →
    quantumWinProbOn G α (insert j.val C) S ≤
      quantumWinProbOn G α C S * (v + 2 * prepErr) +
        |quantumWinProbOn G α C S - anchorWinProbability G α C S j| +
        restKernelWinL1 G α C S j := by
  classical
  intro R hprep
  obtain ⟨⟨a₀⟩, ⟨b₀⟩⟩ := nonempty_answers_of_free C S j
  set p := quantumWinProbOn G α C S
  set p₀ := anchorWinProbability G α C S j
  have hprep_nn : 0 ≤ prepErr :=
    (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).trans hprep
  have hL1_nn : 0 ≤ restKernelWinL1 G α C S j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  by_cases htriv : 1 ≤ v + 2 * prepErr
  · nlinarith [quantumWinProbOn_anti G α S (Finset.subset_insert j.val C),
      quantumWinProbOn_nonneg G α C S, abs_nonneg (p - p₀)]
  push Not at htriv
  let M (q : PairQ) (r : Rest j) : POVM (A × B) (ι × κ) :=
    (aliceSinglePOVM G α C S j (restQuestions C j r) q.1 (Prod.fst ∘ r.answers) a₀).kronecker
      (bobSinglePOVM G α C S j (restQuestions C j r) q.2 (Prod.snd ∘ r.answers) b₀)
  let acc (q : PairQ) : Finset (A × B) :=
    Finset.univ.filter fun ab => (G.anchored α).accepts q.1 q.2 ab.1 ab.2
  let wAct (q : PairQ) (r : Rest j) : ℝ :=
    ∑ ab ∈ acc q, (M q r).prob (NormedSpace.normalize (checkedVectorGivenRest G α C S j
      (restQuestions C j r) q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))) ab
  let wPrep (q : PairQ) (r : Rest j) : ℝ :=
    ∑ ab ∈ acc q, (M q r).prob (preparedCheckedVector G α C S j r (U r q.1) (V r q.2)) ab
  have hact_le : anchoredPairRestScore C G α j R wAct ≤ v + 2 * prepErr := by
    have hpt (q : PairQ) (r : Rest j) (hr : r ∈ R.support) :
        wAct q r ≤ wPrep q r + 2 * ‖preparedCheckedVector G α C S j r (U r q.1) (V r q.2) -
          NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
            q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖ := by
      have hu := (norm_preparedCheckedVector G α C S j hwin r hr (hU r q.1) (hV r q.2)).le
      have hv' := Cslib.ForMathlib.NormedSpace.norm_normalize_le_one
        (checkedVectorGivenRest G α C S j (restQuestions C j r) q (Prod.fst ∘ r.answers)
          (Prod.snd ∘ r.answers))
      linarith [sum_prob_sub_le_two_mul_norm_sub (M q r) (acc q) hu hv']
    have hmono := anchoredPairRestScore_mono C G α j R hpt
    rw [anchoredPairRestScore_add, anchoredPairRestScore_mul] at hmono
    linarith [anchoredPairRestScore_prepared_le G α C S j U V hU hV hwin a₀ b₀ hv]
  have hw_eq : weightedAnchorRestScore G α C S j wAct =
      p₀ * anchoredPairRestScore C G α j R wAct := by
    simpa only [p₀, anchorWinProbability, anchoredPairRestScore, TwoProverGame.anchored_questions,
      ← map_snd_law, R] using weightedAnchorRestScore_eq_winMass_mul G α C S j hwin wAct
  have hL1 : quantumWinProbOn G α (insert j.val C) S ≤
      weightedAnchorRestScore G α C S j wAct + restKernelWinL1 G α C S j :=
    quantumWinProbOn_insert_le_weighted_add_L1 G α C S j a₀ b₀
  have hp0_nn : 0 ≤ p₀ := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hact_le hp0_nn, neg_le_abs (p - p₀), abs_nonneg (p - p₀)]

end SingleRound

end Cslib.PCP.AnchoredDependency
