/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.ClassicalShadows

/-!
# Classical Shadows Sharpness Boundary Witness

Concrete boundary witness for `CslibFrontier.Foundations.Quantum.ClassicalShadows`:
`O₂ = I⊗Z + Z⊗I + 4(Z⊗Z)` on `|00⟩` attains variance `164 > 162 = 3² · 2⁻² tr(O₂²)`, showing
the `4^k` local shadow-norm factor cannot be sharpened to `3^k` for general `k`-local observables,
while satisfying `localShadow_var_le_hs` (`164 ≤ 288`) and `localShadow_var_le_min_opNorm_sq`.
-/

set_option autoImplicit false
set_option linter.privateModule false

namespace Cslib.Quantum.ClassicalShadowsTest

open Cslib.Quantum Cslib.Probability

private theorem trace_pauliWordMatrix_fin2 (w : Fin 2 → Option PauliBasis) :
    (pauliWordMatrix w).trace = if w = fun _ => none then (2 : ℂ) ^ 2 else 0 := by
  have h := trace_pauliWordMatrix_mul w (fun _ => none)
  have hone : pauliWordMatrix (fun _ : Fin 2 => (none : Option PauliBasis)) = 1 := by
    rw [pauliWordMatrix_def]
    simp only [pauliOpMatrix_none]
    exact qubitTensor_one
  rw [hone, Matrix.mul_one, Fintype.card_fin] at h
  exact h


private def wZI : Fin 2 → Option PauliBasis := ![some .Z, none]
private def wIZ : Fin 2 → Option PauliBasis := ![none, some .Z]
private def wZZ : Fin 2 → Option PauliBasis := ![some .Z, some .Z]

private theorem pauliWeight_fin2 (p0 p1 : Option PauliBasis) :
    pauliWeight ![p0, p1] = (if p0.isSome then 1 else 0) + (if p1.isSome then 1 else 0) := by
  have hfilt :
      pauliSupport ![p0, p1] = Finset.univ.filter fun i : Fin 2 => (![p0, p1] i).isSome := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pauliSupport]
  rw [pauliWeight_def, hfilt, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private noncomputable def ket00Density : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pureState (ket (fun _ : Fin 2 => false))

private theorem isDensityMatrix_ket00Density : IsDensityMatrix ket00Density :=
  isDensityMatrix_pureState (norm_ket (fun _ : Fin 2 => false))

private theorem ket00Density_apply (x y : Fin 2 → Bool) :
    ket00Density x y = if x = (fun _ => false) ∧ y = (fun _ => false) then 1 else 0 := by
  rw [ket00Density, pureState_apply, ket_apply, ket_apply]
  by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, star_one, mul_one]
  · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right (fun h => hy h.right), star_zero, mul_zero]
  · rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right (fun h => hx h.left), zero_mul]
  · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (fun h => hx h.left), zero_mul]

private theorem trace_mul_ket00Density (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    (A * ket00Density).trace = A (fun _ => false) (fun _ => false) := by
  let c : ℂ := A (fun _ => false) (fun _ => false)
  change (A * ket00Density).trace = c
  rw [Matrix.trace]
  have hdiag : ∀ x : Fin 2 → Bool,
      (A * ket00Density).diag x = if x = fun _ => false then c else 0 := by
    intro x
    simp only [Matrix.diag, Matrix.mul_apply, ket00Density_apply]
    by_cases hx : x = fun _ => false
    · subst hx
      rw [ite_eq_left rfl, Finset.sum_eq_single (fun _ => false)]
      · simp only [and_self, ↓reduceIte, mul_one, c]
      · intro y _ hy
        rw [ite_eq_right (fun h => hy h.left), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right (fun h => hx h.right), mul_zero]
  simp_rw [hdiag]
  exact (Finset.sum_eq_single_of_mem
    (f := fun x : Fin 2 → Bool => if x = fun _ => false then c else 0)
    (fun _ => false) (Finset.mem_univ _) fun x _ hx => ite_eq_right hx).trans (ite_eq_left rfl)

private noncomputable def obsSharp2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pauliWordMatrix wIZ + pauliWordMatrix wZI + (4 : ℂ) • pauliWordMatrix wZZ

private theorem isHermitian_obsSharp2 : obsSharp2.IsHermitian := by
  rw [obsSharp2, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (isHermitian_pauliWordMatrix wIZ).eq,
    (isHermitian_pauliWordMatrix wZI).eq, (isHermitian_pauliWordMatrix wZZ).eq]
  simp only [star_ofNat]

private theorem isKLocal_obsSharp2 : IsKLocal 2 obsSharp2 := by
  rw [isKLocal_iff]
  refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [isSupportedOn_iff]
  intro w ⟨i, hi, _⟩
  exact absurd (Finset.mem_univ i) hi

private theorem trace_obsSharp2 : obsSharp2.trace = 0 := by
  rw [obsSharp2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    trace_pauliWordMatrix_fin2, trace_pauliWordMatrix_fin2, trace_pauliWordMatrix_fin2]
  have h1 : wIZ ≠ fun _ => none := fun h => by
    have := congr_fun h 1; simp only [wIZ, Matrix.cons_val_one] at this; cases this
  have h2 : wZI ≠ fun _ => none := fun h => by
    have := congr_fun h 0; simp only [wZI, Matrix.cons_val_zero] at this; cases this
  have h3 : wZZ ≠ fun _ => none := fun h => by
    have := congr_fun h 0; simp only [wZZ, Matrix.cons_val_zero] at this; cases this
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  simp only [smul_zero, add_zero]

private theorem tracelessPart_obsSharp2 : tracelessPart obsSharp2 = obsSharp2 := by
  rw [tracelessPart_eq, trace_obsSharp2, mul_zero, zero_smul, sub_zero]

private theorem trace_sq_obsSharp2 : (obsSharp2 * obsSharp2).trace = 72 := by
  have h12 : wIZ ≠ wZI := fun h => by
    have := congr_fun h 0; simp only [wIZ, wZI, Matrix.cons_val_zero] at this; cases this
  have h13 : wIZ ≠ wZZ := fun h => by
    have := congr_fun h 0; simp only [wIZ, wZZ, Matrix.cons_val_zero] at this; cases this
  have h23 : wZI ≠ wZZ := fun h => by
    have := congr_fun h 1; simp only [wZI, wZZ, Matrix.cons_val_one] at this; cases this
  have hexp : obsSharp2 * obsSharp2 =
      pauliWordMatrix wIZ * pauliWordMatrix wIZ +
      pauliWordMatrix wIZ * pauliWordMatrix wZI +
      (4 : ℂ) • (pauliWordMatrix wIZ * pauliWordMatrix wZZ) +
      pauliWordMatrix wZI * pauliWordMatrix wIZ +
      pauliWordMatrix wZI * pauliWordMatrix wZI +
      (4 : ℂ) • (pauliWordMatrix wZI * pauliWordMatrix wZZ) +
      (4 : ℂ) • (pauliWordMatrix wZZ * pauliWordMatrix wIZ) +
      (4 : ℂ) • (pauliWordMatrix wZZ * pauliWordMatrix wZI) +
      (4 : ℂ) • (4 : ℂ) • (pauliWordMatrix wZZ * pauliWordMatrix wZZ) := by
    rw [obsSharp2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, trace_pauliWordMatrix_mul,
    ite_eq_right h12, ite_eq_right h12.symm, ite_eq_right h13, ite_eq_right h13.symm,
    ite_eq_right h23, ite_eq_right h23.symm, ↓reduceIte, Fintype.card_fin, smul_eq_mul]
  norm_num

private theorem shadowEstimator_obsSharp2 (o : ShadowOutcome (Fin 2)) :
    shadowEstimator obsSharp2 o =
      pauliShadowEstimator wIZ o + pauliShadowEstimator wZI o +
        4 * pauliShadowEstimator wZZ o := by
  rw [shadowEstimator_def, obsSharp2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.add_re]
  have h4 : ((4 : ℂ) * (pauliWordMatrix wZZ * shadowSnapshot o).trace).re =
      4 * (pauliWordMatrix wZZ * shadowSnapshot o).trace.re := by
    have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h4, ← shadowEstimator_def, ← shadowEstimator_def, ← shadowEstimator_def,
    shadowEstimator_pauliWordMatrix_eq, shadowEstimator_pauliWordMatrix_eq,
    shadowEstimator_pauliWordMatrix_eq]

private theorem expect_obsSharp2_ket00 :
    PMF.expect (shadowPMF ket00Density isDensityMatrix_ket00Density) (shadowEstimator obsSharp2) =
      6 := by
  rw [expect_shadowEstimator, trace_mul_ket00Density]
  simp only [obsSharp2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pauliWordMatrix_def, qubitTensor_apply, Fin.prod_univ_two, wIZ, wZI, wZZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, pauliOpMatrix_none,
    pauliOpMatrix_some, pauliBasisMatrix_Z, Matrix.one_apply, pauliZ_apply, ↓reduceIte]
  norm_num

private theorem shadowPMF_ket00_ZZ (s : Fin 2 → Bool) :
    (shadowPMF ket00Density isDensityMatrix_ket00Density ⟨fun _ => .Z, s⟩).toReal =
      if s = fun _ => false then (9 : ℝ)⁻¹ else 0 := by
  rw [shadowPMF_toReal, pauliShadowPOVM_effect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_ket00Density, qubitTensor_apply, Fin.prod_univ_two, Fintype.card_fin]
  have hcast : (((3 : ℂ) ^ 2)⁻¹) = ((((9 : ℝ)⁻¹ : ℝ) : ℂ)) := by norm_num
  rw [hcast, Complex.re_ofReal_mul]
  simp only [pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, pauliZ_apply, smul_eq_mul, ↓reduceIte]
  by_cases hs : s = fun _ => false
  · subst hs
    rw [ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hs]
    have hex : s 0 = true ∨ s 1 = true := by
      by_contra h
      push Not at h
      refine hs (funext fun i => ?_)
      fin_cases i
      · exact Bool.eq_false_iff.mpr h.left
      · exact Bool.eq_false_iff.mpr h.right
    rcases hex with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num

private theorem pmfExpect_ket00_cross (g : ShadowOutcome (Fin 2) → ℝ)
    (hsupp : ∀ b s, b ≠ (fun _ => .Z) → g ⟨b, s⟩ = 0) :
    PMF.expect (shadowPMF ket00Density isDensityMatrix_ket00Density) g =
      (9 : ℝ)⁻¹ * g ⟨fun _ => .Z, fun _ => false⟩ := by
  rw [PMF.expect,
    Fintype.sum_equiv (ShadowOutcome.equivProd (Fin 2))
      (fun x => (shadowPMF ket00Density isDensityMatrix_ket00Density x).toReal * g x)
      (fun p => (shadowPMF ket00Density isDensityMatrix_ket00Density ⟨p.1, p.2⟩).toReal *
        g ⟨p.1, p.2⟩)
      (fun _ => by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single (fun _ : Fin 2 => PauliBasis.Z)]
  · rw [Finset.sum_eq_single (fun _ : Fin 2 => false)]
    · rw [shadowPMF_ket00_ZZ, ite_eq_left rfl]
    · intro s _ hs
      rw [shadowPMF_ket00_ZZ, ite_eq_right hs, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hsupp b s hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pauliShadowEstimator_wIZ_ZZ_false :
    pauliShadowEstimator wIZ ⟨fun _ => .Z, fun _ => false⟩ = 3 := by
  rw [pauliShadowEstimator_eq_ite]
  have hmatch : ∀ i : Fin 2, wIZ i = none ∨ wIZ i = some PauliBasis.Z := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [ite_eq_left hmatch, wIZ, pauliWeight_fin2]
  have hprod : ∏ i ∈ pauliSupport ![none, some PauliBasis.Z], (if false then (-1 : ℝ) else 1) =
      1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hprod]
  norm_num

private theorem pauliShadowEstimator_wZI_ZZ_false :
    pauliShadowEstimator wZI ⟨fun _ => .Z, fun _ => false⟩ = 3 := by
  rw [pauliShadowEstimator_eq_ite]
  have hmatch : ∀ i : Fin 2, wZI i = none ∨ wZI i = some PauliBasis.Z := fun i => by
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [ite_eq_left hmatch, wZI, pauliWeight_fin2]
  have hprod : ∏ i ∈ pauliSupport ![some PauliBasis.Z, none], (if false then (-1 : ℝ) else 1) =
      1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hprod]
  norm_num

private theorem pauliShadowEstimator_wZZ_ZZ_false :
    pauliShadowEstimator wZZ ⟨fun _ => .Z, fun _ => false⟩ = 9 := by
  rw [pauliShadowEstimator_eq_ite]
  have hmatch : ∀ i : Fin 2, wZZ i = none ∨ wZZ i = some PauliBasis.Z := fun i => by
    fin_cases i <;> exact Or.inr rfl
  rw [ite_eq_left hmatch, wZZ, pauliWeight_fin2]
  have hprod :
      ∏ i ∈ pauliSupport ![some PauliBasis.Z, some PauliBasis.Z], (if false then (-1 : ℝ) else 1) =
        1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hprod]
  norm_num

private theorem pauliShadowEstimator_mul_eq_zero_of_ne_ZZ
    (w1 w2 : Fin 2 → Option PauliBasis)
    (hZ0 : w1 0 = some .Z ∨ w2 0 = some .Z) (hZ1 : w1 1 = some .Z ∨ w2 1 = some .Z)
    (b : Fin 2 → PauliBasis) (s : Fin 2 → Bool) (hb : b ≠ fun _ => .Z) :
    pauliShadowEstimator w1 ⟨b, s⟩ * pauliShadowEstimator w2 ⟨b, s⟩ = 0 := by
  have hzero : ∀ w i, w i = some .Z → b i ≠ .Z → pauliShadowEstimator w ⟨b, s⟩ = 0 := by
    intro w i hwi hbi
    rw [pauliShadowEstimator_eq_ite]
    refine ite_eq_right fun h => ?_
    rcases h i with hnone | hsome
    · rw [hwi] at hnone; cases hnone
    · rw [hwi] at hsome; exact hbi (Option.some.inj hsome).symm
  have hex : b 0 ≠ .Z ∨ b 1 ≠ .Z := by
    by_contra h
    push Not at h
    refine hb (funext fun i => ?_)
    fin_cases i
    · exact h.left
    · exact h.right
  rcases hex with hb0 | hb1
  · rcases hZ0 with h1 | h2
    · rw [hzero w1 0 h1 hb0, zero_mul]
    · rw [hzero w2 0 h2 hb0, mul_zero]
  · rcases hZ1 with h1 | h2
    · rw [hzero w1 1 h1 hb1, zero_mul]
    · rw [hzero w2 1 h2 hb1, mul_zero]

private theorem test_obsSharp2_ket00_sharpness_witness :
    let p := shadowPMF ket00Density isDensityMatrix_ket00Density
    PMF.expect p (shadowEstimator obsSharp2) = 6 ∧
      PMF.expect p (fun o => (shadowEstimator obsSharp2 o) ^ 2) = 200 ∧
      PMF.variance p (shadowEstimator obsSharp2) = 164 ∧
      (3 : ℝ) ^ 2 * ((obsSharp2 * obsSharp2).trace.re / (2 : ℝ) ^ 2) <
        PMF.variance p (shadowEstimator obsSharp2) ∧
      PMF.variance p (shadowEstimator obsSharp2) ≤
        (4 : ℝ) ^ 2 * ((2 : ℝ) ^ Fintype.card (Fin 2))⁻¹ *
          (tracelessPart obsSharp2 * tracelessPart obsSharp2).trace.re ∧
      (4 : ℝ) ^ 2 * ((2 : ℝ) ^ Fintype.card (Fin 2))⁻¹ *
          (tracelessPart obsSharp2 * tracelessPart obsSharp2).trace.re = 288 ∧
      PMF.variance p (shadowEstimator obsSharp2) ≤
        (4 : ℝ) ^ 2 *
          min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart obsSharp2)‖ ^ 2)
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2‖ ^ 2) := by
  let p := shadowPMF ket00Density isDensityMatrix_ket00Density
  have hIZ2 : PMF.expect p (fun o => (pauliShadowEstimator wIZ o) ^ 2) = 3 := by
    rw [pauliShadow_secondMoment_eq, wIZ, pauliWeight_fin2]; norm_num
  have hZI2 : PMF.expect p (fun o => (pauliShadowEstimator wZI o) ^ 2) = 3 := by
    rw [pauliShadow_secondMoment_eq, wZI, pauliWeight_fin2]; norm_num
  have hZZ2 : PMF.expect p (fun o => (pauliShadowEstimator wZZ o) ^ 2) = 9 := by
    rw [pauliShadow_secondMoment_eq, wZZ, pauliWeight_fin2]; norm_num
  have hIZ_ZI : PMF.expect p (fun o => pauliShadowEstimator wIZ o * pauliShadowEstimator wZI o) =
      1 := by
    rw [pmfExpect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wIZ wZI (Or.inr rfl) (Or.inl rfl) b s hb]
    rw [pauliShadowEstimator_wIZ_ZZ_false, pauliShadowEstimator_wZI_ZZ_false]
    norm_num
  have hIZ_ZZ : PMF.expect p (fun o => pauliShadowEstimator wIZ o * pauliShadowEstimator wZZ o) =
      3 := by
    rw [pmfExpect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wIZ wZZ (Or.inr rfl) (Or.inl rfl) b s hb]
    rw [pauliShadowEstimator_wIZ_ZZ_false, pauliShadowEstimator_wZZ_ZZ_false]
    norm_num
  have hZI_ZZ : PMF.expect p (fun o => pauliShadowEstimator wZI o * pauliShadowEstimator wZZ o) =
      3 := by
    rw [pmfExpect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wZI wZZ (Or.inl rfl) (Or.inr rfl) b s hb]
    rw [pauliShadowEstimator_wZI_ZZ_false, pauliShadowEstimator_wZZ_ZZ_false]
    norm_num
  have hsq : PMF.expect p (fun o => (shadowEstimator obsSharp2 o) ^ 2) = 200 := by
    have hpoint : ∀ o, (p o).toReal * (shadowEstimator obsSharp2 o) ^ 2 =
        (p o).toReal * (pauliShadowEstimator wIZ o) ^ 2 +
        (p o).toReal * (pauliShadowEstimator wZI o) ^ 2 +
        16 * ((p o).toReal * (pauliShadowEstimator wZZ o) ^ 2) +
        2 * ((p o).toReal * (pauliShadowEstimator wIZ o * pauliShadowEstimator wZI o)) +
        8 * ((p o).toReal * (pauliShadowEstimator wIZ o * pauliShadowEstimator wZZ o)) +
        8 * ((p o).toReal * (pauliShadowEstimator wZI o * pauliShadowEstimator wZZ o)) := by
      intro o
      rw [shadowEstimator_obsSharp2]
      ring
    rw [PMF.expect]
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [PMF.expect] at hIZ2 hZI2 hZZ2 hIZ_ZI hIZ_ZZ hZI_ZZ
    linarith
  have hvar : PMF.variance p (shadowEstimator obsSharp2) = 164 := by
    rw [PMF.variance_eq_expect_sq_sub_sq, hsq, expect_obsSharp2_ket00]
    norm_num
  refine ⟨expect_obsSharp2_ket00, hsq, hvar, ?_,
    localShadow_var_le_hs ket00Density isDensityMatrix_ket00Density obsSharp2
      isHermitian_obsSharp2 isKLocal_obsSharp2, ?_,
    localShadow_var_le_min_opNorm_sq ket00Density isDensityMatrix_ket00Density obsSharp2
      isHermitian_obsSharp2 isKLocal_obsSharp2⟩
  · rw [hvar, trace_sq_obsSharp2]
    norm_num
  · rw [tracelessPart_obsSharp2, trace_sq_obsSharp2, Fintype.card_fin]
    norm_num

/-- Same oblivious `(r, K)` / `(r, Kloc)` schedules (`shadowMedianRounds` and `shadowBatchSize`)
apply simultaneously across distinct quantum states (`ket00Density` and `ket11`) and distinct
observable lists for both `pauliShadow_sampleComplexity` and `localShadow_sampleComplexity`. -/
private theorem test_oblivious_shadow_schedule :
    let r := shadowMedianRounds 2 (1 / 10)
    let K := shadowBatchSize ((3 : ℝ) ^ 2) (1 / 2)
    let ket11 := pureState (ket (fun _ : Fin 2 => true))
    let hket11 : IsDensityMatrix ket11 := isDensityMatrix_pureState (norm_ket _)
    let w1 : Fin 2 → (Fin 2 → Option PauliBasis) := ![wIZ, wZI]
    let w2 : Fin 2 → (Fin 2 → Option PauliBasis) := ![wZZ, wIZ]
    let o1 : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ![obsSharp2, obsSharp2]
    let o2 : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ![pauliWordMatrix wZZ, obsSharp2]
    let B := max 1 (max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2‖
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliWordMatrix wZZ)‖)
    let Kloc := shadowBatchSize ((4 : ℝ) ^ 2 * B ^ 2) (1 / 2)
    1 ≤ r ∧ 1 ≤ K ∧ 1 ≤ Kloc ∧
      ((medianOfMeansPMF (shadowPMF ket00Density isDensityMatrix_ket00Density) r K).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (pauliShadowEstimator (w1 m)) ω -
            (pauliWordMatrix (w1 m) * ket00Density).trace.re|}).toReal ≤ 1 / 10 ∧
      ((medianOfMeansPMF (shadowPMF ket11 hket11) r K).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (pauliShadowEstimator (w2 m)) ω -
            (pauliWordMatrix (w2 m) * ket11).trace.re|}).toReal ≤ 1 / 10 ∧
      (2 * r * K : ℝ) ≤ 84 * (3 : ℝ) ^ 2 * Real.log ((2 : ℝ) / (1 / 10)) / (1 / 2) ^ 2 ∧
      ((medianOfMeansPMF (shadowPMF ket00Density isDensityMatrix_ket00Density) r
          Kloc).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (shadowEstimator (o1 m)) ω -
            (o1 m * ket00Density).trace.re|}).toReal ≤ 1 / 10 ∧
      ((medianOfMeansPMF (shadowPMF ket11 hket11) r Kloc).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (shadowEstimator (o2 m)) ω -
            (o2 m * ket11).trace.re|}).toReal ≤ 1 / 10 ∧
      (2 * r * Kloc : ℝ) ≤
        84 * ((4 : ℝ) ^ 2 * B ^ 2) * Real.log ((2 : ℝ) / (1 / 10)) / (1 / 2) ^ 2 := by
  intro r K ket11 hket11 w1 w2 o1 o2 B Kloc
  have hw1 : ∀ m : Fin 2, pauliWeight (w1 m) ≤ 2 := fun m => by
    fin_cases m <;> simp [w1, wIZ, wZI, pauliWeight_fin2]
  have hw2 : ∀ m : Fin 2, pauliWeight (w2 m) ≤ 2 := fun m => by
    fin_cases m <;> simp [w2, wZZ, wIZ, pauliWeight_fin2]
  have hloc_any : ∀ A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ, IsKLocal 2 A := fun A => by
    rw [isKLocal_iff]
    refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin], ?_⟩
    rw [isSupportedOn_iff]
    intro w ⟨i, hi, _⟩
    exact absurd (Finset.mem_univ i) hi
  have hp1 := pauliShadow_sampleComplexity ket00Density isDensityMatrix_ket00Density w1 hw1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hp2 := pauliShadow_sampleComplexity ket11 hket11 w2 hw2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hB1 : ∀ m : Fin 2, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (o1 m)‖ ≤ B := fun m => by
    fin_cases m <;> exact (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : ∀ m : Fin 2, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (o2 m)‖ ≤ B := fun m => by
    fin_cases m
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  have hl1 := localShadow_sampleComplexity ket00Density isDensityMatrix_ket00Density o1
    (fun m => by fin_cases m <;> exact isHermitian_obsSharp2) (fun m => hloc_any _)
    hB1 (by norm_num : (0 : ℝ) < 1 / 2) (le_trans (by norm_num) (le_max_left _ _))
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hl2 := localShadow_sampleComplexity ket11 hket11 o2
    (fun m => by
      fin_cases m
      · exact isHermitian_pauliWordMatrix wZZ
      · exact isHermitian_obsSharp2)
    (fun m => hloc_any _)
    hB2 (by norm_num : (0 : ℝ) < 1 / 2) (le_trans (by norm_num) (le_max_left _ _))
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  exact ⟨one_le_shadowMedianRounds _ _, one_le_shadowBatchSize _ _, one_le_shadowBatchSize _ _,
    hp1.1, hp2.1, hp1.2, hl1.1, hl2.1, hl1.2⟩

end Cslib.Quantum.ClassicalShadowsTest
