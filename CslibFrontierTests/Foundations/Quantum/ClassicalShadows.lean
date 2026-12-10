/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.ClassicalShadows
import CslibFrontier.Foundations.Quantum.Measurement

/-!
# Classical Shadows Companion Test Suite

Zero-export concrete non-vacuous witness tests exercising
`CslibFrontier.Foundations.Quantum.ClassicalShadows` through ordinary `import` (never
`import all`):

1. `d = 2` six-state projective 3-design (`pauliSixStateDesign`), depolarizing channel inversion,
   and tight single-qubit `pauliZ` variance witnesses on `|+⟩` (`Var = 3`) and `|0⟩` (`Var = 2`).
2. Canonical `n = 2` Bell state (`Cslib.Quantum.bell`) unbiasedness, off-diagonal coherence
   `⟨00|E[ρ̂]|11⟩ = 1/2`, stabilizer expansion, `Y⊗Y` `pauliString` phase boundary, and exact
   expectations, second moments `3^k`, and variances on `I⊗I`, `Z⊗I`, `Z⊗Z`, `X⊗X`, `Y⊗Y`, `X⊗Z`.
3. `k`-local sharpness boundary witness `O₂ = I⊗Z + Z⊗I + 4(Z⊗Z)` on `|00⟩` (`Var = 164 >
   162 = 3² · 2⁻² tr(O₂²)`), together with `IsKLocal 2 O₂`, `localShadow_var_le_hs` (`164 ≤ 288`),
   `localShadow_var_le_min_opNorm_sq` (`164 ≤ 576`), and concrete `localShadow_sampleComplexity`.
4. Non-uniform `biasedBoolPMF` (`P(true) = 1/4`) weighted-`PMF` expectation, variance, batch-mean,
   median-of-means, and exact `M = 10^6, k = 3, ε = 1/20, δ = 1/100` parameter witnesses.
5. End-to-end quantum simultaneous sample-complexity witnesses: `n = 100`-qubit `M = 10^6, k = 3`
   (`pauliShadow_sampleComplexity_million_witness`), `n = 2` Bell 6-word
   (`pauliShadow_sampleComplexity`), and `n = 2` 2-local Hermitian
   (`localShadow_sampleComplexity`).
-/

set_option autoImplicit false
set_option linter.privateModule false

namespace Cslib.Quantum.ClassicalShadowsTest

open Cslib.Quantum Cslib.Probability

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.fst, p.snd]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    cases p
    rfl

private theorem sum_fin2_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [Fintype.sum_equiv fin2BoolEquiv (fun x => f x) (fun p => f ![p.fst, p.snd]) fun x => by
    congr 1
    exact (fin2BoolEquiv.left_inv x).symm]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

private theorem inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem trace_pauliWordMatrix_fin2 (w : Fin 2 → Option PauliBasis) :
    (pauliWordMatrix w).trace = if w = fun _ => none then (2 : ℂ) ^ 2 else 0 := by
  have h := trace_pauliWordMatrix_mul w (fun _ => none)
  have hone : pauliWordMatrix (fun _ : Fin 2 => (none : Option PauliBasis)) = 1 := by
    rw [pauliWordMatrix_def]
    simp only [pauliOpMatrix_none]
    exact qubitTensor_one
  rw [hone, Matrix.mul_one, Fintype.card_fin] at h
  exact h

/-! ### 1. `d = 2` six-state projective 3-design & tight single-qubit variance witnesses -/

private theorem test_pauliSixStateDesign_witness :
    (∑ p : PauliBasis × Bool, pauliSixStateDesign.weight p = 1) ∧
      (Nat.ascFactorial 2 3 = 24) ∧
      (singleQubitShadowChannelInv (singleQubitShadowChannel pauliZ) = pauliZ) ∧
      (singleQubitShadowChannel (singleQubitShadowChannelInv pauliZ) = pauliZ) ∧
      (pauliSixStateDesign.snapshot (.Z, false) = singleQubitSnapshot .Z false) ∧
      (singleQubitShadowChannel pauliZ = (3 : ℂ)⁻¹ • (pauliZ + pauliZ.trace • 1)) :=
  ⟨pauliSixStateDesign.sum_weight, by decide,
    singleQubitShadowChannelInv_comp pauliZ,
    singleQubitShadowChannel_comp_inv pauliZ,
    pauliSixStateDesign_snapshot_eq .Z false,
    singleQubitShadowChannel_eq pauliZ⟩

private theorem trace_pauliZ_mul_plus :
    (pauliBasisMatrix .Z * pureState (pauliEigenvec .X false)).trace = 0 := by
  rw [pureState_pauliEigenvec, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_add, trace_pauliBasisMatrix, zero_add, Matrix.trace_smul,
    trace_pauliBasisMatrix_mul]
  simp only [reduceCtorEq, ↓reduceIte, smul_zero]

private theorem trace_pauliZ_mul_zero :
    (pauliBasisMatrix .Z * pureState (pauliEigenvec .Z false)).trace = 1 := by
  rw [pureState_pauliEigenvec, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_add, trace_pauliBasisMatrix, zero_add, Matrix.trace_smul,
    trace_pauliBasisMatrix_mul]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, one_mul]
  norm_num

private theorem test_singleQubit_pauliSixState_witnesses :
    (let ρPlus := pureState (pauliEigenvec .X false);
      (∑ x : PauliBasis × Bool,
        pauliSixStateDesign.toPOVM.densityProb ρPlus x *
          ((pauliBasisMatrix .Z * pauliSixStateDesign.snapshot x).trace.re -
            (pauliBasisMatrix .Z * ρPlus).trace.re) ^ 2) = 3) ∧
    (let ρZero := pureState (pauliEigenvec .Z false);
      (∑ x : PauliBasis × Bool,
        pauliSixStateDesign.toPOVM.densityProb ρZero x *
          ((pauliBasisMatrix .Z * pauliSixStateDesign.snapshot x).trace.re -
            (pauliBasisMatrix .Z * ρZero).trace.re) ^ 2) = 2) := by
  have hPlus : IsDensityMatrix (pureState (pauliEigenvec .X false)) :=
    isDensityMatrix_pureState (norm_pauliEigenvec .X false)
  have hZero : IsDensityMatrix (pureState (pauliEigenvec .Z false)) :=
    isDensityMatrix_pureState (norm_pauliEigenvec .Z false)
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [pauliSixState_pauli_variance_eq hPlus .Z, trace_pauliZ_mul_plus, Complex.zero_re]
    norm_num
  · dsimp only
    rw [pauliSixState_pauli_variance_eq hZero .Z, trace_pauliZ_mul_zero, Complex.one_re]
    norm_num

private theorem test_singleQubit_shadowPMF_pauliZ_witnesses :
    (let ρ : Matrix (Unit → Bool) (Unit → Bool) ℂ :=
        qubitTensor (fun _ => pureState (pauliEigenvec .X false))
      ∃ hρ : IsDensityMatrix ρ,
        PMF.expect (shadowPMF ρ hρ) (shadowEstimator (pauliWordMatrix (fun _ => some .Z))) = 0 ∧
        PMF.variance (shadowPMF ρ hρ)
          (shadowEstimator (pauliWordMatrix (fun _ => some .Z))) = 3) ∧
    (let ρ : Matrix (Unit → Bool) (Unit → Bool) ℂ :=
        qubitTensor (fun _ => pureState (pauliEigenvec .Z false))
      ∃ hρ : IsDensityMatrix ρ,
        PMF.expect (shadowPMF ρ hρ) (shadowEstimator (pauliWordMatrix (fun _ => some .Z))) = 1 ∧
        PMF.variance (shadowPMF ρ hρ)
          (shadowEstimator (pauliWordMatrix (fun _ => some .Z))) = 2) := by
  have hwt : pauliWeight (fun _ : Unit => some PauliBasis.Z) = 1 := by
    rw [pauliWeight_def]
    have hsupp : pauliSupport (fun _ : Unit => some PauliBasis.Z) = Finset.univ := by
      ext u
      simp only [mem_pauliSupport, Option.isSome_some, Finset.mem_univ]
    rw [hsupp, Finset.card_univ, Fintype.card_unique]
  have hunit_pure : ∀ (b : PauliBasis) (s : Bool),
      qubitTensor (fun _ : Unit => pureState (pauliEigenvec b s)) =
        pureState (WithLp.toLp 2 fun x : Unit → Bool => (pauliEigenvec b s).ofLp (x ())) := by
    intro b s
    ext x y
    rw [qubitTensor_apply, Fintype.prod_unique, pureState_apply, pureState_apply]
  have hunit_norm : ∀ (b : PauliBasis) (s : Bool),
      ‖(WithLp.toLp 2 fun x : Unit → Bool => (pauliEigenvec b s).ofLp (x ()) :
        EuclideanSpace ℂ (Unit → Bool))‖ = 1 := by
    intro b s
    have hsq : ‖(WithLp.toLp 2 fun x : Unit → Bool => (pauliEigenvec b s).ofLp (x ()) :
        EuclideanSpace ℂ (Unit → Bool))‖ ^ 2 = ‖pauliEigenvec b s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (Equiv.funUnique Unit Bool)
        (fun x => ‖(pauliEigenvec b s).ofLp (x ())‖ ^ 2)
        (fun t => ‖(pauliEigenvec b s).ofLp t‖ ^ 2) fun _ => rfl
    rw [norm_pauliEigenvec, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 fun x : Unit → Bool =>
      (pauliEigenvec b s).ofLp (x ()) : EuclideanSpace ℂ (Unit → Bool))]
  refine ⟨?_, ?_⟩
  · dsimp only
    have hρ : IsDensityMatrix
        (qubitTensor (fun _ : Unit => pureState (pauliEigenvec .X false))) := by
      rw [hunit_pure]
      exact isDensityMatrix_pureState (hunit_norm .X false)
    refine ⟨hρ, ?_, ?_⟩
    · rw [expect_shadowEstimator, pauliWordMatrix_def, qubitTensor_mul, trace_qubitTensor,
        Fintype.prod_unique, pauliOpMatrix_some, trace_pauliZ_mul_plus, Complex.zero_re]
    · rw [shadowEstimator_pauliWordMatrix_var_eq, hwt, pauliWordMatrix_def, qubitTensor_mul,
        trace_qubitTensor, Fintype.prod_unique, pauliOpMatrix_some, trace_pauliZ_mul_plus,
        Complex.zero_re]
      norm_num
  · dsimp only
    have hρ : IsDensityMatrix
        (qubitTensor (fun _ : Unit => pureState (pauliEigenvec .Z false))) := by
      rw [hunit_pure]
      exact isDensityMatrix_pureState (hunit_norm .Z false)
    refine ⟨hρ, ?_, ?_⟩
    · rw [expect_shadowEstimator, pauliWordMatrix_def, qubitTensor_mul, trace_qubitTensor,
        Fintype.prod_unique, pauliOpMatrix_some, trace_pauliZ_mul_zero, Complex.one_re]
    · rw [shadowEstimator_pauliWordMatrix_var_eq, hwt, pauliWordMatrix_def, qubitTensor_mul,
        trace_qubitTensor, Fintype.prod_unique, pauliOpMatrix_some, trace_pauliZ_mul_zero,
        Complex.one_re]
      norm_num

/-! ### 2. Canonical `n = 2` Bell state (`Cslib.Quantum.bell`) witnesses -/

private noncomputable def bellKet2 : EuclideanSpace ℂ (Fin 2 → Bool) :=
  WithLp.toLp 2 fun x => bell.ofLp (x 0, x 1)

private theorem bellKet2_apply (x : Fin 2 → Bool) :
    bellKet2.ofLp x = bell.ofLp (x 0, x 1) := by rfl

private theorem norm_bellKet2 : ‖bellKet2‖ = 1 := by
  have hsq : ‖bellKet2‖ ^ 2 = ‖bell‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv fin2BoolEquiv
      (fun x => ‖bellKet2.ofLp x‖ ^ 2) (fun p => ‖bell.ofLp p‖ ^ 2) fun x => by
        rw [bellKet2_apply]
        rfl
  rw [norm_bell, one_pow] at hsq
  nlinarith [norm_nonneg bellKet2]

private noncomputable def bellDensity2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pureState bellKet2

private theorem isDensityMatrix_bellDensity2 : IsDensityMatrix bellDensity2 :=
  isDensityMatrix_pureState norm_bellKet2

private theorem bellDensity2_apply (x y : Fin 2 → Bool) :
    bellDensity2 x y = if x 0 = x 1 ∧ y 0 = y 1 then (2 : ℂ)⁻¹ else 0 := by
  rw [bellDensity2, pureState_apply, bellKet2_apply, bellKet2_apply, bell_apply, bell_apply]
  by_cases hx : x 0 = x 1 <;> by_cases hy : y 0 = y 1
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩]
    simp only [Complex.star_def, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
    rw [← sq]
    exact inv_sqrt_two_sq
  · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right (fun h => hy h.right)]
    simp only [star_zero, mul_zero]
  · rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right (fun h => hx h.left)]
    simp only [zero_mul]
  · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (fun h => hx h.left)]
    simp only [zero_mul]

private theorem trace_pauliWord2_bell (p0 p1 : Option PauliBasis) :
    (pauliWordMatrix ![p0, p1] * bellDensity2).trace =
      (2 : ℂ)⁻¹ *
        (pauliOpMatrix p0 false false * pauliOpMatrix p1 false false +
         pauliOpMatrix p0 false true * pauliOpMatrix p1 false true +
         pauliOpMatrix p0 true false * pauliOpMatrix p1 true false +
         pauliOpMatrix p0 true true * pauliOpMatrix p1 true true) := by
  rw [Matrix.trace, sum_fin2_bool]
  simp only [Matrix.diag, Matrix.mul_apply, sum_fin2_bool, bellDensity2_apply,
    pauliWordMatrix_def, qubitTensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false,
    and_self, and_false, false_and, ↓reduceIte]
  ring

private def wII : Fin 2 → Option PauliBasis := ![none, none]
private def wZI : Fin 2 → Option PauliBasis := ![some .Z, none]
private def wIZ : Fin 2 → Option PauliBasis := ![none, some .Z]
private def wZZ : Fin 2 → Option PauliBasis := ![some .Z, some .Z]
private def wXX : Fin 2 → Option PauliBasis := ![some .X, some .X]
private def wYY : Fin 2 → Option PauliBasis := ![some .Y, some .Y]
private def wXZ : Fin 2 → Option PauliBasis := ![some .X, some .Z]

private theorem pauliWeight_fin2 (p0 p1 : Option PauliBasis) :
    pauliWeight ![p0, p1] = (if p0.isSome then 1 else 0) + (if p1.isSome then 1 else 0) := by
  have hfilt :
      pauliSupport ![p0, p1] = Finset.univ.filter fun i : Fin 2 => (![p0, p1] i).isSome := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pauliSupport]
  rw [pauliWeight_def, hfilt, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem test_bell2_unbiased_and_coherence :
    IsDensityMatrix bellDensity2 ∧
      (∑ o : ShadowOutcome (Fin 2),
        (shadowPMF bellDensity2 isDensityMatrix_bellDensity2 o).toReal • shadowSnapshot o =
          bellDensity2) ∧
      ((∑ o : ShadowOutcome (Fin 2),
        (shadowPMF bellDensity2 isDensityMatrix_bellDensity2 o).toReal • shadowSnapshot o)
          ![false, false] ![true, true] = (2 : ℂ)⁻¹) := by
  refine ⟨isDensityMatrix_bellDensity2, expect_shadowSnapshot _ _, ?_⟩
  rw [expect_shadowSnapshot, bellDensity2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_self, ↓reduceIte]

private theorem test_bell2_stabilizer_expansion :
    bellDensity2 =
      (4 : ℂ)⁻¹ • (pauliWordMatrix wII + pauliWordMatrix wXX - pauliWordMatrix wYY +
        pauliWordMatrix wZZ) := by
  ext x y
  have hx : x = ![x 0, x 1] := (fin2BoolEquiv.left_inv x).symm
  have hy : y = ![y 0, y 1] := (fin2BoolEquiv.left_inv y).symm
  rw [hx, hy]
  cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
    simp only [bellDensity2_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, pauliWordMatrix_def, qubitTensor_apply, Fin.prod_univ_two,
      wII, wXX, wYY, wZZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      pauliOpMatrix_none, pauliOpMatrix_some, pauliBasisMatrix_X, pauliBasisMatrix_Y,
      pauliBasisMatrix_Z, Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      and_self, and_false, false_and, ↓reduceIte] <;>
    first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring)

private theorem test_bell2_YY_phase_boundary :
    pauliWordMatrix wYY = -pauliString (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) ∧
      (pauliWordMatrix wYY * bellDensity2).trace = -1 ∧
      (pauliString (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) * bellDensity2).trace = 1 := by
  have hbridge : pauliWordMatrix wYY =
      -pauliString (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) := by
    rw [pauliWordMatrix_eq_smul_pauliString]
    have hx : pauliWordXBits wYY = fun _ : Fin 2 => true := by
      funext i
      fin_cases i <;> simp only [pauliWordXBits_apply, wYY] <;> rfl
    have hz : pauliWordZBits wYY = fun _ : Fin 2 => true := by
      funext i
      fin_cases i <;> simp only [pauliWordZBits_apply, wYY] <;> rfl
    have hy : pauliWordYCount wYY = 2 := by
      rw [pauliWordYCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
      simp only [wYY, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    rw [hx, hz, hy, Complex.I_sq, neg_one_smul]
  have htr : (pauliWordMatrix wYY * bellDensity2).trace = -1 := by
    rw [wYY, trace_pauliWord2_bell]
    simp only [pauliOpMatrix_some, pauliBasisMatrix_Y, pauliY_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
    ring_nf
    simp only [Complex.I_sq]
  refine ⟨hbridge, htr, ?_⟩
  have hneg : -(pauliString (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) * bellDensity2).trace =
      -1 := by
    rw [← Matrix.trace_neg, ← Matrix.neg_mul, ← hbridge, htr]
  exact neg_inj.mp hneg

private theorem test_bell2_all_six_pauli_witnesses :
    let p := shadowPMF bellDensity2 isDensityMatrix_bellDensity2
    (pauliWeight wII = 0 ∧ PMF.expect p (pauliShadowEstimator wII) = 1 ∧
      PMF.expect p (fun o => (pauliShadowEstimator wII o) ^ 2) = 1 ∧
      PMF.variance p (pauliShadowEstimator wII) = 0) ∧
    (pauliWeight wZI = 1 ∧ PMF.expect p (pauliShadowEstimator wZI) = 0 ∧
      PMF.expect p (fun o => (pauliShadowEstimator wZI o) ^ 2) = 3 ∧
      PMF.variance p (pauliShadowEstimator wZI) = 3) ∧
    (pauliWeight wZZ = 2 ∧ PMF.expect p (pauliShadowEstimator wZZ) = 1 ∧
      PMF.expect p (fun o => (pauliShadowEstimator wZZ o) ^ 2) = 9 ∧
      PMF.variance p (pauliShadowEstimator wZZ) = 8) ∧
    (pauliWeight wXX = 2 ∧ PMF.expect p (pauliShadowEstimator wXX) = 1 ∧
      PMF.expect p (fun o => (pauliShadowEstimator wXX o) ^ 2) = 9 ∧
      PMF.variance p (pauliShadowEstimator wXX) = 8) ∧
    (pauliWeight wYY = 2 ∧ PMF.expect p (pauliShadowEstimator wYY) = -1 ∧
      PMF.expect p (fun o => (pauliShadowEstimator wYY o) ^ 2) = 9 ∧
      PMF.variance p (pauliShadowEstimator wYY) = 8) ∧
    (pauliWeight wXZ = 2 ∧ PMF.expect p (pauliShadowEstimator wXZ) = 0 ∧
      PMF.expect p (fun o => (pauliShadowEstimator wXZ o) ^ 2) = 9 ∧
      PMF.variance p (pauliShadowEstimator wXZ) = 9) := by
  have htrII : (pauliWordMatrix wII * bellDensity2).trace.re = 1 := by
    rw [wII, trace_pauliWord2_bell]
    simp only [pauliOpMatrix_none, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte]
    norm_num
  have htrZI : (pauliWordMatrix wZI * bellDensity2).trace.re = 0 := by
    rw [wZI, trace_pauliWord2_bell]
    simp only [pauliOpMatrix_some, pauliOpMatrix_none, pauliBasisMatrix_Z, Matrix.one_apply,
      pauliZ_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    norm_num
  have htrZZ : (pauliWordMatrix wZZ * bellDensity2).trace.re = 1 := by
    rw [wZZ, trace_pauliWord2_bell]
    simp only [pauliOpMatrix_some, pauliBasisMatrix_Z, pauliZ_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
    norm_num
  have htrXX : (pauliWordMatrix wXX * bellDensity2).trace.re = 1 := by
    rw [wXX, trace_pauliWord2_bell]
    simp only [pauliOpMatrix_some, pauliBasisMatrix_X, pauliX_apply, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte]
    norm_num
  have htrYY : (pauliWordMatrix wYY * bellDensity2).trace.re = -1 := by
    rw [test_bell2_YY_phase_boundary.right.left, Complex.neg_re, Complex.one_re]
  have htrXZ : (pauliWordMatrix wXZ * bellDensity2).trace.re = 0 := by
    rw [wXZ, trace_pauliWord2_bell]
    simp only [pauliOpMatrix_some, pauliBasisMatrix_X, pauliBasisMatrix_Z, pauliX_apply,
      pauliZ_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      ↓reduceIte]
    norm_num
  have hwII : pauliWeight wII = 0 := by rw [wII, pauliWeight_fin2]; decide
  have hwZI : pauliWeight wZI = 1 := by rw [wZI, pauliWeight_fin2]; decide
  have hwZZ : pauliWeight wZZ = 2 := by rw [wZZ, pauliWeight_fin2]; decide
  have hwXX : pauliWeight wXX = 2 := by rw [wXX, pauliWeight_fin2]; decide
  have hwYY : pauliWeight wYY = 2 := by rw [wYY, pauliWeight_fin2]; decide
  have hwXZ : pauliWeight wXZ = 2 := by rw [wXZ, pauliWeight_fin2]; decide
  refine ⟨⟨hwII, ?_, ?_, ?_⟩, ⟨hwZI, ?_, ?_, ?_⟩, ⟨hwZZ, ?_, ?_, ?_⟩,
    ⟨hwXX, ?_, ?_, ?_⟩, ⟨hwYY, ?_, ?_, ?_⟩, ⟨hwXZ, ?_, ?_, ?_⟩⟩
  · rw [expect_pauliShadowEstimator, htrII]
  · rw [pauliShadow_secondMoment_eq, hwII]; norm_num
  · rw [pauliShadow_var_eq, hwII, htrII]; norm_num
  · rw [expect_pauliShadowEstimator, htrZI]
  · rw [pauliShadow_secondMoment_eq, hwZI]; norm_num
  · rw [pauliShadow_var_eq, hwZI, htrZI]; norm_num
  · rw [expect_pauliShadowEstimator, htrZZ]
  · rw [pauliShadow_secondMoment_eq, hwZZ]; norm_num
  · rw [pauliShadow_var_eq, hwZZ, htrZZ]; norm_num
  · rw [expect_pauliShadowEstimator, htrXX]
  · rw [pauliShadow_secondMoment_eq, hwXX]; norm_num
  · rw [pauliShadow_var_eq, hwXX, htrXX]; norm_num
  · rw [expect_pauliShadowEstimator, htrYY]
  · rw [pauliShadow_secondMoment_eq, hwYY]; norm_num
  · rw [pauliShadow_var_eq, hwYY, htrYY]; norm_num
  · rw [expect_pauliShadowEstimator, htrXZ]
  · rw [pauliShadow_secondMoment_eq, hwXZ]; norm_num
  · rw [pauliShadow_var_eq, hwXZ, htrXZ]; norm_num

/-! ### 3. `k`-local sharpness boundary (`k = 2`, `O₂ = I⊗Z + Z⊗I + 4(Z⊗Z)` on `|00⟩`) -/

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

private theorem obsSharp2_apply_ne {x y : Fin 2 → Bool} (hxy : x ≠ y) :
    obsSharp2 x y = 0 := by
  have hex : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h
    push Not at h
    refine hxy (funext fun i => ?_)
    fin_cases i
    · exact h.left
    · exact h.right
  simp only [obsSharp2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pauliWordMatrix_def, qubitTensor_apply, Fin.prod_univ_two, wIZ, wZI, wZZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, pauliOpMatrix_none, pauliOpMatrix_some,
    pauliBasisMatrix_Z, Matrix.one_apply, pauliZ_apply]
  rcases hex with h0 | h1
  · simp only [ite_eq_right h0]
    norm_num
  · simp only [ite_eq_right h1]
    norm_num

private theorem norm_obsSharp2_diag_le (x : Fin 2 → Bool) :
    ‖obsSharp2 x x‖ ≤ 6 := by
  have hdiag : obsSharp2 x x =
      (if x 1 then (-1 : ℂ) else 1) + (if x 0 then (-1 : ℂ) else 1) +
        4 * ((if x 0 then (-1 : ℂ) else 1) * (if x 1 then (-1 : ℂ) else 1)) := by
    simp only [obsSharp2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pauliWordMatrix_def, qubitTensor_apply, Fin.prod_univ_two, wIZ, wZI, wZZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, pauliOpMatrix_none, pauliOpMatrix_some,
      pauliBasisMatrix_Z, Matrix.one_apply, pauliZ_apply, ↓reduceIte]
    ring
  rw [hdiag]
  cases x 0 <;> cases x 1 <;> norm_num

private theorem opNorm_obsSharp2_le :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2‖ ≤ 6 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2 v‖ ^ 2 ≤ (6 * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2 v).ofLp x =
        obsSharp2 x x * v.ofLp x := by
      change (obsSharp2.mulVec v.ofLp) x = obsSharp2 x x * v.ofLp x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
      · intro y _ hy
        rw [obsSharp2_apply_ne (Ne.symm hy), zero_mul]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hmul, norm_mul, mul_pow]
    have hle : ‖obsSharp2 x x‖ ^ 2 ≤ (6 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_obsSharp2_diag_le x) 2
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2 v), norm_nonneg v]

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

private theorem expect_ket00_cross (g : ShadowOutcome (Fin 2) → ℝ)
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
    rw [expect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wIZ wZI (Or.inr rfl) (Or.inl rfl) b s hb]
    rw [pauliShadowEstimator_wIZ_ZZ_false, pauliShadowEstimator_wZI_ZZ_false]
    norm_num
  have hIZ_ZZ : PMF.expect p (fun o => pauliShadowEstimator wIZ o * pauliShadowEstimator wZZ o) =
      3 := by
    rw [expect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wIZ wZZ (Or.inr rfl) (Or.inl rfl) b s hb]
    rw [pauliShadowEstimator_wIZ_ZZ_false, pauliShadowEstimator_wZZ_ZZ_false]
    norm_num
  have hZI_ZZ : PMF.expect p (fun o => pauliShadowEstimator wZI o * pauliShadowEstimator wZZ o) =
      3 := by
    rw [expect_ket00_cross _ fun b s hb =>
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

/-! ### 4. Non-uniform `biasedBoolPMF` weighted-`PMF` median-of-means & parameter witnesses -/

private noncomputable def biasedBoolPMF : PMF Bool :=
  ⟨fun b => if b then (1 / 4 : ENNReal) else 3 / 4, by
    have hsum : (∑ b : Bool, if b then (1 / 4 : ENNReal) else 3 / 4) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    simpa only [hsum] using
      hasSum_fintype (fun b : Bool => if b then (1 / 4 : ENNReal) else 3 / 4)⟩

private def boolIndicator : Bool → ℝ := fun b => if b then 1 else 0

private theorem test_biasedBoolPMF_expect : PMF.expect biasedBoolPMF boolIndicator = 1 / 4 := by
  rw [PMF.expect, Fintype.sum_bool]
  change ((1 / 4 : ENNReal).toReal * 1) + ((3 / 4 : ENNReal).toReal * 0) = 1 / 4
  norm_num

private theorem test_biasedBoolPMF_var : PMF.variance biasedBoolPMF boolIndicator = 3 / 16 := by
  rw [PMF.variance, test_biasedBoolPMF_expect, Fintype.sum_bool]
  change ((1 / 4 : ENNReal).toReal * (1 - 1 / 4) ^ 2) +
      ((3 / 4 : ENNReal).toReal * (0 - 1 / 4) ^ 2) = 3 / 16
  norm_num

private theorem test_biasedBoolPMF_batch_var :
    PMF.variance (PMF.iid biasedBoolPMF 12)
        (fun v => Finset.univ.expect fun l => boolIndicator (v l)) =
      1 / 64 := by
  rw [PMF.variance_iid_expect biasedBoolPMF (by omega), test_biasedBoolPMF_var]
  norm_num

private theorem test_biasedBoolPMF_mom_witness :
    ((medianOfMeansPMF biasedBoolPMF 5 9).toOuterMeasure
      {ω | (1 / 4 : ℝ) < |medianOfMeans boolIndicator ω - 1 / 4|}).toReal ≤ (8 / 9) ^ 5 := by
  have h := pmf_medianOfMeans_abs_sub_gt_le biasedBoolPMF (r := 5) (K := 9) (by omega)
    boolIndicator (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by rw [test_biasedBoolPMF_var]; norm_num)
  rwa [test_biasedBoolPMF_expect] at h

private theorem test_witness_million_biasedBool :
    ((medianOfMeansPMF biasedBoolPMF 157 32400).toOuterMeasure
      {ω | ∃ _m : Fin (10 ^ 6),
        (1 / 20 : ℝ) < |medianOfMeans boolIndicator ω - 1 / 4|}).toReal ≤ 1 / 100 :=
  hkp_pauli_witness_million biasedBoolPMF (fun _ => boolIndicator) (fun _ => 1 / 4)
    (fun _ => test_biasedBoolPMF_expect)
    (fun _ => by rw [test_biasedBoolPMF_var]; norm_num)

private theorem test_witness_params_exact :
    shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) = 32400 ∧
      shadowMedianRounds (10 ^ 6) (1 / 100) = 157 ∧
      2 * shadowMedianRounds (10 ^ 6) (1 / 100) * shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) =
        10173600 :=
  hkp_pauli_witness_params

/-! ### 5. End-to-end quantum simultaneous sample-complexity instantiations (`n = 100` & `n = 2`) -/

private noncomputable def stateZero100 : Matrix (Fin 100 → Bool) (Fin 100 → Bool) ℂ :=
  pureState (ket (fun _ : Fin 100 => false))

private theorem isDensityMatrix_stateZero100 : IsDensityMatrix stateZero100 :=
  isDensityMatrix_pureState (norm_ket (fun _ : Fin 100 => false))

private def threeLocalZ100 (m : Fin (10 ^ 6)) : Fin 100 → Option PauliBasis :=
  fun i =>
    if i.val = m.val % 100 ∨ i.val = (m.val / 100) % 100 ∨ i.val = (m.val / 10000) % 100 then
      some .Z
    else
      none

private theorem pauliWeight_threeLocalZ100_le (m : Fin (10 ^ 6)) :
    pauliWeight (threeLocalZ100 m) ≤ 3 := by
  let a : Fin 100 := ⟨m.val % 100, Nat.mod_lt _ (by decide)⟩
  let b : Fin 100 := ⟨(m.val / 100) % 100, Nat.mod_lt _ (by decide)⟩
  let c : Fin 100 := ⟨(m.val / 10000) % 100, Nat.mod_lt _ (by decide)⟩
  have hsub : pauliSupport (threeLocalZ100 m) ⊆ {a, b, c} := by
    intro i hi
    rw [mem_pauliSupport] at hi
    unfold threeLocalZ100 at hi
    by_cases hcond :
        i.val = m.val % 100 ∨ i.val = (m.val / 100) % 100 ∨ i.val = (m.val / 10000) % 100
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcond with h1 | h2 | h3
      · left; exact Fin.ext h1
      · right; left; exact Fin.ext h2
      · right; right; exact Fin.ext h3
    · rw [ite_eq_right hcond] at hi
      cases hi
  rw [pauliWeight_def]
  calc
    (pauliSupport (threeLocalZ100 m)).card ≤ ({a, b, c} : Finset (Fin 100)).card :=
      Finset.card_le_card hsub
    _ ≤ ({b, c} : Finset (Fin 100)).card + 1 := Finset.card_insert_le a {b, c}
    _ ≤ ({c} : Finset (Fin 100)).card + 1 + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
    _ = 3 := by rw [Finset.card_singleton]

private theorem test_hkp_million_pauli_100qubit :
    let p := shadowPMF stateZero100 isDensityMatrix_stateZero100
    ((medianOfMeansPMF p 157 32400).toOuterMeasure
      {ω | ∃ m : Fin (10 ^ 6),
        (1 / 20 : ℝ) <
          |medianOfMeans (pauliShadowEstimator (threeLocalZ100 m)) ω -
            (pauliWordMatrix (threeLocalZ100 m) * stateZero100).trace.re|}).toReal ≤
      1 / 100 :=
  pauliShadow_sampleComplexity_million_witness stateZero100 isDensityMatrix_stateZero100
    threeLocalZ100 pauliWeight_threeLocalZ100_le

private def bellSixWords : Fin 6 → (Fin 2 → Option PauliBasis) :=
  ![wII, wZI, wZZ, wXX, wYY, wXZ]

private theorem pauliWeight_bellSixWords_le (m : Fin 6) :
    pauliWeight (bellSixWords m) ≤ 2 := by
  rw [pauliWeight_def]
  calc
    (pauliSupport (bellSixWords m)).card ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
    _ = 2 := Fintype.card_fin 2

private theorem test_hkp_bell_six_words :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF (shadowPMF bellDensity2 isDensityMatrix_bellDensity2) r K).toOuterMeasure
        {ω | ∃ m : Fin 6,
          (1 / 10 : ℝ) <
            |medianOfMeans (pauliShadowEstimator (bellSixWords m)) ω -
              (pauliWordMatrix (bellSixWords m) * bellDensity2).trace.re|}).toReal ≤
        (1 / 20 : ℝ) ∧
      (2 * r * K : ℝ) ≤
        84 * (3 : ℝ) ^ 2 * Real.log ((6 : ℝ) / (1 / 20 : ℝ)) / (1 / 10 : ℝ) ^ 2 := by
  simpa only [Nat.cast_ofNat] using pauliShadow_sampleComplexity bellDensity2
    isDensityMatrix_bellDensity2 (k := 2) bellSixWords pauliWeight_bellSixWords_le
    (ε := 1 / 10) (δ := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem test_hkp_kLocal_obsSharp2 :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF (shadowPMF ket00Density isDensityMatrix_ket00Density) r K).toOuterMeasure
        {ω | ∃ _m : Fin 1,
          (1 / 2 : ℝ) <
            |medianOfMeans (shadowEstimator obsSharp2) ω -
              (obsSharp2 * ket00Density).trace.re|}).toReal ≤
        (1 / 10 : ℝ) ∧
      (2 * r * K : ℝ) ≤
        84 * ((4 : ℝ) ^ 2 * (6 : ℝ) ^ 2) * Real.log ((1 : ℝ) / (1 / 10 : ℝ)) /
          (1 / 2 : ℝ) ^ 2 := by
  simpa only [Nat.cast_one] using localShadow_sampleComplexity ket00Density
    isDensityMatrix_ket00Density (k := 2) (fun _ : Fin 1 => obsSharp2)
    (fun _ => isHermitian_obsSharp2) (fun _ => isKLocal_obsSharp2) (B := 6) (ε := 1 / 2)
    (δ := 1 / 10) (fun _ => opNorm_obsSharp2_le) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Cslib.Quantum.ClassicalShadowsTest
