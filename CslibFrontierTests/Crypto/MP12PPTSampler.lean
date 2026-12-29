/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.PPTSampler

/-!
# Concrete Witnesses and Boundary Tests for Certified PPT MP12 Trapdoor Sampling

Exercises the certified uniform strict-PPT Micciancio-Peikert trapdoor stack across prime moduli
(`q = 5`) and power-of-two moduli (`q = 4 = 2 ^ 2`):

1. **Prime-modulus `pptTrapGen` and `pptSamplePre` boundary checks and `< 1` witness
   (`q = 5, w = 3`):**
   verifies `mem_support_pptTrapGen` at `trapdoorBound = 0` (forcing `R = 0`), degenerate
   `R = 0` / `u = 0` unconditional Euclidean norm bounds, and a concrete prime-modulus `< 1`
   statistical-closeness witness (`primeMod_pptSamplePre_closeTo_nontrivial`) combining
   `invertSyndromeMod`, `mpToModMatrix_mulVec_invertSyndromeMod`,
   `mem_support_pptSamplePre_syndrome`, `closeTo_pptSamplePre_modCosetGaussian_of_double_gap`,
   and `mp12SamplePreError < 1`.
2. **Certified `IsPPTOn` program-certificate instantiations:**
   exercises all five uniform strict-PPT certificates (`pptTrapGen`, `pptSamplePre`,
   `pptSamplePerturbation`, `pptSampleGadgetCoset`, `pptSampleDCoords`).
3. **Non-vacuous concrete `MP12TrapdoorPPT.unified_soundness` witness (`q = 4`, `< 1` errors):**
   explicitly constructs `MP12TrapdoorPPT 1 8 2`, discharges `η_{2^(-12)}(ℤ) <= 4` via
   `smoothingParameter_intLatticeReal_halfPow_le`, invokes `unified_soundness`, exhibits
   `(gpvMPToDualRegevMatrix (untaggedMatrix 2 0 0), ⟨0, 0⟩)` in `trapGen.support` via
   `MP12TrapdoorPPT.mem_support_toDualRegev_trapGen_iff`, and proves both `lhlBound 1 8 2 < 1`
   and `mp12SamplePreError < 1`.
4. **Asymptotic negligibility instantiation (`negligible_mp12SamplePreError`):**
   instantiates `negligible_mp12SamplePreError` on an explicit polynomial parameter family.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.MP12PPTSampler

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.Crypto Cslib.Crypto.LWE.Trapdoor
open Cslib.Crypto.DualRegev InnerProductSpace Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix

private theorem smoothingParameter_intLatticeReal_le_four :
    ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 12) ≤ 4 :=
  (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 12).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-! ### 1. Prime-modulus `pptTrapGen` / `pptSamplePre` boundaries and `< 1` witness (`q = 5`) -/

example {out : MPTrapGenOutput}
    (hout : out ∈ (ProbComp.eval (pptTrapGen
      ⟨1, 2, 3, 5, 4, 0, encodeModMatrix (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5))⟩)).support) :
    decodeTrapdoorMatrix (mbar := 2) (n := 1) (w := 3) out.trapdoor = 0 ∧
      IsHTagTrapdoorMod 5 3
        (taggedMatrixMod 5 3 (decodeModMatrix (r := 1) (c := 2) 5 out.baseMatrix)
          (decodeTrapdoorMatrix (mbar := 2) (n := 1) (w := 3) out.trapdoor) 1)
        (decodeTrapdoorMatrix (mbar := 2) (n := 1) (w := 3) out.trapdoor) 1 := by
  have h := mem_support_pptTrapGen (by omega : 1 ≤ 5)
    (isUnit_one : IsUnit (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5))) 4 0 hout
  refine ⟨?_, h.2.2⟩
  ext j p
  have h0 := h.1 j p
  simp only [_root_.Matrix.zero_apply]
  omega

/-- Degenerate zero-trapdoor (`R = 0`) and zero-syndrome (`u = 0`) boundary norm check at `q = 5`.
-/
example (Abar : _root_.Matrix (Fin 1) (Fin 2) (ZMod 5)) {x : List ℤ}
    (hx : x ∈ (ProbComp.eval (pptSamplePre
      ⟨5, 3,
        encodeModMatrix (mpToModMatrix
          (taggedMatrixMod 5 3 Abar (0 : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ) 1)),
        RowTable.ofMatrix (flattenTrapdoor (0 : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ)),
        encodeModMatrix (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5)),
        List.ofFn fun i : Fin 1 => ((0 : Fin 1 → ZMod 5) i).val,
        100, 25, 2, 12, 200⟩)).support) :
    ‖gpvIntToEuclid fun i : Fin 5 => x.getD i.val 0‖ ≤
      10 * Real.sqrt 5 * (2 + 3 / Real.sqrt 75) +
        Real.sqrt 3 * (2 * 5 + 3 * Real.sqrt 5) := by
  have hgap : ((25 : ℚ) : ℝ) *
      (1 + trapdoorSpectralNorm (0 : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ) ^ 2) <
      ((100 : ℚ) : ℝ) := by
    rw [trapdoorSpectralNorm_zero]
    norm_num
  have h := mem_support_pptSamplePre_norm_le (by omega : 1 ≤ 5) (by norm_num : 5 ≤ 2 ^ 3)
    (taggedMatrixMod 5 3 Abar 0 1) 0 1 0
    (s := 10) (sG := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgap 2 12 200 hx
  simpa [trapdoorSpectralNorm_zero, show (100 : ℝ) - 25 = 75 by norm_num] using h

/-- Concrete prime-modulus (`q = 5, w = 3`) non-vacuity witness exercising `invertSyndromeMod`,
exact support preimages, and `closeTo_pptSamplePre_modCosetGaussian_of_double_gap` with
`mp12SamplePreError < 1`. -/
theorem primeMod_pptSamplePre_closeTo_nontrivial
    (Abar : _root_.Matrix (Fin 1) (Fin 2) (ZMod 5))
    (R : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ 1) (u : Fin 1 → ZMod 5) :
    let A := taggedMatrixMod 5 3 Abar R 1
    let inp : MPSamplePreInput :=
      ⟨5, 3, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
        encodeModMatrix (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5)),
        List.ofFn fun i => (u i).val, 1600, 100, 4, 16, 2688⟩
    let t := invertSyndromeMod 5 (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5)) R u
    (∀ x ∈ (ProbComp.eval (pptSamplePre inp)).support,
      x.length = 5 ∧ mpToModMatrix A *ᵥ (Int.cast ∘ fun i : Fin 5 => x.getD i.val 0) = u) ∧
    CloseTo ((ProbComp.eval (pptSamplePre inp)).map fun l i => l.getD i.val 0)
      (modCosetGaussian (mpToModMatrix A) 40 (by norm_num) t)
      (Real.toNNReal (mp12SamplePreError 1 2 3 4 16 2688
        ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12)) : ℝ≥0) ∧
    mp12SamplePreError 1 2 3 4 16 2688
      ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) < 1 := by
  intro A inp t
  have hTrap : IsHTagTrapdoorMod 5 3 A R 1 :=
    isHTagTrapdoorMod_taggedMatrixMod 5 3 Abar R isUnit_one
  have ht_syn : mpToModMatrix A *ᵥ (Int.cast ∘ t) = u :=
    mpToModMatrix_mulVec_invertSyndromeMod (by omega) (by norm_num) hTrap (mul_one _) u
  have hRsq : trapdoorSpectralNorm R ^ 2 ≤ 6 := by
    have h := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
    norm_num [Fintype.card_fin, Fintype.card_prod] at h
    exact h
  have hsqrt5 : Real.sqrt 5 ≤ 5 / 2 := Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)
  have hclose := closeTo_pptSamplePre_modCosetGaussian_of_double_gap
    (by omega : 1 ≤ 5) (by norm_num : 5 ≤ 2 ^ 3) hTrap (mul_one _)
    (sSq := 1600) (sGSq := 100) (s := 40) (sG := 10)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) 4 16 2688 (by norm_num)
    (ε := (1 / 2 : ℝ) ^ 12) (by positivity) (by norm_num) (by norm_num)
    (by linarith)
    ((mul_le_mul hsqrt5 smoothingParameter_intLatticeReal_le_four
      (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans (by norm_num))
    ht_syn
  have herr : mp12SamplePreError 1 2 3 4 16 2688
      ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) < 1 := by
    have hlin := mp12SamplePreError_le_linear (n := 1) (mbar := 2) (w := 3)
      (tail := 4) (prec := 16) (maxTrials := 2688) (κ := 12)
      (by norm_num) (by omega) (by norm_num) (by norm_num)
    linarith [show (((2 + 1 * 3 + 1) * (16 * 4 + 74) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 12 < 1 by norm_num]
  exact ⟨fun x hx => mem_support_pptSamplePre_syndrome (by omega) (by norm_num) hTrap (mul_one _)
    u 1600 100 4 16 2688 hx, hclose, herr⟩

/-! ### 2. Certified `IsPPTOn` program-certificate instantiations -/

example :
    IsPPTOn MPTrapGenInput.enc MPTrapGenOutput.enc pptTrapGen ∧
      IsPPTOn MPSamplePreInput.enc encIntList pptSamplePre ∧
      IsPPTOn PerturbationInput.enc encIntList pptSamplePerturbation ∧
      IsPPTOn GadgetCosetInput.enc encIntList pptSampleGadgetCoset ∧
      IsPPTOn SampleDCoordsInput.enc encIntList pptSampleDCoords :=
  ⟨isPPTOn_pptTrapGen, isPPTOn_pptSamplePre, isPPTOn_pptSamplePerturbation,
    isPPTOn_pptSampleGadgetCoset, isPPTOn_pptSampleDCoords⟩

/-! ### 3. Non-vacuous concrete `MP12TrapdoorPPT.unified_soundness` witness (`< 1` errors) -/

/-- Concrete certified PPT parameter bundle at `n = 1, mbar = 8, w = 2, q = 4`, where
`lhlBound 1 8 2 = 1 / 8 < 1` and `mp12SamplePreError < 1`. -/
def concreteMP12PPT : MP12TrapdoorPPT 1 8 2 where
  trapdoorBound := 1
  uniformPrec := 0
  sSq := 3600
  sSq_pos := by norm_num
  sGSq := 100
  sGSq_pos := by norm_num
  tail := 4
  prec := 16
  maxTrials := 2688
  bound := 1200

/-- Non-vacuity witness: all hypotheses of `MP12TrapdoorPPT.unified_soundness` hold simultaneously
on `concreteMP12PPT`, `(gpvMPToDualRegevMatrix (untaggedMatrix 2 0 0), ⟨0, 0⟩)` lies in
`trapGen.support`, `lhlBound 1 8 2 < 1`, and `mp12SamplePreError < 1`. -/
theorem concreteMP12PPT_unified_soundness_nontrivial :
    CloseTo ((ProbComp.eval concreteMP12PPT.toDualRegev.trapGen).map Prod.fst)
        (PMF.uniformOfFintype (_root_.Matrix (Fin (8 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))))
        (lhlBound 1 8 2) ∧
      (lhlBound 1 8 2 : ℝ) < 1 ∧
      concreteMP12PPT.toDualRegev.SamplesShortPreimages 1200 ∧
      (gpvMPToDualRegevMatrix (untaggedMatrix 2 (0 : _root_.Matrix (Fin 1) (Fin 8) (ZMod (2 ^ 2)))
          (0 : _root_.Matrix (Fin 8) (Fin 1 × Fin 2) ℤ)), ⟨0, 0⟩) ∈
        (ProbComp.eval concreteMP12PPT.toDualRegev.trapGen).support ∧
      (∀ {A : _root_.Matrix (Fin (8 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))}
        {Abar : _root_.Matrix (Fin 1) (Fin 8) (ZMod (2 ^ 2))}
        {R : _root_.Matrix (Fin 8) (Fin 1 × Fin 2) ℤ},
        (A, ⟨Abar, R⟩) ∈ (ProbComp.eval concreteMP12PPT.toDualRegev.trapGen).support →
        ∀ u : Fin 1 → ZMod (2 ^ 2),
          let t := gpvMPInvertSyndrome (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
          CloseTo (ProbComp.eval (concreteMP12PPT.toDualRegev.samplePre ⟨Abar, R⟩ u))
            (gpvCosetGaussian A concreteMP12PPT.width concreteMP12PPT.width_pos t)
            (Real.toNNReal (mp12SamplePreError 1 8 2 4 16 2688
              ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12)) : ℝ≥0)) ∧
      mp12SamplePreError 1 8 2 4 16 2688
        ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) < 1 := by
  have hsG : concreteMP12PPT.gadgetWidth = 10 := by
    simp only [MP12TrapdoorPPT.gadgetWidth, concreteMP12PPT]
    rw [show ((100 : ℚ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : concreteMP12PPT.width = 60 := by
    simp only [MP12TrapdoorPPT.width, concreteMP12PPT]
    rw [show ((3600 : ℚ) : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt5 : Real.sqrt 5 ≤ 5 / 2 := Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)
  have hsqrt10 : Real.sqrt 10 ≤ 16 / 5 := Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)
  have hsqrt17 : Real.sqrt 17 ≤ 17 / 4 := Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)
  have hunif := concreteMP12PPT.unified_soundness (ε := (1 / 2 : ℝ) ^ 12)
    (by decide) (by simp [concreteMP12PPT]; norm_num) (by norm_num [concreteMP12PPT])
    (by positivity) (by norm_num) (by norm_num) (by rw [hsG]; linarith)
    (by
      rw [hsG]
      exact (mul_le_mul hsqrt5 smoothingParameter_intLatticeReal_le_four
        (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans (by norm_num))
    (by
      rw [hs, hsG,
        show Real.sqrt ((8 + 1 * 2 : ℕ) : ℝ) = Real.sqrt 10 by norm_num,
        show Real.sqrt (1 + ((8 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) *
          (concreteMP12PPT.trapdoorBound : ℝ) ^ 2) = Real.sqrt 17 by
            simp only [concreteMP12PPT]; norm_num,
        show Real.sqrt ((1 * 2 : ℕ) : ℝ) = Real.sqrt 2 by norm_num,
        show (concreteMP12PPT.tail : ℝ) = 4 by simp [concreteMP12PPT],
        show (concreteMP12PPT.bound : ℝ) = 1200 by simp [concreteMP12PPT]]
      have hterm1 : 60 * Real.sqrt 10 * (4 + 3 / 10) ≤ 60 * (16 / 5) * (4 + 3 / 10) := by gcongr
      have hterm2 : Real.sqrt 17 * Real.sqrt 2 * (4 * 10 + 3 * Real.sqrt 5) ≤
          (17 / 4) * (3 / 2) * (4 * 10 + 3 * (5 / 2)) := by gcongr
      norm_num at hterm1 hterm2 ⊢
      linarith)
  have hlhl : (lhlBound 1 8 2 : ℝ) < 1 := by
    simp only [lhlBound]
    norm_num
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsupp : (gpvMPToDualRegevMatrix (untaggedMatrix 2
        (0 : _root_.Matrix (Fin 1) (Fin 8) (ZMod (2 ^ 2)))
        (0 : _root_.Matrix (Fin 8) (Fin 1 × Fin 2) ℤ)), ⟨0, 0⟩) ∈
      (ProbComp.eval concreteMP12PPT.toDualRegev.trapGen).support :=
    (concreteMP12PPT.mem_support_toDualRegev_trapGen_iff _ _).mpr
      ⟨fun _ _ => by simp [concreteMP12PPT], rfl⟩
  have herr : mp12SamplePreError 1 8 2 4 16 2688
      ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 12) < 1 := by
    have hlin := mp12SamplePreError_le_linear (n := 1) (mbar := 8) (w := 2)
      (tail := 4) (prec := 16) (maxTrials := 2688) (κ := 12)
      (by norm_num) (by omega) (by norm_num) (by norm_num)
    linarith [show (((8 + 1 * 2 + 1) * (16 * 4 + 74) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 12 < 1 by norm_num]
  exact ⟨hunif.1, hlhl, hunif.2.1, hsupp, hunif.2.2, herr⟩

/-! ### 4. Asymptotic negligibility instantiation -/

example :
    Negligible fun κ =>
      Real.toNNReal
        (mp12SamplePreError (κ + 1) (2 * κ + 1) (κ + 1) (κ + 1) (κ + 10)
          (16 * (2 * (κ + 1) + 6) * κ)
          ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ)) := by
  have h1 : PolynomiallyBounded (fun κ : ℕ => κ + 1) :=
    PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  have h2 : PolynomiallyBounded (fun κ : ℕ => 2 * κ + 1) :=
    ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (PolynomiallyBounded.const 1)
  refine negligible_mp12SamplePreError h1 h2 h1 h1 ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun κ => by nlinarith
  · exact Filter.Eventually.of_forall fun κ => by omega
  · exact Filter.Eventually.of_forall fun _ => le_rfl

end CslibFrontierTests.Crypto.MP12PPTSampler
