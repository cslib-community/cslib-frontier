/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.GPVIBE.MP12Concrete
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for Micciancio–Peikert `SamplePre`

Exercises:
* Asymmetric non-zero matrix (`n = 1`, `mbar = 2`, `w = 2`) witness for `gpvMPToDualRegevMatrix`
  and `gpvMPInvertSyndrome`;
* Non-vacuous `gpvSamplePreIdeal_closeTo_cosetGaussian` (`< 1 / 4`) and closed non-vacuous
  `gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian` witness (`n = 1`, `mbar = 1`, `w = 2`,
  `Abar = 0`, `R = 0`, `u = 0`, `s = 6`, `bound = 15`, `N = 1000000`, `ε = 1 / 16`, discharging
  `hkeys` via `mem_support_gpvMPTrapdoorIdeal_trapGen_iff` and `hη` via `gpvMPFullBasis_vecs`,
  bounding the full three-term error strictly below `7 / 10 < 1`).
-/

set_option linter.privateModule false

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.Crypto.LWE.Trapdoor
open Cslib.Probability
open scoped _root_.Matrix

section

/-- Asymmetric non-zero matrix witness (`n = 1`, `mbar = 2`, `w = 2`): verifies
`gpvMPToDualRegevMatrix` column-to-row orientation (`4 × 1`) and `gpvMPInvertSyndrome`. -/
example :
    let Abar : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)) := Matrix.of ![![1, 3]]
    let R : Matrix (Fin 2) (Fin 1 × Fin 2) ℤ := fun j p =>
      if j.val = 0 ∧ p.2.val = 0 then 1 else if j.val = 1 ∧ p.2.val = 1 then -1 else 0
    let A := gpvMPToDualRegevMatrix (untaggedMatrix 2 Abar R)
    let u : Fin 1 → ZMod (2 ^ 2) := ![3]
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    A 0 0 = 1 ∧ A 1 0 = 3 ∧ DualRegev.castVector 2 t ᵥ* A = u ∧ ∀ i, (t i).natAbs ≤ 2 := by
  intro Abar R A u t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A, gpvMPToDualRegevMatrix, untaggedMatrix, taggedMatrix, Abar]
    decide
  · simp only [A, gpvMPToDualRegevMatrix, untaggedMatrix, taggedMatrix, Abar]
    decide
  · funext j
    fin_cases j
    simp only [A, t, Abar, R, u, DualRegev.castVector, gpvMPToDualRegevMatrix, gpvMPInvertSyndrome,
      untaggedMatrix, taggedMatrix, taggedRightBlock, invertSyndrome, Matrix.vecMul, dotProduct]
    decide
  · intro i
    fin_cases i <;>
      simp only [t, R, u, gpvMPInvertSyndrome, invertSyndrome] <;> decide

/-- Non-vacuous `gpvSamplePreIdeal_closeTo_cosetGaussian` witness with instantiated basis and
smoothing width on `ℤ² ⊂ ℝ²` (`q = 4`, `A = 0`, `ε = 1 / 16`, total distance `< 1 / 4 < 1`). -/
example :
    let A : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := 0
    let vecs : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j => EuclideanSpace.single j (1 : ℝ)
    have hli : LinearIndependent ℝ vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x j) hg
      fin_cases j <;> simpa [vecs] using h
    have hspan : Submodule.span ℤ (Set.range vecs) = gpvKernelLattice A := by
      ext x
      rw [mem_gpvKernelLattice_iff, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun ⟨c, hc⟩ => ⟨c, by simp [A], ?_⟩, fun ⟨v, _, hv⟩ => ⟨v, ?_⟩⟩
      · rw [← hc]
        ext i
        fin_cases i <;> simp [vecs, gpvIntToEuclid, Fin.sum_univ_two]
      · rw [← hv]
        ext i
        fin_cases i <;> simp [vecs, gpvIntToEuclid, Fin.sum_univ_two]
    let T : GPVKernelBasis A := ⟨vecs, hli, hspan⟩
    let s : ℝ := max 1 (ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16))
    have hs : 0 < s := by positivity
    CloseTo (gpvSamplePreIdeal T s hs 0) (gpvCosetGaussian A s hs 0)
      (ENNReal.ofReal (1 / 4)) := by
  intro A vecs hli hspan T s hs
  have hη : ∀ i : Fin 2, ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤
      s / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ := fun i => by
    have hnorm : ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ ≤ 1 := by
      refine (InnerProductSpace.norm_gramSchmidt_le ℝ T.vecs i).trans ?_
      simp [T, vecs]
    have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
      norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i T.linearIndependent)
    calc ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ s := le_max_right _ _
      _ = s / 1 := (div_one s).symm
      _ ≤ s / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
          div_le_div_of_nonneg_left hs.le hpos hnorm
  refine (gpvSamplePreIdeal_closeTo_cosetGaussian T s hs (1 / 16) (by norm_num) (by norm_num) hη
    0).mono (ENNReal.ofReal_le_ofReal ?_)
  norm_num

private theorem eta_sixteenth_le_two :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ 2 := by
  apply ZLattice.smoothingParameter_le_of_dual_mass_le ZLattice.intLatticeReal (by norm_num)
  apply ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal 2 (by norm_num) 1
    (by norm_num) (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
    (1 / 16) (by norm_num)
  rw [Module.finrank_self, pow_one]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp9 : (34 : ℝ) < Real.exp (3 * Real.pi) := by
    have hpi : (9 : ℝ) < 3 * Real.pi := by linarith [Real.pi_gt_three]
    calc (34 : ℝ) < (2.7 : ℝ) ^ 9 := by norm_num
      _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < Real.exp (3 * Real.pi) := Real.exp_lt_exp.mpr hpi
  have hneg : Real.exp (-3 * Real.pi * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4) < 1 / 34 := by
    rw [show (-3 * Real.pi * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4 : ℝ) = -(3 * Real.pi) by ring,
      Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp9
  linarith

private theorem gpvZeroVecs_norm_le_three (j : Fin (1 + 1 * 2)) :
    ‖(gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs j‖ ≤ 3 := by
  let W := gadgetDecompMatrix 2 (-(1 * (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))))
  have hext : extendedGadgetBasis 2 (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) =
      Matrix.fromRows 0 (gadgetBasis 2) := by
    rw [extendedGadgetBasis_eq_fromRows, Matrix.zero_mul]
  let eR : Fin (1 + 1 * 2) ≃ Fin 1 ⊕ (Fin 1 × Fin 2) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let eC : Fin (1 + 1 * 2) ≃ (Fin 1 × Fin 2) ⊕ Fin 1 :=
    (finCongr (add_comm 1 (1 * 2))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))
  have hsq : ‖(gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs j‖ ^ 2 ≤ (9 : ℝ) := by
    rw [gpvMPFullBasis_vecs, Matrix.zero_mul, add_zero, hext, PiLp.norm_sq_eq_of_L2]
    simp only [gpvIntToEuclid, Real.norm_eq_abs, sq_abs]
    change (∑ i : Fin (1 + 1 * 2),
      ((Matrix.fromCols (Matrix.fromRows (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (gadgetBasis 2))
        (Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℤ) W) (eR i) (eC j) : ℤ) : ℝ) ^ 2) ≤ 9
    rw [Fintype.sum_equiv eR _ (fun r =>
      ((Matrix.fromCols (Matrix.fromRows (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (gadgetBasis 2))
        (Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℤ) W) r (eC j) : ℤ) : ℝ) ^ 2)
      (fun _ => rfl), Fintype.sum_sum_type]
    cases hc : eC j with
    | inl p =>
      simp only [Matrix.fromCols_apply_inl, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
      exact (show (∑ q : Fin 1 × Fin 2, ((gadgetBasis 2 q p : ℤ) : ℝ) ^ 2) ≤ 5 from by
        exact_mod_cast sum_sq_gadgetBasis_col_le_five 2 p).trans (by norm_num)
    | inr k =>
      simp only [Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply]
      rw [Fin.sum_univ_one, Fin.eq_zero k]
      have hW_sq : ∑ q : Fin 1 × Fin 2, ((W q 0 : ℤ) : ℝ) ^ 2 ≤ 2 := by
        have hterm (q : Fin 1 × Fin 2) : ((W q 0 : ℤ) : ℝ) ^ 2 ≤ 1 := by
          have habs : |(W q 0 : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            exact_mod_cast natAbs_gadgetDecompMatrix_le_one 2 _ q 0
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) habs
        calc ∑ q : Fin 1 × Fin 2, ((W q 0 : ℤ) : ℝ) ^ 2
            ≤ ∑ _q : Fin 1 × Fin 2, (1 : ℝ) := Finset.sum_le_sum fun q _ => hterm q
          _ = 2 := by norm_num
      linarith [show ((if (0 : Fin 1) = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) ^ 2 = 1 by norm_num]
  nlinarith [norm_nonneg ((gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
    (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs j)]

private theorem gpvZero_hη (i : Fin (1 + 1 * 2)) :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤
      (6 : ℝ) / ‖InnerProductSpace.gramSchmidt ℝ (gpvMPFullBasis
        (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
        (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs i‖ := by
  let T := gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
    (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)
  have hnorm : ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ ≤ 3 :=
    (InnerProductSpace.norm_gramSchmidt_le ℝ T.vecs i).trans (gpvZeroVecs_norm_le_three i)
  have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i T.linearIndependent)
  calc ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ 2 := eta_sixteenth_le_two
    _ = 6 / 3 := by norm_num
    _ ≤ 6 / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
        div_le_div_of_nonneg_left (by norm_num) hpos hnorm

private theorem gpvZero_tail_exp_le :
    let A := gpvMPToDualRegevMatrix (taggedMatrix 2 (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) 1)
    Real.exp (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2) *
      (ZLattice.gaussianMass (gpvKernelLattice A) 12 0 /
        ZLattice.gaussianMass (gpvKernelLattice A) 6 0) ≤ 1 / 1000 := by
  intro A
  let T := gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
    (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)
  have hspan_top : Submodule.span ℝ (Set.range T.vecs) = ⊤ :=
    T.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let b : Module.Basis (Fin (1 + 1 * 2)) ℝ (EuclideanSpace ℝ (Fin (1 + 1 * 2))) :=
    Module.Basis.mk T.linearIndependent hspan_top.ge
  have hZLat : IsZLattice ℝ (gpvKernelLattice A) := by
    refine ⟨?_⟩
    have htop := ZSpan.span_top b
    simpa only [b, Module.Basis.coe_mk, T.span_eq] using htop
  have hmass_ratio :
      ZLattice.gaussianMass (gpvKernelLattice A) 12 0 /
        ZLattice.gaussianMass (gpvKernelLattice A) 6 0 ≤ 8 := by
    have hm := ZLattice.gaussianMass_zero_div_le (gpvKernelLattice A) 6 (by norm_num) 12
      (by norm_num)
    rw [finrank_euclideanSpace_fin] at hm
    norm_num at hm
    exact hm
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp16 : (8000 : ℝ) < Real.exp (16 * Real.pi / 3) := by
    have hpi : (16 : ℝ) < 16 * Real.pi / 3 := by linarith [Real.pi_gt_three]
    calc (8000 : ℝ) < (2.7 : ℝ) ^ 16 := by norm_num
      _ < (Real.exp 1) ^ 16 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 16 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < Real.exp (16 * Real.pi / 3) := Real.exp_lt_exp.mpr hpi
  have hexp_neg :
      Real.exp (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2) <
        1 / 8000 := by
    rw [show (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2 : ℝ) =
        -(16 * Real.pi / 3) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp16
  have hnonneg :
      0 ≤ Real.exp (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2) :=
    (Real.exp_pos _).le
  have hm1 := mul_le_mul_of_nonneg_left hmass_ratio hnonneg
  linarith [mul_le_mul_of_nonneg_right hexp_neg.le (by norm_num : (0 : ℝ) ≤ 8)]

private theorem gpvZero_tail_le :
    let T := gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) 0
    (gpvSamplePreIdeal T 6 (by norm_num) t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ 15}ᶜ ≤
      ENNReal.ofReal (1 / 1000) +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2)) := by
  intro T t
  have ht0 : t = 0 := by
    funext i
    dsimp only [t]
    rw [gpvMPInvertSyndrome, invertSyndrome, liftPreimage]
    cases finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm) i <;>
      simp [gadgetDecomp, Homomorphic.GSW.bitDecomp]
  have hzero : gpvIntToEuclid (0 : Fin (1 + 1 * 2) → ℤ) = 0 := by
    ext i
    simp [gpvIntToEuclid]
  have hsub : {e : Fin (1 + 1 * 2) → ℤ | ∀ i, (e i).natAbs ≤ 15}ᶜ ⊆
      {e : Fin (1 + 1 * 2) → ℤ | (16 : ℝ) ≤ ‖gpvIntToEuclid e‖} := by
    intro e he
    change ¬ ∀ i, (e i).natAbs ≤ 15 at he
    push Not at he
    obtain ⟨i, hi⟩ := he
    have h1 : (16 : ℝ) ≤ |(e i : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (by omega : 16 ≤ (e i).natAbs)
    have h2 : |(e i : ℝ)| ≤ ‖gpvIntToEuclid e‖ := by
      simpa only [gpvIntToEuclid, Real.norm_eq_abs] using PiLp.norm_apply_le (gpvIntToEuclid e) i
    exact h1.trans h2
  rw [ht0]
  refine ((gpvSamplePreIdeal T 6 (by norm_num) 0).toOuterMeasure.mono hsub).trans ?_
  refine (gpvSamplePreIdeal_tail_le T 6 (by norm_num) 12 (by norm_num) (1 / 16)
    (by norm_num) (by norm_num) gpvZero_hη 0 16 (by norm_num)).trans ?_
  rw [hzero, neg_zero]
  exact add_le_add (ENNReal.ofReal_le_ofReal gpvZero_tail_exp_le) le_rfl

/-- Closed non-vacuous closeness witness for `(gpvMPTrapdoorIdeal ...).samplePre` against
`gpvCosetGaussian` (`n = 1`, `mbar = 1`, `w = 2`, `Abar = 0`, `R = 0`, `u = 0`, `s = 6`,
`bound = 15`, `N = 1000000`, `ε = 1 / 16`): discharges `hkeys` via
`mem_support_gpvMPTrapdoorIdeal_trapGen_iff`, discharges `hη` via `gpvMPFullBasis_vecs`, and
bounds the entire three-term error strictly below `7 / 10 < 1`. -/
example :
    let Abar : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) := 0
    let R : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ := 0
    let A := gpvMPToDualRegevMatrix (untaggedMatrix 2 Abar R)
    let u : Fin 1 → ZMod (2 ^ 2) := 0
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    let T := gpvMPFullBasis Abar R (mul_one _)
    let err :=
      ENNReal.ofReal (((2 * 15 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (1000000 : ℝ)) +
        (gpvSamplePreIdeal T 6 (by norm_num) t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ 15}ᶜ +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2))
    CloseTo (ProbComp.eval ((gpvMPTrapdoorIdeal 1 1 2 1 15 1000000 (by decide) 6
        (by norm_num)).samplePre ⟨Abar, R⟩ u))
      (gpvCosetGaussian A 6 (by norm_num) t) err ∧
      err ≤ ENNReal.ofReal (7 / 10) ∧ (7 / 10 : ℝ) < 1 := by
  intro Abar R A u t T err
  have hkeys : (A, ⟨Abar, R⟩) ∈ (ProbComp.eval
      (gpvMPTrapdoorIdeal 1 1 2 1 15 1000000 (by decide) 6 (by norm_num)).trapGen).support :=
    (mem_support_gpvMPTrapdoorIdeal_trapGen_iff 1 1 2 1 15 1000000 (by decide) 6 (by norm_num) A
      ⟨Abar, R⟩).mpr ⟨fun _ _ => by simp [R], rfl⟩
  have hclose := gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian 1 1 2 1 15 1000000 (by decide)
    6 (by norm_num) (by decide) hkeys u (1 / 16) (by norm_num) (by norm_num) gpvZero_hη
  refine ⟨hclose, ?_, by norm_num⟩
  have herr : err ≤
      ENNReal.ofReal (((2 * 15 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (1000000 : ℝ)) +
        (ENNReal.ofReal (1 / 1000) +
          ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2))) +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2)) :=
    add_le_add (add_le_add le_rfl gpvZero_tail_le) le_rfl
  refine herr.trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end

section MP12ConcreteTests

open Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature DualRegev InnerProductSpace
open Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

example : gpvMPBasisNormSqBound 1 1 2 1 = 14 := by
  norm_num [gpvMPBasisNormSqBound]

example :
    let Abar : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) := 0
    let R : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ := 0
    let s : ℝ := Real.sqrt 14 * 2
    (∀ k, ‖(gpvMPFullBasis Abar R (mul_one _)).vecs k‖ ^ 2 ≤ 14) ∧
      (∀ k, ‖(gpvMPFullBasis Abar R (mul_one _)).vecs k‖ ≤ Real.sqrt 14) ∧
      (∀ k, ‖gramSchmidt ℝ (gpvMPFullBasis Abar R (mul_one _)).vecs k‖ ≤ Real.sqrt 14) ∧
      (∀ k, ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 2) ≤
        s / ‖gramSchmidt ℝ (gpvMPFullBasis Abar R (mul_one _)).vecs k‖) := by
  intro Abar R s
  have hR : ∀ j p, (R j p).natAbs ≤ 1 := fun _ _ => by simp [R]
  have hsq14 : gpvMPBasisNormSqBound 1 1 2 1 = 14 := by norm_num [gpvMPBasisNormSqBound]
  have hsη : Real.sqrt (gpvMPBasisNormSqBound 1 1 2 1) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 2) ≤ s := by
    rw [hsq14]
    exact mul_le_mul_of_nonneg_left ((smoothingParameter_intLatticeReal_halfPow_le 2).trans_eq (by
      rw [show ((2 : ℕ) : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
      (Real.sqrt_nonneg _)
  refine ⟨fun k => hsq14 ▸ norm_sq_gpvMPFullBasis_vecs_le Abar R hR (mul_one _) k,
    fun k => hsq14 ▸ norm_gpvMPFullBasis_vecs_le Abar R hR (mul_one _) k,
    fun k => hsq14 ▸ norm_gramSchmidt_gpvMPFullBasis_le Abar R hR (mul_one _) k,
    fun k => gpvMP_smoothingParameter_div_le Abar R hR (mul_one _) hsη k⟩

example :
    gpvIntGaussian 3 6 (by norm_num) 0 = ENNReal.ofReal 1 /
        ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal 6 0 ^ 3) ∧
      gpvCondPre (gpvIntGaussian 3 6 (by norm_num))
        (0 : Matrix (Fin 3) (Fin 1) (ZMod (2 ^ 2))) 0 =
        gpvCosetGaussian (0 : Matrix (Fin 3) (Fin 1) (ZMod (2 ^ 2))) 6 (by norm_num) 0 := by
  have hz : gpvIntToEuclid (0 : Fin 3 → ℤ) = 0 := PiLp.ext fun _ => by simp [gpvIntToEuclid]
  refine ⟨?_, gpvCondPre_gpvIntGaussian_eq_cosetGaussian _ 6 (by norm_num)
    (funext fun j => by simp [DualRegev.castVector, Matrix.vecMul, dotProduct])⟩
  rw [gpvIntGaussian_apply, hz]
  simp [ProbabilityTheory.gaussianWeight]

example :
    let hN : 0 < 1000000 := by norm_num
    let T := gpvMPTrapdoorIdeal 1 1 2 1 15 1000000 hN 8 (by norm_num)
    (gpvIBE T 0 (fun _ : Unit => 0)).Correct ∧
      CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
        (PMF.uniformOfFintype (Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))))
        (lhlBound 1 1 2) ∧
      (∀ keys ∈ (ProbComp.eval T.trapGen).support,
        ∀ u ∈ (gpvSyndromeDist (gpvIntGaussian (1 + 1 * 2) 8 (by norm_num)) keys.1).support,
          CloseTo (ProbComp.eval (T.samplePre keys.2 u))
            (gpvCondPre (gpvIntGaussian (1 + 1 * 2) 8 (by norm_num)) keys.1 u)
            (gpvMPPreimageError 1 1 2 15 1000000 8 (1 / 16))) ∧
      CloseTo
        ((PMF.uniformOfFintype (Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2)))).bind
          fun A => (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2))).map (A, ·))
        ((PMF.uniformOfFintype (Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2)))).bind
          fun A => (gpvSyndromeDist (gpvIntGaussian (1 + 1 * 2) 8 (by norm_num)) A).map
            (A, ·))
        (gpvMPSyndromeError 1 1 2 (1 / 16)) := by
  intro hN T
  have hsη : Real.sqrt (gpvMPBasisNormSqBound 1 1 2 1) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 8 := by
    have h4 : Real.sqrt (gpvMPBasisNormSqBound 1 1 2 1) ≤ 4 := by
      rw [show gpvMPBasisNormSqBound 1 1 2 1 = 14 by norm_num [gpvMPBasisNormSqBound]]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul h4 smoothingParameter_intLatticeReal_sixteenth_le_two
      (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans (by norm_num)
  have hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 8 :=
    (mul_le_mul_of_nonneg_left smoothingParameter_intLatticeReal_sixteenth_le_two
      (by norm_num)).trans (by norm_num)
  refine ⟨gpvMPTrapdoorIdeal_correct hN 8 (by norm_num) Unit _ (by norm_num)
      (by norm_num) (by norm_num),
    gpvMPTrapdoorIdeal_hkey hN 8 (by norm_num) (by norm_num),
    gpvMPTrapdoorIdeal_hpre hN 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsη,
    gpvIntGaussian_hsyn (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num) hη2⟩

example {q₁ q₂ : ℕ} (adv : GPVIBEAdversary 1 (1 + 1 * 2) 2 Unit) (hq : adv.QueryBounded q₁ q₂) :
    let hN : 0 < 1000000 := by norm_num
    let T := gpvMPTrapdoorIdeal 1 1 2 1 15 1000000 hN 8 (by norm_num)
    Game.advantage (gpvIBEGame T 0 adv false) (gpvIBEGame T 0 adv true) ≤
      gpvIBEConcreteError q₁ q₂ (lhlBound 1 1 2)
        (gpvMPPreimageError 1 1 2 15 1000000 8 (1 / 16)) (gpvMPSyndromeError 1 1 2 (1 / 16))
        (gpvIBELWEProb 0 q₁ (gpvIntGaussian (1 + 1 * 2) 8 (by norm_num)) adv) := by
  intro hN T
  have hsη : Real.sqrt (gpvMPBasisNormSqBound 1 1 2 1) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 8 := by
    have h4 : Real.sqrt (gpvMPBasisNormSqBound 1 1 2 1) ≤ 4 := by
      rw [show gpvMPBasisNormSqBound 1 1 2 1 = 14 by norm_num [gpvMPBasisNormSqBound]]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul h4 smoothingParameter_intLatticeReal_sixteenth_le_two
      (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans (by norm_num)
  have hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 8 :=
    (mul_le_mul_of_nonneg_left smoothingParameter_intLatticeReal_sixteenth_le_two
      (by norm_num)).trans (by norm_num)
  exact gpvMPTrapdoorIdeal_advantage_le_concreteError hN (by norm_num) 8 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsη hη2 adv hq

example :
    let inp : SampleZInput := { sSq := 64, center := 0, tail := 8, prec := 8, maxTrials := 128 }
    CloseTo (gpvIntGaussian 3 (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by norm_num)))
      ((ProbComp.eval (gpvSampleZVec 3 inp)).map (gpvVecOfList 3))
      ((3 : ℝ≥0) * gpvSampleZCoordError inp (1 / 16)) := by
  intro inp
  have hsq : Real.sqrt (inp.sSq : ℝ) = 8 := by
    rw [show (inp.sSq : ℝ) = 8 ^ 2 by norm_num [inp], Real.sqrt_sq (by norm_num)]
  have hs1 : (1 : ℝ) ≤ Real.sqrt (inp.sSq : ℝ) := hsq ▸ by norm_num
  have hη : ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤
      Real.sqrt (inp.sSq : ℝ) :=
    hsq ▸ smoothingParameter_intLatticeReal_sixteenth_le_two.trans (by norm_num)
  exact gpvIntGaussian_closeTo_gpvSampleZVec 3 inp rfl (by norm_num [inp]) hs1 (by norm_num [inp])
    (by norm_num) (by norm_num) hη (by norm_num [inp])

example :
    IsPPTOn encUnary (Cslib.Encoding.encList encIntBin)
      (fun κ => gpvSampleZVec (3 * κ + 5)
        { sSq := 64, center := 0, tail := 8, prec := 8, maxTrials := 128 }) :=
  isPPTOn_gpvSampleZVec (by fun_prop) (ComputableInPolyTime.const _)

example :
    Negligible fun κ => gpvMPSyndromeError 1 (3 * κ + 2) 2 (1 / 16) :=
  negligible_gpvMPSyndromeError (Filter.Eventually.of_forall fun _ => ⟨by omega, by omega⟩)

example :
    let n : ℕ → ℕ := fun _ => 1
    let mbar : ℕ → ℕ := fun κ => 3 * κ + 2
    let w : ℕ → ℕ := fun _ => 2
    let bound : ℕ → ℕ := fun κ => 8 * (κ + 3)
    let N : ℕ → ℕ := fun κ => 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ)
    let inp : ℕ → SampleZInput := fun κ =>
      { sSq := 64, center := 0, tail := κ + 1, prec := 2 * κ + 8,
        maxTrials := 16 * (2 * (κ + 1) + 6) * κ }
    Negligible (fun κ => gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ)
      (Real.sqrt ((64 : ℚ) : ℝ)) ((1 / 2 : ℝ) ^ (κ + 1))) ∧
      Negligible (fun κ =>
        (↑(mbar κ + n κ * w κ) : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1))) := by
  intro n mbar w bound N inp
  have hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ :=
    ⟨2, (Filter.eventually_ge_atTop 6).mono fun κ hκ => by
      dsimp only [mbar, n, w]
      nlinarith⟩
  have htail_pre : ∀ᶠ κ in atTop,
      ((mbar κ + n κ * w κ + (κ + 1) : ℕ) : ℝ) * (64 : ℚ) ≤ ((bound κ : ℝ) + 1) ^ 2 :=
    Filter.Eventually.of_forall fun κ => by
      dsimp only [mbar, n, w, bound]
      push_cast
      nlinarith
  have hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec :=
    Filter.Eventually.of_forall fun κ => by
      dsimp only [inp]
      have hk : κ < 2 ^ κ := Nat.lt_two_pow_self
      have hle : 8 * (κ + 1) + 24 ≤ 256 * 2 ^ κ := by omega
      exact (Nat.mul_le_mul_left _ hle).trans_eq (by
        rw [show 2 * κ + 8 = κ + (8 + κ) by omega, pow_add, pow_add]
        norm_num)
  refine ⟨negligible_gpvMPPreimageError
      (fun κ => mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
      (fun _ => by norm_num) hm_poly (Filter.Eventually.of_forall fun _ => le_rfl) htail_pre,
    negligible_gpvSampleZCoordError hm_poly (Filter.Eventually.of_forall fun _ => le_rfl) hz_prec
      (Filter.Eventually.of_forall fun _ => le_rfl)⟩

example {η q₁ q₂ : ℕ → ℕ}
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (adv : GPVWordAdversaryFamily) (hadv : adv.IsPPT)
    (hqb : ∀ κ, (GPVWordAdversary.toTyped 1 (3 * (κ + 1) + 2) 2
      (gpvEncodePre (3 * (κ + 1) + 2)) (gpvEncodeSyndrome 1 2)
      (adv.atParam κ)).QueryBounded (q₁ κ) (q₂ κ))
    {εLWE : ℕ → ControlTime.ControlProfile → NNReal}
    (hLWE : Game.IndistinguishableWithin (fun DLWE κ => LWE.realGame
        (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (PMF.pi fun _ => LWE.noiseLaw 2 (η κ)) (DLWE κ))
      (fun DLWE κ => LWE.randomGame (DLWE κ))
      (LWE.WithinLWEControl (fun _ => 1) (fun κ => 3 * (κ + 1) + 2 + 1) (fun _ => 2)) εLWE) :
    let bound : ℕ → ℕ := fun κ => 16 * (κ + 3) ^ 2
    let N : ℕ → ℕ := fun κ => 2 ^ κ * (2 * bound κ + 1) ^ (3 * (κ + 1) + 2)
    let inp : ℕ → SampleZInput := fun κ =>
      { sSq := ((27 * (κ + 3) ^ 2 : ℕ) : ℚ), center := 0, tail := κ + 1, prec := 2 * κ + 8,
        maxTrials := 16 * (2 * (κ + 1) + 6) * κ }
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧ ∀ κ,
      Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal 1 (3 * (κ + 1)) 2 1 (bound κ) (N κ)
            (mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by
              dsimp only [inp]
              exact_mod_cast (by positivity : 0 < 27 * (κ + 3) ^ 2)))) (η κ)
          (GPVWordAdversary.toTyped 1 (3 * (κ + 1) + 2) 2
            (gpvEncodePre (3 * (κ + 1) + 2)) (gpvEncodeSyndrome 1 2)
            (adv.atParam κ)) false)
        (gpvIBEGame (gpvMPTrapdoorIdeal 1 (3 * (κ + 1)) 2 1 (bound κ) (N κ)
            (mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by
              dsimp only [inp]
              exact_mod_cast (by positivity : 0 < 27 * (κ + 3) ^ 2)))) (η κ)
          (GPVWordAdversary.toTyped 1 (3 * (κ + 1) + 2) 2
            (gpvEncodePre (3 * (κ + 1) + 2)) (gpvEncodeSyndrome 1 2)
            (adv.atParam κ)) true) ≤
        2 * lhlBound 1 (3 * (κ + 1)) 2 +
          2 * ↑(q₁ κ + q₂ κ) * gpvMPPreimageError 1 (3 * (κ + 1)) 2 (bound κ) (N κ)
            (Real.sqrt ((inp κ).sSq : ℝ)) ((1 / 2 : ℝ) ^ (κ + 1)) +
          2 * ↑(2 * q₁ κ + q₂ κ + 2) * gpvMPSyndromeError 1 (3 * (κ + 1)) 2 (1 / 16) +
          4 * ↑(q₁ κ + 1) * ↑(q₁ κ + q₂ κ) *
            (↑(3 * (κ + 1) + 2) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1))) +
          4 * ↑(q₁ κ + 2) * εLWE κ B := by
  intro bound N inp
  have hsSq_nat : ComputableInPolyTime (fun κ : ℕ => 27 * (κ + 3) ^ 2) encUnary encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) 27).prod
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  have hinp : ComputableInPolyTime inp encUnary SampleZInput.enc :=
    SampleZInput.enc_mk_polyTime (ComputableInPolyTime.rat_natCast.comp hsSq_nat)
      (ComputableInPolyTime.const 0) (by fun_prop) (by fun_prop) (by fun_prop)
  have hwidth : ∀ κ, Real.sqrt (gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1) *
      Real.sqrt ((κ : ℝ) + 3) ≤ Real.sqrt ((inp κ).sSq : ℝ) := fun κ => by
    have hb : gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1 ≤ 27 * ((κ : ℝ) + 3) := by
      simp only [gpvMPBasisNormSqBound]
      norm_num
      constructor
      · linarith only
      · linarith only
    have hb_nn : 0 ≤ gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1 := by
      simp only [gpvMPBasisNormSqBound]
      exact le_max_of_le_left (by positivity)
    rw [← Real.sqrt_mul hb_nn]
    refine Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_)
    dsimp only [inp]
    push_cast
    exact le_of_eq (by ring)
  exact gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin
    (fun κ => mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
    (ComputableInPolyTime.const 1) (by fun_prop) (ComputableInPolyTime.const 2) hq₁ hinp
    (fun _ => by norm_num) (fun _ => le_rfl)
    (fun κ => max_le
      (by
        dsimp only [bound]
        rw [sq]
        nlinarith)
      (by
        dsimp only [bound]
        rw [sq]
        nlinarith)) (fun _ => rfl)
    (fun κ => by
      dsimp only [inp]
      exact_mod_cast (by positivity : 0 < 27 * (κ + 3) ^ 2))
    (fun κ => Real.one_le_sqrt.mpr (by
      dsimp only [inp]
      exact_mod_cast (by
        rw [sq]
        nlinarith : 1 ≤ 27 * (κ + 3) ^ 2)))
    (fun _ => by
      dsimp only [inp]
      omega)
    (fun κ => by
      dsimp only [inp]
      have hk : κ < 2 ^ κ := Nat.lt_two_pow_self
      calc 8 * (2 * (κ + 1) + 6) ≤ 256 * 2 ^ κ := by omega
        _ ≤ 256 * 4 ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) κ)
        _ = 2 ^ (2 * κ + 8) := by
          rw [show 2 * κ + 8 = 8 + 2 * κ by omega, pow_add, pow_mul]
          norm_num)
    (fun _ => by positivity) (fun κ => pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero κ))
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by positivity) (fun κ => pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    (fun κ =>
      (mul_le_mul_of_nonneg_left ((smoothingParameter_intLatticeReal_halfPow_le (κ + 1)).trans_eq
        (congrArg Real.sqrt (by
          rw [Nat.cast_succ, add_assoc]
          norm_num)))
        (Real.sqrt_nonneg _)).trans (hwidth κ))
    (fun κ => ((mul_le_mul_of_nonneg_left smoothingParameter_intLatticeReal_sixteenth_le_two
      (by norm_num)).trans (by norm_num : (2 : ℝ) * 2 ≤ 4)).trans (by
      dsimp only [inp]
      refine (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt ?_)
      exact_mod_cast (by
        rw [sq, sq]
        nlinarith : 4 ^ 2 ≤ 27 * (κ + 3) ^ 2)))
    (fun κ => (smoothingParameter_intLatticeReal_halfPow_le (κ + 1)).trans (by
      have h1 : 1 ≤ Real.sqrt (gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1) :=
        Real.one_le_sqrt.mpr (le_max_of_le_left (by
          have hnn : 0 ≤ 9 * ((3 * (κ + 1) : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 := by positivity
          linarith only [hnn]))
      rw [show Real.sqrt (((κ + 1 : ℕ) : ℝ) + 2) = Real.sqrt ((κ : ℝ) + 3) from
        congrArg Real.sqrt (by
          rw [Nat.cast_succ, add_assoc]
          norm_num)]
      exact ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq' (one_mul _)).trans
        (hwidth κ)))
    adv hadv hqb hLWE

example {η : ℕ → ℕ}
    (hLWE : DecisionLWE (fun _ => 1) (fun κ => 3 * (κ + 1) + 2 + 1) (fun _ => 2)
      (fun κ => LWE.noiseLaw 2 (η κ))) :
    let bound : ℕ → ℕ := fun κ => 16 * (κ + 3) ^ 2
    let N : ℕ → ℕ := fun κ => 2 ^ κ * (2 * bound κ + 1) ^ (3 * (κ + 1) + 2)
    let inp : ℕ → SampleZInput := fun κ =>
      { sSq := ((27 * (κ + 3) ^ 2 : ℕ) : ℚ), center := 0, tail := κ + 1, prec := 2 * κ + 8,
        maxTrials := 16 * (2 * (κ + 1) + 6) * κ }
    ∀ adv : GPVWordAdversaryFamily, adv.IsPPT → Negligible fun κ =>
      Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal 1 (3 * (κ + 1)) 2 1 (bound κ) (N κ)
            (mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by
              dsimp only [inp]
              exact_mod_cast (by positivity : 0 < 27 * (κ + 3) ^ 2)))) (η κ)
          (GPVWordAdversary.toTyped 1 (3 * (κ + 1) + 2) 2
            (gpvEncodePre (3 * (κ + 1) + 2)) (gpvEncodeSyndrome 1 2)
            (adv.atParam κ)) false)
        (gpvIBEGame (gpvMPTrapdoorIdeal 1 (3 * (κ + 1)) 2 1 (bound κ) (N κ)
            (mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by
              dsimp only [inp]
              exact_mod_cast (by positivity : 0 < 27 * (κ + 3) ^ 2)))) (η κ)
          (GPVWordAdversary.toTyped 1 (3 * (κ + 1) + 2) 2
            (gpvEncodePre (3 * (κ + 1) + 2)) (gpvEncodeSyndrome 1 2)
            (adv.atParam κ)) true) := by
  intro bound N inp
  have hsSq_nat : ComputableInPolyTime (fun κ : ℕ => 27 * (κ + 3) ^ 2) encUnary encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) 27).prod
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  have hinp : ComputableInPolyTime inp encUnary SampleZInput.enc :=
    SampleZInput.enc_mk_polyTime (ComputableInPolyTime.rat_natCast.comp hsSq_nat)
      (ComputableInPolyTime.const 0) (by fun_prop) (by fun_prop) (by fun_prop)
  have hm_poly : PolynomiallyBounded fun κ => 3 * (κ + 1) + 1 * 2 :=
    ⟨2, (Filter.eventually_ge_atTop 6).mono fun κ hκ => by
      dsimp only
      rw [sq]
      nlinarith⟩
  have hwidth : ∀ κ, Real.sqrt (gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1) *
      Real.sqrt ((κ : ℝ) + 3) ≤ Real.sqrt ((inp κ).sSq : ℝ) := fun κ => by
    have hb : gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1 ≤ 27 * ((κ : ℝ) + 3) := by
      simp only [gpvMPBasisNormSqBound]
      norm_num
      constructor
      · linarith only
      · linarith only
    have hb_nn : 0 ≤ gpvMPBasisNormSqBound 1 (3 * (κ + 1)) 2 1 := by
      simp only [gpvMPBasisNormSqBound]
      exact le_max_of_le_left (by positivity)
    rw [← Real.sqrt_mul hb_nn]
    refine Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_)
    dsimp only [inp]
    push_cast
    exact le_of_eq (by ring)
  exact gpvMPTrapdoorIdeal_negligible_of_decisionLWE
    (fun κ => mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _))
    (ComputableInPolyTime.const 1) (by fun_prop) (ComputableInPolyTime.const 2) hinp
    (fun _ => by norm_num) (fun _ => le_rfl)
    (fun κ => max_le
      (by
        dsimp only [bound]
        rw [sq]
        nlinarith)
      (by
        dsimp only [bound]
        rw [sq]
        nlinarith)) (fun _ => rfl)
    (fun κ => by
      dsimp only [inp]
      exact_mod_cast (by positivity : 0 < 27 * (κ + 3) ^ 2))
    (fun _ => by
      dsimp only [inp]
      omega)
    (fun κ => by
      dsimp only [inp]
      have hk : κ < 2 ^ κ := Nat.lt_two_pow_self
      calc 8 * (2 * (κ + 1) + 6) ≤ 256 * 2 ^ κ := by omega
        _ ≤ 256 * 4 ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) κ)
        _ = 2 ^ (2 * κ + 8) := by
          rw [show 2 * κ + 8 = 8 + 2 * κ by omega, pow_add, pow_mul]
          norm_num)
    hwidth
    (fun κ => by
      dsimp only [inp]
      refine (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt ?_)
      exact_mod_cast (by
        rw [sq, sq]
        nlinarith : 4 ^ 2 ≤ 27 * (κ + 3) ^ 2))
    (Filter.Eventually.of_forall fun κ => by omega)
    (Filter.Eventually.of_forall fun κ => ⟨by omega, by omega⟩)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun κ => by
      dsimp only [inp, bound]
      push_cast
      nlinarith)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun κ => by
      dsimp only [inp]
      have hk : κ < 2 ^ κ := Nat.lt_two_pow_self
      have hle : 8 * (κ + 1) + 24 ≤ 256 * 2 ^ κ := by omega
      exact (Nat.mul_le_mul_left _ hle).trans_eq (by
        rw [show 2 * κ + 8 = κ + (8 + κ) by omega, pow_add, pow_add]
        norm_num))
    (Filter.Eventually.of_forall fun _ => le_rfl)
    hm_poly hLWE

end MP12ConcreteTests
