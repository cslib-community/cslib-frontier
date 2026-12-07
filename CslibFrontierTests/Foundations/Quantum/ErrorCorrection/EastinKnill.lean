/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.ErrorCorrection.EastinKnill
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Client Witnesses for `EastinKnill`

Concrete finite-dimensional witnesses exercising `connectedTransversalSet`,
`trivialLogicalSubgroup`, `eastin_knill_connected_subgroup_trivial_projective`, and
`exists_logical_not_mem_connectedTransversalSubgroup` on the `[[4, 1, 2]]` four-qubit
error-detecting code spanned by `(|0000⟩ + |1111⟩) / √2` and `(|0011⟩ + |1100⟩) / √2`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.EastinKnill

open Cslib.Quantum.ErrorCorrection Matrix

private def inBlock0 (x : QuditConfig 4 2) : Bool :=
  (x 0 == x 1) && (x 1 == x 2) && (x 2 == x 3)

private def inBlock1 (x : QuditConfig 4 2) : Bool :=
  (x 0 == x 1) && (x 2 == x 3) && (x 0 != x 2)

/-- Orthogonal projector onto the 2-dimensional `[[4, 1, 2]]` code spanned by
`(|0000⟩ + |1111⟩) / √2` and `(|0011⟩ + |1100⟩) / √2`. -/
noncomputable def code412Proj : QuditOp 4 2 :=
  fun x y =>
    if (inBlock0 x && inBlock0 y) || (inBlock1 x && inBlock1 y) then (1 / 2 : ℂ) else 0

private noncomputable def phaseCurve (i : Fin 4) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then
    Matrix.diagonal ![Complex.exp (Complex.I * t), Complex.exp (-(Complex.I * t))]
  else if i = 1 then
    Matrix.diagonal ![Complex.exp (-(Complex.I * t)), Complex.exp (Complex.I * t)]
  else 1

private noncomputable def phaseCurveDeriv (i : Fin 4) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then
    Matrix.diagonal
      ![Complex.I * Complex.exp (Complex.I * t), -(Complex.I * Complex.exp (-(Complex.I * t)))]
  else if i = 1 then
    Matrix.diagonal
      ![-(Complex.I * Complex.exp (-(Complex.I * t))), Complex.I * Complex.exp (Complex.I * t)]
  else 0

private theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private theorem not_both_blocks : ∀ z : QuditConfig 4 2, !(inBlock0 z && inBlock1 z) := by
  decide

private theorem isCodeProjector_code412Proj : IsCodeProjector code412Proj := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [conjTranspose_apply, code412Proj]
    have hsym : ((inBlock0 y && inBlock0 x) || (inBlock1 y && inBlock1 x)) =
        ((inBlock0 x && inBlock0 y) || (inBlock1 x && inBlock1 y)) := by
      cases inBlock0 x <;> cases inBlock0 y <;> cases inBlock1 x <;> cases inBlock1 y <;> rfl
    rw [hsym]
    split_ifs <;> norm_num
  · ext x y
    rw [Matrix.mul_apply]
    have hmul : ∀ z : QuditConfig 4 2,
        code412Proj x z * code412Proj z y =
          if ((inBlock0 x && inBlock0 z && inBlock0 y) ||
              (inBlock1 x && inBlock1 z && inBlock1 y)) then (1 / 4 : ℂ) else 0 := by
      intro z
      have hdisj := not_both_blocks z
      simp only [code412Proj]
      cases h0x : inBlock0 x <;> cases h1x : inBlock1 x <;>
        cases h0z : inBlock0 z <;> cases h1z : inBlock1 z <;>
        cases h0y : inBlock0 y <;> cases h1y : inBlock1 y <;>
        simp_all <;> norm_num
    simp_rw [hmul]
    have hcount0 : (Finset.univ.filter fun z : QuditConfig 4 2 => inBlock0 z = true).card = 2 := by
      decide
    have hcount1 : (Finset.univ.filter fun z : QuditConfig 4 2 => inBlock1 z = true).card = 2 := by
      decide
    have hdisj_x := not_both_blocks x
    have hdisj_y := not_both_blocks y
    simp only [code412Proj]
    cases h0x : inBlock0 x <;> cases h1x : inBlock1 x <;>
      cases h0y : inBlock0 y <;> cases h1y : inBlock1 y <;>
      simp only [h0x, h1x, h0y, h1y, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
        Bool.false_or, Bool.or_false, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero] at hdisj_x hdisj_y ⊢
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hcount1]
      norm_num
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hcount0]
      norm_num

private theorem codeDim_code412Proj : codeDim code412Proj = 2 := by
  have htr := isCodeProjector_code412Proj.trace_eq_codeDim
  have htr2 : code412Proj.trace = 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ x : QuditConfig 4 2,
        code412Proj x x = if (inBlock0 x || inBlock1 x) then (1 / 2 : ℂ) else 0 := by
      intro x; simp [code412Proj]
    simp_rw [Matrix.diag_apply, hdiag]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun x : QuditConfig 4 2 =>
        (inBlock0 x || inBlock1 x) = true).card = 4 := by
      decide
    rw [hcard]
    norm_num
  rw [htr2] at htr
  exact_mod_cast htr.symm

private theorem eq_of_code_agree_off_one :
    ∀ (k : Fin 4) (u v : QuditConfig 4 2),
      ((inBlock0 u || inBlock1 u) && (inBlock0 v || inBlock1 v)) = true →
      (∀ j, j ≠ k → u j = v j) → u = v := by
  decide

private theorem card_block0_bit :
    ∀ (i : Fin 4) (b : Fin 2),
      (Finset.univ.filter fun z : QuditConfig 4 2 => inBlock0 z = true ∧ z i = b).card = 1 := by
  decide

private theorem card_block1_bit :
    ∀ (i : Fin 4) (b : Fin 2),
      (Finset.univ.filter fun z : QuditConfig 4 2 => inBlock1 z = true ∧ z i = b).card = 1 := by
  decide

private theorem sum_block_diag (i : Fin 4) (A : Matrix (({i} : Finset (Fin 4)) → Fin 2)
    (({i} : Finset (Fin 4)) → Fin 2) ℂ) (p : QuditConfig 4 2 → Bool)
    (hp : ∀ b : Fin 2, (Finset.univ.filter fun z : QuditConfig 4 2 =>
      p z = true ∧ z i = b).card = 1) :
    (∑ z : QuditConfig 4 2,
      if p z = true then (1 / 4 : ℂ) * A (fun _ => z i) (fun _ => z i) else 0) =
      (A (fun _ => 0) (fun _ => 0) + A (fun _ => 1) (fun _ => 1)) / 2 * (1 / 2 : ℂ) := by
  let a0 := A (fun _ => 0) (fun _ => 0)
  let a1 := A (fun _ => 1) (fun _ => 1)
  have hpart : ∀ z : QuditConfig 4 2,
      (if p z = true then (1 / 4 : ℂ) * A (fun _ => z i) (fun _ => z i) else 0) =
        (if p z = true ∧ z i = 0 then (1 / 4 : ℂ) * a0 else 0) +
        (if p z = true ∧ z i = 1 then (1 / 4 : ℂ) * a1 else 0) := by
    intro z
    rcases fin2_cases (z i) with hzi | hzi <;> simp [hzi, a0, a1]
  simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hp 0, hp 1]
  ring

private theorem hasDistance_code412Proj : HasDistance code412Proj 2 := by
  intro S hS O hO
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · exact HasDistance.one isCodeProjector_code412Proj S (by omega) O hO
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    obtain ⟨A, rfl⟩ := hO
    refine ⟨(A (fun _ => 0) (fun _ => 0) + A (fun _ => 1) (fun _ => 1)) / 2, ?_⟩
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hstep : ∀ z : QuditConfig 4 2,
        (code412Proj * liftOp {i} A) x z * code412Proj z y =
          if ((inBlock0 x && inBlock0 z && inBlock0 y) ||
              (inBlock1 x && inBlock1 z && inBlock1 y)) then
            (1 / 4 : ℂ) * A (fun _ => z i) (fun _ => z i)
          else 0 := by
      intro z
      rw [Matrix.mul_apply, Finset.sum_mul]
      have huniq : ∀ w : QuditConfig 4 2,
          code412Proj x w * liftOp {i} A w z * code412Proj z y =
            if w = z then
              code412Proj x z * liftOp {i} A z z * code412Proj z y
            else 0 := by
        intro w
        by_cases hwz : w = z
        · subst hwz; simp
        · simp only [hwz, ite_false]
          by_cases hcond : (inBlock0 w || inBlock1 w) && (inBlock0 z || inBlock1 z)
          · have hdiff : ¬ ∀ j, j ∉ ({i} : Finset (Fin 4)) → w j = z j := fun hall =>
              hwz (eq_of_code_agree_off_one i w z hcond fun j hj =>
                hall j (Finset.notMem_singleton.mpr hj))
            simp only [liftOp_apply, hdiff, ↓reduceIte, mul_zero, zero_mul]
          · simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hcond
            rcases hcond with ⟨h0w, h1w⟩ | ⟨h0z, h1z⟩
            · simp [code412Proj, h0w, h1w]
            · simp [code412Proj, h0z, h1z]
      rw [Finset.sum_congr rfl fun w _ => huniq w, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ z)]
      have hdisj := not_both_blocks z
      have hfun : (fun j : ({i} : Finset (Fin 4)) => z j.val) = fun _ => z i := by
        funext ⟨j, hj⟩
        simp only [Finset.mem_singleton] at hj
        subst hj; rfl
      simp only [code412Proj, liftOp_apply, hfun]
      cases h0x : inBlock0 x <;> cases h1x : inBlock1 x <;>
        cases h0z : inBlock0 z <;> cases h1z : inBlock1 z <;>
        cases h0y : inBlock0 y <;> cases h1y : inBlock1 y <;>
        simp_all <;> ring
    simp_rw [hstep]
    have hdisj_x := not_both_blocks x
    have hdisj_y := not_both_blocks y
    simp only [code412Proj]
    cases h0x : inBlock0 x <;> cases h1x : inBlock1 x <;>
      cases h0y : inBlock0 y <;> cases h1y : inBlock1 y <;>
      simp only [h0x, h1x, h0y, h1y, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
        Bool.false_or, Bool.or_false, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero, mul_zero] at hdisj_x hdisj_y ⊢
    · exact sum_block_diag i A inBlock1 (card_block1_bit i)
    · exact sum_block_diag i A inBlock0 (card_block0_bit i)

private theorem phaseCurve_diag (s : ℝ) (x y : QuditConfig 4 2) :
    transversalMatrix (fun i => phaseCurve i s) x y =
      if x = y then
        (if x 0 = 0 then Complex.exp (Complex.I * s) else Complex.exp (-(Complex.I * s))) *
        (if x 1 = 0 then Complex.exp (-(Complex.I * s)) else Complex.exp (Complex.I * s))
      else 0 := by
  simp only [transversalMatrix, Fin.prod_univ_four, phaseCurve]
  by_cases hxy : x = y
  · subst hxy
    rcases fin2_cases (x 0) with hx0 | hx0 <;>
      rcases fin2_cases (x 1) with hx1 | hx1 <;>
      simp [hx0, hx1]
  · simp only [hxy, ite_false]
    have hex : ∃ i : Fin 4, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    fin_cases i <;> simp_all [Matrix.diagonal_apply]

private theorem code_eq_first_two :
    ∀ z : QuditConfig 4 2, (inBlock0 z || inBlock1 z) = true → z 0 = z 1 := by
  decide

private theorem phaseCurve_preserves (s : ℝ) :
    transversalMatrix (fun i => phaseCurve i s) * code412Proj =
      code412Proj * transversalMatrix (fun i => phaseCurve i s) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [phaseCurve_diag]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hx : (inBlock0 x || inBlock1 x) = true
  · by_cases hy : (inBlock0 y || inBlock1 y) = true
    · rw [code_eq_first_two x hx, code_eq_first_two y hy]
      rcases fin2_cases (x 1) with hx1 | hx1 <;>
        rcases fin2_cases (y 1) with hy1 | hy1 <;>
        simp [hx1, hy1, ← Complex.exp_add]
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hy
      simp [code412Proj, hy.1, hy.2]
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hx
    simp [code412Proj, hx.1, hx.2]

/-- Concrete non-identity transversal unitary at `t = π / 2` lies in
`connectedTransversalSet code412Proj`, and by `eastin_knill_connected_subgroup_trivial_projective`
acts trivially on the `[[4, 1, 2]]` code subspace. -/
theorem connectedTransversalSet_nonidentity_witness :
    ∃ V ∈ connectedTransversalSet code412Proj,
      V ≠ 1 ∧ V ∈ trivialLogicalSubgroup code412Proj := by
  have hunit : ∀ i t, phaseCurve i t ∈ unitaryGroup (Fin 2) ℂ := by
    intro i t
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext a b
    have hexp_pos : (starRingEnd ℂ) (Complex.exp (Complex.I * ↑t)) *
        Complex.exp (Complex.I * ↑t) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    have hexp_neg : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ↑t))) *
        Complex.exp (-(Complex.I * ↑t)) = 1 := by
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      simp
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [phaseCurve, Matrix.mul_apply, Fin.sum_univ_two, hexp_pos, hexp_neg]
  have h0 : ∀ i, phaseCurve i 0 = 1 := by
    intro i
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [phaseCurve]
  have hderiv : ∀ i t a b,
      HasDerivAt (fun s => phaseCurve i s a b) (phaseCurveDeriv i t a b) t := by
    intro i t a b
    have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    have hd_pos : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s))
        (Complex.I * Complex.exp (Complex.I * t)) t := by
      simpa [mul_comm] using (hofReal.const_mul Complex.I).cexp
    have hd_neg : HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * s)))
        (-(Complex.I * Complex.exp (-(Complex.I * t)))) t := by
      simpa [mul_comm] using ((hofReal.const_mul Complex.I).neg).cexp
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first
      | simpa [phaseCurve, phaseCurveDeriv] using hd_pos
      | simpa [phaseCurve, phaseCurveDeriv] using hd_neg
      | simpa [phaseCurve, phaseCurveDeriv] using hasDerivAt_const t _
  let V : unitaryGroup (QuditConfig 4 2) ℂ :=
    ⟨transversalMatrix (fun i => phaseCurve i (Real.pi / 2)),
      transversalMatrix_mem_unitaryGroup fun i => hunit i (Real.pi / 2)⟩
  have hV_mem : V ∈ connectedTransversalSet code412Proj :=
    ⟨phaseCurve, phaseCurveDeriv, Real.pi / 2, hunit, h0, hderiv, phaseCurve_preserves, rfl⟩
  have hV_ne : V ≠ 1 := by
    intro h1
    let x01 : QuditConfig 4 2 := ![0, 1, 0, 0]
    have hent := congrFun (congrFun (congrArg Subtype.val h1) x01) x01
    change transversalMatrix (fun i => phaseCurve i (Real.pi / 2)) x01 x01 =
      (1 : QuditOp 4 2) x01 x01 at hent
    rw [phaseCurve_diag, ite_eq_left rfl, Matrix.one_apply_eq] at hent
    have hx0 : x01 0 = 0 := rfl
    have hx1 : x01 1 = 1 := rfl
    rw [hx0, hx1] at hent
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ← Complex.exp_add] at hent
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2) + Complex.I * ↑(Real.pi / 2)) = -1 := by
      have : Complex.I * ↑(Real.pi / 2) + Complex.I * ↑(Real.pi / 2) = ↑Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hexp] at hent
    norm_num at hent
  have hV_triv : V ∈ trivialLogicalSubgroup code412Proj :=
    eastin_knill_connected_subgroup_trivial_projective
      isCodeProjector_code412Proj hasDistance_code412Proj le_rfl (Subgroup.subset_closure hV_mem)
  exact ⟨V, hV_mem, hV_ne, hV_triv⟩

/-- The `[[4, 1, 2]]` code satisfies all hypotheses of
`exists_logical_not_mem_connectedTransversalSubgroup`, yielding a code-preserving logical unitary
outside `Subgroup.closure (connectedTransversalSet code412Proj)`. -/
theorem code412_exists_logical_outside_connected_transversal :
    ∃ L : unitaryGroup (QuditConfig 4 2) ℂ,
      L.val * code412Proj = code412Proj * L.val ∧
      ¬ ActsTriviallyOnCode code412Proj L.val ∧
      L ∉ Subgroup.closure (connectedTransversalSet code412Proj) :=
  exists_logical_not_mem_connectedTransversalSubgroup
    isCodeProjector_code412Proj hasDistance_code412Proj le_rfl (by rw [codeDim_code412Proj])

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.EastinKnill
