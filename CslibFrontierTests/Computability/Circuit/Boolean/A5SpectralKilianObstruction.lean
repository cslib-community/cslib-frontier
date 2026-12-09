/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.A5SpectralKilianObstruction
import Mathlib.Tactic.NormNum

/-!
# Tests for `A₅ ↪ SO(3, ℝ)` spectral flatness, inverse-pair, `AND₄`, and Kilian obstruction

Non-vacuous finite witnesses, load-bearing negative controls, and standard-axiom audits for
`CslibFrontier/Computability/Circuit/Boolean/A5SpectralKilianObstruction.lean`:

1. Direct unconditional instantiation of `a5_so3_spectral_kilian_obstruction` on both
   `Cslib.icosahedralRep` (`ρ₃`) and `Cslib.icosahedralConjRep` (`ρ₃'`).
2. Non-triviality checks proving `and4Prog` and `qWitness 1` are genuinely non-constant.
3. Load-bearing negative controls:
   - trivial identity pair `(1, 1)` gives `frobNormSq (stepMat false 1 * stepMat false 1) = 3`
     (`> 7/8`);
   - unpinned Kilian boundary `s 0 = h3A₀, s 1 = 1` breaks evaluation invariance;
   - cyclic gauge `s 0 = s L = h3A₀` preserves `1` on `qWitness 1 * (qWitness 1).inv` while
     corrupting `and4Prog` on `fun _ => true`;
   - coupled-seed average `∑ s, ρ₃(s * 1 * s⁻¹) = 60 • 1 ≠ 0` vs `0` for independent 3600-pair
     Kilian marginals;
   - Frobenius-vs-operator-norm witness `1/2 > 1/4` on `(1/4) • (ρ(h3A₀ * h3A₁) - ρ(a3))`;
   - concrete pinned Kilian randomization of `and4Prog` remains cyclically locally reduced, whereas
     the naive adjacent inverse-pair `qWitness 1 * (qWitness 1).inv` fails `IsLocallyReduced`.
4. `#guard_msgs` arithmetic/schedule check and `#print axioms` standard-axiom verification.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.A5SpectralKilianObstruction

open Cslib Cslib.BranchingPrograms Cslib.Circuits.Boolean.A5SpectralKilianObstruction
open Equiv Equiv.Perm Finset Matrix

/-- Direct instantiation on the canonical 3D icosahedral representation `Cslib.icosahedralRep`. -/
example :=
  a5_so3_spectral_kilian_obstruction (ρ := Cslib.icosahedralRep)
    icosahedralRep_injective icosahedralRep_orthogonal

/-- Direct instantiation on the Galois-conjugate 3D representation `Cslib.icosahedralConjRep`. -/
example :=
  a5_so3_spectral_kilian_obstruction (ρ := Cslib.icosahedralConjRep)
    icosahedralConjRep_injective icosahedralConjRep_orthogonal

/-- Non-vacuity witness 1: `and4Prog` is genuinely non-constant. -/
theorem and4Prog_nonconstant :
    and4Prog.eval (fun _ => true) ≠ and4Prog.eval (fun _ => false) := by
  rw [and4Prog_computes (fun _ => true), and4Prog_computes (fun _ => false)]
  simpa only [Bool.and_self, ↓reduceIte, Bool.false_eq_true] using h3A_prod_ne_one

/-- Non-vacuity witness 2: `qWitness 1` maps `true` and `false` inputs to distinct `SO(3, ℝ)`
matrices. -/
theorem qWitness_one_nonconstant :
    (icosahedralRep ((qWitness 1).eval (fun _ => true))).val ≠
      (icosahedralRep ((qWitness 1).eval (fun _ => false))).val := by
  intro h
  have hinj : (qWitness 1).eval (fun _ => true) = (qWitness 1).eval (fun _ => false) :=
    icosahedralRep_injective (Subtype.ext h)
  have h0 := congrFun (congrArg (fun a : alternatingGroup (Fin 5) => (a.val : Fin 5 → Fin 5))
    hinj) 0
  simp [qWitness, readOnceProg, MonoidProgram.eval_eq_prod, List.finRange_succ,
    h3A₀, h3A₁, mkAlt2, swap_apply_def] at h0

/-- Negative control 1: replacing `(h3A₀, h3A₁)` with `(1, 1)` breaks the `≤ 7/8` contraction
bound (`frobNormSq = 3 > 7/8`). -/
theorem frobNormSq_stepPair_identity_gt :
    (7 / 8 : ℝ) < frobNormSq (stepMat false (1 : Matrix (Fin 3) (Fin 3) ℝ) *
      stepMat false (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hstep : stepMat false (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j
    simp only [stepMat, Bool.false_eq_true, ↓reduceIte, one_smul, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  rw [hstep, Matrix.mul_one]
  simp only [frobNormSq, Fin.sum_univ_three, Matrix.one_apply, ↓reduceIte, Fin.reduceEq]
  norm_num

/-- Negative control 2: unpinned Kilian boundary `s 0 = h3A₀, s 1 = 1` breaks evaluation
invariance. -/
theorem kilian_unpinned_breaks_eval :
    let P : MonoidProgram (Fin 1) Bool (alternatingGroup (Fin 5)) := FreeMonoid.of (.cond 0 1 1)
    (kilianProg P (fun k => if k = 0 then h3A₀ else 1)).eval (fun _ => false) ≠
      P.eval (fun _ => false) := by
  dsimp only
  rw [eval_kilianProg]
  simp only [FreeMonoid.toList_of, List.length_singleton, ↓reduceIte, one_ne_zero, inv_one,
    mul_one, MonoidProgram.eval_of, Instruction.eval_cond, Bool.cond_false]
  intro h
  have h0 := congrFun (congrArg (fun a : alternatingGroup (Fin 5) => (a.val : Fin 5 → Fin 5)) h) 0
  simp [h3A₀, mkAlt2, swap_apply_def] at h0

/-- Negative control 3: cyclic gauge `s 0 = s L = h3A₀` preserves the planted identity program
yet corrupts `and4Prog` on the all-`true` input (non-abelian failure of cyclic gauge). -/
theorem kilian_cyclic_gauge_preserves_id_but_corrupts_and4 :
    (∀ x, (kilianProg (qWitness 1 * (qWitness 1).inv) (fun _ => h3A₀)).eval x = 1) ∧
    (kilianProg and4Prog (fun _ => h3A₀)).eval (fun _ => true) ≠
      and4Prog.eval (fun _ => true) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp [eval_kilianProg]
  · rw [eval_kilianProg, and4Prog_computes (fun _ => true)]
    simp only [Bool.and_self, ↓reduceIte]
    intro h
    have h0 := congrFun (congrArg (fun a : alternatingGroup (Fin 5) => (a.val : Fin 5 → Fin 5))
      h) 0
    simp [h3A₀, h3A₁, mkAlt2, swap_inv, swap_apply_def] at h0

/-- Negative control 4: coupled-seed averaging `sr1 = sr` leaks `60 • 1 ≠ 0` on `g = 1`, whereas
the independent `3600`-pair Kilian marginal equals `0`. -/
theorem kilian_coupled_seed_leaks_identity :
    ∑ s : alternatingGroup (Fin 5), (icosahedralRep (s * 1 * s⁻¹)).val ≠ 0 := by
  have h60 : (Fintype.card (alternatingGroup (Fin 5)) : ℝ) = 60 := by
    have hc : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
      rw [card_alternatingGroup, Fintype.card_fin]; rfl
    exact_mod_cast hc
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [mul_one, mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, h60, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.zero_apply] at h00
  norm_num at h00

/-- Concrete pinned Kilian randomization of `and4Prog` preserves both `AND₄` evaluation and cyclic
local reducedness. -/
theorem kilian_and4_pinned_locally_reduced :
    let s : ℕ → alternatingGroup (Fin 5) := fun r => if r = 0 ∨ r = 16 then 1 else h3A₀
    (kilianProg and4Prog s).Computes (h3A₀ * h3A₁) (fun x => (x 0 && x 1) && (x 2 && x 3)) ∧
      IsLocallyReduced (kilianProg and4Prog s) := by
  dsimp only
  refine ⟨fun x => ?_, isLocallyReduced_kilianProg isLocallyReduced_and4Prog _⟩
  rw [eval_kilianProg_pinned and4Prog _ (by simp) (by simp [length_and4Prog]) x]
  exact and4Prog_computes x

/-- Negative control 5 (`IsLocallyReduced` boundary witness): the naive adjacent inverse-pair
`qWitness 1 * (qWitness 1).inv` repeats variable `1` adjacently and therefore fails
`IsLocallyReduced`. -/
theorem not_isLocallyReduced_qWitness_mul_inv :
    ¬ IsLocallyReduced (qWitness 1 * (qWitness 1).inv) := by
  intro h
  have hmem : (Instruction.cond (1 : Fin 2) h3A₁ 1,
      (Instruction.cond (1 : Fin 2) h3A₁ 1).map (·⁻¹)) ∈
      (qWitness 1 * (qWitness 1).inv).toList.zip
        ((qWitness 1 * (qWitness 1).inv).toList.rotate 1) := by
    simp [qWitness, readOnceProg, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      MonoidProgram.toList_inv, List.finRange_succ, List.rotate]
  exact h.2 _ hmem rfl

/-- Frobenius-vs-operator-norm regression: strict violation `1/4 < 1/2` of the false `≤ 1/4`
per-block Frobenius bound. -/
theorem frobNormSq_quarter_sub_involution_gt_quarter :
    (1 / 4 : ℝ) <
      frobNormSq ((4 : ℝ)⁻¹ • ((icosahedralRep (h3A₀ * h3A₁)).val -
        (icosahedralRep (mkAlt2 0 1 2 4)).val)) := by
  rw [frobNormSq_quarter_sub_involution_witness icosahedralRep_injective icosahedralRep_orthogonal]
  norm_num

/-- info: (16, true, true) -/
#guard_msgs in
#eval let vs := [0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 3, 2, 3, 2]
  (vs.length, (vs.zip (vs.rotate 1)).all (fun p => p.1 != p.2),
    decide (1679797 * 7 ^ 108 < 8 ^ 108))

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.subgroupClosure_h3A_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Circuits.Boolean.A5SpectralKilianObstruction.subgroupClosure_h3A_eq_top

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.icosahedralConjRep_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Circuits.Boolean.A5SpectralKilianObstruction.icosahedralConjRep_injective

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.schur_orthogonality_of_orth_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Circuits.Boolean.A5SpectralKilianObstruction.schur_orthogonality_of_orth_inj

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.sum_frobNormSq_matrixFourierCoeff_of_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  Cslib.Circuits.Boolean.A5SpectralKilianObstruction.sum_frobNormSq_matrixFourierCoeff_of_orthogonal

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.matrixFourierCoeff_readOnceProg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Circuits.Boolean.A5SpectralKilianObstruction.matrixFourierCoeff_readOnceProg

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.frobNormSq_stepPair_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Circuits.Boolean.A5SpectralKilianObstruction.frobNormSq_stepPair_eq

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.tendsto_sum_degLe_frobNormSq_qWitness_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  Cslib.Circuits.Boolean.A5SpectralKilianObstruction.tendsto_sum_degLe_frobNormSq_qWitness_zero

/-- info: 'Cslib.Circuits.Boolean.A5SpectralKilianObstruction.a5_so3_spectral_kilian_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Circuits.Boolean.A5SpectralKilianObstruction.a5_so3_spectral_kilian_obstruction

end CslibFrontierTests.A5SpectralKilianObstruction
