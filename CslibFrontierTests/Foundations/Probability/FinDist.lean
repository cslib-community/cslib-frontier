/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Probability.FinDist
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Strict Client Tests for `Cslib.Probability.FinDist`

Exercises `Cslib.Probability.FinDist` over both `ℚ` and `ℝ` using ordinary `import` (no
`import all`) on concrete non-trivial finite spaces (`Fin 3` and `Bool × Bool`), verifying
`point`, `uniform`, `map`, `prod`, `mix`, `markov`, `tvDist_map_le`, `abs_expect_sub_le`, and the
`toPMF` / `toReal` bridge to `Cslib.Probability.PMF`.
-/

namespace CslibFrontierTests.Foundations.Probability.FinDist

open Cslib.Probability
open scoped Cslib.Probability.PMF

/-- Concrete `ℚ`-valued mixture of `point 0` and `uniform ℚ (Fin 3)` (`(1/2) • δ₀ + (1/2) • U₃`). -/
private def mixFin3Q : FinDist ℚ (Fin 3) :=
  (FinDist.point (R := ℚ) (0 : Fin 3)).mix (FinDist.uniform ℚ (Fin 3)) (1 / 2)
    (by norm_num) (by norm_num)

/-- Concrete `ℝ`-valued mixture `(1/2) • δ₀ + (1/2) • U₃` on `Fin 3`. -/
private noncomputable def mixFin3R : FinDist ℝ (Fin 3) :=
  (FinDist.point (R := ℝ) (0 : Fin 3)).mix (FinDist.uniform ℝ (Fin 3)) (1 / 2)
    (by norm_num) (by norm_num)

/-- Concrete `ℚ`-valued Bernoulli(`1/3`) distribution on `Bool`. -/
private def bernOneThirdQ : FinDist ℚ Bool where
  pmf b := if b then 1 / 3 else 2 / 3
  nonneg b := by cases b <;> norm_num
  sum_eq_one := by
    rw [Fintype.sum_bool]
    norm_num

/-- Point masses, uniform expectation, and mixture expectation agree with exact rational values on
`Fin 3`. -/
example :
    (FinDist.point (R := ℚ) (1 : Fin 3)).expect (fun i => (i.val : ℚ)) = 1 ∧
    (FinDist.uniform ℚ (Fin 3)).expect (fun i => (i.val : ℚ)) = 1 ∧
    mixFin3Q.expect (fun i => (i.val : ℚ)) = 1 / 2 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [FinDist.expect_uniform]
    simp [Fin.sum_univ_three]
    norm_num
  · unfold mixFin3Q
    rw [FinDist.expect_mix, FinDist.expect_point, FinDist.expect_uniform]
    simp [Fin.sum_univ_three]
    norm_num

/-- Independent product on `Bool × Bool`: exact mass and product expectation over `ℚ`. -/
example :
    (bernOneThirdQ.prod (FinDist.uniform ℚ Bool)).pmf (true, false) = 1 / 6 ∧
    (bernOneThirdQ.prod (FinDist.uniform ℚ Bool)).expect
        (fun p => (if p.1 then (3 : ℚ) else 0) + (if p.2 then 2 else 0)) = 2 := by
  refine ⟨?_, ?_⟩
  · simp [bernOneThirdQ]
    norm_num
  · rw [FinDist.expect_add,
      FinDist.expect_prod_fst (g := fun b : Bool => if b then (3 : ℚ) else 0),
      FinDist.expect_prod_snd (g := fun b : Bool => if b then (2 : ℚ) else 0)]
    have h1 : bernOneThirdQ.expect (fun b => if b then (3 : ℚ) else 0) = 1 := by
      simp [FinDist.expect, bernOneThirdQ]
    have h2 : (FinDist.uniform ℚ Bool).expect (fun b => if b then (2 : ℚ) else 0) = 1 := by
      rw [FinDist.expect_uniform]
      simp
    rw [h1, h2]
    norm_num

/-- Concrete Markov inequality check on `Fin 3` over `ℚ` with a non-trivial tail probability. -/
example :
    (2 : ℚ) * (FinDist.uniform ℚ (Fin 3)).prob (fun i => (2 : ℚ) ≤ (i.val : ℚ)) ≤
      (FinDist.uniform ℚ (Fin 3)).expect (fun i => (i.val : ℚ)) ∧
    (FinDist.uniform ℚ (Fin 3)).prob (fun i => (2 : ℚ) ≤ (i.val : ℚ)) = 1 / 3 := by
  refine ⟨(FinDist.uniform ℚ (Fin 3)).markov (fun i => Nat.cast_nonneg _) 2, ?_⟩
  rw [FinDist.prob_uniform]
  have hcard : (Finset.univ.filter (fun i : Fin 3 => (2 : ℚ) ≤ (i.val : ℚ))).card = 1 := by
    decide
  rw [hcard]
  norm_num

/-- Data-processing inequality (`tvDist_map_le`) on `Fin 3` pushed forward to `Bool` via
`i ↦ decide (i.val = 0)`, and sharp expectation-difference bound (`abs_expect_sub_le`). -/
example :
    let f : Fin 3 → Bool := fun i => decide (i.val = 0)
    FinDist.tvDist (mixFin3Q.map f) ((FinDist.uniform ℚ (Fin 3)).map f) ≤
      FinDist.tvDist mixFin3Q (FinDist.uniform ℚ (Fin 3)) ∧
    |mixFin3Q.expect (fun i => (i.val : ℚ)) -
        (FinDist.uniform ℚ (Fin 3)).expect (fun i => (i.val : ℚ))| ≤
      ((2 : ℚ) - 0) * FinDist.tvDist mixFin3Q (FinDist.uniform ℚ (Fin 3)) := by
  intro f
  refine ⟨FinDist.tvDist_map_le mixFin3Q (FinDist.uniform ℚ (Fin 3)) f, ?_⟩
  exact FinDist.abs_expect_sub_le mixFin3Q (FinDist.uniform ℚ (Fin 3)) (fun i => (i.val : ℚ))
    (a := 0) (b := 2) fun i => ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

/-- `FinDist` over `ℝ` and `ℚ` both interoperate cleanly with `Cslib.Probability.PMF` via
`toPMF`, `toReal`, and `dist_toPMF`. -/
example :
    (FinDist.uniform ℝ (Fin 3)).toPMF = Cslib.Probability.PMF.uniformOfFintype (Fin 3) ∧
    mixFin3R.toPMF 0 = ENNReal.ofReal (2 / 3) ∧
    mixFin3Q.toReal.toPMF 0 = ENNReal.ofReal (2 / 3) ∧
    dist mixFin3R.toPMF (FinDist.uniform ℝ (Fin 3)).toPMF =
      FinDist.tvDist mixFin3R (FinDist.uniform ℝ (Fin 3)) := by
  refine ⟨FinDist.toPMF_uniform, ?_, ?_, FinDist.dist_toPMF _ _⟩
  · rw [FinDist.toPMF_apply]
    congr 1
    simp [mixFin3R]
    norm_num
  · rw [FinDist.toPMF_apply, FinDist.toReal_pmf]
    congr 1
    simp [mixFin3Q]
    norm_num

/--
info: 'Cslib.Probability.FinDist.markov'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FinDist.markov

/--
info: 'Cslib.Probability.FinDist.tvDist_map_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FinDist.tvDist_map_le

/--
info: 'Cslib.Probability.FinDist.abs_expect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FinDist.abs_expect_sub_le

/--
info: 'Cslib.Probability.FinDist.dist_toPMF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FinDist.dist_toPMF

end CslibFrontierTests.Foundations.Probability.FinDist
