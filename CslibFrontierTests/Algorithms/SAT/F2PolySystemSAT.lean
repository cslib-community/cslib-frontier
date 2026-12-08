/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT
import Mathlib.Tactic.NormNum

/-!
# Tests and Non-Vacuity Witnesses for `Algorithms/SAT/F2PolySystemSAT`

Ordinary-`import` `module` client verifying concrete `GF(2)` degree-0, degree-2, and degree-3
satisfiable and unsatisfiable polynomial-system witnesses, LPTWY block bounds and `PMF` bounds,
certified Word-RAM acceptance/rejection witnesses (`lptwyProgram`), and explicit sub-`2 ^ n`
running-time instantiations (`lptwyWordRAMTime_lt_two_pow`, `exists_lptwyWordRAMTime_lt_two_pow`).
-/

public section

namespace CslibFrontierTests.Algorithms.SAT.F2PolySystemSAT

open Cslib Cslib.Algorithms.SAT Cslib.Probability Cslib.WordRAM
open scoped ENNReal

/-! ### Concrete `GF(2)` degree-2 and degree-3 polynomial-system witnesses -/

/-- `n = 4, m = 2` degree-2 satisfiable system:
`P₀(x) = x₀ x₁ + x₂ + 1`, `P₁(x) = x₁ x₃ + x₀ + 1`. Satisfied by `(1, 1, 0, 0)`. -/
def sysDeg2Sat4 : F2PolySystem 4 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨2, by decide⟩], []]⟩
    | ⟨1, _⟩ => ⟨[[⟨1, by decide⟩, ⟨3, by decide⟩], [⟨0, by decide⟩], []]⟩

/-- Satisfying assignment `(1, 1, 0, 0)` for `sysDeg2Sat4`. -/
def witnessDeg2Sat4 : BitString 4
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false

/-- `n = 4, m = 2` degree-2 unsatisfiable system:
`P₀(x) = x₀ x₁ + 1`, `P₁(x) = x₀`. -/
def sysDeg2Unsat4 : F2PolySystem 4 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩], []]⟩
    | ⟨1, _⟩ => ⟨[[⟨0, by decide⟩]]⟩

/-- `n = 5, m = 1` degree-3 satisfiable system:
`P₀(x) = x₀ x₁ x₂ + x₃ x₄`. -/
def sysDeg3Sat5 : F2PolySystem 5 1 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
                  [⟨3, by decide⟩, ⟨4, by decide⟩]]⟩

/-- `n = 5, m = 2` degree-3 unsatisfiable system:
`P₀(x) = x₀ x₁ x₂ + 1`, `P₁(x) = x₀ x₁`. -/
def sysDeg3Unsat5 : F2PolySystem 5 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], []]⟩
    | ⟨1, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩]]⟩

/-- `n = 260, m = 2` degree-2 satisfiable system demonstrating strictly sub-`2 ^ 260` Word-RAM time:
`P₀(x) = x₀ x₁ + x₂`, `P₁(x) = x₁ x₃ + x₄`. -/
def sysDeg2Large : F2PolySystem 260 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨2, by decide⟩]]⟩
    | ⟨1, _⟩ => ⟨[[⟨1, by decide⟩, ⟨3, by decide⟩], [⟨4, by decide⟩]]⟩

/-! ### Kernel-checked executable witnesses -/

/-- `sysDeg2Unsat4` has no satisfying assignment. -/
theorem not_sat_sysDeg2Unsat4 : ¬ sysDeg2Unsat4.IsSatisfiable := by
  rintro ⟨x, hx⟩
  have h0 := hx ⟨0, by decide⟩
  have h1 := hx ⟨1, by decide⟩
  simp only [sysDeg2Unsat4, F2Poly.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, Bool.and_true, add_zero] at h0 h1
  cases hx0 : x ⟨0, by decide⟩ <;> simp only [hx0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    zero_add] at h0 h1
  · exact one_ne_zero h0
  · exact one_ne_zero h1

/-- `sysDeg3Unsat5` has no satisfying assignment. -/
theorem not_sat_sysDeg3Unsat5 : ¬ sysDeg3Unsat5.IsSatisfiable := by
  rintro ⟨x, hx⟩
  have h0 := hx ⟨0, by decide⟩
  have h1 := hx ⟨1, by decide⟩
  simp only [sysDeg3Unsat5, F2Poly.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, Bool.and_true, add_zero] at h0 h1
  cases hx0 : x ⟨0, by decide⟩ <;> cases hx1 : x ⟨1, by decide⟩ <;>
    simp only [hx0, hx1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      zero_add] at h0 h1
  · exact one_ne_zero h0
  · exact one_ne_zero h0
  · exact one_ne_zero h0
  · exact one_ne_zero h1

example : sysDeg2Sat4.degreeBound 2 := by
  intro i mono hmono
  fin_cases i <;> simp only [sysDeg2Sat4, List.mem_cons, List.not_mem_nil, or_false] at hmono <;>
    rcases hmono with rfl | rfl | rfl <;> decide

example : sysDeg2Sat4.Satisfies witnessDeg2Sat4 := by
  intro i
  fin_cases i <;> decide

example : ¬ sysDeg2Unsat4.IsSatisfiable := not_sat_sysDeg2Unsat4

example : sysDeg3Sat5.degreeBound 3 := by
  intro i mono hmono
  fin_cases i
  simp only [sysDeg3Sat5, List.mem_cons, List.not_mem_nil, or_false] at hmono
  rcases hmono with rfl | rfl <;> decide

example : sysDeg3Sat5.Satisfies (fun _ => false) := by
  intro i
  fin_cases i
  decide

example : ¬ sysDeg3Unsat5.IsSatisfiable := not_sat_sysDeg3Unsat5

/-! ### LPTWY block bounds and `PMF` bounds -/

example : lptwyBlock 240 2 ≥ 240 / (6 * 2) :=
  lptwyBlock_ge_div_six_mul (n := 240) (d := 2) (by decide) (by decide)

example : lptwyBlock 130 2 ≥ 130 / (5 * 2) :=
  lptwyBlock_ge_div_five_mul (n := 130) (d := 2) (by decide) (by decide)

example : lptwyBlock 260 2 = 28 := by decide

example : lptwyPMF 2 sysDeg2Unsat4 = PMF.pure false :=
  lptwyPMF_false_of_not_satisfiable not_sat_sysDeg2Unsat4

example : (3 / 8 : ℝ≥0∞) ≤ lptwyPMF 2 sysDeg2Sat4 true :=
  lptwyPMF_true_ge_of_satisfiable
    (fun i mono hmono => by
      fin_cases i <;>
        simp only [sysDeg2Sat4, List.mem_cons, List.not_mem_nil, or_false] at hmono <;>
        rcases hmono with rfl | rfl | rfl <;> decide)
    ⟨witnessDeg2Sat4, fun i => by fin_cases i <;> decide⟩

/-- Degree-0 boundary witness (`d = 0`, constant `P₀(x) = 0` on `n = 2` variables):
`lptwyPMF 0` accepts with probability at least `3 / 8`. -/
def sysDeg0Sat2 : F2PolySystem 2 1 where
  polys
    | ⟨0, _⟩ => ⟨[]⟩

example : (3 / 8 : ℝ≥0∞) ≤ lptwyPMF 0 sysDeg0Sat2 true :=
  lptwyPMF_true_ge_of_satisfiable
    (fun i mono hmono => by
      fin_cases i
      cases hmono)
    ⟨fun _ => false, fun i => by fin_cases i; decide⟩

/-! ### Certified Word-RAM program and explicit strict sub-`2 ^ n` witnesses -/

/-- Explicit concrete strict `< 2 ^ 260` Word-RAM time witness for `d = 2` (`sysDeg2Large`). -/
example : lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260 := by
  refine lptwyWordRAMTime_lt_two_pow sysDeg2Large ?_
  have hsz : sysDeg2Large.syntaxSize = 12 := by decide
  have hblk : lptwyBlock 260 2 = 28 := by decide
  rw [hsz, hblk]
  norm_num

/-- Non-vacuous end-to-end Word-RAM acceptance witness with strictly sub-`2 ^ 260` fuel
(`T = lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260`) and concrete word width `w = 240`. -/
example :
    lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260 ∧
    (3 / 8 : ℝ≥0∞) ≤
      ((evalRand 240 lptwyProgram (lptwyWordRAMTime 2 1 sysDeg2Large)
        (State.init (encodeLptwyInput 2 1 sysDeg2Large))).map RandCfg.accepts) true := by
  have hsz : sysDeg2Large.syntaxSize = 12 := by decide
  have hblk : lptwyBlock 260 2 = 28 := by decide
  have hlt : lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260 := by
    refine lptwyWordRAMTime_lt_two_pow sysDeg2Large ?_
    rw [hsz, hblk]
    norm_num
  have hw : Fits 240 (lptwyWordBound 2 1 sysDeg2Large) := by
    change lptwyWordBound 2 1 sysDeg2Large < 2 ^ 240
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  have hdeg : sysDeg2Large.degreeBound 2 := fun i mono hmono => by
    fin_cases i <;>
      simp only [sysDeg2Large, List.mem_cons, List.not_mem_nil, or_false] at hmono <;>
      rcases hmono with rfl | rfl <;> decide
  have hsat : sysDeg2Large.IsSatisfiable := ⟨fun _ => false, fun i => by fin_cases i <;> decide⟩
  have hacc := lptwyProgram_accept_ge_of_satisfiable (w := 240) (reps := 1)
    (T := lptwyWordRAMTime 2 1 sysDeg2Large) hdeg hsat hw le_rfl
  refine ⟨hlt, le_trans ?_ hacc⟩
  have hsum : (3 / 8 : ℝ≥0∞) + 5 / 8 = 1 := by
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 5 = 8 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [pow_one, ← hsum,
    ENNReal.add_sub_cancel_right (ENNReal.div_ne_top (by norm_num) (by norm_num))]

/-- Non-vacuous amplified Word-RAM acceptance witness (`≥ 1 - 2 ^ (-3)`) on `sysDeg3Sat5`. -/
example :
    1 - (2⁻¹ : ℝ≥0∞) ^ 3 ≤
      ((evalRand 32 lptwyProgram (lptwyWordRAMTime 3 (2 * 3) sysDeg3Sat5)
        (State.init (encodeLptwyInput 3 (2 * 3) sysDeg3Sat5))).map RandCfg.accepts) true := by
  have hsz : sysDeg3Sat5.syntaxSize = 8 := by decide
  have hblk : lptwyBlock 5 3 = 0 := by decide
  have hw : Fits 32 (lptwyWordBound 3 (2 * 3) sysDeg3Sat5) := by
    change lptwyWordBound 3 (2 * 3) sysDeg3Sat5 < 2 ^ 32
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  have hdeg : sysDeg3Sat5.degreeBound 3 := fun i mono hmono => by
    fin_cases i
    simp only [sysDeg3Sat5, List.mem_cons, List.not_mem_nil, or_false] at hmono
    rcases hmono with rfl | rfl <;> decide
  have hsat : sysDeg3Sat5.IsSatisfiable := ⟨fun _ => false, fun i => by fin_cases i; decide⟩
  exact lptwyProgram_accept_two_mul_ge_of_satisfiable (w := 32) (k := 3)
    (T := lptwyWordRAMTime 3 (2 * 3) sysDeg3Sat5) hdeg hsat hw le_rfl

/-- Non-vacuous end-to-end Word-RAM zero-false-positive witness on `sysDeg2Unsat4`. -/
example :
    (evalRand 32 lptwyProgram (lptwyWordRAMTime 2 2 sysDeg2Unsat4)
      (State.init (encodeLptwyInput 2 2 sysDeg2Unsat4))).map RandCfg.accepts = PMF.pure false := by
  have hsz : sysDeg2Unsat4.syntaxSize = 8 := by decide
  have hblk : lptwyBlock 4 2 = 0 := by decide
  have hw : Fits 32 (lptwyWordBound 2 2 sysDeg2Unsat4) := by
    change lptwyWordBound 2 2 sysDeg2Unsat4 < 2 ^ 32
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  exact lptwyProgram_reject_of_not_satisfiable not_sat_sysDeg2Unsat4 hw le_rfl

/-- Asymptotic instantiation of `exists_lptwyWordRAMTime_lt_two_pow` for `d = 2, c = 2`
showing the exponential `2 ^ (n - n / 24)` saving. -/
example : ∃ N₀ : ℕ, ∀ (n m : ℕ) (sys : F2PolySystem n m),
    N₀ ≤ n → m + sys.syntaxSize ≤ 10 * (n + 1) ^ 2 →
    lptwyWordRAMTime 2 2 sys < 2 ^ (n - n / (12 * max 2 1)) :=
  exists_lptwyWordRAMTime_lt_two_pow 2 2 10 2

end CslibFrontierTests.Algorithms.SAT.F2PolySystemSAT
