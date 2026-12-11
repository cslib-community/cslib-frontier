/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.EditDistance.SubquadraticEditDistance
meta import CslibFrontier.Algorithms.WordRAM.EditDistance.SubquadraticEditDistance

/-!
# Concrete Non-Vacuity and Executed Word-RAM Witnesses for `SubquadraticEditDistance`

Exercises the Masek–Paterson Four-Russians sub-quadratic edit-distance formalization
(`blockTiledEditDist`, `fourRussiansEditDistProgram`) on concrete
binary (`σ = 2`), ternary (`σ = 3`), and empty-string boundary witnesses, and checks strict `< n²`
sub-quadratic step-count dominance concretely.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.EditDistance.SubquadraticEditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.Algorithms.WordRAM.EditDistance
open Cslib.WordRAM

/-! ## 1. Concrete Binary, Ternary, and Boundary Witnesses -/

/-- Binary (`σ = 2`) witness pair `[0, 1, 0, 1, 1]` vs `[1, 0, 1, 0]` (`editDist = 2`). -/
@[expose] def binWitness1 : FinAlphabetPair 2 where
  src := [0, 1, 0, 1, 1]
  tgt := [1, 0, 1, 0]

/-- Binary (`σ = 2`) equal-length witness `[0, 0, 1, 1, 0, 1]` vs `[1, 0, 0, 1, 0, 0]`
(`editDist = 3`). -/
@[expose] def binWitness2 : FinAlphabetPair 2 where
  src := [0, 0, 1, 1, 0, 1]
  tgt := [1, 0, 0, 1, 0, 0]

/-- Ternary (`σ = 3`) witness pair `[0, 1, 2, 1, 0]` vs `[2, 1, 0, 2, 1]` (`editDist = 3`). -/
@[expose] def ternWitness1 : FinAlphabetPair 3 where
  src := [0, 1, 2, 1, 0]
  tgt := [2, 1, 0, 2, 1]

/-- Ternary (`σ = 3`) rectangular witness `[0, 2, 1, 2]` vs `[1, 2, 0, 2, 1]` (`editDist = 3`). -/
@[expose] def ternWitness2 : FinAlphabetPair 3 where
  src := [0, 2, 1, 2]
  tgt := [1, 2, 0, 2, 1]

/-- Empty-source binary witness `[]` vs `[1, 0, 1]` (`editDist = 3`). -/
@[expose] def emptySrcWitness : FinAlphabetPair 2 where
  src := []
  tgt := [1, 0, 1]

/-- Empty-target ternary witness `[2, 0, 1, 2]` vs `[]` (`editDist = 4`). -/
@[expose] def emptyTgtWitness : FinAlphabetPair 3 where
  src := [2, 0, 1, 2]
  tgt := []

/-! ## 2. Direct Four-Russians Block-Tiling Checks vs. Canonical `editDist Costs.unit` -/

/-- info: (2, true, true, true) -/
#guard_msgs in
#eval
  let d := editDist Costs.unit binWitness1.src binWitness1.tgt
  (d,
    decide (blockTiledEditDist 2 (by decide) 1 (by decide) binWitness1.src binWitness1.tgt = d),
    decide (blockTiledEditDist 2 (by decide) 2 (by decide) binWitness1.src binWitness1.tgt = d),
    decide (blockTiledEditDist 2 (by decide) 3 (by decide) binWitness1.src binWitness1.tgt = d))

/-- info: (3, true, true, true) -/
#guard_msgs in
#eval
  let d := editDist Costs.unit binWitness2.src binWitness2.tgt
  (d,
    decide (blockTiledEditDist 2 (by decide) 1 (by decide) binWitness2.src binWitness2.tgt = d),
    decide (blockTiledEditDist 2 (by decide) 2 (by decide) binWitness2.src binWitness2.tgt = d),
    decide (blockTiledEditDist 2 (by decide) 3 (by decide) binWitness2.src binWitness2.tgt = d))

/-- info: (3, true, true, true) -/
#guard_msgs in
#eval
  let d := editDist Costs.unit ternWitness1.src ternWitness1.tgt
  (d,
    decide (blockTiledEditDist 3 (by decide) 1 (by decide) ternWitness1.src ternWitness1.tgt = d),
    decide (blockTiledEditDist 3 (by decide) 2 (by decide) ternWitness1.src ternWitness1.tgt = d),
    decide (blockTiledEditDist 3 (by decide) 3 (by decide) ternWitness1.src ternWitness1.tgt = d))

/-- info: (3, true, true, true) -/
#guard_msgs in
#eval
  let d := editDist Costs.unit ternWitness2.src ternWitness2.tgt
  (d,
    decide (blockTiledEditDist 3 (by decide) 1 (by decide) ternWitness2.src ternWitness2.tgt = d),
    decide (blockTiledEditDist 3 (by decide) 2 (by decide) ternWitness2.src ternWitness2.tgt = d),
    decide (blockTiledEditDist 3 (by decide) 3 (by decide) ternWitness2.src ternWitness2.tgt = d))

/-! ## 3. Executed Word-RAM Runs (Flat `Cslib.WordRAM.run`) -/

/-- Execute the flat compiled `fourRussiansEditDistProgram` and verify both exact output against
canonical `editDist Costs.unit` and compliance with `subquadraticEditDistSteps`. -/
private def checkFlatRun {σ : ℕ} (I : FinAlphabetPair σ) : Bool :=
  let m := I.src.length
  let n := I.tgt.length
  let w := FinAlphabetPair.fixedLogWidth σ m n
  let budget := subquadraticEditDistSteps σ m n
  let expected := editDist Costs.unit I.src I.tgt
  match run w fourRussiansEditDistProgram (budget + 10) (.init I.encode) with
  | some (outVal, steps) => decide (outVal = expected ∧ steps ≤ budget)
  | none => false

/-- info: true -/
#guard_msgs in
#eval checkFlatRun binWitness1

/-- info: true -/
#guard_msgs in
#eval checkFlatRun binWitness2

/-- info: true -/
#guard_msgs in
#eval checkFlatRun ternWitness1

/-- info: true -/
#guard_msgs in
#eval checkFlatRun ternWitness2

/-- info: true -/
#guard_msgs in
#eval checkFlatRun emptySrcWitness

/-- info: true -/
#guard_msgs in
#eval checkFlatRun emptyTgtWitness

/-! ## 4. Non-Vacuous Theorem Instantiations and Strict `< n²` Sub-Quadratic Witnesses -/

/-- Concrete instantiation of `computesInTime_fourRussiansEditDist_fixed` on `binWitness1`. -/
theorem binWitness1_executes :
    ∃ n, Executes (FinAlphabetPair.fixedLogWidth 2 5 4) fourRussiansEditDistProgram
        (.init binWitness1.encode) (editDist Costs.unit binWitness1.src binWitness1.tgt) n ∧
      n ≤ subquadraticEditDistSteps 2 5 4 := by
  have hfit := (FinAlphabetPair.fitsWidth_of_fixedLogWidth (by decide : 1 ≤ 2) binWitness1
    le_rfl).inputFits
  exact computesInTime_fourRussiansEditDist_fixed 2 binWitness1
    (FinAlphabetPair.fixedLogWidth 2 5 4) le_rfl hfit

/-- Concrete instantiation of `computesInTime_fourRussiansEditDist_fixed` on `ternWitness1`. -/
theorem ternWitness1_executes :
    ∃ n, Executes (FinAlphabetPair.fixedLogWidth 3 5 5) fourRussiansEditDistProgram
        (.init ternWitness1.encode) (editDist Costs.unit ternWitness1.src ternWitness1.tgt) n ∧
      n ≤ subquadraticEditDistSteps 3 5 5 := by
  have hfit := (FinAlphabetPair.fitsWidth_of_fixedLogWidth (by decide : 1 ≤ 3) ternWitness1
    le_rfl).inputFits
  exact computesInTime_fourRussiansEditDist_fixed 3 ternWitness1
    (FinAlphabetPair.fixedLogWidth 3 5 5) le_rfl hfit

/-- Concrete strict sub-quadratic witness for binary alphabet (`σ = 2`) at `n = 2 ^ 60`:
`blockSize 2 (2 ^ 60) (2 ^ 60) = 5` and `subquadraticEditDistSteps 2 n n < n ^ 2`. -/
theorem binary_strict_subquadratic_witness :
    let n := 2 ^ 60
    blockSize 2 n n = 5 ∧ subquadraticEditDistSteps 2 n n < n ^ 2 := by
  have hlog : Nat.log 2 (2 ^ 60 + 2 ^ 60 + 2) = 61 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega))
    · exact Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hbits : alphabetBits 2 = 3 := by decide
  have ht : blockSize 2 (2 ^ 60) (2 ^ 60) = 5 := by
    unfold blockSize
    rw [hlog, hbits]
    decide
  refine ⟨ht, ?_⟩
  unfold subquadraticEditDistSteps
  dsimp only
  rw [ht]
  omega

/-- Concrete strict sub-quadratic witness for ternary alphabet (`σ = 3`) at `n = 2 ^ 80`:
`blockSize 3 (2 ^ 80) (2 ^ 80) = 5` and `subquadraticEditDistSteps 3 n n < n ^ 2`. -/
theorem ternary_strict_subquadratic_witness :
    let n := 2 ^ 80
    blockSize 3 n n = 5 ∧ subquadraticEditDistSteps 3 n n < n ^ 2 := by
  have hlog : Nat.log 2 (2 ^ 80 + 2 ^ 80 + 2) = 81 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega))
    · exact Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hbits : alphabetBits 3 = 4 := by decide
  have ht : blockSize 3 (2 ^ 80) (2 ^ 80) = 5 := by
    unfold blockSize
    rw [hlog, hbits]
    decide
  refine ⟨ht, ?_⟩
  unfold subquadraticEditDistSteps
  dsimp only
  rw [ht]
  omega

/-! ## 5. External-`module` Transparency and `σ = 0` Boundary Checks -/

-- External-`module` transparency checks: `blockTiledEditDist` and `fourRussiansEditDistProgram`
-- unfold definitionally in the kernel through ordinary `public import` (no `import all`).
example : blockTiledEditDist 2 (by decide) 2 (by decide) [0, 1] [1, 0] = 2 := by
  decide

-- Non-divisible string lengths (`3` vs `t = 2`) exercise target padding and remainder-row sweeps
-- during kernel reduction.
example : blockTiledEditDist 2 (by decide) 2 (by decide) [0, 1, 0] [1, 0, 1] = 2 := by
  decide

example : fourRussiansEditDistProgram =
    fourRussiansEditDistCode.program FourRussiansReg.regAns :=
  rfl

example : fourRussiansEditDistProgram.head? = some (.op (.const FourRussiansReg.rZero 0)) :=
  rfl

example : fourRussiansEditDistProgram.getLast? = some (.halt FourRussiansReg.regAns) :=
  rfl

/-- info: true -/
#guard_msgs in
#eval checkFlatRun (⟨[], []⟩ : FinAlphabetPair 0)

-- Concrete `σ = 0` witnesses confirming the strengthened arithmetic, admissibility, execution,
-- and complexity theorems hold without `1 ≤ σ`.
example : InputAdmissible (fun _ (I : FinAlphabetPair 0) => I.encode)
    (fun I w => FinAlphabetPair.fixedLogWidth 0 I.src.length I.tgt.length ≤ w) :=
  FinAlphabetPair.inputAdmissible_fixed

example : ∃ n, Executes (FinAlphabetPair.fixedLogWidth 0 0 0) fourRussiansEditDistProgram
    (.init (⟨[], []⟩ : FinAlphabetPair 0).encode)
    (editDist Costs.unit ([] : List (Fin 0)) []) n ∧
    n ≤ subquadraticEditDistSteps 0 0 0 := by
  have hfit : InputFits (FinAlphabetPair.fixedLogWidth 0 0 0)
      (⟨[], []⟩ : FinAlphabetPair 0).encode := by
    have h3 : Fits (FinAlphabetPair.fixedLogWidth 0 0 0) 3 :=
      fits_of_lt_pow (by decide : 3 < (0 + 0 + 2 + 1) ^ (0 + 4))
    refine ⟨h3, fun v hv => ?_⟩
    simp only [FinAlphabetPair.encode, List.length_nil, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact h3.of_le (Nat.zero_le 3)
  exact computesInTime_fourRussiansEditDist_fixed 0 ⟨[], []⟩
    (FinAlphabetPair.fixedLogWidth 0 0 0) le_rfl hfit

example : UniformComputableInTime .standard
    (fun I : FinAlphabetPair 0 => editDist Costs.unit I.src I.tgt)
    (fun _ => FinAlphabetPair.encode)
    (fun I _ => subquadraticEditDistSteps 0 I.src.length I.tgt.length)
    (fun I w => FinAlphabetPair.fixedLogWidth 0 I.src.length I.tgt.length ≤ w) :=
  uniformComputableInTime_fourRussiansEditDist_fixed 0

example : UniformComputableInO .standard
    (fun I : FinAlphabetPair 0 => editDist Costs.unit I.src I.tgt)
    (fun _ => FinAlphabetPair.encode)
    (fun I => max I.src.length I.tgt.length)
    (fun n _ => ⌈(n : ℝ) ^ 2 / max 1 ((Real.log (n : ℝ)) ^ 2)⌉₊)
    (fun I w => FinAlphabetPair.fixedLogWidth 0 I.src.length I.tgt.length ≤ w) :=
  uniformComputableInO_fourRussiansEditDist_div_log_sq 0

example : ∃ (k : ℕ) (prog : Program .standard k),
    ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
    prog.ComputesInTime (fun _ (I : FinAlphabetPair 0) => I.encode)
      (fun I _ => subquadraticEditDistSteps 0 I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth 0 I.src.length I.tgt.length ≤ w)
      (fun I => editDist Costs.unit I.src I.tgt) ∧
    InputAdmissible (fun _ (I : FinAlphabetPair 0) => I.encode)
      (fun I w => FinAlphabetPair.fixedLogWidth 0 I.src.length I.tgt.length ≤ w) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 4 ≤ max m n →
      (subquadraticEditDistSteps 0 m n : ℝ) ≤
        C * ((max m n : ℕ) : ℝ) ^ 2 / (Real.log ((max m n : ℕ) : ℝ)) ^ 2) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps 0 n n < n ^ 2) :=
  exists_subquadratic_editDistance_wordRAM 0

example : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 4 ≤ max m n →
    (subquadraticEditDistSteps 0 m n : ℝ) ≤
      C * ((max m n : ℕ) : ℝ) ^ 2 / (Real.log ((max m n : ℕ) : ℝ)) ^ 2 :=
  subquadraticEditDistSteps_rect_le_div_log_sq

example : Filter.Tendsto (fun n : ℕ => (subquadraticEditDistSteps 0 n n : ℝ) / (n : ℝ) ^ 2)
    Filter.atTop (nhds 0) :=
  tendsto_subquadraticEditDistSteps_div_sq_zero

example : ∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps 0 n n < n ^ 2 :=
  exists_subquadraticEditDistSteps_lt_sq

end CslibFrontierTests.Algorithms.WordRAM.EditDistance.SubquadraticEditDistance
