/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BennettGill

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.BennettGill`

Strict `module` tests exercising `oracleOf`, `bennettGillQuery`, `bennettGillLanguage`,
`bennettGillLanguage_mem_NPWithOracle`, `ae_bennettGillLanguage_notMem_PWithOracle`,
`ae_PWithOracle_ssubset_NPWithOracle` and `ae_NPWithOracle_ne_coNPWithOracle`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.BennettGill

open Cslib.Complexity _root_.Turing.MultiTapeTM

example : [true] ∈ oracleOf (fun w => w.length == 1) := rfl

example : decide ([true, false] ∈ oracleOf (fun w => w.length == 1)) = false := by
  rw [decide_mem_oracleOf]
  rfl

example : bennettGillQuery [false] 0 ≠ bennettGillQuery [true] 0 := by
  intro h
  have hp := @bennettGillQuery_injective ([false], 0) ([true], 0) h
  simp at hp

example : [true, true, true] ∈ bennettGillLanguage (Set.univ : Set (List Bool)) := by
  refine ⟨1, rfl, [false], rfl, fun i hi => ?_⟩
  rcases i with _ | _ | _ | i <;> [simp; simp; simp; (simp at hi; omega)]

example : [false, true] ∉ bennettGillLanguage (Set.univ : Set (List Bool)) := by
  rintro ⟨n, hn, -⟩
  simp only [List.length_cons, List.length_nil] at hn
  omega

example (A : Set (List Bool)) : bennettGillLanguage A ∈ NPWithOracle A encBits :=
  bennettGillLanguage_mem_NPWithOracle A

example : randomOracleMeasure Set.univ = 1 :=
  MeasureTheory.measure_univ

example : ∃ ω : OracleSpace,
    bennettGillLanguage (oracleOf ω) ∉ PWithOracle (oracleOf ω) encBits ∧
    PWithOracle (oracleOf ω) encBits ⊂ NPWithOracle (oracleOf ω) encBits := by
  have h1 := ae_bennettGillLanguage_notMem_PWithOracle
  have h2 := ae_PWithOracle_ssubset_NPWithOracle
  exact (h1.and h2).exists

/-- A random oracle gives another proof that some oracle separates `NP` from `coNP`
(`exists_NPWithOracle_ne_coNPWithOracle`, proved there by stages). -/
example : ∃ B : Set (List Bool), NPWithOracle B encBits ≠ coNPWithOracle B encBits :=
  let ⟨ω, hω⟩ := ae_NPWithOracle_ne_coNPWithOracle.exists
  ⟨oracleOf ω, hω⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.BennettGill
