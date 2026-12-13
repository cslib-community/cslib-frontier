/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.BennettGill
import CslibFrontier.Computability.Complexity.Classes.Oracle.PartialOracle
import CslibFrontier.Init

/-!
# Oracle Basic Witnesses (Bennett-Gill and Partial Oracles)

Consolidated concrete witnesses for Bennett-Gill random oracles and partial oracle definiteness.
-/

set_option linter.privateModule false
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

namespace CslibFrontierTests.PartialOracle

open Cslib Cslib.Complexity

/-- Request the word `[true]` and return the answer. -/
def ask : WordQueryComp Unit (List Bool) := OracleComp.query ((), [true])

/-- The nowhere-defined partial oracle. -/
def undefinedOracle : PartialOracle := fun _ => none

/-- The partial oracle defined only on `[true]`, answering *yes*. -/
def yesOracle : PartialOracle := fun u => if u = [true] then some true else none

example : OracleComp.interpret (m := Id) (languageOracle undefinedOracle.toSet) ask = [false] := by
  simp [ask, undefinedOracle, languageOracle, PartialOracle.toSet]

example : ¬ undefinedOracle.IsDefinite ask := by
  intro h
  simpa [undefinedOracle] using h ((), [true]) (by simp [ask])

example : undefinedOracle.Extends yesOracle := fun _ _ h => by simp [undefinedOracle] at h

example : OracleComp.interpret (m := Id) (languageOracle yesOracle.toSet) ask = [true] := by
  simp [ask, yesOracle, languageOracle, PartialOracle.toSet]

example : yesOracle.IsDefinite ask := by
  intro q hq
  simp only [ask, OracleComp.queriesWith_query, List.mem_singleton] at hq
  simp [hq, yesOracle]

/-- The total oracle of `{[true]}` extends `yesOracle`, so the definite run keeps its result. -/
example : OracleComp.interpret (m := Id) (languageOracle (PartialOracle.ofSet {[true]}).toSet) ask =
    OracleComp.interpret (m := Id) (languageOracle yesOracle.toSet) ask := by
  refine (PartialOracle.IsDefinite.interpret_eq_of_extends ?_ ?_).1
  · intro q hq
    simp only [ask, OracleComp.queriesWith_query, List.mem_singleton] at hq
    simp [hq, yesOracle]
  · intro u b h
    simp only [yesOracle] at h
    split_ifs at h with hu
    cases h
    simp [PartialOracle.ofSet, hu]

end CslibFrontierTests.PartialOracle
