/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.BennettGill
import CslibFrontier.Computability.Complexity.Classes.Oracle.PartialOracle
import CslibFrontier.Computability.Complexity.Classes.PH.LowHierarchy
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Init

/-!
# Oracle Basic Witnesses (Bennett-Gill, Partial Oracles, and Low/High Hierarchies)

Consolidated concrete witnesses for Bennett-Gill random oracles, partial oracle definiteness,
`AM` closure boundaries, and Schöning's low/high hierarchies in `NP`.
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

namespace CslibFrontierTests.LowHierarchy

open Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

private theorem singleton_true_mem_P : ({[true]} : Set (List Bool)) ∈ P encBits :=
  ⟨fun w => decide (w = [true]), by fun_prop, fun _ => by simp⟩

private theorem image_SAT_mem_HighP_zero : encCNF '' SAT ∈ HighP 0 :=
  mem_HighP_zero_iff_SAT_mem_PWithOracle.mpr
    ⟨image_SAT_mem_NP,
      (show PolyTimeReducible encCNF encBits SAT (encCNF '' SAT) from
        ⟨encCNF, by fun_prop, fun _ => by simp [encCNF.injective.eq_iff]⟩).mem_PWithOracle
        (mem_PWithOracle_self _)⟩

example : ({[true]} : Set (List Bool)) ∈ LowP 0 :=
  LowP_zero.symm ▸ singleton_true_mem_P

example : ({[true]} : Set (List Bool)) ∈ LowP 1 :=
  LowP_one.symm ▸ ⟨P_subset_NP singleton_true_mem_P, P_subset_coNP singleton_true_mem_P⟩

example : SigmaPWithOracle ({[true]} : Set (List Bool)) 2 encCNF = SigmaP 2 encCNF :=
  SigmaPWithOracle_eq_SigmaP_of_mem_LowP
    (NP_inter_SPARSE_subset_LowP_two
      ⟨P_subset_NP singleton_true_mem_P, (Set.finite_singleton [true]).mem_SPARSE⟩) encCNF

example : SigmaPWithOracle ({[true]} : Set (List Bool)) 3 encCNF = SigmaP 3 encCNF :=
  SigmaPWithOracle_eq_SigmaP_of_mem_LowP
    (NP_inter_PPolyOn_subset_LowP_three
      ⟨P_subset_NP singleton_true_mem_P, P_subset_PPolyOn singleton_true_mem_P⟩) encCNF

example : SigmaPWithOracle (encGraphIsomorphism '' GraphIsomorphism) 2 encCNF = SigmaP 2 encCNF :=
  SigmaPWithOracle_eq_SigmaP_of_mem_LowP image_GraphIsomorphism_mem_LowP_two encCNF

example (hPH : PH encBits ≠ SigmaP 2 encBits) :
    encGraphIsomorphism '' GraphIsomorphism ∉ HighP 2 := fun hHigh =>
  hPH (PH_eq_SigmaP_of_mem_LowP_inter_HighP ⟨image_GraphIsomorphism_mem_LowP_two, hHigh⟩ encBits)

example : SigmaPWithOracle (encCNF '' SAT) 1 encBits = SigmaP 2 encBits :=
  SigmaPWithOracle_eq_SigmaP_succ_of_mem_HighP le_rfl
    (HighP_mono (Nat.zero_le 1) image_SAT_mem_HighP_zero) encBits

example (hPH : PH encBits ≠ SigmaP 0 encBits) : encCNF '' SAT ∉ LowP 0 := fun hLow =>
  Set.disjoint_left.mp (disjoint_LowP_HighP_iff.mpr hPH) hLow image_SAT_mem_HighP_zero

example : (Set.univ : Set (List Bool)) ∈ AM encBits := by
  have h := mem_AM_of_forall_lt (enc := encBits) (N := fun _ => 0) (by fun_prop)
    (NP_subset_AM (P_subset_NP (empty_mem_P (enc := encProd encBits encUnary))))
  convert h using 1
  ext w
  simp

example : ({[true]} : Set (List Bool)) ∈ AM encBits := by
  convert union_mem_AM_of_mem_P singleton_true_mem_P
    (NP_subset_AM (P_subset_NP (empty_mem_P (enc := encBits)))) using 1
  simp

end CslibFrontierTests.LowHierarchy
