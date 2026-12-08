/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0

/-!
# Client and non-vacuity checks for Allender's `PP ⊄ DLOGTIME-uniform TC⁰`

Verifies ordinary-`import` usability and concrete positive/negative boundary witnesses for
`DLOGTIMEUniformTC0`, `directConnectionLanguage`, binary `encTC0DCLQuery`, `PEXP`, and
`CountingLevel`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AllenderTC0

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

/-! ### Non-vacuous `DLOGTIMEUniformTC0` and `directConnectionLanguage` witnesses -/

/-- `Language.ofSlices majority` lies in `DLOGTIMEUniformTC0` and escapes `AC0`. -/
example : Language.ofSlices majority ∈ DLOGTIMEUniformTC0 ∧
    Language.ofSlices majority ∉ AC0 :=
  ⟨majority_mem_DLOGTIMEUniformTC0, majority_notMem_AC0⟩

/-- Inclusions `DLOGTIMEUniformTC0 ⊆ TC0`, `⊆ NC 1`, and `⊆ PPoly` on `majority`. -/
example : Language.ofSlices majority ∈ TC0 ∧
    Language.ofSlices majority ∈ NC 1 ∧
    Language.ofSlices majority ∈ PPoly :=
  ⟨DLOGTIMEUniformTC0_subset_TC0 majority_mem_DLOGTIMEUniformTC0,
   DLOGTIMEUniformTC0_subset_NC_one majority_mem_DLOGTIMEUniformTC0,
   DLOGTIMEUniformTC0_subset_PPoly majority_mem_DLOGTIMEUniformTC0⟩

/-- Single-gate majority circuit family for concrete `directConnectionLanguage` boundary tests. -/
private def majFamily (n : ℕ) : Circuit Unbounded.extSignature n 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id

/-- Positive output-wire query (`tag = 0`): gate `0` has wire number `n`. -/
example : TC0DCLQuery.mk 0 5 5 0 0 ∈ directConnectionLanguage majFamily :=
  ⟨rfl, rfl, rfl⟩

/-- Negative output-wire query (`tag = 0`): wire `4` is an input wire, not the output. -/
example : TC0DCLQuery.mk 0 5 4 0 0 ∉ directConnectionLanguage majFamily := by
  rintro ⟨h, -, -⟩
  change (4 : ℕ) = 5 + 0 at h
  omega

/-- Positive gate-kind query (`tag = 1`): gate `0` has code `3` (`TC0GateKind.maj`). -/
example : TC0DCLQuery.mk 1 5 0 3 0 ∈ directConnectionLanguage majFamily :=
  ⟨Nat.zero_lt_one, rfl, rfl⟩

/-- Negative gate-kind query (`tag = 1`): out-of-range gate `g = 1` is rejected. -/
example : TC0DCLQuery.mk 1 5 1 3 0 ∉ directConnectionLanguage majFamily := by
  rintro ⟨hg, -, -⟩
  exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hg)

/-- Positive edge query (`tag = 2`): slot `2` of gate `0` reads input wire `2`. -/
example : TC0DCLQuery.mk 2 5 0 2 2 ∈ directConnectionLanguage majFamily :=
  ⟨Nat.zero_lt_one, by decide, rfl⟩

/-- Negative edge query (`tag = 2`): out-of-range slot `j = 5` (equal to fan-in `5`) is rejected. -/
example : TC0DCLQuery.mk 2 5 0 5 5 ∉ directConnectionLanguage majFamily := by
  rintro ⟨_, hj, _⟩
  exact lt_irrefl 5 hj

/-- Negative tag query (`tag = 3`): unknown tags are rejected. -/
example : TC0DCLQuery.mk 3 5 0 0 0 ∉ directConnectionLanguage majFamily :=
  fun h => h

/-- Binary encoding check: `inputLen = 1024` has logarithmic encoding length
(not unary `≥ 1024`). -/
example : (encTC0DCLQuery ⟨0, 1024, 1024, 0, 0⟩).length < 64 := by
  decide

/-! ### `PEXP` and `CountingLevel` witnesses -/

/-- Non-vacuous `PEXP` witnesses via `MAEXP_subset_PEXP`. -/
example : (∅ : Set (List Bool)) ∈ PEXP encBits ∧ (Set.univ : Set (List Bool)) ∈ PEXP encBits :=
  ⟨MAEXP_subset_PEXP (EXP_subset_MAEXP (P_subset_EXP empty_mem_P)),
   MAEXP_subset_PEXP (EXP_subset_MAEXP (P_subset_EXP univ_mem_P))⟩

/-- `CountingLevel` unpacking and collapse implication. -/
example (hPP : PP encBits ⊆ PPolyOn encBits) :
    (∅ : Set (List Bool)) ∈ CountingLevel 3 encBits ∧
    CountingLevel 3 encBits ⊆ PPolyOn encBits :=
  ⟨P_subset_CountingLevel 3 empty_mem_P,
   CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn hPP 3⟩

/-- Conditional simulation check (`PEXP` into `CountingLevel`). -/
example (h : PP encBits ⊆ DLOGTIMEUniformTC0) :
    ∃ d, (∅ : Set (List Bool)) ∈ CountingLevel d encBits :=
  exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0 h
    (MAEXP_subset_PEXP (EXP_subset_MAEXP (P_subset_EXP empty_mem_P)))

end CslibFrontierTests.AllenderTC0
