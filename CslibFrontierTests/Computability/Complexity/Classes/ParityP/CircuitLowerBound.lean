/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.ParityP.CircuitLowerBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic

/-!
# Client checks for `⊕P` circuit lower bounds (`ParityP.CircuitLowerBound`)

Strict `module` client witnesses exercising all six public theorems of
`CslibFrontier.Computability.Complexity.Classes.ParityP.CircuitLowerBound` on concrete encodings
(`encUnary`, `encBits`), concrete bounded-error relations, and fixed exponents.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.ParityP.CircuitLowerBound

open Filter Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

private theorem univ_mem_PPolyOn_prod :
    (Set.univ : Set (ℕ × List Bool)) ∈ PPolyOn (encProd encUnary encBits) :=
  ⟨⊤, PPoly.top_mem, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩

open Classical in
private theorem univ_decidesWithBoundedError :
    DecidesWithBoundedError encUnary 0
      (fun x : ℕ × List Bool => @decide (x ∈ Set.univ) (Classical.propDecidable _)) Set.univ := by
  intro a
  refine ⟨fun _ => ?_, fun h => (h trivial).elim⟩
  simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, Set.mem_univ, decide_true,
    Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Concrete witness for `BPOp_PPolyOn_subset_PPolyOn`: `Set.univ` over `encUnary` lies in
`BP·(P/poly)` and therefore in `PPolyOn encUnary`. -/
theorem univ_mem_PPolyOn_of_BPOp : (Set.univ : Set ℕ) ∈ PPolyOn encUnary :=
  BPOp_PPolyOn_subset_PPolyOn ⟨0, Set.univ, univ_mem_PPolyOn_prod, univ_decidesWithBoundedError⟩

/-- Concrete instantiation of `PH_subset_PPolyOn_of_ParityP_subset_PPolyOn` on `encUnary`,
transferring `⊕P ⊆ P/poly` to `NP encUnary ⊆ PPolyOn encUnary`. -/
theorem NP_subset_PPolyOn_of_ParityP_subset_PPolyOn (h : ParityP encBits ⊆ PPolyOn encBits) :
    NP encUnary ⊆ PPolyOn encUnary :=
  NP_subset_PH.trans (PH_subset_PPolyOn_of_ParityP_subset_PPolyOn h)

/-- Concrete instantiations of NW oracle derandomization and the `PH ⊆ ⊕P` collapse on `encUnary`
with `Decoder.unary` and `c = 2`. -/
theorem oracle_derandomization_and_PH_collapse {L_E : Language Bool}
    (hE : (L_E : Set (List Bool)) ∈ E encBits)
    (hard : ∀ᶠ n in atTop, IsAverageCaseHard (L_E.slice n) (2 ^ (n / 2)))
    (hPP : ParityP encBits ⊆ PPolyOn encBits) :
    (Set.univ : Set ℕ) ∈ PWithOracle (encProd encUnary encBits '' Set.univ) encUnary ∧
      NP encUnary ⊆ ParityP encUnary :=
  ⟨mem_PWithOracle_of_boundedError_of_mem_PPolyOn_of_isAverageCaseHard hE (by decide) hard
      univ_mem_PPolyOn_prod univ_decidesWithBoundedError,
    NP_subset_PH.trans
      (PH_subset_ParityP_of_isAverageCaseHard_of_ParityP_subset_PPolyOn hE (by decide) hard hPP
        Decoder.unary)⟩

/-- Fixed-polynomial `⊕P` lower bounds from average-case (`c = 2`, `k = 3`) and worst-case
(`γ = 1 / 2`, `k = 4`) exponential hardness in `E`. -/
theorem fixed_poly_lower_bound_checks {L₁ L₂ : Language Bool}
    (hE₁ : (L₁ : Set (List Bool)) ∈ E encBits)
    (hAvg : ∀ᶠ n in atTop, IsAverageCaseHard (L₁.slice n) (2 ^ (n / 2)))
    (hE₂ : (L₂ : Set (List Bool)) ∈ E encBits)
    (hWorst : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 2 : ℝ) * n) ≤ complexity interpretation (single (L₂.slice n))) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ ParityP encBits ∧
      ∀ c' : ℕ, L ∉ SIZE fun n => c' * (n + 1) ^ 3) ∧
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ ParityP encBits ∧
      ∀ c' : ℕ, L ∉ SIZE fun n => c' * (n + 1) ^ 4) :=
  ⟨exists_mem_ParityP_notMem_SIZE_of_isAverageCaseHard hE₁ (by decide) hAvg 3,
    exists_mem_ParityP_notMem_SIZE_of_eventually_two_pow_le_complexity hE₂ (by norm_num) hWorst 4⟩

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.CircuitLowerBound
