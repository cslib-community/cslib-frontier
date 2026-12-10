/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.TranscriptTree
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.DecisionTree.InnerProduct
import CslibFrontier.Foundations.Data.Code.Hadamard

/-!
# Size-activity, pending-bias finite-state, and strict-margin potential bounds

This module collects structural bounds and representations for weighted threshold programs from
[*Threshold Circuits as Decision Trees and Finite-State Programs*]
[ThresholdCircuitRepresentations2026]:

1. **Rectangle-density and inner-product activity bounds** (Theorem 3.2, Corollary 3.3, Section
   3.1): `|A| |B| ≤ M A^2` for rectangle-free functions, exact binomial-sum size-activity bounds
   for inner product modulo two, and their logarithmic and exponential rearrangements
   `m / 2 ≤ e * log₂ (exp 1 * q / e)` and `e / exp 1 * 2 ^ (m / (2 * e)) ≤ q`.
2. **Pending-bias finite-state simulation and input-summary bounds** (Sections 6 and 9): layered
   evolution `pendingBiasTrace`, state-space bounds for `pendingBiasStates`, input-summary row
   bounds (`card_rows_le_card_summaries`), and phased-access cut lower bounds for inner product.
3. **Unambiguous transcript cells and quadratic-potential unique-sink representations** (Sections
   10 and 11, Theorem 11.1): `StrictMarginProgram` cell partition (`inTranscriptCell_iff_eq_eval`),
   split-dominance and unique-extension ILP (`ilpValid_iff_eq_eval`), backwards priority weights
   `priority`, quadratic Boolean energy `energy`, and unique cube-face sinks
   (`isSinkOnFace_iff_eq_faceEval`, `sweep_eq_faceEval`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.gateThreshold`,
  `Cslib.Circuits.Boolean.WeightedThreshold.pendingBias`,
  `Cslib.Circuits.Boolean.WeightedThreshold.pendingBiasTrace`,
  `Cslib.Circuits.Boolean.WeightedThreshold.pendingBiasStates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.inputSummary`,
  `Cslib.Circuits.Boolean.WeightedThreshold.intSummary`: pending-bias states and input summaries.
* `Cslib.Circuits.Boolean.WeightedThreshold.boolSign`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram`: strict unit-margin programs,
  transcript cells, ILP constraints, quadratic energy, and face sinks.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.card_mul_le_mul_card_attainableTranscripts_sq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_mul_le_mul_sum_choose_sq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_attainableTranscripts_sq_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_sum_choose_sq_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_sum_choose_sq_of_circuit_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_sum_choose_gateActivity_sq_of_dotProduct`:
  rectangle-density and exact binomial-sum inner-product bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.inputActivity_pos_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.le_inputActivity_mul_logb_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.inputActivity_mul_rpow_le_card_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.le_gateActivity_mul_logb_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.gateActivity_mul_rpow_le_of_dotProduct`:
  logarithmic and exponential size-activity bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_eq_of_inputSummary_eq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.pendingBiasTrace_eq_pendingBias`,
  `Cslib.Circuits.Boolean.WeightedThreshold.eval_eq_decide_pendingBiasTrace`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_pendingBiasStates_le_two_pow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_pendingBiasStates_le_prod_intWeight`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_pendingBiasStates_le_pow_intWeight`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_pendingBiasStates_le_add_one_of_row_const`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_rows_le_card_summaries`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_summaries_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_pow_intSummary_of_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_rows_le_card_pendingBiasStates_of_phased`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_pendingBiasStates_of_phased_dotProduct`:
  pending-bias simulation and summary lower bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.inTranscriptCell_iff_eq_eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.existsUnique_inTranscriptCell`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.inTranscriptCell_iff_dominance`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.ilpValid_iff_eq_eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.existsUnique_ilpValid`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.sum_inTranscriptCell_ite`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.energy_update_true_sub_false`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.isSinkOnFace_iff_eq_faceEval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.existsUnique_isSinkOnFace`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.isSink_iff_eq_eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.sweep_eq_faceEval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.energy_sweep_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.StrictMarginProgram.priority_le_pow`:
  transcript-cell and quadratic-potential characterizations.

## References

* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Sections 3, 6, 9, 10, and 11]
  [ThresholdCircuitRepresentations2026]
-/

/-! ## Threshold gate activity for inner product and rectangle-free functions -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString

variable {n g : ℕ} {L R β ι : Type*} [Fintype ι]

/-- **General rectangle-density pattern bound** (Corollary 3.3): if every monochromatic
subrectangle of `A × B` under a fixed gate readout has area at most `M`, then
`|A| |B| ≤ M A^2`, where `A` is the number of attainable input-reading transcripts. -/
theorem card_mul_le_mul_card_attainableTranscripts_sq
    (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (A : Finset (L → Bool)) (B : Finset (R → Bool)) (hA : A.Nonempty) (hB : B.Nonempty)
    (readout : (Fin g → Bool) → β) {M : ℕ}
    (hM : ∀ (A' : Finset (L → Bool)), A' ⊆ A → ∀ (B' : Finset (R → Bool)), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B',
        readout (p.eval interpretation (inputOfSplit split x y)) = z) →
      A'.card * B'.card ≤ M) :
    A.card * B.card ≤ M * (attainableTranscripts p).card ^ 2 := by
  obtain ⟨t, ht, _, hl⟩ := exists_gate_readout_tree p split readout
  have htree := t.card_mul_le_mul_leafCount_sq A B hA hB (R := M) fun A' hA' B' hB' z hz =>
    hM A' hA' B' hB' z fun x hx y hy => (ht x y).symm.trans (hz x hx y hy)
  exact htree.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hl 2))

/-- **General rectangle-density activity bound** (Corollary 3.3) on input-reading gates. -/
theorem card_mul_le_mul_sum_choose_sq
    (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (A : Finset (L → Bool)) (B : Finset (R → Bool)) (hA : A.Nonempty) (hB : B.Nonempty)
    (readout : (Fin g → Bool) → β) {M : ℕ}
    (hM : ∀ (A' : Finset (L → Bool)), A' ⊆ A → ∀ (B' : Finset (R → Bool)), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B',
        readout (p.eval interpretation (inputOfSplit split x y)) = z) →
      A'.card * B'.card ≤ M) :
    A.card * B.card ≤
      M * (∑ j ∈ range (inputActivity p + 1), (inputGates p).card.choose j) ^ 2 :=
  (card_mul_le_mul_card_attainableTranscripts_sq p split A B hA hB readout hM).trans
    (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose p) 2))

/-- **General rectangle-density activity bound** on input-reading gates relative to any fixed
baseline `v`. -/
theorem card_mul_le_mul_sum_choose_inputActivityFrom_sq
    (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (v : inputGates p → Bool)
    (A : Finset (L → Bool)) (B : Finset (R → Bool)) (hA : A.Nonempty) (hB : B.Nonempty)
    (readout : (Fin g → Bool) → β) {M : ℕ}
    (hM : ∀ (A' : Finset (L → Bool)), A' ⊆ A → ∀ (B' : Finset (R → Bool)), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B',
        readout (p.eval interpretation (inputOfSplit split x y)) = z) →
      A'.card * B'.card ≤ M) :
    A.card * B.card ≤
      M * (∑ j ∈ range (inputActivityFrom p v + 1), (inputGates p).card.choose j) ^ 2 :=
  (card_mul_le_mul_card_attainableTranscripts_sq p split A B hA hB readout hM).trans
    (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose_inputActivityFrom p v) 2))

/-- **General rectangle-density activity bound** (Corollary 3.3) across all gates. -/
theorem card_mul_le_mul_sum_choose_gateActivity_sq
    (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (A : Finset (L → Bool)) (B : Finset (R → Bool)) (hA : A.Nonempty) (hB : B.Nonempty)
    (readout : (Fin g → Bool) → β) {M : ℕ}
    (hM : ∀ (A' : Finset (L → Bool)), A' ⊆ A → ∀ (B' : Finset (R → Bool)), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B',
        readout (p.eval interpretation (inputOfSplit split x y)) = z) →
      A'.card * B'.card ≤ M) :
    A.card * B.card ≤ M * (∑ j ∈ range (gateActivity p + 1), g.choose j) ^ 2 :=
  (card_mul_le_mul_card_attainableTranscripts_sq p split A B hA hB readout hM).trans
    (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose_gateActivity p) 2))

/-- **General rectangle-density activity bound** across all gates relative to any fixed baseline
`v`. -/
theorem card_mul_le_mul_sum_choose_gateActivityFrom_sq
    (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (v : Fin g → Bool)
    (A : Finset (L → Bool)) (B : Finset (R → Bool)) (hA : A.Nonempty) (hB : B.Nonempty)
    (readout : (Fin g → Bool) → β) {M : ℕ}
    (hM : ∀ (A' : Finset (L → Bool)), A' ⊆ A → ∀ (B' : Finset (R → Bool)), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B',
        readout (p.eval interpretation (inputOfSplit split x y)) = z) →
      A'.card * B'.card ≤ M) :
    A.card * B.card ≤ M * (∑ j ∈ range (gateActivityFrom p v + 1), g.choose j) ^ 2 :=
  (card_mul_le_mul_card_attainableTranscripts_sq p split A B hA hB readout hM).trans
    (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose_gateActivityFrom p v) 2))

/-- The square of the number of attainable input-reading transcripts is at least the size of
one side's Boolean cube whenever a fixed gate readout computes inner product. -/
theorem two_pow_le_card_attainableTranscripts_sq_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤ (attainableTranscripts p).card ^ 2 := by
  obtain ⟨t, ht, _, hl⟩ := exists_gate_readout_tree p split readout
  exact (t.two_pow_le_leafCount_sq_of_dotProduct fun x y => (ht x y).trans (h x y)).trans
    (Nat.pow_le_pow_left hl 2)

/-- Inner product forces the exact binomial sum at the program's input-reading activity to
have square at least `2 ^ m`, where `m` is the number of coordinates on either side. -/
theorem two_pow_le_sum_choose_sq_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤
      (∑ j ∈ range (inputActivity p + 1), (inputGates p).card.choose j) ^ 2 :=
  (two_pow_le_card_attainableTranscripts_sq_of_dotProduct p split readout h).trans
    (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose p) 2)

/-- A native single-output circuit computing inner product obeys the size-activity inequality
provided its output selects a gate. -/
theorem two_pow_le_sum_choose_sq_of_circuit_dotProduct
    (c : Circuit signature n 1) (split : Fin n ≃ ι ⊕ ι)
    (houtput : ∃ gate, c.outputs 0 = .gate gate)
    (h : ∀ x y, c.eval interpretation (inputOfSplit split x y) 0 = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤
      (∑ j ∈ range (inputActivity c.program + 1), (inputGates c.program).card.choose j) ^ 2 := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_le_sum_choose_sq_of_dotProduct c.program split (fun z => z gate)
  simpa only [Circuit.eval_of_output_eq_gate hgate] using h

/-- Inner product forces the binomial sum at total gate activity to have square at least
`2 ^ m`. All gates are counted, including unused gates and gates without direct inputs. -/
theorem two_pow_le_sum_choose_gateActivity_sq_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤ (∑ j ∈ range (gateActivity p + 1), g.choose j) ^ 2 :=
  (two_pow_le_card_attainableTranscripts_sq_of_dotProduct p split readout h).trans
    (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose_gateActivity p) 2)

/-- A native single-output inner-product circuit also obeys the bound using all gates,
provided its output selects a gate. -/
theorem two_pow_le_sum_choose_gateActivity_sq_of_circuit_dotProduct
    (c : Circuit signature n 1) (split : Fin n ≃ ι ⊕ ι)
    (houtput : ∃ gate, c.outputs 0 = .gate gate)
    (h : ∀ x y, c.eval interpretation (inputOfSplit split x y) 0 = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤
      (∑ j ∈ range (gateActivity c.program + 1), c.size.choose j) ^ 2 := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_le_sum_choose_gateActivity_sq_of_dotProduct c.program split (fun z => z gate)
  simpa only [Circuit.eval_of_output_eq_gate hgate] using h

/-- Inner product forces the binomial sum at the program's shifted-baseline input-reading activity
around any fixed baseline `v` to have square at least `2 ^ m`. -/
theorem two_pow_le_sum_choose_inputActivityFrom_sq_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (v : inputGates p → Bool) (readout : (Fin g → Bool) → Bool)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤
      (∑ j ∈ range (inputActivityFrom p v + 1), (inputGates p).card.choose j) ^ 2 :=
  (two_pow_le_card_attainableTranscripts_sq_of_dotProduct p split readout h).trans
    (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose_inputActivityFrom p v) 2)

/-- Inner product forces the binomial sum at the program's shifted-baseline total gate activity
around any fixed baseline `v` to have square at least `2 ^ m`. -/
theorem two_pow_le_sum_choose_gateActivityFrom_sq_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (v : Fin g → Bool) (readout : (Fin g → Bool) → Bool)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    2 ^ Fintype.card ι ≤
      (∑ j ∈ range (gateActivityFrom p v + 1), g.choose j) ^ 2 :=
  (two_pow_le_card_attainableTranscripts_sq_of_dotProduct p split readout h).trans
    (Nat.pow_le_pow_left (card_attainableTranscripts_le_sum_choose_gateActivityFrom p v) 2)

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Logarithmic size-activity bounds for inner product -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString

variable {n g : ℕ} {ι : Type*} [Fintype ι]

/-- Computing positive-dimensional inner product requires positive input-reading activity. -/
theorem inputActivity_pos_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    0 < inputActivity p := by
  by_contra he
  have he0 : inputActivity p = 0 := by omega
  have hsum := two_pow_le_sum_choose_sq_of_dotProduct p split readout h
  have hle : 2 ^ Fintype.card ι ≤ 1 := by simpa [he0] using hsum
  exact (not_le_of_gt (Nat.one_lt_two_pow hm.ne')) hle

/-- The input-reading activity and gate count obey the logarithmic size-activity bound
for positive input dimension. -/
theorem le_inputActivity_mul_logb_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    (Fintype.card ι : ℝ) / 2 ≤
      inputActivity p * Real.logb 2 (Real.exp 1 * (inputGates p).card / inputActivity p) :=
  le_mul_logb_of_two_pow_le_sum_choose_sq (inputActivity_pos_of_dotProduct p split readout hm h)
    (inputActivity_le_card p) (two_pow_le_sum_choose_sq_of_dotProduct p split readout h)

/-- Inner product on positive dimension requires at least `e / exp 1 * 2 ^ (m / (2 * e))`
input-reading gates. -/
theorem inputActivity_mul_rpow_le_card_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    inputActivity p / Real.exp 1 *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / (2 * inputActivity p)) ≤ (inputGates p).card :=
  mul_rpow_le_of_two_pow_le_sum_choose_sq (inputActivity_pos_of_dotProduct p split readout hm h)
    (inputActivity_le_card p) (two_pow_le_sum_choose_sq_of_dotProduct p split readout h)

/-- The logarithmic size-activity bound for a native single-output circuit with a gate output
on positive input dimension. -/
theorem le_inputActivity_mul_logb_of_circuit_dotProduct
    (c : Circuit signature n 1) (split : Fin n ≃ ι ⊕ ι)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, c.eval interpretation (inputOfSplit split x y) 0 = x ⬝ᵥ y) :
    (Fintype.card ι : ℝ) / 2 ≤ inputActivity c.program *
      Real.logb 2 (Real.exp 1 * (inputGates c.program).card / inputActivity c.program) := by
  obtain ⟨gate, hgate⟩ := houtput
  exact le_inputActivity_mul_logb_of_dotProduct c.program split (fun z => z gate) hm
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using h)

/-- The rearranged input-reading-gate lower bound for a circuit with a gate output
on positive input dimension. -/
theorem inputActivity_mul_rpow_le_card_of_circuit_dotProduct
    (c : Circuit signature n 1) (split : Fin n ≃ ι ⊕ ι)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, c.eval interpretation (inputOfSplit split x y) 0 = x ⬝ᵥ y) :
    inputActivity c.program / Real.exp 1 *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / (2 * inputActivity c.program)) ≤
        (inputGates c.program).card := by
  obtain ⟨gate, hgate⟩ := houtput
  exact inputActivity_mul_rpow_le_card_of_dotProduct c.program split (fun z => z gate) hm
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using h)

/-- The maximum activity across all gates obeys the logarithmic size-activity bound
for positive input dimension. -/
theorem le_gateActivity_mul_logb_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    (Fintype.card ι : ℝ) / 2 ≤
      gateActivity p * Real.logb 2 (Real.exp 1 * g / gateActivity p) :=
  le_mul_logb_of_two_pow_le_sum_choose_sq
    ((inputActivity_pos_of_dotProduct p split readout hm h).trans_le
      (inputActivity_le_gateActivity p))
    (gateActivity_le p) (two_pow_le_sum_choose_gateActivity_sq_of_dotProduct p split readout h)

/-- Inner product on positive dimension requires at least `e / exp 1 * 2 ^ (m / (2 * e))` gates
at total activity `e`. -/
theorem gateActivity_mul_rpow_le_of_dotProduct
    (p : Program signature n g) (split : Fin n ≃ ι ⊕ ι)
    (readout : (Fin g → Bool) → Bool) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) :
    gateActivity p / Real.exp 1 *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / (2 * gateActivity p)) ≤ g :=
  mul_rpow_le_of_two_pow_le_sum_choose_sq
    ((inputActivity_pos_of_dotProduct p split readout hm h).trans_le
      (inputActivity_le_gateActivity p))
    (gateActivity_le p) (two_pow_le_sum_choose_gateActivity_sq_of_dotProduct p split readout h)

/-- The total-gate logarithmic bound for a native single-output circuit with a gate output
on positive input dimension. -/
theorem le_gateActivity_mul_logb_of_circuit_dotProduct
    (c : Circuit signature n 1) (split : Fin n ≃ ι ⊕ ι)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, c.eval interpretation (inputOfSplit split x y) 0 = x ⬝ᵥ y) :
    (Fintype.card ι : ℝ) / 2 ≤
      gateActivity c.program * Real.logb 2 (Real.exp 1 * c.size / gateActivity c.program) := by
  obtain ⟨gate, hgate⟩ := houtput
  exact le_gateActivity_mul_logb_of_dotProduct c.program split (fun z => z gate) hm
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using h)

/-- The rearranged total-gate lower bound for a circuit with a gate output
on positive input dimension. -/
theorem gateActivity_mul_rpow_le_of_circuit_dotProduct
    (c : Circuit signature n 1) (split : Fin n ≃ ι ⊕ ι)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (hm : 0 < Fintype.card ι)
    (h : ∀ x y, c.eval interpretation (inputOfSplit split x y) 0 = x ⬝ᵥ y) :
    gateActivity c.program / Real.exp 1 *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / (2 * gateActivity c.program)) ≤ c.size := by
  obtain ⟨gate, hgate⟩ := houtput
  exact gateActivity_mul_rpow_le_of_dotProduct c.program split (fun z => z gate) hm
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using h)

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Pending-bias state simulation and input-summary lower bounds -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString

variable {n g : ℕ}

/-! ### Helper lemmas for finite-image and integer-box cardinality bounds -/

private theorem card_image_le_of_factorsThrough {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] (f : α → γ) (g : α → β) (hfg : ∀ x y, g x = g y → f x = f y) :
    (univ.image f).card ≤ Fintype.card β := by
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun c : univ.image f => g (mem_image.mp c.property).choose)
    fun c₁ c₂ h => Subtype.ext ?_
  rw [← (mem_image.mp c₁.property).choose_spec.2, ← (mem_image.mp c₂.property).choose_spec.2]
  exact hfg _ _ h

private theorem card_image_le_card_image_of_factorsThrough {α β γ : Type*} [Fintype α]
    [DecidableEq β] [DecidableEq γ] (f : α → γ) (g : α → β)
    (hfg : ∀ x y, g x = g y → f x = f y) :
    (univ.image f).card ≤ (univ.image g).card := by
  rw [← Fintype.card_coe (univ.image f), ← Fintype.card_coe (univ.image g)]
  refine Fintype.card_le_of_injective
    (fun c : univ.image f => ⟨g (mem_image.mp c.property).choose, mem_image_of_mem g (mem_univ _)⟩)
    fun c₁ c₂ h => Subtype.ext ?_
  rw [← (mem_image.mp c₁.property).choose_spec.2, ← (mem_image.mp c₂.property).choose_spec.2]
  exact hfg _ _ (Subtype.mk.inj h)

private def shiftedIntTerm (z : ℤ) (b : Bool) : ℕ :=
  if 0 ≤ z then z.natAbs * b.toNat else z.natAbs * (1 - b.toNat)

private theorem shiftedIntTerm_le_natAbs (z : ℤ) (b : Bool) :
    shiftedIntTerm z b ≤ z.natAbs := by
  unfold shiftedIntTerm
  cases b <;> split_ifs <;> simp

private theorem coe_shiftedIntTerm (z : ℤ) (b : Bool) :
    (shiftedIntTerm z b : ℤ) = z * b.toNat + if 0 ≤ z then 0 else -z := by
  unfold shiftedIntTerm
  cases b <;> split_ifs <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_mul] <;> omega

private def shiftedIntSum {ι : Type*} [Fintype ι] (w : ι → ℤ) (u : ι → Bool) :
    Fin (1 + ∑ j : ι, (w j).natAbs) :=
  ⟨∑ j : ι, shiftedIntTerm (w j) (u j), by
    have hle : (∑ j : ι, shiftedIntTerm (w j) (u j)) ≤ ∑ j : ι, (w j).natAbs :=
      sum_le_sum fun j _ => shiftedIntTerm_le_natAbs (w j) (u j)
    omega⟩

private theorem sum_int_eq_of_shiftedIntSum_eq {ι : Type*} [Fintype ι] (w : ι → ℤ)
    {u v : ι → Bool} (h : shiftedIntSum w u = shiftedIntSum w v) :
    (∑ j : ι, w j * (u j).toNat) = ∑ j : ι, w j * (v j).toNat := by
  have hval : (∑ j : ι, (shiftedIntTerm (w j) (u j) : ℤ)) =
      ∑ j : ι, (shiftedIntTerm (w j) (v j) : ℤ) := by
    exact_mod_cast congrArg Fin.val h
  simp only [coe_shiftedIntTerm, sum_add_distrib] at hval
  linarith

/-! ### Section 6: Pending-bias state simulation and state-set bounds -/

/-- The threshold of a gate in a weighted threshold program. -/
def gateThreshold (p : Program signature n g) (gate : Fin g) : ℝ :=
  (p.lines gate).op.threshold

/-- At cut `k`, the pending internal bias accumulated at future gate `k + i` from the first
`k` gate outputs `u : Fin k → Bool`. -/
def pendingBias (p : Program signature n g) (k : ℕ) (u : Fin k → Bool)
    (i : Fin (g - k)) : ℝ :=
  have := i.isLt
  ∑ j : Fin k, gateWeight p ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ * (u j).toNat

/-- At cut `0`, the pending internal bias is identically zero. -/
@[simp]
theorem pendingBias_zero (p : Program signature n g) (u : Fin 0 → Bool) (i : Fin (g - 0)) :
    pendingBias p 0 u i = 0 := by
  simp [pendingBias]

/-- Stepping from cut `k` to cut `k + 1` shifts the remaining-gate index by one and adds the new
gate's internal-weight contribution. -/
theorem pendingBias_succ (p : Program signature n g) (k : ℕ) (u : Fin (k + 1) → Bool)
    (i : Fin (g - (k + 1))) :
    have := i.isLt
    pendingBias p (k + 1) u i =
      pendingBias p k (fun j => u j.castSucc) ⟨i.val + 1, by omega⟩ +
        gateWeight p ⟨k + 1 + i.val, by omega⟩ ⟨k, by omega⟩ * (u (Fin.last k)).toNat := by
  have := i.isLt
  unfold pendingBias
  rw [Fin.sum_univ_castSucc]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hidx : (⟨k + 1 + i.val, by omega⟩ : Fin g) = ⟨k + (i.val + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  rfl

/-- The output of `gate` is determined by its direct input-weighted sum and the first coordinate of
the pending-bias vector at cut `gate.val`. -/
theorem eval_eq_decide_pendingBias (p : Program signature n g) (x : Fin n → Bool) (gate : Fin g) :
    p.eval interpretation x gate = decide (gateThreshold p gate ≤
      (∑ a : Fin n, inputWeight p gate a * (x a).toNat) +
        pendingBias p gate.val
          (fun j : Fin gate.val => p.eval interpretation x ⟨j.val, by omega⟩)
          ⟨0, by omega⟩) := by
  have hfilter : (∑ j : Fin g, gateWeight p gate j * (p.eval interpretation x j).toNat) =
      ∑ j ∈ univ.filter (· < gate), gateWeight p gate j * (p.eval interpretation x j).toNat :=
    (sum_subset (filter_subset _ _) fun j _ hj => by
      rw [gateWeight_eq_zero_of_le p gate j
        (le_of_not_gt fun hlt => hj (mem_filter.mpr ⟨mem_univ _, hlt⟩)), zero_mul]).symm
  have hbij : pendingBias p gate.val
      (fun j : Fin gate.val => p.eval interpretation x ⟨j.val, by omega⟩) ⟨0, by omega⟩ =
      ∑ j ∈ univ.filter (· < gate), gateWeight p gate j * (p.eval interpretation x j).toNat := by
    rw [pendingBias]
    rw [sum_subtype (p := fun j : Fin g => j.val < gate.val) _
      (fun _ => by simp only [mem_filter, mem_univ, true_and]; rfl)]
    refine Fintype.sum_equiv (Fin.castLEquiv gate.isLt.le) _ _ fun j => ?_
    rw [show (⟨gate.val + 0, by omega⟩ : Fin g) = gate from Fin.ext (Nat.add_zero gate.val)]
    rfl
  rw [eval_gate_eq, gateThreshold, hfilter, hbij]

/-- The layered pending-bias state evolution along the gates of `p` on input `x`. -/
noncomputable def pendingBiasTrace (p : Program signature n g) (x : Fin n → Bool) :
    (k : ℕ) → Fin (g - k) → ℝ
  | 0, _ => 0
  | k + 1, i =>
    have := i.isLt
    have hk : k < g := by omega
    pendingBiasTrace p x k ⟨i.val + 1, by omega⟩ +
      gateWeight p ⟨k + 1 + i.val, by omega⟩ ⟨k, hk⟩ *
        (decide (gateThreshold p ⟨k, hk⟩ ≤
          (∑ a : Fin n, inputWeight p ⟨k, hk⟩ a * (x a).toNat) +
            pendingBiasTrace p x k ⟨0, by omega⟩)).toNat

/-- **Theorem 6.1 (Pending-bias state simulation).** At every layer `k`, the recursively updated
state `pendingBiasTrace p x k` equals the syntactic pending-bias vector of the actual gate prefix
evaluated on `x`. -/
theorem pendingBiasTrace_eq_pendingBias (p : Program signature n g) (x : Fin n → Bool) (k : ℕ) :
    pendingBiasTrace p x k =
      pendingBias p k (fun j : Fin k =>
        if hj : j.val < g then p.eval interpretation x ⟨j.val, hj⟩ else false) := by
  induction k with
  | zero =>
    funext i
    simp [pendingBiasTrace]
  | succ k ih =>
    funext i
    have := i.isLt
    have hk : k < g := by omega
    rw [pendingBiasTrace, pendingBias_succ, ih]
    dsimp only
    congr 1
    have hprefix : (fun j : Fin k =>
        if hj : j.val < g then p.eval interpretation x ⟨j.val, hj⟩ else false) =
        fun j : Fin k => p.eval interpretation x ⟨j.val, by omega⟩ :=
      funext fun j => by simp only [show j.val < g by omega, ↓reduceDIte]
    rw [hprefix, ← eval_eq_decide_pendingBias p x ⟨k, hk⟩]
    simp only [Fin.val_last, hk, ↓reduceDIte]

/-- **Theorem 6.1 (Pending-bias query rule).** Each gate's evaluation is a single linear threshold
query on `x` shifted by the first coordinate of the recursive pending-bias state. -/
theorem eval_eq_decide_pendingBiasTrace (p : Program signature n g) (x : Fin n → Bool)
    (gate : Fin g) :
    p.eval interpretation x gate = decide (gateThreshold p gate ≤
      (∑ a : Fin n, inputWeight p gate a * (x a).toNat) +
        pendingBiasTrace p x gate.val ⟨0, by omega⟩) := by
  rw [eval_eq_decide_pendingBias, pendingBiasTrace_eq_pendingBias]
  congr 4
  exact funext fun j => by simp only [show j.val < g by omega, ↓reduceDIte]

/-- The syntactic set of pending-bias states at cut `k`, ranging over all Boolean prefixes
`u : Fin k → Bool`. -/
noncomputable def pendingBiasStates (p : Program signature n g) (k : ℕ) :
    Finset (Fin (g - k) → ℝ) :=
  open scoped Classical in
  univ.image (pendingBias p k)

/-- Every Boolean prefix produces a state in `pendingBiasStates p k`. -/
theorem pendingBias_mem_pendingBiasStates (p : Program signature n g) (k : ℕ)
    (u : Fin k → Bool) :
    pendingBias p k u ∈ pendingBiasStates p k := by
  classical
  exact mem_image_of_mem _ (mem_univ u)

/-- The reachable state `pendingBiasTrace p x k` belongs to `pendingBiasStates p k`. -/
theorem pendingBiasTrace_mem_pendingBiasStates (p : Program signature n g) (x : Fin n → Bool)
    (k : ℕ) :
    pendingBiasTrace p x k ∈ pendingBiasStates p k := by
  rw [pendingBiasTrace_eq_pendingBias]
  exact pendingBias_mem_pendingBiasStates p k _

/-- At cut `k`, there are at most `2 ^ k` pending-bias states. -/
theorem card_pendingBiasStates_le_two_pow (p : Program signature n g) (k : ℕ) :
    (pendingBiasStates p k).card ≤ 2 ^ k := by
  classical
  simpa [pendingBiasStates] using card_image_le (f := pendingBias p k) (s := univ)

/-- **Section 6.1 (Integer-weight box bound for pending-bias states).** If a subset `rows` of
remaining gates determines the entire pending-bias vector at cut `k`, and the internal weights into
`rows` from the first `k` gates are integers `w i j`, then the number of pending-bias states is at
most `∏ i ∈ rows, (1 + ∑ j : Fin k, (w i j).natAbs)`. -/
theorem card_pendingBiasStates_le_prod_intWeight (p : Program signature n g) (k : ℕ)
    (rows : Finset (Fin (g - k)))
    (hrows : ∀ u v : Fin k → Bool,
      (∀ i ∈ rows, pendingBias p k u i = pendingBias p k v i) →
        pendingBias p k u = pendingBias p k v)
    (w : Fin (g - k) → Fin k → ℤ)
    (hw : ∀ i ∈ rows, ∀ j : Fin k,
      gateWeight p ⟨k + i.val, by omega⟩ ⟨j.val, by have := i.isLt; omega⟩ = w i j) :
    (pendingBiasStates p k).card ≤ ∏ i ∈ rows, (1 + ∑ j : Fin k, (w i j).natAbs) := by
  classical
  have hle := card_image_le_of_factorsThrough (pendingBias p k)
    (fun (u : Fin k → Bool) (i : rows) => shiftedIntSum (w i.val) u) fun u v huv =>
    hrows u v fun i hi => by
      have hrow (x : Fin k → Bool) :
          pendingBias p k x i = (∑ j : Fin k, w i j * (x j).toNat : ℤ) := by
        unfold pendingBias
        push_cast
        exact sum_congr rfl fun j _ => by rw [hw i hi j]
      rw [hrow u, hrow v]
      exact_mod_cast sum_int_eq_of_shiftedIntSum_eq (w i) (congrFun huv ⟨i, hi⟩)
  simp only [Fintype.card_pi, Fintype.card_fin] at hle
  rwa [← prod_attach rows (fun i => 1 + ∑ j : Fin k, (w i j).natAbs)]

/-- **Section 6.1, equation (9) (Rank-precision bound for pending-bias states).** Under the
hypotheses of `card_pendingBiasStates_le_prod_intWeight`, if every selected integer internal weight
has magnitude at most `W`, then `(pendingBiasStates p k).card ≤ (1 + k * W) ^ rows.card`. -/
theorem card_pendingBiasStates_le_pow_intWeight (p : Program signature n g) (k W : ℕ)
    (rows : Finset (Fin (g - k)))
    (hrows : ∀ u v : Fin k → Bool,
      (∀ i ∈ rows, pendingBias p k u i = pendingBias p k v i) →
        pendingBias p k u = pendingBias p k v)
    (w : Fin (g - k) → Fin k → ℤ)
    (hw : ∀ i ∈ rows, ∀ j : Fin k,
      gateWeight p ⟨k + i.val, by omega⟩ ⟨j.val, by have := i.isLt; omega⟩ = w i j)
    (hW : ∀ i ∈ rows, ∀ j : Fin k, (w i j).natAbs ≤ W) :
    (pendingBiasStates p k).card ≤ (1 + k * W) ^ rows.card := by
  refine (card_pendingBiasStates_le_prod_intWeight p k rows hrows w hw).trans ?_
  calc
    (∏ i ∈ rows, (1 + ∑ j : Fin k, (w i j).natAbs)) ≤ ∏ _i ∈ rows, (1 + k * W) := by
      refine prod_le_prod fun i hi => ?_
      have hsum : (∑ j : Fin k, (w i j).natAbs) ≤ k * W := by
        simpa using sum_le_card_nsmul univ (fun j : Fin k => (w i j).natAbs) W fun j _ => hW i hi j
      omega
    _ = (1 + k * W) ^ rows.card := by simp

/-- **Section 6.1 (Row-constant internal weights).** If every future gate `k + i` assigns a
single weight `β i` to all `k` earlier gates, the pending-bias state depends only on the Hamming
weight of the prefix and has at most `k + 1` values. -/
theorem card_pendingBiasStates_le_add_one_of_row_const (p : Program signature n g) (k : ℕ)
    (β : Fin (g - k) → ℝ)
    (hβ : ∀ (i : Fin (g - k)) (j : Fin k),
      gateWeight p ⟨k + i.val, by omega⟩ ⟨j.val, by have := i.isLt; omega⟩ = β i) :
    (pendingBiasStates p k).card ≤ k + 1 := by
  classical
  have hweight (u : Fin k → Bool) : (∑ j : Fin k, (u j).toNat) < k + 1 := by
    have hle : (∑ j : Fin k, (u j).toNat) ≤ k * 1 := by
      simpa using sum_le_card_nsmul univ (fun j : Fin k => (u j).toNat) 1
        fun j _ => Bool.toNat_le (u j)
    omega
  simpa [pendingBiasStates] using card_image_le_of_factorsThrough (pendingBias p k)
    (fun u : Fin k → Bool => (⟨∑ j : Fin k, (u j).toNat, hweight u⟩ : Fin (k + 1)))
    fun u v huv => funext fun i => by
      simp only [pendingBias, hβ i, ← mul_sum, ← Nat.cast_sum]
      rw [show (∑ j, (u j).toNat) = ∑ j, (v j).toNat from congrArg Fin.val huv]

/-! ### Section 9: Input summaries and phased-access cut lower bounds -/

/-- The direct input-weighted sum at each gate of `p` on input `x`. -/
def inputSummary (p : Program signature n g) (x : Fin n → Bool) (gate : Fin g) : ℝ :=
  ∑ a : Fin n, inputWeight p gate a * (x a).toNat

/-- Agreement of direct input summaries on all gates below `b` forces agreement of gate evaluations
below `b`. -/
theorem eval_eq_of_inputSummary_eq_lt (p : Program signature n g) {x y : Fin n → Bool} (b : ℕ)
    (h : ∀ gate : Fin g, gate.val < b → inputSummary p x gate = inputSummary p y gate) :
    ∀ gate : Fin g, gate.val < b →
      p.eval interpretation x gate = p.eval interpretation y gate := by
  induction b with
  | zero =>
    intro _ hgate
    omega
  | succ b ih =>
    intro gate hgate
    rw [eval_gate_eq p x gate, eval_gate_eq p y gate,
      show (∑ i, inputWeight p gate i * (x i).toNat) =
        ∑ i, inputWeight p gate i * (y i).toNat from h gate hgate,
      sum_mul_toNat_congr_of_lt (gateWeight_eq_zero_of_le p gate)
        fun prior _ => ih (fun j hj => h j (by omega)) prior (by omega)]

/-- Equal direct input summaries produce identical complete gate valuations. -/
theorem eval_eq_of_inputSummary_eq (p : Program signature n g) {x y : Fin n → Bool}
    (h : inputSummary p x = inputSummary p y) :
    p.eval interpretation x = p.eval interpretation y :=
  funext fun gate =>
    eval_eq_of_inputSummary_eq_lt p g (fun j _ => congrFun h j) gate gate.isLt

/-- If `summary x` determines the direct input summary of `enc x y` for every `y`, then equal
summaries force identical row functions `f x₁ = f x₂`. -/
private theorem f_eq_of_summary_eq {X Y α : Type*} (p : Program signature n g)
    (enc : X → Y → (Fin n → Bool)) (readout : (Fin g → Bool) → Bool) (f : X → Y → Bool)
    (summary : X → α)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = f x y)
    (hsum : ∀ x₁ x₂ y, summary x₁ = summary x₂ →
      inputSummary p (enc x₁ y) = inputSummary p (enc x₂ y))
    {x₁ x₂ : X} (h : summary x₁ = summary x₂) :
    f x₁ = f x₂ := by
  funext y
  rw [← hcomp x₁ y, ← hcomp x₂ y, eval_eq_of_inputSummary_eq p (hsum x₁ x₂ y h)]

/-- **Proposition 9.1 (Distinct communication rows force distinct input summaries).** If `f` is
computed by a threshold program `p` via `enc` and `readout`, any summary of the left input `X` that
determines `inputSummary p (enc x y)` for every `y` takes at least as many values as there are
distinct rows of `f`. -/
theorem card_rows_le_card_summaries {X Y α : Type*} [Fintype X] [DecidableEq (Y → Bool)]
    [DecidableEq α] (p : Program signature n g) (enc : X → Y → (Fin n → Bool))
    (readout : (Fin g → Bool) → Bool) (f : X → Y → Bool) (summary : X → α)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = f x y)
    (hsum : ∀ x₁ x₂ y, summary x₁ = summary x₂ →
      inputSummary p (enc x₁ y) = inputSummary p (enc x₂ y)) :
    (univ.image f).card ≤ (univ.image summary).card :=
  card_image_le_card_image_of_factorsThrough f summary fun _ _ h =>
    f_eq_of_summary_eq p enc readout f summary hcomp hsum h

/-- **Proposition 9.1 (Inner-product input-summary lower bound).** Any summary of `x : ι → Bool`
that determines the direct input weights of a threshold program computing `x ⬝ᵥ y` has at least
`2 ^ Fintype.card ι` distinct values. -/
theorem two_pow_le_card_summaries_of_dotProduct {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (p : Program signature n g)
    (enc : (ι → Bool) → (ι → Bool) → (Fin n → Bool))
    (readout : (Fin g → Bool) → Bool) (summary : (ι → Bool) → α)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = x ⬝ᵥ y)
    (hsum : ∀ x₁ x₂ y, summary x₁ = summary x₂ →
      inputSummary p (enc x₁ y) = inputSummary p (enc x₂ y)) :
    2 ^ Fintype.card ι ≤ (univ.image summary).card := by
  classical
  have hcard : (univ.image (hadamardCode (ι := ι))).card = 2 ^ Fintype.card ι := by
    rw [card_image_of_injective _ hadamardCode_injective, card_univ, Fintype.card_fun,
      Fintype.card_bool]
  rw [← hcard]
  exact card_rows_le_card_summaries p enc readout hadamardCode summary hcomp hsum

/-- The integer linear summary `u ↦ R u` of a Boolean input `u : ι → Bool` by an integer matrix
`R : Fin r → ι → ℤ`. -/
def intSummary {ι : Type*} [Fintype ι] {r : ℕ} (R : Fin r → ι → ℤ) (u : ι → Bool) :
    Fin r → ℤ :=
  fun a => ∑ i : ι, R a i * (u i).toNat

/-- Each row `a` of `intSummary R` takes at most `1 + ∑ i, (R a i).natAbs` values on the Boolean
cube. -/
private theorem card_intSummary_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (R : Fin r → ι → ℤ) :
    (univ.image (intSummary R)).card ≤ ∏ a : Fin r, (1 + ∑ i : ι, (R a i).natAbs) := by
  have hle := card_image_le_of_factorsThrough (intSummary R)
    (fun (u : ι → Bool) (a : Fin r) => shiftedIntSum (R a) u) ?_
  · simpa [Fintype.card_pi, Fintype.card_fin] using hle
  · intro u v huv
    funext a
    exact sum_int_eq_of_shiftedIntSum_eq (R a) (congrFun huv a)

/-- If all entries of `R : Fin r → ι → ℤ` have magnitude at most `W`, then `intSummary R` takes at
most `(1 + Fintype.card ι * W) ^ r` values on the Boolean cube. -/
theorem card_intSummary_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {r W : ℕ}
    (R : Fin r → ι → ℤ) (hW : ∀ a i, (R a i).natAbs ≤ W) :
    (univ.image (intSummary R)).card ≤ (1 + Fintype.card ι * W) ^ r := by
  refine (card_intSummary_le_prod R).trans ?_
  calc
    (∏ a : Fin r, (1 + ∑ i : ι, (R a i).natAbs)) ≤ ∏ _a : Fin r, (1 + Fintype.card ι * W) := by
      refine prod_le_prod fun a _ => ?_
      have hsum : (∑ i : ι, (R a i).natAbs) ≤ Fintype.card ι * W := by
        simpa using sum_le_card_nsmul univ (fun i : ι => (R a i).natAbs) W fun i _ => hW a i
      omega
    _ = (1 + Fintype.card ι * W) ^ r := by simp

/-- **Proposition 9.1 (Integer summary product bound for inner product).** If an integer matrix
`R : Fin r → ι → ℤ` determines the direct input weights of a threshold program computing
`x ⬝ᵥ y`, the product of its row ranges is at least `2 ^ Fintype.card ι`. -/
theorem two_pow_le_prod_intSummary_of_dotProduct {ι : Type*} [Fintype ι] {r : ℕ}
    (p : Program signature n g) (enc : (ι → Bool) → (ι → Bool) → (Fin n → Bool))
    (readout : (Fin g → Bool) → Bool) (R : Fin r → ι → ℤ)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = x ⬝ᵥ y)
    (hsum : ∀ x₁ x₂ y, intSummary R x₁ = intSummary R x₂ →
      inputSummary p (enc x₁ y) = inputSummary p (enc x₂ y)) :
    2 ^ Fintype.card ι ≤ ∏ a : Fin r, (1 + ∑ i : ι, (R a i).natAbs) := by
  classical
  exact (two_pow_le_card_summaries_of_dotProduct p enc readout (intSummary R) hcomp hsum).trans
    (card_intSummary_le_prod R)

/-- **Proposition 9.1, equation (20) (Rank-precision bound for inner product).** If an integer
matrix `R : Fin r → ι → ℤ` with entries bounded in magnitude by `W` determines the direct input
weights of a threshold program computing `x ⬝ᵥ y`, then
`2 ^ Fintype.card ι ≤ (1 + Fintype.card ι * W) ^ r`. -/
theorem two_pow_le_pow_intSummary_of_dotProduct {ι : Type*} [Fintype ι] {r W : ℕ}
    (p : Program signature n g) (enc : (ι → Bool) → (ι → Bool) → (Fin n → Bool))
    (readout : (Fin g → Bool) → Bool) (R : Fin r → ι → ℤ)
    (hW : ∀ a i, (R a i).natAbs ≤ W)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = x ⬝ᵥ y)
    (hsum : ∀ x₁ x₂ y, intSummary R x₁ = intSummary R x₂ →
      inputSummary p (enc x₁ y) = inputSummary p (enc x₂ y)) :
    2 ^ Fintype.card ι ≤ (1 + Fintype.card ι * W) ^ r := by
  classical
  exact (two_pow_le_card_summaries_of_dotProduct p enc readout (intSummary R) hcomp hsum).trans
    (card_intSummary_le_pow R hW)

private theorem pendingBiasTrace_add_eq_of_pendingBiasTrace_eq (p : Program signature n g)
    {z₁ z₂ : Fin n → Bool} (k : ℕ)
    (hinit : pendingBiasTrace p z₁ k = pendingBiasTrace p z₂ k)
    (hsuff : ∀ (i : Fin (g - k)),
      inputSummary p z₁ ⟨k + i.val, by omega⟩ = inputSummary p z₂ ⟨k + i.val, by omega⟩) :
    ∀ d : ℕ, pendingBiasTrace p z₁ (k + d) = pendingBiasTrace p z₂ (k + d) := by
  intro d
  induction d with
  | zero => simpa using hinit
  | succ d ih =>
    funext i
    have := i.isLt
    have hkd : k + d < g := by omega
    have hin : inputSummary p z₁ ⟨k + d, hkd⟩ = inputSummary p z₂ ⟨k + d, hkd⟩ :=
      hsuff ⟨d, by omega⟩
    unfold inputSummary at hin
    change pendingBiasTrace p z₁ ((k + d) + 1) i = pendingBiasTrace p z₂ ((k + d) + 1) i
    rw [pendingBiasTrace, pendingBiasTrace, ih]
    dsimp only
    rw [hin]

/-- Under phased input access across cut `k`, the pending-bias state
`pendingBiasTrace p (enc x y₀) k` at a reference right input `y₀` determines the entire row `f x`.
-/
private theorem f_eq_of_pendingBiasTrace_eq_of_phased {X Y : Type*} (p : Program signature n g)
    (enc : X → Y → (Fin n → Bool)) (readout : (Fin g → Bool) → Bool) (f : X → Y → Bool)
    (k : ℕ) (y₀ : Y)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = f x y)
    (hpref : ∀ (j : Fin k) (hj : j.val < g) (x : X) (y : Y),
      inputSummary p (enc x y) ⟨j.val, hj⟩ = inputSummary p (enc x y₀) ⟨j.val, hj⟩)
    (hsuff : ∀ (i : Fin (g - k)) (x₁ x₂ : X) (y : Y),
      inputSummary p (enc x₁ y) ⟨k + i.val, by omega⟩ =
        inputSummary p (enc x₂ y) ⟨k + i.val, by omega⟩)
    (hread : ∀ z₁ z₂ : Fin g → Bool,
      (∀ i : Fin (g - k), z₁ ⟨k + i.val, by omega⟩ = z₂ ⟨k + i.val, by omega⟩) →
        readout z₁ = readout z₂)
    {x₁ x₂ : X}
    (htrace : pendingBiasTrace p (enc x₁ y₀) k = pendingBiasTrace p (enc x₂ y₀) k) :
    f x₁ = f x₂ := by
  have htrace_indep (x : X) (y : Y) :
      pendingBiasTrace p (enc x y) k = pendingBiasTrace p (enc x y₀) k := by
    rw [pendingBiasTrace_eq_pendingBias, pendingBiasTrace_eq_pendingBias]
    congr 1
    funext j
    by_cases hj : j.val < g
    · simp only [hj, ↓reduceDIte]
      exact eval_eq_of_inputSummary_eq_lt p k
        (fun gate hgate => hpref ⟨gate.val, hgate⟩ gate.isLt x y) ⟨j.val, hj⟩ j.isLt
    · simp only [hj, ↓reduceDIte]
  funext y
  rw [← hcomp x₁ y, ← hcomp x₂ y]
  refine hread _ _ fun i => ?_
  have hinit : pendingBiasTrace p (enc x₁ y) k = pendingBiasTrace p (enc x₂ y) k := by
    rw [htrace_indep x₁ y, htrace_indep x₂ y, htrace]
  have hstep :=
    pendingBiasTrace_add_eq_of_pendingBiasTrace_eq p k hinit
      (fun j => hsuff j x₁ x₂ y) i.val
  have hin : (∑ a : Fin n, inputWeight p ⟨k + i.val, by omega⟩ a * (enc x₁ y a).toNat) =
      ∑ a : Fin n, inputWeight p ⟨k + i.val, by omega⟩ a * (enc x₂ y a).toNat :=
    hsuff i x₁ x₂ y
  rw [eval_eq_decide_pendingBiasTrace, eval_eq_decide_pendingBiasTrace, hin]
  simp only [hstep]

/-- **Section 9 (Phased-access pending-bias cut bound).** If gates before cut `k` read only the
left input `X`, gates from `k` onward read only the right input `Y`, and the readout depends only
on gates from `k` onward, then `(pendingBiasStates p k).card` is at least the number of distinct
rows of `f`. -/
theorem card_rows_le_card_pendingBiasStates_of_phased {X Y : Type*} [Fintype X]
    [DecidableEq (Y → Bool)] (p : Program signature n g)
    (enc : X → Y → (Fin n → Bool)) (readout : (Fin g → Bool) → Bool) (f : X → Y → Bool)
    (k : ℕ) (y₀ : Y)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = f x y)
    (hpref : ∀ (j : Fin k) (hj : j.val < g) (x : X) (y : Y),
      inputSummary p (enc x y) ⟨j.val, hj⟩ = inputSummary p (enc x y₀) ⟨j.val, hj⟩)
    (hsuff : ∀ (i : Fin (g - k)) (x₁ x₂ : X) (y : Y),
      inputSummary p (enc x₁ y) ⟨k + i.val, by omega⟩ =
        inputSummary p (enc x₂ y) ⟨k + i.val, by omega⟩)
    (hread : ∀ z₁ z₂ : Fin g → Bool,
      (∀ i : Fin (g - k), z₁ ⟨k + i.val, by omega⟩ = z₂ ⟨k + i.val, by omega⟩) →
        readout z₁ = readout z₂) :
    (univ.image f).card ≤ (pendingBiasStates p k).card := by
  classical
  refine (card_image_le_card_image_of_factorsThrough f
    (fun x : X => pendingBiasTrace p (enc x y₀) k) fun _ _ h =>
      f_eq_of_pendingBiasTrace_eq_of_phased p enc readout f k y₀ hcomp hpref hsuff hread h).trans
    (card_le_card fun s hs => ?_)
  obtain ⟨x, _, rfl⟩ := mem_image.mp hs
  exact pendingBiasTrace_mem_pendingBiasStates p (enc x y₀) k

/-- **Section 9 (Phased-access pending-bias bound for inner product).** Under phased input access
across cut `k`, any threshold program computing `x ⬝ᵥ y` has at least `2 ^ Fintype.card ι`
pending-bias states at cut `k`. -/
theorem two_pow_le_card_pendingBiasStates_of_phased_dotProduct {ι : Type*} [Fintype ι]
    (p : Program signature n g) (enc : (ι → Bool) → (ι → Bool) → (Fin n → Bool))
    (readout : (Fin g → Bool) → Bool) (k : ℕ)
    (hcomp : ∀ x y, readout (p.eval interpretation (enc x y)) = x ⬝ᵥ y)
    (hpref : ∀ (j : Fin k) (hj : j.val < g) (x y : ι → Bool),
      inputSummary p (enc x y) ⟨j.val, hj⟩ =
        inputSummary p (enc x (fun _ => false)) ⟨j.val, hj⟩)
    (hsuff : ∀ (i : Fin (g - k)) (x₁ x₂ y : ι → Bool),
      inputSummary p (enc x₁ y) ⟨k + i.val, by omega⟩ =
        inputSummary p (enc x₂ y) ⟨k + i.val, by omega⟩)
    (hread : ∀ z₁ z₂ : Fin g → Bool,
      (∀ i : Fin (g - k), z₁ ⟨k + i.val, by omega⟩ = z₂ ⟨k + i.val, by omega⟩) →
        readout z₁ = readout z₂) :
    2 ^ Fintype.card ι ≤ (pendingBiasStates p k).card := by
  classical
  have hcard : (univ.image (hadamardCode (ι := ι))).card = 2 ^ Fintype.card ι := by
    rw [card_image_of_injective _ hadamardCode_injective, card_univ, Fintype.card_fun,
      Fintype.card_bool]
  rw [← hcard]
  exact card_rows_le_card_pendingBiasStates_of_phased p enc readout hadamardCode k
    (fun _ => false) hcomp hpref hsuff hread

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Unambiguous transcript cells and quadratic-potential sinks -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-- Sign `2 z - 1 ∈ {-1, 1}` of a Boolean bit `z`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The sign of `true` is `1`. -/
@[simp]
theorem boolSign_true : boolSign true = 1 := rfl

/-- The sign of `false` is `-1`. -/
@[simp]
theorem boolSign_false : boolSign false = -1 := rfl

/-- For any Boolean `b`, `boolSign b = 2 * b.toNat - 1`. -/
theorem boolSign_eq_two_mul_toNat_sub_one (b : Bool) :
    boolSign b = 2 * (b.toNat : ℝ) - 1 := by
  cases b <;> norm_num

/-- The absolute value of `boolSign b` is `1`. -/
@[simp]
theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num

/-- A straight-line threshold program on `n` Boolean inputs with `g` gates in strict unit-margin
normal form (Sections 10–11 of `[ThresholdCircuitRepresentations2026]`): gate `i` has score
`Q_i(x, z) = ∑ a, inputWeight i a * x_a + ∑ j, gateWeight i j * z_j - threshold i` with
`gateWeight i j = 0` for `i ≤ j` and `|Q_i(x, z)| ≥ 1` on every Boolean `(x, z)`. -/
structure StrictMarginProgram (n g : ℕ) where
  /-- Direct input weights `a_i` for gate `i`. -/
  inputWeight : Fin g → Fin n → ℝ
  /-- Strictly lower-triangular internal gate weights `b_{i, j}` (`0` for `i ≤ j`). -/
  gateWeight : Fin g → Fin g → ℝ
  /-- Threshold `θ_i` for gate `i`. -/
  threshold : Fin g → ℝ
  /-- Strict lower triangularity of `gateWeight`. -/
  gateWeight_eq_zero_of_le : ∀ i j : Fin g, i ≤ j → gateWeight i j = 0
  /-- Unit margin `|Q_i(x, z)| ≥ 1` on all Boolean inputs and transcripts. -/
  one_le_abs_score : ∀ (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g),
    1 ≤ |(∑ a : Fin n, inputWeight i a * (x a).toNat) +
      (∑ j : Fin g, gateWeight i j * (z j).toNat) - threshold i|

namespace StrictMarginProgram

variable (P : StrictMarginProgram n g)

/-- Direct input contribution `∑ a, a_{i, a} x_a` at gate `i`. -/
def inputSum (i : Fin g) (x : Fin n → Bool) : ℝ :=
  ∑ a : Fin n, P.inputWeight i a * (x a).toNat

/-- Internal gate contribution `∑ j, b_{i, j} z_j` at gate `i`. -/
def internalSum (i : Fin g) (z : Fin g → Bool) : ℝ :=
  ∑ j : Fin g, P.gateWeight i j * (z j).toNat

/-- Score `Q_i(x, z) = inputSum i x + internalSum i z - threshold i` at gate `i`. -/
def score (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) : ℝ :=
  P.inputSum i x + P.internalSum i z - P.threshold i

/-- Every gate score is either at most `-1` or at least `1`. -/
private theorem score_le_neg_one_or_one_le (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    P.score x z i ≤ -1 ∨ 1 ≤ P.score x z i :=
  le_abs'.mp (P.one_le_abs_score x z i)

/-- No gate score vanishes. -/
theorem score_ne_zero (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    P.score x z i ≠ 0 := by
  rcases P.score_le_neg_one_or_one_le x z i with h | h <;> linarith

/-- By the unit margin, `0 < Q_i(x, z)` is equivalent to `1 ≤ Q_i(x, z)`. -/
theorem pos_score_iff_one_le (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    0 < P.score x z i ↔ 1 ≤ P.score x z i := by
  rcases P.score_le_neg_one_or_one_le x z i with h | h <;> constructor <;> intro <;> linarith

/-- By the unit margin, `0 < Q_i(x, z)` is equivalent to `0 ≤ Q_i(x, z)`. -/
theorem pos_score_iff_nonneg (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    0 < P.score x z i ↔ 0 ≤ P.score x z i := by
  rcases P.score_le_neg_one_or_one_le x z i with h | h <;> constructor <;> intro <;> linarith

/-- Gate `i`'s internal sum depends only on earlier coordinates `j < i`. -/
theorem internalSum_congr_lt {z₁ z₂ : Fin g → Bool} {i : Fin g}
    (h : ∀ j : Fin g, j < i → z₁ j = z₂ j) :
    P.internalSum i z₁ = P.internalSum i z₂ :=
  sum_mul_toNat_congr_of_lt (P.gateWeight_eq_zero_of_le i) h

/-- Gate `i`'s score depends only on earlier coordinates `j < i`. -/
theorem score_congr_lt (x : Fin n → Bool) {z₁ z₂ : Fin g → Bool} {i : Fin g}
    (h : ∀ j : Fin g, j < i → z₁ j = z₂ j) :
    P.score x z₁ i = P.score x z₂ i := by
  simp only [score, P.internalSum_congr_lt h]

/-- Updating coordinate `j ≥ i` leaves gate `i`'s score unchanged. -/
private theorem score_update_of_le (x : Fin n → Bool) (z : Fin g → Bool) {i j : Fin g}
    (hij : i ≤ j) (b : Bool) :
    P.score x (Function.update z j b) i = P.score x z i :=
  P.score_congr_lt x fun _ hki => Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hki hij)) b z

/-! ### Topological coordinate sweep and face evaluation -/

/-- Single-coordinate update at gate `i` on the subcube face `(fixed, val)`: assign `val i` if
`i ∈ fixed`, and the local threshold rule `decide (0 < P.score x z i)` otherwise. -/
noncomputable def faceStep (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) (i : Fin g) : Fin g → Bool :=
  Function.update z i (if i ∈ fixed then val i else decide (0 < P.score x z i))

/-- Topological sweep of the first `k` coordinates on the subcube face `(fixed, val)`, starting
from `z`. -/
noncomputable def sweep (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) : ℕ → (Fin g → Bool)
  | 0 => z
  | k + 1 =>
    if hk : k < g then P.faceStep fixed val x (sweep fixed val x z k) ⟨k, hk⟩
    else sweep fixed val x z k

/-- Zero steps of `sweep` leave the initial assignment `z` unchanged. -/
@[simp]
theorem sweep_zero (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) :
    P.sweep fixed val x z 0 = z := rfl

private theorem sweep_succ (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) (k : ℕ) :
    P.sweep fixed val x z (k + 1) =
      if hk : k < g then P.faceStep fixed val x (P.sweep fixed val x z k) ⟨k, hk⟩
      else P.sweep fixed val x z k := rfl

/-- Once coordinate `i` has been swept at step `i + 1`, later sweep steps leave it unchanged. -/
private theorem sweep_eq_of_lt (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) {i : Fin g} {k : ℕ} (hik : i.val < k) :
    P.sweep fixed val x z k i = P.sweep fixed val x z (i.val + 1) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hik) with rfl | hlt
    · rfl
    · rw [P.sweep_succ]
      split_ifs with hk
      · rw [faceStep, Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt hlt)), ih hlt]
      · exact ih hlt

/-- At step `i + 1`, coordinate `i` is set according to the face rule on the state after `i`
steps. -/
private theorem sweep_succ_self (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) (i : Fin g) :
    P.sweep fixed val x z (i.val + 1) i =
      if i ∈ fixed then val i else decide (0 < P.score x (P.sweep fixed val x z i.val) i) := by
  simp only [P.sweep_succ, i.isLt, ↓reduceDIte, faceStep, Fin.eta, Function.update_self]

/-- After `g` sweep steps from any initial assignment `z`, every coordinate `i` satisfies the
face-restricted gate equation. -/
theorem sweep_apply (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) (i : Fin g) :
    P.sweep fixed val x z g i =
      if i ∈ fixed then val i else decide (0 < P.score x (P.sweep fixed val x z g) i) := by
  rw [P.sweep_eq_of_lt fixed val x z i.isLt, P.sweep_succ_self]
  congr 1
  rw [P.score_congr_lt x fun j hji => ?_]
  rw [P.sweep_eq_of_lt fixed val x z hji, P.sweep_eq_of_lt fixed val x z j.isLt]

/-- Face-restricted topological evaluation on `(fixed, val)`, fixing `z_i = val i` for `i ∈ fixed`
and evaluating free gates in topological order. -/
noncomputable def faceEval (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool) :
    Fin g → Bool :=
  P.sweep fixed val x val g

/-- Full topological gate evaluation `P.eval x : Fin g → Bool` (the face with `fixed = ∅`). -/
noncomputable def eval (x : Fin n → Bool) : Fin g → Bool :=
  P.faceEval ∅ (fun _ => false) x

/-- At coordinate `i`, `faceEval` returns `val i` if `i ∈ fixed` and the threshold decision at
`faceEval` otherwise. -/
theorem faceEval_apply (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (i : Fin g) :
    P.faceEval fixed val x i =
      if i ∈ fixed then val i else decide (0 < P.score x (P.faceEval fixed val x) i) :=
  P.sweep_apply fixed val x val i

/-- On a fixed coordinate `i ∈ fixed`, `faceEval` evaluates to `val i`. -/
@[simp]
theorem faceEval_of_mem {fixed : Finset (Fin g)} {val : Fin g → Bool} {x : Fin n → Bool}
    {i : Fin g} (hi : i ∈ fixed) :
    P.faceEval fixed val x i = val i := by
  rw [P.faceEval_apply]
  split_ifs
  rfl

/-- On a free coordinate `i ∉ fixed`, `faceEval` satisfies gate `i`'s local threshold equation. -/
@[simp]
theorem faceEval_of_notMem {fixed : Finset (Fin g)} {val : Fin g → Bool} {x : Fin n → Bool}
    {i : Fin g} (hi : i ∉ fixed) :
    P.faceEval fixed val x i = decide (0 < P.score x (P.faceEval fixed val x) i) := by
  rw [P.faceEval_apply]
  split_ifs
  rfl

/-- Every gate of `P.eval x` equals `decide (0 < P.score x (P.eval x) i)`. -/
theorem eval_eq (x : Fin n → Bool) (i : Fin g) :
    P.eval x i = decide (0 < P.score x (P.eval x) i) :=
  P.faceEval_of_notMem (notMem_empty i)

/-- `P.faceEval fixed val x` is the unique assignment agreeing with `val` on `fixed` and satisfying
every free gate's threshold rule. -/
theorem eq_faceEval_iff (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) :
    z = P.faceEval fixed val x ↔
      (∀ i ∈ fixed, z i = val i) ∧ ∀ i ∉ fixed, z i = decide (0 < P.score x z i) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hi => P.faceEval_of_mem hi, fun _ hi => P.faceEval_of_notMem hi⟩
  · rintro ⟨hfix, hfree⟩
    funext i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      by_cases hi : i ∈ fixed
      · rw [hfix i hi, P.faceEval_of_mem hi]
      · rw [hfree i hi, P.faceEval_of_notMem hi, P.score_congr_lt x ih]

/-- A full `g`-step topological sweep from any starting assignment `z` reaches
`P.faceEval fixed val x`. -/
@[simp]
theorem sweep_eq_faceEval (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) :
    P.sweep fixed val x z g = P.faceEval fixed val x := by
  rw [P.eq_faceEval_iff]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [P.sweep_apply]
    split_ifs
    rfl
  · rw [P.sweep_apply]
    split_ifs
    rfl

/-- With no fixed coordinates, `P.faceEval ∅ val x` equals `P.eval x`. -/
@[simp]
theorem faceEval_empty_eq_eval (val : Fin g → Bool) (x : Fin n → Bool) :
    P.faceEval ∅ val x = P.eval x := by
  rw [eval, eq_comm, P.eq_faceEval_iff]
  exact ⟨fun _ hi => (notMem_empty _ hi).elim, fun i _ => P.faceEval_of_notMem (notMem_empty i)⟩

/-- A full `g`-step topological sweep with no fixed coordinates reaches `P.eval x`. -/
theorem sweep_empty_eq_eval (val : Fin g → Bool) (x : Fin n → Bool) (z : Fin g → Bool) :
    P.sweep ∅ val x z g = P.eval x := by
  rw [P.sweep_eq_faceEval, P.faceEval_empty_eq_eval]

/-- Construct a `StrictMarginProgram` from a `Program signature n g` whose gates satisfy the unit
margin condition. -/
def ofProgram (p : Program signature n g)
    (hmargin : ∀ (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g),
      1 ≤ |(∑ a : Fin n, WeightedThreshold.inputWeight p i a * (x a).toNat) +
        (∑ j : Fin g, WeightedThreshold.gateWeight p i j * (z j).toNat) -
        (p.lines i).op.threshold|) :
    StrictMarginProgram n g where
  inputWeight := WeightedThreshold.inputWeight p
  gateWeight := WeightedThreshold.gateWeight p
  threshold i := (p.lines i).op.threshold
  gateWeight_eq_zero_of_le := WeightedThreshold.gateWeight_eq_zero_of_le p
  one_le_abs_score := hmargin

/-- Evaluation of `ofProgram p hmargin` agrees with `p.eval interpretation`. -/
@[simp]
theorem eval_ofProgram (p : Program signature n g)
    (hmargin : ∀ (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g),
      1 ≤ |(∑ a : Fin n, WeightedThreshold.inputWeight p i a * (x a).toNat) +
        (∑ j : Fin g, WeightedThreshold.gateWeight p i j * (z j).toNat) -
        (p.lines i).op.threshold|)
    (x : Fin n → Bool) :
    (ofProgram p hmargin).eval x = p.eval interpretation x := by
  symm
  rw [eval, eq_faceEval_iff]
  refine ⟨fun _ hi => (notMem_empty _ hi).elim, fun i _ => ?_⟩
  rw [eval_gate_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    (ofProgram p hmargin).pos_score_iff_nonneg]
  simp [ofProgram, score, inputSum, internalSum, sub_nonneg]

/-! ### Section 10: Unambiguous cells, coordinatewise dominance, and unique-extension ILP -/

/-- Consistency cell predicate `x ∈ P_z` (equation (23)): `(2 z_i - 1) Q_i(x, z) ≥ 1` for every
gate `i`. -/
def inTranscriptCell (x : Fin n → Bool) (z : Fin g → Bool) : Prop :=
  ∀ i : Fin g, 1 ≤ boolSign (z i) * P.score x z i

/-- By the unit margin, `1 ≤ boolSign (z i) * P.score x z i` holds iff `z i` agrees with gate `i`'s
threshold decision. -/
theorem one_le_boolSign_mul_score_iff {x : Fin n → Bool} {z : Fin g → Bool} {i : Fin g} :
    1 ≤ boolSign (z i) * P.score x z i ↔ z i = decide (0 < P.score x z i) := by
  rcases P.score_le_neg_one_or_one_le x z i with hle | hge <;> cases hzi : z i <;>
    simp only [boolSign_false, boolSign_true, one_mul, neg_mul, Bool.false_eq, Bool.true_eq,
      decide_eq_false_iff_not, decide_eq_true_iff, not_lt]
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨fun h => by linarith, fun h => by linarith⟩
  · exact ⟨fun h => by linarith, fun h => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- **Unambiguous cell theorem**: `x` belongs to the consistency cell of `z` if and only if `z` is
the unique circuit transcript `P.eval x`. -/
theorem inTranscriptCell_iff_eq_eval (x : Fin n → Bool) (z : Fin g → Bool) :
    P.inTranscriptCell x z ↔ z = P.eval x := by
  simp only [inTranscriptCell, P.one_le_boolSign_mul_score_iff]
  rw [eval, P.eq_faceEval_iff]
  simp

/-- The consistency cells `{P_z}_{z : Fin g → Bool}` partition the input cube: every input `x`
belongs to the cell of a unique transcript `z`. -/
theorem existsUnique_inTranscriptCell (x : Fin n → Bool) :
    ∃! z : Fin g → Bool, P.inTranscriptCell x z := by
  refine ⟨P.eval x, (P.inTranscriptCell_iff_eq_eval x _).mpr rfl, fun z hz => ?_⟩
  exact (P.inTranscriptCell_iff_eq_eval x z).mp hz

/-- **Disjoint-support indicator expansion** (equation (24)): summing the cell indicators over all
transcripts with `z out = true` recovers the output bit `(P.eval x out).toNat`. -/
theorem sum_inTranscriptCell_ite (x : Fin n → Bool) [DecidablePred (P.inTranscriptCell x)]
    (out : Fin g) :
    (∑ z : Fin g → Bool, if P.inTranscriptCell x z ∧ z out = true then (1 : ℕ) else 0) =
      (P.eval x out).toNat := by
  have hcongr : ∀ z : Fin g → Bool,
      (if P.inTranscriptCell x z ∧ z out = true then (1 : ℕ) else 0) =
        if z = P.eval x then (P.eval x out).toNat else 0 := by
    intro z
    by_cases hz : z = P.eval x
    · subst hz
      have hcell : P.inTranscriptCell x (P.eval x) := (P.inTranscriptCell_iff_eq_eval x _).mpr rfl
      cases P.eval x out <;> simp [hcell]
    · have hnot : ¬ P.inTranscriptCell x z := by
        rwa [P.inTranscriptCell_iff_eq_eval]
      simp [hz, hnot]
  simp [hcongr]

/-- Left-half supply vector `α_z(u)_i = σ_i ∑_{a ∈ U} a_{i, a} x_a` for an input split `U`. -/
def leftSupply (U : Finset (Fin n)) (z : Fin g → Bool) (x : Fin n → Bool) (i : Fin g) : ℝ :=
  boolSign (z i) * ∑ a ∈ U, P.inputWeight i a * (x a).toNat

/-- Right-half demand vector `β_z(v)_i = 1 - σ_i (∑_{a ∈ Uᶜ} a_{i, a} x_a + internalSum i z - θ_i)`
for an input split `U`. -/
def rightDemand (U : Finset (Fin n)) (z : Fin g → Bool) (x : Fin n → Bool) (i : Fin g) : ℝ :=
  1 - boolSign (z i) *
    ((∑ a ∈ Uᶜ, P.inputWeight i a * (x a).toNat) + P.internalSum i z - P.threshold i)

/-- **Coordinatewise dominance characterization**: across any input split `U`, `x` belongs to the
consistency cell of `z` iff `rightDemand U z x i ≤ leftSupply U z x i` for every gate `i`. -/
theorem inTranscriptCell_iff_dominance (U : Finset (Fin n)) (x : Fin n → Bool)
    (z : Fin g → Bool) :
    P.inTranscriptCell x z ↔ ∀ i : Fin g, P.rightDemand U z x i ≤ P.leftSupply U z x i := by
  refine forall_congr' fun i => ?_
  have hsplit : P.inputSum i x =
      (∑ a ∈ U, P.inputWeight i a * (x a).toNat) +
        ∑ a ∈ Uᶜ, P.inputWeight i a * (x a).toNat := by
    simpa [inputSum] using (sum_add_sum_compl U fun a => P.inputWeight i a * (x a).toNat).symm
  simp only [rightDemand, leftSupply, score, hsplit]
  constructor <;> intro h <;> linarith

/-- Linear inequalities of the unique-extension integer linear program (equation (25)) with score
upper bounds `M : Fin g → ℝ`. -/
def ilpValid (M : Fin g → ℝ) (x : Fin n → Bool) (z : Fin g → Bool) : Prop :=
  ∀ i : Fin g,
    1 - (M i + 1) * (1 - (z i).toNat) ≤ P.score x z i ∧
      P.score x z i ≤ -1 + (M i + 1) * (z i).toNat

/-- Given score bounds `|P.score x z i| ≤ M i`, the ILP inequalities at gate `i` are equivalent to
`1 ≤ boolSign (z i) * P.score x z i`. -/
theorem ilpValid_gate_iff {M : Fin g → ℝ} {x : Fin n → Bool} {z : Fin g → Bool} {i : Fin g}
    (hM : |P.score x z i| ≤ M i) :
    (1 - (M i + 1) * (1 - (z i).toNat) ≤ P.score x z i ∧
      P.score x z i ≤ -1 + (M i + 1) * (z i).toNat) ↔
      1 ≤ boolSign (z i) * P.score x z i := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hM
  cases z i <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
    sub_zero, sub_self, mul_zero, mul_one, add_zero, boolSign_false, boolSign_true, one_mul,
    neg_mul] <;> constructor <;> intro h
  · linarith
  · exact ⟨by linarith, by linarith⟩
  · exact h.1
  · exact ⟨h, by linarith⟩

/-- **Unique-extension ILP theorem** (equation (25)): when `|P.score x z i| ≤ M i` for every gate
`i`, `P.ilpValid M x z` holds if and only if `z = P.eval x`. -/
theorem ilpValid_iff_eq_eval {M : Fin g → ℝ} {x : Fin n → Bool} {z : Fin g → Bool}
    (hM : ∀ i : Fin g, |P.score x z i| ≤ M i) :
    P.ilpValid M x z ↔ z = P.eval x := by
  rw [← P.inTranscriptCell_iff_eq_eval]
  exact forall_congr' fun i => P.ilpValid_gate_iff (hM i)

/-- Every input `x` has a unique transcript `z` satisfying `P.ilpValid M x z`. -/
theorem existsUnique_ilpValid {M : Fin g → ℝ} {x : Fin n → Bool}
    (hM : ∀ (z : Fin g → Bool) (i : Fin g), |P.score x z i| ≤ M i) :
    ∃! z : Fin g → Bool, P.ilpValid M x z := by
  refine ⟨P.eval x, (P.ilpValid_iff_eq_eval (hM _)).mpr rfl, fun z hz => ?_⟩
  exact (P.ilpValid_iff_eq_eval (hM z)).mp hz

/-! ### Section 11: Backwards priorities, quadratic Boolean energy, and unique sinks -/

/-- Backwards positive priority `λ_i = 1 + ∑_{j > i} λ_j |b_{j, i}|`. -/
def priority (i : Fin g) : ℝ :=
  1 + ∑ j ∈ univ.attach,
    if _ : i < j.val then priority j.val * |P.gateWeight j.val i| else 0
termination_by g - 1 - i.val
decreasing_by
  have := j.val.isLt
  omega

/-- Unfolding equation for the backwards priority `P.priority i`. -/
private theorem priority_eq (i : Fin g) :
    P.priority i = 1 + ∑ j : Fin g, if i < j then P.priority j * |P.gateWeight j i| else 0 := by
  rw [priority]
  congr 1
  exact sum_attach univ fun j => if i < j then P.priority j * |P.gateWeight j i| else 0

/-- Every gate priority is at least `1`. -/
private theorem one_le_priority (i : Fin g) : 1 ≤ P.priority i := by
  fun_induction P.priority i with
  | case1 i ih =>
    refine le_add_of_nonneg_right (sum_nonneg fun j _ => ?_)
    split_ifs with hij
    · exact mul_nonneg (by linarith [ih j hij]) (abs_nonneg _)
    · exact le_rfl

/-- Every gate priority is strictly positive. -/
theorem priority_pos (i : Fin g) : 0 < P.priority i :=
  lt_of_lt_of_le zero_lt_one (P.one_le_priority i)

/-- The total contribution of later gates `j > i` to coordinate `i`'s flip difference has magnitude
at most `P.priority i - 1`. -/
private theorem abs_sum_later_le_priority_sub_one (z : Fin g → Bool) (i : Fin g) :
    |∑ j : Fin g, if i < j then P.priority j * P.gateWeight j i * (z j).toNat else 0| ≤
      P.priority i - 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle : (∑ j : Fin g, |if i < j then P.priority j * P.gateWeight j i * (z j).toNat else 0|) ≤
      ∑ j : Fin g, if i < j then P.priority j * |P.gateWeight j i| else 0 := by
    apply sum_le_sum
    intro j _
    split_ifs with hij
    · rw [abs_mul, abs_mul, abs_of_pos (P.priority_pos j)]
      have hz : |((z j).toNat : ℝ)| ≤ 1 := by cases z j <;> norm_num
      exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (P.priority_pos j)) (abs_nonneg _)) hz
    · simp
  linarith [P.priority_eq i]

/-- If `|b_{j, i}| ≤ W` for all `i < j`, then `P.priority i ≤ (W + 1) ^ (g - 1 - i)`. -/
theorem priority_le_pow {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ j i : Fin g, i < j → |P.gateWeight j i| ≤ W) (i : Fin g) :
    P.priority i ≤ (W + 1) ^ (g - 1 - i.val) := by
  fun_induction P.priority i with
  | case1 i ih =>
    simp only [dite_eq_ite]
    rw [sum_attach univ fun j => if i < j then P.priority j * |P.gateWeight j i| else 0,
      ← sum_filter, ← geom_sum_mul_add W, sum_mul, add_comm 1]
    refine add_le_add_left (sum_le_sum_of_injOn (fun j : Fin g => g - 1 - j.val) ?_ ?_ ?_
      fun _ _ _ => mul_nonneg (pow_nonneg (add_nonneg hW0 zero_le_one) _) hW0) 1
    · intro j₁ _ j₂ _ heq
      have h₁ := j₁.isLt
      have h₂ := j₂.isLt
      exact Fin.ext (by simp only at heq; omega)
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hij : i < j := (mem_filter.mp hj).2
      have := j.isLt
      simp only [mem_range]
      omega
    · intro j hj
      have hij : i < j := (mem_filter.mp hj).2
      exact mul_le_mul (ih ⟨j, mem_univ j⟩ hij) (hW j i hij) (abs_nonneg _)
        (pow_nonneg (by linarith) _)

/-- Quadratic Boolean energy `E_x(z) = - ∑ i, λ_i z_i Q_i(x, z)` (equation (26)). -/
def energy (x : Fin n → Bool) (z : Fin g → Bool) : ℝ :=
  - ∑ i : Fin g, P.priority i * (z i).toNat * P.score x z i

private theorem internalSum_update_true_sub_false (z : Fin g → Bool) (j i : Fin g) :
    P.internalSum j (Function.update z i true) - P.internalSum j (Function.update z i false) =
      P.gateWeight j i := by
  simp only [internalSum, ← sum_sub_distrib, ← mul_sub]
  rw [sum_eq_single i (fun k _ hki => by simp [Function.update_of_ne hki]) (by simp)]
  simp

private theorem score_update_true_sub_false (x : Fin n → Bool) (z : Fin g → Bool) (j i : Fin g) :
    P.score x (Function.update z i true) j - P.score x (Function.update z i false) j =
      P.gateWeight j i := by
  have := P.internalSum_update_true_sub_false z j i
  simp only [score]
  linarith

/-- **Coordinate-flip energy identity** (equation (27)): changing `z_i` from `false` to `true`
changes `P.energy x` by `-λ_i Q_i(x, z) - ∑_{j > i} λ_j b_{j, i} z_j`. -/
theorem energy_update_true_sub_false (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    P.energy x (Function.update z i true) - P.energy x (Function.update z i false) =
      - P.priority i * P.score x z i -
        ∑ j : Fin g, if i < j then P.priority j * P.gateWeight j i * (z j).toNat else 0 := by
  have key : ∀ j, P.priority j * ((Function.update z i true j).toNat : ℝ) *
        P.score x (Function.update z i true) j -
      P.priority j * ((Function.update z i false j).toNat : ℝ) *
        P.score x (Function.update z i false) j =
      (if i = j then P.priority i * P.score x z i else 0) +
        if i < j then P.priority j * P.gateWeight j i * (z j).toNat else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hji
    · rw [P.score_update_of_le x z le_rfl true, P.score_update_of_le x z le_rfl false]
      simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, ← mul_sub,
        P.score_update_true_sub_false x z j i, ite_eq_right hji.symm, zero_add]
      split_ifs with hij
      · ring
      · rw [P.gateWeight_eq_zero_of_le j i (le_of_not_gt hij)]
        ring
  have hsum := sum_congr rfl fun j (_ : j ∈ univ) => key j
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at hsum
  unfold energy
  linarith

/-- When `0 < P.score x z i`, setting `z_i = true` decreases the energy by at least `1` relative to
`z_i = false`. -/
private theorem energy_update_true_add_one_le_false {x : Fin n → Bool} {z : Fin g → Bool}
    {i : Fin g}
    (h : 0 < P.score x z i) :
    P.energy x (Function.update z i true) + 1 ≤ P.energy x (Function.update z i false) := by
  have h1 : 1 ≤ P.score x z i := (P.pos_score_iff_one_le x z i).mp h
  have hp : P.priority i ≤ P.priority i * P.score x z i :=
    le_mul_of_one_le_right (le_of_lt (P.priority_pos i)) h1
  have hlat := (abs_le.mp (P.abs_sum_later_le_priority_sub_one z i)).1
  have hdiff := P.energy_update_true_sub_false x z i
  linarith

/-- When `¬ (0 < P.score x z i)`, setting `z_i = false` decreases the energy by at least `1`
relative to `z_i = true`. -/
private theorem energy_update_false_add_one_le_true {x : Fin n → Bool} {z : Fin g → Bool}
    {i : Fin g}
    (h : ¬ 0 < P.score x z i) :
    P.energy x (Function.update z i false) + 1 ≤ P.energy x (Function.update z i true) := by
  have h1 : P.score x z i ≤ -1 :=
    (P.score_le_neg_one_or_one_le x z i).resolve_right fun hge => h (by linarith)
  have hp : P.priority i * P.score x z i ≤ - P.priority i := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt (P.priority_pos i))
    linarith
  have hlat := (abs_le.mp (P.abs_sum_later_le_priority_sub_one z i)).2
  have hdiff := P.energy_update_true_sub_false x z i
  linarith

/-- Flipping coordinate `i` does not decrease `P.energy x` if and only if `z i` already satisfies
gate `i`'s local threshold rule. -/
theorem energy_le_update_not_iff (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    P.energy x z ≤ P.energy x (Function.update z i (!(z i))) ↔
      z i = decide (0 < P.score x z i) := by
  have hz := Function.update_eq_self i z
  by_cases hpos : 0 < P.score x z i
  · have hstep := P.energy_update_true_add_one_le_false hpos
    cases hzi : z i <;> simp only [hzi] at hz <;> simp [hpos, hz] at hstep ⊢ <;> linarith
  · have hstep := P.energy_update_false_add_one_le_true hpos
    cases hzi : z i <;> simp only [hzi] at hz <;> simp [hpos, hz] at hstep ⊢ <;> linarith

/-- Flipping coordinate `i` strictly decreases `P.energy x` if and only if `z i` violates gate
`i`'s local threshold rule. -/
theorem energy_update_not_lt_iff (x : Fin n → Bool) (z : Fin g → Bool) (i : Fin g) :
    P.energy x (Function.update z i (!(z i))) < P.energy x z ↔
      z i ≠ decide (0 < P.score x z i) := by
  rw [← not_le, P.energy_le_update_not_iff]

/-- `z` is a sink on the cube face `(fixed, val)` if `z` agrees with `val` on `fixed` and no
single free-coordinate flip strictly decreases `P.energy x`. -/
def IsSinkOnFace (fixed : Finset (Fin g)) (val : Fin g → Bool) (x : Fin n → Bool)
    (z : Fin g → Bool) : Prop :=
  (∀ i ∈ fixed, z i = val i) ∧
    ∀ i ∉ fixed, P.energy x z ≤ P.energy x (Function.update z i (!(z i)))

/-- **Theorem 11.1 (Unique sink on every cube face)**: `z` is a sink on the subcube face
`(fixed, val)` if and only if `z = P.faceEval fixed val x`. -/
theorem isSinkOnFace_iff_eq_faceEval (fixed : Finset (Fin g)) (val : Fin g → Bool)
    (x : Fin n → Bool) (z : Fin g → Bool) :
    P.IsSinkOnFace fixed val x z ↔ z = P.faceEval fixed val x := by
  simp only [IsSinkOnFace, P.energy_le_update_not_iff, ← P.eq_faceEval_iff]

/-- Every subcube face `(fixed, val)` has a unique sink under `P.energy x`. -/
theorem existsUnique_isSinkOnFace (fixed : Finset (Fin g)) (val : Fin g → Bool)
    (x : Fin n → Bool) :
    ∃! z : Fin g → Bool, P.IsSinkOnFace fixed val x z := by
  refine ⟨P.faceEval fixed val x, (P.isSinkOnFace_iff_eq_faceEval fixed val x _).mpr rfl,
    fun z hz => ?_⟩
  exact (P.isSinkOnFace_iff_eq_faceEval fixed val x z).mp hz

/-- **Unique sink on the whole cube**: on the unrestricted cube (`fixed = ∅`), `z` is a sink under
`P.energy x` if and only if `z` is the circuit transcript `P.eval x`. -/
theorem isSink_iff_eq_eval (x : Fin n → Bool) (z : Fin g → Bool) :
    P.IsSinkOnFace ∅ (fun _ => false) x z ↔ z = P.eval x :=
  P.isSinkOnFace_iff_eq_faceEval ∅ (fun _ => false) x z

/-- Updating coordinate `i` via `P.faceStep fixed val x` does not increase `P.energy x` whenever
`z` already agrees with `val` at `i` if `i ∈ fixed`. -/
private theorem energy_faceStep_le {fixed : Finset (Fin g)} {val : Fin g → Bool} {x : Fin n → Bool}
    {z : Fin g → Bool} {i : Fin g} (hfix : i ∈ fixed → z i = val i) :
    P.energy x (P.faceStep fixed val x z i) ≤ P.energy x z := by
  unfold faceStep
  split_ifs with hi
  · rw [← hfix hi, Function.update_eq_self]
  · by_cases h : z i = decide (0 < P.score x z i)
    · rw [← h, Function.update_eq_self]
    · rw [← Bool.not_eq.mpr h]
      exact ((P.energy_update_not_lt_iff x z i).mpr h).le

/-- Sweeping preserves agreement with `val` on `fixed`. -/
theorem sweep_mem_fixed {fixed : Finset (Fin g)} {val : Fin g → Bool} {x : Fin n → Bool}
    {z : Fin g → Bool} (hfix : ∀ i ∈ fixed, z i = val i) (k : ℕ) {i : Fin g} (hi : i ∈ fixed) :
    P.sweep fixed val x z k i = val i := by
  fun_induction P.sweep fixed val x z k with
  | case1 => exact hfix i hi -- k = 0
  | case2 k hk ih => -- k < g: face step at k
    unfold faceStep
    by_cases hik : i = ⟨k, hk⟩
    · subst hik
      simp [hi]
    · rw [Function.update_of_ne hik, ih]
  | case3 k _ ih => exact ih -- k ≥ g: skip

/-- Starting from any assignment `z` on the face `(fixed, val)`, the energy `P.energy x` after any
number `k` of steps of the topological coordinate sweep is at most the energy of `z`. -/
theorem energy_sweep_le {fixed : Finset (Fin g)} {val : Fin g → Bool} {x : Fin n → Bool}
    {z : Fin g → Bool} (hfix : ∀ i ∈ fixed, z i = val i) (k : ℕ) :
    P.energy x (P.sweep fixed val x z k) ≤ P.energy x z := by
  fun_induction P.sweep fixed val x z k with
  | case1 => exact le_rfl -- k = 0
  -- k < g: face step at k
  | case2 k _ ih => exact (P.energy_faceStep_le fun hi => P.sweep_mem_fixed hfix k hi).trans ih
  | case3 k _ ih => exact ih -- k ≥ g: skip

end StrictMarginProgram

end Cslib.Circuits.Boolean.WeightedThreshold

end
