/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import CslibFrontier.Foundations.Combinatorics.PessimisticEstimator
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding signed weighted automata with approximate suffixes

`Rep.round` chooses a word from a list of binary letter choices. It compares the two
contractions against a supplied approximate suffix vector and reuses
`PessimisticEstimator.greedyStep` to choose the smaller one. All weights may be signed.

The returned certificate records the sum of directional residuals and the improvement from
choosing the smaller branch. For prefix rows `uᵢ`, approximate suffix vectors `vᵢ`, and averaged
transitions `Aᵢ = (mu(aᵢ true) + mu(aᵢ false)) / 2`, the residual is
`∑ i, uᵢ ⬝ᵥ (Aᵢ *ᵥ vᵢ₊₁ - vᵢ)`, with the terminal correction
`uₙ ⬝ᵥ (gam - vₙ)`. No coordinatewise approximation hypothesis is required.

`Rep.round_spec` proves that the returned word is an allowed choice sequence, that its value
equals the initial prediction plus the residual minus the improvement, and that the improvement
is nonnegative. Thus a bound on the signed directional residual certifies the output even when
the approximate suffix vectors have large errors in other directions.

This is a finite signed-representation specialization of conditional expectation and telescoping
potential accounting, developed here. The averaging method is explained in
[Williamson and Shmoys, Section 5.2][WilliamsonShmoys2011]. No new complexity bound or
machine running-time theorem is asserted.

## Main definitions

* `Rep.RoundingStep`: two allowed letters and an approximate suffix after the choice.
* `Rep.RoundingResult`: the chosen word, signed residual, and accumulated improvement.
* `Rep.round`: executable greedy rounding with a residual certificate.

## Main results

* `Rep.round_spec`: allowed output, exact telescoping identity, and nonnegative improvement.
* `Rep.round_le`: the output value is bounded by the initial prediction plus the residual.
* `Rep.round_natCost_eq_zero`: a certified bound below one eliminates every bad event.
-/

public section

namespace Cslib.Automata.Weighted.Rep

open Matrix

variable {F Ω Q : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype Q]

/-- One choice of a letter, annotated with the approximate suffix vector after that choice. -/
structure RoundingStep (F Ω Q : Type*) where
  /-- The letters allowed at this position; they may coincide. -/
  letter : Bool → Ω
  /-- An arbitrary estimate of the remaining contraction after this position. -/
  suffix : Q → F

/-- The word produced by rounding, with its exact residual and improvement accounts. -/
structure RoundingResult (F Ω : Type*) where
  /-- The selected word, in reading order. -/
  word : List Ω
  /-- Signed directional residuals, including the terminal correction. -/
  residual : F
  /-- Sum of the mean-minus-chosen branch predictions. -/
  improvement : F

private def chooseLetter (r : Rep F Ω Q) (s : RoundingStep F Ω Q) (u : Q → F) : Ω :=
  PessimisticEstimator.greedyStep (fun (a : Bool → Ω) b _ => a b)
    (fun a => u ⬝ᵥ (r.mu a *ᵥ s.suffix)) (s.letter true) s.letter

omit [IsStrictOrderedRing F] in
private theorem chooseLetter_spec (r : Rep F Ω Q) (s : RoundingStep F Ω Q) (u : Q → F) :
    (chooseLetter r s u = s.letter true ∨ chooseLetter r s u = s.letter false) ∧
      u ⬝ᵥ (r.mu (chooseLetter r s u) *ᵥ s.suffix) =
        min (u ⬝ᵥ (r.mu (s.letter true) *ᵥ s.suffix))
          (u ⬝ᵥ (r.mu (s.letter false) *ᵥ s.suffix)) := by
  unfold chooseLetter
  constructor
  · exact PessimisticEstimator.greedyStep_eq_or _ _ _ _
  · exact PessimisticEstimator.estimate_greedyStep
      (fun (a : Bool → Ω) b _ => a b)
      (fun a => u ⬝ᵥ (r.mu a *ᵥ s.suffix)) (s.letter true) s.letter

/-- Round a signed representation from prefix row `u` and approximate initial suffix `v`.
The two predictions at each step share the supplied suffix. The residual includes the exact
terminal correction, so neither a consistency hypothesis nor an exact terminal suffix is needed.
Over rational weights the definition is executable. -/
@[expose] def round (r : Rep F Ω Q) : List (RoundingStep F Ω Q) → (Q → F) → (Q → F) →
    RoundingResult F Ω
  | [], u, v => ⟨[], u ⬝ᵥ (r.gam - v), 0⟩
  | s :: ss, u, v =>
    let a := PessimisticEstimator.greedyStep (fun (a : Bool → Ω) b _ => a b)
      (fun a => u ⬝ᵥ (r.mu a *ᵥ s.suffix)) (s.letter true) s.letter
    let t := round r ss (u ᵥ* r.mu a) s.suffix
    let avg := (2 : F)⁻¹ •
      (r.mu (s.letter true) *ᵥ s.suffix + r.mu (s.letter false) *ᵥ s.suffix)
    ⟨a :: t.word, u ⬝ᵥ (avg - v) + t.residual,
      u ⬝ᵥ avg - u ⬝ᵥ (r.mu a *ᵥ s.suffix) + t.improvement⟩

/-- The output is an allowed sequence, and its exact value is initial prediction plus signed
residual minus nonnegative improvement. This statement allows arbitrary signed matrices and
arbitrary approximate suffixes, including an inexact terminal suffix. -/
theorem round_spec (r : Rep F Ω Q) (steps : List (RoundingStep F Ω Q)) (u v : Q → F) :
    (r.round steps u v).word ∈ (steps.map fun s => [s.letter true, s.letter false]).sections ∧
      u ⬝ᵥ r.tail (r.round steps u v).word =
        u ⬝ᵥ v + (r.round steps u v).residual - (r.round steps u v).improvement ∧
      0 ≤ (r.round steps u v).improvement := by
  induction steps generalizing u v with
  | nil => simp [round, tail, dotProduct_sub]
  | cons s ss ih =>
    let a := chooseLetter r s u
    let t := r.round ss (u ᵥ* r.mu a) s.suffix
    let avg := (2 : F)⁻¹ •
      (r.mu (s.letter true) *ᵥ s.suffix + r.mu (s.letter false) *ᵥ s.suffix)
    obtain ⟨hword, hvalue, hgain⟩ := ih (u ᵥ* r.mu a) s.suffix
    obtain ⟨hletter, hmin⟩ := chooseLetter_spec r s u
    have havg : u ⬝ᵥ avg =
        (u ⬝ᵥ (r.mu (s.letter true) *ᵥ s.suffix) +
          u ⬝ᵥ (r.mu (s.letter false) *ᵥ s.suffix)) / 2 := by
      simp [avg, dotProduct_smul, dotProduct_add, div_eq_mul_inv, mul_comm, mul_add]
    have hchosen : u ⬝ᵥ (r.mu a *ᵥ s.suffix) ≤ u ⬝ᵥ avg := by
      rw [havg]
      change u ⬝ᵥ (r.mu (chooseLetter r s u) *ᵥ s.suffix) ≤ _
      rw [hmin]
      apply min_le_of_add_le_two_nsmul
      simp only [two_nsmul]
      linarith
    change a :: t.word ∈ ((s :: ss).map fun s => [s.letter true, s.letter false]).sections ∧
      u ⬝ᵥ r.tail (a :: t.word) =
        u ⬝ᵥ v + (u ⬝ᵥ (avg - v) + t.residual) -
          (u ⬝ᵥ avg - u ⬝ᵥ (r.mu a *ᵥ s.suffix) + t.improvement) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sections, List.mem_flatMap]
      refine ⟨t.word, hword, ?_⟩
      simpa [a] using hletter
    · rw [tail, dotProduct_mulVec, hvalue, dotProduct_sub, dotProduct_mulVec]
      ring
    · change 0 ≤ u ⬝ᵥ avg - u ⬝ᵥ (r.mu a *ᵥ s.suffix) + t.improvement
      exact add_nonneg (sub_nonneg.mpr hchosen) hgain

/-- A directional residual certificate bounds the value of the rounded word. -/
theorem round_le (r : Rep F Ω Q) (steps : List (RoundingStep F Ω Q)) (v : Q → F) :
    r.series (r.round steps r.lam v).word ≤
      r.lam ⬝ᵥ v + (r.round steps r.lam v).residual := by
  obtain ⟨_, heq, hnonneg⟩ := r.round_spec steps r.lam v
  change r.lam ⬝ᵥ r.tail _ ≤ _
  rw [heq]
  exact sub_le_self _ hnonneg

/-- If the represented objective is a natural-number bad-event count on allowed words,
an initial prediction plus residual below one certifies that the constructed word has no bad
events. The representation may use signed internal weights. -/
theorem round_natCost_eq_zero (r : Rep F Ω Q) (steps : List (RoundingStep F Ω Q))
    (v : Q → F) (cost : List Ω → ℕ)
    (hcost : ∀ w ∈ (steps.map fun s => [s.letter true, s.letter false]).sections,
      r.series w = (cost w : F))
    (hbound : r.lam ⬝ᵥ v + (r.round steps r.lam v).residual < 1) :
    cost (r.round steps r.lam v).word = 0 := by
  have h := (r.round_le steps v).trans_lt hbound
  rw [hcost _ (r.round_spec steps r.lam v).1] at h
  have : cost (r.round steps r.lam v).word < 1 := by exact_mod_cast h
  omega

end Cslib.Automata.Weighted.Rep
