/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.VanishingReedSolomon
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checking a vanishing Reed–Solomon word with a quotient verifier

The verifier first runs a supplied Reed–Solomon check on a claimed quotient and its proof.
It then compares the input word with the nodal product of that quotient at one coordinate.
The coordinate can be chosen from the same random seed as the quotient check.

This module proves perfect completeness and the soundness bound for this composition,
the semantic step of [BenSassonSudan2008], Lemma 3.12 (proof in §4.1).
The supplied check is a Boolean function of the quotient oracle, proof, and seed.
The statements concern acceptance and rejection probabilities. The resource bounds
of the PCPP construction are tracked in #8457.

## Main results

* `Cslib.PCP.vanishingReedSolomonCheck_complete`: a vanishing codeword has an
  honest quotient and proof accepted on every seed.
* `Cslib.PCP.vanishingReedSolomonCheck_rejection_ge`: a word at relative distance
  at least `δ` is rejected with probability at least the smaller of `δ / 2` and
  the quotient check's rejection bound at distance `δ / 2`.
-/

public section

namespace Cslib.PCP

open Cslib.Code
open scoped Polynomial

variable {F ι Seed Proof : Type*} [Field F] [DecidableEq F]
  {α : ι → F} {H : Finset F} {k : ℕ}

/-- Run the supplied quotient check and compare the input with the nodal product at
the coordinate selected by the seed. The product check reads one value from each word. -/
@[expose] noncomputable def vanishingReedSolomonCheck (α : ι → F) (H : Finset F)
    (coordinate : Seed → ι) (checkQuotient : (ι → F) → Proof → Seed → Bool)
    (word quotient : ι → F) (proof : Proof) (seed : Seed) : Bool :=
  checkQuotient quotient proof seed &&
    decide (word (coordinate seed) = (Lagrange.nodal H id).eval (α (coordinate seed)) *
      quotient (coordinate seed))

/-- A vanishing word has an honest quotient and proof that pass on every seed if the
supplied quotient check has perfect completeness. -/
theorem vanishingReedSolomonCheck_complete
    (coordinate : Seed → ι) (checkQuotient : (ι → F) → Proof → Seed → Bool)
    (hcomplete : ∀ v ∈ reedSolomon α (k - H.card), ∃ p, ∀ seed, checkQuotient v p seed = true)
    {word : ι → F} (hword : word ∈ vanishingReedSolomon α H k) :
    ∃ quotient proof, ∀ seed,
      vanishingReedSolomonCheck α H coordinate checkQuotient word quotient proof seed = true := by
  obtain ⟨v, hv, rfl⟩ := mem_vanishingReedSolomon_iff_quotient.mp hword
  obtain ⟨p, hp⟩ := hcomplete v hv
  exact ⟨v, p, fun seed => by simp [vanishingReedSolomonCheck, hp seed]⟩

/-- If the input is at relative distance at least `δ` from the vanishing code, the combined
check rejects with probability at least `min s (δ / 2)`, where `s` is the quotient check's
rejection bound at relative distance `δ / 2`. The product-check coordinate is uniform,
with no independence requirement between the two checks. -/
theorem vanishingReedSolomonCheck_rejection_ge [Fintype ι] [Nonempty ι]
    (coins : PMF Seed) (coordinate : Seed → ι)
    (huniform : coins.map coordinate = Cslib.Probability.PMF.uniformOfFintype ι)
    (checkQuotient : (ι → F) → Proof → Seed → Bool) {δ s : ℝ}
    (hsound : ∀ v p,
      (∀ q ∈ reedSolomon α (k - H.card), δ / 2 ≤ (hammingDist v q : ℝ) / Fintype.card ι) →
      s ≤ (coins.toOuterMeasure {seed | checkQuotient v p seed = false}).toReal)
    (word quotient : ι → F) (proof : Proof)
    (hfar : ∀ w ∈ vanishingReedSolomon α H k, δ ≤ (hammingDist word w : ℝ) / Fintype.card ι) :
    min s (δ / 2) ≤
      (coins.toOuterMeasure
        {seed | vanishingReedSolomonCheck α H coordinate checkQuotient
          word quotient proof seed = false}).toReal := by
  classical
  let rejected : Set Seed := {seed | vanishingReedSolomonCheck α H coordinate checkQuotient
    word quotient proof seed = false}
  have hmono {event : Set Seed} (h : event ⊆ rejected) :
      (coins.toOuterMeasure event).toReal ≤ (coins.toOuterMeasure rejected).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono coins h
  by_cases hquotient :
      ∀ q ∈ reedSolomon α (k - H.card), δ / 2 ≤ (hammingDist quotient q : ℝ) / Fintype.card ι
  · refine (min_le_left _ _).trans ((hsound quotient proof hquotient).trans (hmono ?_))
    intro seed hseed
    change checkQuotient quotient proof seed = false at hseed
    simp [rejected, vanishingReedSolomonCheck, hseed]
  · push Not at hquotient
    obtain ⟨q, hq, hclose⟩ := hquotient
    let product : ι → F := fun i => (Lagrange.nodal H id).eval (α i) * quotient i
    obtain ⟨w, hw, hdist⟩ :=
      exists_mem_vanishingReedSolomon_hammingDist_le_of_quotient word quotient hq
    have hdist' : (hammingDist word w : ℝ) ≤ hammingDist word product + hammingDist quotient q := by
      exact_mod_cast hdist
    have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hproduct : δ / 2 ≤ (hammingDist word product : ℝ) / Fintype.card ι := by
      rw [le_div_iff₀ hn] at ⊢
      rw [div_lt_iff₀ hn] at hclose
      have hwfar := (le_div_iff₀ hn).mp (hfar w hw)
      linarith
    let mismatch : Set ι := {i | word i ≠ product i}
    have hprob : (coins.toOuterMeasure (coordinate ⁻¹' mismatch)).toReal =
        (hammingDist word product : ℝ) / Fintype.card ι := by
      rw [← PMF.toOuterMeasure_map_apply, huniform,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      congr 2
    refine (min_le_right _ _).trans (hproduct.trans (hprob.symm.le.trans (hmono ?_)))
    intro seed hseed
    change word (coordinate seed) ≠ product (coordinate seed) at hseed
    simp [rejected, vanishingReedSolomonCheck, show
      word (coordinate seed) ≠ (Lagrange.nodal H id).eval (α (coordinate seed)) *
        quotient (coordinate seed) from hseed]

end Cslib.PCP
