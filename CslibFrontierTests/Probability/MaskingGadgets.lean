/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MaskingGadgets

/-!
# DOM multipliers: kernel checks over `GF(2)` and a bounded-leakage instance

The generic proofs of `Probability/MaskingGadgets` hold over any finite commutative ring. Over
`GF(2) = ZMod 2` the component marginals are also checked by evaluation in the kernel: every
DOM-independent view is a bijection of the randomness, and every DOM-dependent view has, for every
secret, the same distribution of values as its secret-independent shape. Then every leakage
function with values in `[0, 1]` (one sample per trace) satisfies the deviation hypothesis with
`A = 1`, so the DOM-independent bound applies to it.
-/

set_option linter.privateModule false

namespace Cslib.Probability.MaskingGadgetsTests

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- Kernel check: over `GF(2)` every DOM-independent view of one evaluation is a bijection of the
randomness. -/
private theorem domIndepView₁_bijective_zmod_two :
    ∀ (s : ZMod 2 × ZMod 2) (i : Fin 4), Function.Bijective fun ω => domIndepView₁ s ω i := by
  decide +kernel

/-- Kernel check: over `GF(2)` every DOM-dependent view of one evaluation takes each value as
often as its secret-independent shape does. -/
private theorem domDepView₁_card_zmod_two :
    ∀ (s : ZMod 2 × ZMod 2) (i : Fin 6) (u : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2),
      (univ.filter fun ω => domDepView₁ s ω i = u).card =
        (univ.filter fun ω => domDepShape i ω = u).card := by
  decide +kernel

/-- A leakage function with values in `[0, 1]` stays within `1` of its average. -/
private theorem sq_sub_avg_le_one {Ω V : Type*} [Fintype Ω] [Nonempty Ω] (f : V → ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (g : Ω → V) (u : V) :
    (f u - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω)) ^ 2 ≤ 1 ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun ω _ => (hf _).1)
  have h1 : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) ≤ 1 := by
    rw [inv_mul_le_iff₀ hc, mul_one]
    exact (sum_le_sum fun ω _ => (hf _).2).trans_eq (by simp)
  obtain ⟨a, b⟩ := hf u
  nlinarith

/-- **A DOM-independent multiplier leaking `[0, 1]`-valued functions of its views** is pairwise
close with the cost of `A = 1` for every component. -/
private theorem domIndep_bounded_pairwiseClose {F : Type*} [Ring F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {N : ℕ} {ℓ : Fin N → Fin 4 → (Fin 2 → F × F × F) → ℝ}
    (hℓ : ∀ j i u, 0 ≤ ℓ j i u ∧ ℓ j i u ≤ 1) {v : ℝ≥0} (hv : (1 : ℝ) ≤ v) {δ : ℝ}
    (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s : Fin 2 → F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domIndepView s) (fun x => ∑ i, (fun _ : Fin 1 => ℓ j i (x i))) v)
      (N * componentCost 3 (fun _ => 1) 1 + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_domIndep (ℓ := fun j i u _ => ℓ j i u) one_pos hv
    (fun j i u => by
      simpa using sq_sub_avg_le_one (ℓ j i) (hℓ j i) (id : (Fin 2 → F × F × F) → _) u) hδ

end Cslib.Probability.MaskingGadgetsTests
