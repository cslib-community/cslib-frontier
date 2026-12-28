/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Expected costs for Word-RAM operations with a fixed random seed

A dictionary draws a seed at initialization. Each subsequent operation runs deterministically,
but the initial memory and the work of that operation can both depend on the seed.

## Main results

* `SeedCoupled.tsum_le_of_seed_bound` averages a cost dominated by a function of the seed.
* `WordRAM.Randomized.StateTransitionImpl.step_exec_of_fixedSeed` lifts an affine work bound
  to an amortized charge with the same bound on the seed marginal.

## References

The fixed-seed argument is extracted from the chained, linear-probing, uniform-probing and
succinct dictionary implementations in `CslibFrontier.DataStructure.Dictionary.WordRAM`.
-/

public section

namespace Cslib.DataStructure

open Cslib.WordRAM
open scoped ENNReal

/-- A supported cost bound depending only on the seed can be averaged against any
upper bound on the seed marginal, even when the machine state depends on the seed. -/
theorem SeedCoupled.tsum_le_of_seed_bound {Seed Machine : Type*} {ν : PMF (Seed × Machine)}
    {cap : Seed → ℝ≥0∞} {cost : Seed × Machine → ℝ≥0∞}
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ cap θ) (bound : Seed → ℝ≥0∞)
    (hcost : ∀ p ∈ ν.support, cost p ≤ bound p.1) :
    (∑' p, ν p * cost p) ≤ ∑' θ, cap θ * bound θ := by
  refine (Probability.PMF.tsum_mul_mono_support ν hcost).trans ?_
  rw [← Probability.PMF.tsum_map_mul ν Prod.fst bound]
  exact tsum_le_tsum fun θ => mul_le_mul_left (hseed θ) _

variable {B : Basis} {r_ds w : ℕ}

/-- Lift a deterministic run with a fixed seed to a step certificate. If time plus potential
increase is at most `a * work + b` on the support and expected work is at most `k`, the charge
`a * k + b` suffices. The kernel keeps the seed, so the same marginal bound still applies. -/
theorem WordRAM.Randomized.StateTransitionImpl.step_exec_of_fixedSeed
    {Seed : Type} {code : Code B r_ds}
    {ν : PMF (Seed × Data r_ds)} {cap : Seed → ℝ≥0∞}
    {post : Seed × Data r_ds → Seed × Data r_ds → Prop}
    {Φ : Seed × Data r_ds → ℕ} {charge : ℕ}
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ cap θ)
    (work : Seed × Data r_ds → ℕ) (a b k : ℕ)
    (hmean : (∑' p, ν p * (work p : ℝ≥0∞)) ≤ k)
    (hcharge : a * k + b ≤ charge)
    (hrun : ∀ p ∈ ν.support, ∃ y t, ExecWithin w code p.2 y t ∧ post p (p.1, y) ∧
      t + Φ (p.1, y) ≤ a * work p + b + Φ p) :
    ∃ (μ : Seed × Data r_ds → PMF (Seed × Data r_ds)) (T : Seed × Data r_ds → ℝ≥0∞),
      (∀ p ∈ ν.support, ExecCodeDist w code p.2 ((μ p).map Prod.snd) (T p) ∧
        ∀ q ∈ (μ p).support, post p q) ∧
      (∀ θ, ((ν.bind μ).map Prod.fst) θ ≤ cap θ) ∧
      (∑' p, ν p * (T p + ∑' q, μ p q * (Φ q : ℝ≥0∞))) ≤
        (charge : ℝ≥0∞) + ∑' p, ν p * (Φ p : ℝ≥0∞) := by
  obtain ⟨p₀, _⟩ := ν.support_nonempty
  let : Nonempty (Data r_ds) := ⟨p₀.2⟩
  choose! y t he hpost hcost using hrun
  refine ⟨fun p => PMF.pure (p.1, y p), fun p => t p, fun p hp => ?_, ?_, ?_⟩
  · rw [PMF.pure_map]
    exact ⟨ExecCodeDist.of_execWithin (he p hp), fun q hq =>
      (PMF.mem_support_pure_iff _ _).mp hq ▸ hpost p hp⟩
  · rw [PMF.map_bind]
    simp only [PMF.pure_map]
    exact hseed
  · refine (Probability.PMF.tsum_mul_mono_support ν
      (g := fun p => (a : ℝ≥0∞) * work p + b + Φ p) ?_).trans ?_
    · intro p hp
      rw [Probability.PMF.tsum_pure_mul]
      dsimp only
      exact_mod_cast hcost p hp
    · simp only [mul_add (ν _) _ (↑(Φ _)), tsum_add, Probability.PMF.tsum_mul_affine]
      refine add_le_add_left ?_ _
      exact (add_le_add_left (mul_le_mul_right hmean _) _).trans (by exact_mod_cast hcharge)

end Cslib.DataStructure
