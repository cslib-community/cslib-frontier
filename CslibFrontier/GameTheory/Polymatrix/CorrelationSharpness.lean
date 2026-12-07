/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Polymatrix.Correlation
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpness of the two-player correlation cut certificate

For arbitrary nonnegative coarse-obedience budgets `ε₀`, `ε₁` and edge-transfer cap `c`, a
two-player zero-sum game has an approximate coarse-correlated distribution whose independent
marginals give player `false` deviation gain exactly `ε₀ + min ε₁ c`. The other player's gain is
zero. Thus the minimum of the singleton cut bound `ε₀ + c` and the full-player bound
`ε₀ + ε₁` is attained.

The construction is an original explicit sharpness witness for the certificate in
`Polymatrix.Correlation`. Put `m = min ε₁ c` and `r = ε₀ + m`. Each player chooses a Boolean sign;
the first player's cost is `-m * sign(a) * sign(b) - r * sign(a)`, and the second player's cost
is its negative. The joint distribution chooses the two constant profiles with equal
probabilities. Each marginal is fair, while the shared sign transfers exactly `m` units of
expected cost to player `false` when the correlation is removed.

## Main results

* `PolymatrixGame.exists_twoPlayer_cut_sharp`: the parameterized sharpness witness, including
  the approximate coarse-correlated inequalities, the transfer cap, and the attained gain.
-/

public section

namespace Cslib.GameTheory.PolymatrixGame

open Finset Function Cslib.BitString

private def sharpnessGame (m r : ℝ) : PolymatrixGame Bool (fun _ => Bool) where
  edgeCost
    | false, true, a, b => -m * signVal a * signVal b - r * signVal a
    | true, false, a, b => m * signVal b * signVal a + r * signVal b
    | _, _, _, _ => 0

private noncomputable def sharedSigns : Convexity.StdSimplex ℝ (Bool → Bool) :=
  .duple (fun _ => false) (fun _ => true)
    (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)

private theorem sharedSigns_sum (f : (Bool → Bool) → ℝ) :
    sharedSigns.weights.sum (fun s w => w * f s) =
      (f (fun _ => false) + f (fun _ => true)) / 2 := by
  rw [sharedSigns, Convexity.StdSimplex.weights_duple,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul]
  ring

private theorem sharedSigns_marginal (i a : Bool) :
    (sharedSigns.map (fun s => s i)).weights a = 1 / 2 := by
  cases a <;> simp [sharedSigns, Convexity.StdSimplex.weights_duple]

private theorem sharpnessGame_expectedCost (m r : ℝ) (i : Bool) :
    (sharpnessGame m r).toCostGame.expectedCost
      (fun j => (sharedSigns.map (fun s => s j)).weights) i = 0 := by
  have hp : ∀ j : Bool, ∑ b : Bool, (sharedSigns.map (fun s => s j)).weights b = 1 := by
    intro j
    exact Convexity.StdSimplex.total_of_fintype _
  rw [(sharpnessGame m r).expectedCost_toCostGame hp i]
  simp only [sharedSigns_marginal]
  cases i <;> (simp [sharpnessGame, Fintype.univ_bool]; ring)

private theorem sharpnessGame_deviationCost (m r : ℝ) (i a : Bool) :
    (sharpnessGame m r).toCostGame.deviationCost
      (fun j => (sharedSigns.map (fun s => s j)).weights) i a =
        if i then 0 else -r * signVal a := by
  have hp : ∀ j : Bool, ∑ b : Bool, (sharedSigns.map (fun s => s j)).weights b = 1 := by
    intro j
    exact Convexity.StdSimplex.total_of_fintype _
  rw [(sharpnessGame m r).deviationCost_toCostGame hp i a]
  simp only [sharedSigns_marginal]
  cases i <;> (simp [sharpnessGame, Fintype.univ_bool]; ring)

private theorem sharpnessGame_correlatedCost (m r : ℝ) (i : Bool) :
    sharedSigns.weights.sum (fun s w => w * (sharpnessGame m r).toCostGame.cost i s) =
      if i then m else -m := by
  rw [sharedSigns_sum]
  cases i <;> simp [toCostGame_cost, sharpnessGame, Fintype.univ_bool]
  ring

private theorem sharpnessGame_transfer (m r : ℝ) (i j : Bool) :
    (sharpnessGame m r).correlationTransfer sharedSigns i j =
      if i = j then 0 else if i then -m else m := by
  have h := (sharpnessGame m r).sum_correlationTransfer sharedSigns i
  rw [sharpnessGame_expectedCost, sharpnessGame_correlatedCost] at h
  cases i <;> cases j <;> simp_all

/-- The local cut certificate is sharp for every pair of nonnegative coarse-obedience budgets
and every nonnegative edge-transfer cap. Both players have two actions and fair marginals;
the target player's maximal deviation gain is `ε₀ + min ε₁ c`, and the other player's gain
vanishes. This is an explicit original witness family. -/
theorem exists_twoPlayer_cut_sharp (ε₀ ε₁ c : ℝ)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hc : 0 ≤ c) :
    ∃ (P : PolymatrixGame Bool (fun _ => Bool))
      (σ : Convexity.StdSimplex ℝ (Bool → Bool)),
      let p : ∀ _ : Bool, Bool → ℝ := fun i => (σ.map (fun s => s i)).weights
      (∀ i a, p i a = 1 / 2) ∧
      (∀ i j a b, P.edgeCost i j a b + P.edgeCost j i b a = 0) ∧
      (∀ i a, σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
        σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) +
          (if i then ε₁ else ε₀)) ∧
      (∀ i j, |P.correlationTransfer σ i j| ≤ c) ∧
      (∀ a, P.toCostGame.expectedCost p false - P.toCostGame.deviationCost p false a ≤
        ε₀ + min ε₁ c) ∧
      P.toCostGame.expectedCost p false - P.toCostGame.deviationCost p false false =
        ε₀ + min ε₁ c ∧
      (∀ a, P.toCostGame.expectedCost p true - P.toCostGame.deviationCost p true a = 0) := by
  let m := min ε₁ c
  let r := ε₀ + m
  have hm₀ : 0 ≤ m := le_min hε₁ hc
  have hm₁ : m ≤ ε₁ := min_le_left _ _
  have hmc : m ≤ c := min_le_right _ _
  have hr : 0 ≤ r := add_nonneg hε₀ hm₀
  refine ⟨sharpnessGame m r, sharedSigns, sharedSigns_marginal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a b
    cases i <;> cases j <;> simp [sharpnessGame]
  · intro i a
    rw [sharpnessGame_correlatedCost, ← deviationCost_marginals, sharpnessGame_deviationCost]
    cases i <;> cases a <;> simp [r] <;> linarith
  · intro i j
    cases i <;> cases j <;>
      simp [sharpnessGame_transfer, abs_of_nonneg hm₀, hmc, hc]
  · intro a
    rw [sharpnessGame_expectedCost, sharpnessGame_deviationCost]
    cases a <;> simp [r, m]
    linarith
  · rw [sharpnessGame_expectedCost, sharpnessGame_deviationCost]
    simp [r, m]
  · intro a
    rw [sharpnessGame_expectedCost, sharpnessGame_deviationCost]
    simp

end Cslib.GameTheory.PolymatrixGame
