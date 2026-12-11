/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Expect

/-!
# The Bernoulli product law on bit strings

`bernoulliPMF` packages the nonnegative normalized product weights of `bernoulliWeight` as
an actual probability mass function for every parameter in `[0, 1]`. Its expectations agree
with `bernoulliAverage`, including empty coordinate types and endpoint densities.
`Cslib.bernoulliSubsetPMF` views the same product law as a distribution on subsets.

## Main definitions

* `bernoulliPMF`: the actual independent Bernoulli mask law.
* `Cslib.bernoulliSubsetPMF`: the same law on finite subsets.

## Main results

* `bernoulliPMF_apply_toReal`: its atom weights are `bernoulliWeight`.
* `sum_bernoulliPMF_mul`, `Cslib.sum_bernoulliSubsetPMF_mul`: the expectations of masks
  and subsets as Bernoulli averages.
-/

public section

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace Cslib.BitString

variable {ι : Type*} [Fintype ι]

/-- The law of a Boolean retention mask, with independent coordinates of density `t`. -/
@[expose] noncomputable def bernoulliPMF (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    PMF (ι → Bool) :=
  PMF.pi fun _ => PMF.coin ⟨t, ht, ht'⟩

/-- The actual mask law assigns exactly the real-valued product weight to each mask. -/
@[simp] theorem bernoulliPMF_apply_toReal (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : ι → Bool) : (bernoulliPMF t ht ht' x).toReal = bernoulliWeight t x := by
  simp only [bernoulliPMF, bernoulliWeight, PMF.pi_apply, ENNReal.toReal_prod,
    PMF.coin_apply_toReal]

/-- Averaging under the actual mask law recovers the real-valued Bernoulli average. -/
theorem sum_bernoulliPMF_mul [DecidableEq ι] (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : (ι → Bool) → ℝ) :
    (∑ x, (bernoulliPMF (ι := ι) t ht ht' x).toReal * f x) =
      bernoulliAverage t f := by
  simp only [bernoulliAverage, bernoulliPMF_apply_toReal]

end Cslib.BitString

namespace Cslib

variable {α : Type*} [Fintype α]

/-- Bijection between `Finset α` and Boolean indicators `α → Bool`. -/
@[expose] def finsetEquivBoolFun [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun S a := decide (a ∈ S)
  invFun w := Finset.univ.filter fun a => w a = true
  left_inv S := by
    ext a
    simp
  right_inv w := by
    funext a
    cases h : w a <;> simp [h]

/-- The `q`-random subset of a finite ground type `α`: each element is included independently with
probability `q ∈ [0, 1]`. -/
noncomputable def bernoulliSubsetPMF (q : Set.Icc (0 : ℝ) 1) : PMF (Finset α) :=
  (BitString.bernoulliPMF (ι := α) q q.property.1 q.property.2).map
    fun w => Finset.univ.filter fun a => w a = true

/-- The Bernoulli subset law is the image of the mask law under the indicator equivalence. -/
theorem bernoulliSubsetPMF_eq_map [DecidableEq α] (q : Set.Icc (0 : ℝ) 1) :
    bernoulliSubsetPMF (α := α) q =
      (BitString.bernoulliPMF (ι := α) q q.property.1 q.property.2).map
        finsetEquivBoolFun.symm := by
  unfold bernoulliSubsetPMF
  rfl

/-- Scores under the Bernoulli subset law have the corresponding Bernoulli mask average. -/
theorem sum_bernoulliSubsetPMF_mul [DecidableEq α] (q : Set.Icc (0 : ℝ) 1)
    (f : Finset α → ℝ) :
    (∑ j, (bernoulliSubsetPMF q j).toReal * f j) =
      BitString.bernoulliAverage q (fun x => f (Finset.univ.filter fun i => x i = true)) := by
  rw [bernoulliSubsetPMF_eq_map, PMF.sum_map_mul, BitString.sum_bernoulliPMF_mul]
  rfl

/-- Point-mass law of `bernoulliSubsetPMF`: each subset `Z ⊆ α` has probability
`q ^ #Z * (1 - q) ^ (|α| - #Z)`. -/
theorem bernoulliSubsetPMF_apply (q : Set.Icc (0 : ℝ) 1) (Z : Finset α) :
    (bernoulliSubsetPMF q Z).toReal =
      (q : ℝ) ^ Z.card * (1 - (q : ℝ)) ^ (Fintype.card α - Z.card) := by
  classical
  conv_lhs => rw [bernoulliSubsetPMF_eq_map, ← finsetEquivBoolFun.symm_apply_apply Z]
  rw [PMF.map_apply_of_injective _ finsetEquivBoolFun.symm.injective,
    BitString.bernoulliPMF_apply_toReal, BitString.bernoulliWeight_eq_pow_mul_pow]
  change (q : ℝ) ^ (finsetEquivBoolFun.symm (finsetEquivBoolFun Z)).card *
    (1 - (q : ℝ)) ^ (Fintype.card α - (finsetEquivBoolFun.symm (finsetEquivBoolFun Z)).card) = _
  rw [Equiv.symm_apply_apply]

end Cslib
