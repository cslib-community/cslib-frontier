/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Map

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
* `sum_bernoulliPMF_mul`: its expectations are `bernoulliAverage`.
-/

public section

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace Cslib.BitString

open Finset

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

/-- The `q`-random subset of a finite ground type `α`: each element is included independently with
probability `q ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliSubsetPMF (q : Set.Icc (0 : ℝ) 1) :
    PMF (Finset α) :=
  (PMF.pi fun _ : α => PMF.coin q).map fun w => Finset.univ.filter fun a => w a = true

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

/-- A subset atom is the atom of its Boolean indicator in the product law. -/
theorem bernoulliSubsetPMF_eq_pi [DecidableEq α] (q : Set.Icc (0 : ℝ) 1) (Z : Finset α) :
    bernoulliSubsetPMF q Z = (PMF.pi fun _ : α => PMF.coin q) (finsetEquivBoolFun Z) := by
  change ((PMF.pi fun _ : α => PMF.coin q).map finsetEquivBoolFun.symm) Z = _
  conv_lhs => rw [← finsetEquivBoolFun.symm_apply_apply Z]
  rw [PMF.map_apply_of_injective _ finsetEquivBoolFun.symm.injective]

/-- Counting the coordinates inside and outside a finite subset. -/
theorem card_filter_mem_and_notMem [DecidableEq α] (Z : Finset α) :
    (Finset.univ.filter fun a : α => a ∈ Z).card = Z.card ∧
      (Finset.univ.filter fun a : α => a ∉ Z).card = Fintype.card α - Z.card := by
  refine ⟨?_, ?_⟩
  · congr 1
    ext a
    simp
  · rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ Z)]
    congr 1
    ext a
    simp

/-- Point-mass law of `bernoulliSubsetPMF`: each subset `Z ⊆ α` has probability
`q ^ #Z * (1 - q) ^ (|α| - #Z)`. -/
theorem bernoulliSubsetPMF_apply (q : Set.Icc (0 : ℝ) 1) (Z : Finset α) :
    (bernoulliSubsetPMF q Z).toReal =
      (q : ℝ) ^ Z.card * (1 - (q : ℝ)) ^ (Fintype.card α - Z.card) := by
  classical
  rw [bernoulliSubsetPMF_eq_pi, PMF.pi_apply, ENNReal.toReal_prod]
  have hterm (a : α) :
      (PMF.coin q (finsetEquivBoolFun Z a)).toReal = if a ∈ Z then (q : ℝ) else 1 - (q : ℝ) := by
    by_cases ha : a ∈ Z
    · simp [finsetEquivBoolFun, ha, PMF.coin_apply_toReal]
    · simp [finsetEquivBoolFun, ha, PMF.coin_apply_toReal]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    (card_filter_mem_and_notMem Z).1, (card_filter_mem_and_notMem Z).2]

end Cslib
