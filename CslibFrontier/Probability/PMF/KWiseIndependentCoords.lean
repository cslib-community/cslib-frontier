/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# `k`-wise independent coordinates of a random function

The coordinates of a random function `f : ι → α` with distribution `μ` are *`k`-wise independent*
(`Cslib.Probability.PMF.IsKWiseIndependentCoords`) if for every set `S` of at most `k` coordinates
the probability that `f` takes prescribed values on `S` is the product of the probabilities that it
takes each of them. Nothing is asked of the single coordinates: they need not be uniform or
identically distributed. This is what random restrictions of limited independence satisfy, whose
coordinates are biased towards being free or fixed.

A uniformly seeded `k`-wise independent family of hash values, read coordinate by coordinate, gives
such distributions (`Cslib.Probability.IsKWiseIndependentHash.isKWiseIndependentCoords_map`).

## Main definitions

* `Cslib.Probability.PMF.IsKWiseIndependentCoords`: `k`-wise independent coordinates.

## Main results

* `Cslib.Probability.PMF.IsKWiseIndependentCoords.toOuterMeasure_insert`: one more coordinate
  multiplies the probability.
* `Cslib.Probability.IsKWiseIndependentHash.isKWiseIndependentCoords_map`: decoding `k`-wise
  independent hash values gives `k`-wise independent coordinates.
-/

public section

namespace Cslib.Probability

open Finset
open scoped BigOperators

variable {ι α : Type*}

/-- The coordinates of a random function with distribution `μ` are *`k`-wise independent*: for
every set `S` of at most `k` coordinates and all values `v`, the probability that the function
agrees with `v` on `S` is the product over `S` of the probabilities of agreeing at one
coordinate. -/
@[expose] def PMF.IsKWiseIndependentCoords (k : ℕ) (μ : _root_.PMF (ι → α)) : Prop :=
  ∀ S : Finset ι, #S ≤ k → ∀ v : ι → α,
    μ.toOuterMeasure {f | ∀ i ∈ S, f i = v i} = ∏ i ∈ S, μ.toOuterMeasure {f | f i = v i}

namespace PMF.IsKWiseIndependentCoords

variable {k : ℕ} {μ : _root_.PMF (ι → α)}

/-- `k`-wise independent coordinates are `k'`-wise independent for every `k' ≤ k`. -/
theorem mono (h : IsKWiseIndependentCoords k μ) {k' : ℕ} (hk : k' ≤ k) :
    IsKWiseIndependentCoords k' μ :=
  fun S hS v => h S (hS.trans hk) v

/-- Prescribing the value at one more coordinate multiplies the probability by that of the value,
as long as at most `k` coordinates are prescribed. -/
theorem toOuterMeasure_insert [DecidableEq ι] (h : IsKWiseIndependentCoords k μ) {S : Finset ι}
    {i : ι} (hi : i ∉ S) (hS : #S < k) (v : ι → α) (a : α) :
    μ.toOuterMeasure {f | ∀ j ∈ insert i S, f j = Function.update v i a j} =
      μ.toOuterMeasure {f | f i = a} * μ.toOuterMeasure {f | ∀ j ∈ S, f j = v j} := by
  have hv : ∀ j ∈ S, Function.update v i a j = v j := fun j hj =>
    Function.update_of_ne (fun hji : j = i => hi (hji ▸ hj)) _ _
  rw [h _ ((card_insert_le i S).trans hS) (Function.update v i a), prod_insert hi,
    Function.update_self, h S hS.le v]
  exact congrArg _ (prod_congr rfl fun j hj => by rw [hv j hj])

end PMF.IsKWiseIndependentCoords

/-- **Decoded hash values have independent coordinates**: if `h` is a `k`-wise independent family
with a uniform seed, then the function `x ↦ g x (h i x)` has `k`-wise independent coordinates, for
every decoding `g` of the hash values. -/
theorem IsKWiseIndependentHash.isKWiseIndependentCoords_map {Seed X Y : Type*} [Fintype Seed]
    [Nonempty Seed] [Fintype Y] [DecidableEq Y] {k : ℕ} {h : Seed → X → Y}
    (hh : IsKWiseIndependentHash k h) (g : X → Y → α) :
    PMF.IsKWiseIndependentCoords k
      ((PMF.uniformOfFintype Seed).map fun i x => g x (h i x)) := by
  classical
  intro S hS v
  have hreal (T : Finset X) : (((PMF.uniformOfFintype Seed).map fun i x => g x (h i x)
      ).toOuterMeasure {f | ∀ x ∈ T, f x = v x}).toReal =
        𝔼 i, ∏ x ∈ T, if g x (h i x) = v x then (1 : ℝ) else 0 := by
    rw [_root_.PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [prod_boole, Set.mem_preimage, Set.mem_ofPred_eq, Fintype.expect_boole,
      nnratCast_dens]
  have hsingle (x : X) : {f : X → α | f x = v x} = {f | ∀ z ∈ ({x} : Finset X), f z = v z} := by
    simp only [mem_singleton, forall_eq]
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.toOuterMeasure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ => PMF.toOuterMeasure_ne_top _ _)).1 ?_
  rw [ENNReal.toReal_prod, hreal S, hh.expect_prod hS fun x y => if g x y = v x then (1 : ℝ) else 0]
  refine prod_congr rfl fun x hx => ?_
  have h1 : 1 ≤ k := (card_pos.2 ⟨x, hx⟩).trans_le hS
  rw [hsingle x, hreal]
  simp only [prod_singleton]
  have := hh.expect_prod (T := {x}) (by simpa using h1)
    fun x y => if g x y = v x then (1 : ℝ) else 0
  simpa only [prod_singleton] using this.symm

end Cslib.Probability
