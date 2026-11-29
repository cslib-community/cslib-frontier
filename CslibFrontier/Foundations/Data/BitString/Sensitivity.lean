/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Flip
public import Mathlib.Data.Finset.Card

/-!
# Local sensitivity of Boolean functions

Defines the local sensitivity `Cslib.BitString.sensitivityAt f x` of a Boolean function
`f : (I → Bool) → Bool` at input `x` as the number of coordinates whose flip changes `f x`.

## Main definitions

* `Cslib.BitString.sensitivityAt`: number of sensitive input coordinates of `f` at `x`.

## Main results

* `Cslib.BitString.flipOn_singleton_eq_update`: flipping a singleton `{i}` equals
  `Function.update x i (!x i)`.
* `Cslib.BitString.sensitivityAt_eq_card_update`: equivalent characterization of
  `sensitivityAt` using `Function.update`.
-/

@[expose] public section

namespace Cslib.BitString

open Finset

/-- Flipping a singleton coordinate `{i}` agrees with `Function.update x i (!x i)`. -/
theorem flipOn_singleton_eq_update {I : Type*} [DecidableEq I] (i : I) (x : I → Bool) :
    flipOn {i} x = Function.update x i (!x i) := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipOn_apply]
  · simp [flipOn_apply, hji]

/-- The local sensitivity of a Boolean function `f : (I → Bool) → Bool` at input `x`: the number
of individual coordinates whose flip changes `f x`. -/
noncomputable def sensitivityAt {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun i => f (flipOn {i} x) ≠ f x).card

/-- Characterization of `sensitivityAt` using `Function.update`. -/
theorem sensitivityAt_eq_card_update {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivityAt f x = #{i : I | f (Function.update x i (!x i)) ≠ f x} := by
  unfold sensitivityAt
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  exact (congrArg (fun g => f g ≠ f x) (by
    funext j
    simp only [flipOn_apply, Finset.mem_singleton, Function.update_apply]
    by_cases hji : j = i <;> simp [hji])).to_iff

end Cslib.BitString
