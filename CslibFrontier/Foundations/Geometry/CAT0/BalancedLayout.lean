/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Balanced layouts for the lamp argument

Both bits of a balanced layout occur on at least a quarter of the alphabet, as in
[OpenAI2026HamiltonianPermanent, Section 7]. The condition is independent of the ambient
geometry and is preserved by cyclic translations of the alphabet.

## Main definitions

* `Cslib.CAT0.IsBalanced`: the quarter-size condition on both fibers.

## Main results

* `Cslib.CAT0.IsBalanced.translate`: balance is preserved by a cyclic shift.
-/

public section

open Finset

namespace Cslib.CAT0

/-- A layout of `n` rows is *balanced* if it takes each value on at least `n / 4` rows. -/
@[expose] def IsBalanced {n : ℕ} (b : Fin n → Bool) : Prop :=
  ∀ v, (n : ℝ) / 4 ≤ #{i | b i = v}

/-- A cyclic translate of a balanced layout is balanced. -/
theorem IsBalanced.translate {n : ℕ} [NeZero n] {b : Fin n → Bool} (hb : IsBalanced b)
    (t : Fin n) : IsBalanced fun i => b (i + t) := by
  intro v
  have h : #{i | b (i + t) = v} = #{i | b i = v} :=
    Finset.card_equiv (Equiv.addRight t) fun i => by simp
  rw [h]
  exact hb v

end Cslib.CAT0
