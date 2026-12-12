/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin

/-!
# Signed choices for a bounded number of prediction errors

Each block uses two private bits. A clear first bit takes the prediction, and a set
first bit spends one slot on the difference between truth and prediction. In the latter
case we send either the block or a fixed accepting block and give the latter path a
negative sign. We keep slots in input order and reject overflow.

A deterministic circuit can process one row of the register at a time. A tensor
contraction sums over the private bits. Neither the updates nor the signs evaluate
the target function.
-/

namespace Cslib.Circuits.Frontier.Compiler.Prediction

variable {X : Type*} {k : ℕ}

/-- Accept if each requested prediction is true, the negative bit is used only
for a difference, and the number of differences fits the specified capacity. -/
@[expose] public def fits : {k : ℕ} → (Fin k → Bool) → (Fin k → Bool → Bool) → ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, p, g, j =>
    let rest := fits (Fin.tail p) (Fin.tail g)
    let skip := (!g 0 true && p 0) && rest j
    let take := match j with
      | 0 => false
      | i + 1 => (!g 0 true || p 0) && rest i
    if g 0 false then take else skip

/-- Read a slot after shifting the selected blocks into the register. A negative
branch contributes the padding block, which has target value one. -/
@[expose] public def slot (pad : X) :
    {k : ℕ} → (Fin k → X) → (Fin k → Bool → Bool) → ℕ → X
  | 0, _, _, _ => pad
  | _ + 1, x, g, j =>
    let rest := slot pad (Fin.tail x) (Fin.tail g)
    if g 0 false then
      match j with
      | 0 => if g 0 true then pad else x 0
      | i + 1 => rest i
    else rest j

variable {R : Type*} [CommRing R] (f : X → Bool) (pad : X)

private def term (R : Type*) [CommRing R] (x : Fin k → X) (p : Fin k → Bool)
    (g : Fin k → Bool → Bool) (d : ℕ) : R :=
  (∏ i, if g i true then (-1 : R) else 1) *
    if fits p g d then ∏ j : Fin d, if f (slot pad x g j) then (1 : R) else 0 else 0

private theorem sum_head (hf : f pad = true) (x : Fin (k + 1) → X)
    (p : Fin (k + 1) → Bool) (g : Fin k → Bool → Bool) (d : ℕ) :
    (∑ a : Bool → Bool, term f pad R x p (Fin.cons a g) d) =
      (if p 0 then (1 : R) else 0) * term f pad R (Fin.tail x) (Fin.tail p) g d +
      ((if f (x 0) then (1 : R) else 0) - (if p 0 then 1 else 0)) *
        (if d = 0 then 0 else term f pad R (Fin.tail x) (Fin.tail p) g (d - 1)) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  cases d with
  | zero =>
    cases hp : p 0 <;>
      simp [term, fits, Fin.prod_univ_succ, Equiv.boolArrowEquivProd, hp]
  | succ d =>
    cases hp : p 0 <;> cases hx : f (x 0) <;> cases h1 : fits (Fin.tail p) g d <;>
      cases h2 : fits (Fin.tail p) g (d + 1) <;> cases h3 : f (slot pad (Fin.tail x) g 0) <;>
      simp [term, fits, slot, Fin.prod_univ_succ, Equiv.boolArrowEquivProd,
        hp, hx, hf, h1, h2, h3]
    ring

private theorem errors_succ (x : Fin (k + 1) → X) (p : Fin (k + 1) → Bool) :
    hammingDist (f ∘ x) p = (if f (x 0) ≠ p 0 then 1 else 0) +
      hammingDist (f ∘ Fin.tail x) (Fin.tail p) := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rfl

/-- The signed sum evaluates the product for every predictor with at most `d` mistakes.
The proof cancels a correct coordinate before using the inductive error budget. -/
public theorem sum_shift (R : Type*) [CommRing R] (hf : f pad = true) (x : Fin k → X)
    (p : Fin k → Bool) (d : ℕ) (hp : hammingDist (f ∘ x) p ≤ d) :
    (∑ g : Fin k → Bool → Bool, (∏ i, if g i true then (-1 : R) else 1) *
      if fits p g d then ∏ j : Fin d, if f (slot pad x g j) then (1 : R) else 0 else 0) =
      ∏ i, if f (x i) then (1 : R) else 0 := by
  change (∑ g, term f pad R x p g d) = _
  induction k generalizing d with
  | zero => simp [term, fits, slot, hf]
  | succ k ih =>
    rw [errors_succ] at hp
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool → Bool).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm, Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, sum_head f pad hf, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih (Fin.tail x) (Fin.tail p) d (by lia)]
    by_cases h : f (x 0) = p 0
    · rw [h, sub_self, zero_mul, add_zero]
      rfl
    · rw [ite_eq_left h] at hp
      have hd : d ≠ 0 := by lia
      simp only [ite_eq_right hd, ih (Fin.tail x) (Fin.tail p) (d - 1) (by lia)]
      rw [← add_mul, add_sub_cancel]
      rfl

end Cslib.Circuits.Frontier.Compiler.Prediction
