/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Products of affine forms in topological order

This normal form for witness projection records the affine forms left after cutting the
outputs of the product gates. A gate may use all inputs and any earlier products. Constants
added to a product can be absorbed into the affine forms that read it.

`Zhegalkin.PaddedDecomp` certifies a decomposition of a given Boolean function with explicit
coefficient tables and gate functions. Here the affine maps themselves specify the program,
so the input space can include a quotient and evaluation follows from the dependency order.

## Main definitions

* `Cslib.Circuits.Boolean.WitnessProjection.ProductProgram` records the two factors of each
  product and the final output form.
* `ProductProgram.values` evaluates all products, and `ProductProgram.eval` reads the output.

## Main results

* `ProductProgram.values_eq_iff` characterizes the unique consistent assignment to the cut wires.
* `ProductProgram.eval_eq_sum_prod` expresses evaluation as a sum over all assignments, weighted
  by a product of gate consistency indicators.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

local notation "F" => ZMod 2

/-- A straight-line program over the two-element field with `k` products of affine forms. -/
structure ProductProgram (X : Type*) [AddCommGroup X] [Module F X] (k : ℕ) where
  /-- Left input of each product gate. -/
  left : Fin k → (X × (Fin k → F) →ᵃ[F] F)
  /-- Right input of each product gate. -/
  right : Fin k → (X × (Fin k → F) →ᵃ[F] F)
  /-- Affine output as a function of the inputs and all products. -/
  output : X × (Fin k → F) →ᵃ[F] F
  /-- Both factors of product `i` depend only on the inputs and products before `i`. -/
  previous : ∀ (i : Fin k) (x : X) (z z' : Fin k → F), (∀ j, j < i → z j = z' j) →
    left i (x, z) = left i (x, z') ∧ right i (x, z) = right i (x, z')

namespace ProductProgram

variable {X : Type*} [AddCommGroup X] [Module F X] {k : ℕ} (P : ProductProgram X k) (x : X)

/-- Recompute all gates in parallel for `k` rounds, fixing at least one new gate each round. -/
def values : Fin k → F :=
  (fun (z : Fin k → F) i => P.left i (x, z) * P.right i (x, z))^[k] 0

/-- The computed values are the unique assignment satisfying all gate equations. -/
theorem values_eq_iff (z : Fin k → F) :
    P.values x = z ↔ ∀ i, z i = P.left i (x, z) * P.right i (x, z) := by
  let step := fun (w : Fin k → F) i => P.left i (x, w) * P.right i (x, w)
  have agree (w : Fin k → F) (t : ℕ) (i : Fin k) (hi : i.val < t) :
      step^[t] 0 i = step^[t] w i := by
    induction t generalizing i with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨hl, hr⟩ := P.previous i x (step^[t] 0) (step^[t] w)
        fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))
      exact congrArg₂ (· * ·) hl hr
  have stable (w : Fin k → F) : P.values x = step^[k] w :=
    funext fun i => agree w k i i.isLt
  constructor
  · rintro rfl i
    have h := stable (step 0)
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
    exact congrFun h i
  · intro hz
    exact (stable z).trans (Function.iterate_fixed (f := step) (funext hz).symm k)

/-- Read the final affine output after evaluating the product gates. -/
def eval : F := P.output (x, P.values x)

/-- Any assignment satisfying the gate equations gives the same output. -/
theorem eval_eq_of_consistent (z : Fin k → F)
    (hz : ∀ i, z i = P.left i (x, z) * P.right i (x, z)) :
    P.eval x = P.output (x, z) := by
  rw [eval, (P.values_eq_iff x z).mpr hz]

/-- Summing over all possible product values retains just the consistent assignment. -/
theorem eval_eq_sum_prod :
    P.eval x = ∑ z : Fin k → F, P.output (x, z) *
      ∏ i, (1 + z i + P.left i (x, z) * P.right i (x, z)) := by
  have indicator : ∀ a b : F, 1 + a + b = if a = b then 1 else 0 := by decide
  simp [indicator, Fintype.prod_boole, ← P.values_eq_iff, mul_ite, eval]

-- The second product can use the first as an input.
private example : ∃ Q : ProductProgram (Fin 3 → F) 2,
    ∀ y, Q.eval y = y 0 * y 1 * y 2 := by
  let input (i : Fin 3) : (Fin 3 → F) × (Fin 2 → F) →ᵃ[F] F :=
    (LinearMap.proj i).toAffineMap.comp AffineMap.fst
  let gate (i : Fin 2) : (Fin 3 → F) × (Fin 2 → F) →ᵃ[F] F :=
    (LinearMap.proj i).toAffineMap.comp AffineMap.snd
  let Q : ProductProgram (Fin 3 → F) 2 := {
    left := fun i => if i = 0 then input 0 else gate 0
    right := fun i => input i.succ
    output := gate 1
    previous := by
      intro i _ z z' h
      refine ⟨?_, rfl⟩
      split
      · rfl
      · next hi => exact h 0 (Fin.pos_iff_ne_zero.mpr hi)
  }
  exact ⟨Q, fun _ => rfl⟩

end ProductProgram

end Cslib.Circuits.Boolean.WitnessProjection
