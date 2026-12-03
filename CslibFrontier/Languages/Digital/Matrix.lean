/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Linear
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrices of an affine netlist

A netlist that is affine by structure (`Cslib.Digital.Netlist.isAffine`) has the step map
`x ↦ A u + C x + b` over `𝔽₂` (`Cslib.Digital.Netlist.step_eq_mulVec`), with `b` the step from
the zero inputs and state, and the columns of `A` and `C` read off from the steps from the
unit vectors: `1 + inputs + regs` evaluations of the step map, which `decide` performs for a
concrete netlist. For a netlist that is linear by structure, `b = 0`.

## Main definitions

* `Cslib.Digital.Netlist.inputMatrix`, `Cslib.Digital.Netlist.stateMatrix`.

## Main results

* `Cslib.Digital.Netlist.step_eq_mulVec`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

open Matrix

variable (N : Netlist)

/-- The input matrix: column `j` is the change of the step when input `j` is set, from zero
inputs and state. -/
def inputMatrix : Matrix (Fin N.regs) (Fin N.inputs) Bool :=
  of fun i j => N.step (Pi.single j true) 0 i + N.step 0 0 i

/-- The state matrix: column `j` is the change of the step when flip-flop `j` is set, from zero
inputs and state. -/
def stateMatrix : Matrix (Fin N.regs) (Fin N.regs) Bool :=
  of fun i j => N.step 0 (Pi.single j true) i + N.step 0 0 i

private theorem add_add_self {n : ℕ} (a b : BitString n) : a + b + b = a := by
  funext i
  simp only [Pi.add_apply]
  cases a i <;> cases b i <;> rfl

/-- **The step map of an affine netlist is `u, x ↦ A u + C x + b`**, with `A`, `C` read off
from the steps from the unit vectors and `b` the step from zero. -/
theorem step_eq_mulVec (h : N.isAffine = true) (u : BitString N.inputs)
    (x : BitString N.regs) :
    N.step u x = N.inputMatrix *ᵥ u + N.stateMatrix *ᵥ x + N.step 0 0 := by
  let f := fun z : BitString N.inputs × BitString N.regs => N.step z.1 z.2
  have hA := N.isAffine_step h
  have hg : ∀ z z', f (z + z') + f 0 = (f z + f 0) + (f z' + f 0) := by
    intro z z'
    have := hA z z' 0
    rw [add_zero] at this
    change f (z + z') = f z + f z' + f 0 at this
    rw [this]
    funext i
    simp only [Pi.add_apply]
    cases f z i <;> cases f z' i <;> cases f 0 i <;> rfl
  let L := IsLinearMap.mk' _ (isLinearMap_of_add (fun z => f z + f 0) hg)
  have hC : N.stateMatrix = LinearMap.toMatrix' (L.comp (LinearMap.inr Bool _ _)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hB : N.inputMatrix = LinearMap.toMatrix' (L.comp (LinearMap.inl Bool _ _)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hux : ((u, 0) + (0, x) : BitString N.inputs × BitString N.regs) = (u, x) := by simp
  have := hg (u, 0) (0, x)
  rw [hux] at this
  rw [hC, hB, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  change N.step u x = (f (u, 0) + f 0) + (f (0, x) + f 0) + f 0
  rw [← this]
  exact (add_add_self _ _).symm

end Cslib.Digital.Netlist
