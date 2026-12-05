/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Linear
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CslibFrontier.Foundations.Data.BitString.AffineSubspace

/-!
# The matrices of an affine netlist

A netlist that is affine by structure (`Cslib.Digital.Netlist.isAffine`) has the step map
`x ↦ A u + C x + b` over `𝔽₂` (`Cslib.Digital.Netlist.step_eq_mulVec`), with `b` the step from
the zero inputs and state, and the columns of `A` and `C` the changes of the step from `b` at
the basis vectors: the coefficients are determined by the values of the step map at zero and at
the `inputs + regs` basis vectors. For a netlist that is linear by structure, `b = 0`. The
matrices are defined entry by entry, with no sharing of these values, so nothing bounds how many
times `decide` evaluates the step map when it computes them for a concrete netlist.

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

/-- **The step map of an affine netlist is `u, x ↦ A u + C x + b`**, with `A`, `C` read off
from the steps from the unit vectors and `b` the step from zero. -/
theorem step_eq_mulVec (h : N.isAffine = true) (u : BitString N.inputs)
    (x : BitString N.regs) :
    N.step u x = N.inputMatrix *ᵥ u + N.stateMatrix *ᵥ x + N.step 0 0 := by
  have hC : N.stateMatrix =
      LinearMap.toMatrix' ((N.isAffine_step h).linearMap.comp (LinearMap.inr Bool _ _)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hB : N.inputMatrix =
      LinearMap.toMatrix' ((N.isAffine_step h).linearMap.comp (LinearMap.inl Bool _ _)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hux : ((u, 0) + (0, x) : BitString N.inputs × BitString N.regs) = (u, x) := by simp
  rw [hC, hB, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, hux,
    BitString.IsAffine.linearMap_apply]
  funext i
  change N.step u x i = N.step u x i + N.step 0 0 i + N.step 0 0 i
  cases N.step u x i <;> cases N.step 0 0 i <;> rfl

end Cslib.Digital.Netlist
