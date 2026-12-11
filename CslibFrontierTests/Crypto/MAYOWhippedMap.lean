/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MAYO.WhippedMap
import Mathlib.Data.ZMod.Basic

set_option linter.privateModule false

/-!
# Tests for MAYO's whipped MQ map and oil-space linearization

These ordinary-module characteristic-two clients instantiate `k = 2` over `ZMod 2` using
`Cslib.MultivariateQuadraticMap.ofMatrices`. They check:

* exact diagonal and strictly upper (`i < j`) off-diagonal evaluation, with a nonzero `i < j`
  contribution that catches dropping the off-diagonal term;
* invariance under modifying the unused `i > j` operator `E 1 0`;
* vanishing of `P*` on a nontrivial product oil vector `o ∈ O^2` alongside a non-oil vector where
  `P*` is nonzero;
* affine linearization and a checked verification-equation instance `P*(v + o) + L(v + o) = t`
  with an explicit nonzero linear term `L`, plus a failing oil vector.
-/

open Matrix

namespace CslibFrontierTests.Crypto.MAYOWhippedMap

open Cslib Cslib.Crypto.MAYO

/-- Two-coordinate quadratic map over `ZMod 2`: `P₀(x) = x₀² + x₀ x₁` and `P₁(x) = x₀ x₁`, both
vanishing whenever `x₀ = 0`. -/
private abbrev mayoMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => !![1, 1; 0, 0]
  | 1 => !![0, 1; 0, 0]

/-- The base multivariate quadratic map `P : (ZMod 2)^2 → (ZMod 2)^2`. -/
private abbrev baseMap : MultivariateQuadraticMap (ZMod 2) (Fin 2) (Fin 2) :=
  MultivariateQuadraticMap.ofMatrices mayoMatrices

/-- The one-dimensional oil subspace `O = {x | x 0 = 0} ⊆ (ZMod 2)^2`. -/
private abbrev oilSpace : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  LinearMap.ker (LinearMap.proj 0)

/-- Public mixing operators `Eᵢⱼ : (ZMod 2)^2 →ₗ (ZMod 2)^2` for `k = 2`. -/
private abbrev mixingE : Fin 2 → Fin 2 → ((Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
  | 0, 0 => (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin
  | 0, 1 => (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin
  | 1, 0 => 0
  | 1, 1 => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin

/-- Variant mixing operators changing only the strictly lower entry `E 1 0` (unused by `i < j`). -/
private abbrev mixingEAltLower : Fin 2 → Fin 2 → ((Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
  | 1, 0 => (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin
  | i, j => mixingE i j

/-- Explicit nonzero message/salt-dependent linear map `L : ((ZMod 2)^2)^2 →ₗ (ZMod 2)^2`. -/
private abbrev messageLinear : (Fin 2 → Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x 0 0 + x 1 1, x 0 1 + x 1 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [mul_add]

private theorem baseMap_vanishesOn_oilSpace :
    MultivariateQuadraticMap.VanishesOn baseMap oilSpace := by
  intro o ho
  have h0 : o 0 = 0 := by
    simpa only [oilSpace, LinearMap.mem_ker, LinearMap.proj_apply] using ho
  funext u
  fin_cases u <;>
    simp [baseMap, mayoMatrices, dotProduct, mulVec, h0]

/-- Concrete vinegar pair `v = (![1, 0], ![0, 0])`. -/
private abbrev vinegar : Fin 2 → Fin 2 → ZMod 2 := ![ ![1, 0], ![0, 0] ]

/-- Nontrivial product oil vector `o = (![0, 1], ![0, 1]) ∈ O^2` (both blocks nonzero). -/
private abbrev oilVec : Fin 2 → Fin 2 → ZMod 2 := ![ ![0, 1], ![0, 1] ]

/-- A second nontrivial product oil vector `o' = (![0, 0], ![0, 1]) ∈ O^2` failing the target
equation. -/
private abbrev wrongOilVec : Fin 2 → Fin 2 → ZMod 2 := ![ ![0, 0], ![0, 1] ]

/-- Combined candidate signature `x = v + o = (![1, 1], ![0, 1])`. -/
private abbrev sigVec : Fin 2 → Fin 2 → ZMod 2 := vinegar + oilVec

/-- Target vector `t = ![1, 0]`. -/
private abbrev target : Fin 2 → ZMod 2 := ![1, 0]

/-! ### Oil-space membership, non-triviality, and vanishing of `P*` on `O^2` -/

private theorem oilVec_mem : oilVec ∈ oilProductSpace oilSpace 2 := by
  rw [mem_oilProductSpace]
  intro i
  fin_cases i <;> rfl

example : oilVec ≠ 0 := by decide

example : oilVec 0 ≠ 0 ∧ oilVec 1 ≠ 0 := by decide

example : whippedMap baseMap mixingE oilVec = 0 :=
  vanishesOn_whippedMap baseMap_vanishesOn_oilSpace oilVec oilVec_mem

-- Non-vacuity: `P*` does not vanish outside `O^2`.
example : vinegar ∉ oilProductSpace oilSpace 2 := by
  intro h
  have h0 : vinegar 0 ∈ oilSpace := (mem_oilProductSpace.mp h) 0
  simp [oilSpace, vinegar] at h0

example : whippedMap baseMap mixingE vinegar ≠ 0 := by decide

/-! ### Off-diagonal `i < j` contribution and `i > j` boundary -/

-- The off-diagonal `i < j` term `E 0 1 (P'(x 0, x 1))` is nonzero (`![1, 0]`).
example :
    mixingE 0 1 (QuadraticMap.polar baseMap (sigVec 0) (sigVec 1)) = ![1, 0] := by decide

example :
    mixingE 0 1 (QuadraticMap.polar baseMap (sigVec 0) (sigVec 1)) ≠ 0 := by decide

-- Dropping the `i < j` term yields `![0, 1]`, strictly different from `P*(sigVec) = ![1, 1]`.
example : whippedMap baseMap mixingE sigVec = ![1, 1] := by decide

example : (∑ i : Fin 2, mixingE i i (baseMap (sigVec i))) = ![0, 1] := by decide

example :
    whippedMap baseMap mixingE sigVec ≠ ∑ i : Fin 2, mixingE i i (baseMap (sigVec i)) := by
  decide

-- Changing only the strictly lower entry `E 1 0` leaves `P*` unchanged.
example : whippedMap baseMap mixingEAltLower sigVec = whippedMap baseMap mixingE sigVec := by
  decide

/-! ### Affine linearization and checked verification equation with explicit `L` -/

-- The explicit linear map `L` contributes a nonzero term at `v + o`.
example : messageLinear sigVec = ![0, 1] ∧ messageLinear sigVec ≠ 0 := by decide

-- Direct check of the affine linearization identity `P*(v + o) + L(v + o) = ...`.
example :
    whippedMap baseMap mixingE (vinegar + oilVec) + messageLinear (vinegar + oilVec) =
      (whippedMap baseMap mixingE vinegar + messageLinear vinegar) +
        whippedLinearMap baseMap mixingE messageLinear vinegar oilVec :=
  whippedMap_add_linear_of_mem baseMap_vanishesOn_oilSpace messageLinear vinegar oilVec_mem

-- Checked verification equation via the general linear-system equivalence theorem:
-- solving `whippedLinearMap ... vinegar oilVec = target - (P*(vinegar) + L(vinegar))` yields
-- `P*(vinegar + oilVec) + L(vinegar + oilVec) = target`.
example :
    whippedMap baseMap mixingE (vinegar + oilVec) + messageLinear (vinegar + oilVec) = target :=
  (whippedMap_add_linear_eq_iff baseMap_vanishesOn_oilSpace messageLinear vinegar oilVec_mem
    target).mpr (by decide)

-- Independent direct evaluation of the verification equation and a failing oil-vector instance.
example :
    whippedMap baseMap mixingE (vinegar + oilVec) + messageLinear (vinegar + oilVec) = target := by
  decide

example : wrongOilVec ∈ oilProductSpace oilSpace 2 := by
  rw [mem_oilProductSpace]
  intro i
  fin_cases i <;> rfl

example :
    whippedMap baseMap mixingE (vinegar + wrongOilVec) + messageLinear (vinegar + wrongOilVec) ≠
      target := by
  decide

end CslibFrontierTests.Crypto.MAYOWhippedMap
