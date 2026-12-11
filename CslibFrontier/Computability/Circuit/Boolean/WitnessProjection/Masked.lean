/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Parity
public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Program
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Parity tests of an ordered product program

In a test, the program inputs are affine functions of ordinary bits and the free
variables of the test. Cut the product gates and sum over their possible values.
There is exactly one consistent assignment, even if the affine input map has a kernel.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection.ProductProgram

open BitString Finset

local notation "F" => ZMod 2

variable {X : Type*} [AddCommGroup X] [Module F X] {n k d : ℕ}

/-- Parity over a `d`-dimensional family of witnesses. The affine map may include any
ordinary input transformation and may be noninjective on either argument. -/
theorem complexity_masked_le (P : ProductProgram X k)
    (a : (Fin n → F) × (Fin d → F) →ᵃ[F] X) (j : ℕ) :
    complexity interpretation (single fun x : Fin n → Bool =>
      decide ((∑ u, P.eval (a ((fun i => bitVal F (x i)), u))) = 1)) ≤
      parityCost n k 1 d j := by
  let Y := (Fin d → F) × (Fin k → F)
  let W := Fin n → F
  let u : W × Y →ᵃ[F] (Fin d → F) := AffineMap.fst.comp AffineMap.snd
  let z : W × Y →ᵃ[F] (Fin k → F) := AffineMap.snd.comp AffineMap.snd
  let q := (a.comp (AffineMap.fst.prod u)).prod z
  let L : Fin 1 → (W × Y →ᵃ[F] F) := fun _ => P.output.comp q
  let C : Fin k → (W × Y →ᵃ[F] F) := fun i =>
    AffineMap.const F _ 1 + (LinearMap.proj i).toAffineMap.comp z
  let A := fun i => (P.left i).comp q
  let B := fun i => (P.right i).comp q
  have hdim : Module.finrank F Y = k + d := by
    simp only [Y, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, add_comm]
  have he (w : W) : (∑ u, P.eval (a (w, u))) =
      ∑ y : Y, (∏ i, L i (w, y)) * ∏ i, (C i (w, y) + A i (w, y) * B i (w, y)) := by
    simp only [Y, eval_eq_sum_prod, Fintype.sum_prod_type, Fintype.prod_unique]
    rfl
  simp only [he]
  exact complexity_parity_le L C A B hdim j

end Cslib.Circuits.Boolean.WitnessProjection.ProductProgram
