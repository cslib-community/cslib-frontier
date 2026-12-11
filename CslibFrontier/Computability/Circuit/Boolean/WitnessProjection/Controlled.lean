/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Projection
import CslibFrontier.Computability.Circuit.Boolean.Combinators

/-!
# Projecting additional control bits

The same `b` control bits may select every affine form in a product program, including
forms that read earlier products. Inputs to the program may use affine operations on
ordinary and witness bits and arbitrarily many multiplications by functions of the controls.

Fixing the controls selects one program and turns every controlled multiplication into
scalar multiplication. Each setting then costs one projection with the original product
count. A disjunction over the `2 ^ b` settings eliminates the controls as well.

## Main definitions

* `IsControlled` describes expressions built from affine forms, addition and multiplication
  by control functions.

## Main results

* `IsControlled.exists_affine` gives an affine form for any fixed control setting.
* `ProductProgram.complexity_controlled_project_le` bounds the cost of existentially
  projecting both the control bits and the witness bits.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString Finset

local notation "F" => ZMod 2

variable {b : ℕ} {X : Type*} [AddCommGroup X] [Module F X]

/-- A scalar expression on inputs `X` and `b` control bits. Multipliers can be arbitrary
Boolean functions of the controls, independent of the inputs in `X`. -/
inductive IsControlled : ((Fin b → Bool) → X → F) → Prop where
  /-- An affine form on the inputs, including any constant. -/
  | affine (a : X →ᵃ[F] F) : IsControlled fun _ x => a x
  /-- Add any two controlled expressions. -/
  | add {f g : (Fin b → Bool) → X → F} (hf : IsControlled f) (hg : IsControlled g) :
      IsControlled fun u x => f u x + g u x
  /-- Multiply a controlled expression by a function of the controls. -/
  | mul (c : (Fin b → Bool) → Bool) {f : (Fin b → Bool) → X → F} (hf : IsControlled f) :
      IsControlled fun u x => bitVal F (c u) * f u x

/-- Fixing the controls turns the expression into an affine form on the remaining inputs. -/
theorem IsControlled.exists_affine {f : (Fin b → Bool) → X → F} (hf : IsControlled f)
    (u : Fin b → Bool) : ∃ a : X →ᵃ[F] F, f u = ⇑a := by
  induction hf with
  | affine a => exact ⟨a, rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨a', ha'⟩ := ih'
    exact ⟨a + a', funext fun x => congrArg₂ (· + ·) (congrFun ha x) (congrFun ha' x)⟩
  | mul c _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨bitVal F (c u) • a, funext fun x => congrArg (bitVal F (c u) * ·) (congrFun ha x)⟩

-- A control can multiply an expression that already involves another control.
private example : IsControlled (fun (u : Fin 2 → Bool) (x : F × F) =>
    bitVal F (u 0) * (x.1 + bitVal F (u 1) * x.2)) :=
  .mul (fun u => u 0) (.add (.affine (AffineMap.fst : F × F →ᵃ[F] F))
    (.mul (fun u => u 1) (.affine (AffineMap.snd : F × F →ᵃ[F] F))))

-- Multiplying two non-control inputs is outside this class, even with extra controls.
private example : ¬ IsControlled (fun (_ : Fin b → Bool) (x : F × F) => x.1 * x.2) := by
  intro h
  obtain ⟨a, ha⟩ := h.exists_affine (fun _ => false)
  have hlin := a.linear.map_add (1, 0) (0, 1)
  simp [a.decomp', ← ha] at hlin

/-- Project all controls and witnesses. Each control setting may select a different program
with `k` products. The number of controlled multiplications does not affect the bound. -/
theorem ProductProgram.complexity_controlled_project_le {ι : Type*} {n r k : ℕ}
    (P : (Fin b → Bool) → ProductProgram (ι → F) k)
    (a : (Fin b → Bool) → (Fin n → F) × (Fin r → F) → ι → F)
    (ha : ∀ i, IsControlled (fun u x => a u x i))
    (t j budget : ℕ) (hb : t ≤ r → #{J : Finset (Fin k) | #J ≤ j} +
      #{S : Finset (Fin n) | #S ≤ k + 1 - t - j} ≤ budget) :
    complexity interpretation (single fun x : Fin n → Bool =>
      decide (∃ u v, (P u).eval (a u ((fun i => bitVal F (x i)), v)) = 1)) ≤
      2 ^ b * (projectionCost n r k t budget + 1) + 1 := by
  let test (u : Fin b → Bool) (x : Fin n → Bool) :=
    decide (∃ v, (P u).eval (a u ((fun i => bitVal F (x i)), v)) = 1)
  have h (u : Fin b → Bool) :
      complexity interpretation (single (test u)) ≤ projectionCost n r k t budget := by
    choose forms hforms using fun i => (ha i).exists_affine u
    have he : a u = ⇑(AffineMap.pi forms) := funext fun x => funext fun i => congrFun (hforms i) x
    unfold test
    rw [he]
    exact (P u).complexity_project_le (AffineMap.pi forms) t j budget hb
  simpa [test, Fintype.card_fun] using
    complexity_decide_exists_mem_le univ test (fun u _ => h u)

end Cslib.Circuits.Boolean.WitnessProjection
