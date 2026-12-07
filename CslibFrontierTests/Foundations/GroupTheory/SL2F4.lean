/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.GroupTheory.SL2F4

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.SL2F4`

Concrete checks for `GF4` arithmetic, the isomorphism `SL₂(𝔽₄) ≃* A₅`, `sigmaSL2`,
symplectic transvection decomposition, and the involution gadget.
-/

public section

namespace CslibFrontierTests.SL2F4

open Cslib.GF4

-- Basic arithmetic in `GF4` (`ω² = ω + 1`, `ω³ = 1`, characteristic 2).
example : omega * omega = omegaSq ∧ omega + 1 = omegaSq ∧
    omega * omegaSq = (1 : Cslib.GF4) ∧ omega + omega = (0 : Cslib.GF4) := by
  decide

-- `ofZMod2` maps `0 ↦ 0` and `1 ↦ 1`, and `GF4` has cardinality `4`.
example : ofZMod2 0 = 0 ∧ ofZMod2 1 = 1 ∧ Fintype.card Cslib.GF4 = 4 :=
  ⟨by decide, by decide, card_eq_four⟩

-- `sigmaSL2` has order 5, trace `ω`, `(0, 1)`-entry `1`, and maps to a 5-cycle in `A₅`.
example : sigmaSL2 ^ 5 = 1 ∧ sigmaSL2 ≠ 1 ∧ sigmaSL2.val.trace = omega ∧
    sigmaSL2.val 0 1 = 1 :=
  ⟨by decide, by decide, trace_sigmaSL2, sigmaSL2_apply_01⟩

example : Equiv.Perm.IsFiveCycle
    ((sl2GF4EquivAlternatingGroup sigmaSL2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) :=
  isFiveCycle_sigmaSL2

-- Symplectic transvections square to `1`, have nilpotent perturbation, and factor `sigmaSL2`.
example : sympTransvectionSL (p1Rep 0) 1 = involutionT0 ∧
    sympTransvectionSL (p1Rep 0) omega * sympTransvectionSL (p1Rep 4) 1 = sigmaSL2 ∧
    (sympTransvection (p1Rep 3) omega - 1) ^ 2 = 0 := by
  decide

example : sympTransvectionSL (p1Rep 3) omega * sympTransvectionSL (p1Rep 3) omega = 1 :=
  sympTransvectionSL_mul_self (p1Rep 3) omega

-- `involutionT0` is an order-2 element transported to an involution in `A₅`, and the gadget holds.
example : involutionT0 * involutionT0 = 1 ∧ involutionT0 ≠ 1 ∧
    (sl2GF4EquivAlternatingGroup involutionT0) ^ 2 = 1 :=
  ⟨involutionT0_mul_self, involutionT0_ne_one, by
    rw [← map_pow, sq, involutionT0_mul_self, map_one]⟩

example : ∃ (gu₁ gu₂ gu₃ gv₁ gv₂ gv₃ : SL2),
      let u₁ := gu₁ * involutionT0 * gu₁⁻¹
      let u₂ := gu₂ * involutionT0 * gu₂⁻¹
      let u₃ := gu₃ * involutionT0 * gu₃⁻¹
      let v₁ := gv₁ * involutionT0 * gv₁⁻¹
      let v₂ := gv₂ * involutionT0 * gv₂⁻¹
      let v₃ := gv₃ * involutionT0 * gv₃⁻¹
      u₁ * u₂ * u₃ = 1 ∧ v₁ * v₂ * v₃ = 1 ∧
        u₁ * v₁ * u₂ * v₂ * u₃ * v₃ = involutionT0 :=
  exists_involutionT0_and_gadget

end CslibFrontierTests.SL2F4
