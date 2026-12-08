/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SubclassBarrier

/-!
# Tests for subclass natural-proofs barriers and the `AC⁰` escape

Client-level API checks (under ordinary `import`), concrete `noConstantRestriction` membership and
non-membership witnesses, and a closed `AC⁰` instantiation of `not_isExponentiallySecure_of_AC0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.SubclassBarrier

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.NaturalProof

/-- Constant functions have a trivial constant restriction (`PartialAssignment.empty`) leaving all
`n` coordinates free. -/
example : (fun _ : BitString 2 => false) ∉ noConstantRestriction (fun _ => 2) 2 := by
  intro h
  refine h ⟨PartialAssignment.empty, ?_, false, fun _ _ => rfl⟩
  simp only [PartialAssignment.free_empty, Finset.card_univ, Fintype.card_fin, le_rfl]

/-- Two-bit parity `x 0 ^^ x 1` admits no constant restriction leaving `≥ 1` coordinate free. -/
example : (fun x : BitString 2 => x 0 ^^ x 1) ∈ noConstantRestriction (fun _ => 1) 2 := by
  rintro ⟨ρ, hcard, b, hb⟩
  obtain ⟨⟨k, hlt⟩, hi⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  rcases k with _ | _ | k
  · have hi0 : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
    rw [hi0] at hi
    have hnone : ρ 0 = none := PartialAssignment.mem_free.1 hi
    let z : BitString 2 := ρ.fill (fun _ => false)
    have h0 : (z 0 ^^ z 1) = b := hb z (ρ.agrees_fill (fun _ => false))
    have h1 : ((Function.update z 0 true) 0 ^^ (Function.update z 0 true) 1) = b := by
      rw [← PartialAssignment.fill_update_of_eq_none hnone]
      exact hb _ (ρ.agrees_fill _)
    have hz0 : z 0 = false := PartialAssignment.fill_of_eq_none hnone (fun _ => false)
    have hu0 : Function.update z 0 true 0 = true := Function.update_self 0 true z
    have hu1 : Function.update z 0 true 1 = z 1 := Function.update_of_ne (by decide) true z
    rw [hz0] at h0
    rw [hu0, hu1] at h1
    cases z 1 <;> cases b <;> simp_all
  · have hi1 : (⟨1, hlt⟩ : Fin 2) = 1 := rfl
    rw [hi1] at hi
    have hnone : ρ 1 = none := PartialAssignment.mem_free.1 hi
    let z : BitString 2 := ρ.fill (fun _ => false)
    have h0 : (z 0 ^^ z 1) = b := hb z (ρ.agrees_fill (fun _ => false))
    have h1 : ((Function.update z 1 true) 0 ^^ (Function.update z 1 true) 1) = b := by
      rw [← PartialAssignment.fill_update_of_eq_none hnone]
      exact hb _ (ρ.agrees_fill _)
    have hz1 : z 1 = false := PartialAssignment.fill_of_eq_none hnone (fun _ => false)
    have hu1 : Function.update z 1 true 1 = true := Function.update_self 1 true z
    have hu0 : Function.update z 1 true 0 = z 0 := Function.update_of_ne (by decide) true z
    rw [hz1] at h0
    rw [hu0, hu1] at h1
    cases z 0 <;> cases b <;> simp_all
  · omega

/-- Closed `AC⁰` instantiation of `not_isExponentiallySecure_of_AC0` (discharging all hypotheses on
a concrete depth-`1`, size-`1` constant-`false` keyed family via `Unbounded.constCircuit`). -/
example : IsNatural PPoly (noConstantRestriction (fun n => Nat.log 2 n + 3)) ∧
    IsUseful AC0 (noConstantRestriction (fun n => Nat.log 2 n + 3)) ∧
    ¬ Crypto.PRG.IsExponentiallySecure
        (fun (n : ℕ) (_ : BitString n) (_ : BitString n) => false) := by
  refine ⟨isNatural_and_isUseful_AC0_noConstantRestriction_log.1,
    isNatural_and_isUseful_AC0_noConstantRestriction_log.2, ?_⟩
  refine not_isExponentiallySecure_of_AC0 (d := 1) (s := fun _ => 1)
    (PolynomiallyBounded.const 1) fun n _ => ?_
  refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, ?_,
    Unbounded.depth_constCircuit_le false, (Unbounded.size_constCircuit false).le⟩
  intro x
  funext j
  rw [Unbounded.eval_constCircuit, single]

end CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.SubclassBarrier
