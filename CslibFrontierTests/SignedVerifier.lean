/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.Compiler.SignedVerifier
import Mathlib.Data.ZMod.Basic

/-! The public bit marks the positive output, and the private guess marks the negative
output. Their simultaneous occurrence contributes zero. Summing over the two guesses
gives opposite signed counts on the two public inputs. -/

set_option linter.privateModule false

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Frontier

private def verifier : Circuit (fullSignature 2 Bool) (1 + 1) 2 := Circuit.wiring _ id

private theorem count (R : Type) [CommRing R] (b : Bool) :
    signedPathCount R (g := 1) verifier (fun _ : Fin 1 => b) = if b then 1 else -1 := by
  rw [signedPathCount, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  change ((if b then (1 : R) else 0) - 1) + ((if b then 1 else 0) - 0) = _
  cases b <;> simp

example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork ℤ (Fin 1) V E), N.Trivalent ∧ N.volume ≤ 35 ∧
        N.contraction (fun _ => false) = -1 ∧ N.contraction (fun _ => true) = 1 := by
  obtain ⟨V, E, iV, iE, dE, N, hN, hv, hc⟩ :=
    Compiler.exists_signedPathCount_network ℤ (ℓ := 1) (g := 1) verifier
  exact ⟨V, E, iV, iE, dE, N, hN, hv, (hc _).trans (count ℤ false), (hc _).trans (count ℤ true)⟩

example : signedPathCount (ZMod 2) (g := 1) verifier (fun _ : Fin 1 => false) = 1 := by
  rw [← map_signedPathCount (Int.castRingHom (ZMod 2)), count]
  decide
