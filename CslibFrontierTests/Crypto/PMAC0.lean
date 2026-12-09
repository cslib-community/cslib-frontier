/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Finite
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for the PMAC0 tag update

The second block receives twice the mask. Replacing it changes the digest and the tag.
The affine hash bound is available at the full prime-sized cap. Above that cap the first
and sixth positions modulo five receive the same mask for every key.
A two-query example checks both numerical collision terms. A zero-query example uses a cap
above the modulus.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability

private def key : PMAC0Key 5 Unit Bool := ⟨1, (), true⟩

private def inner (_ : Unit) (a : ZMod 5) : BitString 1 := fun _ => decide (a = 3)

private def outer (k : Bool) (tag : BitString 1) : BitString 1 := tag + (fun _ => k)

private def message : {xs : List (ZMod 5) // xs.length ≤ 2} := ⟨[0, 1], by decide⟩

-- The shifted blocks are 1 and 3. The outer function flips the one-bit digest.
example : pmac0 inner outer key message 0 = false := by decide

-- The edited second block shifts to 4, so the new digest is zero and the tag is one.
example :
    pmac0Update inner outer outer key (pmac0 inner outer key message) (1 : Fin 2) 1 2 0 = true := by
  decide


-- One-based positions 1 through 5 have distinct residues, including zero.
example : Probability.IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
    (pmac0MaskedBlock (ℓ := 5)) (1 / (5 : ENNReal)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact isUniversalHash_pmac0MaskedBlock le_rfl

-- Positions 1 and 6 agree modulo five. The equality holds for every mask key.
example (mask : ZMod 5) :
    pmac0MaskedBlock mask (0, (0 : Fin 6)) = pmac0MaskedBlock mask (0, (5 : Fin 6)) := by
  change 0 + ((1 : ℕ) : ZMod 5) * mask = 0 + ((6 : ℕ) : ZMod 5) * mask
  rw [show ((6 : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) by decide]

/-- Bounded residue lists are finite by Mathlib's bounded-length theorem. -/
noncomputable local instance instFintypeBoundedResidueLists {ℓ : ℕ} :
    Fintype {xs : List (ZMod 5) // xs.length ≤ ℓ} :=
  (List.finite_length_le (ZMod 5) ℓ).fintype

private def twoQueries : Adversary {xs : List (ZMod 5) // xs.length ≤ 1} Bool :=
  collisionDistinguisher ⟨[0], by decide⟩ ⟨[1], by decide⟩

-- Two queries of at most one block give one pair for each collision bound.
example (F₁ : Unit → ZMod 5 → BitString 2) (F₂ : Unit → BitString 2 → Bool) :
    ∃ (B₁ : Adversary (ZMod 5) (BitString 2)) (B₂ : Adversary (BitString 2) Bool),
      B₁.IsQueryBounded 2 ∧ B₂.IsQueryBounded 2 ∧
        (advantage (fun
          | ((mask, inner), outer) => pmac0 F₁ F₂ (⟨mask, inner, outer⟩ : PMAC0Key 5 Unit Unit))
          twoQueries : ENNReal) ≤
        advantage F₂ B₂ + ((advantage F₁ B₁ + 1 / 5) + 1 / 4) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hQ : twoQueries.IsQueryBounded 2 := isQueryBounded_collisionDistinguisher _ _
  obtain ⟨h₁, h₂, hAdv⟩ := advantage_pmac0_finite_le F₁ F₂ hQ
  refine ⟨_, _, h₁, h₂, ?_⟩
  norm_num [Nat.choose_self] at hAdv ⊢
  exact hAdv

example (F : Unit → {xs : List (ZMod 5) // xs.length ≤ 6} → Bool) :
    advantage F (ProbOracleComp.sample (ProbComp.uniform Bool)) = 0 :=
  advantage_eq_zero_of_isQueryBounded_zero F (.sample _)

end Cslib.Crypto.PRF.Tests
