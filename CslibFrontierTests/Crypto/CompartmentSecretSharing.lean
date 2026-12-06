/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Compartment
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Conjunctive and Disjunctive Shamir Compartment Secret Sharing

Concrete checks and boundary probes for
`CslibFrontier/Crypto/Protocols/SecretSharing/Compartment.lean`:

1. **Asymmetric 2-compartment parameterization over `ZMod 7`:** compartment `0` has
   `(t₀ = 1, n₀ = 3)` and compartment `1` has `(t₁ = 2, n₁ = 4)` (`7` parties total).
2. **Concrete authorization and empty-compartment boundaries (`decide`):** checks `Member`
   cardinality, `compSlice` counts, authorized vs unauthorized coalitions under `conjAccess` and
   `disjAccess` (including leaking all `3/3` shares of compartment `0` with `2/4 ≤ t₁` shares of
   compartment `1`), and the degenerate `m = 0` boundary (`conjAccess` vacuously authorizes `∅`,
   while `disjAccess` does not).
3. **Negative key-distribution boundary (`negative_boundary_witnesses`):** a fixed
   (non-translation-invariant) key distribution `PMF.pure disjKey7` leaks distinct shares for
   secrets `0` and `1` on an unauthorized coalition.
-/

public section

namespace CslibFrontierTests.Crypto.CompartmentSecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Compartment

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Asymmetric two-compartment sizes `(n₀ = 3, n₁ = 4)`. -/
abbrev asymSizes : Fin 2 → ℕ
  | 0 => 3
  | 1 => 4

/-- Shamir parameters for `(t₀ = 1, n₀ = 3)` and `(t₁ = 2, n₁ = 4)` over `ZMod 7`. -/
@[expose] def compParams7 : ∀ j : Fin 2, Shamir.Params (ZMod 7) (Fin (asymSizes j))
  | 0 =>
    { threshold := 1
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  | 1 =>
    { threshold := 2
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }

/-- Empty compartment configuration (`m = 0`) for degenerate boundary checks. -/
@[expose] def emptySizes : Fin 0 → ℕ := Fin.elim0

/-- Empty compartment Shamir parameters over `ZMod 7`. -/
@[expose] def emptyComp7 : ∀ j : Fin 0, Shamir.Params (ZMod 7) (Fin (emptySizes j)) :=
  fun j => j.elim0

/-- Conjunctive-authorized coalition: `2` members from comp `0` and `3` members from comp `1`. -/
@[expose] def coalitionConjAuth : Finset (Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩}

/-- Coalition holding **all `3/3` members** of compartment `0` and `2/4 ≤ t₁` of compartment `1`. -/
@[expose] def coalitionLeakComp0 : Finset (Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 2⟩}

/-- Coalition authorized in `disjAccess` via compartment `0` alone (`2/3` in comp `0`, `0/4` in
comp `1`). -/
@[expose] def coalitionDisjAuth0 : Finset (Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 2⟩}

/-- Coalition unauthorized in both schemes: `1/3 ≤ t₀` in comp `0` and `2/4 ≤ t₁` in comp `1`. -/
@[expose] def coalitionDisjUnauth : Finset (Member asymSizes) :=
  {⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 3⟩}

/-- Fixed disjunctive key over `ZMod 7`. -/
@[expose] def disjKey7 : DisjKey (ZMod 7) asymSizes compParams7
  | 0 => ![5]
  | 1 => ![1, 6]

/-- Decision checks on compartment sizes, slices, `conjAccess`, `disjAccess`, and `m = 0`. -/
theorem access_structure_boundaries_decide :
    Fintype.card (Member asymSizes) = 7 ∧
      (compSlice coalitionLeakComp0 0).card = 3 ∧
      (compSlice coalitionLeakComp0 1).card = 2 ∧
      (conjAccess asymSizes compParams7).authorized coalitionConjAuth ∧
      ¬ (conjAccess asymSizes compParams7).authorized coalitionLeakComp0 ∧
      ¬ (conjAccess asymSizes compParams7).authorized coalitionDisjAuth0 ∧
      (disjAccess asymSizes compParams7).authorized coalitionDisjAuth0 ∧
      (disjAccess asymSizes compParams7).authorized coalitionLeakComp0 ∧
      ¬ (disjAccess asymSizes compParams7).authorized coalitionDisjUnauth ∧
      (conjAccess emptySizes emptyComp7).authorized ∅ ∧
      ¬ (disjAccess emptySizes emptyComp7).authorized ∅ := by
  decide

/-- Negative boundary: a fixed key distribution `PMF.pure disjKey7` violates view
indistinguishability on `coalitionDisjUnauth`. -/
theorem negative_boundary_witnesses :
    AccessStructure.viewDistOf (PMF.pure disjKey7) (disjShare compParams7)
        coalitionDisjUnauth 0 ≠
      AccessStructure.viewDistOf (PMF.pure disjKey7) (disjShare compParams7)
        coalitionDisjUnauth 1 := by
  intro heq
  have hmem : (⟨0, 1⟩ : Member asymSizes) ∈ coalitionDisjUnauth := by decide
  have hview :
      (fun p : coalitionDisjUnauth => disjShare compParams7 disjKey7 0 p.val) =
        (fun p : coalitionDisjUnauth => disjShare compParams7 disjKey7 1 p.val) := by
    have hmap := congrArg (· (fun p : coalitionDisjUnauth =>
        disjShare compParams7 disjKey7 0 p.val)) heq
    by_contra hne
    simp [AccessStructure.viewDistOf, hne] at hmap
  have hpt := congrFun hview ⟨⟨0, 1⟩, hmem⟩
  have hd :
      Shamir.share (compParams7 0) (disjKey7 0) 0 1 ≠
        Shamir.share (compParams7 0) (disjKey7 0) 1 1 := by
    simp only [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
    intro h
    exact (by decide : (0 : ZMod 7) ≠ 1) (add_right_cancel h)
  exact hd hpt

end CslibFrontierTests.Crypto.CompartmentSecretSharing
