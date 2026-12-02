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
# Tests for Conjunctive and Disjunctive Compartment Secret Sharing

Concrete checks and boundary probes for
`CslibFrontier/Crypto/Protocols/SecretSharing/Compartment.lean`:

1. **Asymmetric 2-compartment parameterizations over `ZMod 7` and `ZMod 11`:** compartment `0` has
   `(t₀ = 1, n₀ = 3)` and compartment `1` has `(t₁ = 2, n₁ = 4)` (`7` parties total).
2. **Conjunctive (`AND`) reconstruction and full-compartment-leakage privacy:** authorized
   coalitions `(2/3, 3/4)` reconstruct every secret, while an unauthorized coalition holding **all
   shares** of compartment `0` plus `2/4 ≤ t₁` shares of compartment `1` still gets
   secret-independent joint views, guessing probability `1 / q`, and zero mutual information.
3. **Disjunctive (`OR`) reconstruction and simultaneous joint uniformity:** `(2/3, 0/4)`
   reconstructs from compartment `0` alone, while `(1/3, 2/4)` induces the exact uniform
   distribution over `(ZMod 7)^3` (`(343 : ℝ≥0∞)⁻¹`) and `(ZMod 11)^3` (`(1331 : ℝ≥0∞)⁻¹`).
4. **Negative boundaries:** authorized coalitions recognize the secret with probability `1 ≠ 1 / q`,
   fixed (non-translation-invariant) keys leak distinct shares for `0` vs `1`, and `m = 0` empty
   compartments render `conjAccess` vacuously authorize `∅` (impossible to satisfy
   `PerfectlyCorrect`) while leaving `disjAccess` unsatisfiable.
-/

public section

namespace CslibFrontierTests.Crypto.CompartmentSecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Compartment
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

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

/-- Shamir parameters for `(t₀ = 1, n₀ = 3)` and `(t₁ = 2, n₁ = 4)` over `ZMod 11`. -/
@[expose] def compParams11 : ∀ j : Fin 2, Shamir.Params (ZMod 11) (Fin (asymSizes j))
  | 0 =>
    { threshold := 1
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 11)
      point_injective := by decide
      point_nonzero := by decide }
  | 1 =>
    { threshold := 2
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 11)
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

/-- Fixed conjunctive key over `ZMod 7`. -/
@[expose] def conjKey7 : ConjKey (ZMod 7) asymSizes compParams7 where
  outer := ![4]
  inner
    | 0 => ![3]
    | 1 => ![2, 5]

/-- Fixed disjunctive key over `ZMod 7`. -/
@[expose] def disjKey7 : DisjKey (ZMod 7) asymSizes compParams7
  | 0 => ![5]
  | 1 => ![1, 6]

/-- Fixed conjunctive key over `ZMod 11`. -/
@[expose] def conjKey11 : ConjKey (ZMod 11) asymSizes compParams11 where
  outer := ![6]
  inner
    | 0 => ![4]
    | 1 => ![3, 8]

/-- Fixed disjunctive key over `ZMod 11`. -/
@[expose] def disjKey11 : DisjKey (ZMod 11) asymSizes compParams11
  | 0 => ![7]
  | 1 => ![2, 9]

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact conjAccess_authorized_empty_of_zero emptyComp7
  · exact disjAccess_not_authorized_of_zero emptyComp7 ∅

/-- Over `ZMod 7`, conjunctive sharing reconstructs on `coalitionConjAuth`, while leaking all
`3/3` shares of compartment `0` plus `2/4` shares of compartment `1` keeps the restricted share
distribution secret-independent with guessing probability `1 / 7` and zero mutual information. -/
theorem conjunctive_reconstruction_and_leak_privacy_zmod7 (s : ZMod 7) :
    conjReconstruct compParams7 coalitionConjAuth
        (fun p => conjShare compParams7 conjKey7 s p.val) = s ∧
      ((conjUniformAccessScheme compParams7).shareDist
          (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7)) 0).map
          coalitionLeakComp0.restrict =
        ((conjUniformAccessScheme compParams7).shareDist
            (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7)) 5).map
            coalitionLeakComp0.restrict ∧
      (conjUniformAccessScheme compParams7).recognizeCoalitionDist
          (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7))
          coalitionLeakComp0 true = (7 : ℝ≥0∞)⁻¹ ∧
      mutualInfo (jointSecretView
        (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7))
        (conjUniformAccessScheme compParams7).share coalitionLeakComp0
        (uniformOfFintype (ZMod 7))) = 0 := by
  have hauth : (conjAccess asymSizes compParams7).authorized coalitionConjAuth := by decide
  have hunauth : ¬ (conjAccess asymSizes compParams7).authorized coalitionLeakComp0 := by decide
  refine ⟨conjReconstruct_conjShare compParams7 conjKey7 s hauth,
    conjUniform_shareDist_restrict_eq compParams7 hunauth 0 5, ?_,
    conjUniform_mutualInfo_eq_zero compParams7 hunauth (uniformOfFintype (ZMod 7))⟩
  simpa [ZMod.card 7] using
    (conjUniformAccessScheme compParams7).recognizeCoalitionDist_true_of_not_authorized
      (Set.mem_singleton _) (s := coalitionLeakComp0) hunauth

/-- Over `ZMod 7`, disjunctive sharing reconstructs from compartment `0` alone (`2/3`), while
coalition `coalitionDisjUnauth` (`1/3, 2/4`) receives the exact uniform distribution over
`(ZMod 7)^3` (mass `(343 : ℝ≥0∞)⁻¹` on every concrete view). -/
theorem disjunctive_reconstruction_and_joint_uniformity_zmod7 (s : ZMod 7)
    (v : coalitionDisjUnauth → ZMod 7) :
    disjReconstruct compParams7 coalitionDisjAuth0
        (fun p => disjShare compParams7 disjKey7 s p.val) = s ∧
      (disjUniformAccessScheme compParams7).viewDist
          (uniformOfFintype (DisjKey (ZMod 7) asymSizes compParams7))
          coalitionDisjUnauth s v = (343 : ℝ≥0∞)⁻¹ ∧
      (disjUniformAccessScheme compParams7).recognizeCoalitionDist
          (uniformOfFintype (DisjKey (ZMod 7) asymSizes compParams7))
          coalitionDisjUnauth true = (7 : ℝ≥0∞)⁻¹ := by
  have h0 : (compParams7 0).threshold + 1 ≤ (compSlice coalitionDisjAuth0 0).card := by decide
  have hunauth : ¬ (disjAccess asymSizes compParams7).authorized coalitionDisjUnauth := by decide
  have hcard : Fintype.card (coalitionDisjUnauth → ZMod 7) = 343 := by
    have hc : coalitionDisjUnauth.card = 3 := by decide
    rw [Fintype.card_fun, Fintype.card_coe, hc, ZMod.card]
    norm_num
  refine ⟨disjReconstruct_of_compartment compParams7 disjKey7 s 0 h0, ?_, ?_⟩
  · rw [disjUniform_viewDist_eq compParams7 hunauth s, PMF.uniformOfFintype_apply, hcard]
    norm_num
  · simpa [ZMod.card 7] using
      (disjUniformAccessScheme compParams7).recognizeCoalitionDist_true_of_not_authorized
        (Set.mem_singleton _) (s := coalitionDisjUnauth) hunauth

/-- Over `ZMod 11`, both conjunctive (leakage-resilient `1 / 11`) and disjunctive (single-comp
reconstruction and exact `(1331 : ℝ≥0∞)⁻¹` uniform marginal over `(ZMod 11)^3`) properties hold. -/
theorem conjunctive_and_disjunctive_zmod11 (s : ZMod 11) (v : coalitionDisjUnauth → ZMod 11) :
    conjReconstruct compParams11 coalitionConjAuth
        (fun p => conjShare compParams11 conjKey11 s p.val) = s ∧
      (conjUniformAccessScheme compParams11).recognizeCoalitionDist
          (uniformOfFintype (ConjKey (ZMod 11) asymSizes compParams11))
          coalitionLeakComp0 true = (11 : ℝ≥0∞)⁻¹ ∧
      disjReconstruct compParams11 coalitionDisjAuth0
        (fun p => disjShare compParams11 disjKey11 s p.val) = s ∧
      (disjUniformAccessScheme compParams11).viewDist
          (uniformOfFintype (DisjKey (ZMod 11) asymSizes compParams11))
          coalitionDisjUnauth s v = (1331 : ℝ≥0∞)⁻¹ := by
  have hcAuth : (conjAccess asymSizes compParams11).authorized coalitionConjAuth := by decide
  have hcUnauth : ¬ (conjAccess asymSizes compParams11).authorized coalitionLeakComp0 := by decide
  have hdAuth : (compParams11 0).threshold + 1 ≤ (compSlice coalitionDisjAuth0 0).card := by
    decide
  have hdUnauth : ¬ (disjAccess asymSizes compParams11).authorized coalitionDisjUnauth := by decide
  have hcard : Fintype.card (coalitionDisjUnauth → ZMod 11) = 1331 := by
    have hc : coalitionDisjUnauth.card = 3 := by decide
    rw [Fintype.card_fun, Fintype.card_coe, hc, ZMod.card]
    norm_num
  refine ⟨conjReconstruct_conjShare compParams11 conjKey11 s hcAuth, ?_,
    disjReconstruct_of_compartment compParams11 disjKey11 s 0 hdAuth, ?_⟩
  · simpa [ZMod.card 11] using
      (conjUniformAccessScheme compParams11).recognizeCoalitionDist_true_of_not_authorized
        (Set.mem_singleton _) (s := coalitionLeakComp0) hcUnauth
  · rw [disjUniform_viewDist_eq compParams11 hdUnauth s, PMF.uniformOfFintype_apply, hcard]
    norm_num

/-- Negative boundaries: (1) exceeding thresholds lets `recognizeCoalitionDist` accept with
probability `1 ≠ 1 / 7`; (2) a fixed key distribution `PMF.pure disjKey7` violates view
indistinguishability on `coalitionDisjUnauth`; (3) `m = 0` forbids `PerfectlyCorrect`. -/
theorem negative_boundary_witnesses
    (share : Unit → ZMod 7 → Member emptySizes → ZMod 7)
    (rec : (s : Finset (Member emptySizes)) → ((p : s) → ZMod 7) → ZMod 7) :
    ((conjUniformAccessScheme compParams7).recognizeCoalitionDist
        (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7))
        coalitionConjAuth = PMF.pure true ∧
      (conjUniformAccessScheme compParams7).recognizeCoalitionDist
        (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7))
        coalitionConjAuth true ≠ (7 : ℝ≥0∞)⁻¹) ∧
      ((disjUniformAccessScheme compParams7).recognizeCoalitionDist
        (uniformOfFintype (DisjKey (ZMod 7) asymSizes compParams7))
        coalitionDisjAuth0 = PMF.pure true) ∧
      (AccessStructure.viewDistOf (PMF.pure disjKey7) (disjShare compParams7)
          coalitionDisjUnauth 0 ≠
        AccessStructure.viewDistOf (PMF.pure disjKey7) (disjShare compParams7)
          coalitionDisjUnauth 1) ∧
      ¬ PerfectlyCorrect (conjAccess emptySizes emptyComp7) share rec := by
  have hcAuth : (conjAccess asymSizes compParams7).authorized coalitionConjAuth := by decide
  have hdAuth : (disjAccess asymSizes compParams7).authorized coalitionDisjAuth0 := by decide
  have hcPure :
      (conjUniformAccessScheme compParams7).recognizeCoalitionDist
          (uniformOfFintype (ConjKey (ZMod 7) asymSizes compParams7)) coalitionConjAuth =
        PMF.pure true :=
    (conjUniformAccessScheme compParams7).recognizeCoalitionDist_eq_pure_true_of_authorized _ hcAuth
  refine ⟨⟨hcPure, ?_⟩, ?_, ?_, not_perfectlyCorrect_conjAccess_zero emptyComp7 share rec⟩
  · rw [hcPure]
    intro h
    have hr := congrArg ENNReal.toReal h
    norm_num at hr
  · exact (disjUniformAccessScheme compParams7).recognizeCoalitionDist_eq_pure_true_of_authorized
      _ hdAuth
  · intro heq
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
