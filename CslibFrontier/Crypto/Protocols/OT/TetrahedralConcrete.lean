/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.OT.TetrahedralChosen

/-!
# Concrete distinguishing privacy and tightness bounds for tetrahedral oblivious transfer

`CslibFrontier.Crypto.Protocols.OT.Tetrahedral` and `TetrahedralChosen` establish combinatorial
card-counting equalities for the 24-deal tetrahedral 1-out-of-2 bit oblivious transfer protocol
(`alice_privacy`, `bob_privacy`, `chosen_alice_privacy`, `chosen_bob_privacy`) together with
correctness (`correctness`, `chosen_correctness`). This module turns those fiber-cardinality
facts into exact `0`-error `Cslib.Crypto.Game.IndistinguishableWithin` theorems under uniform
dealing `PMF.uniformOfFintype (Fin 24)` and exhibits explicit deterministic distinguishers
achieving advantage `1` whenever the protocol boundary is crossed:

* **Random OT Alice privacy:** Given `aliceView k`, the receiver's selection bit `(receiverOutput
  k).1` is `0`-indistinguishable from its negation across every distinguisher class
  (`rotAlice_indistinguishableWithin`).
* **Random OT Bob privacy:** Given `bobView k`, Alice's unselected bit
  `otSelect (senderOutput k) !(receiverOutput k).1` is `0`-indistinguishable from its negation
  across every distinguisher class (`rotBob_indistinguishableWithin`).
* **Chosen-input OT privacy:** Alice's `chosenAliceView` is `0`-indistinguishable between any two
  receiver choice bits `c₀, c₁` (`chosenAlice_indistinguishableWithin`), and Bob's `chosenBobView`
  is `0`-indistinguishable between any two sender input pairs `bits₀, bits₁` that agree on Bob's
  selected bit (`chosenBob_indistinguishableWithin`).
* **Sharpness at the boundaries:** When `bits₀` and `bits₁` disagree on Bob's chosen index,
  Bob's explicit view-only recovery function `recoverChosenOutput` drives `chosenBobBitTest` to
  advantage `1` (`advantage_chosenBobGame_bitTest`, `not_indistinguishableWithin_chosenBob`). When
  Alice and Bob's random-OT views are combined (`rotJointGame`), `rotJointUnselectedTest` recovers
  the unselected bit with advantage `1` (`advantage_rotJointGame_unselectedTest`,
  `not_indistinguishableWithin_rotJoint`).

All statements are information-theoretic and apply no computational hardness assumption.

## Main definitions

* `Cslib.Crypto.Protocols.OT.Tetrahedral.rotAliceGame`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.rotBobGame`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.rotJointGame`: random-OT view games.
* `Cslib.Crypto.Protocols.OT.Tetrahedral.chosenAliceGame`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.chosenBobGame`: chosen-input OT view games.
* `Cslib.Crypto.Protocols.OT.Tetrahedral.recoverChosenOutput`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.chosenBobBitTest`: Bob's view-only bit distinguisher.
* `Cslib.Crypto.Protocols.OT.Tetrahedral.rotJointUnselectedTest`: joint-view distinguisher for the
  unselected bit.

## Main results

* `Cslib.Crypto.Protocols.OT.Tetrahedral.rotAlice_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.rotBob_indistinguishableWithin`: exact `0`-error privacy
  in random tetrahedral OT.
* `Cslib.Crypto.Protocols.OT.Tetrahedral.chosenAlice_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.chosenBob_indistinguishableWithin`: exact `0`-error
  sender and receiver privacy in chosen-input tetrahedral OT.
* `Cslib.Crypto.Protocols.OT.Tetrahedral.advantage_chosenBobGame_bitTest`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.not_indistinguishableWithin_chosenBob`: advantage `1`
  and refutation when differing on Bob's chosen bit.
* `Cslib.Crypto.Protocols.OT.Tetrahedral.advantage_rotJointGame_unselectedTest`,
  `Cslib.Crypto.Protocols.OT.Tetrahedral.not_indistinguishableWithin_rotJoint`: advantage `1` and
  refutation under sender–receiver view collusion.
-/

public section

namespace Cslib.Crypto.Protocols.OT.Tetrahedral

open Cslib Cslib.Probability
open scoped NNReal ENNReal

section Helpers

private theorem uniformOfFintype_map_eq_of_card_eq {α β : Type}
    [Fintype α] [Nonempty α] [DecidableEq β] (f g : α → β)
    (hcard : ∀ y : β,
      (Finset.univ.filter fun k => f k = y).card = (Finset.univ.filter fun k => g k = y).card) :
    (PMF.uniformOfFintype α).map f = (PMF.uniformOfFintype α).map g := by
  ext y
  have hsum : ∀ h : α → β,
      ((PMF.uniformOfFintype α).map h) y =
        ((Finset.univ.filter fun k => h k = y).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    intro h
    rw [PMF.map_apply]
    simp only [PMF.uniformOfFintype_apply, tsum_fintype, eq_comm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum f, hsum g, hcard y]

private theorem card_eq_not_of_two_mul {p : Fin 24 → Prop} (q : Fin 24 → Bool) [DecidablePred p]
    (ht : ∀ b : Bool, 2 * (Finset.univ.filter fun k => p k ∧ q k = b).card =
      (Finset.univ.filter p).card) (b : Bool) :
    (Finset.univ.filter fun k => p k ∧ q k = b).card =
      (Finset.univ.filter fun k => p k ∧ q k = !b).card := by
  have h1 := ht b
  have h2 := ht (!b)
  omega

private theorem xor_false_eq_iff (x b : Bool) : (xor x false = b) ↔ (x = b) := by
  cases x <;> cases b <;> decide

private theorem xor_true_eq_iff (x b : Bool) : (xor x true = b) ↔ (x = !b) := by
  cases x <;> cases b <;> decide

end Helpers

section RandomOT

variable {Resource : Type*}

/-- Alice's random-OT challenge pair `(aliceView k, xor (receiverOutput k).1 flip)`. -/
@[expose] def rotAliceChallenge (flip : Bool) (k : Fin 24) : AliceView × Bool :=
  (aliceView k, xor (receiverOutput k).1 flip)

/-- Random-OT sender privacy game: Alice's distinguisher `D κ` observes `(aliceView k, bit)` where
`bit` is `(receiverOutput k).1` when `flip = false` and its negation when `flip = true`. -/
@[expose] noncomputable def rotAliceGame (flip : Bool)
    (D : ℕ → AliceView × Bool → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Fin 24)).map (rotAliceChallenge flip)).bind fun x => (D κ x).eval

/-- **Random-OT Alice privacy, concretely.** Alice's view leaves the receiver's selection bit
indistinguishable from its complement with error `0` for every class of distinguishers. -/
theorem rotAlice_indistinguishableWithin
    (Within : ℕ → Resource → (ℕ → AliceView × Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (rotAliceGame false) (rotAliceGame true) Within
      (fun _ _ => 0) := fun κ _ D _ => le_of_eq (by
  have hmap : (PMF.uniformOfFintype (Fin 24)).map (rotAliceChallenge false) =
      (PMF.uniformOfFintype (Fin 24)).map (rotAliceChallenge true) := by
    refine uniformOfFintype_map_eq_of_card_eq _ _ fun ⟨v, b⟩ => ?_
    have hsym := card_eq_not_of_two_mul (p := fun k => aliceView k = v)
      (fun k => (receiverOutput k).1) (alice_privacy v) b
    simpa [rotAliceChallenge, Prod.mk.injEq, xor_false_eq_iff, xor_true_eq_iff] using hsym
  rw [rotAliceGame, rotAliceGame, hmap]
  exact Game.advantage_self _)

/-- The unselected sender bit in a tetrahedral deal `k`. -/
@[expose] def rotUnselectedBit (k : Fin 24) : Bool :=
  otSelect (senderOutput k) !(receiverOutput k).1

/-- Bob's random-OT challenge pair `(bobView k, xor (rotUnselectedBit k) flip)`. -/
@[expose] def rotBobChallenge (flip : Bool) (k : Fin 24) : BobView × Bool :=
  (bobView k, xor (rotUnselectedBit k) flip)

/-- Random-OT receiver privacy game: Bob's distinguisher `D κ` observes `(bobView k, bit)` where
`bit` is the unselected sender bit when `flip = false` and its negation when `flip = true`. -/
@[expose] noncomputable def rotBobGame (flip : Bool)
    (D : ℕ → BobView × Bool → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Fin 24)).map (rotBobChallenge flip)).bind fun x => (D κ x).eval

/-- **Random-OT Bob privacy, concretely.** Bob's view leaves Alice's unselected bit
indistinguishable from its complement with error `0` for every class of distinguishers. -/
theorem rotBob_indistinguishableWithin
    (Within : ℕ → Resource → (ℕ → BobView × Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (rotBobGame false) (rotBobGame true) Within
      (fun _ _ => 0) := fun κ _ D _ => le_of_eq (by
  have hmap : (PMF.uniformOfFintype (Fin 24)).map (rotBobChallenge false) =
      (PMF.uniformOfFintype (Fin 24)).map (rotBobChallenge true) := by
    refine uniformOfFintype_map_eq_of_card_eq _ _ fun ⟨v, b⟩ => ?_
    have hsym := card_eq_not_of_two_mul (p := fun k => bobView k = v)
      (fun k => otSelect (senderOutput k) !(receiverOutput k).1) (bob_privacy v) b
    simpa [rotBobChallenge, rotUnselectedBit, Prod.mk.injEq, xor_false_eq_iff, xor_true_eq_iff]
      using hsym
  rw [rotBobGame, rotBobGame, hmap]
  exact Game.advantage_self _)

/-- Joint-view challenge combining Alice and Bob's random-OT views with
`xor (rotUnselectedBit k) flip`. -/
@[expose] def rotJointChallenge (flip : Bool) (k : Fin 24) : AliceView × BobView × Bool :=
  (aliceView k, bobView k, xor (rotUnselectedBit k) flip)

/-- Joint random-OT distinguisher game where the distinguisher sees both `aliceView k` and
`bobView k`. -/
@[expose] noncomputable def rotJointGame (flip : Bool)
    (D : ℕ → AliceView × BobView × Bool → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Fin 24)).map (rotJointChallenge flip)).bind fun x => (D κ x).eval

/-- Joint-view distinguisher recovering the unselected bit from Alice's `outputs` and Bob's
`selection`. -/
@[expose] def rotJointUnselectedTest (_κ : ℕ) : AliceView × BobView × Bool → ProbComp Bool
  | (vA, vB, bit) => pure (decide (otSelect vA.outputs (!vB.selection) = bit))

/-- **Collusion recovers the unselected bit.** Seeing both `aliceView` and `bobView` breaks the
unselected-bit challenge with exact advantage `1`. -/
theorem advantage_rotJointGame_unselectedTest (κ : ℕ) :
    Game.advantage (rotJointGame false rotJointUnselectedTest κ)
      (rotJointGame true rotJointUnselectedTest κ) = 1 := by
  have hcollapse : ∀ flip : Bool,
      rotJointGame flip rotJointUnselectedTest κ = PMF.pure (!flip) := fun flip => by
    have : Nonempty (Fin 24) := ⟨0⟩
    rw [rotJointGame, PMF.bind_map]
    have hbody : ∀ k : Fin 24,
        (rotJointUnselectedTest κ (rotJointChallenge flip k)).eval = PMF.pure (!flip) := fun k => by
      rw [rotJointUnselectedTest, ProbComp.eval_pure]
      congr 1
      dsimp only [rotJointChallenge, rotUnselectedBit, aliceView, bobView]
      cases flip
      · simp
      · simp
    conv_lhs =>
      arg 2
      ext k
      exact hbody k
    exact PMF.bind_const _ _
  rw [hcollapse false, hcollapse true]
  simp [Game.advantage, Game.succProbability]

/-- **Joint-view refutation.** Any resource class admitting `rotJointUnselectedTest` fails
`Game.IndistinguishableWithin` below `1` once both random-OT views are combined. -/
theorem not_indistinguishableWithin_rotJoint
    (Within : ℕ → Resource → (ℕ → AliceView × BobView × Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hA : Within κ r rotJointUnselectedTest) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (rotJointGame false) (rotJointGame true) Within ε := by
  intro h
  have hle := h κ r rotJointUnselectedTest hA
  rw [advantage_rotJointGame_unselectedTest κ] at hle
  exact not_le_of_gt hε hle

end RandomOT

section ChosenOT

variable {Resource : Type*}

/-- Chosen-input OT sender privacy game: Alice's distinguisher `D κ` receives
`chosenAliceView k (bits κ) (c κ)`. -/
@[expose] noncomputable def chosenAliceGame (bits : ℕ → Bool × Bool) (c : ℕ → Bool)
    (D : ℕ → ChosenView AliceView → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Fin 24)).map fun k => chosenAliceView k (bits κ) (c κ)).bind
    fun v => (D κ v).eval

/-- **Chosen-input OT sender privacy, concretely.** Alice's view is indistinguishable with error
`0` across any two receiver choice schedules `c₀, c₁`, for every class of distinguishers. -/
theorem chosenAlice_indistinguishableWithin (bits : ℕ → Bool × Bool) (c₀ c₁ : ℕ → Bool)
    (Within : ℕ → Resource → (ℕ → ChosenView AliceView → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (chosenAliceGame bits c₀) (chosenAliceGame bits c₁) Within
      (fun _ _ => 0) := fun κ _ D _ => le_of_eq (by
  have hmap :
      (PMF.uniformOfFintype (Fin 24)).map (fun k => chosenAliceView k (bits κ) (c₀ κ)) =
        (PMF.uniformOfFintype (Fin 24)).map (fun k => chosenAliceView k (bits κ) (c₁ κ)) :=
    uniformOfFintype_map_eq_of_card_eq _ _ (chosen_alice_privacy (bits κ) (c₀ κ) (c₁ κ))
  rw [chosenAliceGame, chosenAliceGame, hmap]
  exact Game.advantage_self _)

/-- Chosen-input OT receiver privacy game: Bob's distinguisher `D κ` receives
`chosenBobView k (bits κ) (c κ)`. -/
@[expose] noncomputable def chosenBobGame (bits : ℕ → Bool × Bool) (c : ℕ → Bool)
    (D : ℕ → ChosenView BobView → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Fin 24)).map fun k => chosenBobView k (bits κ) (c κ)).bind
    fun v => (D κ v).eval

/-- **Chosen-input OT receiver privacy, concretely.** Whenever two sender input pairs agree at
Bob's chosen bit `otSelect (bits₀ κ) (c κ) = otSelect (bits₁ κ) (c κ)`, Bob's view cannot
distinguish them with error `0` for any class of distinguishers. -/
theorem chosenBob_indistinguishableWithin (bits₀ bits₁ : ℕ → Bool × Bool) (c : ℕ → Bool)
    (he : ∀ κ, otSelect (bits₀ κ) (c κ) = otSelect (bits₁ κ) (c κ))
    (Within : ℕ → Resource → (ℕ → ChosenView BobView → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (chosenBobGame bits₀ c) (chosenBobGame bits₁ c) Within
      (fun _ _ => 0) := fun κ _ D _ => le_of_eq (by
  have hmap :
      (PMF.uniformOfFintype (Fin 24)).map (fun k => chosenBobView k (bits₀ κ) (c κ)) =
        (PMF.uniformOfFintype (Fin 24)).map (fun k => chosenBobView k (bits₁ κ) (c κ)) :=
    uniformOfFintype_map_eq_of_card_eq _ _ fun v =>
      chosen_bob_privacy (bits₀ κ) (bits₁ κ) (c κ) v (he κ)
  rw [chosenBobGame, chosenBobGame, hmap]
  exact Game.advantage_self _)

/-- Bob's local chosen-output recovery solely from `ChosenView BobView`. -/
@[expose] def recoverChosenOutput (v : ChosenView BobView) : Bool :=
  otSelect v.masks (v.forward.selection ^^ v.offset) ^^ v.forward.received

/-- Recovering from `chosenBobView k bits choice` yields `otSelect bits choice` for every deal. -/
@[simp]
theorem recoverChosenOutput_chosenBobView (k : Fin 24) (bits : Bool × Bool) (choice : Bool) :
    recoverChosenOutput (chosenBobView k bits choice) = otSelect bits choice := by
  have hchoice : ((bobView k).selection ^^ choiceOffset k choice) = choice := by
    change ((receiverOutput k).1 ^^ ((receiverOutput k).1 ^^ choice)) = choice
    cases (receiverOutput k).1 <;> cases choice <;> rfl
  rw [recoverChosenOutput, chosenBobView, hchoice, ← chosen_correctness bits choice k]
  rfl

/-- Bob's view-only distinguisher testing whether `recoverChosenOutput v` matches `target κ`. -/
@[expose] def chosenBobBitTest (target : ℕ → Bool) (κ : ℕ) (v : ChosenView BobView) :
    ProbComp Bool :=
  pure (decide (recoverChosenOutput v = target κ))

/-- **Chosen-bit sharpness.** Whenever `bits₀ κ` and `bits₁ κ` differ at Bob's chosen index
`c κ`, `chosenBobBitTest` distinguishes them with exact advantage `1`. -/
theorem advantage_chosenBobGame_bitTest (bits₀ bits₁ : ℕ → Bool × Bool) (c : ℕ → Bool) (κ : ℕ)
    (hne : otSelect (bits₁ κ) (c κ) ≠ otSelect (bits₀ κ) (c κ)) :
    Game.advantage (chosenBobGame bits₀ c (chosenBobBitTest fun k => otSelect (bits₀ k) (c k)) κ)
      (chosenBobGame bits₁ c (chosenBobBitTest fun k => otSelect (bits₀ k) (c k)) κ) = 1 := by
  have hcollapse : ∀ bits : ℕ → Bool × Bool,
      chosenBobGame bits c (chosenBobBitTest fun k => otSelect (bits₀ k) (c k)) κ =
        PMF.pure (decide (otSelect (bits κ) (c κ) = otSelect (bits₀ κ) (c κ))) := fun bits => by
    have : Nonempty (Fin 24) := ⟨0⟩
    rw [chosenBobGame, PMF.bind_map]
    conv_lhs =>
      arg 2
      ext k
      dsimp only [Function.comp_def, chosenBobBitTest]
      rw [ProbComp.eval_pure, recoverChosenOutput_chosenBobView]
    exact PMF.bind_const _ _
  rw [hcollapse, hcollapse, decide_eq_true_eq.mpr rfl, decide_eq_false_iff_not.mpr hne]
  simp [Game.advantage, Game.succProbability]

/-- **Chosen-bit refutation.** Any resource class admitting `chosenBobBitTest` fails
`Game.IndistinguishableWithin` below `1` when the two sender pairs differ at Bob's chosen bit. -/
theorem not_indistinguishableWithin_chosenBob (bits₀ bits₁ : ℕ → Bool × Bool) (c : ℕ → Bool)
    (Within : ℕ → Resource → (ℕ → ChosenView BobView → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hne : otSelect (bits₁ κ) (c κ) ≠ otSelect (bits₀ κ) (c κ))
    (hA : Within κ r (chosenBobBitTest fun k => otSelect (bits₀ k) (c k))) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (chosenBobGame bits₀ c) (chosenBobGame bits₁ c) Within ε := by
  intro h
  have hle := h κ r (chosenBobBitTest fun k => otSelect (bits₀ k) (c k)) hA
  rw [advantage_chosenBobGame_bitTest bits₀ bits₁ c κ hne] at hle
  exact not_le_of_gt hε hle

end ChosenOT

end Cslib.Crypto.Protocols.OT.Tetrahedral
