/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import CslibFrontier.Crypto.Multiparty.Tetrahedral
import CslibFrontier.Crypto.Multiparty.TetrahedralChosen
import CslibFrontier.Crypto.Multiparty.TetrahedralYield

/-! # Exact regression examples for tetrahedral oblivious transfer -/

open Cslib.Crypto.Tetrahedral

-- Figure 4: shuffle 1230, message Y, Alice 01, Bob receives the second bit 1.
public theorem shuffled_example : shuffle 9 = ![1, 2, 3, 0] ∧ message 9 = 1 ∧
    senderOutput 9 = (false, true) ∧ receiverOutput 9 = (true, true) := by decide

-- Receiving the first bit does not determine the other bit: Figure 6, X/0.
example : bobView 10 = bobView 14 ∧ senderOutput 10 ≠ senderOutput 14 := by decide

-- Section 5's reverse protocol publishes M=f(Alice's hand). Conditional on
-- Bob's card being 0, hand 13 and message X are dependent: the joint count is
-- 1, card-0 count is 6, hand-13/card-0 count is 1, X/card-0 count is 2.
-- Conditional independence would require 1*6=1*2. This refutes the reverse
-- complete-view privacy assertion, not the forward ROT theorem.
example :
    (Finset.univ.filter fun k => shuffle k 0 = 1 ∧ shuffle k 1 = 3 ∧
      shuffle k 2 = 0 ∧ message k = 0).card *
      (Finset.univ.filter fun k => shuffle k 2 = 0).card ≠
    (Finset.univ.filter fun k => shuffle k 0 = 1 ∧ shuffle k 1 = 3 ∧
      shuffle k 2 = 0).card *
      (Finset.univ.filter fun k => shuffle k 2 = 0 ∧ message k = 0).card :=
  reverse_message_leakage

-- Chosen input 10, choice 1, and the actual Figure 4 shuffle: Bob recovers 0.
example : choiceOffset 9 true = false ∧
    chosenMasks 9 (true, false) false = (true, true) ∧
    chosenOutput 9 (true, false) true = false := by decide

-- Complete-view privacy for two sender inputs agreeing in the selected position.
example (v : (Fin 4 × Fin 3 × (Bool × Bool)) × Bool × (Bool × Bool)) :
    (Finset.univ.filter fun k => chosenBobView k (false, false) true = v).card =
      (Finset.univ.filter fun k => chosenBobView k (true, false) true = v).card :=
  chosen_bob_privacy _ _ _ _ (by decide)

-- Arbitrary full-deck shuffles and hand positions: no more than one output per rank.
example (m : ℕ) (ρ : Equiv.Perm (Fin (4 * m))) (A B : Finset (Fin (4 * m))) :
    yield m ρ A B ≤ m := yield_le m ρ A B
