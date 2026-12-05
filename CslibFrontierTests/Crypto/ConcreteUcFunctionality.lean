/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannelConcrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZKConcrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracleConcrete

/-!
# Concrete Security Tests for UC Functionalities (`fanon`, `fnizk`, `fro`)

Finite-parameter instantiations verifying the positive concrete security bounds and matching
sharpness/counterexample breaks across:

1. `CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannelConcrete.lean`
2. `CslibFrontier/Crypto/Protocols/UC/Functionality/NIZKConcrete.lean`
3. `CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracleConcrete.lean`
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests.ConcreteUcFunctionality

open scoped NNReal

/-! ### 1. Anonymous channel (`fanon`) positive bound and `leakyChannel` break -/

private def lenBounded (b : ℕ → ℕ) : ℕ → List Bool → Bool :=
  fun κ w => decide (w.length ≤ b κ)

private theorem fanon_swap_clients_indistinguishable :
    Game.IndistinguishableWithin
      (fun Z κ =>
        (exec (fanon 2 (lenBounded (fun _ => 4)) (lenBounded (fun _ => 4))).toProtocol
          (dummyAdversary 3 _ _) (∅ : Finset (Fin 3))
          (anonPermuteEnv (Equiv.swap (1 : Fin 3) 2) Z) κ []).eval)
      (fun Z κ =>
        (exec (fanon 2 (lenBounded (fun _ => 4)) (lenBounded (fun _ => 4))).toProtocol
          (dummyAdversary 3 _ _) (∅ : Finset (Fin 3)) Z κ []).eval)
      (fun _ p Z => Z.PolyBounded p) (fun _ _ => 0) :=
  fanon_anonPermuteEnv_indistinguishableWithin (lenBounded (fun _ => 4))
    (lenBounded (fun _ => 4)) (dummyAdversary 3 _ _) ∅ (Equiv.swap (1 : Fin 3) 2)
    (by decide) (fun _ hi => (Finset.notMem_empty _ hi).elim) [] _

private theorem leakyChannel_swap_clients_broken :
    ¬ Game.IndistinguishableWithin
      (fun Z κ =>
        (exec (leakyChannel 2 (lenBounded (fun _ => 4)) (lenBounded (fun _ => 4))).toProtocol
          (dummyAdversary 3 (RoutedNetQ 3 AnonInput AnonBackQ)
            (RoutedNetR AnonOutput (LeakyBackR 2)))
          (∅ : Finset (Fin 3)) (anonPermuteEnv (Equiv.swap (1 : Fin 3) 2) Z) κ []).eval)
      (fun Z κ =>
        (exec (leakyChannel 2 (lenBounded (fun _ => 4)) (lenBounded (fun _ => 4))).toProtocol
          (dummyAdversary 3 (RoutedNetQ 3 AnonInput AnonBackQ)
            (RoutedNetR AnonOutput (LeakyBackR 2)))
          (∅ : Finset (Fin 3)) Z κ []).eval)
      (fun _ p Z => Z.PolyBounded p) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_leakyChannel_indistinguishableWithin (lenBounded (fun _ => 4))
    (lenBounded (fun _ => 4)) (C := (∅ : Finset (Fin 3)))
    (by decide) (by decide) (Finset.notMem_empty _) (Finset.notMem_empty _) (by decide)
    [true] [] (fun _ p Z => Z.PolyBounded p) (fun _ _ => (1 / 2 : ℝ≥0)) 0 2
    (by decide) (leakyEnv_polyBounded 1 [true]) (by norm_num)

/-! ### 2. Prover-anonymous NIZK (`fnizk`) permutation, soundness, and accept-all break -/

private def eqRel : ℕ → List Bool → List Bool → Bool :=
  fun _ s w => decide (s = w)

private theorem fnizk_swap_indistinguishable :
    Game.IndistinguishableWithin
      (fun Z κ =>
        (exec (fnizk 1 eqRel (fun _ => 4) (fun _ => 4) (fun _ => 4)).toProtocol
          (dummyAdversary 2 _ _) (∅ : Finset (Fin 2))
          (nizkPermuteEnv (Equiv.swap (0 : Fin 2) 1) Z) κ []).eval)
      (fun Z κ =>
        (exec (fnizk 1 eqRel (fun _ => 4) (fun _ => 4) (fun _ => 4)).toProtocol
          (dummyAdversary 2 _ _) (∅ : Finset (Fin 2)) Z κ []).eval)
      (fun _ p Z => Z.PolyBounded p) (fun _ _ => 0) :=
  fnizk_nizkPermuteEnv_indistinguishableWithin eqRel (fun _ => 4) (fun _ => 4) (fun _ => 4)
    (dummyAdversary 2 _ _) ∅ (Equiv.swap (0 : Fin 2) 1)
    (fun _ hi => (Finset.notMem_empty _ hi).elim) [] _

private theorem fnizk_soundness_zero_error :
    Game.SuccWithin
      (nizkSoundnessGame
        (fnizk 1 eqRel (fun _ => 4) (fun _ => 4) (fun _ => 4)) eqRel (fun _ => 4)
        (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) (1 : Fin 2) [])
      (fun _ (r : ℕ) adv =>
        (adv.submit 0 []).IsQueryBounded 0 ∧ (adv.settle 0 [] 0).IsQueryBounded r)
      (fun _ _ => 0) :=
  fnizk_soundness_succWithin eqRel (fun _ => 4) (fun _ => 4) (fun _ => 4)
    (dummyAdversary 2 _ _) {0} (by decide) [] _

private theorem naiveAcceptNIZK_soundness_broken :
    ¬ Game.SuccWithin
      (nizkSoundnessGame
        (naiveAcceptNIZK 1 (fun _ _ _ => false) (fun _ => 4) (fun _ => 4) (fun _ => 4))
        (fun _ _ _ => false) (fun _ => 4)
        (dummyAdversary 2 (RoutedNetQ 2 NIZKInput NIZKBackQ) (RoutedNetR NIZKOutput NIZKBackR))
        ({0} : Finset (Fin 2)) (1 : Fin 2) [])
      (fun _ (r : ℕ) adv =>
        (adv.submit 0 []).IsQueryBounded 0 ∧ (adv.settle 0 [] 0).IsQueryBounded r)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_naiveAcceptNIZK_soundness_succWithin (fun _ _ _ => false) (fun _ => 4) (fun _ => 4)
    (fun _ => 4) {0} (by decide) []
    (fun _ (r : ℕ) adv =>
      (adv.submit 0 []).IsQueryBounded 0 ∧ (adv.settle 0 [] 0).IsQueryBounded r)
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 1 (fun _ _ => rfl)
    (nizkSoundnessCheatAdv_queryBounded 1 0 [] 0) (by norm_num)

/-! ### 3. Local random oracle (`froDyadic`) guessing, adaptive, consistency, and sharpness -/

private theorem froDyadic_freshList_three_quarters :
    Game.SuccWithin
      (roFreshListGame Bool (fun _ => 2) (dummyAdversary 2 _ _) (∅ : Finset (Fin 2)) [] 3)
      (fun _ (r : ℕ) adv => (adv 0 []).IsQueryBounded r)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have h := froDyadic_freshList_succWithin Bool (fun _ => 2) (dummyAdversary 2 _ _) ∅ [] 3
    (fun _ (r : ℕ) adv => (adv 0 []).IsQueryBounded r)
  simpa only [pow_two, Nat.cast_ofNat] using by
    convert h using 2
    norm_num

private theorem froDyadic_domainSep_quarter :
    Game.SuccWithin
      (roDomainSepGame (Bool ⊕ Bool) (fun _ => 2) (∅ : Finset (Fin 2)) 0 (.inr true) [])
      (fun κ (_ : Unit) adv =>
        QueriesAvoid (n := 2) (Query := Bool ⊕ Bool) (.inr true) (adv κ []))
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have h := froDyadic_domainSep_succWithin (Bool ⊕ Bool) (fun _ => 2) (∅ : Finset (Fin 2))
    (Finset.notMem_empty 0) (.inr true) []
    (fun κ (_ : Unit) adv =>
      QueriesAvoid (n := 2) (Query := Bool ⊕ Bool) (.inr true) (adv κ []))
    (fun _ _ _ hW => hW)
  convert h using 2
  norm_num

private theorem froDyadic_adaptive_three_quarters :
    Game.SuccWithin
      (roAdaptiveListGame Bool (fun _ => 2) (dummyAdversary 2 _ _) (∅ : Finset (Fin 2)) [] 3 1)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have h := froDyadic_adaptiveList_succWithin Bool (fun _ => 2) (dummyAdversary 2 _ _) ∅ [] 3 1
    (fun _ (_ : Unit) _ => True)
  convert h using 2
  norm_num

private theorem froDyadic_zero_guess_sharp :
    ¬ Game.SuccWithin
      (roFreshGuessGame Bool (fun _ => 2) (dummyAdversary 2 _ _) (∅ : Finset (Fin 2)) [])
      (fun _ (r : ℕ) adv => (adv 0 []).IsQueryBounded r)
      (fun _ _ => (1 / 8 : ℝ≥0)) :=
  not_froDyadic_freshGuess_succWithin_lt Bool (fun _ => 2) (dummyAdversary 2 _ _) ∅ [] true
    (fun _ (r : ℕ) adv => (adv 0 []).IsQueryBounded r)
    (fun _ _ => (1 / 8 : ℝ≥0)) 0 0
    (roFixedZeroGuessAdv_queryBounded true 0 []) (by norm_num)

private theorem froDyadic_unguarded_repeat_sharp :
    ¬ Game.SuccWithin
      (roUnguardedGuessGame Bool (fun _ => 2) (dummyAdversary 2 _ _) (∅ : Finset (Fin 2)) [])
      (fun _ (r : ℕ) adv => (adv 0 []).IsQueryBounded r)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_froDyadic_unguardedGuess_succWithin_lt Bool (fun _ => 2) (∅ : Finset (Fin 2))
    (Finset.notMem_empty 0) [] true
    (fun _ (r : ℕ) adv => (adv 0 []).IsQueryBounded r)
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 1
    (roRepeatCheatAdv_queryBounded 0 true 0 []) (by norm_num)

end Cslib.Crypto.Protocols.UC.Tests.ConcreteUcFunctionality
