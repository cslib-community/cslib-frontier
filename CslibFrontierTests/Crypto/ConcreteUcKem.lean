/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.KEMConcrete
import Mathlib.Tactic.NormNum

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete checks for `fkemAgree`, `kemAgreeGame`, and `kemAgreeAttack` -/

example :
    KEMAgreeState.input 0 .keyGen { kem := { secParam := 2, receiverCorrupt := false } } =
      (none, {
        kem := { secParam := 2, receiverCorrupt := false, pending0 := some .keyGen } }) := rfl

example :
    (KEMAgreeState.backdoor (fun _ => pure [true]) false (.deliverKeyGen [true])
        { kem := { secParam := 2, receiverCorrupt := false, pending0 := some .keyGen } }).eval =
      PMF.pure (.ack, {
        kem := { secParam := 2, receiverCorrupt := false, pk := some [true],
                 ready0 := some (.publicKey [true]) } }) := by
  simp [KEMAgreeState.backdoor, KEMState.onBackdoor]

example :
    ((fkemAgree (fun _ => pure [true]) true).onBackdoor (.deliverDecap none)).run
        { kem := { secParam := 2, receiverCorrupt := false, pending0 := some (.decap [false]) }
          encapped := [([false], [true])] } =
      pure (.ack, {
        kem := { secParam := 2, receiverCorrupt := false, ready0 := some (.key none) }
        encapped := [([false], [true])]
        decapTarget := some [false] }) := by
  simp [fkemAgree, KEMAgreeState.backdoor, StateT.run]

example :
    let Z : Environment 2 KEMInput KEMOutput
        (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
      fun _ _ => do
        let _ ← queryParty 0 .keyGen
        let _ ← queryAdv (.inr (.deliverKeyGen [true]))
        let _ ← queryParty 1 (.encap [false])
        let _ ← queryAdv (.inr (.deliverEncap [false] []))
        let _ ← queryParty 0 (.decap [false])
        pure true
    (∀ C : Finset (Fin 2),
      kemAgreeGame (fun _ => Cslib.BitString.uniformBits 2) false
        (dummyAdversary 2 _ _) C [true] Z 2 = PMF.pure false) ∧
      Game.SuccWithin
        (kemAgreeGame (fun _ => Cslib.BitString.uniformBits 2) false
          (dummyAdversary 2 _ _) {0, 1} [true])
        (fun κ (q : ℕ) (prog : Environment 2 KEMInput KEMOutput
          (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR)) =>
          (prog κ [true]).IsQueryBounded q)
        (fun _ _ => 0) := by
  intro Z
  refine ⟨fun C => kemAgreeGame_eq_pure_false _ _ C [true] Z 2, ?_⟩
  exact fkemAgree_succWithin _ _ {0, 1} [true] _

example :
    (kemAgreeAttack 2 []).IsQueryBounded 9 ∧
      Game.succProbability
        (kemAgreeGame (fun _ => Cslib.BitString.uniformBits 2) true
          (dummyAdversary 2 _ _) ∅ [] kemAgreeAttack 2) = 1 ∧
      ¬ Game.SuccWithin
          (kemAgreeGame (fun _ => Cslib.BitString.uniformBits 2) true
            (dummyAdversary 2 _ _) ∅ [])
          Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨kemAgreeAttack_isQueryBounded 2 [],
    succProbability_kemAgreeAttack_eq_one _ 2 [], ?_⟩
  exact Game.SuccWithin.not_of_lt 2 9 kemAgreeAttack
    (kemAgreeAttack_isQueryBounded 2 []) (by
      rw [succProbability_kemAgreeAttack_eq_one]; norm_num)

/-! ### Concrete checks for `kemHiddenFunctionality`, `kemChallengeGame`, and guessing bounds -/

example :
    KEMOutput.mask (.publicKey [true]) = KEMHiddenOutput.publicKey [true] ∧
      KEMOutput.mask (.encapped [false] [true]) = .encapped [false] ∧
      KEMOutput.mask (.key (some [true])) = .key true ∧
      KEMOutput.mask (.key none) = .key false :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    let F := kemHiddenFunctionality (fun _ => pure [true])
      (fun q s => s.onBackdoor (fun _ => pure [true]) q)
    (F.onInput 0 .keyGen).run { secParam := 2, receiverCorrupt := false } =
      pure (none, { secParam := 2, receiverCorrupt := false, pending0 := some .keyGen }) := rfl

example :
    let D : KEMChallengeEnv
        (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR) := {
      choose := fun _ _ => do
        let _ ← queryParty 0 .keyGen
        let _ ← queryAdv (.inr (.deliverKeyGen [false]))
        let _ ← queryParty 1 (.encap [false])
        let _ ← queryAdv (.inr (.deliverEncap [false] []))
        pure [false]
      distinguish := fun _ _ kChal? => do
        let _ ← queryParty 0 (.decap [false])
        let _ ← queryAdv (.inr (.deliverDecap none))
        let r ← queryParty 0 .poll
        match kChal?, r with
        | some k, some (.key true) => pure (k == [false, false])
        | _, _ => pure false
    }
    kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
        (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
        false (dummyAdversary 2 _ _) [] D 2 =
      kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
        (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
        true (dummyAdversary 2 _ _) [] D 2 ∧
      Game.IndistinguishableWithin
        (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
          (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
          false (dummyAdversary 2 _ _) [])
        (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
          (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
          true (dummyAdversary 2 _ _) [])
        (fun κ (q : ℕ) (env : KEMChallengeEnv _ _) => (env.choose κ []).IsQueryBounded q)
        (fun _ _ => 0) := by
  intro D
  exact ⟨kemChallengeGame_eq _ _ [] D 2,
    fkem_challenge_indistinguishableWithin _ _ [] _⟩

example :
    let G : ℕ → List Bool →
        Cslib.ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
          (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR))
          (List Bool × List Bool) :=
      fun _ _ => do
        let _ ← queryParty 0 .keyGen
        let _ ← queryAdv (.inr (.deliverKeyGen [false]))
        let _ ← queryParty 1 (.encap [false])
        let _ ← queryAdv (.inr (.deliverEncap [false] []))
        pure ([false], [true, false])
    Game.succProbability
        (kemGuessGame (fun _ => Cslib.BitString.uniformBits 2)
          (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
          (dummyAdversary 2 _ _) [] G 2) ≤ (1 / 4 : ℝ≥0) ∧
      Game.SuccWithin
        (kemGuessGame (fun _ => Cslib.BitString.uniformBits 2)
          (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
          (dummyAdversary 2 _ _) [])
        Game.WithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro G
  have hb : ∀ (κ : ℕ) (k : List Bool),
      (Cslib.BitString.uniformBits 2).eval k ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    intro _ k
    rw [Cslib.BitString.eval_uniformBits]
    refine (Cslib.BitString.uniformList_apply_le 2 k).trans_eq ?_
    norm_num
  exact ⟨succProbability_kemGuessGame_le _ (fun _ => 1 / 4) hb _ [] G 2,
    fkem_guess_succWithin _ (fun _ => 1 / 4) hb _ [] Game.WithinQueries⟩

example :
    Game.SuccWithin
      (kemGuessGame (fun κ => Cslib.BitString.uniformBits (κ + 1))
        (fun q s => s.onBackdoor (fun κ => Cslib.BitString.uniformBits (κ + 1)) q)
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun κ _ => ((2 : ℝ≥0) ^ (κ + 1))⁻¹) ∧
      ∀ (G : ℕ → List Bool → Cslib.ProbOracleComp _ (List Bool × List Bool)),
        Game.WithinQueries 1 8 G →
          Game.succProbability
            (kemGuessGame (fun κ => Cslib.BitString.uniformBits (κ + 1))
              (fun q s => s.onBackdoor (fun κ => Cslib.BitString.uniformBits (κ + 1)) q)
              (dummyAdversary 2 _ _) [] G 1) ≤ (1 / 4 : ℝ≥0) := by
  have h := fkemUniform_guess_succWithin (Resource := ℕ) (fun κ => κ + 1)
    (dummyAdversary 2 _ _) [] Game.WithinQueries
  refine ⟨h, fun G hG => ?_⟩
  have h1 := h 1 8 G hG
  norm_num at h1
  exact h1

/-! ### Concrete checks for `kemLeakyBackdoor` and tight minimal-query separations -/

example :
    (kemLeakyBackdoor (fun _ => pure [true]) .readPending1
        { secParam := 2, receiverCorrupt := false, table := [([false], [true])] }).eval =
      PMF.pure (.pending1 (some [true]),
        { secParam := 2, receiverCorrupt := false, table := [([false], [true])] }) := rfl

example :
    (kemLeakyGuessAttack 2 []).IsQueryBounded 5 ∧
      Game.succProbability
        (kemGuessGame (fun _ => Cslib.BitString.uniformBits 2)
          (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
          (dummyAdversary 2 _ _) [] kemLeakyGuessAttack 2) = 1 ∧
      ¬ Game.SuccWithin
          (kemGuessGame (fun _ => Cslib.BitString.uniformBits 2)
            (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
            (dummyAdversary 2 _ _) [])
          Game.WithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨kemLeakyGuessAttack_isQueryBounded 2 [],
    succProbability_kemLeakyGuessAttack_eq_one _ 2 [], ?_⟩
  exact Game.SuccWithin.not_of_lt 2 5 kemLeakyGuessAttack
    (kemLeakyGuessAttack_isQueryBounded 2 []) (by
      rw [succProbability_kemLeakyGuessAttack_eq_one]; norm_num)

example :
    let Within : ℕ → ℕ × ℕ → KEMChallengeEnv _ _ → Prop := fun κ q env =>
      (env.choose κ []).IsQueryBounded q.1 ∧ ∀ k?, (env.distinguish κ [] k?).IsQueryBounded q.2
    (kemLeakyChallengeAttack.choose 2 []).IsQueryBounded 4 ∧
      (∀ k?, (kemLeakyChallengeAttack.distinguish 2 [] k?).IsQueryBounded 1) ∧
      (3 / 4 : ℝ≥0) ≤ Game.advantage
        (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
          (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
          false (dummyAdversary 2 _ _) [] kemLeakyChallengeAttack 2)
        (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
          (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
          true (dummyAdversary 2 _ _) [] kemLeakyChallengeAttack 2) ∧
      Game.advantage
        (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
          (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
          false (dummyAdversary 2 _ _) [] kemLeakyChallengeAttack 2)
        (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
          (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
          true (dummyAdversary 2 _ _) [] kemLeakyChallengeAttack 2) =
        1 - (((Cslib.BitString.uniformBits 2).eval.bind fun k =>
          (Cslib.BitString.uniformBits 2).eval.map fun k' => decide (k' = k)) true).toNNReal ∧
      ¬ Game.IndistinguishableWithin
          (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
            (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
            false (dummyAdversary 2 _ _) [])
          (kemChallengeGame (fun _ => Cslib.BitString.uniformBits 2)
            (kemLeakyBackdoor (fun _ => Cslib.BitString.uniformBits 2))
            true (dummyAdversary 2 _ _) [])
          Within (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro Within
  have hb : ∀ (κ : ℕ) (k : List Bool),
      (Cslib.BitString.uniformBits 2).eval k ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    intro _ k
    rw [Cslib.BitString.eval_uniformBits]
    refine (Cslib.BitString.uniformList_apply_le 2 k).trans_eq ?_
    norm_num
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  have hge := (show (3 / 4 : ℝ≥0) ≤ 1 - 1 / 4 by
    rw [le_tsub_iff_right h14]
    exact NNReal.coe_le_coe.mp (by norm_num)).trans
    (advantage_kemLeakyChallengeAttack_ge (fun _ => Cslib.BitString.uniformBits 2)
      (fun _ => 1 / 4) hb 2 [])
  refine ⟨kemLeakyChallengeAttack_choose_isQueryBounded 2 [],
    kemLeakyChallengeAttack_distinguish_isQueryBounded 2 [],
    hge, advantage_kemLeakyChallengeAttack_eq _ 2 [], ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt 2 (4, 1) kemLeakyChallengeAttack
    ⟨kemLeakyChallengeAttack_choose_isQueryBounded 2 [],
      kemLeakyChallengeAttack_distinguish_isQueryBounded 2 []⟩
    (lt_of_lt_of_le (by norm_num) hge)

example :
    (kemConstGuessAttack [false, false] 2 []).IsQueryBounded 4 ∧
      Game.succProbability
        (kemGuessGame (fun _ => Cslib.BitString.uniformBits 2)
          (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
          (dummyAdversary 2 _ _) [] (kemConstGuessAttack [false, false]) 2) =
        (1 / 4 : ℝ≥0) ∧
      ¬ Game.SuccWithin
          (kemGuessGame (fun _ => Cslib.BitString.uniformBits 2)
            (fun q s => s.onBackdoor (fun _ => Cslib.BitString.uniformBits 2) q)
            (dummyAdversary 2 _ _) [])
          Game.WithinQueries (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have heval : (Cslib.BitString.uniformBits 2).eval [false, false] = (1 / 4 : ENNReal) := by
    rw [Cslib.BitString.eval_uniformBits, Cslib.BitString.uniformList, PMF.map_apply]
    have heq : ∀ f : Fin 2 → Bool,
        (List.ofFn f = [false, false]) ↔ f = fun _ => false := by
      intro f; constructor
      · intro h
        funext i
        rcases i with ⟨_ | _ | _, hi⟩
        · exact congrArg (fun xs => xs[0]!) h
        · exact congrArg (fun xs => xs[1]!) h
        · omega
      · intro h; subst h; rfl
    rw [tsum_eq_single (fun _ => false)]
    · norm_num [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro f hf
      rw [ite_eq_right (fun h => absurd ((heq f).mp h.symm) hf)]
  have hsucc := succProbability_kemConstGuessAttack_eq
    (fun _ => Cslib.BitString.uniformBits 2) [false, false] 2 []
  rw [heval, one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, inv_eq_one_div] at hsucc
  refine ⟨kemConstGuessAttack_isQueryBounded [false, false] 2 [], hsucc, ?_⟩
  exact Game.SuccWithin.not_of_lt 2 4 (kemConstGuessAttack [false, false])
    (kemConstGuessAttack_isQueryBounded [false, false] 2 []) (by
      rw [hsucc]; norm_num)
