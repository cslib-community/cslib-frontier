/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Protocols.PIR.CoalitionConcrete
import Mathlib.Data.ZMod.Basic

/-!
# Checked tests for non-interactive and coalition PIR security games

Exercises `CslibFrontier.Crypto.Protocols.PIR.Concrete` and
`CslibFrontier.Crypto.Protocols.PIR.CoalitionConcrete` with explicit halting Turing-machine
query distinguishers (`WithinViewTime`), single-server privacy vs full-coalition `advantage = 1`
XOR attacks, Shamir `(t + 1)`-collusion refutations, cube/covering-code privacy and correctness
checks, GKST smooth-code reduction checks, and CGKS linear-summation query-support refutations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePirCoalition

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open Cslib.Crypto.Protocols.PIR
open Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM
open scoped ENNReal NNReal

section WordTimeHelper

private noncomputable def encFinite {V : Type} [Fintype V] : V ↪ List Bool :=
  ((Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩).trans encUnary

private def WithinViewTime {V : Type} (enc : V ↪ List Bool) (n t : ℕ)
    (adv : ℕ → V → ProbComp Bool) : Prop :=
  ∃ T : ℕ → ℕ, T n ≤ t ∧ ∀ k, ComputesInTimeOn enc encBool (fun _ => T k) (adv k)

private theorem withinViewTime_of_finite {V : Type} [Finite V] (enc : V ↪ List Bool)
    (adv : ℕ → V → ProbComp Bool) (d : V → Bool) (h : ∀ k v, adv k v = pure (d v)) :
    ∃ c : ℕ, ∀ n, WithinViewTime enc n c adv := by
  obtain ⟨c, hc⟩ :=
    computableInTimeAndSpace_of_finite (encIn := enc) (encOut := encBool) d
  exact ⟨c, fun _ => ⟨fun _ => c, le_rfl, fun k =>
    hc.computesInTimeOn.congr fun v => congrArg ProbComp.eval (h k v).symm⟩⟩

end WordTimeHelper

section CoalitionTests

private theorem twoServer_single_vs_full_coalition_break :
    Game.IndistinguishableWithin (serverPrivacyGame (twoServer (Fin 3)) false (0 : Fin 3))
        (serverPrivacyGame (twoServer (Fin 3)) false (1 : Fin 3))
        (WithinViewTime (encFinite (V := Fin 3 → Bool))) (fun _ _ => 0) ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (0 : Fin 3))
            (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (1 : Fin 3))
            (WithinViewTime (encFinite (V := ↥(Finset.univ : Finset Bool) → Fin 3 → Bool))) ε := by
  refine ⟨indistinguishableWithin_serverPrivacyGame_of_isPrivate
    (isPrivate_twoServer (ι := Fin 3)) false (0 : Fin 3) (1 : Fin 3), ?_⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (V := ↥(Finset.univ : Finset Bool) → Fin 3 → Bool))
    (twoServerXorDistinguisher (Fin 3) 0)
    (fun qs => xor (qs ⟨false, Finset.mem_univ _⟩ (0 : Fin 3))
      (qs ⟨true, Finset.mem_univ _⟩ (0 : Fin 3)))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_twoServer_full (ι := Fin 3)
    (by decide : (0 : Fin 3) ≠ 1) _ ε ⟨0, c, hc 0, hε⟩⟩

example :
    Game.advantage
        (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (0 : Fin 3)
          (twoServerXorDistinguisher (Fin 3) 0) 0)
        (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (1 : Fin 3)
          (twoServerXorDistinguisher (Fin 3) 0) 0) = 1 :=
  advantage_twoServerXorDistinguisher_eq_one (by decide : (0 : Fin 3) ≠ 1) 0

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def paramsZMod5 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := fun i => (i.val + 1 : ℕ)
  point_injective := by decide
  point_nonzero := by decide

private theorem shamir_t1_vs_succ_refutation :
    Game.IndistinguishableWithin (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) {0} (0 : Fin 3))
        (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) {0} (1 : Fin 3))
        (WithinViewTime (encFinite (V := ({0} : Finset (Fin 3)) → Fin 3 → ZMod 5)))
        (fun _ _ => 0) ∧
      ¬ ∀ (T : Finset (Fin 3)), T.card ≤ paramsZMod5.threshold + 1 → ∀ i i',
        Game.IndistinguishableWithin (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) T i)
          (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) T i')
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_shamir_of_card_le paramsZMod5 (by decide) 0 1 _,
    not_indistinguishableWithin_shamir_succ paramsZMod5⟩

private theorem shamirCube_t1_vs_succ_refutation :
    Game.IndistinguishableWithin
        (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) {0} (fun _ => 0))
        (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) {0} (fun _ => 1))
        (WithinViewTime (encFinite (V := ({0} : Finset (Fin 3)) → Fin 2 → Fin 2 → ZMod 5)))
        (fun _ _ => 0) ∧
      ¬ ∀ (T : Finset (Fin 3)), T.card ≤ paramsZMod5.threshold + 1 → ∀ i i',
        Game.IndistinguishableWithin
          (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) T i)
          (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) T i')
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_shamirCube_of_card_le paramsZMod5 (by decide) _ _ _,
    not_indistinguishableWithin_shamirCube_succ (D := Fin 2) (κ := Fin 2) paramsZMod5⟩

private theorem cube_and_coveringCode_concrete :
    Game.IndistinguishableWithin
        (serverPrivacyGame (cube (Fin 2) (Fin 2)) (fun _ => false) (fun _ => 0))
        (serverPrivacyGame (cube (Fin 2) (Fin 2)) (fun _ => false) (fun _ => 1))
        (WithinViewTime (encFinite (V := Fin 2 → Fin 2 → Bool))) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (serverPrivacyGame (RadiusOneCover.cubeThree.scheme (Fin 2)) true (fun _ => 0))
        (serverPrivacyGame (RadiusOneCover.cubeThree.scheme (Fin 2)) true (fun _ => 1))
        (WithinViewTime (encFinite (V := Fin 3 → Fin 2 → Bool))) (fun _ _ => 0) ∧
      Game.SuccWithin (correctnessFailureGame (RadiusOneCover.cubeThree.scheme (Fin 2)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_cube (D := Fin 2) (κ := Fin 2) (fun _ => false) _ _ _,
    indistinguishableWithin_coveringCode RadiusOneCover.cubeThree true _ _ _,
    succWithin_correctnessFailureGame_of_isCorrect
      (RadiusOneCover.cubeThree.isCorrect_scheme (ι := Fin 2))⟩

private theorem twoServer_smoothDecoder_concrete :
    Code.IsSmoothDecoder (smoothCode (twoServer (Fin 3)) (0 : Fin 3)) 2 3
      ((1 / 2 : ℝ) - 2 * (0 : ℝ) / 2) (smoothDecoder (twoServer (Fin 3)) (0 : Fin 3)) := by
  have hpriv : ∀ s i, Game.IndistinguishableWithin
      (fun (adv : ℕ → (Fin 3 → Bool) → Game) n =>
        (ProbComp.eval ((twoServer (Fin 3)).serverQuery s i)).bind (adv n))
      (fun adv n => (ProbComp.eval ((twoServer (Fin 3)).serverQuery s (0 : Fin 3))).bind (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro s i _ _ adv _
    rw [(isPrivate_twoServer (ι := Fin 3)).eval_serverQuery_eq s i 0]
    exact (Game.advantage_self _).le
  have hdec :=
    isSmoothDecoder_smoothDecoder_of_indistinguishableWithin (twoServer (Fin 3)) (0 : Fin 3) 0
      hpriv isCorrect_twoServer.recovers
  norm_num [Fintype.card_bool] at hdec ⊢
  exact hdec

private theorem evenTwoServer_statPrivateAt_and_support :
    Game.IndistinguishableWithin
        (serverPrivacyGame (evenTwoServer (0 : Fin 3)) false (1 : Fin 3))
        (serverPrivacyGame (evenTwoServer (0 : Fin 3)) false (0 : Fin 3))
        (WithinViewTime (encFinite (V := Fin 3 → Bool))) (fun _ _ => 0) ∧
      (ProbComp.eval ((evenTwoServer (0 : Fin 3)).serverQuery false (0 : Fin 3))).support.ncard =
        2 ^ (3 - 1) := by
  refine ⟨indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt le_rfl
    ((isPrivate_evenTwoServer (0 : Fin 3)).isStatPrivate_zero.isStatPrivateAt (0 : Fin 3))
    false 1, ?_⟩
  simpa [Fintype.card_fin] using ncard_support_evenTwoServer (0 : Fin 3) false (0 : Fin 3)

private def brokenLinearSummation : Scheme (Fin 3) Bool Unit (Fin 3 → Bool) Bool where
  query i := pure ((), fun s => if s then Pi.single i true else fun _ => false)
  answer _ x q := x ⬝ᵥ q
  reconstruct _ _ a := a false + a true

private theorem brokenLinearSummation_correct_and_refutes :
    brokenLinearSummation.IsLinearSummation ∧ brokenLinearSummation.IsCorrect ∧
      ¬ ∀ b i i', Game.IndistinguishableWithin
          (serverPrivacyGame brokenLinearSummation b i)
          (serverPrivacyGame brokenLinearSummation b i')
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hlin : brokenLinearSummation.IsLinearSummation :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hcorr : brokenLinearSummation.IsCorrect := by
    rw [brokenLinearSummation.isCorrect_iff]
    intro x i r q hq
    simp only [brokenLinearSummation, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hq
    rcases Prod.ext_iff.mp hq with ⟨_, rfl⟩
    change x ⬝ᵥ (fun _ => false) + x ⬝ᵥ Pi.single i true = x i
    rw [← dotProduct_add, show (fun _ : Fin 3 => false) = 0 from rfl, zero_add]
    exact dotProduct_single_one x i
  have hlt : (ProbComp.eval (brokenLinearSummation.serverQuery false (0 : Fin 3))).support.ncard <
      2 ^ (Fintype.card (Fin 3) - 1) := by
    have hsup : (ProbComp.eval (brokenLinearSummation.serverQuery false (0 : Fin 3))).support =
        {fun _ => false} := by
      rw [Scheme.eval_serverQuery]
      simp [brokenLinearSummation, ProbComp.eval_pure, PMF.support_pure]
    rw [hsup, Set.ncard_singleton, Fintype.card_fin]
    norm_num
  exact ⟨hlin, hcorr, not_indistinguishableWithin_linearSummation_of_ncard_lt
    brokenLinearSummation hlin hcorr false 0 hlt⟩

private theorem cgks_oneServer_bit_refutes {R : Type}
    (P : Scheme (Fin 2) Unit R Unit Bool) (hcorr : P.IsCorrect) :
    ¬ ∀ (T : Finset Unit), T.card ≤ Fintype.card Unit → ∀ i i',
      Game.IndistinguishableWithin (coalitionPrivacyGame P T i)
        (coalitionPrivacyGame P T i') (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine not_indistinguishableWithin_coalition_of_communication_lt P hcorr ?_
  rw [communication_eq]
  decide

end CoalitionTests

end CslibFrontierTests.Crypto.ConcretePirCoalition
