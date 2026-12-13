/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Protocols.PIR.CoalitionConcrete
import Mathlib.Algebra.Field.ZMod

/-!
# Checked tests for non-interactive and coalition PIR security games

Exercises `CslibFrontier.Crypto.Protocols.PIR.Concrete` and
`CslibFrontier.Crypto.Protocols.PIR.CoalitionConcrete` with explicit halting Turing-machine
query distinguishers (`WithinViewTime` using `Turing.MultiTapeTM.encFinite`), single-server
privacy vs full-coalition `advantage = 1` XOR attacks, Shamir `(t + 1)`-collusion `advantage = 1`
Lagrange-reconstruction refutations, and a concrete provably-correct `Fin 4` echo-query CGKS
communication refutation against `WithinViewTime`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePirCoalition

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open Cslib.Crypto.Protocols.PIR
open Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM
open scoped ENNReal NNReal

section WordTimeHelper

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

private theorem withinViewTime_forall_predicate {V : Type} [Finite V] (enc : V ↪ List Bool) :
    ∃ t : ℕ, ∀ p : V → Bool, WithinViewTime enc 0 t (queryPredicateDistinguisher p) := by
  classical
  have : Fintype (V → Bool) := Fintype.ofFinite _
  have hsingle : ∀ p : V → Bool,
      ∃ c : ℕ, WithinViewTime enc 0 c (queryPredicateDistinguisher p) := fun p =>
    let ⟨c, hc⟩ := withinViewTime_of_finite enc (queryPredicateDistinguisher p) p (fun _ _ => rfl)
    ⟨c, hc 0⟩
  choose c hc using hsingle
  refine ⟨Finset.univ.sup c, fun p => ?_⟩
  obtain ⟨T, hT, hcomp⟩ := hc p
  exact ⟨T, hT.trans (Finset.le_sup (Finset.mem_univ p)), hcomp⟩

end WordTimeHelper

section CoalitionTests

private theorem twoServer_single_vs_full_coalition_break :
    Game.IndistinguishableWithin (serverPrivacyGame (twoServer (Fin 3)) false (0 : Fin 3))
        (serverPrivacyGame (twoServer (Fin 3)) false (1 : Fin 3))
        (WithinViewTime (encFinite (Fin 3 → Bool))) (fun _ _ => 0) ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (0 : Fin 3))
            (coalitionPrivacyGame (twoServer (Fin 3)) Finset.univ (1 : Fin 3))
            (WithinViewTime (encFinite (↥(Finset.univ : Finset Bool) → Fin 3 → Bool))) ε := by
  refine ⟨indistinguishableWithin_serverPrivacyGame_of_isPrivate
    (isPrivate_twoServer (ι := Fin 3)) false (0 : Fin 3) (1 : Fin 3), ?_⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (↥(Finset.univ : Finset Bool) → Fin 3 → Bool))
    (twoServerXorDistinguisher (Fin 3) 0)
    (fun qs => xor (qs ⟨false, Finset.mem_univ _⟩ (0 : Fin 3))
      (qs ⟨true, Finset.mem_univ _⟩ (0 : Fin 3)))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_twoServer_full (ι := Fin 3)
    (by decide : (0 : Fin 3) ≠ 1) ⟨0, c, hc 0, hε⟩⟩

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
        (WithinViewTime (encFinite (({0} : Finset (Fin 3)) → Fin 3 → ZMod 5)))
        (fun _ _ => 0) ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) ({0, 1} : Finset (Fin 3)) 0)
            (coalitionPrivacyGame (shamir (Fin 3) paramsZMod5) ({0, 1} : Finset (Fin 3)) 1)
            (WithinViewTime (encFinite (({0, 1} : Finset (Fin 3)) → Fin 3 → ZMod 5))) ε := by
  refine ⟨indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate
    (isTPrivate_shamir paramsZMod5) {0} (by decide) 0 1, ?_⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (({0, 1} : Finset (Fin 3)) → Fin 3 → ZMod 5))
    (shamirReconstructDistinguisher paramsZMod5 {0, 1} (0 : Fin 3))
    (fun qT => decide (Shamir.reconstruct paramsZMod5 {0, 1} (fun s => qT s (0 : Fin 3)) = 1))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_shamir_succ paramsZMod5 (T := {0, 1})
    (by decide) (by decide : (0 : Fin 3) ≠ 1) ⟨0, c, hc 0, hε⟩⟩

private theorem shamirCube_t1_vs_succ_refutation :
    Game.IndistinguishableWithin
        (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) {0} (fun _ => 0))
        (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) {0} (fun _ => 1))
        (WithinViewTime (encFinite (({0} : Finset (Fin 3)) → Fin 2 → Fin 2 → ZMod 5)))
        (fun _ _ => 0) ∧
      ∃ c : ℕ, ∀ ε : ℕ → ℕ → ℝ≥0, ε 0 c < 1 →
        ¬ Game.IndistinguishableWithin
            (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) {0, 1} (fun _ => 0))
            (coalitionPrivacyGame (shamirCube (Fin 2) (Fin 2) paramsZMod5) {0, 1} (fun _ => 1))
            (WithinViewTime
              (encFinite (({0, 1} : Finset (Fin 3)) → Fin 2 → Fin 2 → ZMod 5))) ε := by
  refine ⟨indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate
    (isTPrivate_shamirCube paramsZMod5) {0} (by decide) _ _, ?_⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (({0, 1} : Finset (Fin 3)) → Fin 2 → Fin 2 → ZMod 5))
    (shamirCubeReconstructDistinguisher paramsZMod5 {0, 1} (0 : Fin 2) (0 : Fin 2))
    (fun qT => decide (Shamir.reconstruct paramsZMod5 {0, 1} (fun s => qT s 0 0) = 1))
    (fun _ _ => rfl)
  exact ⟨c, fun ε hε => not_indistinguishableWithin_shamirCube_succ paramsZMod5 (T := {0, 1})
    (by decide) (0 : Fin 2) (by decide : (0 : Fin 2) ≠ 1) ⟨0, c, hc 0, hε⟩⟩

private def echoQueryFin4 : Scheme (Fin 4) Unit Unit (Fin 4) Bool where
  query i := pure ((), fun _ => i)
  answer _ x q := x q
  reconstruct _ _ ans := ans ()

private theorem cgks_echoQuery_fin4_refutes :
    echoQueryFin4.IsCorrect ∧ communication Unit (Fin 4) Bool < Fintype.card (Fin 4) ∧
      ¬ ∀ i i', Game.IndistinguishableWithin
          (coalitionPrivacyGame echoQueryFin4 Finset.univ i)
          (coalitionPrivacyGame echoQueryFin4 Finset.univ i')
          (WithinViewTime (encFinite (↥(Finset.univ : Finset Unit) → Fin 4)))
          (fun _ _ => 0) := by
  have hcorr : echoQueryFin4.IsCorrect :=
    echoQueryFin4.isCorrect_iff_eval_run.mpr fun x i => by
      rw [IndexedScheme.eval_run]
      simp [echoQueryFin4, ProbComp.eval_pure, PMF.map, PMF.pure_bind]
  have hcomm : communication Unit (Fin 4) Bool < Fintype.card (Fin 4) := by
    rw [communication_eq]
    decide
  obtain ⟨t, hadm⟩ :=
    withinViewTime_forall_predicate (encFinite (↥(Finset.univ : Finset Unit) → Fin 4))
  exact ⟨hcorr, hcomm,
    not_indistinguishableWithin_coalition_of_communication_lt echoQueryFin4 hcorr hcomm rfl hadm⟩

end CoalitionTests

end CslibFrontierTests.Crypto.ConcretePirCoalition
