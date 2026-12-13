/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Concrete
import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete plain-UC emulation tests

Checked finite instances for `CslibFrontier/Crypto/Protocols/UC/EmulationConcrete.lean`, on the
threshold protocols `netThreshProto 2` and `netThreshProto 12` (scaling factor `d = 6`).

* `netThresh_scale_two_to_twelve`: the simulator `compSim (scaleNetSim 6) (repeatNetAdv 2)` has
  call budget `ucCompSimBound 6 2 = 20` and error `0`, while every simulator of call budget `11`
  fails already at error `1 / 2`, on the `2`-call environment `probeSimEnv`.
* `netThresh_overhead_bounds`: `EmulatesWithin` holds with overhead `7 * X + 6` and fails with the
  constant overhead `11` at error `1 / 2`; the asymptotic `Emulates` holds.
* `zero_query_boundary`: an environment that only samples a private coin has advantage `0`
  between `netThreshProto 0` and `netThreshProto 5`, which `probeSimEnv` separates with
  advantage `1`.
* `hCom_empty_univ_zero_errors`, `hCom_nonvacuous_regime`, `hComAnd_soundness_sharpness`:
  checked corruption-pattern `0`-error checks, `< 1` non-vacuous `hCom0HonestEnv` regime
  (`κ = 80, qA = 4, qZ = 340`), and `κ = 0`, `C = {0}` `advantage = 1` sharpness checks for
  `OTHomomorphicCommitment.Concrete`.

All declarations are `private`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcEmulation

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-- The adversary that ignores every activation and makes no call. -/
private def idleAdv : ExecAdversary 1 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () => pure () }

private theorem idleAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) : (idleAdv κ C).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure () 0, fun () () => OracleComp.IsCostBounded.pure ((), ()) 0⟩

/-- The environment that samples one private fair coin, outputs it, and makes no oracle query. -/
private noncomputable def coinEnv : Environment 1 Unit Bool Unit Unit := fun _ _ =>
  ProbOracleComp.sample ((fun u : Fin 2 => decide (u.val = 0)) <$> ProbComp.unifFin 1)

/-- Scaling the threshold from `2` to `12`: the simulator `compSim (scaleNetSim 6) (repeatNetAdv 2)`
has call budget `ucCompSimBound 6 2 = 2 * 7 + 6 = 20` and error `0` under `ucWithinCalls`. Every
simulator of call budget `11 < 12` fails already at error `1 / 2`: on `probeSimEnv` its advantage
is exactly `1`. -/
private theorem netThresh_scale_two_to_twelve :
    (∀ κ C, ((compSim (scaleNetSim 6) (repeatNetAdv 2)) κ C).IsBounded 20) ∧
      Game.IndistinguishableWithin (ucGame (netThreshProto 2) (repeatNetAdv 2))
        (ucGame (netThreshProto 12) (compSim (scaleNetSim 6) (repeatNetAdv 2)))
        ucWithinCalls (fun _ _ => 0) ∧
      ∀ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit, (∀ κ C, (S κ C).IsBounded 11) →
        ¬ Game.IndistinguishableWithin (ucGame (netThreshProto 2) (repeatNetAdv 2))
          (ucGame (netThreshProto 12) S) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fun κ C => (repeatNetAdv_isBounded 2 κ C).comp
      (scaleNetSim_isBounded (d := 6) (by norm_num) κ C),
    netThreshProto_scale_indistinguishableWithin 2 (d := 6) (by norm_num) (repeatNetAdv 2)
      ucWithinCalls,
    fun S hS => Game.IndistinguishableWithin.not_of_lt 0 2 ⟨∅, probeSimEnv, []⟩
      (probeSimEnv_withinCalls ∅ [] 0) ?_⟩
  rw [ucGame, ucGame, ← advantage]
  dsimp only
  rw [advantage_netThreshProto_eq_one (B_src := 2) (B_tgt := 12)
    (qA := 2) (b := 11) le_rfl (by norm_num) S 0 (hS 0 ∅) []]
  exact show ((1 / 2 : ℝ≥0) < 1) by norm_num

/-- `netThreshProto 2` emulates `netThreshProto 12` with error `0` and simulator overhead
`7 * X + 6`, but not with the constant overhead `11` at error `1 / 2`: an adversary of budget `2`
would get a simulator of budget `11 < 12`. The asymptotic `Emulates` holds, through
`emulates_of_game` with the simulator budget `ucCompSimBound 6 qA`. -/
private theorem netThresh_overhead_bounds :
    EmulatesWithin (netThreshProto 2) (netThreshProto 12)
        (Polynomial.C 7 * Polynomial.X + Polynomial.C 6) (fun _ _ _ => 0) ∧
      ¬ EmulatesWithin (netThreshProto 2) (netThreshProto 12) (Polynomial.C 11)
        (fun _ _ _ => (1 / 2 : ℝ≥0)) ∧
      Emulates (netThreshProto 2) (netThreshProto 12) := by
  refine ⟨netThreshProto_emulatesWithin 2 (d := 6) (by norm_num),
    not_emulatesWithin_netThreshProto 0 (by norm_num [Polynomial.eval_C]) (by norm_num), ?_⟩
  exact emulates_of_game (simOverhead := fun _ qA => ucCompSimBound 6 qA) (ε := fun _ _ _ => 0)
    (fun _ _ A _ hA => ⟨compSim (scaleNetSim 6) A,
      fun κ C => (hA κ C).comp (scaleNetSim_isBounded (d := 6) (by norm_num) κ C),
      netThreshProto_scale_indistinguishableWithin 2 (d := 6) (by norm_num) A ucWithinCalls⟩)
    (fun pA => ⟨pA * Polynomial.C 7 + Polynomial.C 6, fun κ => by
      simp [ucCompSimBound, Polynomial.eval_add, Polynomial.eval_mul]⟩)
    (fun _ _ => negligible_zero)

/-- `netThreshProto 0` always outputs `true` and `netThreshProto 5` outputs `false` against an idle
simulator, so `probeSimEnv` separates them with advantage `1`. The environment `coinEnv` samples
a private coin but makes no oracle query, and its advantage is `0`. -/
private theorem zero_query_boundary :
    advantage (netThreshProto 0) (netThreshProto 5) (repeatNetAdv 0) idleAdv ∅ coinEnv 0 [] = 0 ∧
      advantage (netThreshProto 0) (netThreshProto 5) (repeatNetAdv 0) idleAdv ∅ probeSimEnv 0 []
        = 1 :=
  ⟨advantage_eq_zero_of_isQueryBounded_zero _ _ _ _ ∅ coinEnv 0 []
      (ProbOracleComp.IsQueryBounded.sample _),
    advantage_netThreshProto_eq_one (Nat.le_refl 0) (by norm_num : 0 < 5) idleAdv 0
      (idleAdv_isBounded 0 ∅) []⟩

private theorem hCom_empty_univ_zero_errors (cap : ℕ → ℕ) (κ qZ : ℕ) :
    hComFixedLenError 0 ∅ κ = 0 ∧
      hComFixedLenError 0 Finset.univ κ = 0 ∧
      hComFotError 0 ∅ κ qZ = 0 ∧
      hComFotError 0 Finset.univ κ qZ = 0 ∧
      hCom2FixedLenError ∅ κ = 0 ∧
      hCom2FixedLenError Finset.univ κ = 0 ∧
      hCom2FotError cap ∅ κ qZ = 0 ∧
      hCom2FotError cap Finset.univ κ qZ = 0 ∧
      hComAndFotError cap ∅ κ qZ = hComAndError cap κ :=
  ⟨hComFixedLenError_eq_zero_empty 0 κ,
    hComFixedLenError_eq_zero_univ 0 κ,
    by simp [hComFotError, show (∅ : Finset (Fin 2)) ≠ {0} by decide,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide],
    by simp [hComFotError, show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide],
    hCom2FixedLenError_eq_zero_empty κ,
    hCom2FixedLenError_eq_zero_univ κ,
    hCom2FotError_eq_zero_empty cap κ qZ,
    hCom2FotError_eq_zero_univ cap κ qZ,
    hComAndFotError_eq_empty cap κ qZ⟩

private theorem hCom_nonvacuous_regime :
    let cap : ℕ → ℕ := fun κ => κ + 4
    ucWithinCalls 80 340 ⟨∅, hCom0HonestEnv 0 1 true false, []⟩ ∧
      (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) ∅
        (hCom0HonestEnv 0 1 true false) 80 []).eval = PMF.pure true ∧
      hComFixedLenError 0 {0} 80 < 1 ∧
      hComAndFotError cap {0} 80 (ucAbsorbBound 340 4) < 1 :=
  hCom0HonestEnv_nonvacuous_regime

private theorem hComAnd_soundness_sharpness
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (z : List Bool) :
    advantage (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
        (dummyAdversary 2 _ _) S {0} comAndCheatEnv 0 z = 1 ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (comAndProtocol (fun _ => 3)))
        (ucGame (fHComAnd (fun _ => 3)).toProtocol S) ucWithinCalls
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Computational.ConcreteEmulates
        (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
          (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
          (RoutedNetR HComAndOutput ComAndFullNetR) (fun _ => 1))
        (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
          (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
          (RoutedNetR HComAndOutput ComAndFullNetR) (fun _ => 1))
        (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
        (fun _ qZ => qZ) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨advantage_comAndCheatEnv_eq_one S z,
    not_indistinguishableWithin_comAndCheatEnv S (le_refl 18) (by norm_num),
    not_concreteEmulates_comAndCheatEnv (le_refl 18) (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcEmulation
