/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW

set_option linter.privateModule false

/-!
# Tests: `(F_CT, F_Com, F_ZK, Ω)`-Hybrid Malicious GMW Compiler Witnesses

Concrete non-vacuity and separation witnesses for `Cslib.Crypto.Protocols.MPC.MaliciousGMW`:

1. `witness_maliciousGMW_2pc_and`: honest non-aborting delivery (`o.Delivered`) for compiled
   `twoPartyAndProtocol`, exact distinguishing advantage `1` against uncompiled
   `twoPartyAndProtocol`, and distinguishing advantage `0` for `gmwCompile twoPartyAndProtocol` and
   `gmwCompile twoPartyMulProtocol`.
2. `witness_maliciousGMW_noCT_necessity`: omitting `F_CT` allows `biasedCoinAdversary` to achieve
   distinguishing advantage `≥ 1 / 2` against `twoPartyMulProtocol`, whereas the full
   `(F_CT, F_Com, F_ZK, Ω)`-hybrid compiler achieves distinguishing advantage `0` against every
   active adversary.
-/

namespace CslibFrontierTests.Crypto.MaliciousGMW

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.MPC.MaliciousGMW
open scoped NNReal

/-- **Concrete Non-Vacuity Witness 1 (`witness_maliciousGMW_2pc_and`)**: unconditionally witnesses
honest non-aborting correctness of `gmwCompile twoPartyAndProtocol` and
`gmwCompile twoPartyMulProtocol` on concrete inputs alongside the exact `1`-vs-`0` active
OT-flipping separation. -/
theorem witness_maliciousGMW_2pc_and :
    (∀ o ∈ (realHybridExec (gmwCompile twoPartyAndProtocol) ot14World ({0} : Finset (Fin 2))
        (honestAdversary twoPartyAndProtocol ({0} : Finset (Fin 2))) andAttackInput).support,
      o.Delivered) ∧
    (∀ S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit,
      maliciousAdvantage
        (uncompiledRealExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
          otFlipAdversary andAttackInput)
        (idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S andAttackInput)
        andAttackDistinguisher = 1) ∧
    (maliciousAdvantage
      (realHybridExec (gmwCompile twoPartyAndProtocol) ot14World ({0} : Finset (Fin 2))
        (honestAdversary twoPartyAndProtocol ({0} : Finset (Fin 2))) andAttackInput)
      (idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2))
        (gmwMaliciousSim twoPartyAndProtocol twoPartyAndSim ({0} : Finset (Fin 2))
          (honestAdversary twoPartyAndProtocol ({0} : Finset (Fin 2)))) andAttackInput)
      andAttackDistinguisher = 0) ∧
    (maliciousAdvantage
      (realHybridExec (gmwCompile twoPartyMulProtocol) ot14World ({0} : Finset (Fin 2))
        (honestAdversary twoPartyMulProtocol ({0} : Finset (Fin 2))) mulNoCTInput)
      (idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2))
        (gmwMaliciousSim twoPartyMulProtocol twoPartyMulSim ({0} : Finset (Fin 2))
          (honestAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)))) mulNoCTInput)
      mulNoCTDistinguisher = 0) :=
  ⟨fun _ ho => gmwCompile_correct_delivered twoPartyAndProtocol ot14World _ _ ho,
   gmwCompile_activeSeparation_fix.1,
   gmwCompile_activeSeparation_fix.2.1 _ _ _ _ _,
   gmwCompile_activeSeparation_fix.2.2 _ _ _ _ _⟩

/-- **Concrete `F_CT`-Necessity Witness 2**: on `twoPartyMulProtocol` at `C = {0}` and concrete
input `((false, false), (false, false))`, omitting `F_CT` yields distinguishing advantage `≥ 1/2`
against every `AbortSimulator`, while the full `(F_CT, F_Com, F_ZK, Ω)`-hybrid compiler
`gmwCompile twoPartyMulProtocol` achieves distinguishing advantage `0` against all active
adversaries. -/
theorem witness_maliciousGMW_noCT_necessity :
    (∀ S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
        ({0} : Finset (Fin 2)) Unit,
      (1 / 2 : ℝ≥0) ≤ maliciousAdvantage
        (realHybridExecNoCT twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
          biasedCoinAdversary mulNoCTInput)
        (idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S mulNoCTInput)
        mulNoCTDistinguisher) ∧
    (∀ (AdvOut : Type) (A : ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) AdvOut)
        (D : ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) AdvOut → Game),
      maliciousAdvantage
        (realHybridExec (gmwCompile twoPartyMulProtocol) ot14World ({0} : Finset (Fin 2))
          A mulNoCTInput)
        (idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2))
          (gmwMaliciousSim twoPartyMulProtocol twoPartyMulSim ({0} : Finset (Fin 2)) A)
          mulNoCTInput) D = 0) :=
  ⟨noCT_breaks_twoPartyMul,
   fun _ A D => gmwCompile_activeSeparation_fix.2.2 _ _ A _ D⟩

end CslibFrontierTests.Crypto.MaliciousGMW
