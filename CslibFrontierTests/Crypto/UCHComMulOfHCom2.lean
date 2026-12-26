/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Committed multiplication over `(fHCom2Word, fMulOTWord)` tests

External `module`-mode instantiations of `HComMulWordOfHCom2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HComMulWordOfHCom2Tests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def linCap (κ : ℕ) : ℕ := κ + 2

private theorem computable_linCap : ComputableInPolyTime linCap encUnary encNat := by
  unfold linCap
  realize_ppt

private theorem polyBounded_linCap : PolynomiallyBounded linCap := by
  unfold linCap
  fun_prop

-- The protocol and simulator certificates and the emulation steps share one set of ports at
-- `cap κ = κ + 2`, and the concrete step also accepts the superpolynomial capacity `cap κ = 2 ^ κ`.
private example {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : (hComMulOfHCom2Source control).Eligible control A) :
    (hComMulWordProtocolOfHCom2 linCap).IsPPT hcomMulPartyPort hComMulOfHCom2CompNetPort ∧
      (compSim (hComMulWordSimOfHCom2 linCap) A).IsPPT (hComMulTarget Q R).network control ∧
      Computational.ConcreteEmulates (hComMulOfHCom2RuntimeSource control)
        (hComMulRuntimeTarget control)
        (hComMulWordProtocolOfHCom2 fun κ => 2 ^ κ) (fHComMulWord fun κ => 2 ^ κ).toProtocol
        (fun _ b => b) (fun κ _ => hComMulOfHCom2Err (fun κ => 2 ^ κ) κ) ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulOfHCom2Source control)
        (hComMulTarget Q R) (hComMulWordProtocolOfHCom2 linCap) (fHComMulWord linCap).toProtocol ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulOfHCom2Source control)
        (hComMulTarget Q R) (hComMulWordProtocolOfHCom2 linCap) (fHComMul linCap).toProtocol :=
  ⟨hComMulWordProtocolOfHCom2_isPPT computable_linCap,
    isPPT_compSim_hComMulWordSimOfHCom2 computable_linCap hA.2,
    hComMulWordOfHCom2_concreteEmulates ComputableInPolyTime.binary_two_pow control,
    hComMulWordOfHCom2_emulatesOn_fHComMulWord_admissible computable_linCap polyBounded_linCap
      control,
    hComMulWordOfHCom2_emulatesOn_admissible computable_linCap polyBounded_linCap control⟩

-- The source profile is inhabited: `dummyAdversary` is eligible over the real-network port.
private example :
    ∃ A, (hComMulOfHCom2Source hComMulOfHCom2RealNetPort).Eligible hComMulOfHCom2RealNetPort A :=
  ⟨_, hComMulOfHCom2Source_eligible_dummy⟩

-- At `cap κ = κ + 2` and `κ = 24`, any adversary has advantage below `1 / 10` when one party is
-- corrupted, and `dummyAdversary` stays below the committed-AND term alone when both are.
private example {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R)
    (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (ZD : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR)
    (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2 linCap) (fHComMulWord linCap).toProtocol A
        (compSim (hComMulWordSimOfHCom2 linCap) A) {1} Z 24 z < (10 : ℝ≥0)⁻¹ ∧
      advantage (hComMulWordProtocolOfHCom2 linCap) (fHComMulWord linCap).toProtocol
        (dummyAdversary 2 _ _) (hComMulWordSimOfHCom2 linCap) Finset.univ ZD 24 z ≤
          (mulExtCap linCap 24 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 24 := by
  refine ⟨(advantage_hComMulWordProtocolOfHCom2_compSim_le linCap A {1} Z 24 z).trans_lt ?_,
    advantage_hComMulWordProtocolOfHCom2_dummy_le_of_iff linCap (by simp) ZD 24 z⟩
  rw [← NNReal.coe_lt_coe]
  norm_num [hComMulOfHCom2Err, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen, linCap]

-- The session-`0` simulator meets the caller hypothesis of `isPPT_compSim_hComMulSimWord`, and the
-- composite simulator is the composition through it.
private example :
    SteadyAdversaryAdmissible hcomMulRealNetPort hComMulOfHCom2RealNetPort
        (hComMulWordSlotSimOfHCom2 linCap) ∧
      SteadyAdversaryAdmissible comAndIdealNetPort comAndRealNetPort (comAndSimWord linCap) ∧
      hComMulWordSimOfHCom2 linCap =
        compSim (hComMulSimWord linCap) (hComMulWordSlotSimOfHCom2 linCap) :=
  ⟨steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2 computable_linCap,
    steadyAdversaryAdmissible_comAndSimWord computable_linCap, rfl⟩

end CslibFrontierTests.Crypto.HComMulWordOfHCom2Tests
