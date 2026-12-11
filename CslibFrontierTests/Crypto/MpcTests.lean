/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.BGW
import CslibFrontier.Crypto.Protocols.MPC.AllToAllConcrete
import CslibFrontier.Crypto.Protocols.MPC.Beaver
import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring.Concrete
import CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Malicious.Concrete
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Concrete
import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition.Concrete
import CslibFrontier.Init
import CslibFrontier.Probability.PMF.Bind
import CslibFrontierTests.Crypto.MaliciousMPC
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# MPC protocol, OT combiner, daBit, Beaver squaring, and malicious security tests

Consolidated concrete checks and non-vacuity refutations for BGW, Beaver triples, broadcast
and all-to-all channels, OT combiners, daBit/edaBit, Beaver squaring, malicious MPC, Yao
composition, and OT triples.
-/

set_option linter.privateModule false

/-! ## BGW -/

section BGWSection

namespace CslibFrontierTests.Crypto.BGW

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.BGW
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Canonical 3-party degree-1 Shamir parameters over `ZMod 5` with nonzero evaluation points
`point i = i.val + 1 ∈ {1, 2, 3}` and threshold `t = 1` (`2 * t = 2 < 3`). -/
def params3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

local instance (s : Finset (Fin 3)) : Decidable (authorized params3 s) :=
  inferInstanceAs (Decidable (params3.threshold + 1 ≤ s.card))

/-- Degree-1 randomness `rA = ![2]` for secret `a = 3` (`P_A(X) = 3 + 2X`). -/
def rA : Randomness params3 := ![2]

/-- Degree-1 randomness `rB = ![4]` for secret `b = 4` (`P_B(X) = 4 + 4X`). -/
def rB : Randomness params3 := ![4]

/-- Degree-2 zero-masking randomness `rZ = ![1, 3]` for `bgwMulStep`. -/
def rZ : Fin (2 * params3.threshold) → ZMod 5 := ![1, 3]

/-- Per-party degree-1 resharing randomness for BGW degree reduction. -/
def rSub : Fin 3 → Randomness params3 := ![![1], ![2], ![4]]

/-- Concrete 3-party input vector `![3, 4, 2]` with sum `3 + 4 + 2 = 4 : ZMod 5`. -/
def sampleInputs3 : Fin 3 → ZMod 5 := ![3, 4, 2]

/-! ### 1. Linear homomorphisms and authorized reconstruction -/

/-- Concrete evaluation of `share params3 0 3`: sharing `3` with zero randomness gives
`![3, 3, 3]`. -/
example : (fun i : Fin 3 => share params3 0 3 i) = ![3, 3, 3] := by
  ext i
  rw [share_zero_randomness]
  fin_cases i <;> rfl

/-- Reconstructing `share params3 rA 3` on the 2-party coalition `{0, 1}` recovers `3 : ZMod 5`
directly via `reconstruct_share_eq_secret`. -/
example :
    reconstruct params3 ({0, 1} : Finset (Fin 3))
      (fun i : ({0, 1} : Finset (Fin 3)) => share params3 rA 3 i) = 3 :=
  reconstruct_share_eq_secret params3 rA 3 (by decide)

/-- Any 2-party coalition is authorized for `params3` (`threshold + 1 = 2`). -/
example : authorized params3 ({0, 1} : Finset (Fin 3)) := by
  decide

/-- Reconstructing pointwise share sums over the 2-party coalition `{0, 1}` recovers
`3 + 4 = 2 : ZMod 5`. -/
example :
    reconstruct params3 ({0, 1} : Finset (Fin 3))
      (fun i : ({0, 1} : Finset (Fin 3)) =>
        share params3 rA 3 i + share params3 rB 4 i) = (2 : ZMod 5) :=
  reconstruct_share_add params3 rA rB 3 4 (by decide)

/-- Reconstructing scalar-multiplied shares over `{1, 2}` recovers `2 * 3 = 1 : ZMod 5`. -/
example :
    reconstruct params3 ({1, 2} : Finset (Fin 3))
      (fun i : ({1, 2} : Finset (Fin 3)) =>
        (2 : ZMod 5) * share params3 rA 3 i) = (1 : ZMod 5) :=
  reconstruct_share_smul params3 2 rA 3 (by decide)

/-- Additivity of `Shamir.reconstruct` on concrete share vectors over `{0, 1}`. -/
example (σ₁ σ₂ : ({0, 1} : Finset (Fin 3)) → ZMod 5) :
    reconstruct params3 ({0, 1} : Finset (Fin 3)) (σ₁ + σ₂) =
      reconstruct params3 ({0, 1} : Finset (Fin 3)) σ₁ +
        reconstruct params3 ({0, 1} : Finset (Fin 3)) σ₂ :=
  reconstruct_add params3 ({0, 1} : Finset (Fin 3)) σ₁ σ₂

/-! ### 2. Multiplicative property and BGW degree reduction (`2 * t < 3`) -/

/-- Reconstructing the pointwise product of degree-1 shares across all 3 parties recovers
`3 * 4 = 2 : ZMod 5`. -/
example :
    Polynomial.reconstruct params3.point
      (fun i : Fin 3 => share params3 rA 3 i * share params3 rB 4 i) = (2 : ZMod 5) :=
  reconstruct_mul_share_eq_mul params3 (by decide) rA rB 3 4

/-- Reconstructing the degree-2 zero-randomized product `bgwMulStep` across all 3 parties recovers
`3 * 4 = 2 : ZMod 5`. -/
example :
    Polynomial.reconstruct params3.point
      (bgwMulStep params3 rA 3 rB 4 rZ) = (2 : ZMod 5) :=
  reconstruct_bgwMulStep_eq_mul params3 (by decide) rA 3 rB 4 rZ

/-- After BGW degree reduction, the 2-party coalition `{0, 2}` reconstructs `3 * 4 = 2 : ZMod 5`
from the degree-1 reduced shares. -/
example :
    reconstruct params3 ({0, 2} : Finset (Fin 3))
      (fun i : ({0, 2} : Finset (Fin 3)) =>
        bgwDegreeReduceShare params3
          (fun j k => share params3 (rSub j)
            (share params3 rA 3 j * share params3 rB 4 j) k) i) = (2 : ZMod 5) :=
  reconstruct_bgwDegreeReduceShare_mul_eq_mul params3 (by decide) rA rB 3 4 rSub (by decide)

/-! ### 3. Unauthorized-coalition marginal uniformity -/

/-- Singleton coalition `{0}` (`|{0}| = 1 ≤ threshold`) has a uniform marginal share distribution
for any secret in `ZMod 5`. -/
example (secret : ZMod 5) :
    (PMF.uniformOfFintype (Randomness params3)).map
      (fun coeffs (i : ({0} : Finset (Fin 3))) => share params3 coeffs secret i) =
    PMF.uniformOfFintype (({0} : Finset (Fin 3)) → ZMod 5) :=
  uniformOfFintype_map_restrict_share params3 {0} (by decide) secret

/-- Empty coalition `∅` marginal share distribution is uniform. -/
example (secret : ZMod 5) :
    (PMF.uniformOfFintype (Randomness params3)).map
      (fun coeffs (i : (∅ : Finset (Fin 3))) => share params3 coeffs secret i) =
    PMF.uniformOfFintype ((∅ : Finset (Fin 3)) → ZMod 5) :=
  uniformOfFintype_map_restrict_share params3 ∅ (by decide) secret

/-! ### 4. Synchronous BGW protocols: end-to-end execution and $1$-privacy -/

/-- End-to-end execution of `bgwDegreeReductionProtocol params3` on degree-1 shares of `3` and `4`:
a supported outcome exists and the 2-party coalition `{0, 1}` reconstructs `3 * 4 = 2 : ZMod 5`
from the protocol outputs. -/
example :
    ∃ res ∈ ((bgwDegreeReductionProtocol params3).evalWith noOracleWorld
        (fun i => (share params3 rA 3 i, share params3 rB 4 i))).support,
      reconstruct params3 ({0, 1} : Finset (Fin 3))
        (({0, 1} : Finset (Fin 3)).restrict res.2) = (2 : ZMod 5) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((bgwDegreeReductionProtocol params3).evalWith noOracleWorld
      (fun i => (share params3 rA 3 i, share params3 rB 4 i)))
  refine ⟨res, hres, ?_⟩
  exact reconstruct_output_bgwDegreeReductionProtocol_eq_mul (s := {0, 1}) params3 (by decide)
    rA rB 3 4 hres (by decide)

/-- Coalition view simulation for `bgwDegreeReductionProtocol params3` on singleton coalition
`{0}`. -/
example (uv : Fin 3 → ZMod 5 × ZMod 5) :
    let I : Finset (Fin 3) := {0}
    ((bgwDegreeReductionProtocol params3).evalWith noOracleWorld uv).map (fun r => I.restrict r.1) =
      ProbComp.eval (bgwDegreeReductionViewSim params3 I (I.restrict uv)) :=
  map_restrict_evalWith_bgwDegreeReductionProtocol params3 {0} (by decide) uv

/-- End-to-end execution of `bgwSumProtocol params3` on `sampleInputs3 = ![3, 4, 2]`: a supported
execution exists and every party outputs `3 + 4 + 2 = 4 : ZMod 5`. -/
example :
    ∃ res ∈ ((bgwSumProtocol params3).evalWith noOracleWorld sampleInputs3).support,
      res.2 = ![4, 4, 4] := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((bgwSumProtocol params3).evalWith noOracleWorld sampleInputs3)
  refine ⟨res, hres, ?_⟩
  rw [output_bgwSumProtocol params3 sampleInputs3 hres]
  decide

/-- Full joint view-and-output $1$-privacy of `bgwSumProtocol params3` on singleton coalition `{1}`
and inputs `sampleInputs3`. -/
example :
    let I : Finset (Fin 3) := {1}
    ProbComp.eval (idealJoint (bgwSumFunctionality 3) I (bgwSumSim params3 I) sampleInputs3) =
      (bgwSumProtocol params3).realJoint noOracleWorld I sampleInputs3 :=
  perfectSemiHonestPrivateLe_bgwSum params3 {1} (by decide) sampleInputs3

/-- Edge case `I = ∅` for `perfectSemiHonestPrivateLe_bgwSum`. -/
example :
    let I : Finset (Fin 3) := ∅
    ProbComp.eval (idealJoint (bgwSumFunctionality 3) I (bgwSumSim params3 I) sampleInputs3) =
      (bgwSumProtocol params3).realJoint noOracleWorld I sampleInputs3 :=
  perfectSemiHonestPrivateLe_bgwSum params3 ∅ (by decide) sampleInputs3

/-- Zero `semiHonestAdvantage` for any distinguisher `D` against singleton coalition `{2}` in
`bgwSumProtocol params3`. -/
example (D : ((i : ({2} : Finset (Fin 3))) →
      PartyView (fun _ => ZMod 5) (fun _ => Randomness params3)
        (bgwSumSchedule 3 (ZMod 5)) i) × (Fin 3 → ZMod 5) → ProbComp Bool) :
    semiHonestAdvantage (bgwSumProtocol params3) noOracleWorld (bgwSumFunctionality 3)
      {2} (bgwSumSim params3 {2}) sampleInputs3 D = 0 :=
  (perfectSemiHonestPrivateLe_bgwSum params3).semiHonestAdvantage_eq_zero
    (by decide) sampleInputs3 D

end CslibFrontierTests.Crypto.BGW

end BGWSection

/-! ## Beaver -/

section BeaverSection

namespace CslibFrontierTests.Crypto.Beaver

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open scoped ENNReal NNReal

/-! ### 1. Concrete 3-party and 1-party Beaver triples & multiplication over `ZMod 5` -/

/-- Explicit valid 3-party Beaver triple over `ZMod 5`:
`a = (1, 2, 4)` (sum `2`), `b = (3, 1, 0)` (sum `4`), `c = (4, 2, 2)` (sum `3 = 2 * 4`). -/
def sampleTriple3 : Fin 3 → TripleShare (ZMod 5) :=
  ![⟨1, 3, 4⟩, ⟨2, 1, 2⟩, ⟨4, 0, 2⟩]

/-- Explicit 3-party input shares over `ZMod 5`:
`x = (2, 1, 1)` (sum `4`) and `y = (0, 2, 1)` (sum `3`), with product `4 * 3 = 2` in `ZMod 5`. -/
def sampleInputs3 : Fin 3 → ZMod 5 × ZMod 5 :=
  ![(2, 0), (1, 2), (1, 1)]

example : (∑ i : Fin 3, (sampleTriple3 i).c) =
    (∑ i : Fin 3, (sampleTriple3 i).a) * (∑ i : Fin 3, (sampleTriple3 i).b) := by
  decide

example : sampleTriple3 ∈
    (ProbComp.eval (beaverTripleFunctionality 5 3 (fun _ => ()))).support := by
  rw [mem_support_beaverTripleFunctionality_iff]
  decide

/-- Proper-coalition marginal uniformity of `beaverTripleFunctionality 5 3` on `I = {0, 1}`. -/
example :
    (ProbComp.eval (beaverTripleFunctionality 5 3 (fun _ => ()))).map
      ({0, 1} : Finset (Fin 3)).restrict =
    PMF.uniformOfFintype ((i : ({0, 1} : Finset (Fin 3))) → TripleShare (ZMod 5)) :=
  eval_restrict_beaverTripleFunctionality {0, 1} (by decide) (fun _ => ())

/-- Edge case `m = 1`, `I = ∅` for `eval_restrict_beaverTripleFunctionality`. -/
example :
    (ProbComp.eval (beaverTripleFunctionality 5 1 (fun _ => ()))).map
      (∅ : Finset (Fin 1)).restrict =
    PMF.uniformOfFintype ((i : (∅ : Finset (Fin 1))) → TripleShare (ZMod 5)) :=
  eval_restrict_beaverTripleFunctionality ∅ (by decide) (fun _ => ())

/-- Concrete Beaver output shares reconstruct `(2 + 1 + 1) * (0 + 2 + 1) = 4 * 3 = 2` in
`ZMod 5`. -/
example :
    let op := ∑ j : Fin 3, localMaskedOpening (sampleInputs3 j) (sampleTriple3 j)
    (∑ i : Fin 3, beaverMulShare i op (sampleTriple3 i)) = (2 : ZMod 5) := by
  decide

/-- End-to-end execution of `beaverMulProtocol 5 3` on `sampleInputs3`: a supported execution
exists and its output shares sum to `2 : ZMod 5` by `sum_output_beaverMulProtocol`. -/
example :
    ∃ res ∈ ((beaverMulProtocol 5 3).evalWith (beaverTripleWorld 5 3) sampleInputs3).support,
      (∑ i : Fin 3, res.2 i) = (2 : ZMod 5) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((beaverMulProtocol 5 3).evalWith (beaverTripleWorld 5 3) sampleInputs3)
  refine ⟨res, hres, ?_⟩
  rw [sum_output_beaverMulProtocol sampleInputs3 hres]
  decide

/-- Concrete 2-of-3 coalition `{0, 1}` in `beaverMulProtocol 5 3` has identical ideal and real
joint view-and-output distributions on `sampleInputs3`. -/
example :
    let I : Finset (Fin 3) := {0, 1}
    ProbComp.eval (idealJoint (sharedMulFunctionality 3) I
      (beaverMulSim 5 3 I) sampleInputs3) =
    (beaverMulProtocol 5 3).realJoint (beaverTripleWorld 5 3) I sampleInputs3 :=
  perfectSemiHonestPrivateProper_beaverMul 5 3 {0, 1} (by decide) sampleInputs3

/-- Edge case `m = 1`, `I = ∅` for `perfectSemiHonestPrivateProper_beaverMul`. -/
example :
    let I : Finset (Fin 1) := ∅
    let xy : Fin 1 → ZMod 5 × ZMod 5 := ![(3, 4)]
    ProbComp.eval (idealJoint (sharedMulFunctionality 1) I
      (beaverMulSim 5 1 I) xy) =
    (beaverMulProtocol 5 1).realJoint (beaverTripleWorld 5 1) I xy :=
  perfectSemiHonestPrivateProper_beaverMul 5 1 ∅ (by decide) ![(3, 4)]

/-! ### 2. Concrete tampered-opening attack illustration over `ZMod 5` -/

/-- Valid 2-party Beaver triple over `ZMod 5`: `a = (2, 4)` (sum `1`), `b = (3, 3)` (sum `1`),
`c = (4, 2)` (sum `1 = 1 * 1`), on which `tamperedOpeningExtract` recovers every secret `x`. -/
def sampleTriple2 : Fin 2 → TripleShare (ZMod 5) :=
  ![⟨2, 3, 4⟩, ⟨4, 3, 2⟩]

example : ∀ x : ZMod 5,
    let op₀ := localMaskedOpening (x, 0) (sampleTriple2 0)
    let z'₀ := beaverMulShare (m := 2) 0 (op₀ + tamperedOpening (sampleTriple2 1)) (sampleTriple2 0)
    tamperedOpeningExtract (sampleTriple2 1) op₀ z'₀ = x := by
  decide

example (x : ZMod 5) :
    ProbComp.eval (tamperedOpeningReal 5 x) = PMF.pure x :=
  eval_tamperedOpeningReal 5 x

example :
    (1 : ℝ≥0) ≤
      Game.advantage (tamperedOpeningTestOne 5 (tamperedOpeningReal 5 0))
        (tamperedOpeningTestOne 5 (pure (0 : ZMod 5))) +
      Game.advantage (tamperedOpeningTestOne 5 (tamperedOpeningReal 5 1))
        (tamperedOpeningTestOne 5 (pure (0 : ZMod 5))) :=
  one_le_add_advantage_tamperedOpening (by decide) (pure 0)

/-- Against the constant-`0` blind guess `pure 0`, the tampered-opening hidden-bit game over
`ZMod 5` achieves distinguishing advantage at least `1 / 2`. -/
example :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (tamperedOpeningRealBitGame 5)
        (tamperedOpeningIdealBitGame 5 (pure (0 : ZMod 5))) :=
  le_advantage_tamperedOpeningBitGame (by decide) (pure 0)

end CslibFrontierTests.Crypto.Beaver

end BeaverSection

/-! ## Broadcast -/

section BroadcastSection

namespace CslibFrontierTests.Crypto.Broadcast

open Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC

/-- Concrete 3-party pair list has length `3 * 3 = 9`. -/
example : (allPairs 3).length = 9 := by
  decide

/-- Concrete 3-party state vector over `ZMod 7`. -/
def sampleState : Fin 3 → ZMod 7 :=
  ![2, 5, 4]

/-- Concrete broadcast step combinator in `noOracleSpec` where each party `s` broadcasts
`2 * st s` and each party `i` outputs `st i + ∑ s, msgs s`. -/
def weightedSumSteps :
    Steps (fun _ : Fin 3 => ZMod 7) (fun _ : Fin 3 => ZMod 7)
      (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)) :=
  broadcastSteps 3 (fun _ x => 2 * x) (fun _ x msgs => x + ∑ s : Fin 3, msgs s)

/-- Evaluating `weightedSumSteps` in `noOracleWorld` deterministically delivers
`fun s => 2 * sampleState s`. -/
example :
    weightedSumSteps.evalWith noOracleWorld sampleState =
      PMF.pure (fun i =>
        receivedScheduleOfInbox i (fun s => 2 * sampleState s) (allPairs 3)) :=
  evalWith_broadcastSteps 3 (fun _ x => 2 * x) (fun _ x msgs => x + ∑ s : Fin 3, msgs s)
    noOracleWorld sampleState

/-- Party `0`'s output on the broadcast values `fun s => 2 * sampleState s` equals
`2 + (4 + 3 + 1) = 3` in `ZMod 7`. -/
example :
    weightedSumSteps.outputAt 0 (sampleState 0)
      (receivedScheduleOfInbox (spec := noOracleSpec) 0 (fun s => 2 * sampleState s)
        (allPairs 3)) =
      (3 : ZMod 7) := by
  unfold weightedSumSteps
  rw [outputAt_broadcastSteps]
  decide

/-- Concrete pairwise step combinator where sender `s` sends `(rcv.val + 1) * st s` to receiver
`rcv` and each party `i` sums its received inbox. -/
def pairwiseWeightedSteps :
    Steps (fun _ : Fin 3 => ZMod 7) (fun _ : Fin 3 => ZMod 7)
      (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)) :=
  allToAllStepsWith 3 (fun _ x rcv => (rcv.val + 1 : ZMod 7) * x)
    (fun _ _ inbox => ∑ s : Fin 3, inbox s)

/-- Evaluating `pairwiseWeightedSteps` in `noOracleWorld` deterministically delivers each party's
receiver-dependent inbox. -/
example :
    pairwiseWeightedSteps.evalWith noOracleWorld sampleState =
      PMF.pure (fun i =>
        receivedScheduleOfInbox i (fun s => (i.val + 1 : ZMod 7) * sampleState s)
          (allPairs 3)) :=
  evalWith_allToAllStepsWith 3 (fun _ x rcv => (rcv.val + 1 : ZMod 7) * x)
    (fun _ _ inbox => ∑ s : Fin 3, inbox s) noOracleWorld sampleState

/-- Party `1`'s output (`rcv.val + 1 = 2`) sums `2 * 2 + 2 * 5 + 2 * 4 = 1 : ZMod 7`. -/
example :
    pairwiseWeightedSteps.outputAt 1 (sampleState 1)
      (receivedScheduleOfInbox (spec := noOracleSpec) 1
        (fun s => ((1 : Fin 3).val + 1 : ZMod 7) * sampleState s) (allPairs 3)) =
      (1 : ZMod 7) := by
  unfold pairwiseWeightedSteps
  rw [outputAt_allToAllStepsWith]
  decide

end CslibFrontierTests.Crypto.Broadcast

end BroadcastSection

/-! ## ConcreteMpcCombinerDaBitSquaring -/

section ConcreteMpcCombinerDaBitSquaringSection

namespace CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BeaverSquaring
open scoped ENNReal NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. OT combiner `< 1 / 2` simulator impossibility and `AtMostOneFaulty` boundary -/

/-- `AtMostOneFaulty` tolerates a single `.bothLeaky` fault on `Fin 3`, whereas two `.senderLeaky`
faults violate it. -/
example :
    AtMostOneFaulty (fun j : Fin 3 => if j = 0 then .bothLeaky else .ideal) ∧
    ¬ AtMostOneFaulty (fun j : Fin 3 => if j = 2 then .ideal else .senderLeaky) := by
  refine ⟨fun i j hij => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have h01 := h 0 1 (by decide)
    simp at h01

/-- Concrete `< 1 / 2` simulator impossibility (`ε = 1 / 3`) and `< 1` real-vs-real attack
(`ε = 1 / 2`) for `rcOfSCProtocol`, `senderBatchOTCombiner`, and `scOfRCProtocol`. -/
example :
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) I x)
        (fun _ (_ : Unit) D => D ≍ rcOfSCChoiceDistinguisher)
        (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => false))
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => true))
      (fun _ (_ : Unit) D => D = rcOfSCChoiceDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) I x)
        (fun _ (_ : Unit) D => D ≍ senderBatchUnchosenDistinguisher)
        (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ _ => 0))
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ bit => if bit then 1 else 0))
      (fun _ (_ : Unit) D => D = scOfRCUnchosenDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_indistinguishableWithin_rcOfSCProtocol
      (fun _ _ (_ : Unit) D => D ≍ rcOfSCChoiceDistinguisher)
      (fun _ _ => (1 / 3 : ℝ≥0)) (n₀ := 0) (r₀ := ()) HEq.rfl (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 0 () rcOfSCChoiceDistinguisher rfl (by
      rw [advantage_rcOfSCReal_extractChoice_eq_one]
      norm_num)
  · exact not_indistinguishableWithin_senderBatchOTCombiner (fun _ => .senderLeaky) rfl rfl
      (fun _ _ (_ : Unit) D => D ≍ senderBatchUnchosenDistinguisher)
      (fun _ _ => (1 / 3 : ℝ≥0)) (n₀ := 0) (r₀ := ()) HEq.rfl (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 0 () scOfRCUnchosenDistinguisher rfl (by
      rw [advantage_scOfRCReal_extractUnchosen_eq_one]
      norm_num)

/-! ### 2. `daBit`/`edaBit`: distinct-input `B2A` privacy, `< 1` regime, and wrap boundary -/

/-- External `module` usability check for `inputIndistinguishableWithin_b2aProtocol`: two distinct
3-party input tuples `x₀ ≠ x₁` over `ZMod 7` with identical `{0}`-input and equal sum achieve
`0`-error input indistinguishability without `[NeZero 3]`. -/
example :
    let x₀ : Fin 3 → ZMod 2 := fun i => if i = 1 then 1 else 0
    let x₁ : Fin 3 → ZMod 2 := fun i => if i = 2 then 1 else 0
    x₀ ≠ x₁ ∧
    Game.IndistinguishableWithin
      (jointRealGame (b2aProtocol 7 3) (daBitWorld 7 3) {0} x₀)
      (jointRealGame (b2aProtocol 7 3) (daBitWorld 7 3) {0} x₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro x₀ x₁
  refine ⟨fun h => by have := congrFun h 1; simp [x₀, x₁] at this,
    inputIndistinguishableWithin_b2aProtocol 7 3 {0} (by decide) _ (by ext i; fin_cases i; rfl)
      (by decide)⟩

/-- Tight `< 1` regime (`ZMod 17`: `1 / 8 < 1 / 4 < 1`, refuting `ε = 1 / 16`) and unreduced
`q = 0` (`ZMod 0 = ℤ`) boundary at `x = 2 ^ 1 = 2` (`(2 : ℝ≥0)⁻¹ ^ 2 = 1 / 4 < 1`) via
`indistinguishableWithin_edaBitMask_inv_pow` without `[NeZero 0]`. -/
example :
    ((1 : ℝ≥0) / (2 : ℝ≥0) ^ (1 + 2) < (2 : ℝ≥0)⁻¹ ^ 2) ∧
    ((2 : ℝ≥0)⁻¹ ^ 2 < 1) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 17 (1 + 2) 1)
      (edaBitMaskZeroGame 17 (1 + 2))
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 17 (1 + 2))
      (fun _ _ => (1 / 16 : ℝ≥0))) ∧
    Game.IndistinguishableWithin (edaBitMaskRealGame 0 (1 + 2) 2)
      (edaBitMaskZeroGame 0 (1 + 2)) (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 2) := by
  refine ⟨by norm_num, by norm_num, Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    indistinguishableWithin_edaBitMask_inv_pow (q := 0) (k := 1) (s := 2) (x := 2) (by decide) _⟩
  rw [advantage_floodRange_tight (q := 17) (len := 1 + 2) (x := 1) (by decide) (by decide)]
  norm_num

/-- Sharpness of `x ≤ 2 ^ k`, no-slack `2 ^ len ≤ x` breakdown, and the `x + 2 ^ len ≤ q` wrap
boundary:
- Over `ZMod 7` (`k = 1`, `s = 1`, `len = 2`), `x = 2 ^ 1 + 1 = 3` (`3 + 4 ≤ 7`) achieves exact
  advantage `3 / 4 < 1`, refuting `(2 : ℝ≥0)⁻¹ ^ 1 = 1 / 2`.
- Over `ZMod 5` at `len = 1`, `x = 2` hits the no-slack `2 ^ len ≤ x` threshold (`2 + 2 ≤ 5`) with
  exact advantage `1` (`advantage_floodRange_noSlack`), refuting `ε = 1 / 2 < 1`.
- Over `ZMod 5` at `len = 2`, `x = 1` (`1 + 4 ≤ 5`) achieves exact `1 / 4 < 1` (refuting `1 / 5`),
  whereas `x = 2` (`2 + 4 > 5`) wraps `(2 : ZMod 5) + 3 = 0 < 4`, so `floodRangeDistinguisher 5 2`
  accepts on `r = fun _ => true`. -/
example :
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 7 (1 + 1) 3)
      (edaBitMaskZeroGame 7 (1 + 1))
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 7 (1 + 1))
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 1)) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 1 2) (edaBitMaskZeroGame 5 1)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 1) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 2 1) (edaBitMaskZeroGame 5 2)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 2) (fun _ _ => (1 / 5 : ℝ≥0))) ∧
    floodRangeDistinguisher 5 2
      ((2 : ZMod 5) + bitsToZMod 5 (BitString.equivFin 2 |>.symm ⟨3, by decide⟩)) = pure true := by
  refine ⟨Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_, ?_⟩
  · rw [advantage_floodRange_tight (q := 7) (len := 1 + 1) (x := 3) (by decide) (by decide)]
    norm_num
  · rw [advantage_floodRange_noSlack (q := 5) (len := 1) (x := 2) (by decide) (by decide)]
    norm_num
  · rw [advantage_floodRange_tight (q := 5) (len := 2) (x := 1) (by decide) (by decide)]
    norm_num
  · exact congrArg pure (by decide)

/-! ### 3. Beaver squaring `< 1` regime, `q = 2` degeneracy, and root-leak `< 1` attack -/

/-- Same-game `2 / 7 < 1` soundness and `< 2 / 7` sharpness on `squareSacrificeCheatGame 7 1 1`,
first non-trivial `< 1` prime `2 / 3 < 1` at `q = 3`, and the `q = 2` root-collision boundary:
over `ZMod 2`, `-1 = 1`, so `squareSacrificeCheatGame 2 1 1 () 0` succeeds with exact probability
`1 / 2 ≠ (2 : ℝ≥0) / 2`. -/
example :
    ((2 : ℝ≥0) / 3 < 1) ∧
    ((2 : ℝ≥0) / 7 < 1) ∧
    Game.SuccWithin (squareSacrificeCheatGame 7 1 1) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 2 / 7) ∧
    (¬ Game.SuccWithin (squareSacrificeCheatGame 7 1 1)
      (fun _ (_ : Unit) A => A = ()) (fun _ _ => (1 / 7 : ℝ≥0))) ∧
    Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) = (1 / 2 : ℝ≥0) ∧
    Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) ≠ (2 / 2 : ℝ≥0) := by
  have h2 : Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) = (1 / 2 : ℝ≥0) := by
    rw [Game.succProbability, squareSacrificeCheatGame, squareSacrificePairGame, ProbComp.eval_bind,
      PMF.bind_apply, tsum_fintype]
    have hsum : (∑ t : ZMod 2, (ProbComp.eval (ProbComp.uniform (ZMod 2))) t *
        (ProbComp.eval (pure (decide (t * t * 1 = 1)))) true) = (2 : ℝ≥0∞)⁻¹ := by
      have h01 : (∑ t : ZMod 2, (ProbComp.eval (ProbComp.uniform (ZMod 2))) t *
          (ProbComp.eval (pure (decide (t * t * 1 = 1)))) true) =
          (ProbComp.eval (ProbComp.uniform (ZMod 2))) 0 *
            (ProbComp.eval (pure (decide ((0 : ZMod 2) * 0 * 1 = 1)))) true +
          (ProbComp.eval (ProbComp.uniform (ZMod 2))) 1 *
            (ProbComp.eval (pure (decide ((1 : ZMod 2) * 1 * 1 = 1)))) true :=
        Fin.sum_univ_two _
      rw [h01]
      simp [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.uniformOfFintype_apply,
        PMF.pure_apply, ZMod.card]
    rw [hsum]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  refine ⟨by norm_num, by norm_num, succWithin_squareSacrificeCheatGame (q := 7) (by decide) 1 _,
    Game.SuccWithin.not_of_lt 0 () () rfl ?_, h2, ?_⟩
  · rw [succProbability_squareSacrificeCheatGame_one (q := 7) (by decide)]
    norm_num
  · rw [h2]
    norm_num

/-- Concrete `< 1` root-leakage refutation over `ZMod 7` (`ε = 1 / 4 < 1 / 2 < 1`), contrasting
with `0`-error joint `(r², bit)` uniformity. -/
example :
    ((1 / 2 : ℝ≥0) < 1) ∧
    (¬ Game.IndistinguishableWithin (randBitRootLeakRealGame 7) (randBitRootLeakIdealGame 7)
      (fun _ (_ : Unit) D => D = randBitRootLeakDistinguisher 7) (fun _ _ => (1 / 4 : ℝ≥0))) := by
  refine ⟨by norm_num, Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_⟩
  rw [advantage_randBitRootLeakDistinguisher (q := 7)]
  norm_num

end CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring

end ConcreteMpcCombinerDaBitSquaringSection

/-! ## ConcreteMpcMalicious -/

section ConcreteMpcMaliciousSection

namespace Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open CslibFrontierTests.Crypto.MaliciousMPC
open scoped ENNReal NNReal

/-! ### 1. Positive delivery, fairness, and blame regression on existing fixtures -/

/-- `idealXorRealModel` lifts through `StatisticallyMaliciousSecure.indistinguishableWithin`,
`ComputationallyMaliciousSecure.of_indistinguishableWithin`, and
`StatisticallyMaliciousSecure.abort_succWithin` with `0` concrete error across every `Within`,
and `noisyConstModel` lifts with nonzero `ε = 1 / 4`. -/
private theorem positive_idealXorRealModel_delivery_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 2) (A : ∀ _lam, idealXorRealModel.Adv C) (t : Fin 2 → Bool)
    {Resource : Type*}
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C (idealXorRealModel.AdvOut (A lam)) →
        Game) → Prop)
    (WithinA : ℕ → Resource → (∀ _lam, idealXorRealModel.Adv C) → Prop) :
    (∃ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) C
        ((i : C) → Bool),
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => idealXorRealModel) C A t)
        (maliciousIdealGame .delivery xorFunc C (fun _ => (i : C) → Bool) S t)
        WithinD (fun _ _ => 0)) ∧
      ComputationallyMaliciousSecure .delivery 2 (fun _ => idealXorRealModel) xorFunc
        (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) ∧
      Game.SuccWithin (maliciousAbortGame (fun _ => idealXorRealModel) C t)
        WithinA (fun _ _ => 0) := by
  have hstat : ∀ _lam : ℕ, StatisticallyMaliciousSecure .delivery 2 0 idealXorRealModel xorFunc :=
    fun _ => perfectMaliciousSecure_idealXorRealModel.statisticallySecure
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC A
  refine ⟨⟨S, hS t WithinD⟩, ?_, StatisticallyMaliciousSecure.abort_succWithin hstat hC t WithinA⟩
  refine ComputationallyMaliciousSecure.of_indistinguishableWithin
    (fun _ _ _ (_ : Unit) _ => True) (fun _ _ _ _ => 0) (fun _ => True)
    (fun C' hC' A' _ => ?_) (fun _ _ _ _ _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ _ _ _ _ => negligible_zero)
  obtain ⟨S', hS'⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC' A'
  exact ⟨S', trivial, fun t' => hS' t' (fun _ (_ : Unit) _ => True)⟩

/-- `noisyConstModel` lifts through `StatisticallyMaliciousSecure.indistinguishableWithin` and
`StatisticallyMaliciousSecure.abort_succWithin` with nonzero error `1 / 4`. -/
private theorem positive_noisyConstModel_delivery_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 1) (A : ∀ _lam, noisyConstModel.Adv C) (t : Fin 2 → PUnit)
    {Resource : Type*}
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C (noisyConstModel.AdvOut (A lam)) →
        Game) → Prop)
    (WithinA : ℕ → Resource → (∀ _lam, noisyConstModel.Adv C) → Prop) :
    (∃ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => PUnit) (fun _ => Bool) C PUnit,
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => noisyConstModel) C A t)
        (maliciousIdealGame .delivery constFalseFunc C (fun _ => PUnit) S t)
        WithinD (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      Game.SuccWithin (maliciousAbortGame (fun _ => noisyConstModel) C t)
        WithinA (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hstat : ∀ _lam : ℕ,
      StatisticallyMaliciousSecure .delivery 1 ((1 / 4 : ℝ≥0) : ℝ≥0∞)
        noisyConstModel constFalseFunc :=
    fun _ => (show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 / 4 by norm_num) ▸
      statisticallyMaliciousSecure_noisyConstModel
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC A
  exact ⟨⟨S, hS t WithinD⟩, StatisticallyMaliciousSecure.abort_succWithin hstat hC t WithinA⟩

/-- `detectableFairXorModel` lifts via `StatisticallyDetectableFairSecure.falseBlame_succWithin`,
`StatisticallyMaliciousSecure.unfair_succWithin` (`.toFairSecure.statisticallySecure`), and
`StatisticallyMaliciousSecure.indistinguishableWithin` with `0` error. -/
private theorem positive_detectableFairXorModel_blame_and_fair_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 1) (A : ∀ _lam, detectableFairXorModel.toRealModel.Adv C) (t : Fin 2 → Bool)
    {Resource : Type*}
    (WithinB : ℕ → Resource → (∀ _lam, detectableFairXorModel.Adv C) → Prop)
    (WithinU : ℕ → Resource → (∀ _lam, detectableFairXorModel.toRealModel.Adv C) → Prop)
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C
        (detectableFairXorModel.toRealModel.AdvOut (A lam)) → Game) →
      Prop) :
    Game.SuccWithin (detectableFalseBlameGame (fun _ => detectableFairXorModel) C t)
        WithinB (fun _ _ => 0) ∧
      Game.SuccWithin (maliciousUnfairGame (fun _ => detectableFairXorModel.toRealModel) C t)
        WithinU (fun _ _ => 0) ∧
      ∃ S : ∀ _lam, IdealSimulator .fair (Fin 2) (fun _ => Bool) (fun _ => Bool) C
          (detectableFairXorModel.toRealModel.AdvOut (A _lam)),
        Game.IndistinguishableWithin
          (maliciousRealGame (fun _ => detectableFairXorModel.toRealModel) C A t)
          (maliciousIdealGame .fair xorFunc C
            (fun lam => detectableFairXorModel.toRealModel.AdvOut (A lam)) S t)
          WithinD (fun _ _ => 0) := by
  have hdet : ∀ _lam : ℕ, StatisticallyDetectableFairSecure 1 ((0 : ℝ≥0) : ℝ≥0∞)
      detectableFairXorModel xorFunc :=
    fun _ => by
      simpa only [ENNReal.coe_zero] using
        perfectDetectableFairSecure_detectableFairXorModel.statisticallySecure
  have hfair : ∀ _lam : ℕ, StatisticallyMaliciousSecure .fair 1 0
      detectableFairXorModel.toRealModel xorFunc :=
    fun _ => perfectDetectableFairSecure_detectableFairXorModel.toFairSecure.statisticallySecure
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hfair hC A
  exact ⟨StatisticallyDetectableFairSecure.falseBlame_succWithin hdet hC t WithinB,
    StatisticallyMaliciousSecure.unfair_succWithin hfair hC t WithinU,
    ⟨S, hS t WithinD⟩⟩

/-! ### 2. Test-local toy models and abstract execution-rejection witnesses -/

/-- Two-party model over `Bool` wires where corrupted party `0` supplies a wire-flip flag applied
to honest party `1`'s deterministic output relative to `OptFunctionality.ofDeterministic f`. -/
private noncomputable def unauthenticatedMacRealModel
    (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) :
    RealModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  AdvOut _ := Bool
  exec {C} flip t :=
    ((OptFunctionality.ofDeterministic f) (fun i => some (t i))).map fun y =>
      ⟨fun i _ => if (0 : Fin 2) ∈ C then some (xor (y i) flip) else some (y i), flip⟩

/-- Active wire-flipping adversary `flip = true` for `unauthenticatedMacRealModel`. -/
private def wireFlipAdversary (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) :
    ∀ (_lam : ℕ), (unauthenticatedMacRealModel f).Adv {0} :=
  fun _ => true

/-- Distinguisher checking whether honest party `1` received `some (!expected)` instead of
`some expected`. -/
private noncomputable def wrongBoolOutputDistinguisher (expected : Bool) :
    ∀ (_lam : ℕ), ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game :=
  fun _ o => PMF.pure (decide (o.honestOut 1 (by decide) = some (!expected)))

/-- In this constant-output two-party toy model with coalition `{0}`, `wireFlipAdversary` flips
party `1`'s output with advantage `1`, refuting any `< 1` bound over `{Within}` admitting
`wrongBoolOutputDistinguisher`. -/
private theorem not_unauthenticatedMac_indistinguishableWithin_lt
    (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) (g : OutputGuarantee)
    (y : ∀ _i : Fin 2, Bool) (hf : ∀ a, f a = y)
    (S : ∀ _lam, IdealSimulator g (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _lam, ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r (wrongBoolOutputDistinguisher (y 1))) (hε : ε lam r < 1) :
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
          (fun _ => false))
        (maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
          (fun _ => false))
        Within ε := by
  intro hsec
  have hreal : maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0}
      (wireFlipAdversary f) (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam =
      PMF.pure true := by
    simp [maliciousRealGame, unauthenticatedMacRealModel, wireFlipAdversary,
      wrongBoolOutputDistinguisher, OptFunctionality.ofDeterministic, hf, PMF.map, PMF.pure_bind]
  have hideal : maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
      (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam = PMF.pure false := by
    have hnone : ∀ o ∈ (idealExec g (OptFunctionality.ofDeterministic f) {0} (S lam)
        (fun _ => false)).support,
        wrongBoolOutputDistinguisher (y 1) lam o = PMF.pure false := by
      intro o ho
      have ho' : ∃ Sa : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool,
          o ∈ (idealWithAbort (OptFunctionality.ofDeterministic f) {0} Sa
            (fun _ => false)).support := by
        cases g with
        | delivery =>
          rw [idealExec, ← idealWithAbort_delivery_toAbortSimulator] at ho
          exact ⟨_, ho⟩
        | fair =>
          rw [idealExec, ← idealWithAbort_toAbortSimulator] at ho
          exact ⟨_, ho⟩
        | withAbort => exact ⟨_, ho⟩
      obtain ⟨_, ho''⟩ := ho'
      obtain ⟨t'C, ht'C⟩ := exists_effectiveInput_of_mem_support_idealWithAbort_deterministic ho''
      have hne : o.honestOut 1 (by decide) ≠ some (!(y 1)) := fun h => by
        have hfalse := (ht'C 1 (by decide) (!(y 1)) h).trans (congrFun (hf _) 1)
        cases hy1 : y 1 <;> simp [hy1] at hfalse
      simp [wrongBoolOutputDistinguisher, hne]
    exact (PMF.bind_congr_on_support _ _ _ hnone).trans (PMF.bind_const _ _)
  have hadv : Game.advantage
      (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam)
      (maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam) = 1 := by
    rw [hreal, hideal]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Three-party toy model where coalition `{0}` selectively cheats: `cheat = true` gives partial
delivery (party `1` receives `some false`, party `2` aborts with `none`) when `0 ∈ C`, while
`cheat = false` delivers `some false` to both honest parties. -/
private noncomputable def selectiveAbortRealModel :
    RealModel (Fin 3) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  AdvOut _ := PUnit
  exec {C} cheat _ :=
    PMF.pure
      ⟨fun i _ => if cheat ∧ (0 : Fin 3) ∈ C ∧ i = 2 then none else some false, PUnit.unit⟩

/-- Selective-abort witness `cheat = true` for `selectiveAbortRealModel`. -/
private def unfairCheatAdversary : ∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0} :=
  fun _ => true

private theorem not_selectiveAbort_abort_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r unfairCheatAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) unfairCheatAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).Delivered := by
      intro hd
      have h2 := hd 2 (by decide)
      simp at h2
    simp [maliciousAbortGame, selectiveAbortRealModel, unfairCheatAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

private theorem not_selectiveAbort_unfair_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r unfairCheatAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) unfairCheatAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).IsFair := by
      rintro (hd | ha)
      · have h2 := hd 2 (by decide); simp at h2
      · have h1' := ha 1 (by decide); simp at h1'
    simp [maliciousUnfairGame, selectiveAbortRealModel, unfairCheatAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Detectable-abort toy model whose adversary sets `blame := some target` directly. -/
private noncomputable def falseBlameRealModel :
    DetectableFairModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Fin 2
  AdvOut _ := PUnit
  exec target _ := PMF.pure ⟨⟨fun _ _ => none, PUnit.unit⟩, some target⟩

private def falseBlameAdversary : ∀ (_lam : ℕ), falseBlameRealModel.Adv {0} :=
  fun _ => (1 : Fin 2)

private theorem not_falseBlame_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), falseBlameRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r falseBlameAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0}
      (fun _ => false) falseBlameAdversary lam) = 1 := by
    have heq : detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false)
        falseBlameAdversary lam = PMF.pure true := by
      rw [detectableFalseBlameGame]
      simp only [falseBlameRealModel, falseBlameAdversary, PMF.map, PMF.pure_bind]
      exact congrArg PMF.pure (decide_eq_true ⟨(1 : Fin 2), rfl, by decide⟩)
    simp [heq, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

private def constFalseDetFun : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool :=
  fun _ _ => false

/-- Concrete regression combining positive lifts on `idealXorRealModel`, `noisyConstModel`, and
`detectableFairXorModel` with abstract rejection witnesses on the test-local toy models. -/
example (t : Fin 2 → Bool)
    (Adet : ∀ _lam : ℕ, detectableFairXorModel.toRealModel.Adv {0})
    (S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool) :
    (∃ Sid : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0}
        ((i : ({0} : Finset (Fin 2))) → Bool),
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => idealXorRealModel) {0}
        (fun _ _ => (fun _ => none)) t)
        (maliciousIdealGame .delivery xorFunc {0}
          (fun _ => (i : ({0} : Finset (Fin 2))) → Bool) Sid t)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    Game.SuccWithin (maliciousAbortGame (fun _ => noisyConstModel) {0} (fun _ => PUnit.unit))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    Game.SuccWithin (detectableFalseBlameGame (fun _ => detectableFairXorModel) {0} t)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel constFalseDetFun) {0}
          (wireFlipAdversary constFalseDetFun) (fun _ => false))
        (maliciousIdealGame .delivery (OptFunctionality.ofDeterministic constFalseDetFun) {0}
          (fun _ => Bool) S (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpos1 := positive_idealXorRealModel_delivery_concrete (C := {0}) (by decide)
    (fun _ _ => (fun _ => none)) t (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
  have hposNoisy := positive_noisyConstModel_delivery_concrete (C := {0}) (by decide)
    (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ (_ : Unit) _ => True)
    (fun _ (_ : Unit) _ => True)
  have hpos2 :=
    positive_detectableFairXorModel_blame_and_fair_concrete (C := {0}) (by decide) Adet t
      (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
  exact ⟨hpos1.1, hposNoisy.2, hpos2.1,
    not_unauthenticatedMac_indistinguishableWithin_lt constFalseDetFun .delivery
      (fun _ => false) (fun _ => rfl) S (fun (_ : ℕ) (_ : Unit) _ => True) 0 () trivial
      (by norm_num),
    not_selectiveAbort_abort_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
    not_selectiveAbort_unfair_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
    not_falseBlame_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests

end ConcreteMpcMaliciousSection

/-! ## ConcreteMpcYaoPlainComposition -/

section ConcreteMpcYaoPlainCompositionSection

namespace Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests

open Cslib.Crypto
open Cslib.Crypto.Garbling
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Yao
open Cslib.Probability
open scoped NNReal

/-- 2-input `AND` projective garbling scheme encoding wire bits identically as `[b]` (leaks input
tokens while satisfying `G.Correct` and `G.encode = projectiveEncode`). -/
private def leakyAndGarbling : Garbling.Scheme Unit where
  inLen _ := 2
  outLen _ := 1
  size _ := 1
  ev _ x := [x.getD 0 false && x.getD 1 false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [false, true, false, true], []⟩
  encode := projectiveEncode
  evalGarbled _ X := X
  decode _ Y := some [Y.getD 0 false && Y.getD 1 false]

private theorem leakyAndGarbling_correct : leakyAndGarbling.Correct := by
  intro k _ _ x hx g hg
  rw [Scheme.mem_support_eval_garble_iff] at hg
  rcases hg with ⟨coins, hlen, rfl⟩
  have hx2 : x.length = 2 := hx
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx2
  cases a <;> cases b <;>
    exact by
      simp only [leakyAndGarbling]
      decide

/-- Two-round plain-model `noOracleSpec` OT schedule sending the receiver's choice bit `q 1 0` in
the clear to the sender (`transparentChoiceOTProtocol`). -/
private def transparentOTSchedule : Schedule 2 noOracleSpec :=
  [.message 1 0 (Fin 1 → Bool), .message 0 1 (Fin 1 → List Bool)]

/-- Plain-model transparent OT protocol leaking receiver choice bits to party `0`. -/
private noncomputable def transparentChoiceOTProtocol :
    Protocol 2 noOracleSpec transparentOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (choice, _) => choice)
    (.message (fun ((offer, _), recv) j => offer j (recv rfl j))
      (.done fun (i : Fin 2) => match i with | 0 => fun _ => () | 1 => fun (_, recv) => recv rfl))

/-- Plain-model faithful OT schedule (sender sends offer table to receiver). -/
private def faithfulOTSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 1 → Bool → List Bool)]

/-- Plain-model faithful OT protocol where sender sends the offer pair `q 0` to receiver
and receiver selects locally (`faithfulOneBitOTProtocol`), hiding `q 1` from party `0`. -/
private noncomputable def faithfulOneBitOTProtocol :
    Protocol 2 noOracleSpec faithfulOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (offer, _) => offer)
    (.done fun i => match i with
      | 0 => fun _ => ()
      | 1 => fun ((choice, _), recv) j => recv rfl j (choice j))

private abbrev andParams : Params leakyAndGarbling :=
  ⟨(), 1, by decide⟩

private def andInput (x₀ x₁ : Bool) : (i : Fin 2) → Input andParams i :=
  Fin.cases (fun _ => x₀) (fun _ _ => x₁)

private def otLeakChoiceDistinguisher :
    ∀ (_n : ℕ), ((i : ({0} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => transparentOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view0 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => transparentOTSchedule) (schedule andParams)) 0 :=
      v ⟨0, by decide⟩
    let ⟨_, otChoice, _⟩ := view0.received
    pure (otChoice rfl 0)

private theorem protocol_leakyAnd_sampleCoins (n : ℕ) :
    (protocol leakyAndGarbling n andParams).sampleCoins =
      fun i => pure (Fin.cases (motive := fun i => Coins i) [] (fun _ => ()) i) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change BitString.sampleList (leakyAndGarbling.coins n ()) = pure []
  simp [Scheme.coins, leakyAndGarbling, BitString.sampleList]

/-- Real-vs-real advantage-`1` break when OT leaks the receiver's choice bit
(`transparentChoiceOTProtocol`): distinguishes real executions on `(false, false)` vs
`(false, true)` and refutes `< 1` bounds over arbitrary `{Within}`. -/
private theorem not_transparentOT_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r otLeakChoiceDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true))
        Within ε := by
  have hreal : ∀ b : Bool,
      composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false b)
        otLeakChoiceDistinguisher n =
        PMF.pure b := by
    intro b
    unfold composeOuterRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [transparentChoiceOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [otLeakChoiceDistinguisher, transferQuery, andInput,
      Round.deliverMessage, Fin.cases_zero, Fin.cases_succ]
    erw [ProbComp.eval_pure]
    cases b <;> rfl
  have hadv : Game.advantage
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false)
        otLeakChoiceDistinguisher n)
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true)
        otLeakChoiceDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt n r otLeakChoiceDistinguisher hw
    (lt_of_lt_of_eq hε hadv.symm)

private def garbleTokenLeakDistinguisher :
    ∀ (_n : ℕ), ((i : ({1} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => faithfulOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view1 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => faithfulOTSchedule) (schedule andParams)) 1 :=
      v ⟨1, by decide⟩
    let ⟨msg, _⟩ := view1.received
    pure (((msg rfl).labels.headD []).headD false)

/-- Real-vs-real advantage-`1` break when garbling leaks input wire bits (`leakyAndGarbling`):
distinguishes real executions on `(false, false)` vs `(true, false)` (matching `AND` output
`[false]`) and refutes `< 1` bounds over arbitrary `{Within}`. -/
private theorem not_leakyGarbling_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r garbleTokenLeakDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false))
        Within ε := by
  have hreal : ∀ b : Bool,
      composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput b false)
        garbleTokenLeakDistinguisher n =
        PMF.pure b := by
    intro b
    unfold composeOuterRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [garbleTokenLeakDistinguisher, garblerMessage, leakyAndGarbling, projectiveToken,
      BitString.listRow, andInput, ProbComp.eval_pure, Round.deliverMessage]
    cases b <;> rfl
  have hadv : Game.advantage
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false)
        garbleTokenLeakDistinguisher n)
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false)
        garbleTokenLeakDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt n r garbleTokenLeakDistinguisher hw
    (lt_of_lt_of_eq hε hadv.symm)

/-- Party-`0` simulator for `faithfulOneBitOTProtocol`: party `0` receives no messages in
`faithfulOTSchedule`, so its view is determined solely by its own input. -/
private def faithfulOTGarblerSim (_n : ℕ) (_ : Unit) (J : Finset (Fin 2)) :
    CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) J :=
  fun qI _ => pure fun i =>
    { input := qI i
      coins := ()
      received := match i.val with
        | 0 => ⟨fun h0 => absurd h0 (by decide), ()⟩
        | 1 => ⟨fun _ _ _ => [], ()⟩ }

private theorem faithfulOT_garbler_perfect
    (q : (i : Fin 2) → (batchOTSpec 1 (List Bool)).Query () i)
    (n : ℕ)
    (D : ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
        PartyView ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit) faithfulOTSchedule i) ×
      ((i : Fin 2) → (batchOTSpec 1 (List Bool)).Answer () i) → ProbComp Bool) :
    Game.advantage
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) (fun _ => q) (fun _ => D) n)
      (composeOuterRealGame (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun _ => q) (fun _ => D) n) = 0 := by
  have heq :
      composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) (fun _ => q) (fun _ => D) n =
      composeOuterRealGame (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun _ => q) (fun _ => D) n := by
    unfold composeOuterIdealGame composeOuterRealGame
    erw [ProbComp.eval_bind, eval_idealJoint]
    simp only [batchOTFunctionality, faithfulOTGarblerSim, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [ProbComp.eval_pure]
    repeat erw [PMF.pure_bind]
    refine congrArg (fun p => ProbComp.eval (D p)) ?_
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hi0 : i.val = 0 := by simpa [Composition.subCoalition] using i.property
      ext
      · rfl
      · rcases i with ⟨i, hi⟩
        dsimp only at hi0
        subst hi0
        refine Prod.ext (funext fun h => by simp at h) rfl
    · fin_cases j <;> rfl
  rw [heq, Game.advantage_self]

/-- Non-vacuous positive instantiation of
`composedProtocol_garbler_indistinguishableWithin_of_transfer`: composing `leakyAndGarbling` with
`faithfulOneBitOTProtocol` achieves `0` advantage against a corrupted garbler (`{0}`) for all
`0 < n` and all distinguishers. -/
private theorem yao_faithfulOT_garbler_composed_concrete (x₀ x₁ : Bool) :
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {0})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  ⟨faithfulOTGarblerSim,
   composedProtocol_garbler_indistinguishableWithin_of_transfer rfl leakyAndGarbling_correct
     (fun _ => andParams) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
     faithfulOTGarblerSim (fun _ => andInput x₀ x₁) (fun _ (_ : Unit) _ => True)
     (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ => 0)
     (fun n _ r_coins D_OT _ _ _ =>
       le_of_eq (faithfulOT_garbler_perfect
         (transferQueries n andParams (andInput x₀ x₁) r_coins) n (D_OT n)))
     (fun _ _ _ _ _ _ _ => trivial)⟩

/-- Client test instantiating `composedProtocol_evaluator_indistinguishableWithin_of_transfer` over
adversary-family-indexed `prvSimGame` and lifting the `0 < n`-guarded `IndistinguishableWithin`
garbler bound to asymptotic `Game.Indistinguishable` via `Filter.eventually_gt_atTop 0`. -/
private theorem yao_evaluator_prvSim_and_asymptotic_bridge (x₀ x₁ : Bool) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {1})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (evaluatorSim leakyAndGarbling (SideInfo.circ leakyAndGarbling)
            (fun _ _ _ => pure ⟨[], [], []⟩) n andParams) (faithfulOTGarblerSim n))
        (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => (1 : ℝ≥0) + 1) ∧
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.Indistinguishable
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {0})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput x₀ x₁))
      (fun _ => True) := by
  refine ⟨composedProtocol_evaluator_indistinguishableWithin_of_transfer rfl
    leakyAndGarbling_correct (fun _ => andParams) (SideInfo.circ leakyAndGarbling)
    (fun _ _ _ => pure ⟨[], [], []⟩) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
    faithfulOTGarblerSim (fun _ => andInput x₀ x₁) (fun _ (_ : Unit) _ => True)
    (fun (_ : ℕ) (_ : Unit) (_ : ℕ → PrvSimAdversary Unit Unit) => True)
    (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ r => r) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ _ _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial), ?_⟩
  obtain ⟨S₂, hconc⟩ := yao_faithfulOT_garbler_composed_concrete x₀ x₁
  exact ⟨S₂, hconc.indistinguishable (fun (_ : ℕ → Unit) => True)
    (fun _ _ =>
      ⟨fun _ => (), trivial, (Filter.eventually_gt_atTop 0).mono fun _ hn => ⟨hn, trivial⟩⟩)
    (fun _ _ => negligible_zero)⟩

private theorem yao_transparentOT_and_leakyGarbling_broken (n : ℕ) :
    leakyAndGarbling.Correct ∧
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨leakyAndGarbling_correct,
   not_transparentOT_composed_indistinguishableWithin_lt (fun _ _ _ => True) n () trivial
     (by norm_num),
   not_leakyGarbling_composed_indistinguishableWithin_lt (fun _ _ _ => True) n () trivial
     (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests

end ConcreteMpcYaoPlainCompositionSection

/-! ## ConcreteMpcOtTriple -/

section ConcreteMpcOtTripleSection

namespace CslibFrontierTests.Crypto.ConcreteMpcOtTriple

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.Protocols.MPC.ProductRelation
  Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-- Non-vacuity refutation for `maskedOTPadTest` with deterministic constant pads `(false, false)`:
a distinguisher inspecting the masked unchosen message distinguishes `real` from `pad = pure true`
with advantage `1`, refuting `ε = 1 / 2`. -/
private theorem maskedOT_constPad_refutation :
    ¬ Game.IndistinguishableWithin
      (maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / 2) := by
  intro hsec
  let test : (n : ℕ) → Bool → Bool → ProbComp Bool := fun _ _ u => pure (!u)
  have hle := hsec 0 0 test trivial
  have hideal :
      maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)) test 0 =
      PMF.pure false := by
    simp [maskedOTPadTestIdealGame, test]
  have hreal :
      maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false))
        test 0 =
      PMF.pure true := by
    have hbit :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 1 : Bool) = false :=
      rfl
    have hpair :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 0 : Bool × Bool) =
          (false, false) :=
      rfl
    simp [maskedOTPadTestRealGame, test, hbit, hpair]
  rw [hideal, hreal, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte] at hle
  have hleR : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hle
  norm_num at hleR

/-- Witness for `∀ n, Fact (Nat.Prime 5)` in `ZMod 5` test targets. -/
private theorem instPrime5 : ∀ _ : ℕ, Fact (Nat.Prime 5) := fun _ => ⟨by decide⟩

/-- Non-vacuity refutation of `¬ ProductRelations`: on valid triple shares `((1,1,1), (0,0,0))` over
`ZMod 5` (`m = 1`), any honest-dealer output in `deal` support makes `honestPartiesRun` accept with
probability `1`, refuting `ε = 2 / 3 < 1`. -/
private theorem zmod5_productRelation_honest_not_sound :
    ¬ Game.SuccWithin
      (@productRelationSoundnessGame (fun _ => 5) (fun _ => 1) instPrime5 (fun _ => by decide))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3) := by
  let t₁ : Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ => ⟨1, 1, 1⟩
  let t₂ : Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ => ⟨0, 0, 0⟩
  have hrel : ProductRelations t₁ t₂ := by
    intro k
    change ((1 : ZMod 5) + 0) * ((1 : ZMod 5) + 0) = 1 + 0
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨dd₀, hdd₀⟩ := (ProbComp.eval (ProductRelation.deal t₁ t₂)).support_nonempty
  exact @not_productRelation_succWithin_of_relations ℕ (fun _ => 5) (fun _ => 1) instPrime5
    (fun _ => by decide) 0 t₁ t₂ (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3)
    0 hrel (fun _ => dd₀) hdd₀ trivial (by norm_num)


end CslibFrontierTests.Crypto.ConcreteMpcOtTriple

end ConcreteMpcOtTripleSection

/-! ## All-to-All and Broadcast Concrete Security -/

section AllToAllConcreteSection

namespace CslibFrontierTests.Crypto.AllToAllConcrete

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### 1. Coalition non-interference on `{0}` vs sharp `= 1` separation on `{1}` -/

example (W₁ W₂ : ℕ → MultiOracleWorld noOracleSpec) :
    let send₁ : (i : Fin 2) → Unit → Fin 2 → ℕ := fun s () r => s.val + 5 * r.val
    let send₂ : (i : Fin 2) → Unit → Fin 2 → ℕ := fun s () _ => s.val
    let Within₀ : ℕ → ℕ → (∀ _ : ℕ, ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    let Within₁ : ℕ → ℕ → (∀ _ : ℕ, ((i : ({(1 : Fin 2)} : Finset (Fin 2))) →
        (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    Game.IndistinguishableWithin
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith (W₁ κ)
          (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith (W₂ κ)
          (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      Within₀ (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith (W₁ κ)
          (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith (W₂ κ)
          (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      Within₁ (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro send₁ send₂ Within₀ Within₁
  have heq : ∀ (_ : ℕ) (s r : Fin 2), r ∈ ({(0 : Fin 2)} : Finset (Fin 2)) →
      send₁ s () r = send₂ s () r := by
    intro _ s r hr
    have hr0 : r = 0 := Finset.mem_singleton.mp hr
    subst hr0
    simp only [send₁, send₂, Fin.val_zero, mul_zero, add_zero]
  have hadv := advantage_allToAll_coalition_diff_eq_one (spec := noOracleSpec)
    (send₁ := send₁) (send₂ := send₂)
    (finish₁ := fun _ _ _ => ()) (finish₂ := fun _ _ _ => ())
    (W₁ 0) (W₂ 0) (fun _ => ()) {(1 : Fin 2)} 0 1 (Finset.mem_singleton.mpr rfl) 0 (by decide)
  rw [show send₁ 0 () 1 = 5 from rfl] at hadv
  refine ⟨allToAllStepsWith_restrict_indistinguishableWithin _ _ _ _ W₁ W₂ _ _ heq _, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt 0 0
    (coalitionDiffDistinguisher (spec := noOracleSpec) {(1 : Fin 2)} 0 1
      (Finset.mem_singleton.mpr rfl) 5)
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    (by rw [hadv]; norm_num)

/-! ### 2. Broadcast representability vs sharp `= 1` equivocation separation (`ZMod 7`) -/

example (W₁ W₂ : ℕ → MultiOracleWorld noOracleSpec)
    (payloadBad : (i : Fin 3) → Unit → ZMod 7)
    (finishBad : (i : Fin 3) → Unit → (Fin 3 → ZMod 7) → Unit) :
    let sendGood : (i : Fin 3) → ZMod 7 → Fin 3 → ZMod 7 := fun _ x _ => 2 * x
    let sendBad : (i : Fin 3) → Unit → Fin 3 → ZMod 7 := fun s () r => (s.val : ZMod 7) + r.val
    let xGood : Fin 3 → ZMod 7 := fun i => (i.val : ZMod 7)
    let Within : ℕ → ℕ → (∀ _ : ℕ, ((i : Fin 3) →
        (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)).Received i) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    (∃ payload,
      (allToAllStepsWith 3 (spec := noOracleSpec) sendGood
          (fun _ _ msgs => msgs 0 + msgs 2)).evalWith (W₁ 0) xGood =
        (broadcastSteps 3 payload (fun _ _ msgs => msgs 0 + msgs 2)).evalWith (W₁ 0) xGood) ∧
    Game.IndistinguishableWithin
      (fun D κ =>
        ((allToAllStepsWith 3 (spec := noOracleSpec) sendGood (fun _ _ _ => ())).evalWith (W₁ κ)
          xGood).bind fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((broadcastSteps 3 (spec := noOracleSpec) (fun _ x => 2 * x)
          (fun _ _ _ => ())).evalWith (W₂ κ) xGood).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) ∧
    (¬ ∃ payload : (i : Fin 3) → Unit → ZMod 7,
      (allToAllStepsWith 3 (spec := noOracleSpec) sendBad (fun _ _ _ => ())).evalWith (W₁ 0)
          (fun _ => ()) =
        (broadcastSteps 3 payload (fun _ _ _ => ())).evalWith (W₁ 0) (fun _ => ())) ∧
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        ((allToAllStepsWith 3 (spec := noOracleSpec) sendBad (fun _ _ _ => ())).evalWith (W₁ κ)
          (fun _ => ())).bind fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((broadcastSteps 3 (spec := noOracleSpec) payloadBad finishBad).evalWith (W₂ κ)
          (fun _ => ())).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro sendGood sendBad xGood Within
  have hadv := advantage_allToAllStepsWith_equivocate_eq_one (spec := noOracleSpec)
    (send := sendBad) (payload := payloadBad)
    (finish₁ := fun _ _ _ => ()) (finish₂ := finishBad)
    (W₁ 0) (W₂ 0) (fun _ => ()) 1 0 2 0 (by decide)
  refine ⟨(exists_broadcastSteps_evalWith_eq_iff _ _ (W₁ 0) _).mpr fun _ _ _ => rfl,
    allToAllStepsWith_indistinguishableWithin_broadcast _ _ _ _ W₁ W₂ _ (fun _ _ _ => rfl) _,
    ?_, ?_⟩
  · intro h
    have heq := (exists_broadcastSteps_evalWith_eq_iff _ _ (W₁ 0) (fun _ => ())).mp h 1 0 2
    exact absurd heq (by decide)
  · exact Game.IndistinguishableWithin.not_of_lt 0 0
      (equivocateDistinguisher (spec := noOracleSpec) 1 0 2)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [hadv]; norm_num)

/-! ### 3. `oracleBroadcastProtocol` oracle budget, `CloseTo`, and `semiHonestAdvantage` -/

example :
    let coinSumSpec : MultiOracleSpec :=
      { Op := Unit, arity := fun _ => 2, Query := fun _ _ => Unit, Answer := fun _ _ => Fin 2 }
    let exactZeroWorld : MultiOracleWorld coinSumSpec := fun _ _ => pure (fun _ => (0 : Fin 2))
    let noisyCoinWorld : MultiOracleWorld coinSumSpec :=
      fun _ _ => (fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) <$>
        ProbComp.unifFin 7
    let proto := oracleBroadcastProtocol (spec := coinSumSpec) () (fun _ _ => ())
      (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
    let f : Functionality 2 (fun _ => Unit) (fun _ => Fin 2) :=
      Functionality.ofDeterministic (fun _ _ => (0 : Fin 2))
    let S : CoalitionSimulator
        (.oracle (spec := coinSumSpec) () (Function.Embedding.refl (Fin 2)) ::
          allToAllSchedule 2 (spec := coinSumSpec) (Fin 2))
        (fun _ => Unit) (fun _ => Unit) (fun _ => Fin 2) {(0 : Fin 2)} :=
      fun _ _ => pure fun i => oracleBroadcastView (spec := coinSumSpec) () i.val () 0 (fun _ => 0)
    let Within : ℕ → ℕ → (∀ _ : ℕ, ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        PartyView (fun _ => Unit) (fun _ => Unit)
          (.oracle (spec := coinSumSpec) () (Function.Embedding.refl (Fin 2)) ::
            allToAllSchedule 2 (spec := coinSumSpec) (Fin 2)) i) ×
          (Fin 2 → Fin 2) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 5)) (proto.run (fun _ => ())) 5 ∧
    CloseTo (proto.evalWith noisyCoinWorld (fun _ => ()))
      (proto.evalWith exactZeroWorld (fun _ => ())) ((1 / 8 : ℝ≥0) : ℝ≥0∞) ∧
    Game.IndistinguishableWithin
      (fun D κ => (proto.realJoint noisyCoinWorld {(0 : Fin 2)} (fun _ => ())).bind
        fun r => ProbComp.eval (D κ r))
      (fun D κ => (proto.realJoint exactZeroWorld {(0 : Fin 2)} (fun _ => ())).bind
        fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => (1 / 8 : ℝ≥0)) ∧
    ∀ D, semiHonestAdvantage proto noisyCoinWorld f {(0 : Fin 2)} S (fun _ => ()) D ≤
      (1 / 8 : ℝ≥0) := by
  intro coinSumSpec exactZeroWorld noisyCoinWorld proto f S Within
  have hclose : ∀ q : (i : Fin 2) → Unit,
      CloseTo (ProbComp.eval (noisyCoinWorld () q)) (ProbComp.eval (exactZeroWorld () q))
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    intro q
    rw [show exactZeroWorld () q = pure (fun _ => (0 : Fin 2)) from rfl,
      show noisyCoinWorld () q =
        (fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) <$>
          ProbComp.unifFin 7 from rfl,
      ProbComp.eval_pure, ProbComp.eval_map, ProbComp.eval_unifFin, closeTo_pure_iff,
      PMF.toOuterMeasure_map_apply]
    have hpre :
        ((fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) ⁻¹'
          ({fun _ : Fin 2 => (0 : Fin 2)}ᶜ)) = {0} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_compl_singleton_iff, Set.mem_singleton_iff,
        ne_eq, funext_iff]
      constructor
      · intro h
        by_contra hk
        exact h fun _ => ite_eq_right hk
      · rintro rfl h
        exact absurd (h 0) (by decide)
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    norm_num
  refine ⟨isCostBounded_oracleBroadcastProtocol_run (spec := coinSumSpec) ()
      (Sum.elim (fun _ => 1) (fun _ => 5)) (fun _ _ => ()) (fun _ _ a => a)
      (fun _ msgs _ => msgs 0 + msgs 1) (fun _ => ()),
    oracleBroadcastProtocol_evalWith_closeTo (spec := coinSumSpec) () (fun _ _ => ())
      (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1) noisyCoinWorld exactZeroWorld
      (fun _ => ()) (hclose (fun _ => ())),
    oracleBroadcastProtocol_indistinguishableWithin_of_closeTo (spec := coinSumSpec) ()
      (fun _ _ => ()) (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
      (fun _ => noisyCoinWorld) (fun _ => exactZeroWorld) {(0 : Fin 2)} (fun _ _ => ())
      (ε := fun _ => (1 / 8 : ℝ≥0)) (fun _ => hclose (fun _ => ())) _, ?_⟩
  intro D
  have hzero : semiHonestAdvantage proto exactZeroWorld f {(0 : Fin 2)} S (fun _ => ()) D = 0 := by
    simp only [semiHonestAdvantage, proto, Protocol.realJoint, evalWith_oracleBroadcastProtocol,
      exactZeroWorld, Functionality.ofDeterministic, idealJoint, f, S, ProbComp.eval_pure,
      ProbComp.eval_bind, PMF.pure_bind, PMF.pure_map, zero_add]
    exact Game.advantage_self _
  have hle := semiHonestAdvantage_oracleBroadcastProtocol_le_add (spec := coinSumSpec) ()
    (fun _ _ => ()) (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
    exactZeroWorld noisyCoinWorld f {(0 : Fin 2)} S (fun _ => ()) D (hclose (fun _ => ())).symm
  rw [hzero, zero_add] at hle
  exact hle

end CslibFrontierTests.Crypto.AllToAllConcrete

end AllToAllConcreteSection
