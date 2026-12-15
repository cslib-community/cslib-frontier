/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ABY
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Security Bounds, Sequential OT Composition, and Separations for ABY

This module lifts the semi-honest ABY share-conversion and garbled-adder protocols of
`CslibFrontier.Crypto.Protocols.MPC.ABY` (`y2bProtocol`, `b2yProtocol`, `b2aProtocol`,
`y2aViaB2AProtocol`, and `y2aIdealAdderProtocol`, [DemmlerSchneiderZohner2015]) to concrete
`Game.IndistinguishableWithin` bounds, statistical world-perturbation (`CloseTo`) transfers,
sequential single-OT composition via `seqBatchOT`, asymptotic `Negligible` recovery, and sharp
channel-separation and protocol-failure witnesses:

1. **Hybrid-model concrete security and world perturbations:**
   * `y2b_indistinguishableWithin`, `b2y_indistinguishableWithin`, `b2a_indistinguishableWithin`,
     `y2aViaB2A_indistinguishableWithin`, and `y2aIdealAdder_indistinguishableWithin`: exact
     `0`-error `Game.IndistinguishableWithin` privacy in each protocol's native hybrid oracle world
     over arbitrary `{Resource, Within}`.
   * `evalWith_oneOracle_closeTo` and `semiHonestAdvantage_oneOracle_le_of_closeTo`: single-round
     oracle world-perturbation lemma lifting `CloseTo (W₁ op q) (W₂ op q) ε` to
     `CloseTo (P.evalWith W₁ x) (P.evalWith W₂ x) ε` and additive `ε` advantage bounds for
     `b2yProtocol`, `b2aProtocol`, `y2aViaB2AProtocol`, and `y2aIdealAdderProtocol`.
2. **Sequential single-OT instantiation (`seqBatchOT`):**
   * `b2yComposeSeqBatchOT_indistinguishableWithin`,
     `b2aComposeSeqBatchOT_indistinguishableWithin`,
     `y2aViaB2AComposeSeqBatchOT_indistinguishableWithin`: exact `0`-error composition against the
     ideal single-OT world `otWorld`.
   * `b2yComposeSeqBatchOT_sub_indistinguishableWithin`,
     `b2aComposeSeqBatchOT_sub_indistinguishableWithin`,
     `y2aViaB2AComposeSeqBatchOT_sub_indistinguishableWithin`: concrete `(k n : ℝ≥0) * εOT n`
     advantage bounds against any statistically `εOT`-private single-OT subprotocol `Sub n`,
     together with `Negligible` asymptotic recovery under `PolynomiallyBounded k`.
3. **Sharpness and structural separations:**
   * `leakyOTSub`: single-OT subprotocol leaking the sender's `(false, true)` offer pair to party
     `1`. At `I = ∅` it remains `0`-error indistinguishable in `b2yProtocol`, whereas at `I = {1}`
     every simulator incurs exact advantage `1 - ((2 : ℝ≥0) ^ ℓ)⁻¹` recovering the inactive wire
     label (`advantage_b2y_leakyOT_eq`, `not_b2y_leakyOT_indistinguishableWithin_lt`).
   * `unmaskedB2AProtocol`: `B2A` variant omitting additive share masks (`r = 0`) that achieves
     exact `0` correctness error (`evalWith_unmaskedB2AProtocol`) yet suffers exact advantage
     `1 - ((2 : ℝ≥0) ^ k)⁻¹` against every simulator even at `I = ∅`
     (`advantage_unmaskedB2A_eq`, `not_unmaskedB2A_indistinguishableWithin_lt`).
   * `noisyZeroBatchOTWorld`: `(batchOTSpec k M)` world returning `0` with probability
     `a / (b + 1)` (`a ≤ b + 1`), lying at statistical distance `a / (b + 1)` from `batchOTWorld`
     and causing exact `b2aProtocol` advantage `(a / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹)`
     (`advantage_b2a_noisyZero_eq`).
   * `flipYShareBit0`: flipping party `1`'s active colour bit violates `YShare.Valid` and forces
     exact `1` reconstruction error in `y2bProtocol` (`y2b_flipYShareBit0_error`).

## Scope and gaps

* All positive bounds operate on the hybrid/statistical `Protocol` level against arbitrary
  (including unbounded) distinguishers (`#5285`); plain-model computational OT instantiation with
  uniform strict-PPT certificates (`ddhOTProbFamily`) is not bridged here.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.leakyOTSub`, `Cslib.Crypto.Protocols.MPC.ABY.b2yLeakyInput`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2yLeakyDist`
* `Cslib.Crypto.Protocols.MPC.ABY.unmaskedB2AProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.unmaskedB2ADist`
* `Cslib.Crypto.Protocols.MPC.ABY.noisyZeroBatchOTWorld`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aNoisyDist`
* `Cslib.Crypto.Protocols.MPC.ABY.flipYShareBit0`

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.y2b_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2y_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2a_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdder_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.ABY.b2y_worldPerturbed_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2a_worldPerturbed_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_worldPerturbed_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdder_worldPerturbed_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.ABY.b2yComposeSeqBatchOT_sub_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aComposeSeqBatchOT_sub_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AComposeSeqBatchOT_sub_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.ABY.negligible_b2yComposeSeqBatchOT_sub`,
  `Cslib.Crypto.Protocols.MPC.ABY.negligible_b2aComposeSeqBatchOT_sub`,
  `Cslib.Crypto.Protocols.MPC.ABY.negligible_y2aViaB2AComposeSeqBatchOT_sub`
* `Cslib.Crypto.Protocols.MPC.ABY.advantage_b2y_leakyOT_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.advantage_unmaskedB2A_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.advantage_b2a_noisyZero_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2b_flipYShareBit0_error`

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015].
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.1 (Theorem 7.5.7).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### Single-oracle world-perturbation helper -/

private theorem steps_evalWith_oneOracle_closeTo {m : ℕ} {spec : MultiOracleSpec} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {State Out : Fin m → Type}
    (steps : Steps State Out [Round.oracle op parties]) (W₁ W₂ : MultiOracleWorld spec)
    (st : (i : Fin m) → State i) {ε : ℝ≥0∞}
    (hclose : ∀ q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) ε) :
    CloseTo (steps.evalWith W₁ st) (steps.evalWith W₂ st) ε :=
  match steps with
  | .oracle query (.done _) => by
    rw [Steps.evalWith_oracle, Steps.evalWith_oracle]
    simp only [Steps.evalWith_done, PMF.pure_map]
    dsimp only [Schedule.Received]
    have h := (hclose (fun s => query s (st (parties s)))).map
      (fun ans (i : Fin m) => (Round.deliverOracle parties ans i, ()))
    simp only [PMF.map, Function.comp_def] at h
    exact h

/-- Replacing the oracle world of a one-oracle-round protocol `P : Protocol m spec [Round.oracle
op parties] In Coins Out` by a world within `CloseTo` distance `ε` at every query preserves
`Protocol.evalWith` within `ε`. -/
theorem evalWith_oneOracle_closeTo {m : ℕ} {spec : MultiOracleSpec} {op : spec.Op}
    (parties : Fin (spec.arity op) ↪ Fin m) {In Coins Out : Fin m → Type}
    (P : Protocol m spec [Round.oracle op parties] In Coins Out)
    (W₁ W₂ : MultiOracleWorld spec) (x : (i : Fin m) → In i) {ε : ℝ≥0∞}
    (hclose : ∀ q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) ε) :
    CloseTo (P.evalWith W₁ x) (P.evalWith W₂ x) ε := by
  rw [Protocol.evalWith_eq, Protocol.evalWith_eq]
  refine CloseTo.bind_right (ProbComp.eval (OracleComp.pi P.sampleCoins)) fun c _ => ?_
  exact (steps_evalWith_oneOracle_closeTo P.steps W₁ W₂ (fun i => (x i, c i)) hclose).map _

/-- Additive `ε` semi-honest advantage transfer under `ε`-close oracle worlds for any
one-oracle-round protocol `Protocol m spec [Round.oracle op parties] In Coins Out`. -/
theorem semiHonestAdvantage_oneOracle_le_of_closeTo {m : ℕ} {spec : MultiOracleSpec}
    {op : spec.Op} (parties : Fin (spec.arity op) ↪ Fin m) {In Coins Out : Fin m → Type}
    (P : Protocol m spec [Round.oracle op parties] In Coins Out)
    (W₁ W₂ : MultiOracleWorld spec) (f : Functionality m In Out) (I : Finset (Fin m))
    (S : CoalitionSimulator [Round.oracle op parties] In Coins Out I)
    (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In Coins [Round.oracle op parties] i) ×
      ((i : Fin m) → Out i) → ProbComp Bool)
    {ε : ℝ≥0} (hclose : ∀ q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) ε) :
    semiHonestAdvantage P W₂ f I S x D ≤ semiHonestAdvantage P W₁ f I S x D + ε :=
  semiHonestAdvantage_le_add_of_closeTo P W₁ W₂ f I S x D
    (evalWith_oneOracle_closeTo parties P W₁ W₂ x hclose)

/-! ### 1. Hybrid-model concrete security and world perturbations -/

/-- Exact `0`-error concrete semi-honest privacy of `y2bProtocol` in `noOracleWorld`. -/
theorem y2b_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n)) (fun _ => Unit)
          ([] : Schedule 2 noOracleSpec) i) ×
        ((i : Fin 2) → BitString (k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2bFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2bSim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2bProtocol (k n) (L n)) (fun _ => noOracleWorld)
        (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_y2b (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Exact `0`-error concrete semi-honest privacy of `b2yProtocol` in `batchOTWorld`. -/
theorem b2y_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)] (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (YGarblerShare (k n) (L n))) (b2ySchedule (k n) (L n)) i) ×
        ((i : Fin 2) → YaoPartyType (k n) (L n) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n => b2ySim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => batchOTWorld (k n) (L n × Bool)) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_b2y (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Concrete `ε n`-security of `b2yProtocol` under any `ε n`-perturbed OT oracle world `W n`. -/
theorem b2y_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    (W : (n : ℕ) → MultiOracleWorld (batchOTSpec (k n) (L n × Bool)))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld (k n) (L n × Bool) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (YGarblerShare (k n) (L n))) (b2ySchedule (k n) (L n)) i) ×
        ((i : Fin 2) → YaoPartyType (k n) (L n) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n => b2ySim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => b2yProtocol (k n) (L n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_oneOracle_le_of_closeTo (Function.Embedding.refl (Fin 2))
    (b2yProtocol (k n) (L n)) (batchOTWorld (k n) (L n × Bool)) (W n)
    (b2yFunctionality (k n) (L n)) I (b2ySim (k n) (L n) I) (x n) (D n) (hW n)
  have h0 := (perfectSemiHonestPrivate_b2y (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)
  exact hle.trans_eq (by simpa only [zero_add] using congrArg (· + ε n) h0)

/-- Exact `0`-error concrete semi-honest privacy of `b2aProtocol` in `batchOTWorld`. -/
theorem b2a_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2aFunctionality (k n)) (fun _ => I)
        (fun n => b2aSim (k n) I) x)
      (composeOuterRealGame (fun n => b2aProtocol (k n))
        (fun n => batchOTWorld (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_b2a (k n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Concrete `ε n`-security of `b2aProtocol` under any `ε n`-perturbed OT oracle world `W n`. -/
theorem b2a_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (W : (n : ℕ) → MultiOracleWorld (batchOTSpec (k n) (ZMod (2 ^ k n))))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld (k n) (ZMod (2 ^ k n)) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2aFunctionality (k n)) (fun _ => I)
        (fun n => b2aSim (k n) I) x)
      (composeOuterRealGame (fun n => b2aProtocol (k n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_oneOracle_le_of_closeTo (Function.Embedding.refl (Fin 2))
    (b2aProtocol (k n)) (batchOTWorld (k n) (ZMod (2 ^ k n))) (W n)
    (b2aFunctionality (k n)) I (b2aSim (k n) I) (x n) (D n) (hW n)
  have h0 := (perfectSemiHonestPrivate_b2a (k n)).semiHonestAdvantage_eq_zero I (x n) (D n)
  exact hle.trans_eq (by simpa only [zero_add] using congrArg (· + ε n) h0)

/-- Exact `0`-error concrete semi-honest privacy of `y2aViaB2AProtocol` in `batchOTWorld`. -/
theorem y2aViaB2A_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aViaB2ASim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => batchOTWorld (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_y2aViaB2A (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Concrete `ε n`-security of `y2aViaB2AProtocol` under any `ε n`-perturbed OT oracle world. -/
theorem y2aViaB2A_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (L : ℕ → Type)
    (W : (n : ℕ) → MultiOracleWorld (batchOTSpec (k n) (ZMod (2 ^ k n))))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld (k n) (ZMod (2 ^ k n)) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aViaB2ASim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aViaB2AProtocol (k n) (L n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_oneOracle_le_of_closeTo (Function.Embedding.refl (Fin 2))
    (y2aViaB2AProtocol (k n) (L n)) (batchOTWorld (k n) (ZMod (2 ^ k n))) (W n)
    (y2aViaB2AFunctionality (k n) (L n)) I (y2aViaB2ASim (k n) (L n) I) (x n) (D n) (hW n)
  have h0 := (perfectSemiHonestPrivate_y2aViaB2A (k n) (L n)).semiHonestAdvantage_eq_zero
    I (x n) (D n)
  exact hle.trans_eq (by simpa only [zero_add] using congrArg (· + ε n) h0)

/-- Exact `0`-error concrete semi-honest privacy of `y2aIdealAdderProtocol` in
`idealOpenedAdderWorld`. -/
theorem y2aIdealAdder_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (ZMod (2 ^ k n))) (y2aIdealAdderSchedule (k n) (L n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aIdealAdderFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aIdealAdderSim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aIdealAdderProtocol (k n) (L n))
        (fun n => idealOpenedAdderWorld (k n) (L n)) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_y2aIdealAdder (k n) (L n)).semiHonestAdvantage_eq_zero
    I (x n) (D n)).le

/-- Concrete `ε n`-security of `y2aIdealAdderProtocol` under any `ε n`-perturbed ideal-adder
oracle world `W n`. -/
theorem y2aIdealAdder_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (L : ℕ → Type) (W : (n : ℕ) → MultiOracleWorld (idealOpenedAdderSpec (k n) (L n)))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (idealOpenedAdderWorld (k n) (L n) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (ZMod (2 ^ k n))) (y2aIdealAdderSchedule (k n) (L n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aIdealAdderFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aIdealAdderSim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aIdealAdderProtocol (k n) (L n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_oneOracle_le_of_closeTo (Function.Embedding.refl (Fin 2))
    (y2aIdealAdderProtocol (k n) (L n)) (idealOpenedAdderWorld (k n) (L n))
    (W n) (y2aIdealAdderFunctionality (k n) (L n)) I (y2aIdealAdderSim (k n) (L n) I)
    (x n) (D n) (hW n)
  have h0 := (perfectSemiHonestPrivate_y2aIdealAdder (k n) (L n)).semiHonestAdvantage_eq_zero
    I (x n) (D n)
  exact hle.trans_eq (by simpa only [zero_add] using congrArg (· + ε n) h0)

/-! ### 2. Sequential single-OT instantiation (`seqBatchOT`) and asymptotic recovery -/

/-- Ideal `0`-error composition of `b2yProtocol` with `seqBatchOT` in `otWorld`. -/
theorem b2yComposeSeqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)] (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => b2ySim (k n) (L n) J)
        (fun n _ J => seqBatchOTSim (k n) (L n × Bool) J) x)
      (composeRealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => otWorld (L n × Bool))
        (fun n _ => seqBatchOT (k n) (L n × Bool)) (fun _ => I) x)
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_perfectSub
    (fun n => b2yProtocol (k n) (L n)) (fun n => batchOTWorld (k n) (L n × Bool))
    (fun n => otWorld (L n × Bool)) (fun n => b2yFunctionality (k n) (L n))
    (fun _ => I) (fun n J => b2ySim (k n) (L n) J)
    (fun n _ => seqBatchOT (k n) (L n × Bool))
    (fun n _ J => seqBatchOTSim (k n) (L n × Bool) J)
    (fun n _ => perfectSemiHonestPrivate_seqBatchOT (k n) (L n × Bool))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0)
    (b2y_indistinguishableWithin k L I x (fun _ _ _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Ideal `0`-error composition of `b2aProtocol` with `seqBatchOT` in `otWorld`. -/
theorem b2aComposeSeqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2aProtocol (k n)) (fun n => b2aFunctionality (k n))
        (fun _ => I) (fun n J => b2aSim (k n) J)
        (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) x)
      (composeRealGame (fun n => b2aProtocol (k n)) (fun n => otWorld (ZMod (2 ^ k n)))
        (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_perfectSub
    (fun n => b2aProtocol (k n)) (fun n => batchOTWorld (k n) (ZMod (2 ^ k n)))
    (fun n => otWorld (ZMod (2 ^ k n))) (fun n => b2aFunctionality (k n))
    (fun _ => I) (fun n J => b2aSim (k n) J)
    (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n)))
    (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J)
    (fun n _ => perfectSemiHonestPrivate_seqBatchOT (k n) (ZMod (2 ^ k n)))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0)
    (b2a_indistinguishableWithin k I x (fun _ _ _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Ideal `0`-error composition of `y2aViaB2AProtocol` with `seqBatchOT` in `otWorld`. -/
theorem y2aViaB2AComposeSeqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (L : ℕ → Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => y2aViaB2ASim (k n) (L n) J)
        (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) x)
      (composeRealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => otWorld (ZMod (2 ^ k n)))
        (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_perfectSub
    (fun n => y2aViaB2AProtocol (k n) (L n)) (fun n => batchOTWorld (k n) (ZMod (2 ^ k n)))
    (fun n => otWorld (ZMod (2 ^ k n))) (fun n => y2aViaB2AFunctionality (k n) (L n))
    (fun _ => I) (fun n J => y2aViaB2ASim (k n) (L n) J)
    (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n)))
    (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J)
    (fun n _ => perfectSemiHonestPrivate_seqBatchOT (k n) (ZMod (2 ^ k n)))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0)
    (y2aViaB2A_indistinguishableWithin k L I x (fun _ _ _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Concrete `(k n : ℝ≥0) * εOT n` semi-honest bound for `b2yProtocol` composed over sequential
copies of any statistically `εOT`-private single-OT subprotocol `Sub n`. -/
theorem b2yComposeSeqBatchOT_sub_indistinguishableWithin {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (L : ℕ → Type) [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (L n × Bool)) (Coins₂ n)
      (OTOut (L n × Bool)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (L n × Bool)) (Coins₂ n) (OTOut (L n × Bool)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n)) (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (L n × Bool)) J (S₂ n J) q d ≤ εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => b2ySim (k n) (L n) J)
        (fun n _ J => composeSim (seqBatchOT (k n) (L n × Bool))
          (seqBatchOTSim (k n) (L n × Bool) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun n => b2yProtocol (k n) (L n)) W₂
        (fun n _ => (seqBatchOT (k n) (L n × Bool)).compose fun _ => Sub n) (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) := by
  have h := compose_indistinguishableWithin_of_outer_and_sub_le
    (fun n => b2yProtocol (k n) (L n)) (fun n => batchOTWorld (k n) (L n × Bool)) W₂
    (fun n => b2yFunctionality (k n) (L n)) (fun _ => I) (fun n J => b2ySim (k n) (L n) J)
    (fun n _ => (seqBatchOT (k n) (L n × Bool)).compose fun _ => Sub n)
    (fun n _ J => composeSim (seqBatchOT (k n) (L n × Bool))
      (seqBatchOTSim (k n) (L n × Bool) J) (fun _ => S₂ n))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0) (fun n => (k n : ℝ≥0) * εOT n)
    (b2y_indistinguishableWithin k L I x (fun _ _ _ => True))
    (fun n () J q d => by
      have hmul := semiHonestAdvantage_seqBatchOT_compose_le_mul (k n) (L n × Bool) (W₂ n) (Sub n)
        (S₂ n) J (εOT n) (fun q' d' => ENNReal.coe_le_coe.mpr (hSub n J q' d')) q d
      have hbw : batchOTWorld (k n) (L n × Bool) () = batchOTFunctionality (k n) (L n × Bool) := by
        funext q'; rfl
      rw [hbw]
      exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hmul))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)
  simpa only [b2ySchedule, Schedule.oracleRounds, Nat.cast_one, one_mul, zero_add] using h

/-- Concrete `(k n : ℝ≥0) * εOT n` semi-honest bound for `b2aProtocol` composed over sequential
copies of any statistically `εOT`-private single-OT subprotocol `Sub n`. -/
theorem b2aComposeSeqBatchOT_sub_indistinguishableWithin {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
      (OTOut (ZMod (2 ^ k n))))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
        (OTOut (ZMod (2 ^ k n))) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n)) (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (ZMod (2 ^ k n))) J (S₂ n J) q d ≤
        εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2aProtocol (k n)) (fun n => b2aFunctionality (k n))
        (fun _ => I) (fun n J => b2aSim (k n) J)
        (fun n _ J => composeSim (seqBatchOT (k n) (ZMod (2 ^ k n)))
          (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun n => b2aProtocol (k n)) W₂
        (fun n _ => (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) := by
  have h := compose_indistinguishableWithin_of_outer_and_sub_le
    (fun n => b2aProtocol (k n)) (fun n => batchOTWorld (k n) (ZMod (2 ^ k n))) W₂
    (fun n => b2aFunctionality (k n)) (fun _ => I) (fun n J => b2aSim (k n) J)
    (fun n _ => (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
    (fun n _ J => composeSim (seqBatchOT (k n) (ZMod (2 ^ k n)))
      (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) (fun _ => S₂ n))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0) (fun n => (k n : ℝ≥0) * εOT n)
    (b2a_indistinguishableWithin k I x (fun _ _ _ => True))
    (fun n () J q d => by
      have hmul := semiHonestAdvantage_seqBatchOT_compose_le_mul (k n) (ZMod (2 ^ k n)) (W₂ n)
        (Sub n) (S₂ n) J (εOT n) (fun q' d' => ENNReal.coe_le_coe.mpr (hSub n J q' d')) q d
      have hbw : batchOTWorld (k n) (ZMod (2 ^ k n)) () =
          batchOTFunctionality (k n) (ZMod (2 ^ k n)) := by
        funext q'; rfl
      rw [hbw]
      exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hmul))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)
  simpa only [b2aSchedule, Schedule.oracleRounds, Nat.cast_one, one_mul, zero_add] using h

/-- Concrete `(k n : ℝ≥0) * εOT n` semi-honest bound for `y2aViaB2AProtocol` composed over
sequential copies of any statistically `εOT`-private single-OT subprotocol `Sub n`. -/
theorem y2aViaB2AComposeSeqBatchOT_sub_indistinguishableWithin {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (L : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
      (OTOut (ZMod (2 ^ k n))))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
        (OTOut (ZMod (2 ^ k n))) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (ZMod (2 ^ k n))) J (S₂ n J) q d ≤
        εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => y2aViaB2ASim (k n) (L n) J)
        (fun n _ J => composeSim (seqBatchOT (k n) (ZMod (2 ^ k n)))
          (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun n => y2aViaB2AProtocol (k n) (L n)) W₂
        (fun n _ => (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) := by
  have h := compose_indistinguishableWithin_of_outer_and_sub_le
    (fun n => y2aViaB2AProtocol (k n) (L n)) (fun n => batchOTWorld (k n) (ZMod (2 ^ k n))) W₂
    (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
    (fun n J => y2aViaB2ASim (k n) (L n) J)
    (fun n _ => (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
    (fun n _ J => composeSim (seqBatchOT (k n) (ZMod (2 ^ k n)))
      (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) (fun _ => S₂ n))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0) (fun n => (k n : ℝ≥0) * εOT n)
    (y2aViaB2A_indistinguishableWithin k L I x (fun _ _ _ => True))
    (fun n () J q d => by
      have hmul := semiHonestAdvantage_seqBatchOT_compose_le_mul (k n) (ZMod (2 ^ k n)) (W₂ n)
        (Sub n) (S₂ n) J (εOT n) (fun q' d' => ENNReal.coe_le_coe.mpr (hSub n J q' d')) q d
      have hbw : batchOTWorld (k n) (ZMod (2 ^ k n)) () =
          batchOTFunctionality (k n) (ZMod (2 ^ k n)) := by
        funext q'; rfl
      rw [hbw]
      exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hmul))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)
  simpa only [y2aViaB2AProtocol, Protocol.mapInput, b2aSchedule, Schedule.oracleRounds,
    Nat.cast_one, one_mul, zero_add] using h

/-- Asymptotic recovery: `PolynomiallyBounded k` and `Negligible εOT` yield negligible
semi-honest advantage for `b2yProtocol` over `seqBatchOT` and `Sub`. -/
theorem negligible_b2yComposeSeqBatchOT_sub {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (L : ℕ → Type) [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (L n × Bool)) (Coins₂ n)
      (OTOut (L n × Bool)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (L n × Bool)) (Coins₂ n) (OTOut (L n × Bool)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n)) (εOT : ℕ → ℝ≥0)
    (hk : PolynomiallyBounded k) (hε : Negligible εOT)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (L n × Bool)) J (S₂ n J) q d ≤ εOT n)
    (D : (n : ℕ) → _) :
    Negligible fun n =>
      semiHonestAdvantage
        ((b2yProtocol (k n) (L n)).compose fun _ =>
          (seqBatchOT (k n) (L n × Bool)).compose fun _ => Sub n)
        (W₂ n) (b2yFunctionality (k n) (L n)) I
        (composeSim (b2yProtocol (k n) (L n)) (b2ySim (k n) (L n) I) fun _ J =>
          composeSim (seqBatchOT (k n) (L n × Bool)) (seqBatchOTSim (k n) (L n × Bool) J)
            (fun _ => S₂ n))
        (x n) (D n) := by
  have hbound : ∀ n, semiHonestAdvantage _ _ _ _ _ (x n) (D n) ≤ (k n : ℝ≥0) * εOT n := fun n =>
    b2yComposeSeqBatchOT_sub_indistinguishableWithin k L W₂ Sub S₂ I x εOT hSub
      (fun _ (_ : Unit) _ => True) n () D trivial
  negligible using hbound

/-- Asymptotic recovery: `PolynomiallyBounded k` and `Negligible εOT` yield negligible
semi-honest advantage for `b2aProtocol` over `seqBatchOT` and `Sub`. -/
theorem negligible_b2aComposeSeqBatchOT_sub {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
      (OTOut (ZMod (2 ^ k n))))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
        (OTOut (ZMod (2 ^ k n))) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n)) (εOT : ℕ → ℝ≥0)
    (hk : PolynomiallyBounded k) (hε : Negligible εOT)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (ZMod (2 ^ k n))) J (S₂ n J) q d ≤
        εOT n)
    (D : (n : ℕ) → _) :
    Negligible fun n =>
      semiHonestAdvantage
        ((b2aProtocol (k n)).compose fun _ =>
          (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
        (W₂ n) (b2aFunctionality (k n)) I
        (composeSim (b2aProtocol (k n)) (b2aSim (k n) I) fun _ J =>
          composeSim (seqBatchOT (k n) (ZMod (2 ^ k n))) (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J)
            (fun _ => S₂ n))
        (x n) (D n) := by
  have hbound : ∀ n, semiHonestAdvantage _ _ _ _ _ (x n) (D n) ≤ (k n : ℝ≥0) * εOT n := fun n =>
    b2aComposeSeqBatchOT_sub_indistinguishableWithin k W₂ Sub S₂ I x εOT hSub
      (fun _ (_ : Unit) _ => True) n () D trivial
  negligible using hbound

/-- Asymptotic recovery: `PolynomiallyBounded k` and `Negligible εOT` yield negligible
semi-honest advantage for `y2aViaB2AProtocol` over `seqBatchOT` and `Sub`. -/
theorem negligible_y2aViaB2AComposeSeqBatchOT_sub {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (L : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
      (OTOut (ZMod (2 ^ k n))))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
        (OTOut (ZMod (2 ^ k n))) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (εOT : ℕ → ℝ≥0) (hk : PolynomiallyBounded k) (hε : Negligible εOT)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (ZMod (2 ^ k n))) J (S₂ n J) q d ≤
        εOT n)
    (D : (n : ℕ) → _) :
    Negligible fun n =>
      semiHonestAdvantage
        ((y2aViaB2AProtocol (k n) (L n)).compose fun _ =>
          (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
        (W₂ n) (y2aViaB2AFunctionality (k n) (L n)) I
        (composeSim (y2aViaB2AProtocol (k n) (L n)) (y2aViaB2ASim (k n) (L n) I) fun _ J =>
          composeSim (seqBatchOT (k n) (ZMod (2 ^ k n))) (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J)
            (fun _ => S₂ n))
        (x n) (D n) := by
  have hbound : ∀ n, semiHonestAdvantage _ _ _ _ _ (x n) (D n) ≤ (k n : ℝ≥0) * εOT n := fun n =>
    y2aViaB2AComposeSeqBatchOT_sub_indistinguishableWithin k L W₂ Sub S₂ I x εOT hSub
      (fun _ (_ : Unit) _ => True) n () D trivial
  negligible using hbound

/-! ### 3. Sharpness and structural separations -/

/-! #### 3a. Leaky single-OT inactive-label break on `b2yProtocol` (`{1}` vs `∅`) -/

/-- A functionally correct single-OT subprotocol in which party `0` leaks its entire message pair
`q 0 : M × M` to party `1` in a plain message round. -/
@[expose] def leakyOTSub (M : Type) :
    Protocol 2 noOracleSpec [Round.message 0 1 (M × M)] (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := Steps.message (spec := noOracleSpec) (sender := 0) (receiver := 1)
    (fun st => ((st.1.1, st.1.2) : M × M))
    (Steps.done fun s => match s with
      | 0 => fun _ => ()
      | 1 => fun p => cond p.1.1 (p.2 rfl).2 (p.2 rfl).1)

private def leakyOTView {M : Type} (x : (i : Fin 2) → OTIn M i) (i : Fin 2) :
    PartyView (OTIn M) (fun _ => Unit) [Round.message (spec := noOracleSpec) 0 1 (M × M)] i :=
  ⟨x i, (),
    (match i with
    | 0 => fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
    | 1 => fun _ => x 0, ())⟩

private theorem realJoint_leakyOTSub (M : Type) (J : Finset (Fin 2))
    (x : (i : Fin 2) → OTIn M i) :
    (leakyOTSub M).realJoint noOracleWorld J x =
      PMF.pure (J.restrict (leakyOTView x), otOutputs x) := by
  rw [Protocol.realJoint]
  have hev : (leakyOTSub M).evalWith noOracleWorld x = PMF.pure (leakyOTView x, otOutputs x) := by
    rw [Protocol.evalWith_eq]
    have hpi : OracleComp.pi (leakyOTSub M).sampleCoins = pure (fun _ => ()) := by
      simp [leakyOTSub, OracleComp.pi]
    rw [hpi, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [leakyOTSub]
    rw [Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, PMF.pure_map]
    apply congrArg PMF.pure
    apply Prod.ext
    · funext i
      fin_cases i
      · refine congrArg
          (fun a : (Round.message (spec := noOracleSpec) 0 1 (M × M)).Received 0 =>
            (⟨x 0, (), (a, ())⟩ :
              PartyView (OTIn M) (fun _ => Unit) [Round.message 0 1 (M × M)] 0)) ?_
        funext h
        exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
      · rfl
    · funext i
      fin_cases i
      · rfl
      · change (leakyOTSub M).outputOfView 1
            ⟨x 1, (), (Round.deliverMessage ((x 0).1, (x 0).2) 1, ())⟩ =
          otOutputs x 1
        dsimp only [leakyOTSub, Protocol.outputOfView, Steps.outputAt, otOutputs]
        simp only [Round.deliverMessage_apply, Fin.cases_succ]
        cases (x 1 : Bool) <;> rfl
  rw [hev, PMF.pure_map]
  rfl

private theorem kernelRun_seqOTSteps_leaky {M : Type} {Out : Fin 2 → Type}
    {State : Fin 2 → Type} (k : ℕ) (query : Fin k → (s : Fin 2) → State s → OTIn M s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut M s) → Out s)
    (J : Finset (Fin 2)) (st : (i : Fin 2) → State i) :
    ∃ v : (i : J) →
        Schedule.SubCoins (fun _ _ => Unit) (seqBatchOTSchedule k M) i.val ×
          Schedule.Received
            (Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1 (M × M)])
              (seqBatchOTSchedule k M)) i.val,
      kernelRun (fun _ J' q => (leakyOTSub M).realJoint noOracleWorld J' q) J
          (seqOTSteps k query output) st =
        PMF.pure (v, fun i => output i (st i) fun j =>
          otOutputs (fun s => query j s (st s)) i) ∧
      (∀ (k' : ℕ) (hk : k = k' + 1) (h1 : (1 : Fin 2) ∈ J)
        (query' : Fin (k' + 1) → (s : Fin 2) → State s → OTIn M s)
        (_hq : HEq query query'),
        let r := hk ▸ (v ⟨1, h1⟩).2
        (r.1 (by rfl)) = query' 0 0 (st 0)) := by
  induction k generalizing State with
  | zero =>
    refine ⟨fun _ => ((), ()), ?_, fun k' hk => by cases hk⟩
    rw [seqOTSteps, kernelRun]
    exact congrArg PMF.pure (Prod.ext rfl (funext fun i =>
      congrArg (output i (st i)) (funext fun j => j.elim0)))
  | succ k ih =>
    rw [seqOTSteps, kernelRun, realJoint_leakyOTSub, PMF.pure_bind]
    obtain ⟨v_tail, hkr, hhead⟩ := ih
      (State := fun s =>
        State s × (Round.oracle (spec := otSpec M) () (Function.Embedding.refl (Fin 2))).Received s)
      (fun j s p => query j.succ s p.1)
      (fun s p ans => output s p.1 (Fin.cons (p.2 s (by rfl)) ans))
      (fun i => (st i, Round.deliverOracle (spec := otSpec M) (op := ())
        (Function.Embedding.refl (Fin 2))
        (otOutputs fun s => query 0 s (st s)) i))
    have hq0 : (fun s => query 0 s (st ((Function.Embedding.refl (Fin 2)) s))) =
        fun s => query 0 s (st s) := rfl
    dsimp only
    erw [hq0, hkr, PMF.pure_map]
    refine ⟨_, congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_)), ?_⟩
    · refine congrArg (output i (st i)) (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => rfl
    · intro k' hk h1 query' hq
      obtain rfl : k = k' := Nat.succ.inj hk
      obtain rfl := eq_of_heq hq
      rfl

/-- Composed `b2yProtocol` using `seqBatchOT` instantiated with `leakyOTSub`. -/
@[expose] noncomputable def b2yLeakyProtocol (k ℓ : ℕ) :=
  (b2yProtocol (k + 1) (BitString ℓ)).compose fun _ =>
    (seqBatchOT (k + 1) (BitString ℓ × Bool)).compose fun _ =>
      leakyOTSub (BitString ℓ × Bool)

private theorem realJoint_seqBatchOT_leakyOTSub (k : ℕ) (M : Type) (J : Finset (Fin 2))
    (q : (s : Fin 2) → (batchOTSpec (k + 1) M).Query () s) :
    ∃ v : (i : J) →
        PartyView ((batchOTSpec (k + 1) M).Query ())
          (Schedule.ComposedCoins (spec₁ := otSpec M) (fun _ _ => Unit) (fun _ => Unit)
            (seqBatchOTSchedule (k + 1) M))
          (Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1 (M × M)])
            (seqBatchOTSchedule (k + 1) M)) i.val,
      ((seqBatchOT (k + 1) M).compose fun _ => leakyOTSub M).realJoint noOracleWorld J q =
        PMF.pure (v, batchOTAnswer q) ∧
      (∀ h1 : (1 : Fin 2) ∈ J, ((v ⟨1, h1⟩).received.1 (by rfl)) = batchOTQueryAt 0 0 (q 0)) := by
  rw [Protocol.realJoint_compose_eq_kernelRun]
  have hpi : ProbComp.eval (OracleComp.pi (seqBatchOT (k + 1) M).sampleCoins) =
      PMF.pure (fun _ => ()) := by
    have hp : OracleComp.pi (seqBatchOT (k + 1) M).sampleCoins = pure (fun _ => ()) := by
      simp [seqBatchOT, OracleComp.pi]
    rw [hp, ProbComp.eval_pure]
  rw [hpi, PMF.pure_bind]
  obtain ⟨v, hkr, hhead⟩ := kernelRun_seqOTSteps_leaky (k + 1)
    (fun j s (st : (batchOTSpec (k + 1) M).Query () s × Unit) => batchOTQueryAt j s st.1)
    (fun s _ ans => batchOTAnswerOfRounds s ans) J (fun i => (q i, ()))
  dsimp only [seqBatchOT]
  rw [hkr, PMF.pure_map]
  refine ⟨_, congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_)), ?_⟩
  · simp only [otOutputs_batchOTQueryAt, batchOTAnswerOfRounds_batchOTRoundAnswers]
  · intro h1
    exact hhead k rfl h1 _ HEq.rfl

/-- Zero input tuple `(0, 0)` for `b2yProtocol (k + 1) (BitString ℓ)`. -/
@[expose] def b2yLeakyInput (k : ℕ) : (i : Fin 2) → BitString (k + 1) :=
  Function.const (Fin 2) (fun _ : Fin (k + 1) => false)

/-- Corrupted-receiver distinguisher extracting the leaked `true`-branch wire label key from round
`0` of `leakyOTSub` and comparing it to the real garbler's `true`-branch key `y₀.key 0 true`. -/
@[expose] def b2yLeakyDist (k ℓ : ℕ) :
    ((i : ({1} : Finset (Fin 2))) → PartyView (fun _ => BitString (k + 1))
      (Schedule.ComposedCoins (spec₁ := batchOTSpec (k + 1) (BitString ℓ × Bool))
        (Coins₂ := fun _ => Schedule.ComposedCoins (spec₁ := otSpec (BitString ℓ × Bool))
          (fun _ _ => Unit) (fun _ => Unit)
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString ℓ × Bool) × BitString ℓ × Bool)])
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (b2ySchedule (k + 1) (BitString ℓ))) i.val) ×
      ((i : Fin 2) → YaoPartyType (k + 1) (BitString ℓ) i) → ProbComp Bool :=
  fun res =>
    let v1 := res.1 ⟨1, by simp⟩
    let leaked := (v1.received.1 rfl).2.1
    pure (decide (leaked = (res.2 0).key 0 true))

private theorem eval_b2yLeakyProtocol_realJoint (k ℓ : ℕ) (J : Finset (Fin 2))
    (x : (i : Fin 2) → BitString (k + 1)) :
    (b2yLeakyProtocol k ℓ).realJoint noOracleWorld J x =
      (ProbComp.eval (ProbComp.uniform (YGarblerShare (k + 1) (BitString ℓ)))).map fun g =>
        let q : (s : Fin 2) → (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s :=
          fun s => Fin.cases
            (motive := fun s => (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s)
            (fun j c => b2yBitOffer g j (x 0 j) c) (fun _ => x 1) s
        let v := Classical.choose (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
          (subCoalition (Function.Embedding.refl (Fin 2)) J) q)
        (fun i : J =>
          ⟨x i.val, (twoPartyCoinsOf g i.val,
            (pushTupleRestrict (Function.Embedding.refl (Fin 2)) J (fun s => (v s).coins) i, ())),
            Schedule.Received.append
              (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J _
                (fun s => (v s).received) i) ()⟩,
          Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
            g (fun _ j => g.label j ((x 0 + x 1) j))) := by
  rw [b2yLeakyProtocol, Protocol.realJoint_compose_eq_kernelRun]
  rw [b2yProtocol, eval_pi_sampleTwoPartyCoins, PMF.bind_map]
  dsimp only [Function.comp_apply]
  rw [ProbComp.eval_uniform, ← PMF.bind_pure_comp]
  refine congrArg (PMF.uniformOfFintype (YGarblerShare (k + 1) (BitString ℓ))).bind
    (funext fun g => ?_)
  dsimp only [kernelRun, Function.comp_apply]
  set q : (s : Fin 2) → (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s :=
    fun s => Fin.cases
      (motive := fun s => (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s)
      (fun j c => b2yBitOffer g j (x 0 j) c) (fun _ => x 1) s
  have hspec := Classical.choose_spec (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
    (subCoalition (Function.Embedding.refl (Fin 2)) J) q)
  have hq :
      (fun s : Fin 2 => Fin.cases
        (motive := fun s => BitString (k + 1) ×
          TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)) s →
          Fin.cases (motive := fun _ => Type)
            (Fin (k + 1) → Bool → BitString ℓ × Bool) (fun _ => Fin (k + 1) → Bool) s)
        (fun st j c => b2yBitOffer st.2 j (st.1 j) c) (fun _ st => st.1) s
        (x ((Function.Embedding.refl (Fin 2)) s),
          twoPartyCoinsOf g ((Function.Embedding.refl (Fin 2)) s))) = q := by
    funext s
    fin_cases s <;> rfl
  erw [hq]
  conv_lhs => erw [hspec.1]
  erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]
  apply congrArg PMF.pure
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i
    · rfl
    · funext j
      change b2yBitOffer g j (x 0 j) (x 1 j) = g.label j ((x 0 + x 1) j)
      cases hx0 : x 0 j <;> cases hx1 : x 1 j <;>
        simp only [Pi.add_apply, hx0, hx1] <;> rfl

/-- Against coalition `∅`, `b2yLeakyProtocol` remains exact `0`-error indistinguishable from
`b2yFunctionality` over arbitrary `{Resource, Within}`, establishing a sharp `{1}` vs `∅` channel
separation. -/
theorem b2y_leakyOT_empty_indistinguishableWithin {Resource : Type*} (k ℓ : ℕ)
    (x : ℕ → (i : Fin 2) → BitString (k + 1))
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => b2yProtocol (k + 1) (BitString ℓ))
        (fun _ => b2yFunctionality (k + 1) (BitString ℓ)) (fun _ => ∅)
        (fun _ J => b2ySim (k + 1) (BitString ℓ) J)
        (fun _ _ J => composeSim (seqBatchOT (k + 1) (BitString ℓ × Bool))
          (seqBatchOTSim (k + 1) (BitString ℓ × Bool) J)
          (fun _ _ q _ => pure fun i =>
            ⟨q i, (),
              (match i.val with
              | 0 => fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
              | 1 => fun _ => ((fun _ => false, false), (fun _ => false, false)), ())⟩)) x)
      (composeRealGame (fun _ => b2yProtocol (k + 1) (BitString ℓ)) (fun _ => noOracleWorld)
        (fun _ _ => (seqBatchOT (k + 1) (BitString ℓ × Bool)).compose fun _ =>
          leakyOTSub (BitString ℓ × Bool))
        (fun _ => ∅) x)
      Within (fun _ _ => 0) := by
  intro n _ D _
  change semiHonestAdvantage (b2yLeakyProtocol k ℓ) noOracleWorld
    (b2yFunctionality (k + 1) (BitString ℓ)) ∅ _ (x n) (D n) ≤ 0
  have heq :
      ProbComp.eval (idealJoint (b2yFunctionality (k + 1) (BitString ℓ)) ∅
        (composeSim (b2yProtocol (k + 1) (BitString ℓ)) (b2ySim (k + 1) (BitString ℓ) ∅)
          (fun _ J => composeSim (seqBatchOT (k + 1) (BitString ℓ × Bool))
            (seqBatchOTSim (k + 1) (BitString ℓ × Bool) J)
            (fun _ _ q _ => pure fun i =>
              ⟨q i, (),
                (match i.val with
                | 0 => fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
                | 1 => fun _ => ((fun _ => false, false), (fun _ => false, false)), ())⟩)))
          (x n)) =
      (b2yLeakyProtocol k ℓ).realJoint noOracleWorld ∅ (x n) := by
    rw [eval_b2yLeakyProtocol_realJoint, idealJoint, b2yFunctionality]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
      PMF.pure_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.uniformOfFintype (YGarblerShare (k + 1) (BitString ℓ))).bind
      (funext fun g => ?_)
    have hv_eq :
        (fun v : (i : (∅ : Finset (Fin 2))) →
            PartyView (fun _ => BitString (k + 1))
              (Schedule.ComposedCoins (spec₁ := batchOTSpec (k + 1) (BitString ℓ × Bool))
                (Coins₂ := fun _ => Schedule.ComposedCoins (spec₁ := otSpec (BitString ℓ × Bool))
                  (fun _ _ => Unit) (fun _ => Unit)
                  (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
                (TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)))
                (b2ySchedule (k + 1) (BitString ℓ)))
              (Schedule.compose
                (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
                  ((BitString ℓ × Bool) × BitString ℓ × Bool)])
                  (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
                (b2ySchedule (k + 1) (BitString ℓ))) i.val =>
          PMF.pure (v, Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i) g
            (fun _ j => g.label j ((x n 0 + x n 1) j)))) =
        fun _ => PMF.pure (fun i : (∅ : Finset (Fin 2)) =>
            (Finset.notMem_empty i.val i.property).elim,
          Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i) g
            (fun _ j => g.label j ((x n 0 + x n 1) j))) := by
      funext v
      exact congrArg PMF.pure
        (Prod.ext (funext fun i => (Finset.notMem_empty i.val i.property).elim) rfl)
    refine (congrArg (PMF.bind _) hv_eq).trans ((PMF.bind_const _ _).trans ?_)
    exact congrArg PMF.pure
      (Prod.ext (funext fun i => (Finset.notMem_empty i.val i.property).elim) rfl)
  dsimp only [semiHonestAdvantage]
  rw [ProbComp.eval_bind, heq, Game.advantage_self]

/-- **Exact `1 - (2 ^ ℓ)⁻¹` inactive-label break (`I = {1}`):** with `leakyOTSub`, every
simulator `S` for `b2yFunctionality (k + 1) (BitString ℓ)` on coalition `{1}` incurs exact
advantage `1 - ((2 : ℝ≥0) ^ ℓ)⁻¹` against `b2yLeakyDist k ℓ`. -/
theorem advantage_b2y_leakyOT_eq (k ℓ : ℕ)
    (S : CoalitionSimulator
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString ℓ × Bool) × BitString ℓ × Bool)])
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (fun _ => BitString (k + 1))
      (Schedule.ComposedCoins
        (Coins₂ := fun _ => Schedule.ComposedCoins (spec₁ := otSpec (BitString ℓ × Bool))
          (fun _ _ => Unit) (fun _ => Unit) (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (YaoPartyType (k + 1) (BitString ℓ)) {1}) :
    semiHonestAdvantage (b2yLeakyProtocol k ℓ) noOracleWorld
        (b2yFunctionality (k + 1) (BitString ℓ)) {1} S (b2yLeakyInput k) (b2yLeakyDist k ℓ) =
      1 - ((2 : ℝ≥0) ^ ℓ)⁻¹ := by
  have hreal :
      ((b2yLeakyProtocol k ℓ).realJoint noOracleWorld {1} (b2yLeakyInput k)).bind
          (fun r => ProbComp.eval (b2yLeakyDist k ℓ r)) = PMF.pure true := by
    rw [eval_b2yLeakyProtocol_realJoint, PMF.bind_map]
    refine (congrArg (ProbComp.eval (ProbComp.uniform (YGarblerShare (k + 1) (BitString ℓ)))).bind
      (funext fun g => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_apply, b2yLeakyDist]
    rw [ProbComp.eval_pure]
    let qg : (s : Fin 2) → (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s :=
      fun s => Fin.cases
        (motive := fun s => (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s)
        (fun j c => b2yBitOffer g j (b2yLeakyInput k 0 j) c)
        (fun _ => b2yLeakyInput k 1) s
    have hhead := (Classical.choose_spec (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
      (subCoalition (Function.Embedding.refl (Fin 2)) {1}) qg)).2 (by simp)
    have hrecv :
        ((pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} _
          (fun s => (Classical.choose (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
            (subCoalition (Function.Embedding.refl (Fin 2)) {1}) qg) s).received)
          ⟨1, by simp⟩).1 (by rfl)) = batchOTQueryAt 0 0 (qg 0) := hhead
    refine congrArg PMF.pure (decide_eq_true ?_)
    erw [hrecv]
    rfl
  let Rest := BitString ℓ × (BitString (k + 1) × (Fin k → BitString ℓ × BitString ℓ))
  let e : YGarblerShare (k + 1) (BitString ℓ) ≃ BitString ℓ × Rest :=
    { toFun g := (g.key 0 true, (g.key 0 false, (g.perm,
        fun j => (g.key j.succ false, g.key j.succ true))))
      invFun p :=
        { key j b := match j with
            | ⟨0, _⟩ => if b then p.1 else p.2.1
            | ⟨j' + 1, h⟩ => if b then (p.2.2.2 ⟨j', Nat.lt_of_succ_lt_succ h⟩).2
              else (p.2.2.2 ⟨j', Nat.lt_of_succ_lt_succ h⟩).1
          perm := p.2.2.1 }
      left_inv g := by
        ext j b
        · cases j using Fin.cases with
          | zero => cases b <;> rfl
          | succ j' => cases b <;> rfl
        · rfl
      right_inv p := by
        rcases p with ⟨k01, k00, perm, rest⟩
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
        rfl }
  have hideal :
      Game.succProbability (ProbComp.eval
        (idealJoint (b2yFunctionality (k + 1) (BitString ℓ)) {1} S (b2yLeakyInput k) >>=
          b2yLeakyDist k ℓ)) = ((2 : ℝ≥0) ^ ℓ)⁻¹ := by
    rw [ProbComp.eval_bind, idealJoint, b2yFunctionality]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
      PMF.pure_bind]
    have hS_indep : ∀ (k01 : BitString ℓ) (r : Rest),
        (({1} : Finset (Fin 2)).restrict fun i =>
          Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i) (e.symm (k01, r))
            (fun _ j => (e.symm (k01, r)).label j ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j))
            i) =
          (({1} : Finset (Fin 2)).restrict fun i =>
            Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i) (e.symm (0, r))
              (fun _ j => (e.symm (0, r)).label j ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j))
              i) := by
      intro k01 r
      funext i
      have hi : i = ⟨1, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp i.property)
      rw [hi]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => rfl
    have hsplit : PMF.uniformOfFintype (YGarblerShare (k + 1) (BitString ℓ)) =
        (PMF.uniformOfFintype (BitString ℓ)).bind fun k01 =>
          (PMF.uniformOfFintype Rest).map fun r => e.symm (k01, r) := by
      symm
      rw [Probability.PMF.uniformOfFintype_bind_map]
      exact PMF.uniformOfFintype_map_equiv e.symm
    rw [hsplit, PMF.bind_bind]
    simp only [PMF.bind_map]
    rw [PMF.bind_comm]
    refine Game.succProbability_bind_eq_of_support _ fun r _ => ?_
    have hS_rewrite :
        ((PMF.uniformOfFintype (BitString ℓ)).bind fun k01 =>
          (S (({1} : Finset (Fin 2)).restrict (b2yLeakyInput k))
            (({1} : Finset (Fin 2)).restrict fun i =>
              Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
                (e.symm (k01, r)) (fun _ j => (e.symm (k01, r)).label j
                  ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j)) i)).eval.bind fun v =>
            ProbComp.eval (b2yLeakyDist k ℓ
              (v, fun i => Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
                (e.symm (k01, r)) (fun _ j => (e.symm (k01, r)).label j
                  ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j)) i))) =
        ((PMF.uniformOfFintype (BitString ℓ)).bind fun k01 =>
          (S (({1} : Finset (Fin 2)).restrict (b2yLeakyInput k))
            (({1} : Finset (Fin 2)).restrict fun i =>
              Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
                (e.symm (0, r)) (fun _ j => (e.symm (0, r)).label j
                  ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j)) i)).eval.bind fun v =>
            ProbComp.eval (b2yLeakyDist k ℓ
              (v, fun i => Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
                (e.symm (k01, r)) (fun _ j => (e.symm (k01, r)).label j
                  ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j)) i))) := by
      refine congrArg (PMF.uniformOfFintype (BitString ℓ)).bind (funext fun k01 => ?_)
      erw [hS_indep k01 r]
    erw [hS_rewrite]
    rw [PMF.bind_comm]
    refine Game.succProbability_bind_eq_of_support _ fun v _ => ?_
    refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
    have hev :
        ((PMF.uniformOfFintype (BitString ℓ)).bind fun k01 =>
          ProbComp.eval (b2yLeakyDist k ℓ (v, fun i =>
            Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
              (e.symm (k01, r)) (fun _ j => (e.symm (k01, r)).label j
                ((b2yLeakyInput k 0 + b2yLeakyInput k 1) j)) i))) =
          (PMF.uniformOfFintype (BitString ℓ)).bind (fun k01 =>
            PMF.pure (decide (((v ⟨1, by simp⟩).received.1 rfl).2.1 = k01))) :=
      congrArg (PMF.uniformOfFintype (BitString ℓ)).bind (funext fun k01 => by
        exact ProbComp.eval_pure _)
    rw [hev, PMF.bind_apply, tsum_eq_single (((v ⟨1, by simp⟩).received.1 rfl).2.1)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool]
    · intro k01 hk
      simp [Ne.symm hk]
  rw [semiHonestAdvantage, hreal, Game.advantage_pure_true, Game.failProbability_eq, hideal]

/-- No simulator achieves `< 1 - (2 ^ ℓ)⁻¹` concrete advantage against `b2yLeakyProtocol` at
coalition `{1}`. -/
theorem not_b2y_leakyOT_indistinguishableWithin_lt {Resource : Type*} (k ℓ : ℕ) (r₀ : Resource)
    {Within : ℕ → Resource → _ → Prop}
    (hWithin : Within 0 r₀ (fun _ => b2yLeakyDist k ℓ))
    (S : CoalitionSimulator _ (fun _ => BitString (k + 1)) _ (YaoPartyType (k + 1) (BitString ℓ))
      {1}) {ε : ℕ → Resource → ℝ≥0} (hε : ε 0 r₀ < 1 - ((2 : ℝ≥0) ^ ℓ)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (idealJoint (b2yFunctionality (k + 1) (BitString ℓ)) {1} S
          (b2yLeakyInput k) >>= D n))
        (fun D n => ((b2yLeakyProtocol k ℓ).realJoint noOracleWorld {1}
          (b2yLeakyInput k)).bind fun r => ProbComp.eval (D n r))
        Within ε := by
  intro hind
  have heq : semiHonestAdvantage (b2yLeakyProtocol k ℓ) noOracleWorld
      (b2yFunctionality (k + 1) (BitString ℓ)) {1} S (b2yLeakyInput k) (b2yLeakyDist k ℓ) ≤
      ε 0 r₀ :=
    hind 0 r₀ (fun _ => b2yLeakyDist k ℓ) hWithin
  rw [advantage_b2y_leakyOT_eq] at heq
  exact not_lt_of_ge heq hε

/-! #### 3b. Unmasked `r = 0` `B2A` break (0 correctness error, `1 - (2 ^ k)⁻¹` privacy break) -/

/-- Unmasked `B2A` protocol setting all random share masks to `0 : ZMod (2 ^ k)`. -/
@[expose] def unmaskedB2AProtocol (k : ℕ) :
    Protocol 2 (batchOTSpec k (ZMod (2 ^ k))) (b2aSchedule k) (fun _ => BitString k)
      (fun _ => Unit) (fun _ => ZMod (2 ^ k)) where
  sampleCoins _ := pure ()
  steps := Steps.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ())
    (parties := Function.Embedding.refl (Fin 2))
    (fun s => Fin.cases
      (motive := fun s => BitString k × Unit → (batchOTSpec k (ZMod (2 ^ k))).Query () s)
      (fun st j c => b2aBitOffer k j (st.1 j) 0 c) (fun _ st => st.1) s)
    (Steps.done fun s => Fin.cases
      (motive := fun s =>
        (BitString k × Unit) ×
          (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
            (Function.Embedding.refl (Fin 2))).Received s →
          ZMod (2 ^ k))
      (fun _ => 0) (fun j p => ∑ m : Fin k, p.2 j.succ rfl m) s)

/-- `unmaskedB2AProtocol k` executes deterministically with exact `0` correctness error: party `0`
outputs `0` and party `1` outputs `BitString.equivZModPow2 k (x 0 + x 1)`. -/
theorem evalWith_unmaskedB2AProtocol (k : ℕ) (x : (i : Fin 2) → BitString k) :
    (unmaskedB2AProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x =
      PMF.pure
        (fun i => ⟨x i, (),
          (Round.deliverOracle (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ())
            (Function.Embedding.refl (Fin 2))
            (batchOTAnswer fun s => Fin.cases
              (motive := fun s => (batchOTSpec k (ZMod (2 ^ k))).Query () s)
              (fun j c => b2aBitOffer k j (x 0 j) 0 c) (fun _ => x 1) s) i, ())⟩,
        fun i => Fin.cases (motive := fun _ => ZMod (2 ^ k))
          0 (fun _ => BitString.equivZModPow2 k (x 0 + x 1)) i) := by
  rw [Protocol.evalWith_eq]
  have hpi : OracleComp.pi (unmaskedB2AProtocol k).sampleCoins = pure (fun _ => ()) := by
    simp [unmaskedB2AProtocol, OracleComp.pi]
  rw [hpi, ProbComp.eval_pure, PMF.pure_bind]
  simp only [unmaskedB2AProtocol, Steps.evalWith_oracle, Steps.evalWith_done, batchOTWorld,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  apply congrArg PMF.pure
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    · rfl
    · have hc := b2a_correct k ⟨x 0, x 1⟩ (fun _ => 0)
      change ∑ j : Fin k, (0 : ZMod (2 ^ k)) + ∑ m : Fin k, b2aBitOffer k m (x 0 m) 0 (x 1 m) =
        BitString.equivZModPow2 k (x 0 + x 1) at hc
      change ∑ m : Fin k, b2aBitOffer k m (x 0 m) 0 (x 1 m) = BitString.equivZModPow2 k (x 0 + x 1)
      simpa only [Finset.sum_const_zero, zero_add] using hc

/-- Output-inspecting distinguisher checking whether party `0`'s `B2A` output equals `0`. -/
@[expose] def unmaskedB2ADist (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView (fun _ => BitString k) (fun _ => Unit) (b2aSchedule k) i) ×
      ((i : Fin 2) → ZMod (2 ^ k)) → ProbComp Bool :=
  fun res => pure (decide (res.2 0 = 0))

/-- **Exact `1 - (2 ^ k)⁻¹` privacy break for unmasked `B2A`:** despite `0` correctness error,
omitting the additive share mask causes every simulator `S` (even for `I = ∅`) to incur exact
advantage `1 - ((2 : ℝ≥0) ^ k)⁻¹`. -/
theorem advantage_unmaskedB2A_eq (k : ℕ) (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString k)
    (S : CoalitionSimulator (b2aSchedule k) (fun _ => BitString k) (fun _ => Unit)
      (fun _ => ZMod (2 ^ k)) I) :
    semiHonestAdvantage (unmaskedB2AProtocol k) (batchOTWorld k (ZMod (2 ^ k)))
      (b2aFunctionality k) I S x (unmaskedB2ADist k I) = 1 - ((2 : ℝ≥0) ^ k)⁻¹ := by
  have hreal :
      ((unmaskedB2AProtocol k).realJoint (batchOTWorld k (ZMod (2 ^ k))) I x).bind
          (fun r => ProbComp.eval (unmaskedB2ADist k I r)) = PMF.pure true := by
    rw [Protocol.realJoint, evalWith_unmaskedB2AProtocol, PMF.pure_map, PMF.pure_bind]
    simp [unmaskedB2ADist]
  have hideal :
      Game.succProbability (ProbComp.eval
        (idealJoint (b2aFunctionality k) I S x >>= unmaskedB2ADist k I)) =
        ((2 : ℝ≥0) ^ k)⁻¹ := by
    rw [ProbComp.eval_bind, idealJoint, b2aFunctionality, ProbComp.eval_bind,
      ProbComp.eval_sampleAdditiveShares_two]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_apply, unmaskedB2ADist]
    refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
    have hsub : ∀ u₀ : ZMod (2 ^ k),
        ((ProbComp.eval (S (I.restrict x) (I.restrict fun i : Fin 2 =>
          Fin.cases (motive := fun _ => ZMod (2 ^ k)) u₀
            (fun _ => BitString.equivZModPow2 k (x 0 + x 1) - u₀) i))).bind fun v =>
          (PMF.pure (v, fun i : Fin 2 => Fin.cases (motive := fun _ => ZMod (2 ^ k)) u₀
            (fun _ => BitString.equivZModPow2 k (x 0 + x 1) - u₀) i)).bind fun r =>
            PMF.pure (decide (r.2 0 = 0))) =
          PMF.pure (decide (u₀ = 0)) := fun u₀ => by
      have hbody :
          ∀ v : (i : I) → PartyView (fun _ => BitString k) (fun _ => Unit) (b2aSchedule k) i,
            ((PMF.pure (v, fun i : Fin 2 => Fin.cases (motive := fun _ => ZMod (2 ^ k)) u₀
              (fun _ => BitString.equivZModPow2 k (x 0 + x 1) - u₀) i)).bind fun r =>
              PMF.pure (decide (r.2 0 = 0))) = PMF.pure (decide (u₀ = 0)) := fun v => by
        rw [PMF.pure_bind]
        refine congrArg PMF.pure ?_
        by_cases hu : u₀ = 0 <;> simp [hu]
      exact (congrArg _ (funext hbody)).trans (PMF.bind_const _ _)
    rw [congrArg (PMF.uniformOfFintype (ZMod (2 ^ k))).bind (funext hsub)]
    rw [PMF.bind_apply, tsum_eq_single (0 : ZMod (2 ^ k))]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro s₁ hs₁
      simp [PMF.pure_apply, hs₁]
  rw [semiHonestAdvantage, hreal, Game.advantage_pure_true, Game.failProbability_eq, hideal]

/-- No simulator achieves `< 1 - (2 ^ k)⁻¹` advantage against `unmaskedB2AProtocol k` (even for
coalition `∅`). -/
theorem not_unmaskedB2A_indistinguishableWithin_lt {Resource : Type*} (k : ℕ) (r₀ : Resource)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString k)
    {Within : ℕ → Resource → _ → Prop}
    (hWithin : Within 0 r₀ (fun _ => unmaskedB2ADist k I))
    (S : CoalitionSimulator (b2aSchedule k) (fun _ => BitString k) (fun _ => Unit)
      (fun _ => ZMod (2 ^ k)) I)
    {ε : ℕ → Resource → ℝ≥0} (hε : ε 0 r₀ < 1 - ((2 : ℝ≥0) ^ k)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (idealJoint (b2aFunctionality k) I S x >>= D n))
        (fun D n => ((unmaskedB2AProtocol k).realJoint (batchOTWorld k (ZMod (2 ^ k))) I x).bind
          fun r => ProbComp.eval (D n r))
        Within ε := by
  intro hind
  have heq : semiHonestAdvantage (unmaskedB2AProtocol k) (batchOTWorld k (ZMod (2 ^ k)))
      (b2aFunctionality k) I S x (unmaskedB2ADist k I) ≤ ε 0 r₀ :=
    hind 0 r₀ (fun _ => unmaskedB2ADist k I) hWithin
  rw [advantage_unmaskedB2A_eq] at heq
  exact not_lt_of_ge heq hε

/-! #### 3c. Noisy zeroed OT world matching the `CloseTo` perturbation bound -/

/-- Bernoulli `a / (b + 1)` boolean coin inside `ProbComp`. -/
@[expose] noncomputable def bernoulliNat (a b : ℕ) : ProbComp Bool :=
  (fun u : Fin (b + 1) => decide (u.val < a)) <$> ProbComp.unifFin b

private theorem eval_bernoulliNat_true (a b : ℕ) (hab : a ≤ b + 1) :
    (ProbComp.eval (bernoulliNat a b)) true = (a : ℝ≥0∞) / (b + 1) := by
  rw [bernoulliNat, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply]
  have hcard : (Finset.univ.filter fun u : Fin (b + 1) => u.val < a).card = a := by
    have hset : Finset.univ.filter (fun u : Fin (b + 1) => u.val < a) =
        (Finset.range a).attach.map ⟨fun ⟨m, hm⟩ => ⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm)
          hab⟩, fun ⟨m₁, _⟩ ⟨m₂, _⟩ h => by cases h; rfl⟩ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun hu => ⟨u.val, hu, rfl⟩, fun ⟨m, hm, hm'⟩ => hm' ▸ hm⟩
    rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [tsum_eq_sum (s := Finset.univ.filter fun u : Fin (b + 1) => u.val < a)]
  · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hterm : ∀ x ∈ Finset.univ.filter (fun u : Fin (b + 1) => u.val < a),
        (if true = decide (x.val < a) then ((b : ℝ≥0∞) + 1)⁻¹ else 0) =
          ((b : ℝ≥0∞) + 1)⁻¹ := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
    simp [hu]

private theorem eval_bernoulliNat_false (a b : ℕ) (hab : a ≤ b + 1) :
    (ProbComp.eval (bernoulliNat a b)) false = 1 - (a : ℝ≥0∞) / (b + 1) := by
  have hsum := (ProbComp.eval (bernoulliNat a b)).tsum_coe
  rw [tsum_bool] at hsum
  have hle : (ProbComp.eval (bernoulliNat a b)) true ≠ ⊤ := by
    rw [eval_bernoulliNat_true a b hab]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top a) (by positivity)
  rw [← eval_bernoulliNat_true a b hab]
  exact ENNReal.eq_sub_of_add_eq hle hsum

/-- Perturbed `batchOTSpec k M` world returning `0` with probability `a / (b + 1)` and
`batchOTAnswer` with probability `1 - a / (b + 1)`. -/
@[expose] noncomputable def noisyZeroBatchOTWorld (k : ℕ) (M : Type) [Zero M]
    (a b : ℕ) : MultiOracleWorld (batchOTSpec k M) :=
  fun _ q => do
    let fail ← bernoulliNat a b
    pure (if fail then
      fun s => Fin.cases (motive := fun s => (batchOTSpec k M).Answer () s)
        () (fun _ _ => (0 : M)) s
    else batchOTAnswer q)

/-- `noisyZeroBatchOTWorld k M a b` (`a ≤ b + 1`) lies within statistical distance `a / (b + 1)`
of `batchOTWorld k M`. -/
theorem closeTo_batchOTWorld_noisyZero (k : ℕ) (M : Type) [Zero M] (a b : ℕ) (hab : a ≤ b + 1)
    (q : (s : Fin 2) → (batchOTSpec k M).Query () s) :
    CloseTo (ProbComp.eval (batchOTWorld k M () q))
      (ProbComp.eval (noisyZeroBatchOTWorld k M a b () q)) ((a : ℝ≥0∞) / (b + 1)) := by
  refine (CloseTo.of_one_sub_mul_le fun ans => ?_).symm
  dsimp only [batchOTWorld]
  rw [ProbComp.eval_pure]
  by_cases hans : ans = batchOTAnswer q
  · subst hans
    rw [PMF.pure_apply_self, mul_one, noisyZeroBatchOTWorld, ProbComp.eval_bind, PMF.bind_apply,
      tsum_bool]
    refine le_trans (le_of_eq (eval_bernoulliNat_false a b hab).symm) ?_
    have hfalse1 : (ProbComp.eval (bernoulliNat a b)) false * 1 =
        (ProbComp.eval (bernoulliNat a b)) false *
          (ProbComp.eval (pure (if false = true then
            fun s => Fin.cases (motive := fun s => (batchOTSpec k M).Answer () s)
              () (fun _ _ => (0 : M)) s
          else batchOTAnswer q))) (batchOTAnswer q) := by
      simp [ProbComp.eval_pure]
    rw [mul_one] at hfalse1
    exact hfalse1.le.trans (le_add_of_nonneg_right bot_le)
  · simp [PMF.pure_apply, hans]

/-- Distinguisher checking whether `b2aProtocol`'s additive shares fail to reconstruct `0`. -/
@[expose] def b2aNoisyDist (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (b2aSchedule k) i) × ((i : Fin 2) → ZMod (2 ^ k)) → ProbComp Bool :=
  fun res => pure (decide (res.2 0 + res.2 1 ≠ 0))

private theorem map_sum_uniformOfFintype_zmod (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map (fun r => ∑ j : Fin k, r j) =
      PMF.uniformOfFintype (ZMod (2 ^ k)) := by
  cases k with
  | zero =>
    have huniq : Unique (ZMod (2 ^ 0)) := ⟨⟨0⟩, fun x => Fin.eq_zero x⟩
    ext z
    rw [PMF.map_apply, tsum_eq_single (fun _ => 0)]
    · simp [PMF.uniformOfFintype_apply, Subsingleton.elim z 0]
    · intro f hf
      exact absurd (Subsingleton.elim f _) hf
  | succ k' =>
    let e : (Fin (k' + 1) → ZMod (2 ^ (k' + 1))) ≃
        ZMod (2 ^ (k' + 1)) × (Fin k' → ZMod (2 ^ (k' + 1))) :=
      { toFun r := (∑ j, r j, fun j => r j.succ)
        invFun p := Fin.cons (p.1 - ∑ j : Fin k', p.2 j) p.2
        left_inv r := by
          ext j
          cases j using Fin.cases with
          | zero => simp [Fin.sum_univ_succ]
          | succ j' => rfl
        right_inv p := by
          refine Prod.ext ?_ (funext fun j => rfl)
          simp [Fin.sum_univ_succ] }
    have hcomp : (fun r : Fin (k' + 1) → ZMod (2 ^ (k' + 1)) => ∑ j, r j) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]

/-- **Exact `(a / (b + 1)) * (1 - (2 ^ k)⁻¹)` advantage in `noisyZeroBatchOTWorld`:** on zero
inputs `fun _ _ => false`, `b2aProtocol k` with `noisyZeroBatchOTWorld k _ a b` produces nonzero-sum
failure against every simulator `S` with exact advantage
`((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹)`. -/
theorem advantage_b2a_noisyZero_eq (k a b : ℕ) (hab : a ≤ b + 1) (I : Finset (Fin 2))
    (S : CoalitionSimulator (b2aSchedule k) (fun _ => BitString k)
      (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) I) :
    semiHonestAdvantage (b2aProtocol k) (noisyZeroBatchOTWorld k (ZMod (2 ^ k)) a b)
      (b2aFunctionality k) I S (fun _ _ => false) (b2aNoisyDist k I) =
      ((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹) := by
  have hideal :
      ProbComp.eval (idealJoint (b2aFunctionality k) I S (fun _ _ => false) >>= b2aNoisyDist k I) =
        PMF.pure false := by
    rw [ProbComp.eval_bind, idealJoint, b2aFunctionality, ProbComp.eval_bind]
    have hzero : BitString.equivZModPow2 k (0 : BitString k) = 0 := by
      simp [BitString.equivZModPow2_eq_sum]
    have hadd0 : (fun (_ : Fin 2) (_ : Fin k) => false) 0 +
        (fun (_ : Fin 2) (_ : Fin k) => false) 1 = (0 : BitString k) := by
      rw [show (fun _ : Fin k => false) = (0 : BitString k) from rfl, zero_add]
    rw [hadd0, hzero, ProbComp.eval_sampleAdditiveShares_two]
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_apply, PMF.pure_bind, b2aNoisyDist, h1, Fin.cases_zero, Fin.cases_succ]
    have hadd : ∀ s₁ : ZMod (2 ^ k), (s₁ + (0 - s₁) ≠ 0) ↔ False := fun s₁ => by
      simp [zero_sub, add_neg_cancel]
    simp only [hadd, decide_false, PMF.bind_const]
  have hreal :
      Game.succProbability
        (((b2aProtocol k).realJoint (noisyZeroBatchOTWorld k (ZMod (2 ^ k)) a b) I
          (fun _ _ => false)).bind fun r => ProbComp.eval (b2aNoisyDist k I r)) =
        ((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹) := by
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [Protocol.realJoint, Protocol.evalWith_eq, b2aProtocol, eval_pi_sampleTwoPartyCoins,
      PMF.map_bind, PMF.bind_map, PMF.bind_bind]
    simp only [Steps.evalWith_oracle, Steps.evalWith_done, noisyZeroBatchOTWorld,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_apply, Protocol.outputOfView, Steps.outputAt,
      b2aNoisyDist]
    dsimp only [Prod.map, Protocol.outputOfView, Steps.outputAt, twoPartyCoinsOf, batchOTAnswer,
      Function.Embedding.refl, Function.Embedding.coeFn_mk, id_eq]
    rw [PMF.bind_comm]
    have hfalse : ∀ r : Fin k → ZMod (2 ^ k),
        decide ((∑ j : Fin k, r j) + ∑ m : Fin k, b2aBitOffer k m false (r m) false ≠ 0) =
          false := fun r => decide_eq_false (by
      have hc := b2a_correct k ⟨fun _ => false, fun _ => false⟩ r
      change (∑ j, r j) + ∑ m, b2aBitOffer k m false (r m) false =
        BitString.equivZModPow2 k ((fun _ : Fin k => false) + fun _ => false) at hc
      have h0 : BitString.equivZModPow2 k ((fun _ : Fin k => false) + fun _ => false) = 0 := by
        rw [show (fun _ : Fin k => false) = (0 : BitString k) from rfl, zero_add]
        simp [BitString.equivZModPow2_eq_sum]
      exact not_not.mpr (hc.trans h0))
    rw [Game.succProbability, PMF.bind_apply, tsum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true,
      eval_bernoulliNat_true a b hab, eval_bernoulliNat_false a b hab]
    have hfalse_branch :
        ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
          PMF.pure (decide ((∑ j : Fin k, r j) +
            ∑ m : Fin k, b2aBitOffer k m false (r m) false ≠ 0))) true = 0 := by
      simp only [hfalse, PMF.bind_const, PMF.pure_apply]
      simp
    have hsum :
        ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
          PMF.pure (decide ((∑ j : Fin k, r j) + 0 ≠ 0))) true =
          1 - ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      have hmap :
          ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
            PMF.pure (decide ((∑ j : Fin k, r j) + 0 ≠ 0))) =
            (PMF.uniformOfFintype (ZMod (2 ^ k))).map fun z => decide (z ≠ 0) := by
        simp only [add_zero]
        rw [show (fun r : Fin k → ZMod (2 ^ k) => PMF.pure (decide (∑ j : Fin k, r j ≠ 0))) =
            PMF.pure ∘ (fun z => decide (z ≠ 0)) ∘ (fun r : Fin k → ZMod (2 ^ k) => ∑ j, r j)
            from rfl,
          PMF.bind_pure_comp, ← PMF.map_comp, map_sum_uniformOfFintype_zmod k]
      rw [hmap]
      have hcompl :
          ((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun z => decide (z ≠ 0)) false =
            ((2 : ℝ≥0∞) ^ k)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single (0 : ZMod (2 ^ k))]
        · simp [PMF.uniformOfFintype_apply, ZMod.card]
        · intro z hz
          simp [hz]
      have htot := ((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun z => decide (z ≠ 0)).tsum_coe
      rw [tsum_bool, add_comm] at htot
      have hne : ((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun z => decide (z ≠ 0)) false ≠ ⊤ := by
        rw [hcompl]
        exact ENNReal.inv_ne_top.mpr (by positivity)
      rw [hcompl] at htot hne
      exact ENNReal.eq_sub_of_add_eq hne htot
    have htrue_branch :
        ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
          PMF.pure (decide ((∑ j : Fin k, r j) + ∑ x : Fin k, (0 : ZMod (2 ^ k)) ≠ 0))) true =
          1 - ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      simpa [Finset.sum_const_zero] using hsum
    change ((1 - (a : ℝ≥0∞) / (b + 1)) *
        ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
          PMF.pure (decide ((∑ j : Fin k, r j) +
            ∑ m : Fin k, b2aBitOffer k m false (r m) false ≠ 0))) true +
        (a : ℝ≥0∞) / (b + 1) *
        ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
          PMF.pure (decide ((∑ j : Fin k, r j) + ∑ _ : Fin k, (0 : ZMod (2 ^ k)) ≠ 0))) true
      ).toNNReal = ((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹)
    rw [hfalse_branch, htrue_branch, mul_zero, zero_add]
    have hcast :
        ((((a : ℝ≥0) / (b + 1) * (1 - ((2 : ℝ≥0) ^ k)⁻¹)) : ℝ≥0) : ℝ≥0∞) =
          (a : ℝ≥0∞) / ((b : ℝ≥0∞) + 1) * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) := by
      rw [ENNReal.coe_mul, ENNReal.coe_div (by positivity : ((b : ℝ≥0) + 1) ≠ 0),
        ENNReal.coe_sub, ENNReal.coe_inv (by positivity : ((2 : ℝ≥0) ^ k) ≠ 0)]
      push_cast
      rfl
    rw [← hcast, ENNReal.toNNReal_coe]
  rw [semiHonestAdvantage, hideal, Game.advantage_comm, Game.advantage_pure_false, hreal]

/-! #### 3d. Corrupted `YShare` colour-bit (`flipYShareBit0`) sharpness -/

/-- Flipping party `1`'s active colour bit at wire `0` of a `YShare (k + 1) L`. -/
@[expose] def flipYShareBit0 {k : ℕ} {L : Type} (sh : YShare (k + 1) L) : YShare (k + 1) L where
  garbler := sh.garbler
  active j := if j = 0 then ((sh.active 0).1, !(sh.active 0).2) else sh.active j

/-- Flipping party `1`'s active colour bit at wire `0` violates `YShare.Valid` and forces
`y2bProtocol` to reconstruct the wrong bit at wire `0` with probability `1`. -/
theorem y2b_flipYShareBit0_error {k : ℕ} {L : Type} (secret : BitString (k + 1))
    (sh : YShare (k + 1) L) (hval : sh.Valid secret) :
    ¬ (flipYShareBit0 sh).Valid secret ∧
      ((y2bProtocol (k + 1) L).evalWith noOracleWorld
          (Fin.cases (motive := fun i => YaoPartyType (k + 1) L i) sh.garbler
            (fun _ => (flipYShareBit0 sh).active))).map
          (fun res => decide (res.2 0 + res.2 1 = secret)) =
        PMF.pure false := by
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hval 0
    simp only [flipYShareBit0, ↓reduceIte] at h0
    rw [h1] at h0
    exact (Bool.not_eq_self _).mp (congrArg Prod.snd h0)
  · rw [Protocol.evalWith_eq]
    have hpi : OracleComp.pi (y2bProtocol (k + 1) L).sampleCoins = pure (fun _ => ()) := by
      simp [y2bProtocol, OracleComp.pi]
    rw [hpi, ProbComp.eval_pure, PMF.pure_bind]
    simp only [y2bProtocol, Steps.evalWith_done, PMF.pure_map, y2bLocalMap]
    refine congrArg PMF.pure (decide_eq_false fun heq => ?_)
    have h0 := congrFun heq 0
    have hv0 := hval 0
    have hcol : (flipYShareBit0 sh).active 0 = ((sh.active 0).1, !(sh.active 0).2) := by
      simp [flipYShareBit0]
    change sh.garbler.perm 0 + ((flipYShareBit0 sh).active 0).2 = secret 0 at h0
    rw [hcol, hv0, YGarblerShare.label] at h0
    dsimp only at h0
    revert h0
    cases sh.garbler.perm 0 <;> cases secret 0 <;> decide

end Cslib.Crypto.Protocols.MPC.ABY
