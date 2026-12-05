/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security and Attacks for Multi-Gate SPDZ Online Evaluation

Resource-indexed concrete privacy (`Game.IndistinguishableWithin`), `MACCheck` soundness
(`Game.SuccWithin`), and sharpness/counterexample breaks for
`CslibFrontier/Crypto/Protocols/MPC/SPDZCircuit.lean`:

1. **Concrete `0`-error online simulation and mask uniformity:**
   `spdzOnlineRealGame` vs. `spdzOnlineSimGame` achieves exact `0`-error
   `Game.IndistinguishableWithin` for any proper coalition `I ≠ Finset.univ`
   (`indistinguishableWithin_spdzOnlineGame`), and `openedMasksRealGame` achieves exact `0`-error
   indistinguishability from uniform `(ProgramMulGate C.program → ZMod q × ZMod q)`
   (`indistinguishableWithin_openedMasks`, `indistinguishableWithin_openedMasks_inputs`) over
   arbitrary `{Within}`.
2. **Concrete `1 / q` and `2 / q` `MACCheck` soundness bounds:**
   `succWithin_spdzLinearCombZeroGame` and `succWithin_spdzMacKeyGuessGame` establish exact `1 / q`
   bounds for linear-combination annihilation and nonzero-combination key guessing, while
   `succWithin_spdzMacCheckSoundGame` and `succWithin_spdzMacCheckAdvGame` lift
   `eval_macCheckSoundness_circuit_le` and `eval_macCheckSoundnessAdvGame_le` to `2 / q` concrete
   `Game.SuccWithin` over arbitrary `{Within}`.
3. **Concrete sharpness breaks (MAC forgery, triple reuse, mask/coalition leakage):**
   - `zeroShiftMacAdversary` wins `spdzMacCheckSoundGame` with exact probability
     `1 - (1 - (q : ℝ≥0)⁻¹) ^ 2` (`≥ (q : ℝ≥0)⁻¹`), refuting every bound below it;
   - `spdzKnownKeyMacForgeGame` (`spdzKeyForgeAdversary`) wins with exact probability `1` when the
     global MAC key `alpha` is known;
   - `spdzReuseTripleGame` + `reuseDiffDistinguisher` achieves exact advantage `1` when reusing a
     single Beaver triple across two multiplications;
   - `spdzFullCoalitionOnlineGame` + `fullCoalitionMaskDistinguisher` recovers secret left inputs
     with exact advantage `1` when `I = Finset.univ`, and `detZeroTripleOnlineGame` leaks left
     inputs with advantage `1` even for empty coalitions `I = ∅`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineRealGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineSimGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzFullCoalitionOnlineGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.openedMasksRealGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.openedMasksIdealGame`: concrete online-phase and opened-mask
  indistinguishability games.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzLinearCombZeroGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacKeyGuessGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacCheckSoundGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacCheckAdvGame`: concrete `MACCheck` soundness games.
* `Cslib.Crypto.Protocols.MPC.SPDZ.zeroShiftMacAdversary`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzKeyForgeAdversary`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.reuseDiffDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.fullCoalitionMaskDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.detZeroTripleDistinguisher`: explicit MAC-forgery,
  triple-reuse, and mask/coalition leakage distinguishers and adversaries.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.indistinguishableWithin_spdzOnlineGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.indistinguishableWithin_openedMasks`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.indistinguishableWithin_openedMasks_inputs`: exact `0`-error
  concrete simulation and mask-uniformity guarantees over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.succWithin_spdzLinearCombZeroGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.succWithin_spdzMacKeyGuessGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.succWithin_spdzMacCheckSoundGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.succWithin_spdzMacCheckAdvGame`: concrete `1 / q` and `2 / q`
  `Game.SuccWithin` bounds over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.not_succWithin_spdzMacCheckSoundGame_zeroShift`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.not_succWithin_spdzKnownKeyMacForgeGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.not_indistinguishableWithin_spdzReuseTripleGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.not_indistinguishableWithin_spdzOnline_fullCoalition`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.not_indistinguishableWithin_detZeroTriple`: exact sharpness
  refutations over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open scoped ENNReal NNReal

section Helpers

private theorem succProbability_le_of_ennreal {g : Game} {ε : ℝ≥0}
    (h : g true ≤ (ε : ℝ≥0∞)) :
    Game.succProbability g ≤ ε :=
  (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe _)

private theorem eval_pmf_false_eq_one_sub {g : Game} :
    g false = 1 - g true := by
  have hsum := PMF.tsum_coe g
  rw [tsum_fintype, Fintype.sum_bool, add_comm] at hsum
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top g true) hsum

end Helpers

section OnlinePrivacy

/-- Concrete real online-phase transcript distinguishing game for circuit `C`, coalition `I`, key
`alpha`, and secret-shared inputs `inputs`. -/
@[expose] noncomputable def spdzOnlineRealGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m)
    (D : AuthCircuitOnlineView C I → ProbComp Bool) (_n : ℕ) : Game :=
  (ProbComp.eval (spdzOnlineReal C I alpha inputs)).bind fun v => ProbComp.eval (D v)

/-- Concrete simulated online-phase transcript distinguishing game receiving only corrupt input
shares and true circuit output. -/
@[expose] noncomputable def spdzOnlineSimGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (D : AuthCircuitOnlineView C I → ProbComp Bool) (_n : ℕ) : Game :=
  (ProbComp.eval (spdzOnlineSim C I (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
    (C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)))).bind fun v =>
      ProbComp.eval (D v)

/-- **Concrete `0`-error SPDZ online simulation privacy**: for any proper coalition
`I ≠ Finset.univ`, `spdzOnlineRealGame` and `spdzOnlineSimGame` are concretely indistinguishable
with error `0` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_spdzOnlineGame {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    {Resource : Type*}
    (Within : ℕ → Resource → (AuthCircuitOnlineView C I → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (spdzOnlineRealGame C I alpha inputs)
      (spdzOnlineSimGame C I inputs) Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [spdzOnlineRealGame, spdzOnlineSimGame, eval_spdzOnlineReal_eq_sim C I hI alpha inputs]
  exact (Game.advantage_self _).le

/-- Concrete real game exposing the full vector of opened Beaver masks
`evalAuthCircuit.openedMasks`. -/
@[expose] noncomputable def openedMasksRealGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m)
    (D : (ProgramMulGate C.program → ZMod q × ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  (ProbComp.eval (do
    let triples ← sampleCircuitTriples q m C alpha
    return (evalAuthCircuit C inputs triples).openedMasks)).bind fun ms => ProbComp.eval (D ms)

/-- Concrete ideal uniform opened-masks game over `(ProgramMulGate C.program → ZMod q × ZMod q)`.
-/
@[expose] noncomputable def openedMasksIdealGame {q inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (D : (ProgramMulGate C.program → ZMod q × ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (ProgramMulGate C.program → ZMod q × ZMod q)).bind fun ms =>
    ProbComp.eval (D ms)

/-- **Concrete `0`-error opened-mask uniformity**: opened multiplication masks are concretely
indistinguishable from uniform with error `0` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_openedMasks {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((ProgramMulGate C.program → ZMod q × ZMod q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (openedMasksRealGame C alpha inputs)
      (openedMasksIdealGame C) Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [openedMasksRealGame, openedMasksIdealGame, eval_openedMasks_eq_uniform C alpha inputs]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error input independence of opened masks**: any two input tuples produce
`0`-indistinguishable opened mask distributions over arbitrary `{Within}`. -/
theorem indistinguishableWithin_openedMasks_inputs {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha₁ alpha₂ : ZMod q) (inputs₁ inputs₂ : Fin inCount → AuthShare q m)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((ProgramMulGate C.program → ZMod q × ZMod q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (openedMasksRealGame C alpha₁ inputs₁)
      (openedMasksRealGame C alpha₂ inputs₂) Within (fun _ _ => 0) := by
  simpa using (indistinguishableWithin_openedMasks C alpha₁ inputs₁ Within).trans
    (indistinguishableWithin_openedMasks C alpha₂ inputs₂ Within).symm

end OnlinePrivacy

section MacCheckSoundness

/-- Concrete Stage-1 linear-combination annihilation game for tampered circuit openings. -/
@[expose] noncomputable def spdzLinearCombZeroGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (_A : Unit) (_n : ℕ) : Game :=
  ProbComp.eval (linearCombZeroGame q (circuitBatchLen C)
    (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts)))

/-- **Concrete `1 / q` Stage-1 batch annihilation bound**: when triples multiply correctly and an
opened output disagrees with `C.eval`, random weights annihilate the batch error with probability
at most `(q : ℝ≥0)⁻¹` over arbitrary `{Within}`. -/
theorem succWithin_spdzLinearCombZeroGame {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (spdzLinearCombZeroGame C inputs triples mulShifts outShifts) Within
      (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro _ _ _ _
  have herr := circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts
    htriples hne
  exact succProbability_le_of_ennreal <| by
    simpa [spdzLinearCombZeroGame] using (eval_linearCombZeroGame_eq herr).le

/-- Concrete Stage-2 MAC-key guessing game for nonzero `L = ∑ e_l * err_l ≠ 0`. -/
@[expose] noncomputable def spdzMacKeyGuessGame (q : ℕ) [NeZero q] (L : ZMod q)
    (A : ZMod q) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun alpha => decide (alpha * L = A)

/-- **Concrete exact `1 / q` MAC-key guessing bound**: for any nonzero `L ≠ 0`, `A` satisfies
`alpha * L = A` with exact probability `(q : ℝ≥0)⁻¹`. -/
theorem succProbability_spdzMacKeyGuessGame_eq {q : ℕ} [Fact (Nat.Prime q)]
    {L : ZMod q} (hL : L ≠ 0) (A : ZMod q) (n : ℕ) :
    Game.succProbability (spdzMacKeyGuessGame q L A n) = (q : ℝ≥0)⁻¹ := by
  have h := eval_macKey_guess_eq hL A
  change ((spdzMacKeyGuessGame q L A n) true).toNNReal = (q : ℝ≥0)⁻¹
  rw [spdzMacKeyGuessGame, h, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Concrete `1 / q` MAC-key guessing `Game.SuccWithin` bound** over arbitrary `{Within}`. -/
theorem succWithin_spdzMacKeyGuessGame {q : ℕ} [Fact (Nat.Prime q)]
    {L : ZMod q} (hL : L ≠ 0) {Resource : Type*} (Within : ℕ → Resource → ZMod q → Prop) :
    Game.SuccWithin (spdzMacKeyGuessGame q L) Within (fun _ _ => (q : ℝ≥0)⁻¹) :=
  fun n _ A _ => (succProbability_spdzMacKeyGuessGame_eq hL A n).le

/-- Concrete adaptive-shift `MACCheck` cheating game for tampered circuit evaluation. -/
@[expose] noncomputable def spdzMacCheckSoundGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) (_n : ℕ) : Game :=
  ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
    (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts)) deltaShift)

/-- **Concrete `2 / q` circuit `MACCheck` soundness**: for prime `q`, any cheating additive shift
producing a false output opening satisfies the `MACCheck` cheating equation with probability at most
`2 / q` over arbitrary `{Within}`. -/
theorem succWithin_spdzMacCheckSoundGame {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    {Resource : Type*}
    (Within : ℕ → Resource → ((Fin (circuitBatchLen C) → ZMod q) → ZMod q) → Prop) :
    Game.SuccWithin (spdzMacCheckSoundGame C inputs triples mulShifts outShifts) Within
      (fun _ _ => (2 : ℝ≥0) / q) := by
  intro _ _ deltaShift _
  refine succProbability_le_of_ennreal ?_
  have h := eval_macCheckSoundness_circuit_le C inputs triples mulShifts outShifts htriples hne
    deltaShift
  refine h.trans_eq ?_
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero)]
  simp

/-- Stateful randomized-adversary concrete `MACCheck` cheating game
(`SPDZ.macCheckSoundnessAdvGame`). -/
@[expose] noncomputable def spdzMacCheckAdvGame (q T : ℕ) [NeZero q]
    {S : Type} (adv : ProbComp S)
    (A : (S → Fin T → ZMod q) × (S → (Fin T → ZMod q) → ZMod q)) (_n : ℕ) : Game :=
  ProbComp.eval (macCheckSoundnessAdvGame q T adv A.1 A.2)

/-- **Concrete `2 / q` stateful randomized-adversary `MACCheck` soundness** over arbitrary
`{Within}`. -/
theorem succWithin_spdzMacCheckAdvGame (q T : ℕ) [Fact (Nat.Prime q)] {S : Type}
    (adv : ProbComp S) {Resource : Type*}
    (Within : ℕ → Resource →
      ((S → Fin T → ZMod q) × (S → (Fin T → ZMod q) → ZMod q)) → Prop) :
    Game.SuccWithin (spdzMacCheckAdvGame q T adv) Within (fun _ _ => (2 : ℝ≥0) / q) := by
  intro _ _ A _
  refine succProbability_le_of_ennreal ?_
  refine (eval_macCheckSoundnessAdvGame_le adv A.1 A.2).trans_eq ?_
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero)]
  simp

end MacCheckSoundness

section Attacks

/-- Explicit static zero-shift MAC adversary (`deltaShift _ = 0`). -/
@[expose] def zeroShiftMacAdversary (T q : ℕ) : (Fin T → ZMod q) → ZMod q :=
  fun _ => 0

private theorem eval_linearComb_eq_zero_false {q T : ℕ} [Fact (Nat.Prime q)]
    {err : Fin T → ZMod q} (herr : err ≠ 0) :
    ((PMF.uniformOfFintype (Fin T → ZMod q)).bind fun e =>
        PMF.pure (decide (linearCombAddHom err e = 0))) false = 1 - (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp herr
  have hlcz_true :
      ((PMF.uniformOfFintype (Fin T → ZMod q)).bind fun e =>
          PMF.pure (decide (linearCombAddHom err e = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    change ((PMF.uniformOfFintype (Fin T → ZMod q)).map
        fun e => decide (linearCombAddHom err e = 0)) true = (q : ℝ≥0∞)⁻¹
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun e : Fin T → ZMod q => decide (linearCombAddHom err e = 0)) ⁻¹' {true} =
        {e : Fin T → ZMod q | ∑ l, e l * err l = 0} :=
      Set.ext fun e => by simp [linearCombAddHom_apply]
    rw [hpre, toOuterMeasure_uniform_linearComb_eq_zero hl₀, ZMod.card, one_div]
  rw [eval_pmf_false_eq_one_sub, hlcz_true]

private theorem macCheckSoundnessGame_zeroShift_false {q T : ℕ} [Fact (Nat.Prime q)]
    {err : Fin T → ZMod q} (herr : err ≠ 0) :
    (ProbComp.eval (macCheckSoundnessGame q T err (zeroShiftMacAdversary T q))) false =
      (1 - (q : ℝ≥0∞)⁻¹) * (1 - (q : ℝ≥0∞)⁻¹) := by
  have hlcz_false := eval_linearComb_eq_zero_false herr
  unfold macCheckSoundnessGame zeroShiftMacAdversary
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply]
  have hrow : ∀ alpha : ZMod q,
      (∑' e : Fin T → ZMod q, (PMF.uniformOfFintype (Fin T → ZMod q)) e *
          (PMF.pure (decide (alpha * linearCombAddHom err e = 0))) false) =
        if alpha = 0 then 0 else 1 - (q : ℝ≥0∞)⁻¹ := by
    intro alpha
    by_cases ha : alpha = 0
    · simp [ha]
    · have hfn :
          (fun e : Fin T → ZMod q => decide (alpha * linearCombAddHom err e = 0)) =
            fun e => decide (linearCombAddHom err e = 0) :=
        funext fun e => decide_eq_decide.mpr (mul_eq_zero.trans (or_iff_right ha))
      simp only [ha, ↓reduceIte]
      rw [← PMF.bind_apply]
      have hbind :
          (PMF.uniformOfFintype (Fin T → ZMod q)).bind
              (fun e => PMF.pure (decide (alpha * linearCombAddHom err e = 0))) =
            (PMF.uniformOfFintype (Fin T → ZMod q)).bind
              (fun e => PMF.pure (decide (linearCombAddHom err e = 0))) :=
        congrArg _ (funext fun e => congrArg PMF.pure (congrFun hfn e))
      exact (congrFun (congrArg DFunLike.coe hbind) false).trans hlcz_false
  have houter :
      (∑' alpha : ZMod q, (PMF.uniformOfFintype (ZMod q)) alpha *
          if alpha = 0 then (0 : ℝ≥0∞) else 1 - (q : ℝ≥0∞)⁻¹) =
        (∑' alpha : ZMod q, (PMF.uniformOfFintype (ZMod q)) alpha *
          (PMF.pure (decide (alpha = 0))) false) * (1 - (q : ℝ≥0∞)⁻¹) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun alpha => ?_
    by_cases ha : alpha = 0
    · simp [ha]
    · simp [ha]
  have halpha0 :
      (∑' alpha : ZMod q, (PMF.uniformOfFintype (ZMod q)) alpha *
          (PMF.pure (decide (alpha = 0))) false) = 1 - (q : ℝ≥0∞)⁻¹ := by
    have htrue :
        ((PMF.uniformOfFintype (ZMod q)).bind fun alpha => PMF.pure (decide (alpha = 0))) true =
          (q : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply, tsum_eq_single (0 : ZMod q) fun alpha ha => by simp [ha]]
      simp [PMF.uniformOfFintype_apply, ZMod.card]
    have hf := eval_pmf_false_eq_one_sub
      (g := (PMF.uniformOfFintype (ZMod q)).bind fun alpha => PMF.pure (decide (alpha = 0)))
    rw [htrue] at hf
    simpa [PMF.bind_apply] using hf
  simp_rw [hrow, houter, halpha0]

/-- **Sharp `1 - (1 - 1/q)²` MAC-forgery probability (`zeroShiftMacAdversary`)**: even against
nonzero circuit cheating errors, choosing zero shift wins `spdzMacCheckSoundGame` with exact
probability `1 - (1 - (q : ℝ≥0)⁻¹) ^ 2` (strictly above `1 / q` for prime `q`). -/
theorem succProbability_spdzMacCheckSoundGame_zeroShift {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (n : ℕ) :
    Game.succProbability (spdzMacCheckSoundGame C inputs triples mulShifts outShifts
        (zeroShiftMacAdversary (circuitBatchLen C) q) n) =
      1 - (1 - (q : ℝ≥0)⁻¹) ^ 2 := by
  have herr := circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts
    htriples hne
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  have hfalse :
      (spdzMacCheckSoundGame C inputs triples mulShifts outShifts
        (zeroShiftMacAdversary (circuitBatchLen C) q) n) false =
        (((1 - (q : ℝ≥0)⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [spdzMacCheckSoundGame, macCheckSoundnessGame_zeroShift_false herr, ← sq, ENNReal.coe_pow,
      ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv hq0, ENNReal.coe_natCast]
  have htrue :
      (spdzMacCheckSoundGame C inputs triples mulShifts outShifts
        (zeroShiftMacAdversary (circuitBatchLen C) q) n) true =
        ((1 - (1 - (q : ℝ≥0)⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    have hsum := PMF.tsum_coe (spdzMacCheckSoundGame C inputs triples mulShifts outShifts
      (zeroShiftMacAdversary (circuitBatchLen C) q) n)
    rw [tsum_fintype, Fintype.sum_bool] at hsum
    have hsum' :
        (spdzMacCheckSoundGame C inputs triples mulShifts outShifts
            (zeroShiftMacAdversary (circuitBatchLen C) q) n) true +
          (((1 - (q : ℝ≥0)⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
      simpa only [hfalse] using hsum
    rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum', ENNReal.coe_sub, ENNReal.coe_one]
  exact congrArg ENNReal.toNNReal htrue |>.trans (ENNReal.toNNReal_coe _)

/-- **Concrete `zeroShiftMacAdversary` refutation**: over any `Within` admitting
`zeroShiftMacAdversary`, `spdzMacCheckSoundGame` fails every concrete bound strictly below
`1 - (1 - (q : ℝ≥0)⁻¹) ^ 2` (note `(q : ℝ≥0)⁻¹ < 1 - (1 - (q : ℝ≥0)⁻¹) ^ 2` for prime `q`). -/
theorem not_succWithin_spdzMacCheckSoundGame_zeroShift {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    {Resource : Type*}
    {Within : ℕ → Resource → ((Fin (circuitBatchLen C) → ZMod q) → ZMod q) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (zeroShiftMacAdversary (circuitBatchLen C) q))
    (hε : ε n res < 1 - (1 - (q : ℝ≥0)⁻¹) ^ 2) :
    ¬ Game.SuccWithin (spdzMacCheckSoundGame C inputs triples mulShifts outShifts) Within ε := by
  intro hsucc
  have hle := hsucc n res _ hA
  rw [succProbability_spdzMacCheckSoundGame_zeroShift C inputs triples mulShifts outShifts
    htriples hne n] at hle
  exact not_lt_of_ge hle hε

/-- Known-key active MAC forgery game where the adversary is handed the global MAC key `alpha`
and weights `e`. -/
@[expose] noncomputable def spdzKnownKeyMacForgeGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (A : ZMod q → (Fin (circuitBatchLen C) → ZMod q) → ZMod q) (_n : ℕ) : Game := do
  let alpha ← PMF.uniformOfFintype (ZMod q)
  let e ← PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)
  PMF.pure (decide (alpha * linearCombAddHom
    (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts)) e = A alpha e))

/-- Key-aware active MAC forger outputting `alpha * linearCombAddHom err e`. -/
@[expose] noncomputable def spdzKeyForgeAdversary {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    ZMod q → (Fin (circuitBatchLen C) → ZMod q) → ZMod q :=
  fun alpha e => alpha * linearCombAddHom
    (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts)) e

/-- **Exact `= 1` MAC-forgery attack under key leakage**: `spdzKeyForgeAdversary` passes the
`MACCheck` verification equation with probability `1` regardless of `mulShifts` / `outShifts`. -/
theorem not_succWithin_spdzKnownKeyMacForgeGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    {Resource : Type*}
    {Within : ℕ → Resource → (ZMod q → (Fin (circuitBatchLen C) → ZMod q) → ZMod q) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (spdzKeyForgeAdversary C inputs triples mulShifts outShifts))
    (hε : ε n res < 1) :
    ¬ Game.SuccWithin (spdzKnownKeyMacForgeGame C inputs triples mulShifts outShifts) Within ε := by
  intro hsucc
  have hgame :
      spdzKnownKeyMacForgeGame C inputs triples mulShifts outShifts
        (spdzKeyForgeAdversary C inputs triples mulShifts outShifts) n = PMF.pure true := by
    simp only [spdzKnownKeyMacForgeGame, spdzKeyForgeAdversary, PMF.monad_bind_eq_bind,
      decide_true, PMF.bind_const]
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    have hle := hsucc n res _ hA
    simpa [hgame, Game.succProbability] using hle
  exact not_lt_of_ge h1 hε

/-- Two-multiplication triple-reuse game: samples a single `AuthTriple` and reuses it across two
input pairs `pair₁` and `pair₂`, emitting both opened `(d, e)` mask pairs. -/
@[expose] noncomputable def spdzReuseTripleGame (q m : ℕ) [NeZero q] (alpha : ZMod q)
    (pair₁ pair₂ : ZMod q × ZMod q)
    (D : (ZMod q × ZMod q) × (ZMod q × ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  (ProbComp.eval (sampleAuthTriple q m alpha)).bind fun tr =>
    ProbComp.eval (D ((pair₁.1 - tr.a.secret, pair₁.2 - tr.b.secret),
      (pair₂.1 - tr.a.secret, pair₂.2 - tr.b.secret)))

/-- Distinguisher checking equality of the left opened masks `d₁ = d₂` across two multiplications.
-/
@[expose] def reuseDiffDistinguisher {q : ℕ} :
    (ZMod q × ZMod q) × (ZMod q × ZMod q) → ProbComp Bool :=
  fun ((d₁, _), (d₂, _)) => pure (decide (d₁ = d₂))

/-- **Exact `= 1` triple-reuse privacy break**: whenever `p₁.1 = q₁.1` and `p₂.1 ≠ q₂.1`,
reusing a single Beaver triple yields advantage `1`, refuting concrete indistinguishability
below `1` over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_spdzReuseTripleGame {q m : ℕ} [NeZero q] (alpha : ZMod q)
    {p₁ q₁ p₂ q₂ : ZMod q × ZMod q} (heq : p₁.1 = q₁.1) (hne : p₂.1 ≠ q₂.1)
    {Resource : Type*}
    {Within : ℕ → Resource → ((ZMod q × ZMod q) × (ZMod q × ZMod q) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (reuseDiffDistinguisher (q := q))) (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (spdzReuseTripleGame q m alpha p₁ q₁)
      (spdzReuseTripleGame q m alpha p₂ q₂) Within ε := by
  intro hind
  have hg1 :
      spdzReuseTripleGame q m alpha p₁ q₁ (reuseDiffDistinguisher (q := q)) n =
        PMF.pure true := by
    simp only [spdzReuseTripleGame, reuseDiffDistinguisher, ProbComp.eval_pure, heq,
      decide_true, PMF.bind_const]
  have hg2 :
      spdzReuseTripleGame q m alpha p₂ q₂ (reuseDiffDistinguisher (q := q)) n =
        PMF.pure false := by
    have hfalse : ∀ tr : AuthTriple q m,
        decide (p₂.1 - tr.a.secret = q₂.1 - tr.a.secret) = false := fun tr =>
      Bool.eq_false_iff.mpr fun h => hne (sub_left_injective (of_decide_eq_true h))
    simp only [spdzReuseTripleGame, reuseDiffDistinguisher, ProbComp.eval_pure, hfalse,
      PMF.bind_const]
  have hadv := hind n res _ hD
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    simpa [hg1, hg2, Game.advantage_pure_true_left, Game.succProbability] using hadv
  exact not_lt_of_ge h1 hε

/-- Full-coalition (`I = Finset.univ`) concrete SPDZ online execution built over `sampleAuthTriple`
and `evalAuthCircuit`. -/
@[expose] noncomputable def spdzFullCoalitionOnlineGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    (D : AuthCircuitOnlineView C (Finset.univ : Finset (Fin m)) → ProbComp Bool)
    (_n : ℕ) : Game :=
  (ProbComp.eval (ProbComp.sampleEach fun (_ : ProgramMulGate C.program) =>
    sampleAuthTriple q m alpha)).bind fun triples =>
      let res := evalAuthCircuit C inputs triples
      ProbComp.eval (D {
        corruptTriples := fun g => (triples g).restrict (Finset.univ : Finset (Fin m))
        mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
        corruptOutputs := fun j =>
          CorruptAuthShare.ofAuthShare (Finset.univ : Finset (Fin m)) (res.outputShares j)
        publicOutputs := res.openedOutputs })

/-- Full-coalition (`I = Finset.univ`) left-wire secret recovery distinguisher for gate `g`:
recovers the secret on `mulLeftWire g` from `corruptTriples` and `mulMsgs` and tests equality
with `target`. -/
@[expose] def fullCoalitionMaskDistinguisher {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (g : ProgramMulGate C.program) (target : ZMod q)
    (v : AuthCircuitOnlineView C (Finset.univ : Finset (Fin m))) : ProbComp Bool :=
  pure (decide
    ((∑ i : Fin m, (v.corruptTriples g).aVal ⟨i, Finset.mem_univ i⟩) +
      (∑ j : Fin m, (v.mulMsgs g j).1) = target))

private theorem eval_fullCoalitionMaskDistinguisher {q m inCount outCount : ℕ}
    [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (g : ProgramMulGate C.program) (target alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    spdzFullCoalitionOnlineGame C alpha inputs
        (fullCoalitionMaskDistinguisher C g target) 0 =
      PMF.pure (decide
        (C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)
          (mulLeftWire g) = target)) := by
  have hsum_left : ∀ triples : ProgramMulGate C.program → AuthTriple q m,
      ((∑ i : Fin m, (triples g).a.valShares i) +
        ∑ j : Fin m, ((evalAuthCircuit C inputs triples).dShares g).valShares j) =
        ((evalAuthCircuit C inputs triples).wireShares (mulLeftWire g)).secret := by
    intro triples
    have ha : (∑ i : Fin m, (triples g).a.valShares i) = (triples g).a.secret := rfl
    have hd : (∑ j : Fin m, ((evalAuthCircuit C inputs triples).dShares g).valShares j) =
        ((evalAuthCircuit C inputs triples).wireShares (mulLeftWire g)).secret -
          (triples g).a.secret := by
      change ((evalAuthCircuit C inputs triples).wireShares (mulLeftWire g) -
        (triples g).a).secret = _
      exact AuthShare.secret_sub _ _
    rw [ha, hd, add_sub_cancel]
  simp only [spdzFullCoalitionOnlineGame, fullCoalitionMaskDistinguisher, AuthTriple.restrict,
    Finset.restrict_def, ProbComp.eval_pure]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun triples htriples => ?_).trans
    (PMF.bind_const _ _)
  simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at htriples
  have hvalid : ∀ g', (triples g').Valid alpha := fun g' =>
    mem_support_sampleAuthTriple_valid alpha (htriples g')
  have htrace := (evalAuthCircuit_secret C inputs triples
    (fun g' => (hvalid g').right.right.right)).1 (mulLeftWire g)
  rw [hsum_left triples, htrace]

/-- **Exact `= 1` full-coalition mask-leakage break**: when all parties are corrupted
(`I = Finset.univ`), `fullCoalitionMaskDistinguisher` recovers the secret input to multiplication
gate `g` directly from `spdzFullCoalitionOnlineGame` (even on distinct inputs yielding identical
circuit outputs), refuting concrete input privacy below `1` over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_spdzOnline_fullCoalition {q m inCount outCount : ℕ}
    [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (g : ProgramMulGate C.program) (alpha : ZMod q)
    (inputs₁ inputs₂ : Fin inCount → AuthShare q m)
    (hne :
      C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs₁ i).secret)
        (mulLeftWire g) ≠
      C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs₂ i).secret)
        (mulLeftWire g))
    {Resource : Type*}
    {Within : ℕ → Resource →
      (AuthCircuitOnlineView C (Finset.univ : Finset (Fin m)) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (fullCoalitionMaskDistinguisher C g
      (C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs₁ i).secret)
        (mulLeftWire g))))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (spdzFullCoalitionOnlineGame C alpha inputs₁)
      (spdzFullCoalitionOnlineGame C alpha inputs₂) Within ε := by
  intro hind
  let target := C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs₁ i).secret)
    (mulLeftWire g)
  have hg1 : spdzFullCoalitionOnlineGame C alpha inputs₁
      (fullCoalitionMaskDistinguisher C g target) n = PMF.pure true := by
    simpa [spdzFullCoalitionOnlineGame] using
      (eval_fullCoalitionMaskDistinguisher C g target alpha inputs₁).trans (by simp [target])
  have hg2 : spdzFullCoalitionOnlineGame C alpha inputs₂
      (fullCoalitionMaskDistinguisher C g target) n = PMF.pure false := by
    simpa [spdzFullCoalitionOnlineGame] using
      (eval_fullCoalitionMaskDistinguisher C g target alpha inputs₂).trans
        (by simp [target, hne.symm])
  have hadv := hind n res (fullCoalitionMaskDistinguisher C g target) hD
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    rw [hg1, hg2, Game.advantage_pure_true_left] at hadv
    simpa [Game.failProbability] using hadv
  exact not_lt_of_ge h1 hε

/-- Deterministic zero-triple online execution (`triples _ = default`): models failing to randomize
Beaver masks across an arithmetic circuit. -/
@[expose] noncomputable def detZeroTripleOnlineGame {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (D : AuthCircuitOnlineView C I → ProbComp Bool) (_n : ℕ) : Game :=
  let res := evalAuthCircuit C inputs (fun _ => default)
  ProbComp.eval (D {
    corruptTriples := fun _ => (default : AuthTriple q m).restrict I
    mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
    corruptOutputs := fun j => CorruptAuthShare.ofAuthShare I (res.outputShares j)
    publicOutputs := res.openedOutputs })

/-- Distinguisher reading opened left multiplication mask `ε_g = ∑ j, mulMsgs g j .1` under
deterministic zero triples (`detZeroTripleOnlineGame`), effective even for `I = ∅`. -/
@[expose] def detZeroTripleDistinguisher {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (I : Finset (Fin m))
    (g : ProgramMulGate C.program) (target : ZMod q)
    (v : AuthCircuitOnlineView C I) : ProbComp Bool :=
  pure (decide ((∑ j : Fin m, (v.mulMsgs g j).1) = target))

/-- **Exact `= 1` mask-leakage break with zero triples (`I = ∅` inclusive)**: without randomizing
triples, opened masks reveal secret multiplication inputs directly with advantage `1` over
arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_detZeroTriple {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (I : Finset (Fin m))
    (g : ProgramMulGate C.program) (inputs₁ inputs₂ : Fin inCount → AuthShare q m)
    (hne :
      ((evalAuthCircuit C inputs₁ (fun _ => default)).wireShares (mulLeftWire g)).secret ≠
      ((evalAuthCircuit C inputs₂ (fun _ => default)).wireShares (mulLeftWire g)).secret)
    {Resource : Type*}
    {Within : ℕ → Resource → (AuthCircuitOnlineView C I → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (detZeroTripleDistinguisher C I g
      ((evalAuthCircuit C inputs₁ (fun _ => default)).wireShares (mulLeftWire g)).secret))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (detZeroTripleOnlineGame C I inputs₁)
      (detZeroTripleOnlineGame C I inputs₂) Within ε := by
  intro hind
  let res₁ := evalAuthCircuit C inputs₁ (fun _ => default)
  have hmask : ∀ inputs : Fin inCount → AuthShare q m,
      (∑ j : Fin m, ((evalAuthCircuit C inputs (fun _ => default)).dShares g).valShares j) =
        ((evalAuthCircuit C inputs (fun _ => default)).wireShares (mulLeftWire g)).secret := by
    intro inputs
    change ((evalAuthCircuit C inputs (fun _ => default)).wireShares (mulLeftWire g) -
      (default : AuthTriple q m).a).secret = _
    have ha0 : (default : AuthTriple q m).a.secret = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [AuthShare.secret_sub, ha0, sub_zero]
  have hg1 : detZeroTripleOnlineGame C I inputs₁
      (detZeroTripleDistinguisher C I g (res₁.wireShares (mulLeftWire g)).secret) n =
      PMF.pure true := by
    simp [detZeroTripleOnlineGame, detZeroTripleDistinguisher, hmask inputs₁, res₁]
  have hg2 : detZeroTripleOnlineGame C I inputs₂
      (detZeroTripleDistinguisher C I g (res₁.wireShares (mulLeftWire g)).secret) n =
      PMF.pure false := by
    simp [detZeroTripleOnlineGame, detZeroTripleDistinguisher, hmask inputs₂, res₁, hne.symm]
  have hadv := hind n res (detZeroTripleDistinguisher C I g
    (res₁.wireShares (mulLeftWire g)).secret) hD
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    rw [hg1, hg2, Game.advantage_pure_true_left] at hadv
    simpa [Game.failProbability] using hadv
  exact not_lt_of_ge h1 hε

end Attacks

end Cslib.Crypto.Protocols.MPC.SPDZ
