/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security and Attacks for Multi-Gate SPDZ Online Evaluation

Resource-indexed concrete privacy (`Game.IndistinguishableWithin`), `MACCheck` soundness
(`Game.SuccWithin`), and sharpness/counterexample breaks for
`CslibFrontier/Crypto/Protocols/MPC/SPDZCircuit.lean`:

1. **Concrete `0`-error passive online simulation and mask uniformity:**
   `spdzOnlineRealGame` vs. `spdzOnlineSimGame` achieves exact `0`-error
   `Game.IndistinguishableWithin` for any proper coalition `I ≠ Finset.univ`
   (`indistinguishableWithin_spdzOnlineGame`), and `openedMasksRealGame` achieves exact `0`-error
   indistinguishability from uniform `(ProgramMulGate C.program → ZMod q × ZMod q)`
   (`indistinguishableWithin_openedMasks`, `indistinguishableWithin_openedMasks_inputs`) over
   arbitrary `{Within}`.
   *Scope (`#5829`, `#5293`):* online simulation is **passive / honest-opening only**
   (`mulShifts = 0`, `outShifts = 0`) with **ideally sampled Beaver triples**
   (`sampleCircuitTriples`); `AuthCircuitOnlineView` omits honest output-opening shares, the
   `MACCheck` transcript, and corrupt MAC key shares; and `spdzOnlineSim` is an unrestricted
   `noncomputable` `ProbComp` simulator without a PPT efficiency certificate.
2. **Concrete `2 / q` standalone `MACCheck` soundness bound:**
   `succWithin_spdzMacCheckSoundGame` lifts `eval_macCheckSoundness_circuit_le` to `2 / q`
   concrete `Game.SuccWithin` over arbitrary `{Within}`.
   *Scope (`#5829`):* this bounds only the **standalone `MACCheck` cheating equation under static
   additive shifts** fixed before `alpha` and `e` are sampled, not `macCheckProtocol`,
   coin-flipping, commitments, or adaptive online tampering.
3. **Concrete sharpness breaks (zero-shift `MACCheck` tightness, full coalition, zero triples):**
   - `zeroShiftMacAdversary` wins `spdzMacCheckSoundGame` with exact probability
     `1 - (1 - (q : ℝ≥0)⁻¹) ^ 2` (`≥ (q : ℝ≥0)⁻¹`), refuting every bound below it;
   - `fullCoalitionMaskDistinguisher` recovers secret multiplication inputs directly from
     `spdzOnlineRealGame C Finset.univ` with exact advantage `1` when `I = Finset.univ`, and
     `detZeroTripleOnlineGame` leaks left inputs with advantage `1` even for `I = ∅`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineRealGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineSimGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.openedMasksRealGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.openedMasksIdealGame`: concrete online-phase and opened-mask
  indistinguishability games.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacCheckSoundGame`: concrete standalone `MACCheck`
  cheating-equation game.
* `Cslib.Crypto.Protocols.MPC.SPDZ.zeroShiftMacAdversary`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.fullCoalitionMaskDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.detZeroTripleOnlineGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.detZeroTripleDistinguisher`: explicit `MACCheck` and
  mask/coalition leakage constructions.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.indistinguishableWithin_spdzOnlineGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.indistinguishableWithin_openedMasks`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.indistinguishableWithin_openedMasks_inputs`: exact `0`-error
  passive online simulation (with ideal `sampleCircuitTriples` and uncertified `noncomputable`
  `ProbComp` simulator, `#5829`, `#5293`) and mask uniformity over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.succWithin_spdzMacCheckSoundGame`: concrete `2 / q`
  standalone static-shift `MACCheck` soundness bound (`#5829`) over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.not_succWithin_spdzMacCheckSoundGame_zeroShift`,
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

/-- **Concrete `0`-error passive SPDZ online simulation privacy**: for any proper coalition
`I ≠ Finset.univ`, `spdzOnlineRealGame` and `spdzOnlineSimGame` are concretely indistinguishable
with error `0` over arbitrary `{Within}` (passive / honest-opening `mulShifts = 0, outShifts = 0`,
ideal `sampleCircuitTriples`, `AuthCircuitOnlineView` omitting honest output-opening shares /
`MACCheck` / corrupt key shares, and uncertified `noncomputable` `ProbComp` simulator
`spdzOnlineSim`, `#5829`, `#5293`). -/
theorem indistinguishableWithin_spdzOnlineGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    {Resource : Type*}
    (Within : ℕ → Resource → (AuthCircuitOnlineView C I → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (spdzOnlineRealGame C I alpha inputs)
      (spdzOnlineSimGame C I inputs) Within (fun _ _ => 0) := by
  have hm : NeZero m := ⟨by
    rintro rfl
    exact hI (Finset.eq_univ_of_forall fun i => i.elim0)⟩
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

/-- **Concrete `0`-error opened-mask uniformity**: opened multiplication masks under ideal
`sampleCircuitTriples` (`#5829`) are concretely indistinguishable from uniform with error `0` over
arbitrary `{Within}` (for `m ≠ 0`). -/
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
`0`-indistinguishable opened mask distributions over arbitrary `{Within}` (including `m = 0`, where
opened masks are identically `(0, 0)`). -/
theorem indistinguishableWithin_openedMasks_inputs {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha₁ alpha₂ : ZMod q) (inputs₁ inputs₂ : Fin inCount → AuthShare q m)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((ProgramMulGate C.program → ZMod q × ZMod q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (openedMasksRealGame C alpha₁ inputs₁)
      (openedMasksRealGame C alpha₂ inputs₂) Within (fun _ _ => 0) := by
  by_cases hm : m = 0
  · subst hm
    have hconst : ∀ (alpha : ZMod q) (inputs : Fin inCount → AuthShare q 0)
        (D : (ProgramMulGate C.program → ZMod q × ZMod q) → ProbComp Bool) (n : ℕ),
        openedMasksRealGame C alpha inputs D n = ProbComp.eval (D (fun _ => (0, 0))) := by
      intro alpha inputs D _
      have hmasks : ∀ triples : ProgramMulGate C.program → AuthTriple q 0,
          (evalAuthCircuit C inputs triples).openedMasks = fun _ => (0, 0) := fun triples =>
        funext fun g => by simp [evalAuthCircuit, evalAuthCircuitWith, AuthShare.secret]
      simp only [openedMasksRealGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
      simp_rw [hmasks, PMF.pure_bind]
      exact PMF.bind_const _ _
    intro n _ D _
    rw [hconst alpha₁ inputs₁ D n, hconst alpha₂ inputs₂ D n]
    exact (Game.advantage_self _).le
  · have hm' : NeZero m := ⟨hm⟩
    simpa using (indistinguishableWithin_openedMasks C alpha₁ inputs₁ Within).trans
      (indistinguishableWithin_openedMasks C alpha₂ inputs₂ Within).symm

end OnlinePrivacy

section MacCheckSoundness

/-- Standalone `MACCheck` cheating-equation game under static additive shifts for tampered circuit
evaluation (`#5829`). -/
@[expose] noncomputable def spdzMacCheckSoundGame {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) (_n : ℕ) : Game :=
  ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
    (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts)) deltaShift)

/-- **Concrete `2 / q` standalone circuit `MACCheck` soundness**: for prime `q`, any cheating
additive shift (fixed before `alpha` and `e`) producing a false output opening satisfies the
standalone `MACCheck` cheating equation with probability at most `2 / q` over arbitrary `{Within}`
(does not model `macCheckProtocol`, coin-flipping, commitments, or adaptive tampering, `#5829`). -/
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
  let p := (PMF.uniformOfFintype (Fin T → ZMod q)).bind fun e =>
    PMF.pure (decide (linearCombAddHom err e = 0))
  have hlcz_true : p true = (q : ℝ≥0∞)⁻¹ := by
    change ((PMF.uniformOfFintype (Fin T → ZMod q)).map
        fun e => decide (linearCombAddHom err e = 0)) true = (q : ℝ≥0∞)⁻¹
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun e : Fin T → ZMod q => decide (linearCombAddHom err e = 0)) ⁻¹' {true} =
        {e : Fin T → ZMod q | ∑ l, e l * err l = 0} :=
      Set.ext fun e => by simp [linearCombAddHom_apply]
    rw [hpre, toOuterMeasure_uniform_linearComb_eq_zero hl₀, ZMod.card, one_div]
  have hsum := Cslib.Probability.PMF.apply_true_add_apply_false p
  rw [add_comm, hlcz_true] at hsum
  exact ENNReal.eq_sub_of_add_eq (by simp [(Fact.out : Nat.Prime q).ne_zero]) hsum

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
    · simp only [ha, ↓reduceIte, ← hlcz_false]
      have hbind :
          (PMF.uniformOfFintype (Fin T → ZMod q)).bind
              (fun e => PMF.pure (decide (alpha * linearCombAddHom err e = 0))) =
            (PMF.uniformOfFintype (Fin T → ZMod q)).bind
              (fun e => PMF.pure (decide (linearCombAddHom err e = 0))) := by
        congr 1
        funext e
        rw [decide_eq_decide.mpr (mul_eq_zero.trans (or_iff_right ha))]
      simpa [PMF.bind_apply] using congrFun (congrArg DFunLike.coe hbind) false
  have halpha0 :
      (∑' alpha : ZMod q, (PMF.uniformOfFintype (ZMod q)) alpha *
          (PMF.pure (decide (alpha = 0))) false) = 1 - (q : ℝ≥0∞)⁻¹ := by
    let p := (PMF.uniformOfFintype (ZMod q)).bind fun alpha => PMF.pure (decide (alpha = 0))
    have hsum := Cslib.Probability.PMF.apply_true_add_apply_false p
    have htrue : p true = (q : ℝ≥0∞)⁻¹ := by
      simp [p, PMF.uniformOfFintype_apply, ZMod.card]
    rw [add_comm, htrue] at hsum
    simpa [p, PMF.bind_apply] using
      ENNReal.eq_sub_of_add_eq (by simp [(Fact.out : Nat.Prime q).ne_zero]) hsum
  simp_rw [hrow]
  rw [← halpha0, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun alpha => ?_
  by_cases ha : alpha = 0 <;> simp [ha]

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
  let g := spdzMacCheckSoundGame C inputs triples mulShifts outShifts
    (zeroShiftMacAdversary (circuitBatchLen C) q) n
  have hfalse : g false = (((1 - (q : ℝ≥0)⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show g = spdzMacCheckSoundGame C inputs triples mulShifts outShifts
        (zeroShiftMacAdversary (circuitBatchLen C) q) n from rfl,
      spdzMacCheckSoundGame, macCheckSoundnessGame_zeroShift_false herr, ← sq, ENNReal.coe_pow,
      ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv hq0, ENNReal.coe_natCast]
  have hsum : g true + (((1 - (q : ℝ≥0)⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
    simpa [hfalse] using Cslib.Probability.PMF.apply_true_add_apply_false g
  have htrue : g true = ((1 - (1 - (q : ℝ≥0)⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum, ENNReal.coe_sub, ENNReal.coe_one]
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
    ¬ Game.SuccWithin (spdzMacCheckSoundGame C inputs triples mulShifts outShifts) Within ε :=
  Game.SuccWithin.not_of_lt n res _ hA (by
    rw [succProbability_spdzMacCheckSoundGame_zeroShift C inputs triples mulShifts outShifts
      htriples hne n]
    exact hε)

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
    spdzOnlineRealGame C (Finset.univ : Finset (Fin m)) alpha inputs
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
  rw [spdzOnlineRealGame, eval_spdzOnlineReal, PMF.bind_map]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun triples htriples => ?_).trans
    (PMF.bind_const _ _)
  have hvalid : ∀ g', (triples g').Valid alpha :=
    mem_support_sampleCircuitTriples_valid C alpha htriples
  have htrace := (evalAuthCircuit_secret C inputs triples
    (fun g' => (hvalid g').right.right.right)).1 (mulLeftWire g)
  simp only [Function.comp_def, fullCoalitionMaskDistinguisher, AuthTriple.restrict,
    Finset.restrict_def, ProbComp.eval_pure]
  rw [hsum_left triples, htrace]

/-- **Exact `= 1` full-coalition mask-leakage break**: when all parties are corrupted
(`I = Finset.univ`), `fullCoalitionMaskDistinguisher` recovers the secret input to multiplication
gate `g` directly from `spdzOnlineRealGame C Finset.univ` (even on distinct inputs yielding
identical circuit outputs), refuting concrete input privacy below `1` over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_spdzOnline_fullCoalition {q m inCount outCount : ℕ}
    [NeZero q]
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
    ¬ Game.IndistinguishableWithin
      (spdzOnlineRealGame C (Finset.univ : Finset (Fin m)) alpha inputs₁)
      (spdzOnlineRealGame C (Finset.univ : Finset (Fin m)) alpha inputs₂) Within ε := by
  have hm : NeZero m := ⟨by
    rintro rfl
    apply hne
    have hs : ∀ inputs : Fin inCount → AuthShare q 0,
        (fun i => (inputs i).secret) = fun _ => 0 := fun _ => funext fun _ => rfl
    rw [hs inputs₁, hs inputs₂]⟩
  let target := C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs₁ i).secret)
    (mulLeftWire g)
  have hg1 : spdzOnlineRealGame C (Finset.univ : Finset (Fin m)) alpha inputs₁
      (fullCoalitionMaskDistinguisher C g target) n = PMF.pure true := by
    simpa [spdzOnlineRealGame] using
      (eval_fullCoalitionMaskDistinguisher C g target alpha inputs₁).trans (by simp [target])
  have hg2 : spdzOnlineRealGame C (Finset.univ : Finset (Fin m)) alpha inputs₂
      (fullCoalitionMaskDistinguisher C g target) n = PMF.pure false := by
    simpa [spdzOnlineRealGame] using
      (eval_fullCoalitionMaskDistinguisher C g target alpha inputs₂).trans
        (by simp [target, hne.symm])
  exact Game.IndistinguishableWithin.not_of_lt n res _ hD (by
    rw [hg1, hg2, Game.advantage_pure_true_left]
    simpa [Game.failProbability] using hε)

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
  exact Game.IndistinguishableWithin.not_of_lt n res _ hD (by
    rw [hg1, hg2, Game.advantage_pure_true_left]
    simpa [Game.failProbability] using hε)

end Attacks

end Cslib.Crypto.Protocols.MPC.SPDZ
