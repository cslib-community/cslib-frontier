/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.MacCheck
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Malicious SPDZ `MACCheck` Identifiable-Abort Bridge

This module bridges `Cslib.Crypto.Protocols.MPC.SPDZ`, `SPDZCircuit.MacCheck`, and
`SPDZCircuit.Active` ([DamgardPastroSmartZakarias2012];
[DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10; App. D.3) into
`FairnessAndAbort.Hierarchy`'s `IdentifiableAbort` and `NoFalseAccusation` notions:

* Lifts `eval_snd_macCheckProtocol_circuit_eq_pure_true` and `eval_macCheckSoundness_circuit_le`
  cleanly to `Pr[...] = 1`, `Pr[...] ≤ 2 / q`, and `Game.succProbability ≤ (2 : ℝ≥0) / q`.
* Models per-party static-shift deviations (`SPDZIdAbortAdversary`) with deterministic broadcast
  blame attribution (`spdzIdentifyCheater`) that never accuses an honest party
  (`spdzIdentifyCheater_mem`, `spdzIdAbort_noFalseAccusation_prob`).
* Proves full dishonest-majority `IdentifiableAbort (m - 1) ((2 : ℝ≥0) / q)` and
  `SecureWithAbort` over prime fields `ZMod q` (`spdzIdAbort_identifiableAbort`).

## Model and scope

This bridge operates in the exact static-additive-shift, single-batch withheld-output,
authenticated-preprocessing hybrid model of `SPDZCircuit.Active` augmented with per-party
shift blame attribution. It does not claim full adaptive-shift two-stage active SPDZ or
computational commitment binding (tracked separately under `#5293`).

## References

* [I. Damgård, V. Pastro, N. Smart, S. Zakarias, *Multiparty Computation from Somewhat Homomorphic
  Encryption*][DamgardPastroSmartZakarias2012], §2 and Fig. 1.
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10; App. D.3.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.SPDZ
open Cslib.Probability
open scoped NNReal

variable {q m inCount outCount : ℕ}

/-- Real-valued honest completeness (`Pr[...] = 1`) of `SPDZ.macCheckProtocol` on any honestly
evaluated arithmetic circuit `C` (lifting `eval_snd_macCheckProtocol_circuit_eq_pure_true`). -/
theorem spdz_macCheck_honest_complete_prob [NeZero m]
    {Coins Comm : Type} [AddCommMonoid Coins] [AddCommMonoid Comm] [DecidableEq Comm]
    (sampleCoins : ProbComp Coins) (commit : ZMod q → Coins → Comm)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    Pr[((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
      (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
      fun res => decide (∀ i : Fin m, res.2 i = true)] = 1 := by
  have h := eval_snd_macCheckProtocol_circuit_eq_pure_true sampleCoins commit C inputs triples
    keyShares weights hinputs htriples hkey
  have hcomp :
      ((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
        (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
        (fun res => decide (∀ i : Fin m, res.2 i = true)) =
      (((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
        (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
        Prod.snd).map (fun f => decide (∀ i : Fin m, f i = true)) := by
    rw [PMF.map_comp]
    rfl
  rw [hcomp, h, PMF.pure_map]
  simp

/-- Real-valued `≤ 2 / q` forged-output acceptance bound for `SPDZ.macCheckSoundnessGame` on an
arithmetic circuit `C` (lifting `eval_macCheckSoundness_circuit_le` to `Pr[...] : ℝ`). -/
theorem spdz_macCheck_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    Pr[macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift] ≤ 2 / (q : ℝ) :=
  probability_macCheckSoundnessGame_le
    (circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts htriples hne)
    deltaShift

/-- `ℝ≥0` `Game.succProbability ≤ 2 / q` forged-output bound for `SPDZ.macCheckSoundnessGame`. -/
theorem spdz_macCheck_forged_output_succProbability_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    Game.succProbability (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift)) ≤ (2 : ℝ≥0) / q := by
  have h := spdz_macCheck_forged_output_prob_le C inputs triples mulShifts outShifts htriples
    hne deltaShift
  rw [← NNReal.coe_le_coe]
  simpa [Game.succProbability, NNReal.coe_div] using h

/-- For every modulus `q ≥ 3`, the SPDZ soundness error `(2 : ℝ≥0) / q` is strictly less than `1`
(non-vacuity bound). -/
theorem spdz_error_lt_one {q : ℕ} (hq : 3 ≤ q) : ((2 : ℝ≥0) / q) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one]
  have hpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast (show 2 < q by omega)

scoped grind_pattern spdz_error_lt_one => (2 : ℝ≥0) / q

/-- Per-party static-shift adversary for SPDZ with identifiable abort over coalition `I`:
each corrupted party `i : I` chooses its additive multiplication-mask shifts, output opening shifts,
and residual check shift (honest parties `j ∉ I` contribute zero shift by construction). -/
structure SPDZIdAbortAdversary (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) where
  /-- Per-corrupt-party static additive errors on opened Beaver mask pairs `(d_g, e_g)`. -/
  partyMulShift : I → ProgramMulGate C.program → ZMod q × ZMod q
  /-- Per-corrupt-party static additive errors on opened circuit outputs. -/
  partyOutShift : I → Fin outCount → ZMod q
  /-- Per-corrupt-party residual shift added in `MACCheck`, adaptive in transcript and weights. -/
  partyDeltaShift : I → AuthCircuitStaticShiftTranscript C I →
    (Fin (circuitBatchLen C) → ZMod q) → ZMod q

namespace SPDZIdAbortAdversary

/-- Aggregate per-party shifts into an `AuthCircuitStaticShiftAdversary C I`. -/
@[expose] def toStaticShift {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    {I : Finset (Fin m)} (adv : SPDZIdAbortAdversary C I) :
    AuthCircuitStaticShiftAdversary C I where
  mulShifts g := (∑ i : I, (adv.partyMulShift i g).1, ∑ i : I, (adv.partyMulShift i g).2)
  outShifts j := ∑ i : I, adv.partyOutShift i j
  deltaShift tr w := ∑ i : I, adv.partyDeltaShift i tr w

/-- Honest zero-shift adversary for coalition `I`. -/
@[expose] def honest (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) : SPDZIdAbortAdversary C I where
  partyMulShift _ _ := (0, 0)
  partyOutShift _ _ := 0
  partyDeltaShift _ _ _ := 0

/-- Honest adversary has zero aggregate multiplication shifts. -/
@[simp, scoped grind =]
theorem toStaticShift_honest_mulShifts (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) :
    (honest C I).toStaticShift.mulShifts = fun _ => (0, 0) := by
  funext g
  simp [honest, toStaticShift]

/-- Honest adversary has zero aggregate output shifts. -/
@[simp, scoped grind =]
theorem toStaticShift_honest_outShifts (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) :
    (honest C I).toStaticShift.outShifts = fun _ => 0 := by
  funext j
  simp [honest, toStaticShift]

/-- Honest adversary has zero aggregate residual shift. -/
@[simp, scoped grind =]
theorem toStaticShift_honest_deltaShift (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (tr : AuthCircuitStaticShiftTranscript C I)
    (w : Fin (circuitBatchLen C) → ZMod q) :
    (honest C I).toStaticShift.deltaShift tr w = 0 := by
  simp [honest, toStaticShift]

/-- Any adversary for the empty coalition `I = ∅` has zero aggregate multiplication shifts. -/
@[simp, scoped grind =]
theorem toStaticShift_empty_mulShifts {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (adv : SPDZIdAbortAdversary C (∅ : Finset (Fin m))) :
    adv.toStaticShift.mulShifts = fun _ => (0, 0) := by
  funext g
  simp [toStaticShift]

/-- Any adversary for the empty coalition `I = ∅` has zero aggregate output shifts. -/
@[simp, scoped grind =]
theorem toStaticShift_empty_outShifts {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (adv : SPDZIdAbortAdversary C (∅ : Finset (Fin m))) :
    adv.toStaticShift.outShifts = fun _ => 0 := by
  funext j
  simp [toStaticShift]

/-- Any adversary for the empty coalition `I = ∅` has zero aggregate residual shift. -/
@[simp, scoped grind =]
theorem toStaticShift_empty_deltaShift {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (adv : SPDZIdAbortAdversary C (∅ : Finset (Fin m)))
    (tr : AuthCircuitStaticShiftTranscript C (∅ : Finset (Fin m)))
    (w : Fin (circuitBatchLen C) → ZMod q) :
    adv.toStaticShift.deltaShift tr w = 0 := by
  simp [toStaticShift]

end SPDZIdAbortAdversary

open Classical in
/-- Set of parties whose audited per-party opening or residual shift is nonzero in the broadcast
transcript `(tr, w)`. Honest parties `j ∉ I` never belong to this set. -/
@[expose] noncomputable def spdzCheaterSet
    {C : Circuit (arithSignature (ZMod q)) inCount outCount} {I : Finset (Fin m)}
    (adv : SPDZIdAbortAdversary C I) (tr : AuthCircuitStaticShiftTranscript C I)
    (w : Fin (circuitBatchLen C) → ZMod q) : Finset (Fin m) :=
  I.filter fun i =>
    ∃ hi : i ∈ I,
      adv.partyMulShift ⟨i, hi⟩ ≠ (fun _ => (0, 0)) ∨
      adv.partyOutShift ⟨i, hi⟩ ≠ (fun _ => 0) ∨
      adv.partyDeltaShift ⟨i, hi⟩ tr w ≠ 0

open Classical in
/-- Deterministic blame-identification rule for audited SPDZ openings: returns the canonical
minimum deviating party in `spdzCheaterSet`, or `none` if all per-party shifts vanish. -/
@[expose] noncomputable def spdzIdentifyCheater
    {C : Circuit (arithSignature (ZMod q)) inCount outCount} {I : Finset (Fin m)}
    (adv : SPDZIdAbortAdversary C I) (tr : AuthCircuitStaticShiftTranscript C I)
    (w : Fin (circuitBatchLen C) → ZMod q) : Option (Fin m) :=
  if h : (spdzCheaterSet adv tr w).Nonempty then
    some ((spdzCheaterSet adv tr w).min' h)
  else
    none

/-- **Zero false accusation**: any party identified by `spdzIdentifyCheater` belongs to `I`. -/
theorem spdzIdentifyCheater_mem {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    {I : Finset (Fin m)} (adv : SPDZIdAbortAdversary C I)
    (tr : AuthCircuitStaticShiftTranscript C I) (w : Fin (circuitBatchLen C) → ZMod q)
    {cheater : Fin m} (h : spdzIdentifyCheater adv tr w = some cheater) : cheater ∈ I := by
  classical
  unfold spdzIdentifyCheater at h
  split_ifs at h with hne
  · have heq := Option.some.inj h
    subst heq
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

/-- If any aggregate shift `(mulShifts, outShifts, deltaShift)` is nonzero, then
`spdzIdentifyCheater` deterministically identifies a corrupted party `cheater ∈ I`. -/
theorem spdzIdentifyCheater_isSome_of_nonzero
    {C : Circuit (arithSignature (ZMod q)) inCount outCount} {I : Finset (Fin m)}
    (adv : SPDZIdAbortAdversary C I) (tr : AuthCircuitStaticShiftTranscript C I)
    (w : Fin (circuitBatchLen C) → ZMod q)
    (hne : adv.toStaticShift.mulShifts ≠ (fun _ => (0, 0)) ∨
      adv.toStaticShift.outShifts ≠ (fun _ => 0) ∨
      adv.toStaticShift.deltaShift tr w ≠ 0) :
    ∃ cheater ∈ I, spdzIdentifyCheater adv tr w = some cheater := by
  classical
  have hnonempty : (spdzCheaterSet adv tr w).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ i : I, adv.partyMulShift i = (fun _ => (0, 0)) ∧
        adv.partyOutShift i = (fun _ => 0) ∧ adv.partyDeltaShift i tr w = 0 := by
      intro ⟨i, hi⟩
      have hnot : i ∉ spdzCheaterSet adv tr w := by simp [hempty]
      rw [spdzCheaterSet, Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot hi hi
    rcases hne with hmul | hout | hdel
    · apply hmul
      funext g
      simp only [SPDZIdAbortAdversary.toStaticShift]
      have h1 : ∀ i : I, (adv.partyMulShift i g).1 = 0 := fun i => by
        simpa using congrArg Prod.fst (congrFun (hall i).1 g)
      have h2 : ∀ i : I, (adv.partyMulShift i g).2 = 0 := fun i => by
        simpa using congrArg Prod.snd (congrFun (hall i).1 g)
      simp [h1, h2]
    · apply hout
      funext j
      simp only [SPDZIdAbortAdversary.toStaticShift]
      have h1 : ∀ i : I, adv.partyOutShift i j = 0 := fun i => congrFun (hall i).2.1 j
      simp [h1]
    · apply hdel
      simp only [SPDZIdAbortAdversary.toStaticShift]
      have h1 : ∀ i : I, adv.partyDeltaShift i tr w = 0 := fun i => (hall i).2.2
      simp [h1]
  refine ⟨(spdzCheaterSet adv tr w).min' hnonempty,
    (Finset.mem_filter.mp (Finset.min'_mem _ hnonempty)).1, ?_⟩
  simp [spdzIdentifyCheater, hnonempty]

/-- Input type owned by party `i : Fin m` under input-wire assignment
`owner : Fin inCount → Fin m`. -/
abbrev SPDZPartyInput (q : ℕ) (owner : Fin inCount → Fin m) (i : Fin m) : Type :=
  {j : Fin inCount // owner j = i} → ZMod q

/-- Assemble per-party inputs into the full circuit input vector `Fin inCount → ZMod q`. -/
@[expose] def assembleSPDZInputs (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) : Fin inCount → ZMod q :=
  fun j => t (owner j) ⟨j, rfl⟩

/-- Evaluation projection of `assembleSPDZInputs`. -/
@[simp, scoped grind =]
theorem assembleSPDZInputs_apply (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) (j : Fin inCount) :
    assembleSPDZInputs owner t j = t (owner j) ⟨j, rfl⟩ := rfl

/-- Ideal arithmetic-circuit functionality over `ZMod q` with input-wire ownership `owner`
(defaulting `none` refusal inputs to `0`). -/
@[expose] noncomputable def spdzCircuitFunctionality
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    OptFunctionality (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) :=
  OptFunctionality.ofDeterministic fun x _ =>
    C.eval (arithInterpretation (ZMod q)) fun j =>
      match x (owner j) with
      | some f => f ⟨j, rfl⟩
      | none => 0

/-- Public view output emitted to a nonempty corrupt coalition `I` in the SPDZ identifiable-abort
wrapper. -/
@[ext] structure SPDZAdversaryView (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) where
  /-- Corrupt pre-check online transcript. -/
  transcript : AuthCircuitStaticShiftTranscript C I
  /-- Public random `MACCheck` weights. -/
  macWeights : Fin (circuitBatchLen C) → ZMod q

/-- Adversary output type for coalition `I`: an `SPDZAdversaryView C I` when `I.Nonempty`, and
`PUnit` when `I = ∅` (all parties honest, so no party is corrupted). -/
abbrev SPDZAdvOut (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) : Type :=
  Option (SPDZAdversaryView C I)

/-- Attach deterministic blame on abort to an `AuthCircuitStaticShiftView` (suppressing the
adversary view to `none` when `I = ∅`). -/
@[expose] noncomputable def spdzAttachBlame
    {C : Circuit (arithSignature (ZMod q)) inCount outCount} {I : Finset (Fin m)}
    (adv : SPDZIdAbortAdversary C I) (v : AuthCircuitStaticShiftView C I) :
    IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I (SPDZAdvOut C I) :=
  let a : SPDZAdvOut C I := if I.Nonempty then some ⟨v.transcript, v.macWeights⟩ else none
  match v.outcome with
  | some y => ⟨⟨fun _ _ => some y, a⟩, none⟩
  | none => ⟨⟨fun _ _ => none, a⟩, spdzIdentifyCheater adv v.transcript v.macWeights⟩

/-- Real-world SPDZ identifiable-abort execution model over `SPDZCircuit.Active`:
executes `spdzStaticShiftSingleBatchReal` on `adv.toStaticShift` and attaches deterministic
per-party shift blame on abort (`spdzAttachBlame`). -/
@[expose] noncomputable def spdzIdAbortRealModel [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    BlamedRealModel.{0} (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) where
  Adv I := SPDZIdAbortAdversary C I
  AdvOut {I} _ := SPDZAdvOut C I
  exec {I} adv t :=
    (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
      adv.toStaticShift)).map (spdzAttachBlame adv)

private theorem ne_univ_of_card_le_sub_one [NeZero m] {I : Finset (Fin m)}
    (hI : I.card ≤ m - 1) : I ≠ Finset.univ := by
  intro h
  have hc : I.card = m := by simp [h]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  omega

/-- **SPDZ honest completeness (`Pr[...] = 1`)**: under an honest (zero-shift) adversary and any
proper coalition `I` (`I.card ≤ m - 1`), `spdzIdAbortRealModel` delivers the exact plaintext output
`C.eval` to every honest party with `blame = none` with probability `1`. -/
theorem spdzIdAbort_honest_complete_prob [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    Pr[(spdzIdAbortRealModel C owner).exec (SPDZIdAbortAdversary.honest C I) t,
      {o | (∀ (i : Fin m) (hi : i ∉ I),
            o.outcome.honestOut i hi =
              some (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))) ∧
          o.blame = none}] = 1 := by
  have hIne := ne_univ_of_card_le_sub_one hI
  have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C I hIne
    (assembleSPDZInputs owner t) (SPDZIdAbortAdversary.honest C I).toStaticShift
    (SPDZIdAbortAdversary.toStaticShift_honest_mulShifts C I)
    (SPDZIdAbortAdversary.toStaticShift_honest_outShifts C I)
  let μ := (spdzIdAbortRealModel C owner).exec (SPDZIdAbortAdversary.honest C I) t
  let E : Set (IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (SPDZAdvOut C I)) :=
    {o | (∀ (i : Fin m) (hi : i ∉ I),
          o.outcome.honestOut i hi =
            some (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))) ∧
        o.blame = none}
  have hsupp : ∀ o ∈ μ.support, o ∈ E := by
    intro o ho
    change o ∈ ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
      (SPDZIdAbortAdversary.honest C I).toStaticShift)).map
      (spdzAttachBlame (SPDZIdAbortAdversary.honest C I))).support at ho
    rw [heq] at ho
    supp_cases ho with ⟨v, hv, rfl⟩
    have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I
      (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))
      (SPDZIdAbortAdversary.honest C I).toStaticShift hv
    simp only [SPDZIdAbortAdversary.toStaticShift_honest_mulShifts,
      SPDZIdAbortAdversary.toStaticShift_honest_outShifts,
      SPDZIdAbortAdversary.toStaticShift_honest_deltaShift, and_self, decide_true,
      ↓reduceIte] at hvout
    refine ⟨fun _ _ => ?_, ?_⟩ <;> simp [spdzAttachBlame, hvout]
  have hcompl : μ.toOuterMeasure Eᶜ = 0 :=
    Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support μ
      fun o ho hmem => hmem (hsupp o ho)
  have hsub := Cslib.Probability.PMF.toOuterMeasure_toReal_compl μ E
  change (μ.toOuterMeasure E).toReal = 1
  rw [hcompl, ENNReal.toReal_zero] at hsub
  linarith

/-- **SPDZ deterministic zero false accusation**: for every coalition `I` and every
`SPDZIdAbortAdversary C I`, no honest party is ever falsely accused (`Pr[...] = 0`). -/
theorem spdzIdAbort_noFalseAccusation_prob [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (adv : SPDZIdAbortAdversary C I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    Pr[(spdzIdAbortRealModel C owner).exec adv t, {o | ¬ o.NoFalseAccusation}] = 0 := by
  have hz : ((spdzIdAbortRealModel C owner).exec adv t).toOuterMeasure
      {o | ¬ o.NoFalseAccusation} = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun o ho hnot => hnot ?_
    change o ∈ ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
      adv.toStaticShift)).map (spdzAttachBlame adv)).support at ho
    supp_cases ho with ⟨v, _, rfl⟩
    unfold spdzAttachBlame
    cases hv : v.outcome with
    | some y => intro cheater hc; simp at hc
    | none => intro cheater hc; exact spdzIdentifyCheater_mem adv v.transcript v.macWeights hc
  simp [hz]

/-- **SPDZ forged-output soundness bound (`≤ 2 / q`)**: whenever any corrupted party injects a
nonzero opening shift in a proper coalition `I` (`I.card ≤ m - 1`), acceptance slips past
`MACCheck` with probability at most `2 / q`. -/
theorem spdzIdAbort_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1) (adv : SPDZIdAbortAdversary C I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i)
    (hne : adv.toStaticShift.mulShifts ≠ (fun _ => (0, 0)) ∨
      adv.toStaticShift.outShifts ≠ (fun _ => 0)) :
    Pr[(spdzIdAbortRealModel C owner).exec adv t, {o | o.Delivered}] ≤ 2 / (q : ℝ) := by
  have hIne := ne_univ_of_card_le_sub_one hI
  have hle := toOuterMeasure_spdzStaticShiftSingleBatchReal_accept_le C I hIne
    (assembleSPDZInputs owner t) adv.toStaticShift hne
  have hsub : ((spdzIdAbortRealModel C owner).exec adv t).toOuterMeasure {o | o.Delivered} ≤
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
        adv.toStaticShift)).toOuterMeasure {v | v.outcome.isSome} := by
    change ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
      adv.toStaticShift)).map (spdzAttachBlame adv)).toOuterMeasure {o | o.Delivered} ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun v hv => ?_
    rcases hv with ⟨hv, _⟩
    change (spdzAttachBlame adv v).Delivered at hv
    change v.outcome.isSome = true
    cases hvo : v.outcome with
    | some _ => rfl
    | none =>
      have hd := hv.1
      have hex : ∃ i : Fin m, i ∉ I := by
        by_contra hall
        push Not at hall
        exact hIne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨i, hi⟩ := hex
      have hiSome := hd i hi
      simp [spdzAttachBlame, hvo] at hiSome
  have hcomb : ((spdzIdAbortRealModel C owner).exec adv t).toOuterMeasure {o | o.Delivered} ≤
      2 / (q : ENNReal) := hsub.trans hle
  have hne_top : (2 : ENNReal) / (q : ENNReal) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top
      (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero)
  ennreal_to_real using hcomb

private noncomputable def spdzNonemptySim [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : SPDZIdAbortAdversary C I) :
    IdentifiableAbortSimulator (Fin m) (SPDZPartyInput q owner)
      (fun _ => Fin outCount → ZMod q) I (SPDZAdvOut C I) where
  State := PUnit
  chooseInput tI := PMF.pure (fun i => some (tI i), ())
  decideOutcome _ yI :=
    let y0 := yI ⟨I.min' hIne, I.min'_mem hIne⟩
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y0 adv.toStaticShift)).map fun v =>
      match v.outcome with
      | some _ => .inr (some ⟨v.transcript, v.macWeights⟩)
      | none =>
        if hch : (spdzCheaterSet adv v.transcript v.macWeights).Nonempty then
          .inl (⟨(spdzCheaterSet adv v.transcript v.macWeights).min' hch,
            (Finset.mem_filter.mp (Finset.min'_mem _ hch)).1⟩,
            some ⟨v.transcript, v.macWeights⟩)
        else
          .inr (some ⟨v.transcript, v.macWeights⟩)

private theorem spdzIdAbort_map_sim_eq_ideal_nonempty [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : SPDZIdAbortAdversary C I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv.toStaticShift)).map
        (spdzAttachBlame adv) =
      idealIdentifiableAbort (spdzCircuitFunctionality C owner) I
        (spdzNonemptySim C owner hIne adv) t := by
  intro y
  have hpatch : ∀ j : Fin inCount,
      (match patchOptInput I t (fun i => some (t i.val)) (owner j) with
        | some f => f ⟨j, rfl⟩
        | none => 0) = assembleSPDZInputs owner t j := fun j => by
    simp [patchOptInput_some_self, assembleSPDZInputs]
  simp only [idealIdentifiableAbort, spdzCircuitFunctionality, OptFunctionality.ofDeterministic,
    spdzNonemptySim, pmf_norm, hpatch]
  change (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv.toStaticShift)).map
      (spdzAttachBlame adv) =
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv.toStaticShift)).map _
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y adv.toStaticShift hv
  by_cases hok : adv.toStaticShift.mulShifts = (fun _ => (0, 0)) ∧
      adv.toStaticShift.outShifts = (fun _ => 0) ∧
      adv.toStaticShift.deltaShift v.transcript v.macWeights = 0
  · simp only [hok, and_self, decide_true, ↓reduceIte] at hvout
    simp only [Function.comp_apply, spdzAttachBlame, hvout, hIne, ↓reduceIte]
    rfl
  · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte] at hvout
    have hne : adv.toStaticShift.mulShifts ≠ (fun _ => (0, 0)) ∨
        adv.toStaticShift.outShifts ≠ (fun _ => 0) ∨
        adv.toStaticShift.deltaShift v.transcript v.macWeights ≠ 0 := by tauto
    obtain ⟨_, _, hcheater⟩ :=
      spdzIdentifyCheater_isSome_of_nonzero adv v.transcript v.macWeights hne
    have hch : (spdzCheaterSet adv v.transcript v.macWeights).Nonempty := by
      by_contra hemp
      simp [spdzIdentifyCheater, hemp] at hcheater
    simp [spdzAttachBlame, spdzIdentifyCheater, hvout, hIne, hch]

/-- **SPDZ dishonest-majority `IdentifiableAbort` theorem**: over any prime field `ZMod q`,
`spdzIdAbortRealModel C owner` achieves `IdentifiableAbort (m - 1) ((2 : ℝ≥0) / q)` against static
coalitions of up to `m - 1` corrupted parties in the static-shift single-batch withheld-output
authenticated-preprocessing model (`#5293`). -/
theorem spdzIdAbort_identifiableAbort [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    IdentifiableAbort (m - 1) ((2 : ℝ≥0) / q)
      (spdzIdAbortRealModel C owner) (spdzCircuitFunctionality C owner) := by
  intro I hI adv
  change SPDZIdAbortAdversary C I at adv
  have hIne := ne_univ_of_card_le_sub_one hI
  by_cases hCne : I.Nonempty
  · refine ⟨spdzNonemptySim C owner hCne adv, fun t => ?_⟩
    have hmapEq := spdzIdAbort_map_sim_eq_ideal_nonempty C owner hCne adv t
    have hclose := (spdzStaticShiftSingleBatchReal_closeTo_sim C I hIne
      (assembleSPDZInputs owner t) adv.toStaticShift).map (spdzAttachBlame adv)
    have hq : (((2 : ℝ≥0) / q : ℝ≥0) : ENNReal) = 2 / (q : ENNReal) := by
      rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero),
        ENNReal.coe_ofNat, ENNReal.coe_natCast]
    exact StatDistLe.of_forall_advantage_bind_le fun D =>
      Game.advantage_bind_le_of_closeTo (hmapEq ▸ hq ▸ hclose) D
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    let sim0 : IdentifiableAbortSimulator (Fin m) (SPDZPartyInput q owner)
        (fun _ => Fin outCount → ZMod q) (∅ : Finset (Fin m)) (SPDZAdvOut C (∅ : Finset (Fin m))) :=
      { State := PUnit
        chooseInput := fun _ => PMF.pure (fun i => (Finset.notMem_empty i.val i.property).elim, ())
        decideOutcome := fun _ _ => PMF.pure (.inr none) }
    refine ⟨sim0, fun t => ?_⟩
    have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C ∅ hIne
      (assembleSPDZInputs owner t) adv.toStaticShift
      (SPDZIdAbortAdversary.toStaticShift_empty_mulShifts adv)
      (SPDZIdAbortAdversary.toStaticShift_empty_outShifts adv)
    have hpatch : ∀ j : Fin inCount,
        (match patchOptInput (∅ : Finset (Fin m)) t
            (fun i => (Finset.notMem_empty i.val i.property).elim) (owner j) with
          | some f => f ⟨j, rfl⟩
          | none => 0) = assembleSPDZInputs owner t j := fun j => by
      simp [patchOptInput, assembleSPDZInputs]
    have hreal : (spdzIdAbortRealModel C owner).exec adv t =
        idealIdentifiableAbort (spdzCircuitFunctionality C owner) ∅ sim0 t := by
      simp only [spdzIdAbortRealModel, heq, idealIdentifiableAbort, spdzCircuitFunctionality,
        OptFunctionality.ofDeterministic, sim0, hpatch, pmf_norm]
      refine (PMF.bind_pure_comp _ _).symm.trans ?_
      refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans
        (PMF.bind_const _ _)
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C ∅
        (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)) adv.toStaticShift hv
      simp only [SPDZIdAbortAdversary.toStaticShift_empty_mulShifts,
        SPDZIdAbortAdversary.toStaticShift_empty_outShifts,
        SPDZIdAbortAdversary.toStaticShift_empty_deltaShift, and_self, decide_true,
        ↓reduceIte] at hvout
      simp only [Function.comp_apply, spdzAttachBlame, hvout, Finset.not_nonempty_empty,
        ↓reduceIte]
    rw [hreal]
    exact (StatDistLe.refl _).mono zero_le

/-- Corollary: `spdzIdAbortRealModel` achieves `SecureWithAbort .unanimous` and `.selective` for
dishonest majorities (`m - 1` corruptions) with statistical error `(2 : ℝ≥0) / q`. -/
theorem spdzIdAbort_secureWithAbort [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q)
        (spdzIdAbortRealModel C owner).toRealModel (spdzCircuitFunctionality C owner) ∧
      SecureWithAbort .selective (m - 1) ((2 : ℝ≥0) / q)
        (spdzIdAbortRealModel C owner).toRealModel (spdzCircuitFunctionality C owner) :=
  let hid := spdzIdAbort_identifiableAbort C owner
  ⟨hid.toUnanimousAbort, hid.toSecureWithAbort⟩

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
