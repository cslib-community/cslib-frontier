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
import Mathlib.Algebra.Field.ZMod

/-!
# Malicious SPDZ Unanimous Abort and Per-Party MAC-Checked Identifiable Abort

This module provides two complementary bridges over prime fields `ZMod q`:

1. **Standard SPDZ `MACCheck` unanimous abort (`SPDZCircuit.Active`,
   [DamgardPastroSmartZakarias2012], [DamgardKellerLarraiaPastroSchollSmart2013]):**
   * Lifts `eval_snd_macCheckProtocol_circuit_eq_pure_true` and
     `probability_macCheckSoundnessGame_le` to `ℝ` / `ℝ≥0` (`spdz_macCheck_honest_complete_prob`,
     `spdz_macCheck_forged_output_prob_le`, `spdz_macCheck_forged_output_succProbability_le`).
   * Packages `SPDZCircuit.Active.spdzStaticShiftSingleBatchReal` directly as `spdzActiveRealModel`
     (zero blame oracle!) and proves honest completeness (`Pr = 1`), forged-output soundness
     (`≤ 2 / q`), and dishonest-majority `SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q)`
     (`spdzActive_secureWithAbort_unanimous`).
   * Because additive SPDZ shares aggregate all parties' MAC errors into a single batch check,
     standard SPDZ `MACCheck` achieves unanimous abort rather than identifiable abort.

2. **Public-transcript per-party MAC-authenticated opening with Identifiable Abort:**
   * Models a broadcast opening phase over `ZMod q` where each party `j : Fin m` holds additive
     circuit output shares `v_{j, w}` authenticated by individual MAC tags
     `t_{j, w} = α · v_{j, w} + β_{j, w}` under a fresh uniform global MAC key `α ← U(ZMod q)`
     revealed only after opening broadcasts `(v̂_{j, w}, t̂_{j, w})` are fixed.
   * Defines the **purely public** verification, blame, and reconstruction functions
     `publicPerPartyMacCheck`, `publicPerPartyMacBlame`, and `publicPerPartyReconstruct` reading
     *only* `PerPartyOpeningTranscript q m outCount` (zero coalition `I` and zero adversary `adv`
     parameters!).
   * Proves honest completeness (`Pr = 1`, `perPartyMacIdAbort_honest_complete_prob`), deterministic
     zero false accusation (`Pr = 0`, `perPartyMacIdAbort_noFalseAccusation_prob`), forged-output
     soundness (`≤ 1 / q`, `perPartyMacIdAbort_forged_output_prob_le`), and dishonest-majority
     `IdentifiableAbort (m - 1) ((1 : ℝ≥0) / q)` (`perPartyMacIdAbort_identifiableAbort`).

## Model and scope

* Section 2 operates in the exact static-additive-shift, single-batch withheld-output,
  authenticated-preprocessing hybrid model of `SPDZCircuit.Active` (unanimous abort only; full
  adaptive-shift two-stage SPDZ and computational commitment binding are tracked under `#5293`).
* Section 3 models the per-party MAC-authenticated output-opening phase over fresh uniform
  additive output shares and independent per-party MAC tags `(v_{j, w}, α · v_{j, w} + β_{j, w})`
  with broadcast verification after `α` is revealed (rushing opening shifts independent of `α`).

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
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Probability
open scoped NNReal

/-! ### 1. `ℝ` / `ℝ≥0` Lifts of `SPDZ.macCheckProtocol` Completeness & Soundness -/

section SPDZMacCheckLifts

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

/-- For every modulus `q ≥ 2`, the per-party MAC error `(1 : ℝ≥0) / q` is strictly less than `1`
(non-vacuity bound). -/
theorem perPartyMac_error_lt_one {q : ℕ} (hq : 2 ≤ q) : ((1 : ℝ≥0) / q) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  have hpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast (show 1 < q by omega)

scoped grind_pattern perPartyMac_error_lt_one => (1 : ℝ≥0) / q

end SPDZMacCheckLifts

/-! ### 2. Standard SPDZ `SPDZCircuit.Active` Unanimous Abort (`2 / q`, No Blame Oracle) -/

section SPDZActiveUnanimousAbort

variable {q m inCount outCount : ℕ}

/-- Per-party input type for evaluating an arithmetic circuit with wire ownership `owner`: party `i`
supplies field elements for all input wires `j` with `owner j = i`. -/
abbrev SPDZPartyInput (q : ℕ) {m inCount : ℕ} (owner : Fin inCount → Fin m) (i : Fin m) : Type :=
  {j : Fin inCount // owner j = i} → ZMod q

/-- Assemble the global circuit input vector `Fin inCount → ZMod q` from per-party inputs. -/
@[expose] def assembleSPDZInputs (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) : Fin inCount → ZMod q :=
  fun j => t (owner j) ⟨j, rfl⟩

/-- Projection lemma for `assembleSPDZInputs`. -/
@[simp, scoped grind =]
theorem assembleSPDZInputs_apply (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) (j : Fin inCount) :
    assembleSPDZInputs owner t j = t (owner j) ⟨j, rfl⟩ := rfl

/-- Deterministic ideal `OptFunctionality` computing arithmetic circuit `C` over `ZMod q`
(defaulting missing corrupted inputs to `0`). -/
@[expose] noncomputable def spdzCircuitFunctionality
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    OptFunctionality (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) :=
  OptFunctionality.ofDeterministic fun xOpt _ =>
    C.eval (arithInterpretation (ZMod q)) fun j =>
      match xOpt (owner j) with
      | some f => f ⟨j, rfl⟩
      | none => 0

/-- Public view output emitted to a nonempty corrupt coalition `I` in standard SPDZ
(`SPDZCircuit.Active`). -/
@[ext] structure SPDZAdversaryView (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) where
  /-- Corrupt pre-check online transcript. -/
  transcript : AuthCircuitStaticShiftTranscript C I
  /-- Public random `MACCheck` weights. -/
  macWeights : Fin (circuitBatchLen C) → ZMod q

/-- Adversary output view for standard SPDZ (`SPDZCircuit.Active`): `none` when `I = ∅` and
`some view` when `I.Nonempty`. -/
abbrev SPDZActiveAdvOut (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) : Type :=
  Option (SPDZAdversaryView C I)

/-- Honest (zero-shift) static-shift adversary for `SPDZCircuit.Active`. -/
@[expose] def AuthCircuitStaticShiftAdversary.honest
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (I : Finset (Fin m)) :
    AuthCircuitStaticShiftAdversary C I where
  mulShifts := fun _ => (0, 0)
  outShifts := fun _ => 0
  deltaShift := fun _ _ => 0

/-- Convert an `AuthCircuitStaticShiftView` into an `ExecutionOutcome` with unanimous abort
(no blame oracle). -/
@[expose] def spdzActiveViewToOutcome {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    {I : Finset (Fin m)} (v : AuthCircuitStaticShiftView C I) :
    ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I (SPDZActiveAdvOut C I) :=
  let a : SPDZActiveAdvOut C I := if I.Nonempty then some ⟨v.transcript, v.macWeights⟩ else none
  match v.outcome with
  | some y => ⟨fun _ _ => some y, a⟩
  | none => ⟨fun _ _ => none, a⟩

/-- **Standard SPDZ `RealModel` over `SPDZCircuit.Active`**: for any nonempty coalition `I`,
executes `spdzStaticShiftSingleBatchReal` against any `AuthCircuitStaticShiftAdversary C I` with
unanimous delivery/abort and zero blame oracle; when `I = ∅` (all parties honest), no party is
corrupted so the protocol executes honestly with zero shifts. -/
@[expose] noncomputable def spdzActiveRealModel [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    RealModel.{0, 0} (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) where
  Adv I := if I.Nonempty then AuthCircuitStaticShiftAdversary C I else PUnit
  AdvOut {I} _ := SPDZActiveAdvOut C I
  exec {I} adv t :=
    let rawAdv : AuthCircuitStaticShiftAdversary C I :=
      if h : I.Nonempty then cast (by simp [h]) adv
      else AuthCircuitStaticShiftAdversary.honest C I
    (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t) rawAdv)).map
      spdzActiveViewToOutcome

/-- Honest adversary in `spdzActiveRealModel C owner`. -/
@[expose] def spdzActiveHonestAdv [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) : (spdzActiveRealModel C owner).Adv I :=
  if h : I.Nonempty then
    cast (by simp [spdzActiveRealModel, h]) (AuthCircuitStaticShiftAdversary.honest C I)
  else
    cast (by simp [spdzActiveRealModel, h]) PUnit.unit

private theorem spdzActiveRealModel_exec_honest [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    (spdzActiveRealModel C owner).exec (spdzActiveHonestAdv C owner I) t =
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
        (AuthCircuitStaticShiftAdversary.honest C I))).map spdzActiveViewToOutcome := by
  by_cases h : I.Nonempty
  · simp only [spdzActiveRealModel, spdzActiveHonestAdv, h, ↓reduceDIte]
    refine congrArg (PMF.map spdzActiveViewToOutcome) (congrArg ProbComp.eval
      (congrArg (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)) ?_))
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  · simp only [spdzActiveRealModel, spdzActiveHonestAdv, h, ↓reduceDIte]

private theorem ne_univ_of_card_le_sub_one [NeZero m] {I : Finset (Fin m)} (hI : I.card ≤ m - 1) :
    I ≠ Finset.univ := by
  intro huniv
  subst huniv
  have hcard : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  omega

/-- **Standard SPDZ honest completeness (`Pr = 1`)**: under the honest zero-shift adversary,
`spdzActiveRealModel` delivers the exact circuit output `C.eval ...` to every honest party with
probability `1`. -/
theorem spdzActive_honest_complete_prob [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    Pr[(spdzActiveRealModel C owner).exec (spdzActiveHonestAdv C owner I) t,
      {o | ∀ (i : Fin m) (hi : i ∉ I),
        o.honestOut i hi =
          some (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))}] = 1 := by
  have hIne := ne_univ_of_card_le_sub_one hI
  have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C I hIne
    (assembleSPDZInputs owner t) (AuthCircuitStaticShiftAdversary.honest C I) rfl rfl
  let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
  let E : Set (ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (SPDZActiveAdvOut C I)) :=
    {o | ∀ (i : Fin m) (hi : i ∉ I), o.honestOut i hi = some y}
  have hsupp : ∀ v ∈ (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y
      (AuthCircuitStaticShiftAdversary.honest C I))).support,
      spdzActiveViewToOutcome v ∈ E := by
    intro v hv
    have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y
      (AuthCircuitStaticShiftAdversary.honest C I) hv
    simp only [AuthCircuitStaticShiftAdversary.honest, and_self, decide_true, ↓reduceIte] at hvout
    intro _ _
    simp only [spdzActiveViewToOutcome, hvout]
  let μ := (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y
    (AuthCircuitStaticShiftAdversary.honest C I))).map spdzActiveViewToOutcome
  have hto : μ.toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator μ o) = ∑' o, μ o :=
      tsum_congr fun o => by
        by_cases hm : μ o = 0
        · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
        · have ho : o ∈ μ.support := (PMF.mem_support_iff μ o).mpr hm
          rw [PMF.mem_support_map_iff] at ho
          rcases ho with ⟨v, hv, rfl⟩
          exact Set.indicator_of_mem (hsupp v hv) _
    rw [hcongr, μ.tsum_coe]
  have hμeq : (spdzActiveRealModel C owner).exec (spdzActiveHonestAdv C owner I) t = μ := by
    rw [spdzActiveRealModel_exec_honest, heq]
  rw [← hμeq] at hto
  exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one

/-- **Standard SPDZ forged-output soundness (`Pr ≤ 2 / q`)**: for any coalition of size `≤ m - 1`
and any static-shift adversary, the probability that any honest party accepts an output different
from `C.eval ...` is at most `2 / q`. -/
theorem spdzActive_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1) (adv : (spdzActiveRealModel C owner).Adv I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    Pr[(spdzActiveRealModel C owner).exec adv t,
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y}] ≤ (2 : ℝ) / q := by
  intro y
  have hIne := ne_univ_of_card_le_sub_one hI
  let rawAdv : AuthCircuitStaticShiftAdversary C I :=
    if h : I.Nonempty then cast (by simp [spdzActiveRealModel, h]) adv
    else AuthCircuitStaticShiftAdversary.honest C I
  let E : Set (ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (SPDZActiveAdvOut C I)) :=
    {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
      o.honestOut i hi = some y' ∧ y' ≠ y}
  have hclose := (spdzStaticShiftSingleBatchReal_closeTo_sim C I hIne
    (assembleSPDZInputs owner t) rawAdv).map spdzActiveViewToOutcome E
  have hsim0 : ((ProbComp.eval (spdzStaticShiftSingleBatchSim C I y rawAdv)).map
      spdzActiveViewToOutcome).toOuterMeasure E = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hE => ?_
    rw [PMF.mem_support_map_iff] at ho
    rcases ho with ⟨v, hv, rfl⟩
    have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y rawAdv hv
    rcases hE with ⟨i, hi, y', hsome, hne⟩
    by_cases hok : rawAdv.mulShifts = (fun _ => (0, 0)) ∧ rawAdv.outShifts = (fun _ => 0) ∧
        rawAdv.deltaShift v.transcript v.macWeights = 0
    · simp only [hok, and_self, decide_true, ↓reduceIte] at hvout
      simp only [spdzActiveViewToOutcome, hvout, Option.some.injEq] at hsome
      exact hne hsome.symm
    · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte] at hvout
      simp [spdzActiveViewToOutcome, hvout] at hsome
  rw [hsim0, zero_add] at hclose
  have hne_top : (2 : ENNReal) / (q : ENNReal) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero)
  have hexec : (spdzActiveRealModel C owner).exec adv t =
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t) rawAdv)).map
        spdzActiveViewToOutcome := rfl
  change (((spdzActiveRealModel C owner).exec adv t).toOuterMeasure E).toReal ≤ (2 : ℝ) / q
  rw [hexec]
  have hreal := ENNReal.toReal_mono hne_top hclose
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hreal

private noncomputable def spdzActiveNonemptySim [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : AuthCircuitStaticShiftAdversary C I) :
    UnanimousAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      I (SPDZActiveAdvOut C I) where
  State := PUnit
  chooseInput tC := PMF.pure (fun i => some (tC i), ())
  decideUnanimous _ yC :=
    let y := yC ⟨I.min' hIne, Finset.min'_mem I hIne⟩
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv)).map fun v =>
      (v.outcome.isSome, some ⟨v.transcript, v.macWeights⟩)

private theorem spdzActive_map_sim_eq_ideal_nonempty [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : AuthCircuitStaticShiftAdversary C I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv)).map spdzActiveViewToOutcome =
      idealUnanimousAbort (spdzCircuitFunctionality C owner) I
        (spdzActiveNonemptySim C owner hIne adv) t := by
  intro y
  have hpatch : ∀ j : Fin inCount,
      (match patchOptInput I t (fun i => some (t i.val)) (owner j) with
        | some f => f ⟨j, rfl⟩
        | none => 0) = assembleSPDZInputs owner t j := fun j => by
    simp [patchOptInput_some_self, assembleSPDZInputs]
  simp only [idealUnanimousAbort, spdzCircuitFunctionality, OptFunctionality.ofDeterministic,
    spdzActiveNonemptySim, pmf_norm, hpatch]
  refine PMF.map_congr_on_support _ _ _ fun v hv => ?_
  have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y adv hv
  by_cases hok : adv.mulShifts = (fun _ => (0, 0)) ∧ adv.outShifts = (fun _ => 0) ∧
      adv.deltaShift v.transcript v.macWeights = 0
  · simp only [hok, and_self, decide_true, ↓reduceIte] at hvout
    simp only [spdzActiveViewToOutcome, hvout, hIne, Option.isSome_some, ↓reduceIte]
    rfl
  · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte] at hvout
    simp only [spdzActiveViewToOutcome, hvout, hIne, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]

private noncomputable def spdzActiveEmptySim
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    UnanimousAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      (∅ : Finset (Fin m)) (SPDZActiveAdvOut C (∅ : Finset (Fin m))) where
  State := PUnit
  chooseInput _ := PMF.pure (fun i => (Finset.notMem_empty i.val i.property).elim, ())
  decideUnanimous _ _ := PMF.pure (true, none)

private theorem spdzActive_empty_eq_ideal [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (adv : (spdzActiveRealModel C owner).Adv ∅) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    (spdzActiveRealModel C owner).exec adv t =
      idealUnanimousAbort (spdzCircuitFunctionality C owner) ∅ (spdzActiveEmptySim C owner) t := by
  have hIne : (∅ : Finset (Fin m)) ≠ Finset.univ := ne_univ_of_card_le_sub_one (Nat.zero_le _)
  have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C ∅ hIne
    (assembleSPDZInputs owner t) (AuthCircuitStaticShiftAdversary.honest C ∅) rfl rfl
  have hpatch : ∀ j : Fin inCount,
      (match patchOptInput (∅ : Finset (Fin m)) t
          (fun i => (Finset.notMem_empty i.val i.property).elim) (owner j) with
        | some f => f ⟨j, rfl⟩
        | none => 0) = assembleSPDZInputs owner t j := fun j => by
    simp [patchOptInput, assembleSPDZInputs]
  simp only [spdzActiveRealModel, Finset.not_nonempty_empty, ↓reduceDIte, heq,
    idealUnanimousAbort, spdzCircuitFunctionality, OptFunctionality.ofDeterministic,
    spdzActiveEmptySim, hpatch, pmf_norm]
  refine (PMF.bind_pure_comp _ _).symm.trans ?_
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans
    (PMF.bind_const _ _)
  have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C ∅
    (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))
    (AuthCircuitStaticShiftAdversary.honest C ∅) hv
  simp only [AuthCircuitStaticShiftAdversary.honest, and_self, decide_true, ↓reduceIte] at hvout
  simp only [Function.comp_apply, spdzActiveViewToOutcome, hvout, Finset.not_nonempty_empty,
    ↓reduceIte]

/-- **Standard SPDZ dishonest-majority `SecureWithAbort .unanimous` theorem**: over any prime field
`ZMod q`, `spdzActiveRealModel C owner` achieves
`SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q)` (and hence `.selective`) in the static-shift
single-batch withheld-output authenticated-preprocessing model of `SPDZCircuit.Active`
([DamgardPastroSmartZakarias2012], [DamgardKellerLarraiaPastroSchollSmart2013], `#5293`). -/
theorem spdzActive_secureWithAbort_unanimous [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q)
        (spdzActiveRealModel C owner) (spdzCircuitFunctionality C owner) ∧
      SecureWithAbort .selective (m - 1) ((2 : ℝ≥0) / q)
        (spdzActiveRealModel C owner) (spdzCircuitFunctionality C owner) := by
  have hunan : SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q)
      (spdzActiveRealModel C owner) (spdzCircuitFunctionality C owner) := by
    intro I hI adv
    have hIne := ne_univ_of_card_le_sub_one hI
    by_cases hCne : I.Nonempty
    · let rawAdv : AuthCircuitStaticShiftAdversary C I :=
        cast (by simp [spdzActiveRealModel, hCne]) adv
      refine ⟨spdzActiveNonemptySim C owner hCne rawAdv, fun t => ?_⟩
      have hmapEq := spdzActive_map_sim_eq_ideal_nonempty C owner hCne rawAdv t
      have hclose := (spdzStaticShiftSingleBatchReal_closeTo_sim C I hIne
        (assembleSPDZInputs owner t) rawAdv).map spdzActiveViewToOutcome
      have hq : (((2 : ℝ≥0) / q : ℝ≥0) : ENNReal) = 2 / (q : ENNReal) := by
        rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero),
          ENNReal.coe_ofNat, ENNReal.coe_natCast]
      have hexec : (spdzActiveRealModel C owner).exec adv t =
          (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
            rawAdv)).map spdzActiveViewToOutcome := by
        simp [spdzActiveRealModel, hCne, rawAdv]
      rw [hexec]
      dsimp only [idealAbortWithMode]
      have hcl : CloseTo
          ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
            rawAdv)).map spdzActiveViewToOutcome)
          (idealUnanimousAbort (spdzCircuitFunctionality C owner) I
            (spdzActiveNonemptySim C owner hCne rawAdv) t)
          (((2 : ℝ≥0) / q : ℝ≥0) : ENNReal) := by
        rw [← hmapEq, hq]
        exact hclose
      exact StatDistLe.of_forall_advantage_bind_le fun D =>
        Game.advantage_bind_le_of_closeTo hcl D
    · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
      subst hempty
      refine ⟨spdzActiveEmptySim C owner, fun t => ?_⟩
      rw [spdzActive_empty_eq_ideal C owner adv t]
      exact (StatDistLe.refl _).mono zero_le
  exact ⟨hunan, hunan.toSelective⟩

end SPDZActiveUnanimousAbort

/-! ### 3. Public-Transcript Per-Party MAC-Authenticated Opening Identifiable Abort (`1 / q`) -/

section PerPartyMacIdentifiableAbort

variable {q m inCount outCount : ℕ}

/-- Public broadcast transcript of a per-party MAC-authenticated circuit output opening over
`ZMod q`:
* `alpha`: global MAC key `α` revealed in the public verification phase after broadcasts are fixed;
* `offsets`: per-party MAC blinding offsets `β_{j, w}` committed in preprocessing and opened during
  verification;
* `opened`: each party `j`'s publicly broadcast `(v̂_{j, w}, t̂_{j, w})` share-and-MAC pair. -/
structure PerPartyOpeningTranscript (q m outCount : ℕ) where
  /-- Global MAC key `α` revealed during MAC verification. -/
  alpha : ZMod q
  /-- Per-party random MAC offsets `β_{j, w}`. -/
  offsets : Fin m → Fin outCount → ZMod q
  /-- Publicly broadcast value and MAC shares `(v̂_{j, w}, t̂_{j, w})`. -/
  opened : Fin m → Fin outCount → ZMod q × ZMod q

/-- **Purely public** per-party MAC verification predicate (zero coalition `I` and zero adversary
`adv` parameters): party `j` passes iff `t̂_{j, w} = α · v̂_{j, w} + β_{j, w}` for every output
wire `w : Fin outCount`. -/
@[expose] def publicPerPartyMacCheck (tr : PerPartyOpeningTranscript q m outCount) (j : Fin m) :
    Bool :=
  decide (∀ w : Fin outCount,
    (tr.opened j w).2 = tr.alpha * (tr.opened j w).1 + tr.offsets j w)

/-- **Purely public** blame identification function (zero coalition `I` and zero adversary `adv`
parameters): returns `none` if every party `j : Fin m` passes `publicPerPartyMacCheck`, and
otherwise returns `some j*` for the least party index `j* : Fin m` failing the MAC equation. -/
@[expose] def publicPerPartyMacBlame (tr : PerPartyOpeningTranscript q m outCount) :
    Option (Fin m) :=
  let bad : Finset (Fin m) := Finset.univ.filter fun j => !publicPerPartyMacCheck tr j
  if h : bad.Nonempty then some (bad.min' h) else none

/-- **Purely public** output reconstruction and blame decision (zero coalition `I` and zero
adversary `adv` parameters): if `publicPerPartyMacBlame tr = none`, reconstructs the additive
output vector `w ↦ ∑ j, (tr.opened j w).1`; otherwise aborts and outputs the blamed party. -/
@[expose] def publicPerPartyReconstruct (tr : PerPartyOpeningTranscript q m outCount) :
    Option (Fin outCount → ZMod q) × Option (Fin m) :=
  match publicPerPartyMacBlame tr with
  | none => (some (fun w => ∑ j : Fin m, (tr.opened j w).1), none)
  | some cheater => (none, some cheater)

/-- Rushing opening-phase adversary for the per-party MAC-authenticated broadcast opening protocol:
given the additive output shares `v` and blinding offsets `β` **before** `α` is revealed, chooses
additive value-and-tag shifts `(δ_{j, w}, γ_{j, w})` for every corrupted party `j ∈ I`. -/
structure PerPartyMacAdversary (q m outCount : ℕ) (I : Finset (Fin m)) where
  /-- Opening-phase shifts `(δ_{j, w}, γ_{j, w})` chosen independently of `α`. -/
  chooseShifts :
    (Fin m → Fin outCount → ZMod q) → (Fin m → Fin outCount → ZMod q) →
      (j : I) → Fin outCount → ZMod q × ZMod q

/-- Honest (zero-shift) adversary for `PerPartyMacAdversary`. -/
@[expose] def PerPartyMacAdversary.honest (q m outCount : ℕ) (I : Finset (Fin m)) :
    PerPartyMacAdversary q m outCount I where
  chooseShifts _ _ _ _ := (0, 0)

/-- Sample uniform additive shares `v : Fin m → Fin outCount → ZMod q` satisfying
`∑ j : Fin m, v j w = y w` for every output wire `w`. -/
@[expose] noncomputable def sampleAdditiveShares [NeZero q] [NeZero m]
    (y : Fin outCount → ZMod q) : PMF (Fin m → Fin outCount → ZMod q) :=
  (PMF.uniformOfFintype ({j : Fin m // j ≠ 0} → Fin outCount → ZMod q)).map fun rest j w =>
    if h : j = 0 then y w - ∑ k : {k : Fin m // k ≠ 0}, rest k w else rest ⟨j, h⟩ w

/-- Every share vector in the support of `sampleAdditiveShares y` sums to `y` on every wire `w`. -/
theorem sum_sampleAdditiveShares_of_mem_support [NeZero q] [NeZero m]
    {y : Fin outCount → ZMod q} {v : Fin m → Fin outCount → ZMod q}
    (hv : v ∈ (sampleAdditiveShares (m := m) y).support) (w : Fin outCount) :
    (∑ j : Fin m, v j w) = y w := by
  simp only [sampleAdditiveShares, PMF.mem_support_map_iff] at hv
  rcases hv with ⟨rest, _, rfl⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
  simp only [↓reduceDIte]
  have herase : (Finset.univ.erase (0 : Fin m)) = Finset.univ.filter (fun j : Fin m => j ≠ 0) := by
    ext x
    simp
  have hsum : (∑ x ∈ Finset.univ.erase (0 : Fin m),
      if h : x = 0 then y w - ∑ k : {k : Fin m // k ≠ 0}, rest k w else rest ⟨x, h⟩ w) =
      ∑ k : {k : Fin m // k ≠ 0}, rest k w := by
    rw [herase, ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin m => j ≠ 0)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x => by simp)
      (fun _ => by simp) (fun j _ => ?_)
    have hne : j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
    simp only [dite_eq_right hne]
    rfl
  rw [hsum, sub_add_cancel]

/-- Build the public broadcast transcript from shares `v`, offsets `β`, key `α`, and corrupt shifts
`shifts`. Honest parties `j ∉ I` faithfully broadcast `(v j w, α * v j w + β j w)`. -/
@[expose] def mkPerPartyTranscript {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) :
    PerPartyOpeningTranscript q m outCount where
  alpha := α
  offsets := β
  opened j w :=
    if hj : j ∈ I then
      (v j w + (shifts ⟨j, hj⟩ w).1, α * v j w + β j w + (shifts ⟨j, hj⟩ w).2)
    else
      (v j w, α * v j w + β j w)

/-- Every honest party `j ∉ I` always passes `publicPerPartyMacCheck`. -/
theorem publicPerPartyMacCheck_honest {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) {j : Fin m} (hj : j ∉ I) :
    publicPerPartyMacCheck (mkPerPartyTranscript v β α shifts) j = true := by
  simp [publicPerPartyMacCheck, mkPerPartyTranscript, hj]

/-- **Deterministic zero false accusation** of the purely public blame check: whenever
`publicPerPartyMacBlame` outputs `some cheater`, `cheater` necessarily belongs to `I` (derived
solely from honest MAC completeness, with zero coalition oracle in `publicPerPartyMacBlame`). -/
theorem publicPerPartyMacBlame_mem {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) {cheater : Fin m}
    (h : publicPerPartyMacBlame (mkPerPartyTranscript v β α shifts) = some cheater) :
    cheater ∈ I := by
  unfold publicPerPartyMacBlame at h
  by_cases hbad : (Finset.univ.filter fun j =>
      !publicPerPartyMacCheck (mkPerPartyTranscript v β α shifts) j).Nonempty
  · rw [dite_eq_left hbad] at h
    have hEq := Option.some.inj h
    have hmem := Finset.min'_mem _ hbad
    rw [hEq, Finset.mem_filter] at hmem
    by_contra hnot
    simp [publicPerPartyMacCheck_honest v β α shifts hnot] at hmem
  · rw [dite_eq_right hbad] at h
    cases h

private theorem publicPerPartyMacBlame_eq_none_of_all_true
    (tr : PerPartyOpeningTranscript q m outCount) (hall : ∀ j, publicPerPartyMacCheck tr j = true) :
    publicPerPartyMacBlame tr = none := by
  unfold publicPerPartyMacBlame
  have hnot : ¬ (Finset.univ.filter fun j => !publicPerPartyMacCheck tr j).Nonempty := by
    intro ⟨j, hj⟩
    rw [Finset.mem_filter] at hj
    simp [hall j] at hj
  rw [dite_eq_right hnot]

/-- **Genuine public-transcript per-party MAC-authenticated identifiable-abort protocol**:
evaluates arithmetic circuit `C` over `ZMod q`, additively shares the output with per-party MACs
under a fresh uniform `α ← U(ZMod q)`, collects corrupt opening shifts chosen before `α` is
revealed, and applies the purely public `publicPerPartyReconstruct tr` (zero `{I}` or `adv`
arguments). -/
@[expose] noncomputable def perPartyMacIdAbortRealModel [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    BlamedRealModel.{0} (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) where
  Adv I := PerPartyMacAdversary q m outCount I
  AdvOut _ := Option (PerPartyOpeningTranscript q m outCount)
  exec {I} adv t :=
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    (sampleAdditiveShares (m := m) y).bind fun v =>
      (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
        (PMF.uniformOfFintype (ZMod q)).map fun α =>
          let tr := mkPerPartyTranscript v β α (adv.chooseShifts v β)
          let dec := publicPerPartyReconstruct tr
          ⟨⟨fun _ _ => dec.1, if I.Nonempty then some tr else none⟩, dec.2⟩

/-- **Honest completeness (`Pr = 1`)** of `perPartyMacIdAbortRealModel`: under the honest zero-shift
adversary, every honest party receives `some (C.eval ...)` with `blame = none` with probability `1`.
-/
theorem perPartyMacIdAbort_honest_complete_prob [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    Pr[(perPartyMacIdAbortRealModel C owner).exec (PerPartyMacAdversary.honest q m outCount I) t,
      {o | (∀ (i : Fin m) (hi : i ∉ I), o.outcome.honestOut i hi = some y) ∧ o.blame = none}] =
      1 := by
  intro y
  let μ : PMF (IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyOpeningTranscript q m outCount))) :=
    (perPartyMacIdAbortRealModel C owner).exec (PerPartyMacAdversary.honest q m outCount I) t
  let E : Set (IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyOpeningTranscript q m outCount))) :=
    {o | (∀ (i : Fin m) (hi : i ∉ I), o.outcome.honestOut i hi = some y) ∧ o.blame = none}
  have hall : ∀ o ∈ μ.support, o ∈ E := by
    intro o ho
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨v, hv, ho⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨β, _, ho⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨α, _, rfl⟩
    have hchk : ∀ j : Fin m,
        publicPerPartyMacCheck (mkPerPartyTranscript (I := I) v β α fun _ _ => (0, 0)) j =
          true := fun j => by
      simp [publicPerPartyMacCheck, mkPerPartyTranscript]
    have hblame := publicPerPartyMacBlame_eq_none_of_all_true _ hchk
    have hsum : (fun w => ∑ j : Fin m,
        ((mkPerPartyTranscript (I := I) v β α fun _ _ => (0, 0)).opened j w).1) = y := by
      funext w
      have hval : (∑ j : Fin m,
          ((mkPerPartyTranscript (I := I) v β α fun _ _ => (0, 0)).opened j w).1) =
          ∑ j : Fin m, v j w :=
        Finset.sum_congr rfl fun j _ => by simp [mkPerPartyTranscript]
      rw [hval, sum_sampleAdditiveShares_of_mem_support hv w]
    refine ⟨fun _ _ => ?_, ?_⟩
    · simp only [PerPartyMacAdversary.honest, publicPerPartyReconstruct, hblame, hsum]
    · simp only [PerPartyMacAdversary.honest, publicPerPartyReconstruct, hblame]
  have hto : μ.toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator μ o) = ∑' o, μ o :=
      tsum_congr fun o => by
        by_cases hm : μ o = 0
        · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
        · exact Set.indicator_of_mem (hall o ((PMF.mem_support_iff μ o).mpr hm)) _
    rw [hcongr, μ.tsum_coe]
  exact congrArg ENNReal.toReal hto |>.trans ENNReal.toReal_one

/-- **Deterministic zero false accusation (`Pr = 0`)** of `perPartyMacIdAbortRealModel`: for every
coalition `I` and every rushing adversary `adv`, `publicPerPartyMacBlame` never accuses an honest
party. -/
theorem perPartyMacIdAbort_noFalseAccusation_prob [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (adv : PerPartyMacAdversary q m outCount I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    Pr[(perPartyMacIdAbortRealModel C owner).exec adv t, {o | ¬ o.NoFalseAccusation}] = 0 := by
  have hz : ((perPartyMacIdAbortRealModel C owner).exec adv t).toOuterMeasure
      {o | ¬ o.NoFalseAccusation} = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun o ho hbad => hbad ?_
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨v, _, ho⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨β, _, ho⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨α, _, rfl⟩
    intro cheater hc
    unfold publicPerPartyReconstruct at hc
    cases hbl : publicPerPartyMacBlame (mkPerPartyTranscript v β α (adv.chooseShifts v β)) with
    | none => simp [hbl] at hc
    | some c =>
      simp only [hbl, Option.some.injEq] at hc
      exact hc ▸ publicPerPartyMacBlame_mem v β α (adv.chooseShifts v β) hbl
  exact congrArg ENNReal.toReal hz |>.trans ENNReal.toReal_zero

private theorem publicPerPartyMacBlame_isSome_of_ne_badAlpha [Fact (Nat.Prime q)]
    {I : Finset (Fin m)} (v β : Fin m → Fin outCount → ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q)
    {j₀ : I} {w₀ : Fin outCount} (hδ : (shifts j₀ w₀).1 ≠ 0) {α : ZMod q}
    (hα : α ≠ (shifts j₀ w₀).2 * (shifts j₀ w₀).1⁻¹) :
    (publicPerPartyMacBlame (mkPerPartyTranscript v β α shifts)).isSome := by
  have hfail : publicPerPartyMacCheck (mkPerPartyTranscript v β α shifts) j₀.val = false := by
    rw [publicPerPartyMacCheck, decide_eq_false_iff_not]
    intro hall
    have heq := hall w₀
    simp only [mkPerPartyTranscript, j₀.property, ↓reduceDIte] at heq
    have hmul : α * (shifts j₀ w₀).1 = (shifts j₀ w₀).2 := by
      have h1 : α * v j₀.val w₀ + β j₀.val w₀ + (shifts j₀ w₀).2 =
          α * v j₀.val w₀ + β j₀.val w₀ + α * (shifts j₀ w₀).1 := by
        simpa [mul_add, add_assoc, add_comm, add_left_comm] using heq
      exact (add_left_cancel h1).symm
    apply hα
    calc α = α * ((shifts j₀ w₀).1 * (shifts j₀ w₀).1⁻¹) := by
          rw [mul_inv_cancel₀ hδ, mul_one]
      _ = (α * (shifts j₀ w₀).1) * (shifts j₀ w₀).1⁻¹ := by rw [mul_assoc]
      _ = (shifts j₀ w₀).2 * (shifts j₀ w₀).1⁻¹ := by rw [hmul]
  have hbad : (Finset.univ.filter fun j =>
      !publicPerPartyMacCheck (mkPerPartyTranscript v β α shifts) j).Nonempty :=
    ⟨j₀.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfail]⟩⟩
  unfold publicPerPartyMacBlame
  rw [dite_eq_left hbad]
  rfl

private theorem prob_uniform_zmod_singleton [Fact (Nat.Prime q)] (αStar : ZMod q) :
    Pr[PMF.uniformOfFintype (ZMod q), {α | α = αStar}] ≤ ((1 : ℝ≥0) / q : ℝ) := by
  have hto : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {α | α = αStar} =
      (q : ENNReal)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    rw [Finset.sum_eq_single αStar]
    · simp [Set.indicator, ZMod.card]
    · intro x _ hne
      simp [Set.indicator, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  change ((PMF.uniformOfFintype (ZMod q)).toOuterMeasure {α | α = αStar}).toReal ≤ _
  rw [hto, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [one_div]

private theorem sum_opened_eq_of_zero_valShifts {I : Finset (Fin m)}
    {y : Fin outCount → ZMod q} {v : Fin m → Fin outCount → ZMod q}
    (β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q)
    (hv : ∀ w, (∑ j : Fin m, v j w) = y w)
    (hzero : ∀ j w, (shifts j w).1 = 0) :
    (fun w => ∑ j : Fin m, ((mkPerPartyTranscript v β α shifts).opened j w).1) = y := by
  funext w
  rw [← hv w]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I
  · simp [mkPerPartyTranscript, hj, hzero ⟨j, hj⟩ w]
  · simp [mkPerPartyTranscript, hj]

private theorem perPartyMac_forged_step_le [Fact (Nat.Prime q)] {I : Finset (Fin m)}
    (y : Fin outCount → ZMod q) (v β : Fin m → Fin outCount → ZMod q)
    (hv : ∀ w, (∑ j : Fin m, v j w) = y w)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        let tr := mkPerPartyTranscript v β α shifts
        let dec := publicPerPartyReconstruct tr
        (⟨⟨fun _ _ => dec.1, if I.Nonempty then some tr else none⟩, dec.2⟩ :
          IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
            (Option (PerPartyOpeningTranscript q m outCount)))).toOuterMeasure
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.outcome.honestOut i hi = some y' ∧ y' ≠ y} ≤ (q : ENNReal)⁻¹ := by
  by_cases hzero : ∀ j w, (shifts j w).1 = 0
  · have hz : ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        let tr := mkPerPartyTranscript v β α shifts
        let dec := publicPerPartyReconstruct tr
        (⟨⟨fun _ _ => dec.1, if I.Nonempty then some tr else none⟩, dec.2⟩ :
          IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
            (Option (PerPartyOpeningTranscript q m outCount)))).toOuterMeasure
        {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
          o.outcome.honestOut i hi = some y' ∧ y' ≠ y} = 0 := by
      refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun o ho hE => ?_
      rw [PMF.mem_support_map_iff] at ho
      rcases ho with ⟨α, _, rfl⟩
      rcases hE with ⟨i, hi, y', hsome, hne⟩
      unfold publicPerPartyReconstruct at hsome
      cases hbl : publicPerPartyMacBlame (mkPerPartyTranscript v β α shifts) with
      | none =>
        simp only [hbl, Option.some.injEq] at hsome
        have hsum := sum_opened_eq_of_zero_valShifts β α shifts hv hzero
        exact hne (hsome.symm.trans hsum)
      | some c => simp [hbl] at hsome
    rw [hz]
    exact zero_le
  · push Not at hzero
    obtain ⟨j₀, w₀, hδ⟩ := hzero
    let αStar : ZMod q := (shifts j₀ w₀).2 * (shifts j₀ w₀).1⁻¹
    rw [PMF.toOuterMeasure_map_apply]
    calc (PMF.uniformOfFintype (ZMod q)).toOuterMeasure _
        ≤ (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {α | α = αStar} := by
          refine (PMF.uniformOfFintype (ZMod q)).toOuterMeasure.mono fun α hα => ?_
          by_contra hne
          have hisSome := publicPerPartyMacBlame_isSome_of_ne_badAlpha v β shifts hδ hne
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hisSome
          rcases hα with ⟨i, hi, y', hsome, _⟩
          simp [publicPerPartyReconstruct, hc] at hsome
      _ = (q : ENNReal)⁻¹ := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_single αStar]
          · simp [Set.indicator, ZMod.card]
          · intro x _ hne
            simp [Set.indicator, hne]
          · intro h
            exact (h (Finset.mem_univ _)).elim

/-- **Per-party MAC forged-output soundness (`Pr ≤ 1 / q`)**: over any prime field `ZMod q`,
for any coalition `I` and any rushing opening adversary `adv`, the probability that any honest party
accepts an output differing from `C.eval ...` is at most `1 / q`. -/
theorem perPartyMacIdAbort_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (adv : PerPartyMacAdversary q m outCount I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    Pr[(perPartyMacIdAbortRealModel C owner).exec adv t,
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.outcome.honestOut i hi = some y' ∧ y' ≠ y}] ≤ (1 : ℝ) / q := by
  intro y
  let E : Set (IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyOpeningTranscript q m outCount))) :=
    {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
      o.outcome.honestOut i hi = some y' ∧ y' ≠ y}
  have hle : ((perPartyMacIdAbortRealModel C owner).exec adv t).toOuterMeasure E ≤
      (q : ENNReal)⁻¹ := by
    change ((sampleAdditiveShares (m := m) y).bind fun v =>
      (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
        (PMF.uniformOfFintype (ZMod q)).map fun α =>
          let tr := mkPerPartyTranscript v β α (adv.chooseShifts v β)
          let dec := publicPerPartyReconstruct tr
          (⟨⟨fun _ _ => dec.1, if I.Nonempty then some tr else none⟩, dec.2⟩ :
            IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
              (Option (PerPartyOpeningTranscript q m outCount)))).toOuterMeasure E ≤
      (q : ENNReal)⁻¹
    rw [PMF.toOuterMeasure_bind_apply]
    calc (∑' v, (sampleAdditiveShares (m := m) y) v * _)
        ≤ ∑' v, (sampleAdditiveShares (m := m) y) v * (q : ENNReal)⁻¹ := by
          refine tsum_le_tsum fun v => ?_
          by_cases hv0 : (sampleAdditiveShares (m := m) y) v = 0
          · simp [hv0]
          · refine mul_le_mul_right ?_ _
            rw [PMF.toOuterMeasure_bind_apply]
            calc (∑' β, (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)) β * _)
                ≤ ∑' β, (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)) β *
                    (q : ENNReal)⁻¹ :=
                  tsum_le_tsum fun β =>
                    mul_le_mul_right (perPartyMac_forged_step_le y v β
                      (sum_sampleAdditiveShares_of_mem_support ((PMF.mem_support_iff _ v).mpr hv0))
                      (adv.chooseShifts v β)) _
              _ = (q : ENNReal)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = (q : ENNReal)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hne_top : (q : ENNReal)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero)
  have hreal := ENNReal.toReal_mono hne_top hle
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at hreal
  exact hreal

private def perPartyMacSimDec {I : Finset (Fin m)} (v β : Fin m → Fin outCount → ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) (α : ZMod q) :
    Sum (I × Option (PerPartyOpeningTranscript q m outCount))
      (Option (PerPartyOpeningTranscript q m outCount)) :=
  let tr := mkPerPartyTranscript v β α shifts
  match hbl : publicPerPartyMacBlame tr with
  | none => .inr (some tr)
  | some cheater => .inl (⟨cheater, publicPerPartyMacBlame_mem v β α shifts hbl⟩, some tr)

private noncomputable def perPartyMacSim [NeZero q] [NeZero m]
    (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : PerPartyMacAdversary q m outCount I) :
    IdentifiableAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      I (Option (PerPartyOpeningTranscript q m outCount)) where
  State := PUnit
  chooseInput tC := PMF.pure (fun i => some (tC i), ())
  decideOutcome _ yC :=
    let y := yC ⟨I.min' hIne, Finset.min'_mem I hIne⟩
    (sampleAdditiveShares (m := m) y).bind fun v =>
      (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
        (PMF.uniformOfFintype (ZMod q)).map (perPartyMacSimDec v β (adv.chooseShifts v β))

private noncomputable def perPartyMacEmptySim (owner : Fin inCount → Fin m) :
    IdentifiableAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      ∅ (Option (PerPartyOpeningTranscript q m outCount)) where
  State := PUnit
  chooseInput _ := PMF.pure (fun i => (Finset.notMem_empty i.val i.property).elim, ())
  decideOutcome _ _ := PMF.pure (.inr none)

private theorem perPartyMacSimDec_of_none {I : Finset (Fin m)} (v β : Fin m → Fin outCount → ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) (α : ZMod q)
    (h : publicPerPartyMacBlame (mkPerPartyTranscript v β α shifts) = none) :
    perPartyMacSimDec v β shifts α = .inr (some (mkPerPartyTranscript v β α shifts)) := by
  unfold perPartyMacSimDec
  dsimp only
  split <;> simp_all

private theorem perPartyMacSimDec_of_some {I : Finset (Fin m)} (v β : Fin m → Fin outCount → ZMod q)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) (α : ZMod q) {c : Fin m}
    (h : publicPerPartyMacBlame (mkPerPartyTranscript v β α shifts) = some c) :
    perPartyMacSimDec v β shifts α =
      .inl (⟨c, publicPerPartyMacBlame_mem v β α shifts h⟩,
        some (mkPerPartyTranscript v β α shifts)) := by
  unfold perPartyMacSimDec
  dsimp only
  split
  · next hbl => simp [h] at hbl
  · next cheater hbl =>
    have hceq : cheater = c := Option.some.inj (hbl.symm.trans h)
    subst hceq
    rfl

private theorem perPartyMac_alpha_step_close [Fact (Nat.Prime q)] {I : Finset (Fin m)}
    (y : Fin outCount → ZMod q) (v β : Fin m → Fin outCount → ZMod q)
    (hv : ∀ w, (∑ j : Fin m, v j w) = y w)
    (shifts : (j : I) → Fin outCount → ZMod q × ZMod q) :
    StatDistLe
      ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        let tr := mkPerPartyTranscript v β α shifts
        let dec := publicPerPartyReconstruct tr
        (⟨⟨fun _ _ => dec.1, some tr⟩, dec.2⟩ :
          IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
            (Option (PerPartyOpeningTranscript q m outCount))))
      ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        match perPartyMacSimDec v β shifts α with
        | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
        | .inr a => ⟨⟨fun _ _ => some y, a⟩, none⟩)
      ((1 : ℝ≥0) / q) := by
  by_cases hzero : ∀ j w, (shifts j w).1 = 0
  · have hfn : (fun α : ZMod q =>
        let tr := mkPerPartyTranscript v β α shifts
        let dec := publicPerPartyReconstruct tr
        (⟨⟨fun _ _ => dec.1, some tr⟩, dec.2⟩ :
          IdentifiableAbortOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
            (Option (PerPartyOpeningTranscript q m outCount)))) =
      (fun α : ZMod q =>
        match perPartyMacSimDec v β shifts α with
        | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
        | .inr a => ⟨⟨fun _ _ => some y, a⟩, none⟩) := by
      funext α
      cases hbl : publicPerPartyMacBlame (mkPerPartyTranscript v β α shifts) with
      | none =>
        have hsum := sum_opened_eq_of_zero_valShifts β α shifts hv hzero
        simp only [publicPerPartyReconstruct, hbl, perPartyMacSimDec_of_none v β shifts α hbl, hsum]
      | some c =>
        simp only [publicPerPartyReconstruct, hbl, perPartyMacSimDec_of_some v β shifts α hbl]
    rw [hfn]
    exact (StatDistLe.refl _).mono zero_le
  · push Not at hzero
    obtain ⟨j₀, w₀, hδ⟩ := hzero
    let αStar : ZMod q := (shifts j₀ w₀).2 * (shifts j₀ w₀).1⁻¹
    refine StatDistLe.of_map_eq_off_bad (PMF.uniformOfFintype (ZMod q)) _ _ {α | α = αStar}
      (fun α hne => ?_) (prob_uniform_zmod_singleton αStar)
    have hisSome := publicPerPartyMacBlame_isSome_of_ne_badAlpha v β shifts hδ hne
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hisSome
    simp only [publicPerPartyReconstruct, hc, perPartyMacSimDec_of_some v β shifts α hc]

private theorem perPartyMac_empty_eq_ideal [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (adv : PerPartyMacAdversary q m outCount ∅) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    (perPartyMacIdAbortRealModel C owner).exec adv t =
      idealIdentifiableAbort (spdzCircuitFunctionality C owner) ∅
        (perPartyMacEmptySim (outCount := outCount) owner) t := by
  have hpatch : ∀ j : Fin inCount,
      (match patchOptInput (∅ : Finset (Fin m)) t
          (fun i => (Finset.notMem_empty i.val i.property).elim) (owner j) with
        | some f => f ⟨j, rfl⟩
        | none => 0) = assembleSPDZInputs owner t j := fun j => by
    simp [patchOptInput, assembleSPDZInputs]
  simp only [perPartyMacIdAbortRealModel, idealIdentifiableAbort, spdzCircuitFunctionality,
    OptFunctionality.ofDeterministic, perPartyMacEmptySim, hpatch, Finset.not_nonempty_empty,
    ↓reduceIte, pmf_norm]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans
    (PMF.bind_const _ _)
  refine (congrArg (PMF.bind _) (funext fun β => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.map · _) (funext fun α => ?_)).trans (PMF.map_const _ _)
  have hzero : ∀ j : (∅ : Finset (Fin m)), ∀ w, (adv.chooseShifts v β j w).1 = 0 := fun j =>
    (Finset.notMem_empty j.val j.property).elim
  have hchk : ∀ j : Fin m,
      publicPerPartyMacCheck (mkPerPartyTranscript v β α (adv.chooseShifts v β)) j = true :=
    fun j => publicPerPartyMacCheck_honest v β α (adv.chooseShifts v β)
      (Finset.notMem_empty j)
  have hbl := publicPerPartyMacBlame_eq_none_of_all_true _ hchk
  have hsum := sum_opened_eq_of_zero_valShifts β α (adv.chooseShifts v β)
    (sum_sampleAdditiveShares_of_mem_support hv) hzero
  simp only [publicPerPartyReconstruct, hbl, hsum]
  rfl

/-- **Dishonest-majority public-transcript per-party MAC `IdentifiableAbort` theorem**: over any
prime field `ZMod q` and `m ≥ 1` parties, `perPartyMacIdAbortRealModel C owner` (with purely public
blame `publicPerPartyMacBlame` taking zero coalition/adversary arguments) achieves
`IdentifiableAbort (m - 1) ((1 : ℝ≥0) / q)` and `SecureWithAbort .unanimous (m - 1) ((1 : ℝ≥0) / q)`
for any arithmetic circuit `C`. -/
theorem perPartyMacIdAbort_identifiableAbort [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    IdentifiableAbort (m - 1) ((1 : ℝ≥0) / q)
        (perPartyMacIdAbortRealModel C owner) (spdzCircuitFunctionality C owner) ∧
      SecureWithAbort .unanimous (m - 1) ((1 : ℝ≥0) / q)
        (perPartyMacIdAbortRealModel C owner).toRealModel (spdzCircuitFunctionality C owner) := by
  have hid : IdentifiableAbort (m - 1) ((1 : ℝ≥0) / q)
      (perPartyMacIdAbortRealModel C owner) (spdzCircuitFunctionality C owner) := by
    intro I _ adv
    change PerPartyMacAdversary q m outCount I at adv
    by_cases hCne : I.Nonempty
    · refine ⟨perPartyMacSim owner hCne adv, fun t => ?_⟩
      let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
      have hpatch : ∀ j : Fin inCount,
          (match patchOptInput I t (fun i => some (t i.val)) (owner j) with
            | some f => f ⟨j, rfl⟩
            | none => 0) = assembleSPDZInputs owner t j := fun j => by
        simp [patchOptInput_some_self, assembleSPDZInputs]
      simp only [perPartyMacIdAbortRealModel, idealIdentifiableAbort, spdzCircuitFunctionality,
        OptFunctionality.ofDeterministic, perPartyMacSim, hCne, hpatch, ↓reduceIte, pmf_norm]
      refine StatDistLe.bind_right _ fun v hv => StatDistLe.bind_right _ fun β _ => ?_
      have hstep := perPartyMac_alpha_step_close y v β
        (sum_sampleAdditiveShares_of_mem_support hv) (adv.chooseShifts v β)
      convert hstep using 2
      funext α
      rcases perPartyMacSimDec v β (adv.chooseShifts v β) α with ⟨cheater, a⟩ | a <;> rfl
    · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
      subst hempty
      refine ⟨perPartyMacEmptySim (outCount := outCount) owner, fun t => ?_⟩
      rw [perPartyMac_empty_eq_ideal C owner adv t]
      exact (StatDistLe.refl _).mono zero_le
  exact ⟨hid, hid.toUnanimousAbort⟩

end PerPartyMacIdentifiableAbort

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
