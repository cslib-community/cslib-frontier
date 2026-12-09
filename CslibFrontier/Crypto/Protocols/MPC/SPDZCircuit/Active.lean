/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Foundations.Data.Fin.NeZero
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Static-Shift Single-Batch SPDZ Online Simulation with Withheld Outputs

**Intermediate step** (not the full active SPDZ online-phase security theorem of
[DamgardPastroSmartZakarias2012], Fig. 1 or [DamgardKellerLarraiaPastroSchollSmart2013], Fig. 10;
tracked under #5293).

This module extends `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit` from passive honest-opening
privacy to a restricted single-batch simulation-with-abort bound against static-corruption
dishonest-majority coalitions `I ≠ Finset.univ` (`|I| ≤ m - 1`) in the ideal authenticated-
preprocessing hybrid, where opening errors are static additive shifts and `res.openedOutputs` is
withheld until the single-batch `MACCheck` accepts.

## Remaining gaps vs. full active SPDZ security (tracked under #5293)

* **Withheld `openedOutputs` in a single-batch check (load-bearing):**
  `spdzStaticShiftSingleBatchReal` passes both all multiplication mask openings `(d_g, e_g)` and
  all output openings `res.openedOutputs` into a *single* batch `circuitPartyCheckInput`, yet
  `res.openedOutputs` is omitted from `AuthCircuitStaticShiftTranscript` (so `adv.deltaShift` does
  not receive `res.openedOutputs`, even though a real corrupt party uses `res.openedOutputs` to
  form its output-entry `checkResidual`) and `outcome` is `none` upon abort. Withholding
  `res.openedOutputs` prior to verification is load-bearing for a single-batch check: for
  `C(x₀, x₁) = x₀ * x₁` on `x = (0, x₁)` with `mulShifts = (1, 0)` and `outShifts = 0`,
  `mulOnline` yields output secret `x₀ * x₁ + 1 * x₁ = x₁`, so opening `res.openedOutputs 0 = x₁`
  before checking multiplication MACs would leak the honest input `x₁` even though
  `C.eval (0, x₁) = 0` and `MACCheck` subsequently aborts. Real SPDZ prevents this selective-
  failure leakage with a **two-stage** check (checking multiplication mask openings before honest
  parties open output shares, and opening/checking outputs only if Stage 1 passes).
* **Static opening shifts:** `mulShifts` and `outShifts` are fixed in advance rather than chosen
  adaptively gate-by-gate from prior opened mask shares.
* **Abstracted `MACCheck` transport and ideal preprocessing:** the commit-then-open transport of
  `macCheckProtocol` and individual honest residuals are abstracted to the summed equation
  `(∑ i, checkResidual (checkIn i)) + deltaShift = 0`, inputs and triples are sampled ideally, and
  no PPT efficiency certificate or `MPC.Malicious.StatisticallyMaliciousSecure` instance is proved.

## Model

* **Authenticated preprocessing (`sampleAuthShare`):** samples a uniform global MAC key
  `alpha ← U(ZMod q)` with uniform additive key shares `keyShares`, fresh additive value and MAC
  shares for each circuit input `x i` (`delta = 0`), and fresh authenticated Beaver triples via
  `sampleCircuitTriples`.
* **Static-shift adversary (`AuthCircuitStaticShiftAdversary`):** chooses static additive opening
  errors `mulShifts` on every multiplication gate's opened mask pair `(d_g, e_g)` and `outShifts`
  on every opened circuit output, plus a transcript-and-weight-adaptive additive shift `deltaShift`
  on the corrupt parties' `MACCheck` residual sum (depending on `corruptKeyShares`,
  `corruptInputs`, `corruptTriples`, all `m` parties' honest multiplication-mask shares `mulMsgs`,
  `corruptOutputs`, and the public `MACCheck` weights, but *not* `res.openedOutputs`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitStaticShiftTranscript`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitStaticShiftAdversary`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitStaticShiftView`: corrupt pre-check transcript
  (excluding `openedOutputs`), static-shift adversary, and joint view with optional honest output
  (`none` = abort).
* `Cslib.Crypto.Protocols.MPC.SPDZ.sampleAuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzStaticShiftSingleBatchReal`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzStaticShiftSingleBatchSim`: authenticated input sampler,
  single-batch withheld-output real execution, and ideal-world simulator with abort (given only
  `y = C.eval x` and `adv`).

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.mem_support_sampleAuthShare`: support characterization of
  `sampleAuthShare` (`Valid alpha`, `secret = s`, `delta = 0`).
* `Cslib.Crypto.Protocols.MPC.SPDZ.outcome_of_mem_support_spdzStaticShiftSingleBatchSim`: exact
  outcome characterization on the support of `spdzStaticShiftSingleBatchSim` (implying ideal-world
  correctness `v.outcome = some y ∨ v.outcome = none`).
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts`:
  exact (`0`-error) simulation when `mulShifts = 0` and `outShifts = 0` (for every `[NeZero q]`).
* `Cslib.Crypto.Protocols.MPC.SPDZ.toOuterMeasure_spdzStaticShiftSingleBatchReal_accept_le`: when
  any static opening shift is nonzero and `q` is prime, acceptance probability is at most `2 / q`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzStaticShiftSingleBatchReal_closeTo_sim`: intermediate step
  proving `CloseTo` distance at most `2 / q` between `spdzStaticShiftSingleBatchReal` and
  `spdzStaticShiftSingleBatchSim` under withheld `openedOutputs` (#5293).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open scoped BigOperators ENNReal
open Cslib Cslib.Circuits Cslib.Probability

/-- Pre-`MACCheck` online transcript visible to coalition `I` in the withheld-output single-batch
model: corrupt additive shares of the global MAC key `alpha`, corrupt authenticated input shares,
and the online circuit trace (`corruptTriples`, all `m` parties' honest multiplication-mask shares
`mulMsgs`, and `corruptOutputs`). Note that `res.openedOutputs` is intentionally omitted here
(tracked under #5293). -/
@[ext] structure AuthCircuitStaticShiftTranscript {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupted parties' additive shares of the global MAC key `alpha`. -/
  corruptKeyShares : I → ZMod q
  /-- Corrupted parties' authenticated input shares. -/
  corruptInputs : Fin inCount → CorruptAuthShare I q
  /-- Corrupted triple shares, all parties' honest mask-opening shares, and corrupt outputs. -/
  trace : AuthCircuitOnlineTrace C I

/-- Static-opening-shift adversary for single-batch withheld-output SPDZ online evaluation of `C`
corrupting coalition `I`: static additive errors `mulShifts` / `outShifts` on opened masks and
outputs, and a residual shift `deltaShift` adaptive in the pre-output-opening corrupt transcript
and public `MACCheck` weights (not seeing `res.openedOutputs`; tracked under #5293). -/
structure AuthCircuitStaticShiftAdversary {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Static additive errors added to each multiplication gate's opened mask pair `(d_g, e_g)`. -/
  mulShifts : ProgramMulGate C.program → ZMod q × ZMod q
  /-- Static additive errors added to each opened circuit output. -/
  outShifts : Fin outCount → ZMod q
  /-- Residual shift added to the `MACCheck` residual sum, adaptive in transcript and weights. -/
  deltaShift : AuthCircuitStaticShiftTranscript C I → (Fin (circuitBatchLen C) → ZMod q) → ZMod q

/-- Full joint view of the static-shift single-batch withheld-output SPDZ online execution: the
corrupt pre-check transcript (without `openedOutputs`), the uniform public `MACCheck` weights, and
the honest parties' outcome (`some y` on accept, `none` on abort). -/
@[ext] structure AuthCircuitStaticShiftView {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupt pre-check online transcript (excluding `openedOutputs`). -/
  transcript : AuthCircuitStaticShiftTranscript C I
  /-- Uniform public weights used in batch `MACCheck`. -/
  macWeights : Fin (circuitBatchLen C) → ZMod q
  /-- Honest parties' output (`none` on abort). -/
  outcome : Option (Fin outCount → ZMod q)

private def AuthCircuitStaticShiftView.abort {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount} {I : Finset (Fin m)}
    (v : AuthCircuitStaticShiftView C I) : AuthCircuitStaticShiftView C I :=
  { v with outcome := none }

/-- Sample a fresh uniform authenticated sharing of scalar `s` under MAC key `alpha` (`delta = 0`).
-/
@[expose] noncomputable def sampleAuthShare (q m : ℕ) [NeZero q] (alpha s : ZMod q) :
    ProbComp (AuthShare q m) := do
  let valShares ← ProbComp.sampleAdditiveShares m s
  let macShares ← ProbComp.sampleAdditiveShares m (alpha * s)
  return ⟨0, valShares, macShares⟩

private noncomputable def sampleSimAuthShare (q m : ℕ) [NeZero q] (I : Finset (Fin m)) :
    ProbComp (CorruptAuthShare I q) := do
  let valShares ← ProbComp.uniform (I → ZMod q)
  let macShares ← ProbComp.uniform (I → ZMod q)
  return ⟨0, valShares, macShares⟩

/-- Every authenticated share in the support of `sampleAuthShare q m alpha s` is valid under
`alpha`, encodes secret `s`, and has public shift `delta = 0`. -/
theorem mem_support_sampleAuthShare {q m : ℕ} [NeZero q] [NeZero m]
    (alpha s : ZMod q) {a : AuthShare q m}
    (ha : a ∈ (ProbComp.eval (sampleAuthShare q m alpha s)).support) :
    a.Valid alpha ∧ a.secret = s ∧ a.delta = 0 := by
  supp_cases ha [sampleAuthShare, ProbComp.mem_support_sampleAdditiveShares_iff] with
    ⟨v, hv, g, hg, rfl⟩
  refine ⟨?_, hv, rfl⟩
  simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, hv, hg]

private theorem bind_restrict_sampleAdditiveShares {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (t : ZMod q) {α : Type}
    (f : (I → ZMod q) → PMF α) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares m t)).bind (fun x => f (I.restrict x)) =
      (PMF.uniformOfFintype (I → ZMod q)).bind f := by
  rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI t, PMF.bind_map]
  rfl

private theorem map_ofAuthShare_sampleAuthShare {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha s : ZMod q) :
    (ProbComp.eval (sampleAuthShare q m alpha s)).map (CorruptAuthShare.ofAuthShare I) =
      ProbComp.eval (sampleSimAuthShare q m I) := by
  simp only [sampleAuthShare, sampleSimAuthShare, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, CorruptAuthShare.ofAuthShare]
  rw [bind_restrict_sampleAdditiveShares I hI s
    (fun v => (ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * s))).bind fun g =>
      PMF.pure ({ delta := 0, valShares := v, macShares := I.restrict g } : CorruptAuthShare I q))]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  exact bind_restrict_sampleAdditiveShares I hI (alpha * s)
    (fun g => PMF.pure ({ delta := 0, valShares := v, macShares := g } : CorruptAuthShare I q))

/-- Canonical batch error vector induced by `(mulShifts, outShifts)` (independent of inputs and
triples). -/
private noncomputable def shiftBatchError {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) : Fin (circuitBatchLen C) → ZMod q :=
  let zeroShare : AuthShare q m := ⟨0, 0, 0⟩
  let zeroTriple : AuthTriple q m := ⟨zeroShare, zeroShare, zeroShare⟩
  circuitBatchError (evalAuthCircuitWith C (fun _ => zeroShare) (fun _ => zeroTriple)
    mulShifts outShifts)

private theorem shiftBatchError_eq_circuitBatchError {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts) =
      shiftBatchError (m := m) C mulShifts outShifts :=
  circuitBatchError_congr C inputs _ triples _ mulShifts outShifts

private theorem shiftBatchError_eq_zero_iff {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    shiftBatchError (m := m) C mulShifts outShifts = 0 ↔
      mulShifts = (fun _ => (0, 0)) ∧ outShifts = (fun _ => 0) :=
  circuitBatchError_eq_zero_iff C _ _ mulShifts outShifts

private noncomputable def realTranscriptOf {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (I : Finset (Fin m))
    (keyShares : Fin m → ZMod q) (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    AuthCircuitStaticShiftTranscript C I where
  corruptKeyShares := I.restrict keyShares
  corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
  trace := authCircuitOnlineTraceOf C I inputs triples mulShifts

private noncomputable def spdzSimTranscript {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    ProbComp (AuthCircuitStaticShiftTranscript C I) := do
  let corruptKeyShares ← ProbComp.uniform (I → ZMod q)
  let corruptInputs ← ProbComp.sampleEach fun (_ : Fin inCount) => sampleSimAuthShare q m I
  let trace ← spdzOnlineTraceSimWith C I corruptInputs mulShifts
  return { corruptKeyShares, corruptInputs, trace }

private theorem map_realTranscript_eq_sim {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (x : Fin inCount → ZMod q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    ProbComp.eval (do
      let keyShares ← ProbComp.sampleAdditiveShares m alpha
      let inputs ← ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i)
      let triples ← sampleCircuitTriples q m C alpha
      return realTranscriptOf C I keyShares inputs triples mulShifts) =
      ProbComp.eval (spdzSimTranscript C I mulShifts) := by
  have hinp :
      (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).map
          (fun inputs i => CorruptAuthShare.ofAuthShare I (inputs i)) =
        ProbComp.eval (ProbComp.sampleEach fun (_ : Fin inCount) => sampleSimAuthShare q m I) := by
    simp only [ProbComp.eval_sampleEach]
    rw [← PMF.pi_map]
    exact congrArg PMF.pi (funext fun i => map_ofAuthShare_sampleAuthShare I hI alpha (x i))
  simp only [spdzSimTranscript, realTranscriptOf, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform]
  rw [bind_restrict_sampleAdditiveShares I hI alpha (fun kI =>
    (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
      fun inputs =>
      (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind fun triples =>
        PMF.pure ({
          corruptKeyShares := kI
          corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
          trace := authCircuitOnlineTraceOf C I inputs triples mulShifts
        } : AuthCircuitStaticShiftTranscript C I))]
  refine congrArg (PMF.bind _) (funext fun kI => ?_)
  have htr : ∀ inputs : Fin inCount → AuthShare q m,
      (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind
          (fun triples => PMF.pure ({
            corruptKeyShares := kI
            corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
            trace := authCircuitOnlineTraceOf C I inputs triples mulShifts
          } : AuthCircuitStaticShiftTranscript C I)) =
        (ProbComp.eval (spdzOnlineTraceSimWith C I
          (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) mulShifts)).map
          (fun trace => { corruptKeyShares := kI
                          corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
                          trace := trace }) := fun inputs => by
    rw [← map_authCircuitOnlineTraceOf_eq_simWith C I hI alpha inputs mulShifts, PMF.map_comp]
    rfl
  simp_rw [htr]
  change (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
      ((fun ci => (ProbComp.eval (spdzOnlineTraceSimWith C I ci mulShifts)).map
        fun trace => ({ corruptKeyShares := kI, corruptInputs := ci, trace } :
          AuthCircuitStaticShiftTranscript C I)) ∘
        fun inputs i => CorruptAuthShare.ofAuthShare I (inputs i)) = _
  rw [← PMF.bind_map, hinp]
  rfl

/-- Real execution of the restricted single-batch withheld-output SPDZ online phase for circuit
`C`, coalition `I`, private inputs `x`, and static-shift adversary `adv` in the authenticated-
preprocessing hybrid (intermediate step; omits `res.openedOutputs` from `transcript` and aborted
views — tracked under #5293). -/
@[expose] noncomputable def spdzStaticShiftSingleBatchReal {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I) :
    ProbComp (AuthCircuitStaticShiftView C I) := do
  let alpha ← ProbComp.uniform (ZMod q)
  let keyShares ← ProbComp.sampleAdditiveShares m alpha
  let inputs ← ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i)
  let triples ← sampleCircuitTriples q m C alpha
  let weights ← ProbComp.uniform (Fin (circuitBatchLen C) → ZMod q)
  let res := evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts
  let tr : AuthCircuitStaticShiftTranscript C I :=
    { corruptKeyShares := I.restrict keyShares
      corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
      trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
  let checkIn := circuitPartyCheckInput res keyShares weights
  let ok := decide ((∑ i : Fin m, checkResidual (checkIn i)) + adv.deltaShift tr weights = 0)
  return {
    transcript := tr
    macWeights := weights
    outcome := if ok then some res.openedOutputs else none }

/-- Ideal-world simulator with abort for `spdzStaticShiftSingleBatchReal`: given only the ideal
circuit output `y` and `adv` (no access to honest inputs `x` or the MAC key `alpha`), simulates
the pre-output-opening transcript and public `MACCheck` weights, delivering `some y` iff all
opening shifts vanish and `adv.deltaShift tr weights = 0`, and aborting (`none`) otherwise
(intermediate step; tracked under #5293). -/
noncomputable def spdzStaticShiftSingleBatchSim {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (y : Fin outCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I) :
    ProbComp (AuthCircuitStaticShiftView C I) := do
  let tr ← spdzSimTranscript C I adv.mulShifts
  let weights ← ProbComp.uniform (Fin (circuitBatchLen C) → ZMod q)
  let ok := decide (shiftBatchError (m := m) C adv.mulShifts adv.outShifts = 0 ∧
    adv.deltaShift tr weights = 0)
  return {
    transcript := tr
    macWeights := weights
    outcome := if ok then some y else none }

/-- Exact outcome characterization on the support of `spdzStaticShiftSingleBatchSim`: every
simulated view delivers `some y` iff `adv.mulShifts = 0`, `adv.outShifts = 0`, and
`adv.deltaShift v.transcript v.macWeights = 0`, and aborts (`none`) otherwise (in particular,
`v.outcome = some y ∨ v.outcome = none`). -/
theorem outcome_of_mem_support_spdzStaticShiftSingleBatchSim {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (y : Fin outCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I)
    {v : AuthCircuitStaticShiftView C I}
    (hv : v ∈ (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv)).support) :
    v.outcome =
      if decide (adv.mulShifts = (fun _ => (0, 0)) ∧ adv.outShifts = (fun _ => 0) ∧
          adv.deltaShift v.transcript v.macWeights = 0)
      then some y else none := by
  supp_cases hv [spdzStaticShiftSingleBatchSim] with ⟨tr, _, weights, _, rfl⟩
  simp only [shiftBatchError_eq_zero_iff, and_assoc]

private theorem bind_fixedAlpha_eq_sim {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (x : Fin inCount → ZMod q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    {β : Type}
    (g : AuthCircuitStaticShiftTranscript C I → (Fin (circuitBatchLen C) → ZMod q) → β)
    (f : (Fin m → ZMod q) → (Fin inCount → AuthShare q m) →
      (ProgramMulGate C.program → AuthTriple q m) → (Fin (circuitBatchLen C) → ZMod q) → β)
    (hfg : ∀ keyShares ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).support,
      ∀ inputs ∈ (ProbComp.eval (ProbComp.sampleEach fun i =>
        sampleAuthShare q m alpha (x i))).support,
      ∀ triples ∈ (ProbComp.eval (sampleCircuitTriples q m C alpha)).support,
      ∀ weights, f keyShares inputs triples weights =
        g (realTranscriptOf C I keyShares inputs triples mulShifts) weights) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).bind (fun keyShares =>
      (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
        (fun inputs =>
          (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind (fun triples =>
            (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).bind (fun weights =>
              PMF.pure (f keyShares inputs triples weights))))) =
      (ProbComp.eval (spdzSimTranscript C I mulShifts)).bind (fun tr =>
        (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).bind (fun weights =>
          PMF.pure (g tr weights))) := by
  rw [← map_realTranscript_eq_sim C I hI alpha x mulShifts]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keyShares hk =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun inputs hi =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun triples ht =>
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun weights _ => ?_
  rw [hfg keyShares hk inputs hi triples ht weights]

private theorem real_ok_iff_on_support {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q} {keyShares : Fin m → ZMod q}
    {inputs : Fin inCount → AuthShare q m}
    {triples : ProgramMulGate C.program → AuthTriple q m}
    (x : Fin inCount → ZMod q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (deltaOpen : ZMod q)
    (hk : keyShares ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).support)
    (hi : inputs ∈ (ProbComp.eval (ProbComp.sampleEach fun i =>
      sampleAuthShare q m alpha (x i))).support)
    (ht : triples ∈ (ProbComp.eval (sampleCircuitTriples q m C alpha)).support) :
    let res := evalAuthCircuitWith C inputs triples mulShifts outShifts
    ((∑ i : Fin m, checkResidual (circuitPartyCheckInput res keyShares weights i)) +
        deltaOpen = 0) ↔
      alpha * linearCombAddHom (shiftBatchError (m := m) C mulShifts outShifts) weights =
        deltaOpen := by
  have hkey : (∑ i : Fin m, keyShares i) = alpha :=
    (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  have hinputs : ∀ i, (inputs i).Valid alpha := fun i => by
    simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hi
    exact (mem_support_sampleAuthShare alpha (x i) (hi i)).1
  have htriples : ∀ g, (triples g).Valid alpha := fun g =>
    mem_support_sampleCircuitTriples_valid C alpha ht g
  have hauth := circuitPartyCheckInput_authenticFor C inputs triples mulShifts outShifts
    keyShares weights hinputs htriples hkey
  dsimp only at hauth ⊢
  rw [sum_checkResidual_add_eq_zero_iff hauth deltaOpen]
  have herr : (fun l => (circuitBatchOpened
      (evalAuthCircuitWith C inputs triples mulShifts outShifts) l).value -
      (circuitBatchShares
        (evalAuthCircuitWith C inputs triples mulShifts outShifts) l).secret) =
      shiftBatchError (m := m) C mulShifts outShifts := by
    rw [← shiftBatchError_eq_circuitBatchError C inputs triples mulShifts outShifts]
    exact funext fun l => (circuitBatchError_apply _ l).symm
  rw [herr]

/-- **Intermediate step** (not full active SPDZ security; tracked under #5293): when `adv`'s
static opening shifts vanish (`adv.mulShifts = 0` and `adv.outShifts = 0`),
`spdzStaticShiftSingleBatchReal` and `spdzStaticShiftSingleBatchSim` induce the exact same
distribution (zero statistical distance, for every `[NeZero q]` including composite moduli). -/
theorem eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts
    {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I)
    (hmul : adv.mulShifts = fun _ => (0, 0)) (hout : adv.outShifts = fun _ => 0) :
    ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv) =
      ProbComp.eval (spdzStaticShiftSingleBatchSim C I
        (C.eval (arithInterpretation (ZMod q)) x) adv) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  have herr0 : shiftBatchError (m := m) C adv.mulShifts adv.outShifts = 0 :=
    (shiftBatchError_eq_zero_iff C adv.mulShifts adv.outShifts).mpr ⟨hmul, hout⟩
  simp only [spdzStaticShiftSingleBatchReal, spdzStaticShiftSingleBatchSim, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  have hstep : ∀ alpha : ZMod q, _ = _ := fun alpha =>
    bind_fixedAlpha_eq_sim C I hI alpha x adv.mulShifts
      (fun tr weights =>
        ({ transcript := tr
           macWeights := weights
           outcome := if decide (shiftBatchError (m := m) C adv.mulShifts adv.outShifts = 0 ∧
               adv.deltaShift tr weights = 0)
             then some (C.eval (arithInterpretation (ZMod q)) x) else none } :
          AuthCircuitStaticShiftView C I))
      (fun keyShares inputs triples weights =>
        let res := evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts
        let tr := realTranscriptOf C I keyShares inputs triples adv.mulShifts
        let ok := decide ((∑ i : Fin m, checkResidual
          (circuitPartyCheckInput res keyShares weights i)) + adv.deltaShift tr weights = 0)
        { transcript := tr
          macWeights := weights
          outcome := if ok then some res.openedOutputs else none })
      (fun keyShares hk inputs hi triples ht weights => by
        have hsec : (evalAuthCircuitWith C inputs triples adv.mulShifts
            adv.outShifts).openedOutputs = C.eval (arithInterpretation (ZMod q)) x := by
          have hinpSec : (fun i => (inputs i).secret) = x := funext fun i => by
            simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hi
            exact (mem_support_sampleAuthShare alpha (x i) (hi i)).2.1
          have htrMul : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret :=
            fun g => (mem_support_sampleCircuitTriples_valid C alpha ht g).2.2.2
          funext j
          rw [hmul, hout]
          simpa [evalAuthCircuit, hinpSec] using
            (evalAuthCircuit_secret C inputs triples htrMul).2.2.1 j
        have hok := real_ok_iff_on_support C x adv.mulShifts adv.outShifts weights
          (adv.deltaShift (realTranscriptOf C I keyShares inputs triples adv.mulShifts) weights)
          hk hi ht
        have hl0 : linearCombAddHom (0 : Fin (circuitBatchLen C) → ZMod q) weights = 0 := by simp
        dsimp only at hok
        rw [herr0, hl0, mul_zero] at hok
        simp only [herr0, true_and, hsec, decide_eq_decide.mpr (hok.trans eq_comm)])
  simp_rw [show ∀ keyShares inputs triples,
      ({ corruptKeyShares := I.restrict keyShares
         corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
         trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts } :
        AuthCircuitStaticShiftTranscript C I) =
      realTranscriptOf C I keyShares inputs triples adv.mulShifts from fun _ _ _ => rfl]
  simp_rw [hstep]
  exact PMF.bind_const _ _

private theorem eval_spdzStaticShiftSingleBatchSim_eq_map_abort_of_ne_zero
    {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (x : Fin inCount → ZMod q) (y : Fin outCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I)
    (hne : adv.mulShifts ≠ (fun _ => (0, 0)) ∨ adv.outShifts ≠ (fun _ => 0)) :
    ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv) =
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv)).map
        AuthCircuitStaticShiftView.abort := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  have herr : shiftBatchError (m := m) C adv.mulShifts adv.outShifts ≠ 0 := fun h0 => by
    rcases (shiftBatchError_eq_zero_iff C adv.mulShifts adv.outShifts).mp h0 with ⟨hm, ho⟩
    exact hne.elim (fun h => h hm) (fun h => h ho)
  symm
  simp only [spdzStaticShiftSingleBatchReal, spdzStaticShiftSingleBatchSim, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
    AuthCircuitStaticShiftView.abort, herr, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hreal : ∀ alpha : ZMod q, _ = _ := fun alpha =>
    bind_fixedAlpha_eq_sim C I hI alpha x adv.mulShifts
      (fun tr weights => ({ transcript := tr, macWeights := weights, outcome := none } :
        AuthCircuitStaticShiftView C I))
      (fun keyShares inputs triples weights =>
        { transcript := realTranscriptOf C I keyShares inputs triples adv.mulShifts
          macWeights := weights
          outcome := none })
      (fun _ _ _ _ _ _ _ => rfl)
  simp_rw [show ∀ keyShares inputs triples,
      ({ corruptKeyShares := I.restrict keyShares
         corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
         trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts } :
        AuthCircuitStaticShiftTranscript C I) =
      realTranscriptOf C I keyShares inputs triples adv.mulShifts from fun _ _ _ => rfl]
  simp_rw [hreal]
  exact PMF.bind_const _ _

private theorem map_isSome_spdzStaticShiftSingleBatchReal {q m inCount outCount : ℕ}
    [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I) :
    (ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv)).map (fun v => v.outcome.isSome) =
      (ProbComp.eval (spdzSimTranscript C I adv.mulShifts)).bind fun tr =>
        ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
          (shiftBatchError (m := m) C adv.mulShifts adv.outShifts) (adv.deltaShift tr)) := by
  let err := shiftBatchError (m := m) C adv.mulShifts adv.outShifts
  have hinner : ∀ alpha : ZMod q, _ = _ := fun alpha =>
    bind_fixedAlpha_eq_sim C I hI alpha x adv.mulShifts
      (fun tr weights => decide (alpha * linearCombAddHom err weights = adv.deltaShift tr weights))
      (fun keyShares inputs triples weights =>
        let res := evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts
        let tr := realTranscriptOf C I keyShares inputs triples adv.mulShifts
        (if decide ((∑ i : Fin m, checkResidual (circuitPartyCheckInput res keyShares weights i)) +
            adv.deltaShift tr weights = 0)
          then some res.openedOutputs else none).isSome)
      (fun keyShares hk inputs hi triples ht weights => by
        let tr := realTranscriptOf C I keyShares inputs triples adv.mulShifts
        have hok := real_ok_iff_on_support C x adv.mulShifts adv.outShifts weights
          (adv.deltaShift tr weights) hk hi ht
        dsimp only at hok
        by_cases h : alpha * linearCombAddHom err weights = adv.deltaShift tr weights
        · simp only [tr, hok.mpr h, h, decide_true, ↓reduceIte, Option.isSome_some]
        · simp only [tr, mt hok.mp h, h, decide_false, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none])
  simp only [spdzStaticShiftSingleBatchReal, macCheckSoundnessGame, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  simp_rw [show ∀ keyShares inputs triples,
      ({ corruptKeyShares := I.restrict keyShares
         corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
         trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts } :
        AuthCircuitStaticShiftTranscript C I) =
      realTranscriptOf C I keyShares inputs triples adv.mulShifts from fun _ _ _ => rfl]
  simp_rw [hinner]
  pmf_swap

/-- **Intermediate step** (not full active SPDZ security; tracked under #5293): single-batch
`MACCheck` soundness inside `spdzStaticShiftSingleBatchReal` with withheld `openedOutputs`
(extending `eval_macCheckSoundnessGame_le` to a pre-output-opening transcript-and-weight-adaptive
residual shift). For prime `q`, proper coalition `I ≠ Finset.univ`, and any adversary with at least
one nonzero static opening shift, `spdzStaticShiftSingleBatchReal` accepts with probability at most
`2 / q`. -/
theorem toOuterMeasure_spdzStaticShiftSingleBatchReal_accept_le {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I)
    (hne : adv.mulShifts ≠ (fun _ => (0, 0)) ∨ adv.outShifts ≠ (fun _ => 0)) :
    (ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv)).toOuterMeasure
        {v | v.outcome.isSome} ≤
      2 / (q : ℝ≥0∞) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  have herr : shiftBatchError (m := m) C adv.mulShifts adv.outShifts ≠ 0 := fun h0 => by
    rcases (shiftBatchError_eq_zero_iff C adv.mulShifts adv.outShifts).mp h0 with ⟨hm, ho⟩
    exact hne.elim (fun h => h hm) (fun h => h ho)
  have hmeas :
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv)).toOuterMeasure
          {v | v.outcome.isSome} =
        ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv)).map
          (fun v => v.outcome.isSome)) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmeas, map_isSome_spdzStaticShiftSingleBatchReal C I hI x adv, PMF.bind_apply]
  calc ∑' tr, (ProbComp.eval (spdzSimTranscript C I adv.mulShifts)) tr *
        (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
          (shiftBatchError (m := m) C adv.mulShifts adv.outShifts)
          (adv.deltaShift tr))) true
      ≤ ∑' tr, (ProbComp.eval (spdzSimTranscript C I adv.mulShifts)) tr *
        (2 / (q : ℝ≥0∞)) :=
        tsum_le_tsum fun tr => mul_le_mul_right
          (eval_macCheckSoundnessGame_le herr (adv.deltaShift tr)) _
    _ = 2 / (q : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Intermediate step** (not the full active SPDZ online-phase security theorem of
[DamgardPastroSmartZakarias2012], Fig. 1 or [DamgardKellerLarraiaPastroSchollSmart2013], Fig. 10;
tracked under #5293): for every prime `q`, arithmetic circuit `C`, proper coalition
`I ≠ Finset.univ`, inputs `x`, and static-opening-shift adversary `adv` in the single-batch
withheld-output model (`res.openedOutputs` omitted from `transcript` and aborted views, with
transcript-and-weight-adaptive `deltaShift`), `spdzStaticShiftSingleBatchReal` is within
statistical distance `2 / q` of `spdzStaticShiftSingleBatchSim` running only on `C.eval x` and
`adv`. -/
theorem spdzStaticShiftSingleBatchReal_closeTo_sim {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitStaticShiftAdversary C I) :
    CloseTo (ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv))
      (ProbComp.eval (spdzStaticShiftSingleBatchSim C I
        (C.eval (arithInterpretation (ZMod q)) x) adv))
      (2 / (q : ℝ≥0∞)) := by
  by_cases hzero : adv.mulShifts = (fun _ => (0, 0)) ∧ adv.outShifts = (fun _ => 0)
  · rw [eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C I hI x adv hzero.1 hzero.2]
    exact (CloseTo.refl _).mono zero_le
  · have hne : adv.mulShifts ≠ (fun _ => (0, 0)) ∨ adv.outShifts ≠ (fun _ => 0) :=
      not_and_or.mp hzero
    rw [eval_spdzStaticShiftSingleBatchSim_eq_map_abort_of_ne_zero C I hI x _ adv hne]
    refine (CloseTo.of_le_off_event {v | v.outcome.isSome} fun v hv => ?_).mono
      (toOuterMeasure_spdzStaticShiftSingleBatchReal_accept_le C I hI x adv hne)
    classical
    have hnone : v.outcome = none := Option.not_isSome_iff_eq_none.mp hv
    have hab : v.abort = v := by
      cases v
      simp_all [AuthCircuitStaticShiftView.abort]
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum (fun w => if v = w.abort then
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I x adv)) w else 0) v)
    simp [hab]

end Cslib.Crypto.Protocols.MPC.SPDZ
