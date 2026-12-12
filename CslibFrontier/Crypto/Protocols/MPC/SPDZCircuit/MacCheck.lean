/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Eval

/-!
# Batch `MACCheck` Completeness and Static-Shift Soundness for SPDZ Circuits

This module batches every opened Beaver mask pair `(d_g, e_g)` and every opened circuit output from
`evalAuthCircuitWith` into a single `SPDZ.PartyCheckInput`
([DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10; App. D.3), deriving
honest `MACCheck` completeness `= 1` (`eval_snd_macCheckProtocol_circuit_eq_pure_true`), exact
characterization of vanishing batch opening errors (`circuitBatchError_eq_zero_iff`), and the
`2 / q` cheating bound in `SPDZ.macCheckSoundnessGame` whenever static additive shifts cause any
opened output to disagree with `C.eval` (`eval_macCheckSoundness_circuit_le`).

## Implementation notes

* All opened values are indexed via `CircuitOpenIdx C := (ProgramMulGate C.program × Bool) ⊕
  Fin outCount`, then transported to `Fin (circuitBatchLen C)` via `Fintype.equivFin` so
  `SPDZ.macCheckProtocol` and `SPDZ.macCheckSoundnessGame` apply without changing index order
  assumptions.
* `circuitPartyCheckInput_authenticFor` is stated directly on any `res : AuthCircuitResult C m`
  satisfying `res.Valid alpha`, separating the validity check from `evalAuthCircuitWith` and
  eliminating repeated `let` bindings in statements.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchLen`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchShares`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchOpened`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput`: batch `MACCheck` interface for all
  opened Beaver masks and circuit outputs.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput_authenticFor`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput_honest`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_snd_macCheckProtocol_circuit_eq_pure_true`: honest
  `MACCheck` completeness `= 1`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_apply`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_congr`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_eq_zero_iff`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_ne_zero_of_output_ne`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundness_circuit_le`: exact batch error
  characterization and `≤ 2 / q` bound in `SPDZ.macCheckSoundnessGame` under static shifts causing
  a false output opening.

## References

* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.MPC
open scoped ENNReal

section BatchDefinitions

variable {q m inCount outCount : ℕ}

/-- Index type of all opened values audited by batch `MACCheck` for circuit `C`: both Beaver mask
openings `(d_g, e_g)` per multiplication gate and every circuit output wire. -/
abbrev CircuitOpenIdx
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) : Type :=
  (ProgramMulGate C.program × Bool) ⊕ Fin outCount

/-- Total number of opened values audited by batch `MACCheck` for circuit `C`. -/
@[expose] noncomputable def circuitBatchLen
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) : ℕ :=
  Fintype.card (CircuitOpenIdx C)

/-- Canonical equivalence enumerating `CircuitOpenIdx C` as `Fin (circuitBatchLen C)`. -/
@[expose] noncomputable def circuitOpenEquiv
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) :
    CircuitOpenIdx C ≃ Fin (circuitBatchLen C) :=
  Fintype.equivFin (CircuitOpenIdx C)

/-- Authenticated share vector for every opened mask and output in `res`. -/
@[expose] noncomputable def circuitBatchShares
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) : Fin (circuitBatchLen C) → AuthShare q m :=
  fun l => match (circuitOpenEquiv C).symm l with
    | .inl (g, false) => res.dShares g
    | .inl (g, true) => res.eShares g
    | .inr j => res.outputShares j

/-- Publicly opened `(value, delta)` vector for every opened mask and output in `res`. -/
@[expose] noncomputable def circuitBatchOpened
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) : Fin (circuitBatchLen C) → OpenedValue q :=
  fun l => match (circuitOpenEquiv C).symm l with
    | .inl (g, false) => ⟨(res.openedMasks g).fst, (res.dShares g).delta⟩
    | .inl (g, true) => ⟨(res.openedMasks g).snd, (res.eShares g).delta⟩
    | .inr j => ⟨res.openedOutputs j, (res.outputShares j).delta⟩

/-- Batch opening error vector `err l = (opened l).value - (shares l).secret`. -/
@[expose] noncomputable def circuitBatchError
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) : Fin (circuitBatchLen C) → ZMod q :=
  fun l => (circuitBatchOpened res l).value - (circuitBatchShares res l).secret

@[simp]
theorem circuitBatchError_apply
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) (l : Fin (circuitBatchLen C)) :
    circuitBatchError res l =
      (circuitBatchOpened res l).value - (circuitBatchShares res l).secret := by
  rfl

/-- Construct the `m`-party `PartyCheckInput` batch for `SPDZ.macCheckProtocol` from a circuit
evaluation result `res`, key shares `keyShares`, and public weights `weights`. -/
@[expose] noncomputable def circuitPartyCheckInput
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q) :
    Fin m → PartyCheckInput q (circuitBatchLen C) :=
  fun i =>
    { opened := circuitBatchOpened res
      macShares := fun l => (circuitBatchShares res l).macShares i
      keyShare := keyShares i
      weights := weights }

end BatchDefinitions

section CompletenessAndSoundness

variable {q m inCount outCount : ℕ}

/-- Every MAC-valid circuit evaluation result (even with tampered public openings) produces an
`AuthenticFor` `MACCheck` batch. -/
theorem circuitPartyCheckInput_authenticFor
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    {alpha : ZMod q}
    (res : AuthCircuitResult C m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hres : res.Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    PartyCheckInput.AuthenticFor alpha (circuitBatchShares res) (circuitBatchOpened res) weights
      (circuitPartyCheckInput res keyShares weights) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun l => ?_, hkey, fun l => ?_⟩
  · simp only [circuitBatchOpened, circuitBatchShares]
    rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
    · cases b <;> rfl
    · rfl
  · simp only [circuitBatchShares]
    rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
    · cases b
      · exact hres.dShares g
      · exact hres.eShares g
    · exact hres.outputShares j

/-- Honest circuit evaluation (`evalAuthCircuit`, zero shifts) produces a `PartyCheckInput.Honest`
batch. -/
theorem circuitPartyCheckInput_honest [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    PartyCheckInput.Honest alpha
      (circuitBatchShares (evalAuthCircuit C inputs triples))
      (circuitBatchOpened (evalAuthCircuit C inputs triples))
      weights
      (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights) := by
  refine ⟨circuitPartyCheckInput_authenticFor (evalAuthCircuit C inputs triples) keyShares weights
    (evalAuthCircuit_valid C inputs triples hinputs htriples) hkey, fun l => ?_⟩
  simp only [circuitBatchOpened, circuitBatchShares, evalAuthCircuit, evalAuthCircuitWith]
  rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
  · cases b <;> simp
  · simp

/-- Honest completeness (`= 1`) of `SPDZ.macCheckProtocol` on the complete opened batch of any
honestly evaluated arithmetic circuit `C`. -/
theorem eval_snd_macCheckProtocol_circuit_eq_pure_true [NeZero m]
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
    ((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
      (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
      Prod.snd = PMF.pure (fun _ => true) :=
  eval_snd_macCheckProtocol_eq_pure_true sampleCoins commit
    (circuitPartyCheckInput_honest C inputs triples keyShares weights hinputs htriples hkey)

/-- Exact characterization of vanishing batch opening errors: `circuitBatchError = 0` holds if and
only if all multiplication-mask shifts and output shifts are zero. -/
theorem circuitBatchError_eq_zero_iff
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts) = 0 ↔
      mulShifts = (fun _ => (0, 0)) ∧ outShifts = (fun _ => 0) := by
  constructor
  · intro h
    refine ⟨funext fun g => Prod.ext ?_ ?_, funext fun j => ?_⟩
    · have hl := congrFun h (circuitOpenEquiv C (.inl (g, false)))
      simpa [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
        using hl
    · have hl := congrFun h (circuitOpenEquiv C (.inl (g, true)))
      simpa [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
        using hl
    · have hl := congrFun h (circuitOpenEquiv C (.inr j))
      simpa [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
        using hl
  · rintro ⟨rfl, rfl⟩
    ext l
    simp only [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith,
      Pi.zero_apply]
    rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
    · cases b <;> simp
    · simp

/-- `circuitBatchError` depends only on the additive opening shifts `(mulShifts, outShifts)`, not
on `inputs` or `triples`. -/
theorem circuitBatchError_congr
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs₁ inputs₂ : Fin inCount → AuthShare q m)
    (triples₁ triples₂ : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    circuitBatchError (evalAuthCircuitWith C inputs₁ triples₁ mulShifts outShifts) =
      circuitBatchError (evalAuthCircuitWith C inputs₂ triples₂ mulShifts outShifts) := by
  ext l
  simp only [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
  rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
  · cases b <;> simp
  · simp

/-- If the Beaver triples satisfy `c_g = a_g * b_g` and any claimed opened output disagrees with the
plaintext circuit evaluation `C.eval`, then `circuitBatchError ≠ 0`. -/
theorem circuitBatchError_ne_zero_of_output_ne [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j) :
    circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts) ≠ 0 := by
  intro herr
  obtain ⟨hmul, hout⟩ :=
    (circuitBatchError_eq_zero_iff C inputs triples mulShifts outShifts).mp herr
  obtain ⟨j, hj⟩ := hne
  subst hmul hout
  exact hj ((evalAuthCircuit_secret C inputs triples htriples).openedOutputs_eq j)

/-- Soundness (`≤ 2 / q`) in the standalone `SPDZ.macCheckSoundnessGame` for static additive
opening shifts `(mulShifts, outShifts)` fixed before `alpha` and weights `e`: if the Beaver triples
satisfy `c_g = a_g * b_g` and any claimed opened output disagrees with
`C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)`, the `MACCheck` cheating
equation holds with probability at most `2 / q` (for prime `q` and arbitrary `e`-dependent
`deltaShift`). -/
theorem eval_macCheckSoundness_circuit_le
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift)) true ≤ 2 / (q : ℝ≥0∞) :=
  eval_macCheckSoundnessGame_le
    (circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts htriples hne)
    deltaShift

end CompletenessAndSoundness

end Cslib.Crypto.Protocols.MPC.SPDZ
