/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.VOLE.MaskedMulCheck
public import CslibFrontier.Crypto.Protocols.VOLE.Native
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Arithmetic-circuit VOLE checks: completeness, soundness, receiver privacy, and concrete bounds

This module binds VOLE checks to straight-line arithmetic circuits (`Circuit (arithSignature F)`)
with public inputs followed by private inputs, covering:

1. **Circuit reduction and completeness:** linear MAC openings enforce public inputs, addition and
   constant gates, and designated public outputs; multiplication gates use the masked batch check
   (`circuitCheck`, `circuitCheck_complete`). Repeated wires accumulate coefficients in the linear
   rows, including in characteristic two.
2. **Soundness:** role-local sender execution fixes corrections and linear openings without access
   to the hidden receiver key (`circuitCheck_eval_execute`), yielding the circuit-size-independent
   mixture bound `1 / |F| + (1 - 1 / |F|) * (2 / |F|)` (`circuitCheck_sound`).
3. **Full receiver view privacy:** for a satisfying circuit trace, linear openings are
   reconstructed from the public statement, corrections, and receiver share (`circuitPublicFirst`),
   reducing arbitrary circuit receivers to the adaptive masked-batch simulator
   (`circuitReceiverView_eq_simulate`, `circuitReceiverSimulate_linear`).
4. **Concrete-security bounds and tightness:** lifts circuit soundness, single-session ideal
   receiver simulation, and list-level native simulation (`Native.receiverView_eq_eval_simulate`)
   into canonical `Game.SuccWithin` and `Game.IndistinguishableWithin` statements, together with
   an explicit two-root cheating prover (`voleCircuitCheatAdv`) achieving probability `≥ 2 / |F|`
   against a false `1 * 1 = 0` squaring circuit (`voleCircuitSquare`).

All results operate in the single-session ideal cached VOLE world `voleWorld`; they do not
establish plain-model, concurrent, or PPT-simulator zero knowledge. Uniform strict-PPT
certification of `Native.simulate` is proved in `VOLE.Native` (`Native.isPPTOn_simulate`).

## Main definitions

* `CircuitMulGate`, `circuitMulInput`, `circuitMulOutput`, `circuitLinearCoeffs`,
  `circuitLinearTargets`, `circuitTrace`: arithmetic-circuit VOLE layout and honest trace.
* `circuitCheckSpec`, `circuitVerify`, `circuitCheck`: role-local public-circuit reduction.
* `circuitPublicFirst`, `circuitReceiverAdapter`, `circuitExpandView`, `circuitReceiverView`,
  `circuitReceiverSimulate`: receiver-side opening reconstruction and witness-free simulator.
* `VOLECircuitAdv`, `voleCircuitCheckGame`, `voleCircuitSquare`, `voleCircuitCheatAdv`: concrete
  circuit soundness game and two-root cheating prover witness.

## Main results

* `circuitTrace_linear`, `circuitTrace_mul`, `exists_witness_of_circuitChecks`,
  `circuitCheck_complete`: witness extraction and perfect completeness.
* `circuitCheck_eval_execute`, `circuitVerify_sample_iff`, `toOuterMeasure_circuitVerify_le`,
  `circuitCheck_sound`: delayed-key execution law and information-theoretic circuit soundness.
* `circuitPublicFirst_correct`, `circuitReceiverView_eq_simulate`,
  `circuitReceiverSimulate_linear`: exact single-session full-view simulation.
* `succProbability_voleCircuitCheckGame_le_mixture`, `succProbability_voleCircuitCheckGame_le`,
  `voleCircuit_succWithin_mixture`, `voleCircuit_succWithin`,
  `circuitReceiver_indistinguishableWithin`, `nativeVOLE_indistinguishableWithin`,
  `two_div_le_succProbability_voleCircuitCheat`, `not_voleCircuit_succWithin_lt`: concrete `Game`
  bounds and non-vacuity lower bound.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

section CircuitBase

open Circuits
open Interactive Interactive.Spec Probability
open scoped Matrix

variable {F : Type} {p k m : ℕ}

/-- Multiplication-gate indices of the existing arithmetic circuit. -/
abbrev CircuitMulGate (C : Circuit (arithSignature F) (p + k) m) :=
  {i : Fin C.size // (C.program.lines i).op = .mul}

noncomputable instance instFintypeCircuitMulGate
    (C : Circuit (arithSignature F) (p + k) m) : Fintype (CircuitMulGate C) :=
  Fintype.ofFinite _

/-- A multiplication input wire in the flat input-then-gate layout. -/
@[expose] def circuitMulInput (C : Circuit (arithSignature F) (p + k) m)
    (i : CircuitMulGate C) (side : Fin 2) : Fin ((p + k) + C.size) :=
  ((Wire.equiv (p + k) C.size).trans finSumFinEquiv)
    ((C.program.lines i.val).wires (Fin.cast (by rw [i.property]) side))

private theorem circuitMulInput_wires (C : Circuit (arithSignature F) (p + k) m)
    (i : CircuitMulGate C) {wires : Fin 2 → Wire (p + k) C.size}
    (he : C.program.lines i.val = ⟨.mul, wires⟩) (side : Fin 2) :
    circuitMulInput C i side = ((Wire.equiv (p + k) C.size).trans finSumFinEquiv) (wires side) := by
  have h : ∀ (line : Line (arithSignature F) (p + k) C.size) (hl : line = ⟨.mul, wires⟩)
      (hop : line.op = .mul), line.wires (Fin.cast (by rw [hop]) side) =
        wires side := by
    rintro _ rfl _
    rfl
  rw [circuitMulInput, h _ he i.property]

/-- The multiplication gate's output in the same layout. -/
@[expose] def circuitMulOutput (C : Circuit (arithSignature F) (p + k) m)
    (i : CircuitMulGate C) : Fin ((p + k) + C.size) :=
  Fin.natAdd (p + k) i.val

/-- The public linear equations: public inputs, nonmultiplication gates, then outputs.
Multiplication rows are zero, so the row index is independent of filtering gate operations. -/
@[expose] def circuitLinearCoeffs [CommRing F]
    (C : Circuit (arithSignature F) (p + k) m) :
    Matrix (Fin p ⊕ Fin C.size ⊕ Fin m) (Fin ((p + k) + C.size)) F :=
  let index := (Wire.equiv (p + k) C.size).trans finSumFinEquiv
  fun row => match row with
    | .inl i => Pi.single (index (.input (i.castAdd k))) 1
    | .inr (.inl i) =>
      match C.program.lines i with
      | ⟨.add, wires⟩ =>
        Pi.single (index (wires 0)) 1 + Pi.single (index (wires 1)) 1 -
          Pi.single (index (.gate i)) 1
      | ⟨.mul, _⟩ => 0
      | ⟨.const _, _⟩ => Pi.single (index (.gate i)) 1
    | .inr (.inr j) => Pi.single (index (C.outputs j)) 1

/-- Targets for the public input, gate and output rows. -/
@[expose] def circuitLinearTargets [Zero F]
    (C : Circuit (arithSignature F) (p + k) m)
    (x : Fin p → F) (y : Fin m → F) : (Fin p ⊕ Fin C.size ⊕ Fin m) → F
  | .inl i => x i
  | .inr (.inl i) => match (C.program.lines i).op with
    | .const c => c
    | _ => 0
  | .inr (.inr j) => y j

/-- The existing circuit trace, flattened into the VOLE input-then-gate vector. -/
@[expose] def circuitTrace [CommRing F]
    (C : Circuit (arithSignature F) (p + k) m)
    (x : Fin p → F) (w : Fin k → F) : Fin ((p + k) + C.size) → F :=
  C.program.trace (arithInterpretation F) (Fin.append x w) ∘
    ((Wire.equiv (p + k) C.size).trans finSumFinEquiv).symm

variable [CommRing F] (C : Circuit (arithSignature F) (p + k) m)

private theorem linear_input (a : Fin ((p + k) + C.size) → F) (i : Fin p) :
    (circuitLinearCoeffs C *ᵥ a) (.inl i) = a ((i.castAdd k).castAdd C.size) := by
  simp [circuitLinearCoeffs, Matrix.mulVec, Wire.equiv, Wire.elim]

private theorem linear_output (a : Fin ((p + k) + C.size) → F) (j : Fin m) :
    (circuitLinearCoeffs C *ᵥ a) (.inr (.inr j)) =
      a (((Wire.equiv (p + k) C.size).trans finSumFinEquiv) (C.outputs j)) := by
  simp [circuitLinearCoeffs, Matrix.mulVec]

/-- The honest trace satisfies all public linear equations when its designated output is `y`. -/
theorem circuitTrace_linear (x : Fin p → F) (w : Fin k → F) (y : Fin m → F)
    (hy : C.eval (arithInterpretation F) (Fin.append x w) = y) :
    circuitLinearCoeffs C *ᵥ circuitTrace C x w = circuitLinearTargets C x y := by
  funext row
  rcases row with i | (i | j)
  · rw [linear_input]
    simp [circuitTrace, circuitLinearTargets, Wire.equiv]
  · have h := C.program.trace_gate (arithInterpretation F) (Fin.append x w) i
    rcases he : C.program.lines i with ⟨_ | _ | c, wires⟩ <;> rw [he] at h
    · change C.program.trace _ _ (.gate i) =
        C.program.trace _ _ (wires 0) + C.program.trace _ _ (wires 1) at h
      simpa [circuitLinearCoeffs, circuitLinearTargets, he, Matrix.mulVec, circuitTrace,
        dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul,
        Pi.single_apply] using sub_eq_zero.mpr h.symm
    · simp [circuitLinearCoeffs, circuitLinearTargets, he, Matrix.mulVec]
    · change C.program.trace _ _ (.gate i) = c at h
      simpa [circuitLinearCoeffs, circuitLinearTargets, he, Matrix.mulVec, circuitTrace] using h
  · rw [linear_output]
    simpa [circuitTrace, circuitLinearTargets, Circuit.eval] using congrFun hy j

/-- The honest trace satisfies every multiplication gate, including shared input wires. -/
theorem circuitTrace_mul (x : Fin p → F) (w : Fin k → F) (i : CircuitMulGate C) :
    circuitTrace C x w (circuitMulInput C i 0) *
      circuitTrace C x w (circuitMulInput C i 1) =
        circuitTrace C x w (circuitMulOutput C i) := by
  rcases he : C.program.lines i.val with ⟨op, wires⟩
  cases he ▸ i.property
  have h := C.program.trace_gate (arithInterpretation F) (Fin.append x w) i.val
  have ho : circuitMulOutput C i =
      ((Wire.equiv (p + k) C.size).trans finSumFinEquiv) (.gate i.val) := rfl
  rw [he] at h
  simp only [circuitMulInput_wires C i he, ho, circuitTrace, Function.comp_apply,
    Equiv.symm_apply_apply]
  exact h.symm

/-- A wire assignment satisfying all public linear equations and multiplication gates gives
an actual private input witness for the public circuit output. -/
theorem exists_witness_of_circuitChecks (x : Fin p → F) (y : Fin m → F)
    (a : Fin ((p + k) + C.size) → F)
    (hlinear : circuitLinearCoeffs C *ᵥ a = circuitLinearTargets C x y)
    (hmul : ∀ i : CircuitMulGate C,
      a (circuitMulInput C i 0) * a (circuitMulInput C i 1) = a (circuitMulOutput C i)) :
    ∃ w : Fin k → F, C.eval (arithInterpretation F) (Fin.append x w) = y := by
  let index := (Wire.equiv (p + k) C.size).trans finSumFinEquiv
  let v : Wire (p + k) C.size → F := a ∘ index
  let w : Fin k → F := fun i => v (.input (i.natAdd p))
  have hinput (i : Fin (p + k)) : v (.input i) = Fin.append x w i := by
    induction i using Fin.addCases with
    | left i =>
      simpa [linear_input, circuitLinearTargets, v, index, Wire.equiv, Wire.elim] using
        congrFun hlinear (.inl i)
    | right i => simp [w]
  have hgate (i : Fin C.size) :
      v (.gate i) = arithInterpretation F (C.program.lines i).op
        (fun j => v ((C.program.lines i).wires j)) := by
    have hi := congrFun hlinear (.inr (.inl i))
    rcases he : C.program.lines i with ⟨_ | _ | c, wires⟩
    · change v (.gate i) = v (wires 0) + v (wires 1)
      exact (sub_eq_zero.mp (by
        simpa [circuitLinearCoeffs, circuitLinearTargets, he, Matrix.mulVec, dotProduct,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul, Pi.single_apply,
          v, index] using hi)).symm
    · change v (.gate i) = v (wires 0) * v (wires 1)
      have h := hmul ⟨i, by rw [he]⟩
      rw [circuitMulInput_wires C _ he 0, circuitMulInput_wires C _ he 1] at h
      simpa [circuitMulOutput, v, index, Wire.equiv, Wire.elim] using h.symm
    · change v (.gate i) = c
      simpa [circuitLinearCoeffs, circuitLinearTargets, he, Matrix.mulVec, v, index] using hi
  refine ⟨w, funext fun j => ?_⟩
  change C.program.trace (arithInterpretation F) (Fin.append x w) (C.outputs j) = y j
  rw [← Program.eq_trace_of_forall_gate hinput hgate]
  simpa only [linear_output, circuitLinearTargets, v, index, Function.comp_apply] using
    congrFun hlinear (.inr (.inr j))

/-- The circuit messages use the existing three-move shape: corrections and linear MAC masks,
public multiplication weights, then the masked affine reply. -/
abbrev circuitCheckSpec (C : Circuit (arithSignature F) (p + k) m) : Spec :=
  threeMoveSpec
    ((Fin ((p + k) + C.size) → F) × ((Fin p ⊕ Fin C.size ⊕ Fin m) → F))
    (CircuitMulGate C → F) (F × F)

variable [Fintype F] [DecidableEq F]

/-- The actual circuit verifier: homomorphic linear openings and the existing masked batch.
The row equivalence merely presents the public matrix rows to `voleVerifyOpening`. -/
@[expose] noncomputable def circuitVerify
    (statement : (Fin p → F) × (Fin m → F))
    (share : F × (Fin (((p + k) + C.size) + 1) → F))
    (first : (Fin ((p + k) + C.size) → F) × ((Fin p ⊕ Fin C.size ⊕ Fin m) → F))
    (r : CircuitMulGate C → F) (reply : F × F) : Bool :=
  let rows : (Fin p ⊕ Fin C.size ⊕ Fin m) ≃ Fin (p + (C.size + m)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let adjusted := voleAdjustReceiver (Fin.init share.2) first.1 share.1
  decide (voleVerifyOpening ((circuitLinearCoeffs C *ᵥ adjusted) ∘ rows.symm) share.1
      (circuitLinearTargets C statement.1 statement.2 ∘ rows.symm) (first.2 ∘ rows.symm) ∧
    maskedMulCheckValue (fun i => circuitMulInput C i 0) (fun i => circuitMulInput C i 1)
      (circuitMulOutput C) share.1 share.2 first.1 r = reply.1 * share.1 + reply.2)

/-- A public-circuit reduction in the same role-local cached VOLE world. The honest prover
receives only sender vectors; linear openings are fixed together with corrections before weights. -/
@[expose] noncomputable def circuitCheck :
    Reduction (voleSenderSpec F (((p + k) + C.size) + 1))
      (voleReceiverSpec F (((p + k) + C.size) + 1)) (circuitCheckSpec C)
      ((Fin p → F) × (Fin m → F)) (Fin k → F) Unit Unit where
  prover statement w := do
    let (u, v) ← ProbOracleComp.query ()
    let a := circuitTrace C statement.1 w
    return (show ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1))
      (_ × ((CircuitMulGate C → F) →
        ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1))
          (ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1))
            ((F × F) × (Unit × Unit))))) from
      pure ((voleCommitWitness a (Fin.init u), circuitLinearCoeffs C *ᵥ Fin.init v),
        fun r => pure (pure (maskedMulCheckReply (fun i => circuitMulInput C i 0)
          (fun i => circuitMulInput C i 1) (circuitMulOutput C) a u v r, ((), ())))))
  verifier := {
    samplers := (ProbComp.uniform (CircuitMulGate C → F), ())
    decide := fun statement challenges => do
      let share ← OracleComp.query
        (spec := voleReceiverSpec F (((p + k) + C.size) + 1) ⊕ₒ
          msgSpec (circuitCheckSpec C)) (.inl ())
      let first ← OracleComp.query
        (spec := voleReceiverSpec F (((p + k) + C.size) + 1) ⊕ₒ
          msgSpec (circuitCheckSpec C)) (.inr (.inl ()))
      let reply ← OracleComp.query
        (spec := voleReceiverSpec F (((p + k) + C.size) + 1) ⊕ₒ
          msgSpec (circuitCheckSpec C)) (.inr (.inr (.inl ())))
      return if circuitVerify C statement share first challenges.1 reply then some () else none }

/-- The actual verifier reads only its own cached share and the public transcript. -/
theorem circuitCheck_output (statement : (Fin p → F) × (Fin m → F))
    (t : Transcript (circuitCheckSpec C)) :
    (circuitCheck C).verifier.output
      (oP := voleSenderSpec F (((p + k) + C.size) + 1)) statement t = (do
      let share ← ProbOracleComp.query
        (spec := voleSenderSpec F (((p + k) + C.size) + 1) ⊕ₒ
          voleReceiverSpec F (((p + k) + C.size) + 1)) (.inr ())
      let (first, r, reply, ()) := t
      return if circuitVerify C statement share first r reply then some () else none) := by
  unfold Verifier.output circuitCheck
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler]
  congr 1

omit [Fintype F] [DecidableEq F] in
/-- Linear MACs authenticate the assignment fixed by the sender's correction message. -/
theorem circuitLinear_adjusted
    (c : VOLECorrelation F (((p + k) + C.size) + 1)) (hc : c.Valid)
    (d : Fin ((p + k) + C.size) → F) (row : Fin p ⊕ Fin C.size ⊕ Fin m) :
    (circuitLinearCoeffs C *ᵥ voleAdjustReceiver (Fin.init c.w) d c.delta) row =
      (circuitLinearCoeffs C *ᵥ (Fin.init c.u + d)) row * c.delta +
        (circuitLinearCoeffs C *ᵥ Fin.init c.v) row := by
  let base : VOLECorrelation F ((p + k) + C.size) :=
    ⟨Fin.init c.u, Fin.init c.v, c.delta, Fin.init c.w⟩
  have hbase : base.Valid := fun i => hc i.castSucc
  exact (hbase.addConst d).linearComb (circuitLinearCoeffs C row)

omit [Fintype F] in
/-- Honest circuit replies pass both linear openings and multiplication verification. -/
theorem circuitVerify_correct (x : Fin p → F) (w : Fin k → F) (y : Fin m → F)
    (hy : C.eval (arithInterpretation F) (Fin.append x w) = y)
    (c : VOLECorrelation F (((p + k) + C.size) + 1)) (hc : c.Valid)
    (r : CircuitMulGate C → F) :
    circuitVerify C (x, y) c.receiverView
      (voleCommitWitness (circuitTrace C x w) (Fin.init c.u),
        circuitLinearCoeffs C *ᵥ Fin.init c.v) r
      (maskedMulCheckReply (fun i => circuitMulInput C i 0) (fun i => circuitMulInput C i 1)
        (circuitMulOutput C) (circuitTrace C x w) c.u c.v r) = true := by
  rw [circuitVerify, decide_eq_true_eq]
  refine ⟨fun i => ?_, maskedMulCheckReply_correct _ _ _ _ c hc r (circuitTrace_mul C x w)⟩
  change (circuitLinearCoeffs C *ᵥ voleAdjustReceiver (Fin.init c.w) _ c.delta) _ = _
  have hadd : Fin.init c.u + voleCommitWitness (circuitTrace C x w) (Fin.init c.u) =
      circuitTrace C x w := by
    simp [voleCommitWitness]
  rw [circuitLinear_adjusted C c hc, hadd, circuitTrace_linear C x w y hy]
  rfl

/-- The actual role-local reduction has perfect completeness for the public circuit relation. -/
theorem circuitCheck_complete :
    (circuitCheck C).Complete (voleWorld F (((p + k) + C.size) + 1))
      (fun statement w => C.eval (arithInterpretation F) (Fin.append statement.1 w) = statement.2)
      Interactive.Accept 0 := by
  rintro ⟨x, y⟩ w hy
  have hrun : (voleWorld F (((p + k) + C.size) + 1)).eval ((circuitCheck C).run (x, y) w) =
      (do
        let c ← voleIdealDist F (((p + k) + C.size) + 1)
        let r ← PMF.uniformOfFintype (CircuitMulGate C → F)
        return (((voleCommitWitness (circuitTrace C x w) (Fin.init c.u),
          circuitLinearCoeffs C *ᵥ Fin.init c.v),
          (r, (maskedMulCheckReply (fun i => circuitMulInput C i 0)
            (fun i => circuitMulInput C i 1) (circuitMulOutput C)
            (circuitTrace C x w) c.u c.v r, ()))), some (), ((), ()))) := by
    simp only [World.eval, Reduction.run, Verifier.execute, circuitCheck_output]
    simp only [interp_norm, pmf_norm, circuitCheck, liftProver, runStrategy, circuitCheckSpec,
      threeMoveSpec, voleWorld, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, pure_bind, VOLECorrelation.senderView]
    apply PMF.bind_congr_on_support
    intro c hc
    rw [← OracleComp.substitute_eq_interpret]
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample _) (some c)).bind _ = _
    simp only [pmf_norm, ProbOracleComp.runWith_sample, ProbComp.eval_uniform]
    congr 1 with r : 1
    simp only [circuitVerify_correct C x w y hy c (valid_of_mem_support_voleIdealDist hc) r,
      ite_true]
  rw [hrun]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
    Interactive.Accept]
  simp

end CircuitBase

section CircuitSound

open Circuits Interactive Interactive.Spec Probability
open scoped Matrix ENNReal

variable {F : Type} {p k m : ℕ}

section Ring

variable [CommRing F] [Fintype F] [DecidableEq F]

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem interpret_liftProver {n : ℕ} {α : Type}
    (c : VOLECorrelation F n) (program : ProbOracleComp (voleSenderSpec F n) α) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
      (OracleComp.sumHandler (fun _ => PMF.pure c.senderView)
        (fun _ => PMF.pure c.receiverView)))
      (liftProver (oV := voleReceiverSpec F n) program) =
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
      (fun _ => PMF.pure c.senderView)) program := by
  rw [liftProver, OracleComp.interpret_interpret]
  congr 1 with (_ | _) <;> simp [OracleComp.sumHandler, ProbOracleComp.query]

/-- The actual malicious sender, including initialization, private coins and repeated setup reads,
uses only its two vectors. Its first message is fixed before weights, and its complete adaptive
reply is independent of the hidden key sampled last in this equal output law. -/
theorem circuitCheck_eval_execute (C : Circuit (arithSignature F) (p + k) m)
    {α : Type} (statement : (Fin p → F) × (Fin m → F))
    (P : ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1))
      (ProverStrategy (ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) α)) :
    (voleWorld F (((p + k) + C.size) + 1)).eval
      ((circuitCheck C).verifier.execute statement P) = (do
        let u ← PMF.uniformOfFintype (Fin (((p + k) + C.size) + 1) → F)
        let v ← PMF.uniformOfFintype (Fin (((p + k) + C.size) + 1) → F)
        let senderLaw {β : Type} := OracleComp.interpret (m := PMF) (α := β)
          (OracleComp.sumHandler ProbComp.unifOracle (fun _ : Unit => PMF.pure (u, v)))
        let st ← senderLaw P
        let (first, next) ← senderLaw st
        let r ← PMF.uniformOfFintype (CircuitMulGate C → F)
        let response ← senderLaw (next r)
        let (reply, result) ← senderLaw response
        let delta ← PMF.uniformOfFintype F
        return ((first, (r, (reply, ()))),
          (if circuitVerify C statement (voleSample u v delta).receiverView first r reply
            then some () else none), result)) := by
  rw [voleWorld_eval]
  simp only [voleIdealDist, pmf_norm]
  congr 1 with u : 1
  congr 1 with v : 1
  simp only [Verifier.execute, interp_norm, interpret_liftProver, circuitCheck_output]
  simp only [runStrategy, circuitCheck, circuitCheckSpec, threeMoveSpec, interp_norm, pmf_norm,
    ProbComp.eval_uniform, VOLECorrelation.senderView, voleSample]
  pmf_swap

omit [Fintype F] in
/-- With a valid sampled correlation, the verifier checks the extracted linear assignment and
one weighted multiplication polynomial. The fresh affine mask is subtracted from the reply. -/
theorem circuitVerify_sample_iff (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (u v : Fin (((p + k) + C.size) + 1) → F)
    (first : (Fin ((p + k) + C.size) → F) × ((Fin p ⊕ Fin C.size ⊕ Fin m) → F))
    (r : CircuitMulGate C → F) (reply : F × F) (delta : F) :
    let a := Fin.init u + first.1
    circuitVerify C statement (voleSample u v delta).receiverView first r reply = true ↔
      (∀ row, (circuitLinearCoeffs C *ᵥ a) row * delta +
          (circuitLinearCoeffs C *ᵥ Fin.init v) row =
        circuitLinearTargets C statement.1 statement.2 row * delta + first.2 row) ∧
      (∑ i, r i * ((a (circuitMulInput C i 0) * delta + v (circuitMulInput C i 0).castSucc) *
          (a (circuitMulInput C i 1) * delta + v (circuitMulInput C i 1).castSucc) -
          (a (circuitMulOutput C i) * delta + v (circuitMulOutput C i).castSucc) * delta)) =
        (reply.1 - u (Fin.last ((p + k) + C.size))) * delta +
          (reply.2 - v (Fin.last ((p + k) + C.size))) := by
  dsimp only
  rw [circuitVerify, decide_eq_true_eq]
  apply and_congr
  · let rows : (Fin p ⊕ Fin C.size ⊕ Fin m) ≃ Fin (p + (C.size + m)) :=
      (Equiv.sumCongr (.refl _) finSumFinEquiv).trans finSumFinEquiv
    change (∀ i, (circuitLinearCoeffs C *ᵥ
      voleAdjustReceiver (Fin.init (voleSample u v delta).w) first.1
        (voleSample u v delta).delta) (rows.symm i) =
      circuitLinearTargets C statement.1 statement.2 (rows.symm i) * delta +
        first.2 (rows.symm i)) ↔ _
    simp_rw [circuitLinear_adjusted C (voleSample u v delta) (valid_voleSample u v delta) first.1]
    exact ⟨fun h row => by simpa only [Equiv.symm_apply_apply, voleSample] using h (rows row),
      fun h i => h (rows.symm i)⟩
  · have hadjust : voleAdjustReceiver (Fin.init (voleSample u v delta).w) first.1 delta =
        fun j => (Fin.init u + first.1) j * delta + v j.castSucc := by
      ext j
      simp only [voleAdjustReceiver, Fin.init, voleSample, Pi.add_apply]
      ring
    simp only [maskedMulCheckValue, VOLECorrelation.receiverView, voleSample] at hadjust ⊢
    rw [hadjust]
    change _ + (u (Fin.last _) * delta + v (Fin.last _)) = _ ↔ _
    constructor <;> intro h <;> linear_combination h

end Ring

section Field

variable [Field F] [Fintype F] [DecidableEq F]

/-- A false public statement passes the circuit verifier with at most the batch mixture bound.
The correction and linear openings are fixed before the weights; the reply may depend arbitrarily
and randomly on those weights. This is the conditional bound used by the actual sender execution. -/
theorem toOuterMeasure_circuitVerify_le (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (hfalse : ¬ ∃ w, C.eval (arithInterpretation F) (Fin.append statement.1 w) = statement.2)
    (u v : Fin (((p + k) + C.size) + 1) → F)
    (first : (Fin ((p + k) + C.size) → F) × ((Fin p ⊕ Fin C.size ⊕ Fin m) → F))
    (reply : (CircuitMulGate C → F) → PMF (F × F)) :
    (do
      let r ← PMF.uniformOfFintype (CircuitMulGate C → F)
      let ab ← reply r
      let delta ← PMF.uniformOfFintype F
      return circuitVerify C statement (voleSample u v delta).receiverView first r ab
    ).toOuterMeasure {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞)) := by
  let a := Fin.init u + first.1
  by_cases hlinear : circuitLinearCoeffs C *ᵥ a =
      circuitLinearTargets C statement.1 statement.2
  · have hmul : ∃ i : CircuitMulGate C,
        a (circuitMulInput C i 0) * a (circuitMulInput C i 1) ≠ a (circuitMulOutput C i) := by
      contrapose! hfalse
      exact exists_witness_of_circuitChecks C statement.1 statement.2 a hlinear hfalse
    have hbound := toOuterMeasure_maskedMulCheckValue_le (Function.Embedding.refl F)
      (fun i => circuitMulInput C i 0) (fun i => circuitMulInput C i 1)
      (circuitMulOutput C) u v first.1 hmul reply
    simp only [pmf_norm, Function.Embedding.refl_apply] at hbound ⊢
    refine le_trans ?_ hbound
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun ab => mul_le_mul_of_nonneg_left ?_ zero_le
    change ((PMF.uniformOfFintype F).map _).toOuterMeasure {true} ≤
      ((PMF.uniformOfFintype F).map _).toOuterMeasure {true}
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine MeasureTheory.measure_mono fun delta hdelta => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, circuitVerify, decide_eq_true_eq,
      VOLECorrelation.receiverView, voleSample] at hdelta ⊢
    exact (of_decide_eq_true hdelta).2
  · refine le_trans ?_ (le_add_right le_rfl)
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun r =>
      PMF.toOuterMeasure_bind_le _ _ _ fun ab => ?_
    let rows : (Fin p ⊕ Fin C.size ⊕ Fin m) ≃ Fin (p + (C.size + m)) :=
      (Equiv.sumCongr (.refl _) finSumFinEquiv).trans finSumFinEquiv
    have hne : circuitLinearTargets C statement.1 statement.2 ∘ rows.symm ≠
        (circuitLinearCoeffs C *ᵥ a) ∘ rows.symm := fun h =>
      hlinear (funext fun row => by simpa using (congrFun h (rows row)).symm)
    refine le_trans ?_ (toOuterMeasure_voleVerifyOpening_le
      (v := (circuitLinearCoeffs C *ᵥ Fin.init v) ∘ rows.symm)
      (v' := first.2 ∘ rows.symm) hne)
    change ((PMF.uniformOfFintype F).map _).toOuterMeasure {true} ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.measure_mono fun delta hdelta i =>
      ((circuitVerify_sample_iff C statement u v first r ab delta).mp hdelta).1 (rows.symm i)

/-- Information-theoretic soundness for the public circuit language in the actual cached VOLE
world, against every role-local sender strategy. A false linear row has error at most `1 / |F|`;
otherwise a false public statement forces a false multiplication gate and the batch mixture bound
applies. These are disjoint assignment cases, so their bounds are not added. -/
theorem circuitCheck_sound (C : Circuit (arithSignature F) (p + k) m) :
    (circuitCheck C).verifier.Sound (voleWorld F (((p + k) + C.size) + 1))
      {statement | ∃ w, C.eval (arithInterpretation F) (Fin.append statement.1 w) = statement.2}
      Set.univ ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞))) := by
  intro statement hfalse α P
  rw [circuitCheck_eval_execute]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun u => PMF.toOuterMeasure_bind_le _ _ _ fun v =>
    PMF.toOuterMeasure_bind_le _ _ _ fun st => PMF.toOuterMeasure_bind_le _ _ _ fun first => ?_
  let senderLaw {β : Type} := OracleComp.interpret (m := PMF) (α := β)
    (OracleComp.sumHandler ProbComp.unifOracle (fun _ : Unit => PMF.pure (u, v)))
  have hbound := toOuterMeasure_circuitVerify_le C statement hfalse u v first.1
    (fun r => do
      let response ← senderLaw (first.2 r)
      let answer ← senderLaw response
      return answer.1)
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, pmf_norm] at hbound ⊢
  convert hbound using 1
  simp [senderLaw]

end Field

end CircuitSound

section CircuitPrivacy

open Circuits Interactive Interactive.Spec Probability
open scoped Matrix

variable {F : Type} [CommRing F] {p k m : ℕ}

/-- Recover the honest first message using only the public statement, corrections and receiver
share. Its linear openings are correct whenever the committed assignment meets those rows. -/
@[expose] def circuitPublicFirst (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (share : F × (Fin (((p + k) + C.size) + 1) → F))
    (d : Fin ((p + k) + C.size) → F) :
    (Fin ((p + k) + C.size) → F) × ((Fin p ⊕ Fin C.size ⊕ Fin m) → F) :=
  (d, fun row =>
    (circuitLinearCoeffs C *ᵥ voleAdjustReceiver (Fin.init share.2) d share.1) row -
      circuitLinearTargets C statement.1 statement.2 row * share.1)

/-- For a true circuit statement, the receiver-side reconstruction is exactly the sender's
linear opening. The actual sender computes its opening directly from its private mask vector. -/
theorem circuitPublicFirst_correct (C : Circuit (arithSignature F) (p + k) m)
    (x : Fin p → F) (w : Fin k → F) (y : Fin m → F)
    (hy : C.eval (arithInterpretation F) (Fin.append x w) = y)
    (c : VOLECorrelation F (((p + k) + C.size) + 1)) (hc : c.Valid) :
    circuitPublicFirst C (x, y) c.receiverView
        (voleCommitWitness (circuitTrace C x w) (Fin.init c.u)) =
      (voleCommitWitness (circuitTrace C x w) (Fin.init c.u),
        circuitLinearCoeffs C *ᵥ Fin.init c.v) := by
  refine Prod.ext rfl (funext fun row => ?_)
  change (circuitLinearCoeffs C *ᵥ
    voleAdjustReceiver (Fin.init c.w) (voleCommitWitness (circuitTrace C x w) (Fin.init c.u))
      c.delta) row - circuitLinearTargets C x y row * c.delta = _
  have hadd : Fin.init c.u + voleCommitWitness (circuitTrace C x w) (Fin.init c.u) =
      circuitTrace C x w := by simp [voleCommitWitness]
  rw [circuitLinear_adjusted C c hc, hadd, circuitTrace_linear C x w y hy, add_sub_cancel_left]

variable [Fintype F] [DecidableEq F] {Aux View : Type}

/-- Adapt a circuit receiver to the existing masked batch. Initialization and every selected
continuation are retained. The extra receiver-local setup read uses the same cached share. -/
@[expose] noncomputable def circuitReceiverAdapter (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (V : Aux → ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) View)) (z : Aux) :
    ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (maskedMulCheckSpec F (CircuitMulGate C) ((p + k) + C.size)) View) := do
  let verifier ← V z
  return fun d => do
    let share ← ProbOracleComp.query ()
    verifier (circuitPublicFirst C statement share d)

/-- Extend a masked-batch view with its receiver-reconstructible linear openings. -/
@[expose] def circuitExpandView (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (view : (F × (Fin (((p + k) + C.size) + 1) → F)) ×
      Transcript (maskedMulCheckSpec F (CircuitMulGate C) ((p + k) + C.size)) × View) :
    (F × (Fin (((p + k) + C.size) + 1) → F)) × Transcript (circuitCheckSpec C) × View :=
  let (share, (d, r, reply, ()), result) := view
  (share, (circuitPublicFirst C statement share d, r, reply, ()), result)

/-- The circuit receiver's actual role-local view: private share, entire transcript and terminal
result. Initialization precedes the honest sender. Each run uses one fresh cached correlation. -/
@[expose] noncomputable def circuitReceiverView (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (V : Aux → ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) View)) (w : Fin k → F) (z : Aux) :
    PMF ((F × (Fin (((p + k) + C.size) + 1) → F)) × Transcript (circuitCheckSpec C) × View) :=
  (voleWorld F (((p + k) + C.size) + 1)).eval do
    let share ← ProbOracleComp.query (.inr ())
    let v ← liftVerifier (V z)
    let p ← liftProver ((circuitCheck C).prover statement w)
    let (transcript, _, result) ← runAgainst (circuitCheckSpec C)
      (ProverStrategy.hoist liftProver _ p) (VerifierStrategy.hoist liftVerifier _ v)
    return (share, transcript, result)

/-- Witness-free simulation, using the existing adaptive masked-batch simulator and extending its
full transcript. The adapter accesses only the receiver share, without sender masks. -/
@[expose] noncomputable def circuitReceiverSimulate (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (V : Aux → ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) View)) (z : Aux) :
    ProbComp ((F × (Fin (((p + k) + C.size) + 1) → F)) × Transcript (circuitCheckSpec C) × View) :=
  circuitExpandView C statement <$>
    maskedMulCheckReceiverSimulate (fun i => circuitMulInput C i 0)
      (fun i => circuitMulInput C i 1) (circuitMulOutput C)
      (circuitReceiverAdapter C statement V) z

/-- The circuit interaction is the existing masked-batch interaction with reconstructed linear
openings, including the entire receiver state and transcript. The prover remains role-local. -/
theorem circuitReceiverView_eq_expand (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (V : Aux → ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) View)) (w : Fin k → F) (z : Aux)
    (hy : C.eval (arithInterpretation F) (Fin.append statement.1 w) = statement.2) :
    circuitReceiverView C statement V w z =
      (maskedMulCheckReceiverView (fun i => circuitMulInput C i 0)
        (fun i => circuitMulInput C i 1) (circuitMulOutput C)
        (circuitReceiverAdapter C statement V) (circuitTrace C statement.1 w) z).map
          (circuitExpandView C statement) := by
  rw [maskedMulCheckReceiverView_eq_run]
  unfold circuitReceiverView
  simp only [voleWorld_eval, PMF.monad_bind_eq_bind, PMF.map_bind]
  apply PMF.bind_congr_on_support
  intro c hc
  have hfirst := circuitPublicFirst_correct C statement.1 w statement.2 hy c
    (valid_of_mem_support_voleIdealDist hc)
  simp only [interp_norm, pmf_norm, VOLECorrelation.senderView, interpret_liftVerifier,
    circuitReceiverAdapter]
  congr 1 with verifier : 1
  simp only [circuitCheck, maskedMulCheck, qsMaskedCheck, liftProver, ProbOracleComp.query,
    OracleComp.sumHandler, runAgainst, ProverStrategy.hoist, VerifierStrategy.hoist,
    circuitCheckSpec, maskedMulCheckSpec, qsMaskedCheckSpec, threeMoveSpec,
    interpret_liftVerifier, PMF.map, Function.comp_def, circuitExpandView,
    maskedMulCheckReply_eq_qsMaskedCheckReply, interp_norm, pmf_norm]
  have hinit : (fun i => c.u (Fin.castAdd (2 - 1) i)) = Fin.init c.u := rfl
  rw [hinit, hfirst]

/-- Exact full-view simulation against every role-local receiver for a satisfying public circuit
statement. Auxiliary input is fixed before the trusted fresh setup; arbitrary captured private
coins and repeated receiver-share queries are preserved. This is one fixed session, without a
runtime, reset, concurrent composition or plain-model ZK claim. -/
theorem circuitReceiverView_eq_simulate (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (V : Aux → ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) View)) (w : Fin k → F) (z : Aux)
    (hy : C.eval (arithInterpretation F) (Fin.append statement.1 w) = statement.2) :
    circuitReceiverView C statement V w z =
      ProbComp.eval (circuitReceiverSimulate C statement V z) := by
  rw [circuitReceiverView_eq_expand C statement V w z hy,
    maskedMulCheckReceiverView_eq_simulate _ _ _ _ _ z (circuitTrace_mul C statement.1 w)]
  exact (ProbComp.eval_map _ _).symm

omit [DecidableEq F] in
/-- Every simulated view satisfies the public linear openings. This concerns the transcript
rather than the decision of an arbitrary receiver, and requires no witness. -/
theorem circuitReceiverSimulate_linear (C : Circuit (arithSignature F) (p + k) m)
    (statement : (Fin p → F) × (Fin m → F))
    (V : Aux → ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (((p + k) + C.size) + 1)))
        (circuitCheckSpec C) View)) (z : Aux)
    {delta : F} {q : Fin (((p + k) + C.size) + 1) → F} {d : Fin ((p + k) + C.size) → F}
    {openings : (Fin p ⊕ Fin C.size ⊕ Fin m) → F} {r : CircuitMulGate C → F} {reply : F × F}
    {view : View}
    (hview : ((delta, q), ((d, openings), r, reply, ()), view) ∈
      (ProbComp.eval (circuitReceiverSimulate C statement V z)).support)
    (row : Fin p ⊕ Fin C.size ⊕ Fin m) :
    (circuitLinearCoeffs C *ᵥ voleAdjustReceiver (Fin.init q) d delta) row =
      circuitLinearTargets C statement.1 statement.2 row * delta + openings row := by
  rw [circuitReceiverSimulate, ProbComp.eval_map, PMF.mem_support_map_iff] at hview
  obtain ⟨⟨share, ⟨d', _, _, ⟨⟩⟩, _⟩, _, hexpand⟩ := hview
  simp only [circuitExpandView, circuitPublicFirst, Prod.mk.injEq] at hexpand
  obtain ⟨rfl, ⟨⟨rfl, rfl⟩, -⟩, -⟩ := hexpand
  ring

end CircuitPrivacy

section CircuitConcrete

open Cslib.Circuits Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open scoped ENNReal NNReal Matrix

/-! ### Circuit soundness (`1/|F| + (1 - 1/|F|)*(2/|F|) ≤ 3/|F|`) -/

/-- Bundled public statement `(inputs, outputs)` and role-local sender strategy for
`circuitCheck`. -/
structure VOLECircuitAdv (F : Type) [CommRing F] {p k m : ℕ}
    (C : Circuit (arithSignature F) (p + k) m) (α : Type) where
  /-- Claimed public input and public output tuple. -/
  statement : (Fin p → F) × (Fin m → F)
  /-- Role-local prover strategy in `voleSenderSpec`. -/
  prover : ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1))
    (ProverStrategy (ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1)))
      (circuitCheckSpec C) α)

/-- Boolean soundness game for `circuitCheck C` in `voleWorld`: returns `true` iff the verifier
accepts (`verOut = some ()`). -/
@[expose] noncomputable def voleCircuitCheckGame {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) {α : Type}
    (adv : VOLECircuitAdv F C α) : Game :=
  ((voleWorld F (((p + k) + C.size) + 1)).eval
    ((circuitCheck C).verifier.execute adv.statement adv.prover)).map
      fun (_, verOut, _) => decide (verOut = some ())

/-- Exact mixture bound `1 / |F| + (1 - 1 / |F|) * (2 / |F|)` for `voleCircuitCheckGame` on any
unsatisfiable circuit statement. -/
theorem succProbability_voleCircuitCheckGame_le_mixture {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) {α : Type}
    (adv : VOLECircuitAdv F C α)
    (hfalse : ¬ ∃ w, C.eval (arithInterpretation F) (Fin.append adv.statement.1 w) =
      adv.statement.2) :
    Game.succProbability (voleCircuitCheckGame C adv) ≤
      (Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0)) := by
  have hle : (voleCircuitCheckGame C adv) true ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ + (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / Fintype.card F) := by
    rw [voleCircuitCheckGame, Cslib.Probability.PMF.map_decide_apply_true]
    exact (MeasureTheory.measure_mono fun ⟨_, verOut, _⟩ hr => ⟨(), Set.mem_univ (), hr⟩).trans
      (circuitCheck_sound C adv.statement hfalse α adv.prover)
  ennreal_to_nnreal [Game.succProbability, ENNReal.toNNReal_sub] using hle

/-- Simpler `3 / |F|` circuit soundness bound independent of `C.size`. -/
theorem succProbability_voleCircuitCheckGame_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) {α : Type}
    (adv : VOLECircuitAdv F C α)
    (hfalse : ¬ ∃ w, C.eval (arithInterpretation F) (Fin.append adv.statement.1 w) =
      adv.statement.2) :
    Game.succProbability (voleCircuitCheckGame C adv) ≤ 3 / (Fintype.card F : ℝ≥0) := by
  refine (succProbability_voleCircuitCheckGame_le_mixture C adv hfalse).trans ?_
  calc (Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0))
      ≤ (Fintype.card F : ℝ≥0)⁻¹ + 1 * (2 / (Fintype.card F : ℝ≥0)) := by
        gcongr
        exact tsub_le_self
    _ = 3 / (Fintype.card F : ℝ≥0) := by rw [inv_eq_one_div, one_mul]; ring

/-- **Concrete mixture `Game.SuccWithin` bound for `circuitCheck`.** -/
theorem voleCircuit_succWithin_mixture {Adversary Resource : Type*}
    {F α : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (C κ) (α κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A → ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2) :
    Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ)) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹ +
        (1 - (Fintype.card (F κ) : ℝ≥0)⁻¹) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  fun κ r A hw =>
    succProbability_voleCircuitCheckGame_le_mixture (C κ) (strategy A κ) (hfalse κ r A hw)

/-- **Concrete `3 / |F|` `Game.SuccWithin` bound for `circuitCheck`** (independent of `C.size`). -/
theorem voleCircuit_succWithin {Adversary Resource : Type*}
    {F α : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (C κ) (α κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A → ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2) :
    Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ)) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ r A hw => succProbability_voleCircuitCheckGame_le (C κ) (strategy A κ) (hfalse κ r A hw)

/-! ### Circuit ideal view privacy & native concrete simulation (`0`-error) -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` single-session ideal receiver view
simulation** of `circuitReceiverView` against the `noncomputable` witness-free simulator
`circuitReceiverSimulate` in `voleWorld` (no runtime bound; does not establish plain-model,
concurrent, or PPT-simulator zero knowledge). -/
theorem circuitReceiver_indistinguishableWithin {Resource : Type*} {Aux View : Type}
    {F : ℕ → Type} [∀ κ, CommRing (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (stmt : ∀ κ, (Fin (p κ) → F κ) × (Fin (m κ) → F κ))
    (V : ∀ κ, Aux → ProbOracleComp (voleReceiverSpec (F κ) (((p κ + k κ) + (C κ).size) + 1))
      (VerifierStrategy
        (ProbOracleComp (voleReceiverSpec (F κ) (((p κ + k κ) + (C κ).size) + 1)))
        (circuitCheckSpec (C κ)) View))
    (w : ∀ κ, Fin (k κ) → F κ) (z : Aux)
    (hy : ∀ κ, (C κ).eval (arithInterpretation (F κ)) (Fin.append (stmt κ).1 (w κ)) =
      (stmt κ).2)
    (Within : ℕ → Resource →
      (∀ κ, (F κ × (Fin (((p κ + k κ) + (C κ).size) + 1) → F κ)) ×
        Transcript (circuitCheckSpec (C κ)) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (circuitReceiverView (C κ) (stmt κ) (V κ) (w κ) z).bind
        fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (circuitReceiverSimulate (C κ) (stmt κ) (V κ) z >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [circuitReceiverView_eq_simulate (C κ) (stmt κ) (V κ) (w κ) z (hy κ), ← ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error `Game.IndistinguishableWithin` simulation by the list-level native
simulator `Native.simulate`**, over fixed ring `F`, layout `layout`, and first-order receiver
callbacks `receiver`. -/
theorem nativeVOLE_indistinguishableWithin {Resource : Type*} {F I First State Result : Type}
    [CommRing F] [Fintype F] [DecidableEq F]
    {n m : ℕ → ℕ} (left right output : ∀ κ, Fin (m κ) → Fin (n κ))
    (sample : ProbComp F) (hsample : ProbComp.eval sample = PMF.uniformOfFintype F)
    (receiver : Native.Receiver F I First State Result) (layout : I → Native.Input)
    (first : I → Native.Share F → List F → First) (input : ℕ → I)
    (hlayout : ∀ κ, layout (input κ) = Native.inputOfMaps (left κ) (right κ) (output κ))
    (w : ∀ κ, Fin (n κ) → F)
    (hw : ∀ κ i, w κ (left κ i) * w κ (right κ i) = w κ (output κ i))
    (Within : ℕ → Resource → (∀ _ : ℕ, Native.View F Result → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((maskedMulCheckReceiverView (left κ) (right κ) (output κ)
          ((receiver.mapFirst first).strategy (n κ) List.ofFn (Fin.val (n := m κ)))
          (w κ) (input κ)).map Native.viewToLists).bind fun v => ProbComp.eval (D κ v))
      (fun D κ =>
        ProbComp.eval (Native.simulate sample receiver layout first (input κ) >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [Native.receiverView_eq_eval_simulate (left κ) (right κ) (output κ) sample hsample
      receiver layout first (input κ) (hlayout κ) (w κ) (hw κ), ← ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-! ### Non-vacuity: false `1 * 1 = 0` squaring circuit cheating prover (`≥ 2 / |F|`) -/

/-- One-gate squaring circuit `x ↦ x * x` with `1` public input, `0` witness inputs, and `1`
public output. -/
@[expose, reducible] def voleCircuitSquare (F : Type) : Circuit (arithSignature F) (1 + 0) 1 :=
  Circuit.oneGate .mul (fun _ => 0)

/-- No witness exists for `voleCircuitSquare F` on the false statement `1 * 1 = 0`. -/
theorem voleCircuitSquare_false (F : Type) [CommRing F] [Nontrivial F] :
    ¬ ∃ w : Fin 0 → F,
      (voleCircuitSquare F).eval (arithInterpretation F) (Fin.append (fun _ => 1) w) =
        fun _ => 0 := by
  rintro ⟨w, h⟩
  have h0 := congrFun h 0
  change (1 : F) * 1 = 0 at h0
  simp at h0

private lemma voleCircuitSquare_line0 (F : Type) :
    (voleCircuitSquare F).program.lines ⟨0, by simp [voleCircuitSquare]⟩ =
      ⟨(ArithOp.mul : (arithSignature F).Op), fun _ => .input 0⟩ := by
  have hfin : (⟨0, by simp [voleCircuitSquare]⟩ : Fin (voleCircuitSquare F).size) =
      Fin.last 0 := Fin.ext rfl
  dsimp [voleCircuitSquare, Circuit.oneGate] at hfin ⊢
  rw [hfin]
  exact Program.lines_gate_last _ _

private def voleCircuitSquareGate (F : Type) : CircuitMulGate (voleCircuitSquare F) :=
  ⟨⟨0, by simp [voleCircuitSquare]⟩, by rw [voleCircuitSquare_line0 F]⟩

/-- Explicit cheating prover claiming `1 * 1 = 0` on `voleCircuitSquare F`: commits to wire values
`![1, 0]` (satisfying all linear checks identically) and chooses its masked multiplication reply so
that `Δ = 0` and `Δ = 1` always verify. -/
noncomputable def voleCircuitCheatAdv (F : Type) [CommRing F] :
    VOLECircuitAdv F (voleCircuitSquare F) Unit where
  statement := (fun _ => 1, fun _ => 0)
  prover := do
    let setup ← ProbOracleComp.query ()
    let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
    let d : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := aTarget - Fin.init setup.1
    let linOpen : (Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) → F :=
      fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init setup.2) row
    return (show ProbOracleComp
        (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
        (((Fin ((1 + 0) + (voleCircuitSquare F).size) → F) ×
          ((Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) → F)) ×
          ((CircuitMulGate (voleCircuitSquare F) → F) →
            ProbOracleComp (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
              (ProbOracleComp (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
                ((F × F) × Unit)))) from pure
      ((d, linOpen), fun r =>
        let w0 := r (voleCircuitSquareGate F)
        pure (pure
          ((w0 * (2 * setup.2 0 - setup.2 1 + 1) + setup.1 2,
            w0 * (setup.2 0 * setup.2 0) + setup.2 2), ()))))

@[simp] theorem voleCircuitCheatAdv_statement (F : Type) [CommRing F] :
    (voleCircuitCheatAdv F).statement = (fun _ => 1, fun _ => 0) := by rfl

private lemma voleCircuitSquare_linear (F : Type) [CommRing F]
    (row : Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) :
    (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ (![1, 0] : Fin _ → F)) row =
      circuitLinearTargets (voleCircuitSquare F) (fun _ => 1) (fun _ => 0) row := by
  suffices h : ∀ a : Fin ((1 + 0) + (voleCircuitSquare F).size) → F,
      a 0 = 1 → a 1 = 0 →
      (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ a) row =
        circuitLinearTargets (voleCircuitSquare F) (fun _ => 1) (fun _ => 0) row from
    h ![1, 0] rfl rfl
  intro a ha0 ha1
  rcases row with i | (i | j)
  · fin_cases i
    simp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec, dotProduct,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ha0
  · have hi : i = ⟨0, by simp [voleCircuitSquare]⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (by simpa [voleCircuitSquare] using i.isLt))
    rw [hi]
    dsimp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec]
    rw [voleCircuitSquare_line0 F]
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · fin_cases j
    simp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec, dotProduct,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ha1

private lemma voleCircuitSquare_mulInput (F : Type) (side : Fin 2) :
    circuitMulInput (voleCircuitSquare F) (voleCircuitSquareGate F) side = 0 := by
  have hcast : ∀ (line : Line (arithSignature F) (1 + 0) (voleCircuitSquare F).size)
      (_ : line = ⟨(ArithOp.mul : (arithSignature F).Op), fun _ => .input 0⟩)
      (hop : line.op = ArithOp.mul),
      line.wires (Fin.cast (by rw [hop]) side) = .input 0 := by
    rintro _ rfl _; rfl
  have hline : (voleCircuitSquare F).program.lines (voleCircuitSquareGate F).val =
      ⟨(ArithOp.mul : (arithSignature F).Op), fun _ => .input 0⟩ :=
    voleCircuitSquare_line0 F
  rw [circuitMulInput, hcast _ hline (voleCircuitSquareGate F).property]
  exact Fin.ext rfl

private lemma voleCircuitCheat_verify (F : Type) [CommRing F] [DecidableEq F]
    (u v : Fin (((1 + 0) + (voleCircuitSquare F).size) + 1) → F)
    (r : CircuitMulGate (voleCircuitSquare F) → F) (delta : F)
    (hdelta : delta = 0 ∨ delta = 1) :
    let g0 := voleCircuitSquareGate F
    let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
    let first : (Fin ((1 + 0) + (voleCircuitSquare F).size) → F) ×
        ((Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) → F) :=
      (aTarget - Fin.init u,
        fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init v) row)
    let reply : F × F :=
      (r g0 * (2 * v 0 - v 1 + 1) + u 2, r g0 * (v 0 * v 0) + v 2)
    circuitVerify (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
      (voleSample u v delta).receiverView first r reply = true := by
  intro g0 aTarget first reply
  have hiff := circuitVerify_sample_iff (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
    u v first r reply delta
  dsimp only at hiff
  rw [hiff]
  have ha : Fin.init u + first.1 = aTarget := add_sub_cancel _ _
  rw [ha]
  constructor
  · intro row
    rw [voleCircuitSquare_linear F row]
  · have huniv : (Finset.univ : Finset (CircuitMulGate (voleCircuitSquare F))) = {g0} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases i with ⟨iv, hp⟩
      fin_cases iv
      exact Subtype.ext (Fin.ext (by simp [g0, voleCircuitSquareGate]))
    have hin0 := voleCircuitSquare_mulInput F 0
    have hin1 := voleCircuitSquare_mulInput F 1
    have hout : circuitMulOutput (voleCircuitSquare F) g0 = 1 := by
      ext; simp [circuitMulOutput, g0]
    rw [Finset.sum_eq_single_of_mem g0 (Finset.mem_univ _) fun i _ hi =>
      (hi (Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ i))).elim]
    change r g0 * (((aTarget (circuitMulInput (voleCircuitSquare F) g0 0) * delta +
          v (circuitMulInput (voleCircuitSquare F) g0 0).castSucc) *
        (aTarget (circuitMulInput (voleCircuitSquare F) g0 1) * delta +
          v (circuitMulInput (voleCircuitSquare F) g0 1).castSucc)) -
        (aTarget (circuitMulOutput (voleCircuitSquare F) g0) * delta +
          v (circuitMulOutput (voleCircuitSquare F) g0).castSucc) * delta) =
      (reply.1 - u 2) * delta + (reply.2 - v 2)
    rw [hin0, hin1, hout]
    have ha0 : aTarget 0 = 1 := rfl
    have ha1 : aTarget 1 = 0 := rfl
    have hc0 : (0 : Fin ((1 + 0) + (voleCircuitSquare F).size)).castSucc = 0 := Fin.ext rfl
    have hc1 : (1 : Fin ((1 + 0) + (voleCircuitSquare F).size)).castSucc = 1 := Fin.ext rfl
    rw [ha0, ha1, hc0, hc1]
    simp only [reply]
    rcases hdelta with rfl | rfl <;> ring

private lemma voleCircuitCheat_law (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    voleCircuitCheckGame (voleCircuitSquare F) (voleCircuitCheatAdv F) = do
      let u ← PMF.uniformOfFintype (Fin (((1 + 0) + (voleCircuitSquare F).size) + 1) → F)
      let v ← PMF.uniformOfFintype (Fin (((1 + 0) + (voleCircuitSquare F).size) + 1) → F)
      let r ← PMF.uniformOfFintype (CircuitMulGate (voleCircuitSquare F) → F)
      let delta ← PMF.uniformOfFintype F
      let g0 := voleCircuitSquareGate F
      let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
      let first := (aTarget - Fin.init u,
        fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init v) row)
      let reply := (r g0 * (2 * v 0 - v 1 + 1) + u 2, r g0 * (v 0 * v 0) + v 2)
      return circuitVerify (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
        (voleSample u v delta).receiverView first r reply := by
  rw [voleCircuitCheckGame, voleCircuitCheatAdv, circuitCheck_eval_execute]
  simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  congr 1 with u : 1; congr 1 with v : 1; congr 1 with r : 1; congr 1 with delta : 1
  refine congrArg PMF.pure ?_
  split_ifs with h
  · simpa using h.symm
  · simpa using (Bool.eq_false_iff.mpr h).symm

/-- Concrete lower bound `2 / |F| ≤ succProbability (voleCircuitCheckGame (voleCircuitSquare F)
(voleCircuitCheatAdv F))` over every finite field `F`. -/
theorem two_div_le_succProbability_voleCircuitCheat (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    2 / (Fintype.card F : ℝ≥0) ≤
      Game.succProbability (voleCircuitCheckGame (voleCircuitSquare F)
        (voleCircuitCheatAdv F)) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
    ENNReal.coe_natCast, voleCircuitCheat_law]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun u _ =>
    Cslib.Probability.PMF.le_bind_apply_on_support _ fun v _ =>
    Cslib.Probability.PMF.le_bind_apply_on_support _ fun r _ => ?_
  change (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
    ((PMF.uniformOfFintype F).map fun delta => _) true
  classical
  rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure, PMF.toOuterMeasure_uniformOfFintype]
  let g0 := voleCircuitSquareGate F
  let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
  let first := (aTarget - Fin.init u,
    fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init v) row)
  let reply := (r g0 * (2 * v 0 - v 1 + 1) + u 2, r g0 * (v 0 * v 0) + v 2)
  have hpair : ({0, 1} : Finset F).card ≤
      (Finset.univ.filter fun delta : F =>
        delta ∈ {d : F | circuitVerify (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
          (voleSample u v d).receiverView first r reply = true}).card := by
    refine Finset.card_le_card fun delta hmem => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, voleCircuitCheat_verify F u v r delta hmem⟩
  rw [Finset.card_pair zero_ne_one] at hpair
  dsimp only [first, reply, aTarget, g0] at hpair
  rw [div_eq_mul_inv]
  gcongr
  exact_mod_cast hpair

/-- **Non-vacuity refutation for arithmetic-circuit VOLE soundness:** over any field family `F`,
arbitrary `{Adversary Resource}`, and any predicate `Within` admitting `A₀` at `(κ₀, r₀)` with
`strategy A₀ κ₀ = voleCircuitCheatAdv (F κ₀)`, no `Game.SuccWithin` bound strictly below
`2 / |F κ₀|` at `(κ₀, r₀)` can hold for `voleCircuitCheckGame`. -/
theorem not_voleCircuit_succWithin_lt {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (voleCircuitSquare (F κ)) Unit)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hstrat : strategy A₀ κ₀ = voleCircuitCheatAdv (F κ₀))
    (hε : ε κ₀ r₀ < 2 / (Fintype.card (F κ₀) : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (voleCircuitSquare (F κ)) (strategy A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hstrat] at hle
  exact not_lt_of_ge ((two_div_le_succProbability_voleCircuitCheat (F κ₀)).trans hle) hε

end CircuitConcrete

end Cslib.Crypto.Protocols.VOLE
