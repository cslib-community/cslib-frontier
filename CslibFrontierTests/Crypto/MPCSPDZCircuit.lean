/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Tests for Multi-Gate SPDZ Online Circuit Evaluation, `MACCheck`, and Privacy

Exercises `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit` on depth-2 multi-gate arithmetic
circuits `(x * y + c) * (x + z)` over `ZMod 7` (`m = 3`) and `ZMod 17` (`m = 2`):

1. **Honest online evaluation:** wire-level `AuthShare.Valid` preservation, exact reconstruction
   of `C.eval`, and honest batch `MACCheck` completeness `= 1`.
2. **Tampered intermediate mask opening (`≤ 2 / q` soundness):** shifting only the first
   multiplication gate's mask opening `d_0` alters the final output opening via downstream gates
   (`3 ≠ 5` in `ZMod 7`), yielding nonzero `circuitBatchError` and `≤ 2 / 7` (and `≤ 2 / 17`)
   soundness in `macCheckSoundnessGame` and `macCheckSoundnessAdvGame`.
3. **Online-phase transcript privacy:** exact proper-coalition simulation for `I = {0, 1} ⊂ Fin 3`
   via `eval_spdzOnlineReal_eq_sim` and uniform opened-mask distribution via
   `eval_openedMasks_eq_uniform`.
-/

namespace CslibFrontierTests.Crypto.MPCSPDZCircuit

open Cslib Cslib.Circuits Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal

/-! ### Helper constructors for concrete 3-party and 2-party authenticated shares -/

private def mkShare3 {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) : AuthShare q 3 where
  delta := d
  valShares := ![v0, v1, v - v0 - v1]
  macShares := ![m0, m1, alpha * (v + d) - m0 - m1]

private theorem mkShare3_secret {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).secret = v := by
  simp [mkShare3, AuthShare.secret, Fin.sum_univ_three]

private theorem mkShare3_valid {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).Valid alpha := by
  simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, mkShare3, Fin.sum_univ_three]

private def mkShare2 {q : ℕ} (alpha v d v0 m0 : ZMod q) : AuthShare q 2 where
  delta := d
  valShares := ![v0, v - v0]
  macShares := ![m0, alpha * (v + d) - m0]

private theorem mkShare2_secret {q : ℕ} (alpha v d v0 m0 : ZMod q) :
    (mkShare2 alpha v d v0 m0).secret = v := by
  simp [mkShare2, AuthShare.secret, Fin.sum_univ_two]

private theorem mkShare2_valid {q : ℕ} (alpha v d v0 m0 : ZMod q) :
    (mkShare2 alpha v d v0 m0).Valid alpha := by
  simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, mkShare2, Fin.sum_univ_two]

/-! ### Depth-2 arithmetic circuit `(x * y + c) * (x + z)` -/

private def mulAddMulProgram (q : ℕ) (c : ZMod q) :
    Program (arithSignature (ZMod q)) 3 5 :=
  let p0 : Program (arithSignature (ZMod q)) 3 0 := .empty
  let p1 := p0.gate ⟨.mul, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨.const c, Fin.elim0⟩
  let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p4 := p3.gate ⟨.add, ![.input 0, .input 2]⟩
  p4.gate ⟨.mul, ![.gate 2, .gate 3]⟩

private def mulAddMulCircuit (q : ℕ) (c : ZMod q) :
    Circuit (arithSignature (ZMod q)) 3 1 where
  program := mulAddMulProgram q c
  outputs := ![.gate 4]

private theorem eval_mulAddMulCircuit {q : ℕ} (c x y z : ZMod q) :
    (mulAddMulCircuit q c).eval (arithInterpretation (ZMod q)) ![x, y, z] 0 =
      (x * y + c) * (x + z) :=
  rfl

/-! ### 1. Honest 3-party SPDZ online evaluation and `MACCheck` over `ZMod 7` -/

private def C7 : Circuit (arithSignature (ZMod 7)) 3 1 :=
  mulAddMulCircuit 7 3

private theorem eval_C7 (x y z : ZMod 7) :
    C7.eval (arithInterpretation (ZMod 7)) ![x, y, z] 0 = (x * y + 3) * (x + z) :=
  eval_mulAddMulCircuit 3 x y z

private def alpha7 : ZMod 7 := 5

private def keyShares7 : Fin 3 → ZMod 7 := ![2, 2, 1]

private theorem sum_keyShares7 : (∑ i : Fin 3, keyShares7 i) = alpha7 := by
  decide

private def inputs7 : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 2 1 5 4 3 1,
    mkShare3 alpha7 4 2 1 6 4 0,
    mkShare3 alpha7 1 0 3 2 5 6]

private theorem inputs7_valid : ∀ i, (inputs7 i).Valid alpha7 := by
  intro i
  fin_cases i <;> exact mkShare3_valid ..

private theorem inputs7_secret :
    (fun i => (inputs7 i).secret) = ![2, 4, 1] := by
  ext i
  fin_cases i <;> simp [inputs7, mkShare3_secret]

private def triple7A : AuthTriple 7 3 where
  a := mkShare3 alpha7 3 0 2 6 1 4
  b := mkShare3 alpha7 5 0 4 0 2 3
  c := mkShare3 alpha7 1 0 3 5 6 2

private def triple7B : AuthTriple 7 3 where
  a := mkShare3 alpha7 2 0 1 1 5 0
  b := mkShare3 alpha7 6 0 2 3 4 1
  c := mkShare3 alpha7 5 0 4 4 3 6

private theorem triple7A_valid : triple7A.Valid alpha7 := by
  refine ⟨mkShare3_valid .., mkShare3_valid .., mkShare3_valid .., ?_⟩
  simp only [triple7A, mkShare3_secret]
  decide

private theorem triple7B_valid : triple7B.Valid alpha7 := by
  refine ⟨mkShare3_valid .., mkShare3_valid .., mkShare3_valid .., ?_⟩
  simp only [triple7B, mkShare3_secret]
  decide

private def triples7 : ProgramMulGate C7.program → AuthTriple 7 3 :=
  fun g => if g.val.val = 0 then triple7A else triple7B

private theorem triples7_valid : ∀ g, (triples7 g).Valid alpha7 := by
  intro g
  by_cases hg : g.val.val = 0 <;> simp [triples7, hg, triple7A_valid, triple7B_valid]

private theorem honest7_eval_and_valid :
    let res := evalAuthCircuit C7 inputs7 triples7
    (∀ w, (res.wireShares w).Valid alpha7) ∧
      (∀ g, (res.dShares g).Valid alpha7 ∧ (res.eShares g).Valid alpha7) ∧
      (∀ j, (res.outputShares j).Valid alpha7) ∧
      res.openedOutputs 0 = 5 := by
  obtain ⟨hw, hde, ho⟩ :=
    evalAuthCircuit_valid C7 inputs7 triples7 inputs7_valid triples7_valid
  have hsec := (evalAuthCircuit_secret C7 inputs7 triples7
    (fun g => (triples7_valid g).right.right.right)).right.right.left 0
  rw [inputs7_secret, eval_C7] at hsec
  have hval : ((2 * 4 + 3) * (2 + 1) : ZMod 7) = 5 := by decide
  exact ⟨hw, hde, ho, hsec.trans hval⟩

private theorem honest7_macCheck_eq_one :
    let res := evalAuthCircuit C7 inputs7 triples7
    let weights : Fin (circuitBatchLen C7) → ZMod 7 := fun _ => 1
    ((macCheckProtocol 7 3 (circuitBatchLen C7)
        (pure (0 : ZMod 7)) (fun x r => x + r)).evalWith noOracleWorld
      (circuitPartyCheckInput res keyShares7 weights)).map Prod.snd =
      PMF.pure (fun _ => true) :=
  eval_snd_macCheckProtocol_circuit_eq_pure_true
    (pure (0 : ZMod 7)) (fun x r => x + r) C7 inputs7 triples7 keyShares7
    (fun _ => 1) inputs7_valid triples7_valid sum_keyShares7

/-! ### 2. Tampered intermediate opening (`mulShifts` on gate 0) caught with `≤ 2 / 7` -/

private def tamperMulShifts7 : ProgramMulGate C7.program → ZMod 7 × ZMod 7 :=
  fun g => if g.val.val = 0 then (1, 0) else (0, 0)

private theorem tampered7_output_eq_three :
    (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)).openedOutputs 0 =
      3 := by
  decide

private theorem tampered7_output_ne_eval :
    ∃ j, (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7
        (fun _ => 0)).openedOutputs j ≠
      C7.eval (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret) j := by
  refine ⟨0, ?_⟩
  rw [tampered7_output_eq_three, inputs7_secret, eval_C7]
  decide

private theorem tampered7_batchError_ne_zero :
    circuitBatchError
      (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)) ≠ 0 :=
  circuitBatchError_ne_zero_of_output_ne C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)
    (fun g => (triples7_valid g).right.right.right) tampered7_output_ne_eval

private theorem tampered7_soundness_le (deltaShift : (Fin (circuitBatchLen C7) → ZMod 7) → ZMod 7) :
    (ProbComp.eval (macCheckSoundnessGame 7 (circuitBatchLen C7)
      (circuitBatchError
        (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)))
      deltaShift)) true ≤ 2 / (7 : ℝ≥0∞) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact eval_macCheckSoundness_circuit_le C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)
    (fun g => (triples7_valid g).right.right.right) tampered7_output_ne_eval deltaShift

private theorem tampered7_adv_soundness_le
    (deltaShift : Unit → (Fin (circuitBatchLen C7) → ZMod 7) → ZMod 7) :
    (ProbComp.eval (macCheckSoundnessAdvGame 7 (circuitBatchLen C7) (pure ())
      (fun _ => circuitBatchError
        (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)))
      deltaShift)) true ≤ 2 / (7 : ℝ≥0∞) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact eval_macCheckSoundnessAdv_circuit_le C7 (pure ())
    (fun _ => inputs7) (fun _ => triples7) (fun _ => tamperMulShifts7) (fun _ _ => 0)
    deltaShift

/-! ### 3. Second prime check (`ZMod 17`, `m = 2`) -/

private def C17 : Circuit (arithSignature (ZMod 17)) 3 1 :=
  mulAddMulCircuit 17 4

private theorem eval_C17 (x y z : ZMod 17) :
    C17.eval (arithInterpretation (ZMod 17)) ![x, y, z] 0 = (x * y + 4) * (x + z) :=
  eval_mulAddMulCircuit 4 x y z

private def alpha17 : ZMod 17 := 6

private def inputs17 : Fin 3 → AuthShare 17 2 :=
  ![mkShare2 alpha17 3 0 10 2,
    mkShare2 alpha17 5 1 7 11,
    mkShare2 alpha17 2 0 1 9]

private theorem inputs17_valid : ∀ i, (inputs17 i).Valid alpha17 := by
  intro i
  fin_cases i <;> exact mkShare2_valid ..

private theorem inputs17_secret :
    (fun i => (inputs17 i).secret) = ![3, 5, 2] := by
  ext i
  fin_cases i <;> simp [inputs17, mkShare2_secret]

private def triple17A : AuthTriple 17 2 where
  a := mkShare2 alpha17 4 0 1 8
  b := mkShare2 alpha17 7 0 5 3
  c := mkShare2 alpha17 11 0 6 12

private def triple17B : AuthTriple 17 2 where
  a := mkShare2 alpha17 9 0 3 4
  b := mkShare2 alpha17 6 0 2 15
  c := mkShare2 alpha17 3 0 8 1

private theorem triple17A_valid : triple17A.Valid alpha17 := by
  refine ⟨mkShare2_valid .., mkShare2_valid .., mkShare2_valid .., ?_⟩
  simp only [triple17A, mkShare2_secret]
  decide

private theorem triple17B_valid : triple17B.Valid alpha17 := by
  refine ⟨mkShare2_valid .., mkShare2_valid .., mkShare2_valid .., ?_⟩
  simp only [triple17B, mkShare2_secret]
  decide

private def triples17 : ProgramMulGate C17.program → AuthTriple 17 2 :=
  fun g => if g.val.val = 0 then triple17A else triple17B

private theorem triples17_valid : ∀ g, (triples17 g).Valid alpha17 := by
  intro g
  by_cases hg : g.val.val = 0 <;> simp [triples17, hg, triple17A_valid, triple17B_valid]

private theorem honest17_eval_and_soundness :
    (evalAuthCircuit C17 inputs17 triples17).openedOutputs 0 = 10 ∧
      (ProbComp.eval (macCheckSoundnessGame 17 (circuitBatchLen C17)
        (circuitBatchError
          (evalAuthCircuitWith C17 inputs17 triples17 (fun _ => (0, 0)) (fun _ => 2)))
        (fun _ => 0))) true ≤ 2 / (17 : ℝ≥0∞) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hsec := (evalAuthCircuit_secret C17 inputs17 triples17
    (fun g => (triples17_valid g).right.right.right)).right.right.left 0
  rw [inputs17_secret, eval_C17] at hsec
  have hval : ((3 * 5 + 4) * (3 + 2) : ZMod 17) = 10 := rfl
  have hhon : (evalAuthCircuit C17 inputs17 triples17).openedOutputs 0 = 10 :=
    hsec.trans hval
  have hne : ∃ j, (evalAuthCircuitWith C17 inputs17 triples17
        (fun _ => (0, 0)) (fun _ => 2)).openedOutputs j ≠
      C17.eval (arithInterpretation (ZMod 17)) (fun i => (inputs17 i).secret) j := by
    refine ⟨0, ?_⟩
    have h0 : (evalAuthCircuitWith C17 inputs17 triples17
        (fun _ => (0, 0)) (fun _ => 2)).openedOutputs 0 = 12 := by
      have hbase : (evalAuthCircuitWith C17 inputs17 triples17
          (fun _ => (0, 0)) (fun _ => 2)).openedOutputs 0 =
          (evalAuthCircuit C17 inputs17 triples17).openedOutputs 0 + 2 := by
        simp only [evalAuthCircuit, evalAuthCircuitWith, add_zero]
      rw [hbase, hhon]
      rfl
    rw [h0, inputs17_secret, eval_C17]
    decide +revert
  exact ⟨hhon, eval_macCheckSoundness_circuit_le C17 inputs17 triples17
    (fun _ => (0, 0)) (fun _ => 2) (fun g => (triples17_valid g).right.right.right)
    hne (fun _ => 0)⟩

/-! ### 4. Exact online-phase simulation and uniform opened-mask distribution (`ZMod 7`) -/

private def coalition7 : Finset (Fin 3) := {0, 1}

private theorem coalition7_ne_univ : coalition7 ≠ Finset.univ := by
  decide

private theorem online7_privacy_sim :
    ProbComp.eval (spdzOnlineReal C7 coalition7 alpha7 inputs7) =
      ProbComp.eval (spdzOnlineSim C7 coalition7
        (fun i => CorruptAuthShare.ofAuthShare coalition7 (inputs7 i))
        (C7.eval (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret))) :=
  eval_spdzOnlineReal_eq_sim C7 coalition7 coalition7_ne_univ alpha7 inputs7

private theorem online7_openedMasks_uniform :
    ProbComp.eval (do
      let triples ← sampleCircuitTriples 7 3 C7 alpha7
      return (evalAuthCircuit C7 inputs7 triples).openedMasks) =
      PMF.uniformOfFintype (ProgramMulGate C7.program → ZMod 7 × ZMod 7) :=
  eval_openedMasks_eq_uniform C7 alpha7 inputs7

end CslibFrontierTests.Crypto.MPCSPDZCircuit
