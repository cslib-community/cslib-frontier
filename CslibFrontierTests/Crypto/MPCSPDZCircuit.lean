/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
import Mathlib.Tactic.FinCases

/-!
# Concrete Tests for Multi-Gate SPDZ Online Circuit Evaluation

Exercises `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit` on the depth-2 multi-gate arithmetic
circuit `(x * y + c) * (x + z)` over `ZMod 7` (`m = 3`):

1. **Honest online evaluation (`honest7_eval_and_valid`):** wire-level `AuthShare.Valid`
   preservation and exact reconstruction `openedOutputs 0 = 5 = (2 * 4 + 3) * (2 + 1)`.
2. **Tampered intermediate mask opening (`tampered7_output_eq_three`):** shifting only the first
   multiplication gate's mask opening `d_0` alters the final output opening via downstream gates
   (`3 ≠ 5` in `ZMod 7`).
-/

namespace CslibFrontierTests.Crypto.MPCSPDZCircuit

open Cslib.Circuits
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.SPDZ

/-! ### Helper constructors for concrete 3-party authenticated shares -/

/-- Build a 3-party authenticated share over `ZMod q` with secret `v` and modifier `d`. -/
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

/-! ### Depth-2 arithmetic circuit `(x * y + c) * (x + z)` -/

/-- Depth-2 arithmetic program `(x * y + c) * (x + z)` with two multiplication gates. -/
private def mulAddMulProgram (q : ℕ) (c : ZMod q) :
    Program (arithSignature (ZMod q)) 3 5 :=
  let p0 : Program (arithSignature (ZMod q)) 3 0 := .empty
  let p1 := p0.gate ⟨.mul, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨.const c, Fin.elim0⟩
  let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p4 := p3.gate ⟨.add, ![.input 0, .input 2]⟩
  p4.gate ⟨.mul, ![.gate 2, .gate 3]⟩

/-- Depth-2 arithmetic circuit `(x * y + c) * (x + z)` over `ZMod q`. -/
private def mulAddMulCircuit (q : ℕ) (c : ZMod q) :
    Circuit (arithSignature (ZMod q)) 3 1 where
  program := mulAddMulProgram q c
  outputs := ![.gate 4]

private theorem eval_mulAddMulCircuit {q : ℕ} (c x y z : ZMod q) :
    (mulAddMulCircuit q c).eval (arithInterpretation (ZMod q)) ![x, y, z] 0 =
      (x * y + c) * (x + z) :=
  rfl

/-! ### 1. Honest 3-party SPDZ online evaluation over `ZMod 7` -/

/-- Test circuit `(x * y + 3) * (x + z)` over `ZMod 7`. -/
private def C7 : Circuit (arithSignature (ZMod 7)) 3 1 :=
  mulAddMulCircuit 7 3

private theorem eval_C7 (x y z : ZMod 7) :
    C7.eval (arithInterpretation (ZMod 7)) ![x, y, z] 0 = (x * y + 3) * (x + z) :=
  eval_mulAddMulCircuit 3 x y z

/-- Concrete global MAC key for the `ZMod 7` witness. -/
private def alpha7 : ZMod 7 := 5

/-- Concrete 3-party authenticated inputs `(2, 4, 1)` over `ZMod 7`. -/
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

/-- Beaver triple `(3, 5, 1)` over `ZMod 7` for the first multiplication gate. -/
private def triple7A : AuthTriple 7 3 where
  a := mkShare3 alpha7 3 0 2 6 1 4
  b := mkShare3 alpha7 5 0 4 0 2 3
  c := mkShare3 alpha7 1 0 3 5 6 2

/-- Beaver triple `(2, 6, 5)` over `ZMod 7` for the second multiplication gate. -/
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

/-- Gate-indexed triple assignment for `C7`. -/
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

/-! ### 2. Tampered intermediate opening (`mulShifts` on gate 0) alters final output -/

/-- Additive shift `(1, 0)` on only the first multiplication gate's opened masks. -/
private def tamperMulShifts7 : ProgramMulGate C7.program → ZMod 7 × ZMod 7 :=
  fun g => if g.val.val = 0 then (1, 0) else (0, 0)

private theorem tampered7_output_eq_three :
    (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)).openedOutputs 0 =
      3 := by
  decide

end CslibFrontierTests.Crypto.MPCSPDZCircuit
