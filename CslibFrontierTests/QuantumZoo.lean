/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.Complexity.Classes.BQP.Search
import CslibFrontier.Computability.Complexity.Classes.BQP.SBQP
import CslibFrontier.Computability.Complexity.Classes.BQP.ZQP
import CslibFrontier.Computability.Complexity.Classes.QNC
import CslibFrontierTests.BQPTensorContraction

/-! The first-bit language has exact acceptance without any gates. The same circuit witnesses
small-gap decision, and its empty layering has constant depth.
-/

namespace CslibFrontierTests.QuantumZoo

open Cslib Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM
  CslibFrontierTests.BQPTensorContraction

example : FirstBit ∈ SBQP encBits := by
  refine ⟨readFirst, 0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [encBits_apply, acceptProb_readFirst]
    rw [ite_eq_left (show x.headD false = true from hx)]
    norm_num
  · rw [encBits_apply, acceptProb_readFirst]
    rw [ite_eq_right (show x.headD false ≠ true from hx)]
    norm_num

private def readFirstLayered : LayeredCircuitFamily where
  width n := n + 1
  layers _ := []
  width_bound := ⟨Polynomial.X + 1, by simp⟩
  input_le_width := by omega
  width_pos := by omega
  arity_pos := by simp
  disjoint_wires := by simp

example : FirstBit ∈ QNC0 encBits := by
  refine ⟨readFirstLayered, ⟨0, by
    intro n layer hLayer
    exact (List.not_mem_nil hLayer).elim⟩,
    ⟨0, by simp [readFirstLayered]⟩, fun x => ?_⟩
  have hprob : readFirstLayered.acceptProb (encBits x) = readFirst.acceptProb x := by
    rw [encBits_apply]
    simp [LayeredCircuitFamily.acceptProb, readFirstLayered, UniformCircuitFamily.acceptProb,
      readFirst, Quantum.acceptProb, Circuit.ofCodes_nil]
  rw [hprob, acceptProb_readFirst]
  exact ⟨fun hx => ite_eq_left (show x.headD false = true from hx),
    fun hx => ite_eq_right (show x.headD false ≠ true from hx)⟩

private def readFlaggedAnswer : UniformAlgebraicCircuitFamily where
  gateCount := 0
  arity := Fin.elim0
  gate i := i.elim0
  algebraic i := i.elim0
  width n := n + 2
  instructions _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_instructions := ComputableInPolyTime.const _
  input_le_width := by omega
  output_le_width := by omega
  label_lt := by simp
  wires_length := by simp
  wires_nodup := by simp
  wires_lt := by simp

example : readFlaggedAnswer.answerProb [false, true] false = 1 := by
  change measureProb (Circuit.run [] (inputState 4 [false, true]))
    (patternAt 4 [(0, false), (1, true)]) = 1
  rw [Circuit.run, Circuit.eval_nil, measureProb_ket,
    ite_eq_left (by decide)]

example : readFlaggedAnswer.answerProb [true, false] true = 0 := by
  change measureProb (Circuit.run [] (inputState 4 [true, false]))
    (patternAt 4 [(0, true), (1, true)]) = 0
  rw [Circuit.run, Circuit.eval_nil, measureProb_ket,
    ite_eq_right (by decide)]

private noncomputable def notPerm : Equiv.Perm (Fin 1 → Bool) :=
  Function.Involutive.toPerm (fun x _ => !x 0) fun x => by
    funext i
    fin_cases i
    simp

private noncomputable def flipFlag : UniformAlgebraicCircuitFamily where
  gateCount := 1
  arity _ := 1
  gate _ := Gate.ofPerm notPerm
  algebraic _ x y := by
    rw [Gate.ofPerm_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  width n := n + 2
  instructions _ := [⟨0, [1]⟩]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_instructions := ComputableInPolyTime.const _
  input_le_width := by omega
  output_le_width := by omega
  label_lt := by simp
  wires_length := by simp
  wires_nodup := by simp
  wires_lt := by simp

/-- Applying `Gate.ofPerm notPerm` to wire `1` sets the answer flag while preserving wire `0`,
giving a one-gate `ZQP` witness for `{true}` under `encBool`. -/
example : ({true} : Set Bool) ∈ ZQP encBool := by
  refine ⟨flipFlag, fun b => ?_⟩
  have hprob (ans : Bool) : flipFlag.answerProb [b] ans = if b = ans then 1 else 0 := by
    let wire1 : Fin 1 ↪ Fin 3 := ⟨fun _ => ⟨1, by decide⟩, fun i j _ => Subsingleton.elim i j⟩
    have hcirc : flipFlag.circuit 1 = [⟨1, Gate.ofPerm notPerm, wire1⟩] := by
      simp only [UniformAlgebraicCircuitFamily.circuit, flipFlag, List.attach_cons, List.attach_nil,
        List.map_cons, List.map_nil]
      congr 1
      apply congrArg (PlacedGate.mk 1 (Gate.ofPerm notPerm))
      ext i
      fin_cases i
      rfl
    unfold UniformAlgebraicCircuitFamily.answerProb
    rw [show ([b] : List Bool).length = 1 from rfl, hcirc]
    dsimp only [flipFlag]
    rw [Circuit.run, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ofPerm_ket,
      measureProb_ket]
    have hsplit : (splitEquiv wire1).symm
        (notPerm (inputState 3 [b] ∘ wire1), (splitEquiv wire1 (inputState 3 [b])).2) =
        fun i : Fin 3 => match i.val with | 0 => b | 1 => true | _ => false := by
      rw [Equiv.symm_apply_eq]
      ext i
      · fin_cases i
        cases b <;> rfl
      · cases i with
        | mk j hj =>
          fin_cases j
          · cases b <;> rfl
          · exact absurd ⟨0, rfl⟩ hj
          · cases b <;> rfl
    rw [hsplit]
    cases b <;> cases ans <;> simp [patternAt, readBit]
  cases b <;> simp [encBool_apply, hprob] <;> norm_num

/-- Reading the measured register solves the multi-valued relation `w.headD false = x.headD false`
via `readFirst`: the decoder inspects only the measurement outcome, not the input `x`. -/
example : (fun (x w : List Bool) => w.headD false = x.headD false) ∈ FBQP encBits encBits := by
  refine ⟨fun x => ⟨x, rfl⟩, readFirst, fun p => some p.2, by fun_prop, ?_⟩
  intro ε hε
  refine ⟨0, fun x _ => ?_⟩
  have hmeas :
      Circuit.measure (Circuit.ofCodes (x.length + 1) []) (inputState (x.length + 1) x) =
        PMF.pure (inputState (x.length + 1) x) := by
    ext y
    simp only [Circuit.ofCodes_nil, Circuit.measure_apply, Circuit.run, Circuit.eval_nil,
      ket_apply, PMF.pure_apply]
    by_cases h : y = inputState (x.length + 1) x
    · subst h; simp
    · simp [h]
  have hhead : (List.ofFn (inputState (x.length + 1) x)).headD false = x.headD false := by
    rw [List.ofFn_succ, List.headD_cons]
    cases x <;> rfl
  change 1 - ε ≤ ((Circuit.measure (Circuit.ofCodes (x.length + 1) [])
    (inputState (x.length + 1) x)).toOuterMeasure
      {y | (List.ofFn y).headD false = x.headD false}).toReal
  rw [hmeas, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_ofPred_eq, hhead, ite_true, ENNReal.toReal_one]
  linarith

end CslibFrontierTests.QuantumZoo
