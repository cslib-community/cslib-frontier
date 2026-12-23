/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.UniformBridge
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for the Uniform-to-Finite-Dimensional `QIP` Bridge

Non-vacuity and boundary tests for
`CslibFrontier.Computability.Complexity.Classes.QIP.UniformBridge`:

* A `0`-exchange (`r = 0`) uniform verifier (`firstBitVerifier`) accepting iff the first input bit
  is `true`, exercising `qipUnitaryValue`, `qipChannelValue`, and the `PromiseQIP`/`QIP`
  characterizations on a non-trivial input-reading language (`firstBitLang`).
* A `1`-exchange (`r = 1`, `m = 2`) interactive verifier (`messageCopyVerifier`) copying the single
  message qubit onto the verifier's decision qubit via a final CNOT, distinguishing passive (`0`)
  from active (`1`) provers, simulating a non-power-of-two `PReg = Fin 3` unitary prover (with
  nonzero `p0 = 1`) onto `2` qubits, and simulating a genuinely mixed 2-Kraus CPTP channel prover
  (exact acceptance probability `1 / 2`) onto the bounded `5`-qubit workspace.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.UniformBridge

open Cslib Cslib.Quantum Cslib.Complexity Finset _root_.Matrix
open scoped Kronecker

/-! ### `0`-exchange verifier and non-trivial `QIP` / `PromiseQIP` witness -/

/-- A `0`-exchange uniform verifier with `n + 1` private qubits, `0` message qubits, and empty
final circuit: it accepts iff the first bit of the input word is `true`. -/
def firstBitVerifier : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := 0
  exchangeTurns _ := []
  finalTurn _ := []
  computableInPolyTime_privateWidth := by polytime
  computableInPolyTime_messageWidth := .const 0
  computableInPolyTime_exchangeTurns := .const []
  computableInPolyTime_finalTurn := .const []
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed _ gates hgates _ hg := by
    simp only [List.nil_append, List.mem_singleton] at hgates
    subst hgates
    cases hg

/-- The language of bit strings starting with `true`. -/
def firstBitLang : Set (List Bool) :=
  {x | x.headD false = true}

private theorem firstBitVerifier_acceptProb (x : List Bool) {p : ℕ}
    (strategy : firstBitVerifier.Strategy x.length p) :
    firstBitVerifier.acceptProb x strategy = if x.headD false then 1 else 0 := by
  have hinter : firstBitVerifier.interaction x.length strategy = [] := rfl
  unfold UniformInteractiveVerifier.acceptProb
  rw [hinter, Circuit.run, Circuit.eval_nil]
  change measureProb (ket (inputState (x.length + 1 + 0 + p) x))
      (accepting (x.length + 1 + 0 + p)) = _
  have hmem : inputState (x.length + 1 + 0 + p) x ∈ accepting (x.length + 1 + 0 + p) ↔
      x.headD false = true := by
    rw [mem_accepting (by omega : 0 < x.length + 1 + 0 + p)]
    cases x <;> simp [inputState]
  unfold measureProb
  by_cases hs : inputState (x.length + 1 + 0 + p) x ∈ accepting (x.length + 1 + 0 + p)
  · rw [ite_eq_left (hmem.mp hs), Finset.sum_eq_single_of_mem _ hs]
    · simp
    · intro y _ hy
      simp [ket_apply, hy]
  · rw [ite_eq_right (mt hmem.mpr hs)]
    exact Finset.sum_eq_zero fun y hy => by
      simp [ket_apply, show y ≠ inputState (x.length + 1 + 0 + p) x from fun h => hs (h ▸ hy)]

theorem firstBitVerifier_qipUnitaryValue (x : List Bool) :
    qipUnitaryValue (firstBitVerifier.toQIPVerifier x) = if x.headD false then 1 else 0 := by
  have hs0 : firstBitVerifier.Strategy x.length 0 := fun i => Fin.elim0 i
  refine le_antisymm ?_ ?_
  · rw [firstBitVerifier.qipUnitaryValue_toQIPVerifier_le_iff]
    intro p s
    rw [firstBitVerifier_acceptProb]
  · rw [← firstBitVerifier_acceptProb x hs0]
    exact firstBitVerifier.acceptProb_le_qipUnitaryValue_toQIPVerifier x hs0

theorem firstBitVerifier_true_and_false :
    qipUnitaryValue (firstBitVerifier.toQIPVerifier [true]) = 1 ∧
    qipChannelValue (firstBitVerifier.toQIPVerifier [true]) = 1 ∧
    qipUnitaryValue (firstBitVerifier.toQIPVerifier [false]) = 0 ∧
    qipChannelValue (firstBitVerifier.toQIPVerifier [false]) = 0 ∧
    qipUnitaryValue (firstBitVerifier.toQIPVerifier []) = 0 := by
  simp only [qipValue_channel_eq_unitary, firstBitVerifier_qipUnitaryValue]
  norm_num

theorem firstBitLang_mem_QIP :
    firstBitLang ∈ QIP (Function.Embedding.refl (List Bool)) ∧
    PromiseProblem.ofSet firstBitLang ∈ PromiseQIP (Function.Embedding.refl (List Bool)) ∧
    [true] ∈ firstBitLang ∧ [false] ∉ firstBitLang ∧ [] ∉ firstBitLang := by
  have hqip : firstBitLang ∈ QIP (Function.Embedding.refl (List Bool)) := by
    rw [mem_QIP_iff_qipUnitaryValue]
    refine ⟨firstBitVerifier, fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : x.headD false = true := hx
      simp only [Function.Embedding.refl_apply, firstBitVerifier_qipUnitaryValue, hx', ↓reduceIte]
      norm_num
    · have hx' : x.headD false ≠ true := hx
      simp only [Function.Embedding.refl_apply, firstBitVerifier_qipUnitaryValue,
        ite_eq_right hx']
      norm_num
  have hprom : PromiseProblem.ofSet firstBitLang ∈
      PromiseQIP (Function.Embedding.refl (List Bool)) := by
    rw [mem_PromiseQIP_iff_qipChannelValue]
    rw [mem_QIP_iff_qipChannelValue] at hqip
    exact hqip
  exact ⟨hqip, hprom, rfl, by simp [firstBitLang], by simp [firstBitLang]⟩

/-! ### `1`-exchange interactive verifier, `Fin 3` prover, and mixed CPTP channel witness -/

/-- A `1`-exchange (`2`-message) uniform verifier with `n + 1` private qubits and `1` message qubit.
Its exchange turn is empty, and its final turn applies CNOT from the message qubit `n + 1` into
decision qubit `0`. -/
def messageCopyVerifier : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := 1
  exchangeTurns _ := [[]]
  finalTurn n := [⟨false, ⟨false, 0, [n + 1]⟩⟩]
  computableInPolyTime_privateWidth := by polytime
  computableInPolyTime_messageWidth := .const 1
  computableInPolyTime_exchangeTurns := .const [[]]
  computableInPolyTime_finalTurn := by polytime
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed n gates hgates g hg := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hgates
    rcases hgates with rfl | rfl
    · cases hg
    · rw [List.mem_singleton.mp hg]
      exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)

private theorem messageCopyVerifier_step0 :
    (messageCopyVerifier.toQIPVerifier []).step ⟨0, by decide⟩ = 1 := by
  rw [messageCopyVerifier.toQIPVerifier_step_lt [] ⟨0, by decide⟩ (by decide)]
  apply Subtype.ext
  ext a b
  rw [reindexUnitary_coe]
  change (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (Fin.appendEquiv 1 1 a) (Fin.appendEquiv 1 1 b) = if a = b then 1 else 0
  simp only [Matrix.one_apply]
  exact if_congr ((Fin.appendEquiv 1 1).apply_eq_iff_eq) rfl rfl

private theorem reindexVec_appendEquiv_ket (a b : Fin 1 → Bool) :
    reindexVec (Fin.appendEquiv 1 1).symm (ket (Fin.append a b)) = ket (a, b) := by
  ext ⟨a', b'⟩
  change (ket (Fin.append a b)).ofLp (Fin.append a' b') = (ket (a, b)).ofLp (a', b')
  simp only [ket_apply]
  exact if_congr ((Fin.appendEquiv 1 1).apply_eq_iff_eq (x := (a', b')) (y := (a, b))) rfl rfl

private theorem messageCopyVerifier_step1_ket (a b : Fin 1 → Bool) :
    unitaryEquiv ((messageCopyVerifier.toQIPVerifier []).step ⟨1, by decide⟩) (ket (a, b)) =
      ket ((fun _ => a 0 ^^ b 0), b) := by
  have hstep := messageCopyVerifier.toQIPVerifier_step_last []
  have hlt : (messageCopyVerifier.exchangeTurns ([] : List Bool).length).length <
      2 * (messageCopyVerifier.exchangeTurns ([] : List Bool).length).length / 2 + 1 := by
    rw [Nat.mul_div_right _ two_pos]
    exact lt_add_one _
  change unitaryEquiv ((messageCopyVerifier.toQIPVerifier []).step
    ⟨(messageCopyVerifier.exchangeTurns [].length).length, hlt⟩) (ket (a, b)) = _
  rw [hstep, unitaryEquiv_reindexUnitary]
  have hre : (reindexVec (Fin.appendEquiv 1 1).symm).symm (ket (a, b)) = ket (Fin.append a b) :=
    (reindexVec (Fin.appendEquiv 1 1).symm).injective
      ((LinearIsometryEquiv.apply_symm_apply _ _).trans (reindexVec_appendEquiv_ket a b).symm)
  rw [show (reindexVec (Fin.appendEquiv (messageCopyVerifier.privateWidth [].length)
      (messageCopyVerifier.messageWidth [].length)).symm).symm (ket (a, b)) =
      ket (Fin.append a b) from hre]
  have hcnot : GateCode.toPlacedGate? 2 ⟨false, 0, [1]⟩ =
      some ⟨2, Gate.cnot, ⟨![⟨1, by omega⟩, ⟨0, by omega⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij)⟩⟩ := by
    simp [GateCode.toPlacedGate?]
  have hcirc : Circuit.ofPhaseCodes 2 (messageCopyVerifier.finalTurn 0) =
      [⟨2, Gate.cnot, ⟨![⟨1, by omega⟩, ⟨0, by omega⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij)⟩⟩] := by
    simp [Circuit.ofPhaseCodes, messageCopyVerifier, PhaseGateCode.toPlacedGate?, hcnot]
  have hbit1 : (List.ofFn (Fin.append a b)).getD 1 false = b 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Nat.lt_add_one, ↓reduceDIte, Option.getD_some]
    exact Fin.append_right a b 0
  have heval :
      unitaryEquiv (Circuit.ofPhaseCodes 2 (messageCopyVerifier.finalTurn 0)).matrix
          (ket (Fin.append a b)) =
        ket (Fin.append (fun _ => a 0 ^^ b 0) b) := by
    rw [← Circuit.eval, hcirc, Circuit.eval_cons, Circuit.eval_nil]
    have hket := GateCode.eval_toPlacedGate_ket hcnot (by omega) (Fin.append a b)
    have hupd : Function.update (Fin.append a b) ⟨0, by omega⟩
        (Fin.append a b ⟨0, by omega⟩ ^^
          [1].all fun c => (List.ofFn (Fin.append a b)).getD c false) =
        Fin.append (fun _ => a 0 ^^ b 0) b := by
      funext i
      fin_cases i
      · change (Fin.append a b 0 ^^ ((List.ofFn (Fin.append a b)).getD 1 false && true)) =
          Fin.append (fun _ => a 0 ^^ b 0) b 0
        rw [hbit1, Bool.and_true, show Fin.append a b 0 = a 0 from Fin.append_left a b 0]
        exact (Fin.append_left (fun _ => a 0 ^^ b 0) b 0).symm
      · change Fin.append a b 1 = Fin.append (fun _ => a 0 ^^ b 0) b 1
        rw [show Fin.append a b 1 = b 0 from Fin.append_right a b 0]
        exact (Fin.append_right (fun _ => a 0 ^^ b 0) b 0).symm
    exact hket.trans (congrArg ket hupd)
  change reindexVec (Fin.appendEquiv 1 1).symm
    (unitaryEquiv (Circuit.ofPhaseCodes 2 (messageCopyVerifier.finalTurn 0)).matrix
      (ket (Fin.append a b))) = _
  rw [heval]
  exact reindexVec_appendEquiv_ket (fun _ => a 0 ^^ b 0) b

private theorem unitaryEquiv_unitaryRight_kron {ι MReg PReg : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype MReg] [DecidableEq MReg] [Fintype PReg] [DecidableEq PReg]
    (v : ι) (m0 m1 : MReg) (p0 : PReg) (U : unitaryGroup MReg ℂ)
    (hU : unitaryEquiv U (ket m0) = ket m1) :
    unitaryEquiv (unitaryRight (ι := ι) (kronUnitary U (1 : unitaryGroup PReg ℂ)))
        (ket ((v, m0), p0)) =
      ket ((v, m1), p0) := by
  rw [unitaryRight, unitaryEquiv_reindexUnitary]
  have hsymm :
      (reindexVec (Equiv.prodAssoc ι MReg PReg).symm).symm (ket ((v, m0), p0)) =
        prodState (ket v) (prodState (ket m0) (ket p0)) := by
    apply (reindexVec (Equiv.prodAssoc ι MReg PReg).symm).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext ⟨⟨x, y⟩, z⟩
    by_cases hx : x = v <;> by_cases hy : y = m0 <;>
      by_cases hz : z = p0 <;> simp [reindexVec_apply, prodState_apply, ket_apply, hx, hy, hz]
  rw [hsymm, unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one,
    unitaryEquiv_kronUnitary_prodState, hU, unitaryEquiv_one]
  ext ⟨⟨x, y⟩, z⟩
  by_cases hx : x = v <;> by_cases hy : y = m1 <;>
    by_cases hz : z = p0 <;> simp [reindexVec_apply, prodState_apply, ket_apply, hx, hy, hz]

private theorem messageCopyVerifier_finalState_of_kron
    {PReg : Type*} [Fintype PReg] [DecidableEq PReg] (p0 : PReg) (U : Gate 1) (b : Bool)
    (hU : unitaryEquiv U (ket (fun _ : Fin 1 => false)) = ket (fun _ : Fin 1 => b)) :
    (UnitaryProver.mk (V := messageCopyVerifier.toQIPVerifier []) p0
        (ket (fun _ => false, p0)) (norm_ket _) (fun _ => kronUnitary U 1)).finalState =
      ket (((fun _ => b), (fun _ => b)), p0) := by
  let P : UnitaryProver (messageCopyVerifier.toQIPVerifier []) PReg :=
    ⟨p0, ket (fun _ => false, p0), norm_ket _, fun _ => kronUnitary U 1⟩
  have hket0 : P.initVec = ket (((fun _ => false), (fun _ => false)), p0) := by
    rw [UnitaryProver.initVec,
      ite_eq_right (by decide : (2 * (messageCopyVerifier.exchangeTurns [].length).length) % 2 ≠ 1)]
    congr 1
    simp only [UniformInteractiveVerifier.toQIPVerifier_v0,
      UniformInteractiveVerifier.toQIPVerifier_m0, P]
    rfl
  have h0 : P.stateAfter 0 (Nat.zero_le _) = ket (((fun _ => false), (fun _ => false)), p0) := by
    rw [UnitaryProver.stateAfter.eq_1, hket0,
      show (messageCopyVerifier.toQIPVerifier []).step ⟨0, _⟩ = 1 from messageCopyVerifier_step0,
      unitaryLeft_one, unitaryEquiv_one]
  have hr : 1 ≤ 2 * (messageCopyVerifier.exchangeTurns ([] : List Bool).length).length / 2 :=
    le_rfl
  change P.stateAfter 1 hr = ket (((fun _ => b), (fun _ => b)), p0)
  rw [UnitaryProver.stateAfter.eq_2, h0]
  let VReg := Fin (messageCopyVerifier.privateWidth ([] : List Bool).length) → Bool
  let MReg := Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool
  let Um : unitaryGroup MReg ℂ := U
  have hright := unitaryEquiv_unitaryRight_kron (ι := VReg) (MReg := MReg)
    (fun _ => false) (fun _ => false) (fun _ => b) p0 Um hU
  change unitaryEquiv (unitaryLeft ((messageCopyVerifier.toQIPVerifier []).step ⟨1, _⟩))
    (unitaryEquiv (unitaryRight (ι := VReg) (kronUnitary Um (1 : unitaryGroup PReg ℂ)))
      (ket (((fun _ => false), (fun _ => false)), p0))) = _
  rw [hright, ← prodState_ket, unitaryLeft, unitaryEquiv_kronUnitary_prodState,
    show unitaryEquiv ((messageCopyVerifier.toQIPVerifier []).step ⟨1, _⟩)
        (ket (ι := VReg × MReg) ((fun _ => false), (fun _ => b))) =
        ket (ι := VReg × MReg) ((fun _ => b), (fun _ => b)) by
      have hs := messageCopyVerifier_step1_ket (fun _ => false) (fun _ => b)
      simp only [Bool.false_xor] at hs
      exact hs,
    unitaryEquiv_one, prodState_ket]

private theorem acceptProbVec_ket_bit {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (a b : Fin 1 → Bool) (p : PReg) :
    acceptProbVec (accepting 1) (ket ((a, b), p)) = if a 0 then 1 else 0 := by
  unfold acceptProbVec measureProb
  by_cases ha : a 0 = true
  · rw [ite_eq_left ha, Finset.sum_eq_single_of_mem ((a, b), p)
        (by simp [mem_accepting (by decide : 0 < 1), ha]) fun x _ hx => by simp [ket_apply, hx]]
    simp
  · rw [ite_eq_right ha]
    exact Finset.sum_eq_zero fun x hx => by
      simp only [mem_filter, mem_univ, true_and, mem_accepting (by decide : 0 < 1)] at hx
      have hne : x ≠ ((a, b), p) := fun h => ha (by rwa [h] at hx)
      simp [ket_apply, hne]

private theorem unitaryEquiv_not_ket_false :
    unitaryEquiv Gate.not (ket (fun _ : Fin 1 => false)) = ket (fun _ : Fin 1 => true) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Gate.not, Gate.ofInvolutive,
    Gate.ofPerm_apply, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
    ↓reduceIte]
  rfl

private theorem messageCopyVerifier_acceptProb_of_gate (U : Gate 1) (b : Bool)
    (hU : unitaryEquiv U (ket (fun _ : Fin 1 => false)) = ket (fun _ : Fin 1 => b)) :
    messageCopyVerifier.acceptProb [] (p := 0) (fun _ => U) = if b then 1 else 0 := by
  let s : messageCopyVerifier.Strategy ([] : List Bool).length 0 := fun _ => U
  let K : unitaryGroup
      ((Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool) × (Fin 0 → Bool))
      ℂ :=
    kronUnitary U (1 : unitaryGroup (Fin 0 → Bool) ℂ)
  rw [← messageCopyVerifier.acceptProb_toUnitaryProver [] s]
  have hturn : (messageCopyVerifier.toUnitaryProver [] s).turn = fun _ => K := by
    funext t
    apply Subtype.ext
    ext ⟨m₁, q₁⟩ ⟨m₂, q₂⟩
    have hq : q₁ = q₂ := Subsingleton.elim q₁ q₂
    have happ (m : Fin 1 → Bool) (q : Fin 0 → Bool) : Fin.append m q = m :=
      funext fun i => Fin.append_left m q i
    rw [UniformInteractiveVerifier.toUnitaryProver_turn messageCopyVerifier [] s t]
    change (reindexUnitary (Fin.appendEquiv 1 0).symm U :
        Matrix ((Fin 1 → Bool) × (Fin 0 → Bool)) ((Fin 1 → Bool) × (Fin 0 → Bool)) ℂ)
        (m₁, q₁) (m₂, q₂) =
      ((kronUnitary U (1 : unitaryGroup (Fin 0 → Bool) ℂ) :
          unitaryGroup ((Fin 1 → Bool) × (Fin 0 → Bool)) ℂ) :
        Matrix ((Fin 1 → Bool) × (Fin 0 → Bool)) ((Fin 1 → Bool) × (Fin 0 → Bool)) ℂ)
        (m₁, q₁) (m₂, q₂)
    simp [hq, reindexUnitary_coe, kronUnitary_coe, kroneckerMap_apply, Fin.appendEquiv, happ]
  let Q : UnitaryProver (messageCopyVerifier.toQIPVerifier []) (Fin 0 → Bool) :=
    ⟨fun _ => false, ket (fun _ => false, fun _ => false), norm_ket _, fun _ => K⟩
  have hmod : (2 * (messageCopyVerifier.exchangeTurns ([] : List Bool).length).length) % 2 ≠ 1 := by
    decide
  have hinit : (messageCopyVerifier.toUnitaryProver [] s).initVec = Q.initVec := by
    rw [UnitaryProver.initVec, UnitaryProver.initVec, ite_eq_right hmod, ite_eq_right hmod,
      UniformInteractiveVerifier.toUnitaryProver_p0]
  have hQ0 : (messageCopyVerifier.toUnitaryProver [] s).stateAfter 0 (by decide) =
      Q.stateAfter 0 (by decide) := by
    rw [UnitaryProver.stateAfter.eq_1, UnitaryProver.stateAfter.eq_1, hinit]
  have hQ : (messageCopyVerifier.toUnitaryProver [] s).finalState = Q.finalState := by
    change (messageCopyVerifier.toUnitaryProver [] s).stateAfter 1 (by decide) =
      Q.stateAfter 1 (by decide)
    rw [UnitaryProver.stateAfter.eq_2, UnitaryProver.stateAfter.eq_2, hQ0, hturn]
  unfold UnitaryProver.acceptProb
  rw [hQ, show Q.finalState = ket (((fun _ => b), (fun _ => b)), (fun _ : Fin 0 => false)) from
      messageCopyVerifier_finalState_of_kron (fun _ : Fin 0 => false) U b hU,
    UniformInteractiveVerifier.toQIPVerifier_acc]
  exact acceptProbVec_ket_bit (fun _ => b) (fun _ => b) (fun _ : Fin 0 => false)

/-- Passive (`0`) vs active (`1`) prover strategies on `messageCopyVerifier`, confirming exact
optimal unitary and channel values `1`. -/
theorem messageCopyVerifier_passive_and_active :
    messageCopyVerifier.acceptProb [] (p := 0) (fun _ => (1 : Gate 1)) = 0 ∧
    messageCopyVerifier.acceptProb [] (p := 0) (fun _ => Gate.not) = 1 ∧
    qipUnitaryValue (messageCopyVerifier.toQIPVerifier []) = 1 ∧
    qipChannelValue (messageCopyVerifier.toQIPVerifier []) = 1 := by
  have hpass : messageCopyVerifier.acceptProb [] (p := 0) (fun _ => (1 : Gate 1)) = 0 := by
    simpa using messageCopyVerifier_acceptProb_of_gate 1 false (unitaryEquiv_one _)
  have hact : messageCopyVerifier.acceptProb [] (p := 0) (fun _ => Gate.not) = 1 := by
    simpa using messageCopyVerifier_acceptProb_of_gate Gate.not true unitaryEquiv_not_ket_false
  have hval : qipUnitaryValue (messageCopyVerifier.toQIPVerifier []) = 1 :=
    le_antisymm (qipUnitaryValue_le_one _)
      (hact ▸ messageCopyVerifier.acceptProb_le_qipUnitaryValue_toQIPVerifier [] (p := 0)
        (fun _ => Gate.not))
  exact ⟨hpass, hact, hval, (qipValue_channel_eq_unitary _).trans hval⟩

/-- A non-power-of-two `PReg = Fin 3` unitary prover with nonzero `p0 = 1` achieves exact
acceptance probability `1` and is simulated onto a `2`-qubit strategy (`3 ≤ 2 ^ 2`). -/
theorem messageCopyVerifier_fin3_simulation :
    ∃ strategy : messageCopyVerifier.Strategy 0 2,
      messageCopyVerifier.acceptProb [] strategy = 1 := by
  let P3 : UnitaryProver (messageCopyVerifier.toQIPVerifier []) (Fin 3) :=
    ⟨1, ket (fun _ => false, (1 : Fin 3)), norm_ket _, fun _ => kronUnitary Gate.not 1⟩
  have hP3 : P3.acceptProb = 1 := by
    unfold UnitaryProver.acceptProb
    rw [show P3.finalState = ket (((fun _ => true), (fun _ => true)), (1 : Fin 3)) from
        messageCopyVerifier_finalState_of_kron (1 : Fin 3) Gate.not true unitaryEquiv_not_ket_false,
      UniformInteractiveVerifier.toQIPVerifier_acc]
    exact (acceptProbVec_ket_bit (fun _ => true) (fun _ => true) (1 : Fin 3)).trans (by simp)
  obtain ⟨strategy, hs⟩ := messageCopyVerifier.exists_strategy_of_unitaryProver [] P3
    (p := 2) (by decide)
  exact ⟨strategy, hs.trans hP3⟩

/-- Half-identity, half-bit-flip 2-Kraus CPTP channel on the `messageCopyVerifier` message
register paired with `Unit`. -/
private noncomputable def halfFlipChannel :
    CPTPChannel ((Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool) × Unit)
      ((Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool) × Unit) where
  krausCount := 2
  kraus j :=
    let MReg := Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let Xm : unitaryGroup MReg ℂ := Gate.not
    let U : unitaryGroup (MReg × Unit) ℂ := kronUnitary Xm 1
    if j.val = 0 then c • (1 : Matrix _ _ ℂ) else c • U.val
  isTracePreserving := by
    let MReg := Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool
    let Xm : unitaryGroup MReg ℂ := Gate.not
    let U : unitaryGroup (MReg × Unit) ℂ := kronUnitary Xm 1
    have hc2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2 : ℂ)⁻¹ := by
      have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      simpa [Complex.star_def] using congrArg (fun r : ℝ => (r : ℂ)) hr
    have hXunit : U.valᴴ * U.val = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    rw [Fin.sum_univ_two]
    change (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (MReg × Unit) _ ℂ))ᴴ *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (1 : Matrix _ _ ℂ)) +
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • U.val)ᴴ * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • U.val) = 1
    simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      hc2, Matrix.one_mul, hXunit]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem halfFlipChannel_liftRight_krausCount :
    let VReg := Fin (messageCopyVerifier.privateWidth ([] : List Bool).length) → Bool
    let MReg := Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool
    (CPTPChannel.liftRight VReg MReg Unit halfFlipChannel).krausCount = 2 := rfl

private theorem halfFlipChannel_liftRight_kraus :
    let VReg := Fin (messageCopyVerifier.privateWidth ([] : List Bool).length) → Bool
    let MReg := Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let Xm : unitaryGroup MReg ℂ := Gate.not
    (CPTPChannel.liftRight VReg MReg Unit halfFlipChannel).kraus
        (finCongr halfFlipChannel_liftRight_krausCount.symm 0) =
      c • (unitaryRight (ι := VReg)
        (kronUnitary (1 : unitaryGroup MReg ℂ) (1 : unitaryGroup Unit ℂ))).val ∧
    (CPTPChannel.liftRight VReg MReg Unit halfFlipChannel).kraus
        (finCongr halfFlipChannel_liftRight_krausCount.symm 1) =
      c • (unitaryRight (ι := VReg)
        (kronUnitary Xm (1 : unitaryGroup Unit ℂ))).val := by
  intro VReg MReg c Xm
  refine ⟨?_, ?_⟩
  · change (Matrix.kroneckerMap (· * ·) (1 : Matrix VReg VReg ℂ)
        (c • (1 : Matrix (MReg × Unit) (MReg × Unit) ℂ))).submatrix
        (Equiv.prodAssoc VReg MReg Unit) (Equiv.prodAssoc VReg MReg Unit) = _
    ext ⟨⟨v₁, m₁⟩, u₁⟩ ⟨⟨v₂, m₂⟩, u₂⟩
    rcases u₁ with ⟨⟩
    rcases u₂ with ⟨⟩
    simp [c, unitaryRight, reindexUnitary_coe, kronUnitary_coe, kroneckerMap_apply,
      Matrix.one_apply]
    by_cases hv : v₁ = v₂ <;> by_cases hm : m₁ = m₂ <;> simp [hv, hm]
  · change (Matrix.kroneckerMap (· * ·) (1 : Matrix VReg VReg ℂ)
        (c • (kronUnitary Xm (1 : unitaryGroup Unit ℂ)).val)).submatrix
        (Equiv.prodAssoc VReg MReg Unit) (Equiv.prodAssoc VReg MReg Unit) = _
    ext ⟨⟨v₁, m₁⟩, u₁⟩ ⟨⟨v₂, m₂⟩, u₂⟩
    rcases u₁ with ⟨⟩
    rcases u₂ with ⟨⟩
    simp [c, Xm, unitaryRight, reindexUnitary_coe, kronUnitary_coe, kroneckerMap_apply,
      Matrix.one_apply]

private theorem halfFlipChannel_finalDensity :
    let C : ChannelProver (messageCopyVerifier.toQIPVerifier []) Unit :=
      ⟨(), pureState (ket (fun _ => false, ())), isDensityMatrix_pureState (norm_ket _),
        fun _ => halfFlipChannel⟩
    let P₀ : UnitaryProver (messageCopyVerifier.toQIPVerifier []) Unit :=
      ⟨(), ket (fun _ => false, ()), norm_ket _, fun _ => kronUnitary 1 1⟩
    let P₁ : UnitaryProver (messageCopyVerifier.toQIPVerifier []) Unit :=
      ⟨(), ket (fun _ => false, ()), norm_ket _, fun _ => kronUnitary Gate.not 1⟩
    C.finalDensity = (2 : ℂ)⁻¹ • pureState P₀.finalState + (2 : ℂ)⁻¹ • pureState P₁.finalState := by
  intro C P₀ P₁
  let VReg := Fin (messageCopyVerifier.privateWidth ([] : List Bool).length) → Bool
  let MReg := Fin (messageCopyVerifier.messageWidth ([] : List Bool).length) → Bool
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc2 : c * star c = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simpa [c, Complex.star_def] using congrArg (fun r : ℝ => (r : ℂ)) hr
  have hmod : (2 * (messageCopyVerifier.exchangeTurns ([] : List Bool).length).length) % 2 ≠ 1 := by
    decide
  have hinit_tup : ((messageCopyVerifier.toQIPVerifier []).v0,
      (messageCopyVerifier.toQIPVerifier []).m0) = ((fun _ => false), (fun _ => false)) := by
    simp only [UniformInteractiveVerifier.toQIPVerifier_v0,
      UniformInteractiveVerifier.toQIPVerifier_m0]
    rfl
  have h0 : C.densityAfter 0 (Nat.zero_le _) =
      pureState (ket (ι := (VReg × MReg) × Unit) (((fun _ => false), (fun _ => false)), ())) := by
    rw [ChannelProver.densityAfter, ChannelProver.initMatrix, ite_eq_right hmod,
      messageCopyVerifier_step0, unitaryLeft_one, OneMemClass.coe_one, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one, hinit_tup]
  have hP_0 (P : UnitaryProver (messageCopyVerifier.toQIPVerifier []) Unit) :
      P.stateAfter 0 (Nat.zero_le _) =
        ket (ι := (VReg × MReg) × Unit) (((fun _ => false), (fun _ => false)), ()) := by
    rw [UnitaryProver.stateAfter, UnitaryProver.initVec, ite_eq_right hmod,
      messageCopyVerifier_step0, unitaryLeft_one, unitaryEquiv_one, hinit_tup]
  obtain ⟨hK0, hK1⟩ := halfFlipChannel_liftRight_kraus
  have hmul (U : unitaryGroup ((VReg × MReg) × Unit) ℂ)
      (ψ : EuclideanSpace ℂ ((VReg × MReg) × Unit)) :
      (c • (U : Matrix _ _ ℂ)) * pureState ψ * (c • (U : Matrix _ _ ℂ))ᴴ =
        (2 : ℂ)⁻¹ • pureState (unitaryEquiv U ψ) := by
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_comm (star c), hc2, ← unitaryEquiv_pureState]
  have hr : 1 ≤ 2 * (messageCopyVerifier.exchangeTurns ([] : List Bool).length).length / 2 :=
    le_rfl
  change C.densityAfter 1 hr =
    (2 : ℂ)⁻¹ • pureState (P₀.stateAfter 1 hr) + (2 : ℂ)⁻¹ • pureState (P₁.stateAfter 1 hr)
  rw [ChannelProver.densityAfter.eq_2, h0]
  change ((unitaryLeft (τ := Unit) ((messageCopyVerifier.toQIPVerifier []).step ⟨1, _⟩) :
        unitaryGroup ((VReg × MReg) × Unit) ℂ) : Matrix _ _ ℂ) *
      ((CPTPChannel.liftRight VReg MReg Unit halfFlipChannel).apply
        (pureState (ket (((fun _ => false), (fun _ => false)), ())))) *
      ((unitaryLeft (τ := Unit) ((messageCopyVerifier.toQIPVerifier []).step ⟨1, _⟩) :
        unitaryGroup ((VReg × MReg) × Unit) ℂ) : Matrix _ _ ℂ)ᴴ = _
  rw [CPTPChannel.apply,
    ← Equiv.sum_comp (finCongr halfFlipChannel_liftRight_krausCount.symm), Fin.sum_univ_two,
    hK0, hK1, hmul, hmul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← unitaryEquiv_pureState, ← unitaryEquiv_pureState,
    UnitaryProver.stateAfter.eq_2, UnitaryProver.stateAfter.eq_2, hP_0 P₀, hP_0 P₁]

/-- A genuinely mixed 2-Kraus CPTP-channel prover (applying `I` or `X` each with probability `1/2`
to the message qubit) achieves exact acceptance probability `1 / 2` and is simulated on the
bounded `5`-qubit workspace `messageCopyVerifier.boundedProverQubits 0`. -/
theorem messageCopyVerifier_channelProver_simulation :
    messageCopyVerifier.boundedProverQubits 0 = 5 ∧
    ∃ strategy : messageCopyVerifier.Strategy 0 (messageCopyVerifier.boundedProverQubits 0),
      messageCopyVerifier.acceptProb [] strategy = 1 / 2 := by
  let C : ChannelProver (messageCopyVerifier.toQIPVerifier []) Unit :=
    ⟨(), pureState (ket (fun _ => false, ())), isDensityMatrix_pureState (norm_ket _),
      fun _ => halfFlipChannel⟩
  let P₀ : UnitaryProver (messageCopyVerifier.toQIPVerifier []) Unit :=
    ⟨(), ket (fun _ => false, ()), norm_ket _, fun _ => kronUnitary 1 1⟩
  let P₁ : UnitaryProver (messageCopyVerifier.toQIPVerifier []) Unit :=
    ⟨(), ket (fun _ => false, ()), norm_ket _, fun _ => kronUnitary Gate.not 1⟩
  have hP0 : P₀.finalState = ket (((fun _ => false), (fun _ => false)), ()) :=
    messageCopyVerifier_finalState_of_kron () 1 false (unitaryEquiv_one _)
  have hP1 : P₁.finalState = ket (((fun _ => true), (fun _ => true)), ()) :=
    messageCopyVerifier_finalState_of_kron () Gate.not true unitaryEquiv_not_ket_false
  have hA0 : acceptProbVec (messageCopyVerifier.toQIPVerifier []).acc P₀.finalState = 0 := by
    rw [hP0, UniformInteractiveVerifier.toQIPVerifier_acc]
    exact (acceptProbVec_ket_bit (fun _ => false) (fun _ => false) ()).trans (by simp)
  have hA1 : acceptProbVec (messageCopyVerifier.toQIPVerifier []).acc P₁.finalState = 1 := by
    rw [hP1, UniformInteractiveVerifier.toQIPVerifier_acc]
    exact (acceptProbVec_ket_bit (fun _ => true) (fun _ => true) ()).trans (by simp)
  have hC : C.acceptProb = 1 / 2 := by
    unfold ChannelProver.acceptProb acceptProbDensity
    rw [halfFlipChannel_finalDensity, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
      smul_eq_mul, show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    change 1 / 2 * acceptProbDensity _ (pureState P₀.finalState) +
      1 / 2 * acceptProbDensity _ (pureState P₁.finalState) = 1 / 2
    rw [acceptProbDensity_pureState, acceptProbDensity_pureState, hA0, hA1]
    norm_num
  obtain ⟨strategy, hs⟩ := messageCopyVerifier.exists_bounded_strategy_of_channelProver [] C
  exact ⟨by decide, strategy, hs.trans hC⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.UniformBridge
