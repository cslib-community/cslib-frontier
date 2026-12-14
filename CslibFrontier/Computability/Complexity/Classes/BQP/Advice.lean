/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.NonUniform
public import CslibFrontier.Computability.Complexity.Classes.BQP.Universal
import CslibFrontier.Computability.Complexity.Classes.BQP.Time
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Quantum and classical advice classes (`BQP/poly` and `BQP/qpoly`)

This module formalizes non-uniform classical and quantum advice complexity classes for quantum
computation, consuming `Cslib.Quantum.Universal` and `Cslib.Quantum.UniversalSim`:

* **`Cslib.Complexity.BQPWithClassicalAdvice`** (`BQP/poly` via uniform verifiers): problems
  decided by a polynomial-time uniform quantum verifier `V : UniformVerifierFamily` supplied with
  a length-dependent classical advice string `adv n : Fin (V.witnessLength n) → Bool`.
* **`Cslib.Complexity.BQPQPoly`** (`BQP/qpoly`): problems decided by a polynomial-time uniform
  quantum verifier supplied with a length-dependent unit quantum advice state
  `ψ n : Qubits (V.witnessLength n)`.
* **`Cslib.Complexity.BQPQCircuitPoly`**: non-uniform polynomial-size, polynomial-width quantum
  circuits supplied with a polynomial-qubit unit quantum advice state.
* **`Cslib.Complexity.QMAWithClassicalAdvice`**, **`Cslib.Complexity.QMAQPoly`**: quantum Merlin–
  Arthur verification with classical or quantum advice.

## Main definitions

* `Cslib.Complexity.BQPWithClassicalAdvice`, `Cslib.Complexity.BQPQPoly`,
  `Cslib.Complexity.BQPQCircuitPoly`: classical and quantum advice variants of `BQP`.
* `Cslib.Complexity.QMAWithClassicalAdvice`, `Cslib.Complexity.QMAQPoly`: classical and quantum
  advice variants of `QMA`.
* `Cslib.Quantum.UniversalQAdv.universalQuantumVerifier`,
  `Cslib.Quantum.UniversalQAdv.combinedQAdv`: universal quantum-advice verifier and its combined
  circuit-plus-advice state.

## Main results

* `Cslib.Complexity.BQPPolyOn_subset_BQPWithClassicalAdvice` and
  `Cslib.Complexity.BQPWithClassicalAdvice_encBits_eq_BQPPoly`: non-uniform polynomial-size
  quantum circuits (`BQP/poly`) simulate and are simulated by uniform quantum verifiers with
  classical advice (powered by `Universal.encodeCircuit` and `UniversalSim`).
* `Cslib.Complexity.BQPQCircuitPoly_eq_BQPQPoly`: non-uniform polynomial-size quantum circuits with
  quantum advice have the exact same computational power as uniform quantum verifiers with quantum
  advice (powered by `Universal.eval_codes_ket_apply` via `measureProb_codes_embedState_swap`).
* `Cslib.Complexity.BQP_subset_BQPWithClassicalAdvice`,
  `Cslib.Complexity.BQPWithClassicalAdvice_subset_BQPQPoly`,
  `Cslib.Complexity.BQPPolyOn_subset_BQPQPoly`,
  `Cslib.Complexity.BQPQPoly_subset_QMAQPoly`: canonical class inclusions.
* `Cslib.Complexity.compl_mem_BQPWithClassicalAdvice`,
  `Cslib.Complexity.compl_mem_BQPQPoly`: closure under complement.
* `Cslib.Complexity.mem_BQPWithClassicalAdvice_iff_forall_errorExponent`,
  `Cslib.Complexity.mem_BQPQPoly_iff_forall_errorExponent`: exponential error reduction to
  `1 - 2^{-q(n)}` and `2^{-q(n)}` via `UniformVerifierFamily.amplify` on tensor-product advice.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

/-! ### 1. Universal quantum verifier supporting both classical circuit and quantum advice -/

namespace UniversalQAdv

/-- Total witness length (`S * slotWidth W + a`) for encoded circuit plus `a`-qubit quantum
advice. -/
@[expose] def witLen (W S a : ℕ) : ℕ :=
  S * Universal.slotWidth W + a

/-- Offset of the `a`-qubit quantum advice sub-register. -/
private def qAdvOff (n W S : ℕ) : ℕ :=
  n + S * Universal.slotWidth W

/-- Start of the `W`-qubit simulation register after input, encoded circuit, quantum advice, and a
1-qubit buffer ensuring positivity. -/
private def qRegOff (n W S a : ℕ) : ℕ :=
  qAdvOff n W S + a + 1

/-- Start of the `S`-qubit Hadamard ancilla register. -/
private def qHAncOff (n W S a : ℕ) : ℕ :=
  qRegOff n W S a + W

/-- Start of the `5`-qubit scratch block. -/
private def qSc0 (n W S a : ℕ) : ℕ :=
  qHAncOff n W S a + S

/-- Total register width of the quantum-advice universal verifier. -/
private def qWidth (n W S a : ℕ) : ℕ :=
  qSc0 n W S a + 5

/-- Pairwise wire-swap array exchanging `p .. p + k - 1` with `q .. q + k - 1`. -/
private def swapPairArray (p q k : ℕ) : List GateCode :=
  (List.range k).flatMap fun j => swapWireCodes (p + j) (q + j)

private theorem isClassical_swapPairArray {N p q k : ℕ} (hpq : p + k ≤ q) (hqN : q + k ≤ N) :
    IsClassical N (swapPairArray p q k) := by
  refine IsClassical.flatMap fun j hj => ?_
  have hj' : j < k := List.mem_range.mp hj
  exact isClassical_swapWireCodes (by omega) (by omega) (by omega)

private theorem readBit_classicalRun_swapPairArray {N p q k : ℕ} (hpq : p + k ≤ q) (hqN : q + k ≤ N)
    (Y : Fin N → Bool) (r : ℕ) :
    readBit (classicalRun (swapPairArray p q k) Y) r =
      if p ≤ r ∧ r < p + k then readBit Y (q + (r - p))
      else if q ≤ r ∧ r < q + k then readBit Y (p + (r - q))
      else readBit Y r := by
  induction k generalizing r with
  | zero => simp [swapPairArray, show ¬(p ≤ r ∧ r < p) by omega, show ¬(q ≤ r ∧ r < q) by omega]
  | succ k ih =>
    rw [show swapPairArray p q (k + 1) = swapPairArray p q k ++ swapWireCodes (p + k) (q + k) by
      simp [swapPairArray, List.range_succ], classicalRun_append]
    by_cases hrp : r = p + k
    · rw [hrp, readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega),
        ih (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · by_cases hrq : r = q + k
      · rw [hrq, readBit_classicalRun_swapWireCodes_right (by omega) (by omega) (by omega),
          ih (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · rw [readBit_classicalRun_swapWireCodes_of_ne hrp hrq, ih (by omega) (by omega)]
        exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)

/-- Classical input-copy and quantum-advice-swap setup prefix before `Universal.codes`. -/
private def setupCodes (n W S a : ℕ) : List GateCode :=
  ((List.range n).map fun i => ⟨false, qRegOff n W S a + i, [i]⟩) ++
    swapPairArray (qAdvOff n W S) (qRegOff n W S a + n) a

/-- Full quantum-advice universal simulator circuit. -/
private def qSimCodes (n W S a : ℕ) : List GateCode :=
  setupCodes n W S a ++
    Universal.codes n (qRegOff n W S a) (qHAncOff n W S a) (qSc0 n W S a) W S ++
    swapCodes (qRegOff n W S a)

private theorem qLayout (n W S a : ℕ) :
    Universal.Layout (qWidth n W S a) n (qRegOff n W S a) (qHAncOff n W S a) (qSc0 n W S a)
      W S where
  wit_end := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  reg_end := by simp only [qWidth, qSc0, qHAncOff]; omega
  hAnc_end := by simp only [qWidth, qSc0]; omega
  sc_end := by simp only [qWidth]; omega
  wit_disj_reg _ _ _ _ := by simp only [qRegOff, qAdvOff]; omega
  wit_disj_hAnc _ _ _ _ := by simp only [qHAncOff, qRegOff, qAdvOff]; omega
  wit_disj_sc _ _ _ _ := by simp only [qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  reg_disj_hAnc _ _ _ _ := by simp only [qHAncOff]; omega
  reg_disj_sc _ _ _ _ := by simp only [qSc0, qHAncOff]; omega
  hAnc_disj_sc _ _ _ _ := by simp only [qSc0]; omega

private theorem isClassical_setupCodes {n W S a : ℕ} (hna : n + a ≤ W) :
    IsClassical (qWidth n W S a) (setupCodes n W S a) := by
  refine IsClassical.append.mpr ⟨isClassical_cnotCopy _ _ (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_), isClassical_swapPairArray (by simp only [qRegOff, qAdvOff]; omega) (by
        simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega)⟩
  · simp only [qWidth, qSc0, qHAncOff]; omega
  · simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  · simp only [qRegOff, qAdvOff]; omega

private theorem wellFormed_qSimCodes {n W S a : ℕ} (hna : n + a ≤ W) :
    ∀ g ∈ qSimCodes n W S a, g.WellFormed (qWidth n W S a) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_setupCodes hna g hg).2
    · exact Universal.wellFormed_codes (qLayout n W S a) g hg
  · exact (isClassical_swapCodes (by simp [qRegOff, qAdvOff])
      (by simp [qWidth, qSc0, qHAncOff]; omega) g hg).2

private theorem classicalRun_setupCodes_glue {n W S a : ℕ} (hna : n + a ≤ W)
    {x bits : List Bool} (hx : x.length = n) (hbits : bits.length ≤ S * Universal.slotWidth W)
    (z : Fin a → Bool) :
    let N := qWidth n W S a
    let X0 := inputState N (x ++ bits)
    let hqAdv : qAdvOff n W S + a ≤ N := by
      simp only [N, qWidth, qSc0, qHAncOff, qRegOff]; omega
    let hregN : qRegOff n W S a + n + a ≤ N := by
      simp only [N, qWidth, qSc0, qHAncOff]; omega
    classicalRun (setupCodes n W S a) (glue (blockEmb (qAdvOff n W S) hqAdv) z X0) =
      glue (blockEmb (qRegOff n W S a + n) hregN) z
        (glue (blockEmb (qRegOff n W S a) (qLayout n W S a).reg_end) (inputState W x) X0) := by
  intro N X0 hqAdv hregN
  set Xz := glue (blockEmb (qAdvOff n W S) hqAdv) z X0
  have hbounds : n ≤ qAdvOff n W S ∧ (x ++ bits).length ≤ qAdvOff n W S ∧
      qAdvOff n W S + a < qRegOff n W S a := by
    simp only [List.length_append, hx, qAdvOff, qRegOff]
    omega
  have hXz_off {r : ℕ} (hr : r < qAdvOff n W S ∨ qAdvOff n W S + a ≤ r) :
      readBit Xz r = readBit X0 r := readBit_glue_of_forall_ne _ z X0 fun j hj => by
    rw [blockEmb_apply_val] at hj
    omega
  have hcopy := readBit_classicalRun_cnotCopy (m := N) (k := n) (fun i => qRegOff n W S a + i)
    (fun i => i) (fun i hi => by omega) (fun i _ j _ h => by omega)
    (fun i _ j hj h => by omega) Xz
  refine funext fun p => ?_
  rw [← readBit_fin (classicalRun _ Xz), setupCodes, classicalRun_append,
    readBit_classicalRun_swapPairArray (by omega) (by omega), glue_blockEmb_apply,
    glue_blockEmb_apply]
  by_cases hp1 : qAdvOff n W S ≤ p.val ∧ p.val < qAdvOff n W S + a
  · rw [ite_eq_left hp1, dite_eq_right (by omega), dite_eq_right (by omega),
      hcopy.2 _ (fun i _ h => by omega), hXz_off (by omega), readBit_inputState_of_le (by omega),
      ← readBit_fin X0, readBit_inputState_of_le (by omega)]
  · by_cases hp2 : qRegOff n W S a + n ≤ p.val ∧ p.val < qRegOff n W S a + n + a
    · rw [ite_eq_right hp1, ite_eq_left hp2, dite_eq_left hp2, hcopy.2 _ (fun i _ h => by omega),
        readBit_of_lt Xz (by omega), show Xz = glue (blockEmb (qAdvOff n W S) hqAdv) z X0 from rfl,
        glue_blockEmb_apply, dite_eq_left (by dsimp only; omega)]
      exact congrArg z (Fin.ext (Nat.add_sub_cancel_left _ _))
    · rw [ite_eq_right hp1, ite_eq_right hp2, dite_eq_right hp2]
      by_cases hp3 : qRegOff n W S a ≤ p.val ∧ p.val < qRegOff n W S a + W
      · rw [dite_eq_left hp3, ← readBit_fin (inputState W x)]
        by_cases hpn : p.val - qRegOff n W S a < n
        · have h1 := hcopy.1 (p.val - qRegOff n W S a) hpn
          rw [Nat.add_sub_of_le hp3.1] at h1
          rw [h1, hXz_off (by omega), readBit_inputState_of_le (by omega), Bool.false_xor,
            hXz_off (by omega), readBit_inputState (by omega), readBit_inputState (by omega),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · rw [hcopy.2 p.val (fun i hi h => hpn (by omega)), hXz_off (by omega),
            readBit_inputState_of_le (by omega), readBit_inputState_of_le (by dsimp only; omega)]
      · rw [dite_eq_right hp3, hcopy.2 p.val (fun i hi h => hp3 ⟨by omega, by omega⟩),
          hXz_off (by omega), readBit_fin X0]

/-- **Quantum-advice universal verifier** for polytime unary parameters `(W, S, a)` with
`n + a n ≤ W n`: its witness register holds an encoded `W n`-qubit circuit (`S n` slots) followed
by an `a n`-qubit quantum advice state. -/
def universalQuantumVerifier (W S a : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (ha_pt : ComputableInPolyTime a encUnary encUnary)
    (hna : ∀ n, n + a n ≤ W n) : UniformVerifierFamily where
  width n := qWidth n (W n) (S n) (a n)
  gates n := qSimCodes n (W n) (S n) (a n)
  computableInPolyTime_width := by
    simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff, Universal.slotWidth]
    fun_prop
  computableInPolyTime_gates := by
    have huniv : ComputableInPolyTime
        (fun n => Universal.codes n (qRegOff n (W n) (S n) (a n))
          (qHAncOff n (W n) (S n) (a n)) (qSc0 n (W n) (S n) (a n)) (W n) (S n))
        encUnary (encList encGateCode) := by
      refine Universal.computableInPolyTime_codes (by polytime) ?_ ?_ ?_ hW_pt hS_pt
      all_goals simp only [qSc0, qHAncOff, qRegOff, qAdvOff, Universal.slotWidth]
      all_goals polytime
    simp only [qSimCodes, setupCodes, swapPairArray, swapCodes, swapWireCodes, qRegOff, qAdvOff,
      Universal.slotWidth]
    polytime
  le_width n := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  width_pos n := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  wellFormed n := wellFormed_qSimCodes (hna n)
  witnessLength n := witLen (W n) (S n) (a n)
  computableInPolyTime_witnessLength := by
    simp only [witLen, Universal.slotWidth]
    fun_prop
  add_witnessLength_le n := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff, witLen]; omega

theorem universalQuantumVerifier_witnessLength (W S a : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (ha_pt : ComputableInPolyTime a encUnary encUnary)
    (hna : ∀ n, n + a n ≤ W n) (n : ℕ) :
    (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna).witnessLength n =
      witLen (W n) (S n) (a n) := by
  dsimp only [universalQuantumVerifier]

/-- Combined advice state for `universalQuantumVerifier`: encoded circuit `gs` in basis form
tensored with the `a n`-qubit advice state `φ`. -/
noncomputable def combinedQAdv (W S a : ℕ) (gs : List GateCode) (φ : Qubits a) :
    Qubits (witLen W S a) :=
  embedState (blockEmb (S * Universal.slotWidth W) le_rfl)
    (inputState (S * Universal.slotWidth W + a) (Universal.encodeCircuit W S gs)) φ

theorem norm_combinedQAdv {W S a : ℕ} (gs : List GateCode) {φ : Qubits a} (hφ : ‖φ‖ = 1) :
    ‖combinedQAdv W S a gs φ‖ = 1 :=
  (LinearIsometry.norm_map
    (embedState (blockEmb (S * Universal.slotWidth W) le_rfl)
      (inputState (S * Universal.slotWidth W + a) (Universal.encodeCircuit W S gs)))
    φ).trans hφ

private theorem embedState_combinedQAdv {n W S a : ℕ}
    (h : n + witLen W S a ≤ qWidth n W S a)
    {x : List Bool} (hx : x.length = n) (gs : List GateCode) (φ : Qubits a) :
    let N := qWidth n W S a
    let X0 := inputState N (x ++ Universal.encodeCircuit W S gs)
    let hqAdv : qAdvOff n W S + a ≤ N := by
      simp only [N, qWidth, qSc0, qHAncOff, qRegOff]; omega
    embedState (blockEmb n h) (inputState N x) (combinedQAdv W S a gs φ) =
      embedState (blockEmb (qAdvOff n W S) hqAdv) X0 φ := by
  intro N X0 hqAdv
  have hlen : (x ++ Universal.encodeCircuit W S gs).length = n + S * Universal.slotWidth W := by
    simp [Universal.length_encodeCircuit, hx]
  have h' : n + (S * Universal.slotWidth W + a) ≤ N := h
  have hL :
      embedState (blockEmb n h) (inputState N x) (combinedQAdv W S a gs φ) =
        embedState ((blockEmb (S * Universal.slotWidth W) le_rfl).trans (blockEmb n h'))
          (glue (blockEmb n h')
            (inputState (S * Universal.slotWidth W + a) (Universal.encodeCircuit W S gs))
            (inputState N x)) φ :=
    embedState_embedState _ _ _ _ φ
  rw [hL,
    show (blockEmb (S * Universal.slotWidth W) le_rfl).trans (blockEmb n h') =
        blockEmb (qAdvOff n W S) hqAdv from DFunLike.ext _ _ fun i =>
      Fin.ext ((Nat.add_assoc i.val _ _).trans (congrArg (i.val + ·) (Nat.add_comm _ _)))]
  refine congrArg (fun s => embedState _ s φ) (funext fun p => ?_)
  simp only [glue_blockEmb_apply, X0, inputState, List.getD_eq_getElem?_getD]
  split_ifs
  · rw [List.getElem?_append_right (by omega), hx]
  · by_cases hpn : p.val < n
    · rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Exact simulation of any non-uniform `W n`-qubit circuit `gs` on quantum advice `φ` by
`universalQuantumVerifier`. -/
theorem acceptProb_universalQuantumVerifier (W S a : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (ha_pt : ComputableInPolyTime a encUnary encUnary)
    (hna : ∀ n, n + a n ≤ W n) {x : List Bool} (hW_pos : 0 < W x.length)
    {gs : List GateCode} (hlen : gs.length ≤ S x.length)
    (hgs : ∀ g ∈ gs, g.WellFormed (W x.length)) (φ : Qubits (a x.length)) :
    (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna).acceptProb x
        ((universalQuantumVerifier_witnessLength W S a hW_pt hS_pt ha_pt hna x.length).symm ▸
          combinedQAdv (W x.length) (S x.length) (a x.length) gs φ) =
      measureProb (Circuit.eval (Circuit.ofCodes (W x.length) gs)
        (embedState (blockEmb x.length (hna x.length)) (inputState (W x.length) x) φ))
        (accepting (W x.length)) := by
  set N := qWidth x.length (W x.length) (S x.length) (a x.length)
  set X0 := inputState N (x ++ Universal.encodeCircuit (W x.length) (S x.length) gs)
  have hxb_le : (x ++ Universal.encodeCircuit (W x.length) (S x.length) gs).length ≤
      qHAncOff x.length (W x.length) (S x.length) (a x.length) := by
    simp only [List.length_append, Universal.length_encodeCircuit, qHAncOff, qRegOff, qAdvOff]
    omega
  have hna_wit : x.length + witLen (W x.length) (S x.length) (a x.length) ≤ N := by
    simp only [N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff, witLen]
    omega
  have hLHS : (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna).acceptProb x
        ((universalQuantumVerifier_witnessLength W S a hW_pt hS_pt ha_pt hna x.length).symm ▸
          combinedQAdv (W x.length) (S x.length) (a x.length) gs φ) =
      measureProb (Circuit.eval (Circuit.ofCodes N (qSimCodes x.length (W x.length) (S x.length)
          (a x.length)))
        (embedState (blockEmb x.length hna_wit) (inputState N x)
          (combinedQAdv (W x.length) (S x.length) (a x.length) gs φ))) (accepting N) := by
    unfold UniformVerifierFamily.acceptProb UniformVerifierFamily.witnessQubits
    refine UniversalSim.measureProb_eval_eq_of_eq (by dsimp [universalQuantumVerifier])
      (by dsimp [universalQuantumVerifier])
      (universalQuantumVerifier_witnessLength W S a hW_pt hS_pt ha_pt hna x.length) _ _
      (fun _ _ => rfl) x _ _ (by
        dsimp only [universalQuantumVerifier]
        exact HEq.rfl)
  rw [hLHS, embedState_combinedQAdv hna_wit rfl gs φ, qSimCodes, List.append_assoc,
    Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.eval_ofCodes_embedState (isClassical_setupCodes (hna x.length)) _ _ _ _
      (classicalRun_setupCodes_glue (hna x.length) rfl
        (Universal.length_encodeCircuit _ _ _).le) φ,
    show blockEmb (qRegOff x.length (W x.length) (S x.length) (a x.length) + x.length) _ =
        (blockEmb x.length (hna x.length)).trans (blockEmb _
          (qLayout x.length (W x.length) (S x.length) (a x.length)).reg_end) from
      DFunLike.ext _ _ fun i => Fin.ext
        ((congrArg (i.val + ·) (Nat.add_comm _ _)).trans (Nat.add_assoc i.val _ _).symm),
    ← embedState_embedState]
  refine UniversalSim.measureProb_codes_embedState_swap_encodeCircuit hW_pos
    (by simp [qRegOff, qAdvOff]) (qLayout x.length (W x.length) (S x.length) (a x.length))
    hlen hgs X0 (fun i hi => ?_)
    (fun j hj => readBit_inputState_of_le (hxb_le.trans (Nat.le_add_right _ _)))
    (fun k hk => readBit_inputState_of_le
      (hxb_le.trans ((Nat.le_add_right _ (S x.length)).trans (Nat.le_add_right _ _)))) _
  rw [readBit_inputState (hxb_le.trans (by
      simp only [qWidth, qSc0]
      omega)), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

end UniversalQAdv

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Quantum.GateCode Quantum.UniversalSim Quantum.UniversalQAdv Turing.MultiTapeTM

variable {α : Type}

/-! ### 4. Classical and quantum advice complexity classes -/

/-- **`BQP/poly` (uniform verifier with classical advice)**: problems decided with bounded error
`(2 / 3, 1 / 3)` by a polynomial-time uniform quantum verifier supplied with a length-dependent
classical advice string `adv n : Fin (V.witnessLength n) → Bool`. -/
@[expose] def BQPWithClassicalAdvice (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : UniformVerifierFamily) (adv : ∀ n, Fin (V.witnessLength n) → Bool),
    ∀ a,
      (a ∈ A → 2 / 3 ≤ V.acceptProb (enc a) (ket (adv (enc a).length))) ∧
      (a ∉ A → V.acceptProb (enc a) (ket (adv (enc a).length)) ≤ 1 / 3)}

/-- **`BQP/qpoly` (uniform verifier with quantum advice)**: problems decided with bounded error
`(2 / 3, 1 / 3)` by a polynomial-time uniform quantum verifier supplied with a length-dependent
unit quantum advice state `ψ n : Qubits (V.witnessLength n)`. -/
@[expose] def BQPQPoly (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : UniformVerifierFamily) (ψ : ∀ n, Qubits (V.witnessLength n)),
    (∀ n, ‖ψ n‖ = 1) ∧
    ∀ a,
      (a ∈ A → 2 / 3 ≤ V.acceptProb (enc a) (ψ (enc a).length)) ∧
      (a ∉ A → V.acceptProb (enc a) (ψ (enc a).length) ≤ 1 / 3)}

/-- **Non-uniform polynomial-size quantum circuits with quantum advice**: problems decided by a
family of polynomial-size, polynomial-width `GateCode` circuits supplied with a polynomial-qubit
unit quantum advice state `φ n : Qubits (q n)`. -/
@[expose] def BQPQCircuitPoly (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (s w q : ℕ → ℕ),
    PolynomiallyBounded s ∧ PolynomiallyBounded w ∧ PolynomiallyBounded q ∧
    ∀ n, ∃ (gs : List GateCode) (φ : Qubits (q n)) (hnqw : n + q n ≤ w n),
      0 < w n ∧ gs.length ≤ s n ∧ (∀ g ∈ gs, g.WellFormed (w n)) ∧ ‖φ‖ = 1 ∧
      ∀ a, (enc a).length = n →
        let prob := measureProb (Circuit.eval (Circuit.ofCodes (w n) gs)
          (embedState (blockEmb n hnqw) (inputState (w n) (enc a)) φ)) (accepting (w n))
        (a ∈ A → 2 / 3 ≤ prob) ∧ (a ∉ A → prob ≤ 1 / 3)}

/-- **`QMA/poly` (quantum Merlin–Arthur with classical advice)**: problems verified with
completeness `2 / 3` and soundness `1 / 3` by a polynomial-time uniform quantum verifier receiving
`a n` classical advice qubits and `m n` quantum witness qubits (`V.witnessLength n = a n + m n`). -/
@[expose] def QMAWithClassicalAdvice (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : UniformVerifierFamily) (a m : ℕ → ℕ)
      (hw : ∀ n, V.witnessLength n = a n + m n) (adv : ∀ n, Fin (a n) → Bool),
    ∀ a',
      let n := (enc a').length
      (a' ∈ A → ∃ φ : Qubits (m n), ‖φ‖ = 1 ∧
        2 / 3 ≤ V.acceptProb (enc a') ((hw n).symm ▸ tensorState (ket (adv n)) φ)) ∧
      (a' ∉ A → ∀ φ : Qubits (m n), ‖φ‖ = 1 →
        V.acceptProb (enc a') ((hw n).symm ▸ tensorState (ket (adv n)) φ) ≤ 1 / 3)}

/-- **`QMA/qpoly` (quantum Merlin–Arthur with quantum advice)**: problems verified with completeness
`2 / 3` and soundness `1 / 3` by a polynomial-time uniform quantum verifier receiving an `a n`-qubit
unit quantum advice state tensored with an `m n`-qubit unit quantum witness state. -/
@[expose] def QMAQPoly (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : UniformVerifierFamily) (a m : ℕ → ℕ)
      (hw : ∀ n, V.witnessLength n = a n + m n) (ψ : ∀ n, Qubits (a n)),
    (∀ n, ‖ψ n‖ = 1) ∧
    ∀ a',
      let n := (enc a').length
      (a' ∈ A → ∃ φ : Qubits (m n), ‖φ‖ = 1 ∧
        2 / 3 ≤ V.acceptProb (enc a') ((hw n).symm ▸ tensorState (ψ n) φ)) ∧
      (a' ∉ A → ∀ φ : Qubits (m n), ‖φ‖ = 1 →
        V.acceptProb (enc a') ((hw n).symm ▸ tensorState (ψ n) φ) ≤ 1 / 3)}

/-! ### 5. Equivalence of `BQPPoly` and `BQPWithClassicalAdvice` via `Universal` -/

/-- **`BQPPolyOn enc ⊆ BQPWithClassicalAdvice enc`**: every non-uniform `BQP/poly` circuit family
is simulated by `UniformVerifierFamily.universalSim` with classical `Universal.encodeCircuit`
advice. -/
theorem BQPPolyOn_subset_BQPWithClassicalAdvice (enc : α ↪ List Bool) :
    BQPPolyOn enc ⊆ BQPWithClassicalAdvice enc := by
  rintro A ⟨L, hL, hA⟩
  obtain ⟨c, hLc⟩ := mem_BQPPoly_iff_exists_mem_BQPSIZE.mp hL
  let S : ℕ → ℕ := fun n => c * (n + 1) ^ c
  let W : ℕ → ℕ := fun n => max n 1 + 3 * S n
  have hS_pt : ComputableInPolyTime S encUnary encUnary := by polytime [S]
  have hW_pt : ComputableInPolyTime W encUnary encUnary := by polytime [W, S]
  have hW_le : ∀ n, n ≤ W n := fun n => le_trans (le_max_left n 1) (Nat.le_add_right _ _)
  have hex (n : ℕ) := exists_compact_gateCodes_of_mem_BQPSIZE hLc n
  choose w gs hw_lo hw_hi hglen hwf hdec using hex
  let V := UniformVerifierFamily.universalSim W S hW_pt hS_pt hW_le
  refine ⟨V, fun n => UniformVerifierFamily.circuitWitness (W n) (S n) (gs n), fun a => ?_⟩
  set n := (enc a).length
  have hwf_W : ∀ g ∈ gs n, g.WellFormed (W n) := fun g hg => (hwf n g hg).mono (hw_hi n)
  have hprob : V.acceptProb (enc a)
      (ket (UniformVerifierFamily.circuitWitness (W n) (S n) (gs n))) =
      Quantum.acceptProb (w n) (gs n) (enc a) := by
    have hW_pos : 0 < W (enc a).length :=
      lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)) (Nat.le_add_right _ _)
    rw [UniformVerifierFamily.acceptProb_universalSim_encodeCircuit W S hW_pt hS_pt hW_le
      hW_pos (hglen n) hwf_W]
    have hw_pos : 0 < w n :=
      lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right n 1) (hw_lo n))
    exact acceptProb_of_width_le hw_pos (hw_hi n) (hwf n) (enc a)
  rw [hprob, hA a]
  exact hdec n (enc a) rfl

private def advicePrepCodes (n : ℕ) {w : ℕ} (adv : Fin w → Bool) : List GateCode :=
  flipCodes (((List.finRange w).filter fun j => adv j).map fun j => n + j.val)

private theorem length_advicePrepCodes_le (n : ℕ) {w : ℕ} (adv : Fin w → Bool) :
    (advicePrepCodes n adv).length ≤ w := by
  simp only [advicePrepCodes, length_flipCodes, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem isClassical_advicePrepCodes {n w W : ℕ} (hnw : n + w ≤ W) (adv : Fin w → Bool) :
    IsClassical W (advicePrepCodes n adv) := by
  refine isClassical_flipCodes fun q hq => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
  omega

private theorem classicalRun_advicePrepCodes {n w W : ℕ} (hnw : n + w ≤ W) (adv : Fin w → Bool)
    {x : List Bool} (hx : x.length = n) :
    classicalRun (advicePrepCodes n adv) (inputState W x) = inputState W (x ++ List.ofFn adv) := by
  let S := ((List.finRange w).filter fun j => adv j).map fun j => n + j.val
  have hS_nd : S.Nodup := ((List.nodup_finRange w).filter _).map fun a b h => Fin.ext (by omega)
  have hS_lt : ∀ q ∈ S, q < W := fun q hq => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    omega
  refine funext_readBit fun p => ?_
  rw [advicePrepCodes, readBit_classicalRun_flipCodes hS_nd hS_lt]
  have hlen : (x ++ List.ofFn adv).length ≤ W := by simp [hx, hnw]
  rw [readBit_inputState hlen, readBit_inputState (hx.le.trans (by omega))]
  by_cases hpn : p < n
  · have hpnot : p ∉ S := fun hp => by
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hp
      omega
    simp [hpnot, List.getD_eq_getElem?_getD, List.getElem?_append_left (hx ▸ hpn)]
  · by_cases hpw : p < n + w
    · have hj_lt : p - n < w := by omega
      have hpin : p ∈ S ↔ adv ⟨p - n, hj_lt⟩ = true := by
        simp only [S, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        refine ⟨fun ⟨j, hj, hje⟩ => ?_, fun h => ⟨⟨p - n, hj_lt⟩, h, by dsimp; omega⟩⟩
        have heq : j = ⟨p - n, hj_lt⟩ := Fin.ext (show j.val = p - n by omega)
        exact heq ▸ hj
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : x.length ≤ p),
        List.getElem?_append_right (by omega : x.length ≤ p), hx,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hj_lt),
        List.getElem_ofFn]
      simp only [Option.getD_none, Option.getD_some, Bool.false_xor, hpin]
      cases adv ⟨p - n, hj_lt⟩ <;> rfl
    · have hpnot : p ∉ S := fun hp => by
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hp
        omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hx]; omega)]
      simp [hpnot]

private theorem acceptProb_advicePrep_eq (V : UniformVerifierFamily)
    (adv : ∀ n, Fin (V.witnessLength n) → Bool) (n : ℕ) {x : List Bool} (hx : x.length = n) :
    Quantum.acceptProb (V.width n) (advicePrepCodes n (adv n) ++ V.gates n) x =
      V.acceptProb x (ket (adv x.length)) := by
  subst hx
  rw [V.acceptProb_ket x (adv x.length)]
  unfold Quantum.acceptProb
  rw [Circuit.ofCodes_append, Circuit.run, Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_advicePrepCodes (V.add_witnessLength_le _) _),
    classicalRun_advicePrepCodes (V.add_witnessLength_le _) _ rfl, Circuit.run]

/-- **`BQP/poly = BQPWithClassicalAdvice encBits`**: non-uniform polynomial-size quantum circuits
over `{H, NOT, CNOT, Toffoli}` coincide with uniform quantum verifiers receiving polynomial-length
classical advice. -/
theorem BQPWithClassicalAdvice_encBits_eq_BQPPoly :
    BQPWithClassicalAdvice encBits = BQPPoly := by
  refine Set.Subset.antisymm ?_ fun L hL =>
    BQPPolyOn_subset_BQPWithClassicalAdvice encBits (mem_BQPPolyOn_encBits_iff.mpr hL)
  rintro L ⟨V, adv, hV⟩
  obtain ⟨d, c₁, c₂, hbound⟩ := V.exists_polynomial_gate_bound
  have hwit_pb : PolynomiallyBounded V.witnessLength :=
    V.computableInPolyTime_witnessLength.polynomiallyBounded
  refine ⟨fun n => V.witnessLength n + (c₁ * n ^ d + c₂),
    hwit_pb.add (by fun_prop), fun n => ?_⟩
  refine ⟨V.width n, advicePrepCodes n (adv n) ++ V.gates n, max_le (V.le_width n) (V.width_pos n),
    ?_, fun g hg => ?_, fun x hx => ?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add (length_advicePrepCodes_le n (adv n)) (hbound n)
  · rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_advicePrepCodes (V.add_witnessLength_le n) (adv n) g hg).2
    · exact V.wellFormed n g hg
  · rw [acceptProb_advicePrep_eq V adv n hx]
    exact hV x

/-! ### 6. Equivalence of `BQPQCircuitPoly` and `BQPQPoly` via `Universal` -/

private theorem measureProb_widen_qAdv {n w₁ w₂ q₁ q₂ : ℕ} (hw₁ : 0 < w₁) (hw_le : w₁ ≤ w₂)
    (hq₁ : n + q₁ ≤ w₁) (hq_le : q₁ ≤ q₂) (hq₂ : n + q₂ ≤ w₂)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed w₁)
    {x : List Bool} (hx : x.length = n) (φ : Qubits q₁) :
    let φ' : Qubits q₂ := embedState (blockEmb 0 (by omega)) (fun _ => false) φ
    measureProb (Circuit.eval (Circuit.ofCodes w₂ gs)
      (embedState (blockEmb n hq₂) (inputState w₂ x) φ')) (accepting w₂) =
    measureProb (Circuit.eval (Circuit.ofCodes w₁ gs)
      (embedState (blockEmb n hq₁) (inputState w₁ x) φ)) (accepting w₁) := by
  intro φ'
  subst n
  have hw₂ : 0 < w₂ := lt_of_lt_of_le hw₁ hw_le
  let e0 : Fin w₁ ↪ Fin w₂ := blockEmb 0 (by omega)
  have hmap : Circuit.ofCodes w₂ gs = Circuit.mapWires e0 (Circuit.ofCodes w₁ gs) := by
    have h := Circuit.ofCodes_map_shift (by omega : 0 + w₁ ≤ w₂) hgs
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  have hemb : embedState (blockEmb x.length hq₂) (inputState w₂ x) φ' =
      embedState e0 (fun _ => false) (embedState (blockEmb x.length hq₁) (inputState w₁ x) φ) := by
    dsimp only [φ']
    rw [embedState_embedState, embedState_embedState]
    have he : (blockEmb 0 (by omega : 0 + q₁ ≤ q₂)).trans (blockEmb x.length hq₂) =
        (blockEmb x.length hq₁).trans e0 :=
      DFunLike.ext _ _ fun i => Fin.ext (by simp [e0])
    have hs₁ : glue (blockEmb x.length hq₂) (fun _ => false) (inputState w₂ x) =
        inputState w₂ x := funext fun p => by
      rw [glue_blockEmb_apply]
      split_ifs with hp
      · rw [← readBit_fin (inputState w₂ x), readBit_inputState_of_le hp.1]
      · rfl
    have hs₂ : glue e0 (inputState w₁ x) (fun _ => false) = inputState w₂ x := funext fun p => by
      rw [glue_blockEmb_apply]
      simp only [Nat.zero_le, zero_add, true_and, inputState, List.getD_eq_getElem?_getD]
      split_ifs
      · rfl
      · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    rw [he, hs₁, hs₂]
  rw [hmap, hemb, Circuit.eval_mapWires_embedState]
  exact measureProb_embedState_accepting hw₁ hw₂ e0 rfl _ _

/-- **`BQPQCircuitPoly enc = BQPQPoly enc`**: non-uniform polynomial-size, polynomial-width
quantum circuits with polynomial-qubit quantum advice have the exact same computational power as
uniform quantum verifiers with polynomial-qubit quantum advice. -/
theorem BQPQCircuitPoly_eq_BQPQPoly (enc : α ↪ List Bool) :
    BQPQCircuitPoly enc = BQPQPoly enc := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro A ⟨s, w, q, hs, hw, hq, hA⟩
    obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
    obtain ⟨cw, dw, hcw⟩ := polynomiallyBounded_iff_le.mp hw
    obtain ⟨cq, dq, hcq⟩ := polynomiallyBounded_iff_le.mp hq
    let S : ℕ → ℕ := fun n => cs * (n + 1) ^ ds
    let A' : ℕ → ℕ := fun n => cq * (n + 1) ^ dq
    let W : ℕ → ℕ := fun n => n + A' n + cw * (n + 1) ^ dw + 1
    have hS_pt : ComputableInPolyTime S encUnary encUnary := by polytime [S]
    have hA_pt : ComputableInPolyTime A' encUnary encUnary := by polytime [A']
    have hW_pt : ComputableInPolyTime W encUnary encUnary := by polytime [W, A']
    have hna : ∀ n, n + A' n ≤ W n := fun n => by dsimp [W]; omega
    let V := universalQuantumVerifier W S A' hW_pt hS_pt hA_pt hna
    choose gs φ hnqw hw_pos hgs_len hgs_wf hφ_norm hdec using hA
    let ψ (n : ℕ) : Qubits (V.witnessLength n) :=
      combinedQAdv (W n) (S n) (A' n) (gs n)
        (embedState (blockEmb 0 (by simpa [A'] using hcq n)) (fun _ => false) (φ n))
    refine ⟨V, ψ, fun n => norm_combinedQAdv (gs n)
      (by simpa only [LinearIsometry.norm_map] using hφ_norm n), fun a => ?_⟩
    set n := (enc a).length
    have hprob : V.acceptProb (enc a) (ψ n) =
        measureProb (Circuit.eval (Circuit.ofCodes (w n) (gs n))
          (embedState (blockEmb n (hnqw n)) (inputState (w n) (enc a)) (φ n)))
          (accepting (w n)) := by
      have hwW : w n ≤ W n := (hcw n).trans (by dsimp [W]; omega)
      have harg : (universalQuantumVerifier_witnessLength W S A' hW_pt hS_pt hA_pt hna n).symm ▸
          combinedQAdv (W n) (S n) (A' n) (gs n)
            (embedState (blockEmb 0 (by simpa [A'] using hcq n)) (fun _ => false) (φ n)) =
          ψ n := by
        dsimp only [ψ, V, universalQuantumVerifier]
      rw [← harg, acceptProb_universalQuantumVerifier W S A' hW_pt hS_pt hA_pt hna
        (by dsimp [W]; omega) ((hgs_len n).trans (hcs n)) (fun g hg => (hgs_wf n g hg).mono hwW)]
      exact measureProb_widen_qAdv (hw_pos n) hwW (hnqw n) (hcq n) (hna n) (hgs_wf n) rfl (φ n)
    rw [hprob]
    exact hdec n a rfl
  · rintro A ⟨V, ψ, hψ, hV⟩
    obtain ⟨d, c₁, c₂, hbound⟩ := V.exists_polynomial_gate_bound
    exact ⟨fun n => c₁ * n ^ d + c₂, V.width, V.witnessLength, by fun_prop,
      V.computableInPolyTime_width.polynomiallyBounded,
      V.computableInPolyTime_witnessLength.polynomiallyBounded, fun n =>
        ⟨V.gates n, ψ n, V.add_witnessLength_le n, V.width_pos n, hbound n, V.wellFormed n,
          hψ n, fun a ha => ha ▸ hV a⟩⟩

/-! ### 7. Canonical complexity inclusions -/

/-- **`BQP ⊆ BQP/poly`**: a uniform quantum circuit family is a verifier ignoring its zero-bit
classical advice. -/
theorem BQP_subset_BQPWithClassicalAdvice (enc : α ↪ List Bool) :
    BQP enc ⊆ BQPWithClassicalAdvice enc := by
  rintro A ⟨F, hF⟩
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, fun _ _ => false, fun a => ?_⟩
  simpa [UniformVerifierFamily.acceptProb_ofCircuitFamily] using hF a

/-- **`BQP/poly ⊆ BQP/qpoly`**: classical advice embeds as computational basis states. -/
theorem BQPWithClassicalAdvice_subset_BQPQPoly (enc : α ↪ List Bool) :
    BQPWithClassicalAdvice enc ⊆ BQPQPoly enc := by
  rintro A ⟨V, adv, hV⟩
  exact ⟨V, fun n => ket (adv n), fun n => norm_ket (adv n), hV⟩

/-- **`BQPPolyOn enc ⊆ BQPQPoly enc`**: non-uniform polynomial-size quantum circuits embed into
uniform verifiers with quantum advice (via `Universal.codes`). -/
theorem BQPPolyOn_subset_BQPQPoly (enc : α ↪ List Bool) :
    BQPPolyOn enc ⊆ BQPQPoly enc :=
  (BQPPolyOn_subset_BQPWithClassicalAdvice enc).trans (BQPWithClassicalAdvice_subset_BQPQPoly enc)

/-- **`BQP ⊆ BQP/qpoly`**: uniform `BQP` lies inside `BQP/qpoly`. -/
theorem BQP_subset_BQPQPoly (enc : α ↪ List Bool) :
    BQP enc ⊆ BQPQPoly enc :=
  (BQP_subset_BQPWithClassicalAdvice enc).trans (BQPWithClassicalAdvice_subset_BQPQPoly enc)

private theorem cast_qubits_eq {m n : ℕ} (h : m = n) (u : Qubits m) (v : Qubits n)
    (happly : ∀ z : Fin n → Bool, u.ofLp (z ∘ Fin.cast h) = v.ofLp z) : h ▸ u = v := by
  subst h
  ext z
  exact happly z

private theorem tensorState_zero_right {k : ℕ} (ψ : Qubits k) (φ : Qubits 0) :
    Nat.add_zero k ▸ tensorState ψ φ = φ.ofLp default • ψ := by
  refine cast_qubits_eq (Nat.add_zero k) _ _ fun z => ?_
  have hz : (z ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.natAdd k = default := Subsingleton.elim _ _
  simp only [tensorState_apply, hz, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm _ (φ.ofLp default)]
  exact congrArg (fun f => φ.ofLp default * ψ.ofLp f) (funext fun j => congrArg z (Fin.ext rfl))

private theorem norm_qubits_zero_default {φ : Qubits 0} (hφ : ‖φ‖ = 1) : ‖φ.ofLp default‖ = 1 := by
  have hφ_eq : φ = φ.ofLp default • ket default := by
    ext z
    have hz : z = default := Subsingleton.elim z default
    subst hz
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, ite_eq_left rfl, mul_one]
  rwa [hφ_eq, norm_smul, norm_ket, mul_one] at hφ

private theorem zeroWitness_QMA_bounds {V : UniformVerifierFamily} {x : List Bool}
    {ψ : Qubits (V.witnessLength x.length)} {P : Prop}
    (h : (P → 2 / 3 ≤ V.acceptProb x ψ) ∧ (¬P → V.acceptProb x ψ ≤ 1 / 3)) :
    (P → ∃ φ : Qubits 0, ‖φ‖ = 1 ∧
      2 / 3 ≤ V.acceptProb x (Nat.add_zero (V.witnessLength x.length) ▸ tensorState ψ φ)) ∧
    (¬P → ∀ φ : Qubits 0, ‖φ‖ = 1 →
      V.acceptProb x (Nat.add_zero (V.witnessLength x.length) ▸ tensorState ψ φ) ≤ 1 / 3) := by
  refine ⟨fun ha => ⟨ket default, norm_ket _, ?_⟩, fun ha φ hφ => ?_⟩
  · have h1 : (ket (default : Fin 0 → Bool)).ofLp default = 1 := by rw [ket_apply, ite_eq_left rfl]
    have h0 := (tensorState_zero_right ψ (ket default)).trans (by rw [h1, one_smul])
    exact (h.1 ha).trans_eq (congrArg (V.acceptProb x) h0).symm
  · have hacc := (congrArg (V.acceptProb x) (tensorState_zero_right ψ φ)).trans
      (V.acceptProb_smul x _ _)
    rw [norm_qubits_zero_default hφ, one_pow, one_mul] at hacc
    exact hacc.trans_le (h.2 ha)

/-- **`BQP/poly ⊆ QMA/poly`**: a `BQP/poly` verifier uses zero quantum witness qubits. -/
theorem BQPWithClassicalAdvice_subset_QMAWithClassicalAdvice (enc : α ↪ List Bool) :
    BQPWithClassicalAdvice enc ⊆ QMAWithClassicalAdvice enc := by
  rintro A ⟨V, adv, hV⟩
  exact ⟨V, V.witnessLength, fun _ => 0, fun n => (Nat.add_zero _).symm, adv,
    fun a => zeroWitness_QMA_bounds (hV a)⟩

/-- **`BQP/qpoly ⊆ QMA/qpoly`**: a `BQP/qpoly` verifier uses zero quantum witness qubits. -/
theorem BQPQPoly_subset_QMAQPoly (enc : α ↪ List Bool) :
    BQPQPoly enc ⊆ QMAQPoly enc := by
  rintro A ⟨V, ψ, hψ, hV⟩
  exact ⟨V, V.witnessLength, fun _ => 0, fun n => (Nat.add_zero _).symm, ψ, hψ,
    fun a => zeroWitness_QMA_bounds (hV a)⟩

/-- **`QMA ⊆ QMA/poly`**: ignoring zero-qubit classical advice embeds `QMA` into `QMA/poly`. -/
theorem QMA_subset_QMAWithClassicalAdvice (enc : α ↪ List Bool) :
    QMA enc ⊆ QMAWithClassicalAdvice enc := by
  rintro A ⟨V, hV⟩
  refine ⟨V, fun _ => 0, V.witnessLength, fun n => (Nat.zero_add _).symm, fun _ _ => false,
    fun a => ?_⟩
  have htens (n : ℕ) (φ : Qubits (V.witnessLength n)) :
      (Nat.zero_add (V.witnessLength n) ▸
        tensorState (ket (fun _ : Fin 0 => false)) φ) = φ := by
    refine cast_qubits_eq _ _ _ fun z => ?_
    have h0 : (z ∘ Fin.cast (Nat.zero_add (V.witnessLength n))) ∘
          Fin.castAdd (V.witnessLength n) =
        fun _ : Fin 0 => false := Subsingleton.elim _ _
    simp only [tensorState_apply, h0, ket_apply, ↓reduceIte, one_mul]
    exact congrArg φ.ofLp (funext fun j => congrArg z (Fin.ext (Nat.zero_add j.val)))
  simpa [htens] using hV a

/-- **`QMA/poly ⊆ QMA/qpoly`**: classical advice embeds as basis states. -/
theorem QMAWithClassicalAdvice_subset_QMAQPoly (enc : α ↪ List Bool) :
    QMAWithClassicalAdvice enc ⊆ QMAQPoly enc := by
  rintro A ⟨V, a, m, hw, adv, hV⟩
  exact ⟨V, a, m, hw, fun n => ket (adv n), fun n => norm_ket (adv n), hV⟩

/-- **`QMA ⊆ QMA/qpoly`**. -/
theorem QMA_subset_QMAQPoly (enc : α ↪ List Bool) :
    QMA enc ⊆ QMAQPoly enc :=
  (QMA_subset_QMAWithClassicalAdvice enc).trans (QMAWithClassicalAdvice_subset_QMAQPoly enc)

/-! ### 8. Closure under complement -/

/-- **`BQP/poly` is closed under complement**: appending a NOT gate on qubit `0` complements the
acceptance probability. -/
theorem compl_mem_BQPWithClassicalAdvice {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQPWithClassicalAdvice enc) : Aᶜ ∈ BQPWithClassicalAdvice enc := by
  obtain ⟨V, adv, hV⟩ := hA
  refine ⟨V.appendNot, adv, fun a => ?_⟩
  have hprob : V.appendNot.acceptProb (enc a) (ket (adv (enc a).length)) =
      1 - V.acceptProb (enc a) (ket (adv (enc a).length)) := by
    have h := V.acceptProb_appendNot (enc a) (ket (adv (enc a).length))
    rwa [norm_ket, one_pow] at h
  exact ⟨fun ha => by linarith [(hV a).2 ha],
    fun ha => by linarith [(hV a).1 (Set.notMem_compl_iff.mp ha)]⟩

@[simp] theorem compl_mem_BQPWithClassicalAdvice_iff {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ BQPWithClassicalAdvice enc ↔ A ∈ BQPWithClassicalAdvice enc :=
  ⟨fun h => by simpa using compl_mem_BQPWithClassicalAdvice h, compl_mem_BQPWithClassicalAdvice⟩

/-- **`BQP/qpoly` is closed under complement**: appending a NOT gate on qubit `0` complements the
acceptance probability while reusing the same unit quantum advice state. -/
theorem compl_mem_BQPQPoly {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQPQPoly enc) : Aᶜ ∈ BQPQPoly enc := by
  obtain ⟨V, ψ, hψ, hV⟩ := hA
  refine ⟨V.appendNot, ψ, hψ, fun a => ?_⟩
  have hprob : V.appendNot.acceptProb (enc a) (ψ (enc a).length) =
      1 - V.acceptProb (enc a) (ψ (enc a).length) := by
    have h := V.acceptProb_appendNot (enc a) (ψ (enc a).length)
    rwa [hψ _, one_pow] at h
  exact ⟨fun ha => by linarith [(hV a).2 ha],
    fun ha => by linarith [(hV a).1 (Set.notMem_compl_iff.mp ha)]⟩

@[simp] theorem compl_mem_BQPQPoly_iff {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ BQPQPoly enc ↔ A ∈ BQPQPoly enc :=
  ⟨fun h => by simpa using compl_mem_BQPQPoly h, compl_mem_BQPQPoly⟩

/-! ### 9. Exponential error reduction for `BQP/poly` and `BQP/qpoly` -/

private theorem gap_two_thirds_of_quarter {P : Prop} {p : ℝ} {n : ℕ}
    (h : (P → 1 - ((2 : ℝ) ^ (Polynomial.C 2).eval n)⁻¹ ≤ p) ∧
      (¬P → p ≤ ((2 : ℝ) ^ (Polynomial.C 2).eval n)⁻¹)) :
    (P → 2 / 3 ≤ p) ∧ (¬P → p ≤ 1 / 3) := by
  simp only [Polynomial.eval_C] at h
  norm_num at h
  exact ⟨fun hp => by linarith [h.1 hp], fun hp => by linarith [h.2 hp]⟩

/-- **Exponential error reduction for `BQP/qpoly`**: a problem lies in `BQPQPoly enc` iff for
every polynomial `q`, some polynomial-time uniform verifier with a unit quantum advice state
achieves completeness `1 - 2^{-q(n)}` and soundness `2^{-q(n)}`. -/
theorem mem_BQPQPoly_iff_forall_errorExponent {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BQPQPoly enc ↔ ∀ q : Polynomial ℕ, ∃ (V : UniformVerifierFamily)
      (ψ : ∀ n, Qubits (V.witnessLength n)), (∀ n, ‖ψ n‖ = 1) ∧ ∀ a,
        (a ∈ A → 1 - ((2 : ℝ) ^ q.eval (enc a).length)⁻¹ ≤
          V.acceptProb (enc a) (ψ (enc a).length)) ∧
        (a ∉ A → V.acceptProb (enc a) (ψ (enc a).length) ≤
          ((2 : ℝ) ^ q.eval (enc a).length)⁻¹) := by
  constructor
  · rintro ⟨V, ψ, hψ, hV⟩ q
    have hr : ComputableInPolyTime (fun n => 6 * q.eval n) encUnary encUnary := by fun_prop
    refine ⟨V.amplify _ hr,
      fun n => tensorPowerQubits (2 * (6 * q.eval n)) (V.witnessLength n) (ψ n),
      fun n => norm_tensorPowerQubits (hψ n), fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · exact le_trans (by linarith [eight_ninths_pow_le (q.eval (enc a).length)])
        (V.one_sub_le_acceptProb_amplify_tensorPowerQubits hr (hψ _) ((hV a).1 ha))
    · exact (V.acceptProb_amplify_tensorPowerQubits_le hr (hψ _) ((hV a).2 ha)).trans
        (eight_ninths_pow_le _)
  · intro h
    obtain ⟨V, ψ, hψ, hV⟩ := h (Polynomial.C 2)
    exact ⟨V, ψ, hψ, fun a => gap_two_thirds_of_quarter (hV a)⟩

/-- **Exponential error reduction for `BQP/poly`**: a problem lies in `BQPWithClassicalAdvice enc`
iff for every polynomial `q`, some polynomial-time uniform verifier with classical advice achieves
completeness `1 - 2^{-q(n)}` and soundness `2^{-q(n)}`. -/
theorem mem_BQPWithClassicalAdvice_iff_forall_errorExponent {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BQPWithClassicalAdvice enc ↔ ∀ q : Polynomial ℕ, ∃ (V : UniformVerifierFamily)
      (adv : ∀ n, Fin (V.witnessLength n) → Bool), ∀ a,
        (a ∈ A → 1 - ((2 : ℝ) ^ q.eval (enc a).length)⁻¹ ≤
          V.acceptProb (enc a) (ket (adv (enc a).length))) ∧
        (a ∉ A →
          V.acceptProb (enc a) (ket (adv (enc a).length)) ≤
            ((2 : ℝ) ^ q.eval (enc a).length)⁻¹) := by
  constructor
  · rintro ⟨V, adv, hV⟩ q
    have hr : ComputableInPolyTime (fun n => 6 * q.eval n) encUnary encUnary := by fun_prop
    refine ⟨V.amplify _ hr, fun n => BitString.blocksEquiv.symm (fun _ => adv n), fun a => ?_⟩
    have hprob : (V.amplify _ hr).acceptProb (enc a)
        (ket (BitString.blocksEquiv.symm fun _ => adv (enc a).length)) =
        (V.amplify _ hr).acceptProb (enc a)
          (tensorPowerQubits (2 * (6 * q.eval (enc a).length)) (V.witnessLength (enc a).length)
            (ket (adv (enc a).length))) :=
      congrArg ((V.amplify _ hr).acceptProb (enc a))
        (tensorPowerQubits_ket (adv (enc a).length)).symm
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · exact (le_trans (by linarith [eight_ninths_pow_le (q.eval (enc a).length)])
        (V.one_sub_le_acceptProb_amplify_tensorPowerQubits hr (norm_ket _)
          ((hV a).1 ha))).trans_eq hprob.symm
    · exact hprob.trans_le ((V.acceptProb_amplify_tensorPowerQubits_le hr (norm_ket _)
        ((hV a).2 ha)).trans (eight_ninths_pow_le _))
  · intro h
    obtain ⟨V, adv, hV⟩ := h (Polynomial.C 2)
    exact ⟨V, adv, fun a => gap_two_thirds_of_quarter (hV a)⟩

end Cslib.Complexity
