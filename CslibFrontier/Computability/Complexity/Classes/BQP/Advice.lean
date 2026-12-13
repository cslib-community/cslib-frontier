/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.NonUniform
public import CslibFrontier.Computability.Complexity.Classes.BQP.Universal
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BQP.Time
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Foundations.Data.BitString.Block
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

/-! ### 1. Tensor product of quantum registers for advice and witness -/

/-- Concatenate an `a`-qubit state `ψ` and a `b`-qubit state `φ` into an `(a + b)`-qubit product
state `ψ ⊗ φ`. -/
@[expose] noncomputable def tensorQubits {a b : ℕ} (ψ : Qubits a) (φ : Qubits b) : Qubits (a + b) :=
  WithLp.toLp 2 fun z => ψ.ofLp (z ∘ Fin.castAdd b) * φ.ofLp (z ∘ Fin.natAdd a)

@[simp] theorem tensorQubits_apply {a b : ℕ} (ψ : Qubits a) (φ : Qubits b)
    (z : Fin (a + b) → Bool) :
    (tensorQubits ψ φ).ofLp z = ψ.ofLp (z ∘ Fin.castAdd b) * φ.ofLp (z ∘ Fin.natAdd a) :=
  rfl

/-- Norm of a product state `‖ψ ⊗ φ‖ = ‖ψ‖ * ‖φ‖`. -/
theorem norm_tensorQubits {a b : ℕ} (ψ : Qubits a) (φ : Qubits b) :
    ‖tensorQubits ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorQubits ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) :=
      Fin.appendEquiv (α := Bool) a b
    have hre := (Fintype.sum_equiv e
      (fun p => ‖(tensorQubits ψ φ).ofLp (e p)‖ ^ 2)
      (fun z => ‖(tensorQubits ψ φ).ofLp z‖ ^ 2) (fun _ => rfl)).symm
    rw [hre, Fintype.sum_prod_type]
    have hterm (u : Fin a → Bool) (v : Fin b → Bool) :
        ‖(tensorQubits ψ φ).ofLp (e (u, v))‖ ^ 2 = ‖ψ.ofLp u‖ ^ 2 * ‖φ.ofLp v‖ ^ 2 := by
      have hl : (e (u, v)) ∘ Fin.castAdd b = u := funext fun i => Fin.append_left u v i
      have hr : (e (u, v)) ∘ Fin.natAdd a = v := funext fun j => Fin.append_right u v j
      rw [tensorQubits_apply, hl, hr, norm_mul, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have h0 : 0 ≤ ‖tensorQubits ψ φ‖ := norm_nonneg _
  have h1 : 0 ≤ ‖ψ‖ * ‖φ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

private theorem tensorQubits_ket {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    tensorQubits (ket u) (ket v) = ket (Fin.append u v) := by
  ext z
  rw [tensorQubits_apply, ket_apply, ket_apply, ket_apply]
  by_cases hz : z = Fin.append u v
  · subst hz
    have hl : Fin.append u v ∘ Fin.castAdd b = u := funext (Fin.append_left u v)
    have hr : Fin.append u v ∘ Fin.natAdd a = v := funext (Fin.append_right u v)
    simp [hl, hr]
  · have hneq : z ∘ Fin.castAdd b ≠ u ∨ z ∘ Fin.natAdd a ≠ v := by
      by_contra hboth
      push Not at hboth
      apply hz
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]
        exact congrFun hboth.1 i
      · rw [Fin.append_right]
        exact congrFun hboth.2 j
    rcases hneq with h1 | h2
    · simp [hz, h1]
    · simp [hz, h2]

/-! ### 2. Universal quantum verifier supporting both classical circuit and quantum advice -/

namespace UniversalQAdv

/-- Total witness length (`S * slotWidth W + a`) for encoded circuit plus `a`-qubit quantum
advice. -/
@[expose] def witLen (W S a : ℕ) : ℕ :=
  S * Universal.slotWidth W + a

/-- Offset of the `a`-qubit quantum advice sub-register. -/
@[expose] def qAdvOff (n W S : ℕ) : ℕ :=
  n + S * Universal.slotWidth W

/-- Start of the `W`-qubit simulation register after input, encoded circuit, quantum advice, and a
1-qubit buffer ensuring positivity. -/
@[expose] def qRegOff (n W S a : ℕ) : ℕ :=
  qAdvOff n W S + a + 1

/-- Start of the `S`-qubit Hadamard ancilla register. -/
@[expose] def qHAncOff (n W S a : ℕ) : ℕ :=
  qRegOff n W S a + W

/-- Start of the `5`-qubit scratch block. -/
@[expose] def qSc0 (n W S a : ℕ) : ℕ :=
  qHAncOff n W S a + S

/-- Total register width of the quantum-advice universal verifier. -/
@[expose] def qWidth (n W S a : ℕ) : ℕ :=
  qSc0 n W S a + 5

/-- Pairwise wire-swap array exchanging `p .. p + k - 1` with `q .. q + k - 1`. -/
@[expose] def swapPairArray (p q k : ℕ) : List GateCode :=
  (List.range k).flatMap fun j => swapWireCodes (p + j) (q + j)

private theorem isClassical_swapPairArray {N p q k : ℕ} (hpq : p + k ≤ q) (hqN : q + k ≤ N) :
    IsClassical N (swapPairArray p q k) := by
  refine IsClassical.flatMap fun j hj => ?_
  have hj' : j < k := List.mem_range.mp hj
  exact isClassical_swapWireCodes (by omega) (by omega) (by omega)

private theorem readBit_classicalRun_swapPairArray {N p q k : ℕ} (hpq : p + k ≤ q) (hqN : q + k ≤ N)
    (Y : Fin N → Bool) (r : ℕ) :
    readBit (classicalRun (swapPairArray p q k) Y) r =
      if ∃ j < k, r = p + j then readBit Y (q + (r - p))
      else if ∃ j < k, r = q + j then readBit Y (p + (r - q))
      else readBit Y r := by
  induction k generalizing r with
  | zero => simp [swapPairArray]
  | succ k ih =>
    have hstep : swapPairArray p q (k + 1) =
        swapPairArray p q k ++ swapWireCodes (p + k) (q + k) := by
      simp [swapPairArray, List.range_succ]
    rw [hstep, classicalRun_append]
    by_cases hrp : r = p + k
    · subst hrp
      rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega), ih (by omega)
        (by omega), ite_eq_right (fun ⟨j, hj, h⟩ => by omega),
        ite_eq_right (fun ⟨j, hj, h⟩ => by omega),
        ite_eq_left ⟨k, Nat.lt_succ_self k, rfl⟩]
      simp only [Nat.add_sub_cancel_left]
    · by_cases hrq : r = q + k
      · subst hrq
        have hsw_q : readBit (classicalRun (swapWireCodes (p + k) (q + k))
            (classicalRun (swapPairArray p q k) Y)) (q + k) =
            readBit (classicalRun (swapPairArray p q k) Y) (p + k) := by
          simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
            show p + k < N by omega, show q + k < N by omega, List.all_cons, List.all_nil,
            Bool.and_true, show q + k ≠ p + k by omega]
          cases readBit (classicalRun (swapPairArray p q k) Y) (p + k) <;>
          cases readBit (classicalRun (swapPairArray p q k) Y) (q + k) <;> rfl
        rw [hsw_q, ih (by omega) (by omega), ite_eq_right (fun ⟨j, hj, h⟩ => by omega),
          ite_eq_right (fun ⟨j, hj, h⟩ => by omega),
          ite_eq_right (fun ⟨j, hj, h⟩ => by omega),
          ite_eq_left ⟨k, Nat.lt_succ_self k, rfl⟩]
        simp only [Nat.add_sub_cancel_left]
      · rw [readBit_classicalRun_swapWireCodes_of_ne hrp hrq, ih (by omega) (by omega)]
        have hp_iff : (∃ j < k + 1, r = p + j) ↔ (∃ j < k, r = p + j) :=
          ⟨fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩, fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩⟩
        have hq_iff : (∃ j < k + 1, r = q + j) ↔ (∃ j < k, r = q + j) :=
          ⟨fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩, fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩⟩
        simp only [hp_iff, hq_iff]

/-- Classical input-copy and quantum-advice-swap setup prefix before `Universal.codes`. -/
@[expose] def setupCodes (n W S a : ℕ) : List GateCode :=
  ((List.range n).map fun i => ⟨false, qRegOff n W S a + i, [i]⟩) ++
    swapPairArray (qAdvOff n W S) (qRegOff n W S a + n) a

/-- Full quantum-advice universal simulator circuit. -/
@[expose] def qSimCodes (n W S a : ℕ) : List GateCode :=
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

theorem wellFormed_qSimCodes {n W S a : ℕ} (hna : n + a ≤ W) (_hW : 0 < W) :
    ∀ g ∈ qSimCodes n W S a, g.WellFormed (qWidth n W S a) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_setupCodes hna g hg).2
    · exact Universal.wellFormed_codes (qLayout n W S a) g hg
  · exact (isClassical_swapCodes (by simp [qRegOff, qAdvOff])
      (by simp [qWidth, qSc0, qHAncOff]; omega) g hg).2

private theorem classicalRun_setupCodes_xz {n W S a : ℕ}
    {x bits : List Bool} (hx : x.length = n) (hbits : bits.length ≤ S * Universal.slotWidth W)
    (z : Fin a → Bool) :
    let N := qWidth n W S a
    let X0 := inputState N (x ++ bits)
    let hqAdv : qAdvOff n W S + a ≤ N := by simp only [N, qWidth, qSc0, qHAncOff, qRegOff]; omega
    let Xz := glue (blockEmb (qAdvOff n W S) hqAdv) z X0
    (∀ i < n, readBit Xz i = x.getD i false) ∧
    (∀ p, qRegOff n W S a ≤ p → readBit Xz p = false) ∧
    (∀ p, qAdvOff n W S ≤ p → readBit X0 p = false) := by
  intro N X0 hqAdv Xz
  have hlen_xb : (x ++ bits).length ≤ N := by
    simp only [List.length_append, hx, N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  have hX0_hi (p : ℕ) (hp : qAdvOff n W S ≤ p) : readBit X0 p = false :=
    readBit_inputState_of_le (by simp only [List.length_append, hx, qAdvOff] at hp ⊢; omega)
  refine ⟨fun i hi => ?_, fun p hp => ?_, hX0_hi⟩
  · have hilt : i < N := by simp only [N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
    rw [readBit_of_lt Xz hilt]
    dsimp only [Xz]
    rw [glue_of_not _ _ _ (fun j hj => by
      have hjlt := j.isLt
      have := congrArg Fin.val hj
      simp only [blockEmb_apply_val, qAdvOff] at this; omega),
      ← readBit_of_lt X0 hilt, readBit_inputState hlen_xb, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · by_cases hpN : p < N
    · rw [readBit_of_lt Xz hpN]
      dsimp only [Xz]
      rw [glue_of_not _ _ _ (fun j hj => by
        have hjlt := j.isLt
        have := congrArg Fin.val hj
        simp only [blockEmb_apply_val, qRegOff] at hp this; omega),
        ← readBit_of_lt X0 hpN]
      exact hX0_hi p (by simp only [qRegOff] at hp; omega)
    · exact readBit_of_le Xz (not_lt.mp hpN)

private theorem classicalRun_setupCodes_glue {n W S a : ℕ} (hna : n + a ≤ W)
    {x bits : List Bool} (hx : x.length = n) (hbits : bits.length ≤ S * Universal.slotWidth W)
    (z : Fin a → Bool) :
    let N := qWidth n W S a
    let X0 := inputState N (x ++ bits)
    let hqAdv : qAdvOff n W S + a ≤ N := by simp only [N, qWidth, qSc0, qHAncOff, qRegOff]; omega
    classicalRun (setupCodes n W S a) (glue (blockEmb (qAdvOff n W S) hqAdv) z X0) =
      glue (blockEmb (qRegOff n W S a) (qLayout n W S a).reg_end)
        (glue (blockEmb n hna) z (inputState W x)) X0 := by
  intro N X0 hqAdv
  set Xz := glue (blockEmb (qAdvOff n W S) hqAdv) z X0
  obtain ⟨hXz_lo, hXz_hi, hX0_hi⟩ := classicalRun_setupCodes_xz hx hbits z
  have hcopy := readBit_classicalRun_cnotCopy (m := N) (k := n)
    (fun i => qRegOff n W S a + i) (fun i => i)
    (fun i hi => by simp only [N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega)
    (fun i _ j _ h => by omega) (fun i _ j hj h => by simp only [qRegOff, qAdvOff] at h; omega) Xz
  refine funext_readBit fun p => ?_
  rw [setupCodes, classicalRun_append, readBit_classicalRun_swapPairArray
    (by simp only [qRegOff]; omega)
    (by simp only [N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega)]
  by_cases hpN : p < N
  · rw [readBit_of_lt (glue _ _ X0) hpN, glue_blockEmb_apply]
    by_cases hp_qAdv : ∃ j < a, p = qAdvOff n W S + j
    · obtain ⟨j, hj, rfl⟩ := hp_qAdv
      rw [ite_eq_left ⟨j, hj, rfl⟩, dite_eq_right (by simp only [qRegOff, qAdvOff]; omega)]
      have h1 := hcopy.2 (qRegOff n W S a + n + j) (fun i _ h => by omega)
      rw [Nat.add_sub_cancel_left, h1, hXz_hi _ (by omega), ← readBit_of_lt X0 hpN,
        hX0_hi _ (by omega)]
    · by_cases hp_qReg_n : ∃ j < a, p = qRegOff n W S a + n + j
      · obtain ⟨j, hj, rfl⟩ := hp_qReg_n
        rw [ite_eq_right hp_qAdv, ite_eq_left ⟨j, hj, rfl⟩,
          dite_eq_left (by simp only [qRegOff]; omega), glue_blockEmb_apply]
        dsimp only
        rw [dite_eq_left (by omega)]
        have h1 := hcopy.2 (qAdvOff n W S + j) (fun i _ h => by simp only [qRegOff] at h; omega)
        have hsub : qRegOff n W S a + n + j - (qRegOff n W S a + n) = j := by omega
        have hilt : qAdvOff n W S + j < N := by
          simp only [N, qWidth, qSc0, qHAncOff, qRegOff]; omega
        rw [hsub, h1, readBit_of_lt Xz hilt,
          show (⟨qAdvOff n W S + j, hilt⟩ : Fin N) =
            blockEmb (qAdvOff n W S) hqAdv ⟨j, hj⟩ from Fin.ext (by simp [Nat.add_comm])]
        dsimp only [Xz]; rw [glue_apply_emb]
        exact congrArg z (Fin.ext (by simp only [qRegOff]; omega))
      · rw [ite_eq_right hp_qAdv, ite_eq_right hp_qReg_n]
        by_cases hp_reg : qRegOff n W S a ≤ p ∧ p < qRegOff n W S a + W
        · rw [dite_eq_left hp_reg, glue_blockEmb_apply]
          dsimp only
          by_cases hpn : p - qRegOff n W S a < n
          · have h1 := hcopy.1 (p - qRegOff n W S a) hpn
            rw [show qRegOff n W S a + (p - qRegOff n W S a) = p by omega] at h1
            rw [h1, hXz_hi p hp_reg.1, Bool.false_xor, hXz_lo _ hpn, dite_eq_right (by omega),
              ← readBit_fin (inputState W x), readBit_inputState (by omega)]
          · rw [hcopy.2 p (fun i hi h => hpn (by omega)), hXz_hi p hp_reg.1,
              dite_eq_right (fun h => hp_qReg_n ⟨p - qRegOff n W S a - n, by omega, by omega⟩),
              ← readBit_fin (inputState W x), readBit_inputState_of_le (by dsimp only; omega)]
        · rw [dite_eq_right hp_reg, hcopy.2 p (fun i hi h => hp_reg ⟨by omega, by omega⟩),
            readBit_of_lt Xz hpN]
          dsimp only [Xz]
          rw [glue_of_not _ _ _ (fun j hj => hp_qAdv ⟨j.val, j.isLt, by
            have := (congrArg Fin.val hj).symm
            simp only [blockEmb_apply_val] at this; omega⟩), ← readBit_of_lt X0 hpN]
  · rw [ite_eq_right (fun ⟨j, hj, h⟩ => by
        simp only [N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff] at hpN h; omega),
      ite_eq_right (fun ⟨j, hj, h⟩ => by
        simp only [N, qWidth, qSc0, qHAncOff, qRegOff, qAdvOff] at hpN h; omega),
      readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]

/-- **Quantum-advice universal verifier** for polytime unary parameters `(W, S, a)` with
`n + a n ≤ W n`: its witness register holds an encoded `W n`-qubit circuit (`S n` slots) followed
by an `a n`-qubit quantum advice state. -/
@[expose] def universalQuantumVerifier (W S a : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (ha_pt : ComputableInPolyTime a encUnary encUnary)
    (hna : ∀ n, n + a n ≤ W n) (hW_pos : ∀ n, 0 < W n) : UniformVerifierFamily where
  width n := qWidth n (W n) (S n) (a n)
  gates n := qSimCodes n (W n) (S n) (a n)
  computableInPolyTime_width := by
    simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff, Universal.slotWidth]
    fun_prop
  computableInPolyTime_gates := by
    have hcopy : ComputableInPolyTime
        (fun n => (List.range n).map fun i =>
          (⟨false, qRegOff n (W n) (S n) (a n) + i, [i]⟩ : GateCode))
        encUnary (encList encGateCode) := by
      simp only [qRegOff, qAdvOff, Universal.slotWidth]
      fun_prop
    have hsw : ComputableInPolyTime
        (fun n => swapPairArray (qAdvOff n (W n) (S n)) (qRegOff n (W n) (S n) (a n) + n) (a n))
        encUnary (encList encGateCode) := by
      simp only [swapPairArray, swapWireCodes, qRegOff, qAdvOff, Universal.slotWidth]
      fun_prop
    have huniv : ComputableInPolyTime
        (fun n => Universal.codes n (qRegOff n (W n) (S n) (a n))
          (qHAncOff n (W n) (S n) (a n)) (qSc0 n (W n) (S n) (a n)) (W n) (S n))
        encUnary (encList encGateCode) := by
      refine Universal.computableInPolyTime_codes ComputableInPolyTime.id' ?_ ?_ ?_ hW_pt hS_pt
      all_goals simp only [qSc0, qHAncOff, qRegOff, qAdvOff, Universal.slotWidth]; fun_prop
    have hpost : ComputableInPolyTime (fun n => swapCodes (qRegOff n (W n) (S n) (a n)))
        encUnary (encList encGateCode) := by
      simp only [swapCodes, swapWireCodes, qRegOff, qAdvOff, Universal.slotWidth]
      fun_prop
    unfold qSimCodes setupCodes
    exact (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod hsw)).prod huniv)).prod
          hpost)
  le_width n := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  width_pos n := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff]; omega
  wellFormed n := wellFormed_qSimCodes (hna n) (hW_pos n)
  witnessLength n := witLen (W n) (S n) (a n)
  computableInPolyTime_witnessLength := by
    simp only [witLen, Universal.slotWidth]
    fun_prop
  add_witnessLength_le n := by simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff, witLen]; omega

/-- Combined advice state bound: encoded circuit plus `a`-qubit advice fits in `witLen W S a`. -/
theorem combinedQAdv_bound (W S a : ℕ) :
    S * Universal.slotWidth W + a ≤ witLen W S a := by
  dsimp only [witLen]
  omega

/-- Combined advice state for `universalQuantumVerifier`: encoded circuit `gs` in basis form
tensored with the `a n`-qubit advice state `φ`. -/
@[expose] noncomputable def combinedQAdv (W S a : ℕ) (gs : List GateCode) (φ : Qubits a) :
    Qubits (witLen W S a) :=
  embedState (blockEmb (S * Universal.slotWidth W) (combinedQAdv_bound W S a))
    (inputState (witLen W S a) (Universal.encodeCircuit W S gs)) φ

theorem norm_combinedQAdv {W S a : ℕ} (gs : List GateCode) {φ : Qubits a} (hφ : ‖φ‖ = 1) :
    ‖combinedQAdv W S a gs φ‖ = 1 := by
  rw [combinedQAdv, LinearIsometry.norm_map, hφ]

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
  have hlen_xb : (x ++ Universal.encodeCircuit W S gs).length = qAdvOff n W S := by
    simp [qAdvOff, Universal.length_encodeCircuit, hx]
  have h_lhs : combinedQAdv W S a gs φ =
      ∑ z, φ.ofLp z • ket (glue (blockEmb (S * Universal.slotWidth W) (combinedQAdv_bound W S a))
        z (inputState (witLen W S a) (Universal.encodeCircuit W S gs))) := by
    rw [combinedQAdv, embedState_eq_sum]
  rw [h_lhs, map_sum, embedState_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul]
  refine congrArg (φ.ofLp z • ·) ?_
  rw [embedState_ket]
  congr 1
  refine funext_readBit fun p => ?_
  by_cases hp : p < N
  · rw [readBit_of_lt _ hp, readBit_of_lt _ hp, glue_blockEmb_apply, glue_blockEmb_apply]
    dsimp only
    by_cases hqa : qAdvOff n W S ≤ p ∧ p < qAdvOff n W S + a
    · rw [dite_eq_left hqa, dite_eq_left (by simp only [qAdvOff, witLen] at hqa ⊢; omega),
        glue_blockEmb_apply]
      dsimp only
      rw [dite_eq_left (by simp only [qAdvOff] at hqa; omega)]
      exact congrArg z (Fin.ext (by dsimp only [qAdvOff] at *; omega))
    · rw [dite_eq_right hqa]
      by_cases hwit : n ≤ p ∧ p < n + witLen W S a
      · rw [dite_eq_left hwit, glue_blockEmb_apply]
        dsimp only
        rw [dite_eq_right (by simp only [qAdvOff] at hqa; omega),
          ← readBit_fin (inputState _ _), readBit_inputState (by
            simp only [witLen, Universal.length_encodeCircuit]; omega),
          ← readBit_of_lt X0 hp, readBit_inputState (
            hlen_xb.le.trans (by simp [N, qWidth, qSc0, qHAncOff, qRegOff]; omega)),
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hx]
      · rw [dite_eq_right hwit, ← readBit_of_lt (inputState N x) hp, ← readBit_of_lt X0 hp]
        by_cases hpn : p < n
        · rw [readBit_inputState (by omega),
            readBit_inputState (hlen_xb.le.trans (by
              simp only [N, qWidth, qSc0, qHAncOff, qRegOff]; omega)),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · rw [readBit_inputState_of_le (by omega), readBit_inputState_of_le (by
            simp only [hlen_xb, qAdvOff, witLen] at hwit ⊢; omega)]
  · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]

private theorem eval_setupCodes_qAdv {n W : ℕ} (S : ℕ) {a : ℕ} (hna : n + a ≤ W)
    {x : List Bool} (hx : x.length = n) (gs : List GateCode) (φ : Qubits a)
    (hqAdv : qAdvOff n W S + a ≤ qWidth n W S a := by
      simp only [qWidth, qSc0, qHAncOff, qRegOff]; omega) :
    let N := qWidth n W S a
    let X0 := inputState N (x ++ Universal.encodeCircuit W S gs)
    Circuit.eval (Circuit.ofCodes N (setupCodes n W S a))
        (embedState (blockEmb (qAdvOff n W S) hqAdv) X0 φ) =
      embedState (blockEmb (qRegOff n W S a) (qLayout n W S a).reg_end) X0
        (embedState (blockEmb n hna) (inputState W x) φ) := by
  intro N X0
  have h_rhs : embedState (blockEmb n hna) (inputState W x) φ =
      ∑ z, φ.ofLp z • ket (glue (blockEmb n hna) z (inputState W x)) :=
    embedState_eq_sum _ _ _
  rw [embedState_eq_sum, map_sum, h_rhs, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul, embedState_ket,
    Circuit.eval_ofCodes_ket (isClassical_setupCodes hna),
    classicalRun_setupCodes_glue hna hx (Universal.length_encodeCircuit _ _ _).le z]

/-- Exact simulation of any non-uniform `W n`-qubit circuit `gs` on quantum advice `φ` by
`universalQuantumVerifier`. -/
theorem acceptProb_universalQuantumVerifier (W S a : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (ha_pt : ComputableInPolyTime a encUnary encUnary)
    (hna : ∀ n, n + a n ≤ W n) (hW_pos : ∀ n, 0 < W n)
    {x : List Bool} {gs : List GateCode} (hlen : gs.length ≤ S x.length)
    (hgs : ∀ g ∈ gs, g.WellFormed (W x.length)) (φ : Qubits (a x.length)) :
    (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna hW_pos).acceptProb x
        (combinedQAdv (W x.length) (S x.length) (a x.length) gs φ) =
      measureProb (Circuit.eval (Circuit.ofCodes (W x.length) gs)
        (embedState (blockEmb x.length (hna x.length)) (inputState (W x.length) x) φ))
        (accepting (W x.length)) := by
  have hlen_xb :
      (x ++ Universal.encodeCircuit (W x.length) (S x.length) gs).length =
        qAdvOff x.length (W x.length) (S x.length) := by
    simp [qAdvOff, Universal.length_encodeCircuit]
  have hna_wit : x.length + witLen (W x.length) (S x.length) (a x.length) ≤
      qWidth x.length (W x.length) (S x.length) (a x.length) := by
    simp only [qWidth, qSc0, qHAncOff, qRegOff, qAdvOff, witLen]
    omega
  have hemb_eq := embedState_combinedQAdv hna_wit rfl gs φ
  have hsetup := eval_setupCodes_qAdv (S x.length) (hna x.length) rfl gs φ
  dsimp only at hemb_eq hsetup
  have hLHS :
      (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna hW_pos).acceptProb x
          (combinedQAdv (W x.length) (S x.length) (a x.length) gs φ) =
        measureProb
          (Circuit.eval
            (Circuit.ofCodes (qWidth x.length (W x.length) (S x.length) (a x.length))
              (qSimCodes x.length (W x.length) (S x.length) (a x.length)))
            (embedState (blockEmb x.length hna_wit)
              (inputState (qWidth x.length (W x.length) (S x.length) (a x.length)) x)
              (combinedQAdv (W x.length) (S x.length) (a x.length) gs φ)))
          (accepting (qWidth x.length (W x.length) (S x.length) (a x.length))) := by
    unfold UniformVerifierFamily.acceptProb
    exact UniversalSim.measureProb_eval_eq_of_eq
      (rfl : (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna hW_pos).width x.length =
        qWidth x.length (W x.length) (S x.length) (a x.length))
      (rfl : (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna hW_pos).gates x.length =
        qSimCodes x.length (W x.length) (S x.length) (a x.length))
      (rfl : (universalQuantumVerifier W S a hW_pt hS_pt ha_pt hna hW_pos).witnessLength x.length =
        witLen (W x.length) (S x.length) (a x.length))
      _ _ (fun _ _ => rfl) x _ _ HEq.rfl
  rw [hLHS, hemb_eq, qSimCodes, List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append,
    hsetup]
  refine UniversalSim.measureProb_codes_embedState_swap_encodeCircuit (hW_pos x.length)
    (by simp [qRegOff, qAdvOff]) (qLayout x.length (W x.length) (S x.length) (a x.length))
    hlen hgs (inputState (qWidth x.length (W x.length) (S x.length) (a x.length))
      (x ++ Universal.encodeCircuit (W x.length) (S x.length) gs))
    (fun i hi => ?_) (fun j hj => ?_) (fun k hk => ?_) _
  · rw [readBit_inputState (hlen_xb.le.trans (by
        simp [qWidth, qSc0, qHAncOff, qRegOff]; omega)),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  · rw [readBit_inputState_of_le (by simp [hlen_xb, qHAncOff, qRegOff, qAdvOff]; omega)]
  · rw [readBit_inputState_of_le (by simp [hlen_xb, qSc0, qHAncOff, qRegOff, qAdvOff]; omega)]

end UniversalQAdv

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Quantum.GateCode Quantum.UniversalSim Quantum.UniversalQAdv Turing.MultiTapeTM

variable {α : Type}

/-! ### 3. Polynomial-time extractors for unary computations -/

private theorem polynomiallyBounded_of_unary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨c, d, hc⟩ := hf.polyBounded_length.exists_le
  refine polynomiallyBounded_iff_le.mpr ⟨c, d, fun n => ?_⟩
  have h1 := hc n
  simp only [encUnary_apply, List.length_replicate] at h1
  omega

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
        2 / 3 ≤ V.acceptProb (enc a') ((hw n).symm ▸ tensorQubits (ket (adv n)) φ)) ∧
      (a' ∉ A → ∀ φ : Qubits (m n), ‖φ‖ = 1 →
        V.acceptProb (enc a') ((hw n).symm ▸ tensorQubits (ket (adv n)) φ) ≤ 1 / 3)}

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
        2 / 3 ≤ V.acceptProb (enc a') ((hw n).symm ▸ tensorQubits (ψ n) φ)) ∧
      (a' ∉ A → ∀ φ : Qubits (m n), ‖φ‖ = 1 →
        V.acceptProb (enc a') ((hw n).symm ▸ tensorQubits (ψ n) φ) ≤ 1 / 3)}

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
  have hS_pt : ComputableInPolyTime S encUnary encUnary := by dsimp [S]; fun_prop
  have hW_pt : ComputableInPolyTime W encUnary encUnary := by
    dsimp [W, S]
    exact (ComputableInPolyTime.unary_max.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))).unary_add' (by fun_prop)
  have hW_le : ∀ n, n ≤ W n := fun n => le_trans (le_max_left n 1) (Nat.le_add_right _ _)
  have hW_pos : ∀ n, 0 < W n := fun n =>
    lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)) (Nat.le_add_right _ _)
  have hex (n : ℕ) := exists_compact_gateCodes_of_mem_BQPSIZE hLc n
  choose w gs hw_lo hw_hi hglen hwf hdec using hex
  let V := UniformVerifierFamily.universalSim W S hW_pt hS_pt hW_le
  refine ⟨V, fun n => UniformVerifierFamily.circuitWitness (W n) (S n) (gs n), fun a => ?_⟩
  set n := (enc a).length
  have hwf_W : ∀ g ∈ gs n, g.WellFormed (W n) := fun g hg => (hwf n g hg).mono (hw_hi n)
  have hprob : V.acceptProb (enc a)
      (ket (UniformVerifierFamily.circuitWitness (W n) (S n) (gs n))) =
      Quantum.acceptProb (w n) (gs n) (enc a) := by
    rw [UniformVerifierFamily.acceptProb_universalSim_encodeCircuit W S hW_pt hS_pt hW_le hW_pos
      (hglen n) hwf_W]
    have hw_pos : 0 < w n :=
      lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right n 1) (hw_lo n))
    exact acceptProb_of_width_le hw_pos (hw_hi n) (hwf n) (enc a)
  rw [hprob, hA a]
  exact hdec n (enc a) rfl

private noncomputable def advicePrepCodes (n : ℕ) {w : ℕ} (adv : Fin w → Bool) : List GateCode :=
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
    polynomiallyBounded_of_unary V.computableInPolyTime_witnessLength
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
    have h_lhs : (embedState (blockEmb 0 (by omega)) (fun _ => false) φ : Qubits q₂) =
        ∑ u, φ.ofLp u • ket (glue (blockEmb 0 (by omega)) u (fun _ => false)) :=
      embedState_eq_sum _ _ _
    have h_rhs : embedState (blockEmb x.length hq₁) (inputState w₁ x) φ =
        ∑ u, φ.ofLp u • ket (glue (blockEmb x.length hq₁) u (inputState w₁ x)) :=
      embedState_eq_sum _ _ _
    dsimp only [φ']
    rw [h_lhs, map_sum, h_rhs, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, map_smul, embedState_ket, embedState_ket]
    refine congrArg (φ.ofLp u • ·) (congrArg ket ?_)
    refine funext_readBit fun p => ?_
    by_cases hp : p < w₂
    · rw [readBit_of_lt _ hp, readBit_of_lt _ hp, glue_blockEmb_apply, glue_blockEmb_apply]
      dsimp only
      by_cases hpn : x.length ≤ p ∧ p < x.length + q₁
      · rw [dite_eq_left (by omega), glue_blockEmb_apply]
        dsimp only
        rw [dite_eq_left (by omega), dite_eq_left (by omega), glue_blockEmb_apply]
        dsimp only
        simp only [Nat.sub_zero, dite_eq_left hpn]
      · by_cases hpw₁ : p < w₁
        · rw [dite_eq_left (by omega : 0 ≤ p ∧ p < 0 + w₁), glue_blockEmb_apply]
          dsimp only
          simp only [Nat.sub_zero, dite_eq_right hpn]
          split_ifs with h1
          · rw [glue_blockEmb_apply]
            dsimp only
            rw [dite_eq_right (by omega), ← readBit_fin (inputState w₁ x),
              readBit_inputState_of_le (by omega)]
          · by_cases hpx : p < x.length
            · rw [← readBit_fin (inputState w₂ x), ← readBit_fin (inputState w₁ x),
                readBit_inputState (by dsimp only; omega),
                readBit_inputState (by dsimp only; omega)]
            · rw [← readBit_fin (inputState w₂ x), ← readBit_fin (inputState w₁ x),
                readBit_inputState_of_le (by dsimp only; omega),
                readBit_inputState_of_le (by dsimp only; omega)]
        · rw [dite_eq_right (by omega : ¬(0 ≤ p ∧ p < 0 + w₁))]
          split_ifs with h1
          · rw [glue_blockEmb_apply]
            dsimp only
            rw [dite_eq_right (by omega)]
          · rw [← readBit_fin (inputState w₂ x), readBit_inputState_of_le (by dsimp only; omega)]
    · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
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
    have hS_pt : ComputableInPolyTime S encUnary encUnary := by dsimp [S]; fun_prop
    have hA_pt : ComputableInPolyTime A' encUnary encUnary := by dsimp [A']; fun_prop
    have hW_pt : ComputableInPolyTime W encUnary encUnary := by dsimp [W, A']; fun_prop
    have hna : ∀ n, n + A' n ≤ W n := fun n => by dsimp [W]; omega
    have hW_pos : ∀ n, 0 < W n := fun n => by dsimp [W]; omega
    let V := universalQuantumVerifier W S A' hW_pt hS_pt hA_pt hna hW_pos
    choose gs φ hnqw hw_pos hgs_len hgs_wf hφ_norm hdec using hA
    let ψ (n : ℕ) : Qubits (V.witnessLength n) :=
      combinedQAdv (W n) (S n) (A' n) (gs n)
        (embedState (blockEmb 0 (by simpa [A'] using hcq n)) (fun _ => false) (φ n))
    refine ⟨V, ψ, fun n => ?_, fun a => ?_⟩
    · refine norm_combinedQAdv (gs n) ?_
      simpa only [LinearIsometry.norm_map] using hφ_norm n
    · set n := (enc a).length
      have hprob : V.acceptProb (enc a) (ψ n) =
          measureProb (Circuit.eval (Circuit.ofCodes (w n) (gs n))
            (embedState (blockEmb n (hnqw n)) (inputState (w n) (enc a)) (φ n)))
            (accepting (w n)) := by
        have hwW : w n ≤ W n := (hcw n).trans (by dsimp [W]; omega)
        have hwf_W : ∀ g ∈ gs n, g.WellFormed (W n) := fun g hg => (hgs_wf n g hg).mono hwW
        rw [acceptProb_universalQuantumVerifier W S A' hW_pt hS_pt hA_pt hna hW_pos
          ((hgs_len n).trans (hcs n)) hwf_W]
        exact measureProb_widen_qAdv (hw_pos n) hwW (hnqw n) (hcq n) (hna n) (hgs_wf n) rfl (φ n)
      rw [hprob]
      exact hdec n a rfl
  · rintro A ⟨V, ψ, hψ, hV⟩
    obtain ⟨d, c₁, c₂, hbound⟩ := V.exists_polynomial_gate_bound
    refine ⟨fun n => c₁ * n ^ d + c₂, V.width, V.witnessLength, by fun_prop,
      polynomiallyBounded_of_unary V.computableInPolyTime_width,
      polynomiallyBounded_of_unary V.computableInPolyTime_witnessLength, fun n => ?_⟩
    exact ⟨V.gates n, ψ n, V.add_witnessLength_le n, V.width_pos n, hbound n, V.wellFormed n,
      hψ n, fun a ha => ha ▸ hV a⟩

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

/-- **`BQPPoly ⊆ BQPQPoly encBits`**: every `BQP/poly` language is in `BQP/qpoly`. -/
theorem BQPPoly_subset_BQPQPoly_encBits :
    BQPPoly ⊆ BQPQPoly encBits := fun _ hL =>
  BQPPolyOn_subset_BQPQPoly encBits (mem_BQPPolyOn_encBits_iff.mpr hL)

/-- **`BQP ⊆ BQP/qpoly`**: uniform `BQP` lies inside `BQP/qpoly`. -/
theorem BQP_subset_BQPQPoly (enc : α ↪ List Bool) :
    BQP enc ⊆ BQPQPoly enc :=
  (BQP_subset_BQPWithClassicalAdvice enc).trans (BQPWithClassicalAdvice_subset_BQPQPoly enc)

private theorem cast_qubits_eq {m n : ℕ} (h : m = n) (u : Qubits m) (v : Qubits n)
    (happly : ∀ z : Fin n → Bool, u.ofLp (z ∘ Fin.cast h) = v.ofLp z) : h ▸ u = v := by
  subst h
  ext z
  exact happly z

/-- **`BQP/poly ⊆ QMA/poly`**: a `BQP/poly` verifier uses zero quantum witness qubits. -/
theorem BQPWithClassicalAdvice_subset_QMAWithClassicalAdvice (enc : α ↪ List Bool) :
    BQPWithClassicalAdvice enc ⊆ QMAWithClassicalAdvice enc := by
  rintro A ⟨V, adv, hV⟩
  refine ⟨V, V.witnessLength, fun _ => 0, fun n => (Nat.add_zero _).symm, adv, fun a => ?_⟩
  refine ⟨fun ha => ⟨ket default, norm_ket _, ?_⟩, fun ha φ hφ => ?_⟩
  · have hket : ((Nat.add_zero (V.witnessLength (enc a).length)).symm.symm ▸
        tensorQubits (ket (adv (enc a).length)) (ket (default : Fin 0 → Bool))) =
        ket (adv (enc a).length) := by
      refine cast_qubits_eq (Nat.add_zero (V.witnessLength (enc a).length)).symm.symm _ _
        fun z => ?_
      have hz : (z ∘ Fin.cast (Nat.add_zero (V.witnessLength (enc a).length))) ∘
          Fin.natAdd (V.witnessLength (enc a).length) = default := Subsingleton.elim _ _
      have h1 : (ket (default : Fin 0 → Bool)).ofLp default = 1 := by simp [ket_apply]
      rw [tensorQubits_apply, hz, h1, mul_one]
      exact congrArg (ket (adv (enc a).length)).ofLp (funext fun j => congrArg z (Fin.ext rfl))
    rw [hket]
    exact (hV a).1 ha
  · have hφ_eq : φ = φ.ofLp default • ket default := by
      ext z
      have hz : z = default := Subsingleton.elim z default
      subst hz
      simp
    have hnorm : ‖φ.ofLp default‖ = 1 := by
      rwa [hφ_eq, norm_smul, norm_ket, mul_one] at hφ
    have htens : ((Nat.add_zero (V.witnessLength (enc a).length)).symm.symm ▸
        tensorQubits (ket (adv (enc a).length)) φ) =
        φ.ofLp default • ket (adv (enc a).length) := by
      refine cast_qubits_eq (Nat.add_zero (V.witnessLength (enc a).length)).symm.symm _ _
        fun z => ?_
      have hz : (z ∘ Fin.cast (Nat.add_zero (V.witnessLength (enc a).length))) ∘
          Fin.natAdd (V.witnessLength (enc a).length) = default := Subsingleton.elim _ _
      simp only [tensorQubits_apply, hz, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm _ (φ.ofLp default)]
      exact congrArg (fun f => φ.ofLp default * (ket (adv (enc a).length)).ofLp f)
        (funext fun j => congrArg z (Fin.ext rfl))
    rw [htens, V.acceptProb_smul, hnorm, one_pow, one_mul]
    exact (hV a).2 ha

/-- **`BQP/qpoly ⊆ QMA/qpoly`**: a `BQP/qpoly` verifier uses zero quantum witness qubits. -/
theorem BQPQPoly_subset_QMAQPoly (enc : α ↪ List Bool) :
    BQPQPoly enc ⊆ QMAQPoly enc := by
  rintro A ⟨V, ψ, hψ, hV⟩
  refine ⟨V, V.witnessLength, fun _ => 0, fun n => (Nat.add_zero _).symm, ψ, hψ, fun a => ?_⟩
  refine ⟨fun ha => ⟨ket default, norm_ket _, ?_⟩, fun ha φ hφ => ?_⟩
  · have htens : ((Nat.add_zero (V.witnessLength (enc a).length)).symm.symm ▸
        tensorQubits (ψ (enc a).length) (ket (default : Fin 0 → Bool))) =
        ψ (enc a).length := by
      refine cast_qubits_eq (Nat.add_zero (V.witnessLength (enc a).length)).symm.symm _ _
        fun z => ?_
      have hz : (z ∘ Fin.cast (Nat.add_zero (V.witnessLength (enc a).length))) ∘
          Fin.natAdd (V.witnessLength (enc a).length) = default := Subsingleton.elim _ _
      have h1 : (ket (default : Fin 0 → Bool)).ofLp default = 1 := by simp [ket_apply]
      rw [tensorQubits_apply, hz, h1, mul_one]
      exact congrArg (ψ (enc a).length).ofLp (funext fun j => congrArg z (Fin.ext rfl))
    rw [htens]
    exact (hV a).1 ha
  · have hφ_eq : φ = φ.ofLp default • ket default := by
      ext z
      have hz : z = default := Subsingleton.elim z default
      subst hz
      simp
    have hnorm : ‖φ.ofLp default‖ = 1 := by
      rwa [hφ_eq, norm_smul, norm_ket, mul_one] at hφ
    have htens : ((Nat.add_zero (V.witnessLength (enc a).length)).symm.symm ▸
        tensorQubits (ψ (enc a).length) φ) = φ.ofLp default • ψ (enc a).length := by
      refine cast_qubits_eq (Nat.add_zero (V.witnessLength (enc a).length)).symm.symm _ _
        fun z => ?_
      have hz : (z ∘ Fin.cast (Nat.add_zero (V.witnessLength (enc a).length))) ∘
          Fin.natAdd (V.witnessLength (enc a).length) = default := Subsingleton.elim _ _
      simp only [tensorQubits_apply, hz, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm _ (φ.ofLp default)]
      exact congrArg (fun f => φ.ofLp default * (ψ (enc a).length).ofLp f)
        (funext fun j => congrArg z (Fin.ext rfl))
    rw [htens, V.acceptProb_smul, hnorm, one_pow, one_mul]
    exact (hV a).2 ha

/-- **`QMA ⊆ QMA/poly`**: ignoring zero-qubit classical advice embeds `QMA` into `QMA/poly`. -/
theorem QMA_subset_QMAWithClassicalAdvice (enc : α ↪ List Bool) :
    QMA enc ⊆ QMAWithClassicalAdvice enc := by
  rintro A ⟨V, hV⟩
  refine ⟨V, fun _ => 0, V.witnessLength, fun n => (Nat.zero_add _).symm, fun _ _ => false,
    fun a => ?_⟩
  have htens (n : ℕ) (φ : Qubits (V.witnessLength n)) :
      (Nat.zero_add (V.witnessLength n) ▸
        tensorQubits (ket (fun _ : Fin 0 => false)) φ) = φ := by
    refine cast_qubits_eq _ _ _ fun z => ?_
    have h0 : (z ∘ Fin.cast (Nat.zero_add (V.witnessLength n))) ∘
          Fin.castAdd (V.witnessLength n) =
        fun _ : Fin 0 => false := Subsingleton.elim _ _
    simp only [tensorQubits_apply, h0, ket_apply, ↓reduceIte, one_mul]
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

private noncomputable def tensorAdvice (k m : ℕ) (ψ : Qubits m) : Qubits (k * m) :=
  WithLp.toLp 2 fun Z => ∏ j : Fin k, ψ.ofLp (BitString.blocksEquiv Z j)

private theorem norm_tensorAdvice {k m : ℕ} {ψ : Qubits m} (hψ : ‖ψ‖ = 1) :
    ‖tensorAdvice k m ψ‖ = 1 := by
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hsq : ‖tensorAdvice k m ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ Z, ‖(tensorAdvice k m ψ).ofLp Z‖ ^ 2
        = ∑ u : Fin k → Fin m → Bool, ∏ j, ‖ψ.ofLp (u j)‖ ^ 2 :=
          Fintype.sum_equiv BitString.blocksEquiv _ _ fun Z => by
            dsimp [tensorAdvice]; rw [Finset.prod_pow, ← norm_prod]
      _ = 1 := by rw [← Fintype.sum_pow (fun w => ‖ψ.ofLp w‖ ^ 2), hψsum, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

private theorem tensorAdvice_ket {k m : ℕ} (z : Fin m → Bool) :
    tensorAdvice k m (ket z) = ket (BitString.blocksEquiv.symm fun _ => z) := by
  ext Z
  rw [tensorAdvice, ket_apply]
  by_cases hZ : Z = BitString.blocksEquiv.symm fun _ => z
  · subst hZ
    simp only [BitString.blocksEquiv.apply_symm_apply, ket_apply, ↓reduceIte, Finset.prod_const_one]
  · have hne : ∃ j : Fin k, BitString.blocksEquiv Z j ≠ z := by
      by_contra hall
      push Not at hall
      apply hZ
      exact BitString.blocksEquiv.injective (by simpa [funext_iff] using hall)
    obtain ⟨j, hj⟩ := hne
    simp only [ket_apply, hZ, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ↓reduceIte])

private theorem acceptProb_amplify_tensorAdvice (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool}
    (ψ : Qubits (V.witnessLength x.length)) :
    (V.amplify r hr).acceptProb x (tensorAdvice (2 * r x.length) (V.witnessLength x.length) ψ) =
      ∑ u : Fin (2 * r x.length) → Fin (V.width x.length) → Bool with
        r x.length < (Finset.univ.filter fun j => u j ∈ accepting (V.width x.length)).card,
        ∏ j : Fin (2 * r x.length), ‖∑ w, V.amp x (u j) w * ψ.ofLp w‖ ^ 2 := by
  rw [@UniformVerifierFamily.acceptProb_amplify V r hr x
    (tensorAdvice (2 * r x.length) (V.witnessLength x.length) ψ)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hprod :
      tensorPowerApply (V.amp x)
        ((tensorAdvice (2 * r x.length) (V.witnessLength x.length) ψ).ofLp ∘
          BitString.blocksEquiv.symm) u =
        ∏ j, ∑ w, V.amp x (u j) w * ψ.ofLp w := by
    rw [tensorPowerApply, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (∏ j, ψ.ofLp (BitString.blocksEquiv (BitString.blocksEquiv.symm w) j)) * _ = _
    rw [Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => mul_comm _ _
  calc ‖tensorPowerApply (V.amp x)
        ((tensorAdvice (2 * r x.length) (V.witnessLength x.length) ψ).ofLp ∘
          BitString.blocksEquiv.symm) u‖ ^ 2
      = ‖∏ j, ∑ w, V.amp x (u j) w * ψ.ofLp w‖ ^ 2 := congrArg (‖·‖ ^ 2) hprod
    _ = ∏ j, ‖∑ w, V.amp x (u j) w * ψ.ofLp w‖ ^ 2 := by rw [norm_prod, Finset.prod_pow]

private theorem one_sub_le_acceptProb_amplify_tensorAdvice (V : UniformVerifierFamily)
    {r : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool}
    {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1) (hacc : 2 / 3 ≤ V.acceptProb x ψ) :
    1 - (8 / 9) ^ r x.length ≤
    (V.amplify r hr).acceptProb x
      (tensorAdvice (2 * r x.length) (V.witnessLength x.length) ψ) := by
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hq0 (v : Fin (V.width x.length) → Bool) : 0 ≤ ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2 := by
    positivity
  have hqsum := V.amp_isometry x ψ.ofLp
  rw [hψsum] at hqsum
  have hqacc := V.sum_accepting_amp x ψ.ofLp
  rw [WithLp.toLp_ofLp] at hqacc
  have hbad := sum_prod_le_of_card_filter_le (fun v => ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2) hq0
    hqsum (accepting (V.width x.length)) (by rw [hqacc]; linarith) (r x.length)
  have htotal := (Fintype.sum_pow (fun v => ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2)
    (2 * r x.length)).symm
  rw [hqsum, one_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin (2 * r x.length) → Fin (V.width x.length) → Bool =>
      r x.length < (Finset.univ.filter fun j => u j ∈ accepting (V.width x.length)).card)] at htotal
  simp only [not_lt] at htotal
  rw [acceptProb_amplify_tensorAdvice]
  linarith

private theorem acceptProb_amplify_tensorAdvice_le (V : UniformVerifierFamily)
    {r : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool}
    {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1) (hacc : V.acceptProb x ψ ≤ 1 / 3) :
    (V.amplify r hr).acceptProb x (tensorAdvice (2 * r x.length) (V.witnessLength x.length) ψ) ≤
      (8 / 9) ^ r x.length := by
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hq0 (v : Fin (V.width x.length) → Bool) : 0 ≤ ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2 := by
    positivity
  have hqsum := V.amp_isometry x ψ.ofLp
  rw [hψsum] at hqsum
  have hqacc := V.sum_accepting_amp x ψ.ofLp
  rw [WithLp.toLp_ofLp] at hqacc
  have hqcompl : 2 ≤
      3 * ∑ v ∈ (accepting (V.width x.length))ᶜ, ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2 := by
    have hsplit := Finset.sum_add_sum_compl (accepting (V.width x.length))
      (fun v => ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2)
    rw [hqacc, hqsum] at hsplit
    linarith
  have hbad := sum_prod_le_of_card_filter_le (fun v => ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2) hq0
    hqsum (accepting (V.width x.length))ᶜ hqcompl (r x.length)
  rw [acceptProb_amplify_tensorAdvice]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
    fun u _ _ => Finset.prod_nonneg fun j _ => hq0 _) hbad
  rw [Finset.mem_filter] at hu ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r x.length))))
    (fun j => u j ∈ accepting (V.width x.length))
  simp only [← Finset.mem_compl, Finset.card_univ, Fintype.card_fin] at hcard
  omega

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
    refine ⟨V.amplify _ hr, fun n => tensorAdvice (2 * (6 * q.eval n)) (V.witnessLength n) (ψ n),
      fun n => norm_tensorAdvice (hψ n), fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · exact le_trans (by linarith [eight_ninths_pow_le (q.eval (enc a).length)])
        (one_sub_le_acceptProb_amplify_tensorAdvice V hr (hψ _) ((hV a).1 ha))
    · exact (acceptProb_amplify_tensorAdvice_le V hr (hψ _) ((hV a).2 ha)).trans
        (eight_ninths_pow_le _)
  · intro h
    obtain ⟨V, ψ, hψ, hV⟩ := h (Polynomial.C 2)
    refine ⟨V, ψ, hψ, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · have := (hV a).1 ha
      simp only [Polynomial.eval_C] at this
      norm_num at this ⊢
      linarith
    · have := (hV a).2 ha
      simp only [Polynomial.eval_C] at this
      norm_num at this ⊢
      linarith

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
          (tensorAdvice (2 * (6 * q.eval (enc a).length)) (V.witnessLength (enc a).length)
            (ket (adv (enc a).length))) :=
      congrArg ((V.amplify _ hr).acceptProb (enc a))
        (tensorAdvice_ket (adv (enc a).length)).symm
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · exact (le_trans (by linarith [eight_ninths_pow_le (q.eval (enc a).length)])
        (one_sub_le_acceptProb_amplify_tensorAdvice V hr (norm_ket _) ((hV a).1 ha))).trans_eq
        hprob.symm
    · exact hprob.trans_le ((acceptProb_amplify_tensorAdvice_le V hr (norm_ket _)
        ((hV a).2 ha)).trans (eight_ninths_pow_le _))
  · intro h
    obtain ⟨V, adv, hV⟩ := h (Polynomial.C 2)
    refine ⟨V, adv, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · have := (hV a).1 ha
      simp only [Polynomial.eval_C] at this
      norm_num at this ⊢
      linarith
    · have := (hV a).2 ha
      simp only [Polynomial.eval_C] at this
      norm_num at this ⊢
      linarith

end Cslib.Complexity
