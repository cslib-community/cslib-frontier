/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.BQP.Advice
public import CslibFrontier.Computability.Complexity.Classes.BQP.ReturnTest
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! `BQP`: uniform families that decide a language exactly, interference, closure under
complement, and a family whose acceptance probability `1 / 2` decides nothing. -/

@[expose] public section

namespace CslibFrontierTests.BQP

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-! ### Gate codes -/

-- A Toffoli gate with controls `0, 1` and target `2` is well formed on three qubits, but not on
-- two, nor with a repeated qubit, nor with three controls; Hadamard gates take no controls.
example : GateCode.WellFormed 3 ⟨false, 2, [0, 1]⟩ := by decide
example : ¬GateCode.WellFormed 2 ⟨false, 2, [0, 1]⟩ := by decide
example : ¬GateCode.WellFormed 3 ⟨false, 1, [1]⟩ := by decide
example : ¬GateCode.WellFormed 5 ⟨false, 0, [1, 2, 3]⟩ := by decide
example : GateCode.WellFormed 1 ⟨true, 0, []⟩ := by decide
example : ¬GateCode.WellFormed 2 ⟨true, 0, [1]⟩ := by decide

-- `encGateCode` preserves the exact bitstring of the former tuple encoding.
example (g : GateCode) :
    encGateCode g =
      encProd encBool (encProd encUnary (encList encUnary))
        (g.isHadamard, g.target, g.controls) :=
  rfl

-- The Toffoli code maps `|110⟩` to `|111⟩`.
example : ∃ g, GateCode.toPlacedGate? 3 ⟨false, 2, [0, 1]⟩ = some g ∧
    g.eval (ket ![true, true, false]) = ket ![true, true, true] := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
    (GateCode.isSome_toPlacedGate?_iff.mpr (by decide : GateCode.WellFormed 3 ⟨false, 2, [0, 1]⟩))
  refine ⟨g, hg, ?_⟩
  rw [GateCode.eval_toPlacedGate_ket hg (by decide)]
  congr 1 with i : 1
  fin_cases i <;> rfl

/-! ### A family that reads the first input bit -/

/-- The family with one qubit more than the input and no gates: it measures the first input bit. -/
def readFirst : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed _ _ h := by simp at h

/-- With no gates, the input basis state is measured, so the first input bit is read exactly. -/
theorem acceptProb_readFirst (x : List Bool) :
    readFirst.acceptProb x = if x.headD false then 1 else 0 := by
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x))
    (accepting _) = _
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (Nat.succ_pos _), inputState]
  cases x <;> rfl

-- An identity circuit returns to the input with certainty, for either value of the first bit.
example (x : List Bool) : readFirst.returnTest.acceptProb x = 1 := by
  rw [UniformCircuitFamily.acceptProb_returnTest]
  change ‖(Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x)).ofLp
    (inputState _ x)‖ ^ 2 = 1
  rw [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, ket_apply]
  simp

-- On the empty input the only wire is padding. Flipping that wire rules out a return.
example : readFirst.appendNot.returnTest.acceptProb [] = 0 := by
  rw [UniformCircuitFamily.acceptProb_returnTest]
  change ‖(Circuit.run (Circuit.ofCodes 1 [⟨false, 0, []⟩]) (inputState 1 [])).ofLp
    (inputState 1 [])‖ ^ 2 = 0
  have hclass : GateCode.IsClassical 1 [⟨false, 0, []⟩] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    decide
  rw [Circuit.run_ofCodes hclass, ket_apply]
  have hne : inputState 1 [] ≠ GateCode.classicalRun [⟨false, 0, []⟩] (inputState 1 []) := by
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  rw [ite_eq_right hne]
  norm_num

/-- The words whose first bit is one. -/
def FirstBit : Set (List Bool) := {x | x.headD false = true}

/-- Deciding the first bit, exactly: a member and a nonmember of `BQP`. -/
theorem firstBit_mem_BQP : FirstBit ∈ BQP encBits := by
  refine ⟨readFirst, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = true from hx, ite_true]
    norm_num
  · rw [encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = false from Bool.eq_false_iff.mpr hx, Bool.false_eq_true,
      ite_false]
    norm_num

example : FirstBitᶜ ∈ BQP encBits := compl_mem_BQP firstBit_mem_BQP

-- The bounds are not vacuous: `readFirst` accepts `[true]` with probability one, so it does not
-- witness that the complement of `FirstBit` is in `BQP`.
example : ¬(readFirst.acceptProb (encBits [true]) ≤ 1 / 3) := by
  rw [encBits_apply, acceptProb_readFirst]
  norm_num

/-! ### Interference -/

/-- Two Hadamard gates on qubit `0`: they cancel. -/
def hadamardTwice : UniformCircuitFamily where
  width n := n + 1
  gates _ := [⟨true, 0, []⟩, ⟨true, 0, []⟩]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed n g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
    subst hg
    exact ⟨Nat.succ_pos n, rfl⟩

-- `HH = I`: the two gates interfere, and the family reads the first bit like `readFirst`.
example (x : List Bool) : hadamardTwice.acceptProb x = readFirst.acceptProb x := by
  have hrun (m : ℕ) (hm : 0 < m) (z : Fin m → Bool) :
      Circuit.run (Circuit.ofCodes m [⟨true, 0, []⟩, ⟨true, 0, []⟩]) z = ket z := by
    simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, GateCode.toPlacedGate?,
      hm, ↓reduceDIte, Circuit.run, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
      ← unitaryEquiv_mul, PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self, map_one,
      unitaryEquiv_one]
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) [⟨true, 0, []⟩, ⟨true, 0, []⟩])
      (inputState _ x)) (accepting _) =
    measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x)) (accepting _)
  rw [hrun _ (Nat.succ_pos _)]
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil]

/-! ### A family that decides nothing -/

/-- One Hadamard gate on qubit `0`. -/
def hadamardOnce : UniformCircuitFamily where
  width n := n + 1
  gates _ := [⟨true, 0, []⟩]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed n g hg := by
    rw [List.mem_singleton.mp hg]
    exact ⟨Nat.succ_pos n, rfl⟩

/-- A Hadamard gate on qubit `0` makes it read `1` with probability `1 / 2`, whatever the input. -/
theorem acceptProb_hadamardOnce (x : List Bool) : hadamardOnce.acceptProb x = 1 / 2 := by
  set m := x.length + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? m ⟨true, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (⟨hm, rfl⟩ : GateCode.WellFormed m ⟨true, 0, []⟩))
  set z := inputState m x
  have hrun : Circuit.run (Circuit.ofCodes m [⟨true, 0, []⟩]) z = g.eval (ket z) := by
    simp [Circuit.ofCodes, hg, Circuit.run]
  have hnorm (c : ℂ) (hc : ‖c‖ = 1) : ‖c * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- only the outcome `z[0 ↦ 1]` is accepting and reachable
  have hentry (y : Fin m → Bool) (hy : y ∈ accepting m) :
      ‖(g.eval (ket z)).ofLp y‖ ^ 2 = if y = Function.update z ⟨0, hm⟩ true then 1 / 2 else 0 := by
    rw [mem_accepting hm] at hy
    have hne : y ≠ Function.update z ⟨0, hm⟩ false := fun h => by
      simp [h] at hy
    rw [GateCode.eval_toPlacedGate_hadamard_ket hg hm, Fintype.sum_bool]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, hne, ite_false, add_zero]
    split_ifs <;> first | exact hnorm _ (by simp) | simp
  have hmem : Function.update z ⟨0, hm⟩ true ∈ accepting m := by
    rw [mem_accepting hm, Function.update_self]
  simp only [UniformCircuitFamily.acceptProb, acceptProb, hadamardOnce]
  change measureProb (Circuit.run (Circuit.ofCodes m [⟨true, 0, []⟩]) z) (accepting m) = 1 / 2
  rw [hrun, measureProb, Finset.sum_congr rfl hentry, Finset.sum_ite_eq' _ _ _]
  simp only [hmem, ite_true]

/-- Acceptance probability `1 / 2` is neither at least `2 / 3` nor at most `1 / 3`, so
`hadamardOnce` decides no set of words with bounded error. -/
example (A : Set (List Bool)) : ¬∀ x,
    (x ∈ A → 2 / 3 ≤ hadamardOnce.acceptProb (encBits x)) ∧
      (x ∉ A → hadamardOnce.acceptProb (encBits x) ≤ 1 / 3) := by
  intro h
  by_cases hx : ([] : List Bool) ∈ A
  · have := (h []).1 hx
    rw [acceptProb_hadamardOnce] at this
    norm_num at this
  · have := (h []).2 hx
    rw [acceptProb_hadamardOnce] at this
    norm_num at this

/-! ### Universal quantum simulation and advice -/

private def notAndHadamard : List GateCode :=
  [⟨false, 0, []⟩, ⟨true, 1, []⟩]

-- Non-vacuity: `notAndHadamard` uses qubit `1`, so it is not well formed on a single qubit.
example : ¬(∀ g ∈ notAndHadamard, g.WellFormed 1) := by decide

private theorem acceptProb_nil_cons {w : ℕ} (hw : 0 < w) (b : Bool) :
    Quantum.acceptProb w [] [b] = if b then 1 else 0 := by
  unfold Quantum.acceptProb
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting hw, inputState]
  cases b <;> rfl

-- Exact single-copy simulation of a NOT gate on qubit `0` starting from `|0⟩` gives `1`.
example :
    Quantum.acceptProb (UniversalSim.singleWidth 1 1 1) (UniversalSim.singleCodes 1 1 1)
        ([false] ++ Universal.encodeCircuit 1 1 [⟨false, 0, []⟩]) = 1 := by
  rw [UniversalSim.acceptProb_singleCodes_encodeCircuit (n := 1) (W := 1) (S := 1)
    (by decide) (by decide) (by decide)
    (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode), g.WellFormed 1) rfl]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [false]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1) false]
  norm_num

-- Majority amplification on a circuit accepting `[false]` (`≥ 2/3`) vs rejecting `[true]`
-- (`≤ 1/3`).
example :
    1 - (8 / 9) ^ 2 ≤
      Quantum.acceptProb (UniversalSim.amplifyWidth 1 1 1 2)
        (UniversalSim.amplifyCodes 1 1 1 2)
        ([false] ++ Universal.encodeCircuit 1 1 [⟨false, 0, []⟩]) := by
  refine UniversalSim.one_sub_le_acceptProb_amplifyCodes (by decide) (by decide)
    (Universal.validCircuit_encodeCircuit (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode),
      g.WellFormed 1)) rfl ?_
  rw [Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [false]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1) false]
  norm_num

example :
    Quantum.acceptProb (UniversalSim.amplifyWidth 1 1 1 2)
        (UniversalSim.amplifyCodes 1 1 1 2)
        ([true] ++ Universal.encodeCircuit 1 1 [⟨false, 0, []⟩]) ≤ (8 / 9) ^ 2 := by
  refine UniversalSim.acceptProb_amplifyCodes_le (by decide) (by decide)
    (Universal.validCircuit_encodeCircuit (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode),
      g.WellFormed 1)) rfl ?_
  rw [Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [true]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1) true]
  norm_num

private abbrev linW (n : ℕ) : ℕ := n + 1
private abbrev constS (_ : ℕ) : ℕ := 1

private theorem hlinW_mono : Monotone linW := fun _ _ h => Nat.add_le_add_right h 1
private theorem hconstS_mono : Monotone constS := fun _ _ _ => le_rfl

example :
    boundedUniversalPromise linW constS ∈
      PromiseBQP (BoundedUniversalInput.enc hlinW_mono hconstS_mono) :=
  boundedUniversalPromise_mem_PromiseBQP hlinW_mono hconstS_mono
    (by fun_prop) (by fun_prop)
    (fun n => Nat.le_succ n) (fun n => Nat.succ_pos n)

example :
    (⟨[false], Universal.encodeCircuit (1 + 1) 1 [⟨false, 0, []⟩],
      Universal.validCircuit_encodeCircuit
        (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode), g.WellFormed (1 + 1))⟩ :
      BoundedUniversalInput linW constS) ∈
      (boundedUniversalPromise linW constS).yes := by
  dsimp only [boundedUniversalPromise, Set.mem_ofPred_eq, linW, constS]
  rw [List.length_singleton]
  rw [Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1 + 1) [] [false]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1 + 1) false]
  norm_num

example :
    (⟨[true], Universal.encodeCircuit (1 + 1) 1 [⟨false, 0, []⟩],
      Universal.validCircuit_encodeCircuit
        (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode), g.WellFormed (1 + 1))⟩ :
      BoundedUniversalInput linW constS) ∈
      (boundedUniversalPromise linW constS).no := by
  dsimp only [boundedUniversalPromise, Set.mem_ofPred_eq, linW, constS]
  rw [List.length_singleton, Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1 + 1) [] [true]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1 + 1) true]
  norm_num

/-! ### `UniversalCircuitDesc`, `validCircuitSet`, and coherent advice (`QMAQPoly` / `BQPQPoly`) -/

example :
    (⟨1, 1, Universal.encodeCircuit 1 1 [⟨false, 0, []⟩]⟩ : UniversalCircuitDesc) ∈
      validCircuitSet := by
  simp [validCircuitSet, Universal.validCircuit_encodeCircuit
    (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode), g.WellFormed 1)]

example : (⟨1, 1, []⟩ : UniversalCircuitDesc) ∉ validCircuitSet := by
  intro h
  have hlen := Universal.length_eq_of_validCircuit h
  simp [Universal.slotWidth] at hlen

example : validCircuitSet ∈ P encUniversalCircuitDesc := validCircuitSet_mem_P

private noncomputable def ketPlus : Qubits 1 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket ![false] + ket ![true])

private noncomputable def ketMinus : Qubits 1 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket ![false] - ket ![true])

private theorem fin1_eq_const (b : Bool) : (fun _ : Fin 1 => b) = ![b] := by
  refine funext fun i => ?_
  rw [Subsingleton.elim i 0]
  rfl

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f ![false] + f ![true] := by
  let e : Bool ≃ (Fin 1 → Bool) := ⟨fun b _ => b, fun g => g 0, fun _ => rfl,
    fun g => funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [← e.sum_comp, Fintype.sum_bool, add_comm]
  simp [e, fin1_eq_const]

private theorem fin1_true_ne_false : (![true] : Fin 1 → Bool) ≠ ![false] :=
  fun h => Bool.noConfusion (congrFun h 0)

private theorem fin1_false_ne_true : (![false] : Fin 1 → Bool) ≠ ![true] :=
  fun h => Bool.noConfusion (congrFun h 0)

private theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp only [ketMinus, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, ket_apply, ↓reduceIte, ite_eq_right fin1_true_ne_false,
      ite_eq_right fin1_false_ne_true, sub_zero, zero_sub, mul_neg, mul_one, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h

private def qmaTailCodes (n : ℕ) : List GateCode :=
  [⟨false, 0, []⟩, ⟨false, n + 2, [n, n + 1]⟩, ⟨false, n + 3, [0, n + 2]⟩,
    ⟨false, 0, [n + 3]⟩, ⟨false, n + 3, [0]⟩, ⟨false, 0, [n + 3]⟩]

/-- Coherent quantum-advice verifier using distinct advice wire `n` and witness wire `n + 1`:
on `x = [b]`, it accepts iff `b = false` and Hadamard maps both advice and witness to `|1⟩`. -/
private def qmaAdviceVerifier : UniformVerifierFamily where
  width n := n + 4
  gates n := [⟨true, n, []⟩, ⟨true, n + 1, []⟩] ++ qmaTailCodes n
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := by
    unfold qmaTailCodes
    fun_prop
  le_width n := by omega
  width_pos n := by omega
  wellFormed n g hg := by
    simp only [qmaTailCodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, rfl⟩
    · exact ⟨by simp, by simp, by simp⟩
    · exact GateCode.wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact GateCode.wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
    · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
    · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
  witnessLength _ := 2
  computableInPolyTime_witnessLength := ComputableInPolyTime.const _
  add_witnessLength_le n := by omega

private theorem mem_accepting_qmaTail (h : 1 + 2 ≤ 5) (b : Bool) (z : Fin 2 → Bool) :
    GateCode.classicalRun (qmaTailCodes 1) (glue (blockEmb 1 h) z (inputState 5 [b])) ∈
        accepting 5 ↔
      (b = false ∧ z = ![true, true]) := by
  let x := glue (blockEmb 1 h) z (inputState 5 [b])
  have hx0 : x ⟨0, by decide⟩ = b := by
    dsimp only [x]
    rw [glue_blockEmb_apply, dite_eq_right (by decide)]
    rfl
  have hx1 : x ⟨1, by decide⟩ = z 0 := by
    dsimp only [x]
    rw [glue_blockEmb_apply, dite_eq_left (by decide)]
    rfl
  have hx2 : x ⟨2, by decide⟩ = z 1 := by
    dsimp only [x]
    rw [glue_blockEmb_apply, dite_eq_left (by decide)]
    rfl
  have hx3 : x ⟨3, by decide⟩ = false := by
    dsimp only [x]
    rw [glue_blockEmb_apply, dite_eq_right (by decide)]
    rfl
  have hx4 : x ⟨4, by decide⟩ = false := by
    dsimp only [x]
    rw [glue_blockEmb_apply, dite_eq_right (by decide)]
    rfl
  rw [mem_accepting (by decide : 0 < 5),
    ← readBit_fin (GateCode.classicalRun (qmaTailCodes 1) x) ⟨0, by decide⟩]
  simp only [qmaTailCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, List.all_cons, List.all_nil, Bool.and_true, Nat.reduceAdd]
  rw [readBit_of_lt x (by decide : 0 < 5), readBit_of_lt x (by decide : 1 < 5),
    readBit_of_lt x (by decide : 2 < 5), readBit_of_lt x (by decide : 3 < 5),
    readBit_of_lt x (by decide : 4 < 5), hx0, hx1, hx2, hx3, hx4]
  cases b <;> cases h0 : z 0 <;> cases h1 : z 1 <;>
    simp [funext_iff, Fin.forall_fin_two, h0, h1]

private theorem ofCodes_two_hadamards_ket (a b : Bool) :
    ((Circuit.ofCodes 2 [⟨true, 0, []⟩, ⟨true, 1, []⟩]).eval (ket ![a, b])).ofLp ![true, true] =
      ((if a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        ((if b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
  obtain ⟨g₀, hg₀⟩ : ∃ g, GateCode.toPlacedGate? 2 ⟨true, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (by decide : GateCode.WellFormed 2 ⟨true, 0, []⟩))
  obtain ⟨g₁, hg₁⟩ : ∃ g, GateCode.toPlacedGate? 2 ⟨true, 1, []⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (by decide : GateCode.WellFormed 2 ⟨true, 1, []⟩))
  have hof : Circuit.ofCodes 2 [⟨true, 0, []⟩, ⟨true, 1, []⟩] = [g₀, g₁] := by
    simp [Circuit.ofCodes, hg₀, hg₁]
  have hne0 (c₁ : Bool) :
      ![true, true] ≠
        Function.update (Function.update ![a, b] ⟨0, by decide⟩ false) ⟨1, by decide⟩ c₁ :=
    fun h => Bool.noConfusion (congrFun h 0)
  have hne1 :
      ![true, true] ≠
        Function.update (Function.update ![a, b] ⟨0, by decide⟩ true) ⟨1, by decide⟩ false :=
    fun h => Bool.noConfusion (congrFun h 1)
  have heq :
      ![true, true] =
        Function.update (Function.update ![a, b] ⟨0, by decide⟩ true) ⟨1, by decide⟩ true := by
    refine funext fun i => ?_
    fin_cases i <;> simp
  rw [hof, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    GateCode.eval_toPlacedGate_hadamard_ket hg₀ (by decide : 0 < 2), Fintype.sum_bool, map_add,
    map_smul, map_smul, GateCode.eval_toPlacedGate_hadamard_ket hg₁ (by decide : 1 < 2),
    GateCode.eval_toPlacedGate_hadamard_ket hg₁ (by decide : 1 < 2)]
  simp only [Fintype.sum_bool, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ket_apply, ite_eq_right (hne0 false), ite_eq_right (hne0 true),
    ite_eq_right hne1, ite_eq_left heq, mul_zero, add_zero, mul_one]
  cases a <;> cases b <;> simp

private theorem ofCodes_two_hadamards_tensorState (ψ φ : Qubits 1) :
    ((Circuit.ofCodes 2 [⟨true, 0, []⟩, ⟨true, 1, []⟩]).eval (tensorState ψ φ)).ofLp
        ![true, true] =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp ![false] - ψ.ofLp ![true])) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp ![false] - φ.ofLp ![true])) := by
  have hexp : tensorState ψ φ = ∑ a : Bool, ∑ b : Bool,
      (ψ.ofLp ![a] * φ.ofLp ![b]) • ket ![a, b] := by
    ext z
    rw [tensorState_apply, Fintype.sum_bool]
    simp only [Fintype.sum_bool, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    have hz : z = ![z 0, z 1] := funext fun i => by fin_cases i <;> rfl
    have hz0 : z ∘ Fin.castAdd 1 = ![z 0] := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    have hz1 : z ∘ Fin.natAdd 1 = ![z 1] := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    rw [hz0, hz1, hz]
    cases z 0 <;> cases z 1 <;> simp
  rw [hexp, Fintype.sum_bool]
  simp [ofCodes_two_hadamards_ket]
  ring

private theorem acceptProb_qmaAdviceVerifier (b : Bool) (ψ φ : Qubits 1) :
    qmaAdviceVerifier.acceptProb [b] (tensorState ψ φ) =
      if b then 0 else
        ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp ![false] - ψ.ofLp ![true])) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp ![false] - φ.ofLp ![true]))‖ ^ 2 := by
  have hshift : ([⟨true, 1, []⟩, ⟨true, 2, []⟩] : List GateCode) =
      ([⟨true, 0, []⟩, ⟨true, 1, []⟩] : List GateCode).map (GateCode.shift 1) := rfl
  have hcl : GateCode.IsClassical 5 (qmaTailCodes 1) := by
    intro g hg
    simp only [qmaTailCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
  have hacc_eq : qmaAdviceVerifier.acceptProb [b] (tensorState ψ φ) =
      measureProb ((Circuit.ofCodes 5 ([⟨true, 1, []⟩, ⟨true, 2, []⟩] ++ qmaTailCodes 1)).eval
        (embedState (blockEmb 1 (by decide : 1 + 2 ≤ 5)) (inputState 5 [b])
          (tensorState ψ φ))) (accepting 5) := by
    unfold UniformVerifierFamily.acceptProb UniformVerifierFamily.witnessQubits
    rfl
  rw [hacc_eq, Circuit.ofCodes_append, Circuit.eval_append, Circuit.measureProb_eval_ofCodes hcl,
    hshift, Circuit.ofCodes_map_shift (by decide : 1 + 2 ≤ 5) (by simp [GateCode.WellFormed]),
    Circuit.eval_mapWires_embedState]
  set Φ := (Circuit.ofCodes 2 [⟨true, 0, []⟩, ⟨true, 1, []⟩]).eval (tensorState ψ φ)
  have hterm (y : Fin 5 → Bool) :
      (if GateCode.classicalRun (qmaTailCodes 1) y ∈ accepting 5 then
        ‖(embedState (blockEmb 1 (by decide : 1 + 2 ≤ 5)) (inputState 5 [b]) Φ).ofLp y‖ ^ 2
        else 0) =
      if AgreeOff (blockEmb 1 (by decide : 1 + 2 ≤ 5)) y (inputState 5 [b]) then
        if GateCode.classicalRun (qmaTailCodes 1)
            (glue (blockEmb 1 (by decide : 1 + 2 ≤ 5))
              (y ∘ blockEmb 1 (by decide : 1 + 2 ≤ 5)) (inputState 5 [b])) ∈ accepting 5 then
          ‖Φ.ofLp (y ∘ blockEmb 1 (by decide : 1 + 2 ≤ 5))‖ ^ 2 else 0
      else 0 := by
    rw [embedState_apply]
    by_cases hy : AgreeOff (blockEmb 1 (by decide : 1 + 2 ≤ 5)) y (inputState 5 [b])
    · rw [ite_eq_left hy, ite_eq_left hy, glue_comp_of_agreeOff hy]
    · simp [hy]
  rw [Finset.sum_congr rfl fun y _ => hterm y,
    sum_agreeOff_comp (blockEmb 1 (by decide : 1 + 2 ≤ 5)) (inputState 5 [b])
      (fun z => if GateCode.classicalRun (qmaTailCodes 1)
          (glue (blockEmb 1 (by decide : 1 + 2 ≤ 5)) z (inputState 5 [b])) ∈ accepting 5
        then ‖Φ.ofLp z‖ ^ 2 else 0)]
  cases b
  · simp_rw [mem_accepting_qmaTail]
    simp only [eq_self, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Bool.false_eq_true]
    dsimp only [Φ]
    rw [ofCodes_two_hadamards_tensorState]
  · simp [mem_accepting_qmaTail]

private theorem acceptProb_qmaAdviceVerifier_false_ketMinus :
    qmaAdviceVerifier.acceptProb (encBool false) (tensorState ketMinus ketMinus) = 1 := by
  rw [encBool_apply, acceptProb_qmaAdviceVerifier]
  simp only [Bool.false_eq_true, ↓reduceIte, ketMinus, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ket_apply, ↓reduceIte,
    ite_eq_right fin1_true_ne_false, ite_eq_right fin1_false_ne_true, sub_zero, zero_sub,
    mul_neg, mul_one, sub_neg_eq_add]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← two_mul, ← mul_assoc, mul_comm _ (2 : ℂ), mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq, one_mul, norm_one, one_pow]

/-- `{false} ∈ QMAQPoly encBool` witnessed by `qmaAdviceVerifier` with distinct nonempty
advice (`a n = 1`) and witness (`m n = 1`) registers. -/
theorem firstFalse_mem_QMAQPoly : ({false} : Set Bool) ∈ QMAQPoly encBool := by
  refine ⟨qmaAdviceVerifier, fun _ => 1, fun _ => 1, fun _ => rfl, fun _ => ketMinus,
    by fun_prop, by fun_prop, fun _ => norm_ketMinus, fun b => ⟨fun hb => ?_, fun hb φ _ => ?_⟩⟩
  · subst hb
    refine ⟨ketMinus, norm_ketMinus, ?_⟩
    rw [acceptProb_qmaAdviceVerifier_false_ketMinus]
    norm_num
  · have hbt : b = true := by cases b <;> simp_all
    subst hbt
    rw [encBool_apply, acceptProb_qmaAdviceVerifier]
    simp

/-- No classical basis advice `ket b` reaches completeness `2 / 3` on `false` with any unit
witness `φ : Qubits 1`. -/
private theorem qmaAdviceVerifier_no_basis_advice :
    ¬∃ b : Fin 1 → Bool, ∃ φ : Qubits 1, ‖φ‖ = 1 ∧
      2 / 3 ≤ qmaAdviceVerifier.acceptProb (encBool false) (tensorState (ket b) φ) := by
  rintro ⟨b, φ, hφ, hacc⟩
  rw [encBool_apply, acceptProb_qmaAdviceVerifier] at hacc
  simp only [Bool.false_eq_true, ↓reduceIte] at hacc
  have hs : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hbasis :
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((ket b).ofLp ![false] - (ket b).ofLp ![true])‖ ^ 2 =
        1 / 2 := by
    rw [norm_mul, mul_pow, hs]
    have hb : b = ![false] ∨ b = ![true] := by
      cases hb0 : b 0
      · exact Or.inl (by
          refine funext fun i => ?_
          rw [Subsingleton.elim i 0]
          exact hb0)
      · exact Or.inr (by
          refine funext fun i => ?_
          rw [Subsingleton.elim i 0]
          exact hb0)
    rcases hb with rfl | rfl
    · simp [ket_apply]
    · simp [ket_apply]
  have hφ_sum : ‖φ.ofLp ![false]‖ ^ 2 + ‖φ.ofLp ![true]‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hφ
    rw [one_pow, EuclideanSpace.norm_sq_eq, sum_fin1_bool] at h
    exact h
  have hdiff : ‖φ.ofLp ![false] - φ.ofLp ![true]‖ ^ 2 ≤ 2 := by
    have h1 : ‖φ.ofLp ![false] - φ.ofLp ![true]‖ ≤ ‖φ.ofLp ![false]‖ + ‖φ.ofLp ![true]‖ :=
      norm_sub_le _ _
    have h2 : (‖φ.ofLp ![false]‖ + ‖φ.ofLp ![true]‖) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (‖φ.ofLp ![false]‖ - ‖φ.ofLp ![true]‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hwit :
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp ![false] - φ.ofLp ![true])‖ ^ 2 ≤ 1 := by
    rw [norm_mul, mul_pow, hs]
    linarith
  rw [norm_mul, mul_pow, hbasis] at hacc
  linarith [mul_le_mul_of_nonneg_left hwit (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Supplying orthogonal quantum advice `ketPlus` forces `qmaAdviceVerifier` to reject `false`
with probability `0` for every witness `φ : Qubits 1`, confirming register separation. -/
private theorem qmaAdviceVerifier_ketPlus_zero (φ : Qubits 1) :
    qmaAdviceVerifier.acceptProb (encBool false) (tensorState ketPlus φ) = 0 := by
  rw [encBool_apply, acceptProb_qmaAdviceVerifier]
  simp [ketPlus, ket_apply]

/-- `{false} ∈ BQPQPoly encBool` witnessed with coherent quantum advice `ketMinus ⊗ ketMinus`. -/
theorem firstFalse_mem_BQPQPoly : ({false} : Set Bool) ∈ BQPQPoly encBool := by
  refine ⟨qmaAdviceVerifier, fun _ => tensorState ketMinus ketMinus, fun _ => ?_,
    fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · change ‖tensorState ketMinus ketMinus‖ = 1
    rw [norm_tensorState, norm_ketMinus, mul_one]
  · subst hb
    rw [acceptProb_qmaAdviceVerifier_false_ketMinus]
    norm_num
  · have hbt : b = true := by cases b <;> simp_all
    subst hbt
    rw [encBool_apply, acceptProb_qmaAdviceVerifier]
    simp

end CslibFrontierTests.BQP
