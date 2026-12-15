/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.BQP.Universal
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
example : GateCode.WellFormed 3 âŸ¨false, 2, [0, 1]âŸ© := by decide
example : Â¬GateCode.WellFormed 2 âŸ¨false, 2, [0, 1]âŸ© := by decide
example : Â¬GateCode.WellFormed 3 âŸ¨false, 1, [1]âŸ© := by decide
example : Â¬GateCode.WellFormed 5 âŸ¨false, 0, [1, 2, 3]âŸ© := by decide
example : GateCode.WellFormed 1 âŸ¨true, 0, []âŸ© := by decide
example : Â¬GateCode.WellFormed 2 âŸ¨true, 0, [1]âŸ© := by decide

-- `encGateCode` preserves the exact bitstring of the former tuple encoding.
example (g : GateCode) :
    encGateCode g =
      encProd encBool (encProd encUnary (encList encUnary))
        (g.isHadamard, g.target, g.controls) :=
  rfl

-- The Toffoli code maps `|110âŸ©` to `|111âŸ©`.
example : âˆƒ g, GateCode.toPlacedGate? 3 âŸ¨false, 2, [0, 1]âŸ© = some g âˆ§
    g.eval (ket ![true, true, false]) = ket ![true, true, true] := by
  obtain âŸ¨g, hgâŸ© := Option.isSome_iff_exists.mp
    (GateCode.isSome_toPlacedGate?_iff.mpr (by decide : GateCode.WellFormed 3 âŸ¨false, 2, [0, 1]âŸ©))
  refine âŸ¨g, hg, ?_âŸ©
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
  change â€–(Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x)).ofLp
    (inputState _ x)â€– ^ 2 = 1
  rw [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, ket_apply]
  simp

-- On the empty input the only wire is padding. Flipping that wire rules out a return.
example : readFirst.appendNot.returnTest.acceptProb [] = 0 := by
  rw [UniformCircuitFamily.acceptProb_returnTest]
  change â€–(Circuit.run (Circuit.ofCodes 1 [âŸ¨false, 0, []âŸ©]) (inputState 1 [])).ofLp
    (inputState 1 [])â€– ^ 2 = 0
  have hclass : GateCode.IsClassical 1 [âŸ¨false, 0, []âŸ©] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    decide
  rw [Circuit.run_ofCodes hclass, ket_apply]
  have hne : inputState 1 [] â‰  GateCode.classicalRun [âŸ¨false, 0, []âŸ©] (inputState 1 []) := by
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  rw [ite_eq_right hne]
  norm_num

/-- The words whose first bit is one. -/
def FirstBit : Set (List Bool) := {x | x.headD false = true}

/-- Deciding the first bit, exactly: a member and a nonmember of `BQP`. -/
theorem firstBit_mem_BQP : FirstBit âˆˆ BQP encBits := by
  refine âŸ¨readFirst, fun x => âŸ¨fun hx => ?_, fun hx => ?_âŸ©âŸ©
  Â· rw [encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = true from hx, ite_true]
    norm_num
  Â· rw [encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = false from Bool.eq_false_iff.mpr hx, Bool.false_eq_true,
      ite_false]
    norm_num

example : FirstBitá¶œ âˆˆ BQP encBits := compl_mem_BQP firstBit_mem_BQP

-- The bounds are not vacuous: `readFirst` accepts `[true]` with probability one, so it does not
-- witness that the complement of `FirstBit` is in `BQP`.
example : Â¬(readFirst.acceptProb (encBits [true]) â‰¤ 1 / 3) := by
  rw [encBits_apply, acceptProb_readFirst]
  norm_num

/-! ### Interference -/

/-- Two Hadamard gates on qubit `0`: they cancel. -/
def hadamardTwice : UniformCircuitFamily where
  width n := n + 1
  gates _ := [âŸ¨true, 0, []âŸ©, âŸ¨true, 0, []âŸ©]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed n g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
    subst hg
    exact âŸ¨Nat.succ_pos n, rflâŸ©

-- `HH = I`: the two gates interfere, and the family reads the first bit like `readFirst`.
example (x : List Bool) : hadamardTwice.acceptProb x = readFirst.acceptProb x := by
  have hrun (m : â„•) (hm : 0 < m) (z : Fin m â†’ Bool) :
      Circuit.run (Circuit.ofCodes m [âŸ¨true, 0, []âŸ©, âŸ¨true, 0, []âŸ©]) z = ket z := by
    simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, GateCode.toPlacedGate?,
      hm, â†“reduceDIte, Circuit.run, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
      â† unitaryEquiv_mul, PlacedGate.matrix, â† map_mul, Gate.hadamard_mul_self, map_one,
      unitaryEquiv_one]
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) [âŸ¨true, 0, []âŸ©, âŸ¨true, 0, []âŸ©])
      (inputState _ x)) (accepting _) =
    measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x)) (accepting _)
  rw [hrun _ (Nat.succ_pos _)]
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil]

/-! ### A family that decides nothing -/

/-- One Hadamard gate on qubit `0`. -/
def hadamardOnce : UniformCircuitFamily where
  width n := n + 1
  gates _ := [âŸ¨true, 0, []âŸ©]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed n g hg := by
    rw [List.mem_singleton.mp hg]
    exact âŸ¨Nat.succ_pos n, rflâŸ©

/-- A Hadamard gate on qubit `0` makes it read `1` with probability `1 / 2`, whatever the input. -/
theorem acceptProb_hadamardOnce (x : List Bool) : hadamardOnce.acceptProb x = 1 / 2 := by
  set m := x.length + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain âŸ¨g, hgâŸ© : âˆƒ g, GateCode.toPlacedGate? m âŸ¨true, 0, []âŸ© = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (âŸ¨hm, rflâŸ© : GateCode.WellFormed m âŸ¨true, 0, []âŸ©))
  set z := inputState m x
  have hrun : Circuit.run (Circuit.ofCodes m [âŸ¨true, 0, []âŸ©]) z = g.eval (ket z) := by
    simp [Circuit.ofCodes, hg, Circuit.run]
  have hnorm (c : â„‚) (hc : â€–câ€– = 1) : â€–c * (((Real.sqrt 2)â»Â¹ : â„) : â„‚)â€– ^ 2 = 1 / 2 := by
    rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- only the outcome `z[0 â†¦ 1]` is accepting and reachable
  have hentry (y : Fin m â†’ Bool) (hy : y âˆˆ accepting m) :
      â€–(g.eval (ket z)).ofLp yâ€– ^ 2 = if y = Function.update z âŸ¨0, hmâŸ© true then 1 / 2 else 0 := by
    rw [mem_accepting hm] at hy
    have hne : y â‰  Function.update z âŸ¨0, hmâŸ© false := fun h => by
      simp [h] at hy
    rw [GateCode.eval_toPlacedGate_hadamard_ket hg hm, Fintype.sum_bool]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, hne, ite_false, add_zero]
    split_ifs <;> first | exact hnorm _ (by simp) | simp
  have hmem : Function.update z âŸ¨0, hmâŸ© true âˆˆ accepting m := by
    rw [mem_accepting hm, Function.update_self]
  simp only [UniformCircuitFamily.acceptProb, acceptProb, hadamardOnce]
  change measureProb (Circuit.run (Circuit.ofCodes m [âŸ¨true, 0, []âŸ©]) z) (accepting m) = 1 / 2
  rw [hrun, measureProb, Finset.sum_congr rfl hentry, Finset.sum_ite_eq' _ _ _]
  simp only [hmem, ite_true]

/-- Acceptance probability `1 / 2` is neither at least `2 / 3` nor at most `1 / 3`, so
`hadamardOnce` decides no set of words with bounded error. -/
example (A : Set (List Bool)) : Â¬âˆ€ x,
    (x âˆˆ A â†’ 2 / 3 â‰¤ hadamardOnce.acceptProb (encBits x)) âˆ§
      (x âˆ‰ A â†’ hadamardOnce.acceptProb (encBits x) â‰¤ 1 / 3) := by
  intro h
  by_cases hx : ([] : List Bool) âˆˆ A
  Â· have := (h []).1 hx
    rw [acceptProb_hadamardOnce] at this
    norm_num at this
  Â· have := (h []).2 hx
    rw [acceptProb_hadamardOnce] at this
    norm_num at this

/-! ### Universal quantum simulation and advice -/

private def notAndHadamard : List GateCode :=
  [âŸ¨false, 0, []âŸ©, âŸ¨true, 1, []âŸ©]

-- Non-vacuity: `notAndHadamard` uses qubit `1`, so it is not well formed on a single qubit.
example : Â¬(âˆ€ g âˆˆ notAndHadamard, g.WellFormed 1) := by decide

private theorem acceptProb_nil_cons {w : â„•} (hw : 0 < w) (b : Bool) :
    Quantum.acceptProb w [] [b] = if b then 1 else 0 := by
  unfold Quantum.acceptProb
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting hw, inputState]
  cases b <;> rfl

-- Exact single-copy simulation of a NOT gate on qubit `0` starting from `|0âŸ©` gives `1`.
example :
    Quantum.acceptProb (UniversalSim.singleWidth 1 1 1) (UniversalSim.singleCodes 1 1 1)
        ([false] ++ Universal.encodeCircuit 1 1 [âŸ¨false, 0, []âŸ©]) = 1 := by
  rw [UniversalSim.acceptProb_singleCodes_encodeCircuit (n := 1) (W := 1) (S := 1)
    (by decide) (by decide) (by decide)
    (by decide : âˆ€ g âˆˆ ([âŸ¨false, 0, []âŸ©] : List GateCode), g.WellFormed 1) rfl]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [false]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1) false]
  norm_num

-- Majority amplification on a circuit accepting `[false]` (`â‰¥ 2/3`) vs rejecting `[true]`
-- (`â‰¤ 1/3`).
example :
    1 - (8 / 9) ^ 2 â‰¤
      Quantum.acceptProb (UniversalSim.amplifyWidth 1 1 1 2)
        (UniversalSim.amplifyCodes 1 1 1 2)
        ([false] ++ Universal.encodeCircuit 1 1 [âŸ¨false, 0, []âŸ©]) := by
  refine UniversalSim.one_sub_le_acceptProb_amplifyCodes (by decide) (by decide)
    (Universal.validCircuit_encodeCircuit (by decide : âˆ€ g âˆˆ ([âŸ¨false, 0, []âŸ©] : List GateCode),
      g.WellFormed 1)) rfl ?_
  rw [Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [false]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1) false]
  norm_num

example :
    Quantum.acceptProb (UniversalSim.amplifyWidth 1 1 1 2)
        (UniversalSim.amplifyCodes 1 1 1 2)
        ([true] ++ Universal.encodeCircuit 1 1 [âŸ¨false, 0, []âŸ©]) â‰¤ (8 / 9) ^ 2 := by
  refine UniversalSim.acceptProb_amplifyCodes_le (by decide) (by decide)
    (Universal.validCircuit_encodeCircuit (by decide : âˆ€ g âˆˆ ([âŸ¨false, 0, []âŸ©] : List GateCode),
      g.WellFormed 1)) rfl ?_
  rw [Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [true]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1) true]
  norm_num

private abbrev linW (n : â„•) : â„• := n + 1
private abbrev constS (_ : â„•) : â„• := 1

private theorem hlinW_mono : Monotone linW := fun _ _ h => Nat.add_le_add_right h 1
private theorem hconstS_mono : Monotone constS := fun _ _ _ => le_rfl

example :
    boundedUniversalPromise linW constS âˆˆ
      PromiseBQP (BoundedUniversalInput.enc hlinW_mono hconstS_mono) :=
  boundedUniversalPromise_mem_PromiseBQP hlinW_mono hconstS_mono
    (by fun_prop) (by fun_prop)
    (fun n => Nat.le_succ n) (fun n => Nat.succ_pos n)

example :
    (âŸ¨[false], Universal.encodeCircuit (1 + 1) 1 [âŸ¨false, 0, []âŸ©],
      Universal.validCircuit_encodeCircuit
        (by decide : âˆ€ g âˆˆ ([âŸ¨false, 0, []âŸ©] : List GateCode), g.WellFormed (1 + 1))âŸ© :
      BoundedUniversalInput linW constS) âˆˆ
      (boundedUniversalPromise linW constS).yes := by
  dsimp only [boundedUniversalPromise, Set.mem_ofPred_eq, linW, constS]
  rw [List.length_singleton]
  rw [Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1 + 1) [] [false]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1 + 1) false]
  norm_num

example :
    (âŸ¨[true], Universal.encodeCircuit (1 + 1) 1 [âŸ¨false, 0, []âŸ©],
      Universal.validCircuit_encodeCircuit
        (by decide : âˆ€ g âˆˆ ([âŸ¨false, 0, []âŸ©] : List GateCode), g.WellFormed (1 + 1))âŸ© :
      BoundedUniversalInput linW constS) âˆˆ
      (boundedUniversalPromise linW constS).no := by
  dsimp only [boundedUniversalPromise, Set.mem_ofPred_eq, linW, constS]
  rw [List.length_singleton, Universal.decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1 + 1) [] [true]
  simp only [List.nil_append] at h
  rw [h, acceptProb_nil_cons (by decide : 0 < 1 + 1) true]
  norm_num

end CslibFrontierTests.BQP
