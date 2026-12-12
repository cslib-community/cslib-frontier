/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.BQP.Advice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Regression tests for `Cslib.Complexity.BQP.Universal` and `Cslib.Complexity.BQP.Advice`.

Exercises `Cslib.Quantum.Universal` (`encodeCircuit`, `decodeCircuit`, `validCircuit`) through
`UniversalSim` single-copy and `2 * r`-copy majority-amplified simulation, `BoundedUniversalInput`
and `boundedUniversalPromise_mem_PromiseBQP`, `UniformVerifierFamily.universalSim`,
`UniformQAdv.universalQuantumVerifier`, `BQPWithClassicalAdvice_encBits_eq_BQPPoly`,
`BQPQCircuitPoly_eq_BQPQPoly`, `BQPPolyOn_subset_BQPQPoly`, `compl_mem_BQPQPoly`, and
`mem_BQPQPoly_iff_forall_errorExponent`, together with non-vacuity checks.
-/

public section

namespace CslibFrontierTests.QuantumUniversalBQP

open Cslib Cslib.Quantum Cslib.Quantum.Universal Cslib.Quantum.UniversalSim
  Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Universal circuit encoding, decoding, and simulation -/

private def notAndHadamard : List GateCode :=
  [⟨false, 0, []⟩, ⟨true, 1, []⟩]

example : ∀ g ∈ notAndHadamard, g.WellFormed 2 := by decide

example : validCircuit 2 2 (encodeCircuit 2 2 notAndHadamard) = true :=
  validCircuit_encodeCircuit (by decide : ∀ g ∈ notAndHadamard, g.WellFormed 2)

example : decodeCircuit 2 2 (encodeCircuit 2 2 notAndHadamard) = notAndHadamard :=
  decodeCircuit_encodeCircuit (by decide) (by decide)

-- Non-vacuity: an empty bitstring is too short to encode one `slotWidth 2` gate slot.
example : validCircuit 2 1 [] = false := by decide

-- Exact single-copy simulation of a NOT gate on qubit `0` starting from `|0⟩` gives `1`.
example :
    Quantum.acceptProb (singleWidth 1 1 1) (singleCodes 1 1 1)
        ([false] ++ encodeCircuit 1 1 [⟨false, 0, []⟩]) = 1 := by
  rw [acceptProb_singleCodes_encodeCircuit (by decide) (by decide) (by decide)
    (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode), g.WellFormed 1) rfl]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [false]
  simp only [List.nil_append] at h
  rw [h]
  unfold Quantum.acceptProb
  simp [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (by decide : 0 < 1), inputState]

-- Exact majority amplification on a circuit accepting with certainty (`1 ≥ 2 / 3`).
example :
    1 - (8 / 9) ^ 2 ≤
      Quantum.acceptProb (amplifyWidth 1 1 1 2) (amplifyCodes 1 1 1 2)
        ([false] ++ encodeCircuit 1 1 [⟨false, 0, []⟩]) := by
  refine one_sub_le_acceptProb_amplifyCodes (by decide) (by decide)
    (validCircuit_encodeCircuit (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode),
      g.WellFormed 1))
    (length_encodeCircuit 1 1 _).le rfl ?_
  rw [decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [false]
  simp only [List.nil_append] at h
  rw [h]
  unfold Quantum.acceptProb
  simp [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (by decide : 0 < 1), inputState]
  norm_num

-- Non-vacuity on rejecting inputs: a NOT gate on `|1⟩` accepts with probability `0 ≤ (8 / 9) ^ 2`.
example :
    Quantum.acceptProb (amplifyWidth 1 1 1 2) (amplifyCodes 1 1 1 2)
        ([true] ++ encodeCircuit 1 1 [⟨false, 0, []⟩]) ≤ (8 / 9) ^ 2 := by
  refine acceptProb_amplifyCodes_le (by decide) (by decide)
    (validCircuit_encodeCircuit (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode),
      g.WellFormed 1))
    (length_encodeCircuit 1 1 _).le rfl ?_
  rw [decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 1) [] [true]
  simp only [List.nil_append] at h
  rw [h]
  unfold Quantum.acceptProb
  simp [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (by decide : 0 < 1), inputState]
  norm_num

/-! ### 2. `PromiseBQP` and `BoundedUniversalInput` -/

private def linW (n : ℕ) : ℕ := n + 1
private def constS (_ : ℕ) : ℕ := 1

private theorem hlinW_mono : Monotone linW := fun _ _ h => Nat.add_le_add_right h 1
private theorem hconstS_mono : Monotone constS := fun _ _ _ => le_rfl
private theorem hlinW_pt : ComputableInPolyTime linW encUnary encUnary := by
  unfold linW; fun_prop
private theorem hconstS_pt : ComputableInPolyTime constS encUnary encUnary := by
  unfold constS; fun_prop

example :
    boundedUniversalPromise linW constS ∈
      PromiseBQP (BoundedUniversalInput.enc hlinW_mono hconstS_mono) :=
  boundedUniversalPromise_mem_PromiseBQP hlinW_mono hconstS_mono hlinW_pt hconstS_pt
    (fun n => Nat.le_succ n) (fun n => Nat.succ_pos n)

-- Concrete yes-instance for `boundedUniversalPromise`: single-qubit NOT on `[false]`.
example :
    (⟨1, [false], encodeCircuit 2 1 [⟨false, 0, []⟩], rfl, length_encodeCircuit 2 1 _,
      validCircuit_encodeCircuit (by decide : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode),
        g.WellFormed 2)⟩ : BoundedUniversalInput linW constS) ∈
      (boundedUniversalPromise linW constS).yes := by
  dsimp only [boundedUniversalPromise, Set.mem_setOf_eq, linW, constS]
  rw [decodeCircuit_encodeCircuit (by decide) (by decide)]
  have h := acceptProb_append_not (by decide : 0 < 2) [] [false]
  simp only [List.nil_append] at h
  rw [h]
  unfold Quantum.acceptProb
  simp [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (by decide : 0 < 2), inputState]
  norm_num

/-! ### 3. `BQP`, `BQP/poly`, and `BQP/qpoly` -/

private def parityHeadCircuit : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed _ _ h := by simp at h

private theorem acceptProb_parityHeadCircuit (x : List Bool) :
    parityHeadCircuit.acceptProb x = if x.headD false then 1 else 0 := by
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x))
    (accepting _) = _
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (Nat.succ_pos _), inputState]
  cases x <;> rfl

/-- Language of bitstrings whose first bit is `true`. -/
def HeadTrueLang : Language Bool := {x | x.headD false = true}

theorem headTrueLang_mem_BQP : HeadTrueLang ∈ BQP encBits := by
  refine ⟨parityHeadCircuit, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [encBits_apply, acceptProb_parityHeadCircuit]
    simp only [show x.headD false = true from hx, ite_true]
    norm_num
  · rw [encBits_apply, acceptProb_parityHeadCircuit]
    simp only [show x.headD false = false from Bool.eq_false_iff.mpr hx, Bool.false_eq_true,
      ite_false]
    norm_num

example : HeadTrueLang ∈ BQPWithClassicalAdvice encBits :=
  BQP_subset_BQPWithClassicalAdvice encBits headTrueLang_mem_BQP

example : HeadTrueLang ∈ BQPPoly :=
  BQPWithClassicalAdvice_encBits_eq_BQPPoly ▸
    BQP_subset_BQPWithClassicalAdvice encBits headTrueLang_mem_BQP

example : HeadTrueLang ∈ BQPQPoly encBits :=
  BQP_subset_BQPQPoly encBits headTrueLang_mem_BQP

example : HeadTrueLangᶜ ∈ BQPQPoly encBits :=
  compl_mem_BQPQPoly (BQP_subset_BQPQPoly encBits headTrueLang_mem_BQP)

example : HeadTrueLang ∈ BQPQCircuitPoly encBits :=
  (BQPQCircuitPoly_eq_BQPQPoly encBits).symm ▸ BQP_subset_BQPQPoly encBits headTrueLang_mem_BQP

example : HeadTrueLang ∈ QMAQPoly encBits :=
  BQPQPoly_subset_QMAQPoly encBits (BQP_subset_BQPQPoly encBits headTrueLang_mem_BQP)

example : ∀ q : Polynomial ℕ, ∃ (V : UniformVerifierFamily)
    (ψ : ∀ n, Qubits (V.witnessLength n)), (∀ n, ‖ψ n‖ = 1) ∧ ∀ x : List Bool,
      (x ∈ HeadTrueLang →
        1 - ((2 : ℝ) ^ q.eval (encBits x).length)⁻¹ ≤
          V.acceptProb (encBits x) (ψ (encBits x).length)) ∧
      (x ∉ HeadTrueLang →
        V.acceptProb (encBits x) (ψ (encBits x).length) ≤
          ((2 : ℝ) ^ q.eval (encBits x).length)⁻¹) :=
  mem_BQPQPoly_iff_forall_errorExponent.mp (BQP_subset_BQPQPoly encBits headTrueLang_mem_BQP)

-- Non-vacuity: `parityHeadCircuit` rejects `[false]`, so it cannot witness `HeadTrueLangᶜ`.
example : ¬(2 / 3 ≤ parityHeadCircuit.acceptProb (encBits [false])) := by
  rw [encBits_apply, acceptProb_parityHeadCircuit]
  norm_num

end CslibFrontierTests.QuantumUniversalBQP
