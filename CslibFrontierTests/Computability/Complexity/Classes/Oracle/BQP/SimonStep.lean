/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `SimonStep`

Concrete checks for `simonQueryWord`, `oracleSimonFun`, `simonLanguage`,
`eval_hadamardCodes_ket_signVal`, `simonStepCodes`, `eval_simonStepCodes_ket`, and
`computableInPolyTime_simonStepCodes`.
-/

public section

namespace CslibFrontierTests.OracleBQPSimonStep

open Cslib Cslib.Quantum Cslib.Complexity GateCode Turing.MultiTapeTM

-- `simonQueryWord` appends the one-hot encoding of `j` to `a`.
example : simonQueryWord ![true, false] ⟨1, by omega⟩ = [true, false, false, true] := by
  decide

-- `oracleSimonFun` and `simonLanguage` distinguish constant (period `1`) and injective (`n = 1`)
-- slices at word length `2`.
example : [true] ∈ simonLanguage (∅ : Set (List Bool)) := by
  refine ⟨fun b hb => by simpa using hb, le_rfl, ?_⟩
  intro hinj
  have h : (![false] : Fin 1 → Bool) = ![true] := hinj (by funext j; rfl)
  exact Bool.false_ne_true (congrFun h 0)

example : [true] ∉ simonLanguage {simonQueryWord (![true] : Fin 1 → Bool) 0} := by
  rintro ⟨_, _, hnotinj⟩
  dsimp only [List.length_cons, List.length_nil] at hnotinj
  apply hnotinj
  intro a b hab
  have hval (x : Fin 1 → Bool) :
      oracleSimonFun {simonQueryWord (![true] : Fin 1 → Bool) 0} 1 x 0 =
        decide (x = ![true]) := by
    simp only [oracleSimonFun, Set.mem_singleton_iff, simonQueryWord_inj, and_true]
  have hdec := congrFun hab 0
  rw [hval a, hval b] at hdec
  by_cases ha' : a = ![true] <;> by_cases hb' : b = ![true]
  · rw [ha', hb']
  · simp [ha', hb'] at hdec
  · simp [ha', hb'] at hdec
  · funext i
    rw [Fin.eq_zero i]
    have hfalse (x : Fin 1 → Bool) (hx : x ≠ ![true]) : x 0 = false := by
      cases h : x 0
      · rfl
      · exact False.elim (hx (funext fun k => by rw [Fin.eq_zero k, h]; rfl))
    rw [hfalse a ha', hfalse b hb']

-- `eval_hadamardCodes_ket_signVal` evaluates a single Hadamard gate on `|true, false⟩`.
example : Circuit.eval (Circuit.ofCodes 2 (hadamardCodes 0 1)) (ket ![true, false]) =
    ∑ z : Fin 1 → Bool,
      (((BitString.signVal ((![true, false] ∘ blockEmb 0 (by omega)) ⬝ᵥ z) : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 1) •
        ket (glue (blockEmb 0 (by omega)) z ![true, false]) :=
  eval_hadamardCodes_ket_signVal (W := 2) (o := 0) (p := 1) (by omega) ![true, false]

-- `eval_simonStepCodes_ket` writes the oracle reply bit into `ysBase + (r * ℓ + j)`.
example :
    let B : Set (List Bool) := {simonQueryWord (![true] : Fin 1 → Bool) 0}
    let Y : Fin 10 → Bool := fun i => decide (i.val = 4)
    Circuit.eval
      (OracleCircuit.toCircuit 10 (languageOracleTable B 3 1) (simonStepCodes 1 4 7 0 0))
      (ket Y) =
      ket (Function.update Y ⟨7, by omega⟩ true) := by
  intro B Y
  have h := eval_simonStepCodes_ket B (W := 10) (ℓ := 1) (xsBase := 4) (ysBase := 7)
    (r := 0) (j := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Y := Y)
    (fun p hp => by
      dsimp only [Y]
      rw [readBit_of_lt _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega)
    (by
      dsimp only [Y]
      rw [readBit_of_lt _ (by omega)]
      decide)
  have horacle : oracleSimonFun B 1
      (fun i : Fin 1 => readBit Y (4 + (0 * 1 + i.val))) ⟨0, by omega⟩ = true := by
    simp only [oracleSimonFun, B, Set.mem_singleton_iff, simonQueryWord_inj]
    rw [decide_eq_true_iff]
    refine ⟨?_, rfl⟩
    funext i
    rw [Fin.eq_zero i]
    dsimp only [Y]
    rw [readBit_of_lt _ (by omega)]
    rfl
  rw [← horacle]
  exact h

-- `computableInPolyTime_simonStepCodes` instantiates cleanly on `encUnary`.
example : ComputableInPolyTime
    (fun n => simonStepCodes n (2 * n + 2) (2 * n + 2 + (n + 2) * n) 0 0)
    encUnary (_root_.Cslib.Encoding.encList encOracleGateCode) :=
  computableInPolyTime_simonStepCodes
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

end CslibFrontierTests.OracleBQPSimonStep
