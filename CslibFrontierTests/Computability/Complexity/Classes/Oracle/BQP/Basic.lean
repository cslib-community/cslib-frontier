/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `BQPWithOracle`

Concrete checks for `10*` query framing (`encodeQueryWord`, `decodeQueryWord`), coherent
language-oracle tables (`languageOracleBit`, `languageOracleTable`), and basic closure/embedding
properties of `BQPWithOracle` (`appendNot`, `ofBQP`, `BQP_subset_BQPWithOracle`,
`compl_mem_BQPWithOracle`, `BQPWithOracle_empty`).
-/

public section

namespace CslibFrontierTests.OracleBQPBasic

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- `10*` query framing and unframing on concrete registers.
example : encodeQueryWord 4 [true, false] = [true, false, true, false] := rfl
example : decodeQueryWord [true, false, true, false] = some [true, false] := rfl
example : decodeQueryWord [false, false, false] = none := rfl
example : encodeQueryWord 2 [true, false] = [false, false] := rfl
example : decodeQueryWord (encodeQueryWord 2 [true, false]) = none := rfl

-- Language-oracle bit/table checks: `[] ∈ A` does not trigger on `0^3`, while `[true]` framed
-- as `[true, true, false]` flips only response wire `0`.
example : languageOracleBit ({[]} : Set (List Bool)) (fun _ : Fin 3 => false) = false := by
  have h : decodeQueryWord (List.ofFn (fun _ : Fin 3 => false)) = none := rfl
  rw [languageOracleBit_eq_false_of_decodeQueryWord_eq_none h]

example : languageOracleTable ({[true]} : Set (List Bool)) 3 2 ![true, true, false] 0 = true := by
  have h : decodeQueryWord (List.ofFn ![true, true, false]) = some [true] := rfl
  simp [languageOracleTable, languageOracleBit_eq_of_decodeQueryWord h]

example : languageOracleTable ({[true]} : Set (List Bool)) 3 2 ![true, true, false] 1 = false := by
  simp [languageOracleTable]

/-- A minimal uniform circuit family with no gates: it measures the first input bit. -/
def readFirst : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed _ _ h := by simp at h

/-- Acceptance probability of `readFirst` equals the indicator of the first input bit. -/
theorem acceptProb_readFirst (x : List Bool) :
    readFirst.acceptProb x = if x.headD false then 1 else 0 := by
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x))
    (accepting _) = _
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (Nat.succ_pos _), inputState]
  cases x <;> rfl

/-- Words whose first bit is `true`. -/
def FirstBit : Set (List Bool) := {x | x.headD false = true}

/-- `FirstBit` lies in `BQPWithOracle A` for every oracle `A` via `ofBQP` and `appendNot`. -/
theorem firstBit_mem_BQPWithOracle (A : Set (List Bool)) :
    FirstBit ∈ BQPWithOracle A encBits := by
  refine BQP_subset_BQPWithOracle A encBits ⟨readFirst, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [encBits_apply, acceptProb_readFirst, show x.headD false = true from hx]
    norm_num
  · rw [encBits_apply, acceptProb_readFirst,
      show x.headD false = false from Bool.eq_false_iff.mpr hx]
    norm_num

example (A : Set (List Bool)) :
    (UniformOracleCircuitFamily.ofBQP readFirst).appendNot.languageAcceptProb A [true] = 0 := by
  rw [UniformOracleCircuitFamily.languageAcceptProb_appendNot,
    UniformOracleCircuitFamily.languageAcceptProb_ofBQP, acceptProb_readFirst]
  norm_num

example (A : Set (List Bool)) : FirstBitᶜ ∈ BQPWithOracle A encBits :=
  compl_mem_BQPWithOracle (firstBit_mem_BQPWithOracle A)

example : FirstBit ∈ BQP encBits := by
  rw [← BQPWithOracle_empty encBits]
  exact firstBit_mem_BQPWithOracle ∅

end CslibFrontierTests.OracleBQPBasic
