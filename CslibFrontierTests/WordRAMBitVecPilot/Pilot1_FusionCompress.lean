/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.WordRAMBitVecPilot.SymbolicExec
import CslibFrontier.Computability.WordRAM.Multiword.Workspace

/-!
# Pilot 1: Fusion-Tree Compression (`Compress.lean`) under Syntactic `BitVec w`

Ports the straight-line bitwise/division/modulo/shift fragments of
`CslibFrontier/DataStructure/FusionTree/WordRAM/Compress.lean` (`exec_split`, `split_left`, and the
post-multiplication shift-and-mask tail) to syntactic `BitVec w` WordRAM.

## What this pilot measures (Best Case for `BitVec w`)

In `CslibFrontier/DataStructure/FusionTree/WordRAM/Compress.lean`:
* `exec_split` (6 instructions: `&&&`, `%`, `/`, `%`, `/`, `%`) requires an extra hypothesis
  `hx : Fits w (x.regs query)` and **6 manual `Fits` proofs** (`ha`, `hq`, `hqq`, `hm`, `hqm`,
  `hqqm`).
* The post-multiplication tail (`>>>`, `&&&`) requires **3 more manual `Fits` proofs** (`hdigit`,
  `hd`, `hmask`).

Under syntactic `BitVec w`:
* **All 9 `Fits` proofs and the `hx : Fits w (x.regs query)` hypothesis disappear completely.**
* Both `exec_split` and `exec_tail` discharge in 1 line of `bv_wram_exec` with **0 side goals**.
* The `BitVec w ↔ ℕ` bridge appears only once, in `split_left`, via `.toNat`.
-/

namespace CslibFrontierTests.WordRAMBitVecPilot.Pilot1_FusionCompress

open Cslib.WordRAM.Multiword (radix one_lt_radix radix_fits)

abbrev query : Fin 21 := 16
abbrev positions : Fin 21 := 17
abbrev retained : Fin 21 := 18
abbrev offset : Fin 21 := 19
abbrev out : Fin 21 := 20
abbrev base : Fin 21 := 2
abbrev a₀ : Fin 21 := 4
abbrev a₁ : Fin 21 := 5
abbrev a₂ : Fin 21 := 6
abbrev productDigit : Fin 21 := 12

/-- Identical 6-instruction query-splitting fragment from `Compress.lean`. -/
def split : Code standardSignature 21 :=
  .seq (.op (.bin .and out query positions))
    (.seq (.op (.bin .mod a₀ out base))
      (.seq (.op (.bin .div out out base))
        (.seq (.op (.bin .mod a₁ out base))
          (.seq (.op (.bin .div out out base))
            (.op (.bin .mod a₂ out base))))))

/-- Exact data after `split`. Notice no `Fits` assumption is needed anywhere. -/
def splitResult (w : ℕ) (x : Data w 21) : Data w 21 :=
  let a := x.regs query &&& x.regs positions
  let β : BitVec w := BitVec.ofNat w (radix w)
  (((((x.setReg out a).setReg a₀ (a % β)).setReg out (a / β)).setReg a₁
    (a / β % β)).setReg out (a / β / β)).setReg a₂ (a / β / β % β)

/-- Compare with `CompressProgram.exec_split` (11 lines, 6 manual `Fits` proofs, extra `hx`
hypothesis): here **zero** `Fits` hypotheses and **zero** `Fits` proofs are required. -/
theorem exec_split {w : ℕ} (x : Data w 21)
    (hbase : x.regs base = BitVec.ofNat w (radix w)) :
    Exec .totalNat w split x (splitResult w x) 6 := by
  unfold split splitResult
  bv_wram_exec [hbase]

/-- Identical 2-instruction window-extraction tail from `Compress.lean`. -/
def extractTail : Code standardSignature 21 :=
  .seq (.op (.bin .shiftRight out productDigit offset))
    (.op (.bin .and out out retained))

/-- Compare with `CompressProgram.exec` lines 225–235 (3 manual `Fits` proofs `hdigit`, `hd`,
`hmask`): here **zero** overflow checks are generated or proved. -/
theorem exec_extractTail {w : ℕ} (x : Data w 21) :
    ∃ y, Exec .totalNat w extractTail x y 2 ∧
      y.regs out = (x.regs productDigit >>> x.regs offset) &&& x.regs retained ∧
      y.mem = x.mem := by
  unfold extractTail
  bv_wram_exec
  exact ⟨by bv_wram_simp, by bv_wram_simp⟩

/-- Bridge from `BitVec w` registers back to `Nat.ofDigits (radix w)`.
Notice `hx : Fits w (x.regs query)` is GONE because `(x.regs query).isLt` supplies `< 2 ^ w`
syntactically. -/
private theorem three_digits_value {β a : ℕ} (hβ : 0 < β) (ha : a < β ^ 3) :
    Nat.ofDigits β [a % β, a / β % β, a / β / β % β] = a := by
  have hq : a / β / β < β := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hβ hβ)]; nlinarith
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, Nat.mod_eq_of_lt hq]
  nlinarith [Nat.mod_add_div a β, Nat.mod_add_div (a / β) β]

theorem split_left {w : ℕ} (hw : 2 ≤ w) (x : Data w 21) :
    (∀ i ∈ ([a₀, a₁, a₂] : List (Fin 21)), ((splitResult w x).regs i).toNat < radix w) ∧
    Nat.ofDigits (radix w)
        (([a₀, a₁, a₂] : List (Fin 21)).map fun i => ((splitResult w x).regs i).toNat) =
      (x.regs query &&& x.regs positions).toNat := by
  have hβ : 0 < radix w := Nat.zero_lt_one.trans (one_lt_radix hw)
  have hβw : radix w < 2 ^ w := radix_fits hw
  have hβ_toNat : (BitVec.ofNat w (radix w)).toNat = radix w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hβw]
  let a : BitVec w := x.regs query &&& x.regs positions
  have ha : a.toNat < radix w ^ 3 := by
    refine a.isLt.trans_le ?_
    rw [radix, ← pow_mul]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hr0 : ((splitResult w x).regs a₀).toNat = a.toNat % radix w := by
    simp +decide [splitResult, a, BitVec.toNat_umod, hβ_toNat]
  have hr1 : ((splitResult w x).regs a₁).toNat = a.toNat / radix w % radix w := by
    simp +decide [splitResult, a, BitVec.toNat_umod, BitVec.toNat_udiv, hβ_toNat]
  have hr2 : ((splitResult w x).regs a₂).toNat = a.toNat / radix w / radix w % radix w := by
    simp +decide [splitResult, a, BitVec.toNat_umod, BitVec.toNat_udiv, hβ_toNat]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hr0]; exact Nat.mod_lt _ hβ
    · rw [hr1]; exact Nat.mod_lt _ hβ
    · rw [hr2]; exact Nat.mod_lt _ hβ
  · simp only [List.map_cons, List.map_nil, hr0, hr1, hr2]
    exact three_digits_value hβ ha

/-! ## Bonus: Modular semantics refinement in 10 lines with native `BitVec` ops -/

def modularSemantics : Semantics standardSignature where
  interp w
    | .bin .add, args => some (args 0 + args 1)
    | .bin .sub, args => some (args 0 - args 1)
    | .bin .mul, args => some (args 0 * args 1)
    | .bin .div, args => if args 1 = 0 then none else some (args 0 / args 1)
    | .bin .mod, args => if args 1 = 0 then none else some (args 0 % args 1)
    | .bin .and, args => some (args 0 &&& args 1)
    | .bin .or, args => some (args 0 ||| args 1)
    | .bin .xor, args => some (args 0 ^^^ args 1)
    | .bin .shiftLeft, args => some (args 0 <<< args 1)
    | .bin .shiftRight, args => some (args 0 >>> args 1)
    | .width, _ => some (BitVec.ofNat w w)

/-- Compare with `CslibTests/WordRAM.lean` (`exact_refines_modular`, 30 lines of `% 2 ^ w` algebra):
under syntactic `BitVec w`, every case is immediate. -/
theorem exact_refines_modular : Semantics.exact.Refines modularSemantics := by
  intro w f args val h
  cases f with
  | width => exact h
  | bin b =>
    cases b with
    | add | sub | mul =>
      simp only [Semantics.exact, BinOp.evalExact] at h
      split at h
      · exact h
      · cases h
    | shiftLeft =>
      simp only [Semantics.exact, BinOp.evalExact] at h
      obtain ⟨_, rfl⟩ := shiftLeftChecked_eq_some_iff.1 h
      rfl
    | div | mod | and | or | xor | shiftRight => exact h

end CslibFrontierTests.WordRAMBitVecPilot.Pilot1_FusionCompress
