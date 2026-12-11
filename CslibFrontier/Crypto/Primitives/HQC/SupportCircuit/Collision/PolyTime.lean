/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.HQC.SupportCircuit.Collision
public import CslibFrontier.Computability.Circuit.Boolean.Comparison.OrderPolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Comparison.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Native generation of collision correction

The generator composes the existing comparator, mux and constant-word constructors. Its raw
code agrees with the complete typed circuit, including zero-width words and truncated offsets.

## Main definitions

* `Cslib.Crypto.HQC.collisionStepCode`: complete emitted collision-correction code.

## Main results

* `Cslib.Crypto.HQC.collisionStepCode_eq_code`: exact typed/raw code agreement.
* `Cslib.Crypto.HQC.computableInPolyTime_collisionStepCircuit`: native uniform construction.

These are original compiler certificates. Offline generator time and static generator program
size are separate from the construction-derived circuit execution costs.
-/

public section

namespace Cslib.Crypto.HQC

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-- Emit both comparisons, their conjunction, the offset word and the selecting multiplexer. -/
@[expose] def collisionStepCode (bits offset : ℕ) : List (Op × List ℕ) × List ℕ :=
  compCode (bits + bits) (muxCircuit bits).code
    (appendCode (bits + bits)
      (compCode (bits + bits) ([(.and, [0, 1])], [2])
        (appendCode (bits + bits) (leCircuit bits).code
          (compCode (bits + bits) (leCircuit bits).code
            ([], (List.range (bits + bits)).map
              (fun i => if i < bits then bits + i else i - bits)))))
      (appendCode (bits + bits) (wordConstCode (bits + bits) bits offset)
        ([], List.range bits)))

/-- Every emitted instruction and output reference agrees with the typed construction. -/
theorem collisionStepCode_eq_code (bits offset : ℕ) :
    collisionStepCode bits offset = (collisionStepCircuit bits offset).code := by
  have hs : (Circuit.wiring signature
      (Fin.append (Fin.natAdd bits) (Fin.castAdd bits))).code =
      ([], (List.range (bits + bits)).map
        (fun i => if i < bits then bits + i else i - bits)) := by
    apply Circuit.code_wiring_eq_map
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Fin.val_natAdd, Fin.val_castAdd, ite_eq_left j.isLt]
    · simp only [Fin.append_right, Fin.val_natAdd, Fin.val_castAdd]
      rw [ite_eq_right (by omega)]
      omega
  have hp : (Circuit.wiring signature (Fin.castAdd bits : Fin bits → Fin (bits + bits))).code =
      ([], List.range bits) := by
    simpa using Circuit.code_wiring_eq_map (σ := signature)
      (f := (Fin.castAdd bits : Fin bits → Fin (bits + bits))) (g := id) (fun _ => rfl)
  rw [collisionStepCode, ← hs, ← hp, wordConstCode_eq_bits]
  change compCode (bits + bits) (muxCircuit bits).code
    (appendCode (bits + bits)
      (compCode (bits + bits) (Circuit.oneGate (σ := signature) Op.and (id : Fin 2 → Fin 2)).code
        (appendCode (bits + bits) (leCircuit bits).code
          (compCode (bits + bits) (leCircuit bits).code _))) _) = _
  simp only [compCode_code, appendCode_code]
  rfl

attribute [local fun_prop] computableInPolyTime_wordConstCode

/-- The whole collision step is generated natively in polynomial time from unary parameters. -/
@[fun_prop] theorem computableInPolyTime_collisionStepCircuit {α : Type}
    {enc : α ↪ List Bool} {bits offset : α → ℕ}
    (hb : ComputableInPolyTime bits enc encUnary)
    (ho : ComputableInPolyTime offset enc encUnary) :
    ComputableInPolyTime (fun a => (collisionStepCircuit (bits a) (offset a)).code)
      enc encCode := by
  have _ : ComputableInPolyTime (fun a => (leCircuit (bits a)).code) enc encCode :=
    computableInPolyTime_leCircuit.comp hb
  have _ : ComputableInPolyTime (fun a => (muxCircuit (bits a)).code) enc encCode :=
    computableInPolyTime_muxCircuit.comp hb
  have _ : ComputableInPolyTime (fun a => List.range (bits a)) enc (encList encNat) :=
    (ComputableInPolyTime.range.comp hb).reencodeList ComputableInPolyTime.unary_to_binary
  have _ : ComputableInPolyTime
      (fun a => (([] : List (Op × List ℕ)), (List.range (bits a + bits a)).map
        (fun i => if i < bits a then bits a + i else i - bits a))) enc encCode := by
    realize_ppt
  simp only [← collisionStepCode_eq_code, collisionStepCode]
  fun_prop

end Cslib.Crypto.HQC
