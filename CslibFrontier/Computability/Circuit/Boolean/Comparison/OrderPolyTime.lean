/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Native generation of word comparison

A unary-width loop emits the existing linear-size word comparator, including all gates and
output references. This construction is shared by threshold circuits and support sampling.

## Main results

* `Cslib.Circuits.Boolean.computableInPolyTime_leCircuit`: native generation of `leCircuit`.

This certificate was extracted unchanged from the threshold compiler; it concerns uniform
construction, not the static description size or execution time of an offline compiler.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

private def comparisonStepCode (w : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  compCode (w + 1 + (w + 1)) leStep.code
    (appendCode (w + 1 + (w + 1))
      (compCode (w + 1 + (w + 1)) c
        ([], (List.range (w + w)).map (fun i => if i < w then i else i + 1)))
      ([], [w, w + 1 + w]))

private theorem comparisonStepCode_eq (w : ℕ) :
    comparisonStepCode w (leCircuit w).code = (leCircuit (w + 1)).code := by
  have hl (i : Fin (w + w)) :
      (lowBits w i).val = if i.val < w then i.val else i.val + 1 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [lowBits, i.isLt]
    · simp only [lowBits, Fin.append_right, Fin.val_natAdd, Fin.val_castSucc]
      split_ifs <;> omega
  rw [leCircuit, ← compCode_code, ← appendCode_code, ← compCode_code,
    Circuit.code_wiring_eq_map (σ := signature) (g := fun i => if i < w then i else i + 1) hl]
  simp [comparisonStepCode, Circuit.code_wiring, topBits]

private theorem comparisonStepCode_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => comparisonStepCode p.1 p.2)
      (encProd encUnary encCode) encCode := by
  have hn : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.1 + 1 + (p.1 + 1))
      (encProd encUnary encCode) encNat := by polytime
  exact computableInPolyTime_compCode hn (by polytime)
    (computableInPolyTime_appendCode hn
      (computableInPolyTime_compCode hn (by polytime) (by polytime)) (by polytime))

/-- Generate the existing comparator's complete circuit code from unary word width. -/
theorem computableInPolyTime_leCircuit :
    ComputableInPolyTime (fun w => (leCircuit w).code) encUnary encCode := by
  let stateEnc := encProd encUnary encCode
  let init : ℕ × (List (Op × List ℕ) × List ℕ) := (0, ([(.const true, [])], [0]))
  let next (state : ℕ × (List (Op × List ℕ) × List ℕ)) :=
    (state.1 + 1, comparisonStepCode state.1 state.2)
  have hn : ComputableInPolyTime next stateEnc stateEnc := by
    have := comparisonStepCode_polyTime
    polytime [next]
  have heq (i : ℕ) : next^[i] init = (i, (leCircuit i).code) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [next, comparisonStepCode_eq]
  let bound (w : ℕ) := 1000 * (w + 1) ^ 2
  have hb : PolyBounded (fun w => (encUnary w).length) bound :=
    polyBounded (by polytime [bound])
  have h := iterateWith (encPar := encUnary) (encState := stateEnc) (par := fun _ : ℕ => 0)
    (count := fun w => w) (init := fun _ => init) (step := fun _ => next)
    (by polytime) (by polytime) (by polytime) (by polytime) hb (fun w i hi => by
      rw [heq]
      have hc := length_encCode_le (leCircuit i)
      rw [size_leCircuit] at hc
      change (encProd encUnary encCode (i, (leCircuit i).code)).length ≤ _
      rw [length_encProd]
      simp only [encUnary_apply, List.length_replicate]
      dsimp only [bound]
      nlinarith [Nat.pow_le_pow_left hi 2])
  simpa only [Function.comp_def, heq] using h.snd'

/-- `@[fun_prop]` rule for `leCircuit` in typed circuit compositions. -/
@[fun_prop] theorem computableCircuitCode_leCircuit {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} (hw : ComputableInPolyTime w enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => leCircuit (w a)) enc encOp :=
  Circuit.computableCircuitCode_of_computableInPolyTime
    (computableInPolyTime_leCircuit.comp hw)

end Cslib.Circuits.Boolean
