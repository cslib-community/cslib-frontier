/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time circuit depths

The raw depth computation uses binary wire indices, unary input count, and unary computed
depths. A prefix of `k` gates has `n + k` depth entries, all at most `k`, so its full framed
encoding has length at most `(n + k) * (2 * k + 1)`. This bound also holds on malformed code:
missing arguments and unavailable wires read zero. Binary lookups cap the index before
converting it to unary, so a large invalid index is charged only its binary encoded length.

## Main results

* `Cslib.Circuits.Boolean.computableInPolyTime_wireDepthsCode`: compute the entire table.
* `Cslib.Circuits.Boolean.computableInPolyTime_depthCode`: compute the maximum depth of
  the designated outputs, including their binary lookups.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

private def gateDepth : Op × ℕ × ℕ → ℕ
  | (.const _, _, _) => 1
  | (.not, a, _) => a + 1
  | (.and, a, b) | (.or, a, b) => max a b + 1

private theorem depthInterpretation_eq_gateDepth (op : Op) (f : ℕ → ℕ) :
    (depthInterpretation (σ := signature) 1 op fun a => f a) = gateDepth (op, f 0, f 1) := by
  cases op <;> simp [depthInterpretation, gateDepth, Fin.foldl_succ]

private theorem computableInPolyTime_gateDepth :
    ComputableInPolyTime gateDepth (encProd encOp (encProd encUnary encUnary))
      encUnary := by
  have _ : ComputableInPolyTime (fun op : Op => match op with | .const _ => true | _ => false)
      encOp encBool := of_finite _
  have _ : ComputableInPolyTime (fun op : Op => match op with | .not => true | _ => false)
      encOp encBool := of_finite _
  exact (by polytime : ComputableInPolyTime (fun p : Op × ℕ × ℕ =>
    if (match p.1 with | .const _ => true | _ => false) then 1
    else if (match p.1 with | .not => true | _ => false) then p.2.1 + 1
    else max p.2.1 p.2.2 + 1) (encProd encOp (encProd encUnary encUnary)) encUnary).of_enc_eq
    fun ⟨op, _, _⟩ => by cases op <;> rfl

private theorem computableInPolyTime_depthStep :
    ComputableInPolyTime (fun p : List ℕ × (Op × List ℕ) =>
      p.1 ++ [depthInterpretation (σ := signature) 1 p.2.1 fun a =>
        p.2.2[a.val]?.elim 0 (p.1.getD · 0)])
      (encProd (encList encUnary) encGate) (encList encUnary) := by
  have hargs (i : ℕ) : ComputableInPolyTime (fun p : List ℕ × (Op × List ℕ) =>
      p.2.2[i]?.elim 0 (p.1.getD · 0)) (encProd (encList encUnary) encGate) encUnary :=
    optionElimWithInput (getElem? (snd _ _).snd' (const i)) (const 0)
      (listGetD_binary 0 (fst _ _).fst' (snd _ _))
  have hvalue := computableInPolyTime_gateDepth.comp
    ((snd (encList encUnary) encGate).fst'.prod ((hargs 0).prod (hargs 1)))
  convert listAppend' (fst (encList encUnary) encGate) (cons' hvalue (const [])) using 1
  funext p
  rw [depthInterpretation_eq_gateDepth p.2.1 (fun i => p.2.2[i]?.elim 0 (p.1.getD · 0))]
  rfl

/-- Compute all wire depths, charging every unary depth and list delimiter. The gate code may
be malformed, and its wire indices retain their binary encoding. -/
@[fun_prop]
theorem computableInPolyTime_wireDepthsCode {α : Type} {input : α ↪ List Bool}
    {inputCount : α → ℕ} {gates : α → List (Op × List ℕ)}
    (hn : ComputableInPolyTime inputCount input encUnary)
    (hgates : ComputableInPolyTime gates input (encList encGate)) :
    ComputableInPolyTime (fun a => wireDepthsCode (inputCount a) (gates a))
      input (encList encUnary) := by
  -- Not referenced by name: `growth_poly` below reads it from the context.
  have hcount : ComputableInPolyTime (fun a => (gates a).length) input encUnary := by polytime
  apply foldl' hgates (by polytime) computableInPolyTime_depthStep
    (B := fun a => (inputCount a + (gates a).length) * (2 * (gates a).length + 1)) (by growth_poly)
  intro a i hi
  change (encList encUnary (wireDepthsCode (inputCount a) ((gates a).take i))).length ≤
    (inputCount a + (gates a).length) * (2 * (gates a).length + 1)
  refine (length_encList_le encUnary _ (b := (gates a).length) fun value hvalue => ?_).trans ?_
  · simpa only [encUnary_apply, List.length_replicate] using
      (wireDepthsCode_le _ _ value hvalue).trans ((List.length_take_le _ _).trans hi)
  · rw [length_wireDepthsCode]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ((List.length_take_le _ _).trans hi) _)

/-- Compute the designated-output maximum. Both construction of the table and every binary
output lookup are charged; no validity or promised-depth hypothesis is needed. -/
@[fun_prop]
theorem computableInPolyTime_depthCode {α : Type} {input : α ↪ List Bool}
    {inputCount : α → ℕ} {code : α → List (Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime inputCount input encUnary)
    (hcode : ComputableInPolyTime code input encCode) :
    ComputableInPolyTime (fun a => depthCode (inputCount a) (code a)) input encUnary := by
  -- Not referenced by name: `growth_poly` below reads it from the context.
  have hcount : ComputableInPolyTime (fun a => (code a).1.length) input encUnary := by polytime
  have _ := listGetD_binary (encA := encUnary) 0
    (fst (encProd (encList encUnary) encUnary) encNat).fst' (snd _ _)
  exact foldlWith_of_bounded_growth (encA := encNat) (encB := encUnary) (encP := encList encUnary)
    (par := fun a => wireDepthsCode (inputCount a) (code a).1)
    (step := fun table depth i => max depth (table.getD i 0))
    (growth := fun a => (code a).1.length)
    (by polytime) hcode.snd' (const 0) (by polytime) (by growth_poly)
    (fun a state value _ => by
      simp only [encUnary_apply, List.length_replicate]
      have h := getD_wireDepthsCode_le (inputCount a) (code a).1 value
      omega)

end Cslib.Circuits.Boolean
