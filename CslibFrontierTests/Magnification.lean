/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.MCSP.Magnification
import CslibFrontier.Computability.MCSP.Magnification.MergeTree
import CslibFrontier.Computability.MCSP.Magnification.MergeTree.Circuit
import CslibFrontier.Computability.MCSP.Magnification.MergeTree.Locality

/-!
# Tests for Hardness Magnification via Circuit-Min-Merge and the Merge Tree
-/

namespace Cslib.MCSP.Tests.Magnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP Turing.MultiTapeTM

-- The projection `x ↦ x 0` on 1 input has circuit complexity 0.
example : List.ofFn (truthTable 1 (fun x : BitString 1 => x 0)) ∈ GapMCSP.yesSet (fun _ => 0) ∧
    (GapMCSP.yesSet (fun _ => 0)).slice (2 ^ 1)
      (truthTable 1 (fun x : BitString 1 => x 0)) = true :=
  ⟨by rw [GapMCSP.ofFn_mem_yesSet_iff, Equiv.symm_apply_apply, complexity_single_proj],
   by rw [GapMCSP.slice_yesSet_eq_true_iff, Equiv.symm_apply_apply, complexity_single_proj]⟩

example : validCertificate 1 0 [false] = true ∧
    evalCertificate 1 0 [false] [false] = false ∧
    evalCertificate 1 0 [false] [true] = true ∧
    agreesOnPoint 2 0 [true] [false, false] [false, false] [false, false] [true, false] =
      true := by
  decide

-- Concrete yes-instance of `CircuitMinMergeLanguage` at `n = 1, s = 0, p = [], j = 0`.
example : (⟨⟨1, 0, [], 0⟩, [true, false, true, false]⟩ : MergeInput) ∈
    CircuitMinMergeLanguage := by
  refine ⟨rfl, rfl, [false], ⟨⟨rfl, by decide, fun x hx => ?_⟩, fun w' hw' hmerged => ?_⟩, rfl⟩
  · rcases List.length_eq_one_iff.1 hx with ⟨b, rfl⟩
    cases b <;> decide
  · rcases List.length_eq_one_iff.1 hw' with ⟨b, rfl⟩
    cases b <;> decide

-- Concrete no-instance at `j = 1` (unique valid certificate `[false]` has bit 0 equal to `false`).
example : (⟨⟨1, 0, [], 1⟩, [true, false, true, false]⟩ : MergeInput) ∉
    CircuitMinMergeLanguage := by
  rintro ⟨_, _, w, ⟨⟨hwlen, hvalid, _⟩, _⟩, hbit⟩
  rcases List.length_eq_one_iff.1 hwlen with ⟨b, rfl⟩
  cases b
  · exact Bool.false_ne_true hbit
  · exact Bool.false_ne_true hvalid

-- Concrete no-instance when a child validity bit is `false`.
example : (⟨⟨1, 0, [], 0⟩, [false, false, true, false]⟩ : MergeInput) ∉
    CircuitMinMergeLanguage := by
  rintro ⟨hok₀, _⟩
  exact Bool.false_ne_true hok₀

example : ComputableInPolyTime
    (fun a : MergeInput =>
      MergeInput.mk
        (MergeHeader.mk a.header.arity a.header.size a.header.subcube a.header.bitIndex)
        a.childStates)
    encMerge encMerge := by
  fun_prop

end Cslib.MCSP.Tests.Magnification

namespace CslibFrontierTests.MagnificationMergeTree

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.MCSP.MergeTree

-- The one-node tree: a root leaf query on the whole truth table decides `MCSP[s]`.
example (s : ℕ → ℕ) (n : ℕ) (T : BitString (2 ^ n)) :
    encQuery (Query.ofNode n (s n) [] n true 0 (List.ofFn T)) ∈ oracle ↔
      (GapMCSP.yesSet s).slice (2 ^ n) T = true :=
  encQuery_ofNode_nil_mem_oracle_iff_leaf s T fun e => by simp

-- Node-query header length does not depend on the requested bit.
example (n s : ℕ) (p : List Bool) (k : ℕ) (leaf : Bool) (j j' : Fin (stateWidth n s))
    (v : List Bool) :
    (encQuery (Query.ofNode n s p k leaf j v)).length =
      (encQuery (Query.ofNode n s p k leaf j' v)).length := by
  rw [encQuery_ofNode, encQuery_ofNode _ _ _ _ _ j', List.length_append, List.length_append,
    length_encQuery_ofNode _ _ _ _ _ j.isLt.le, length_encQuery_ofNode _ _ _ _ _ j'.isLt.le]

-- Queries for different arities are distinct words.
example : encQuery (Query.ofNode 1 0 [] 0 true 0 []) ≠ encQuery (Query.ofNode 2 0 [] 0 true 0 []) :=
  fun h => by simpa [Query.ofNode] using congrArg Query.arity (encQuery.injective h)

-- Zero-level and one-level merge-tree circuit costs.
example (s : ℕ → ℕ) (n k : ℕ) (T : BitString (2 ^ n)) :
    (circuit n (s n) k 0).eval (oracleInterpretation oracle) T 0 =
        (GapMCSP.yesSet s).slice (2 ^ n) T ∧
      (circuit n (s n) k 0).program.cost OracleOp.queryWeight = 1 ∧
      (circuit n (s n) k 1).program.cost OracleOp.queryWeight = 1 + stateWidth n (s n) * 2 ^ k :=
  ⟨eval_circuit s (by simp) T, by simp [cost_program_circuit], by simp [cost_program_circuit]⟩

-- Concrete `[MMW19]` level counts and locality parameters.
example :
    mmwLevels 12 4 = 3 ∧
    mmwLevels 16 16 = 1 ∧
    128 * 16 / (Nat.log 2 16 + 2) + 1 = 342 ∧
    12 * (Nat.log 2 16 + 2) ^ 4 = 15552 ∧
    Nat.log 2 16 / Nat.log 2 (Nat.log 2 16 + 2) + 1 = 3 ∧
    129 * 16 / (Nat.log 2 16 + 2) + 3 = 347 := by
  have h4 : Nat.log 2 4 = 2 := by
    rw [show 4 = 2 ^ 2 by rfl, Nat.log_pow (by norm_num)]
  have h16 : Nat.log 2 16 = 4 := by
    rw [show 16 = 2 ^ 4 by rfl, Nat.log_pow (by norm_num)]
  have h6 : Nat.log 2 6 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  simp [mmwLevels, h4, h16, h6]

example :
    LocalCircuitClass (fun m => 128 * m / (Nat.log 2 m + 2) + 1)
      (fun m => 12 * (Nat.log 2 m + 2) ^ 4)
      (fun m => Nat.log 2 m / Nat.log 2 (Nat.log 2 m + 2) + 1)
      (fun m => 129 * m / (Nat.log 2 m + 2) + 3)
      (GapMCSP.yesSet (· + 2)) (GapMCSP.noSet (· + 2)) :=
  localCircuitClass_MCSP (s := (· + 2)) (fun _ => by omega) (fun _ => by omega)

end CslibFrontierTests.MagnificationMergeTree
