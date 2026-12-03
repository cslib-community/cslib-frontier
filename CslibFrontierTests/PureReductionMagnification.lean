/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Boolean.Oracle.BalancedFormula
import CslibFrontier.Computability.Circuit.Boolean.Oracle.WordProblem

/-!
# Tests: balanced formulas, word problems and pure oracle circuits

The encodings behind the `[AK10]` local classes are not vacuous: the order of the labels of a
balanced formula differs from the order by levels, each of the problems has members and
non-members of the same length, a letter in the wrong place or outside the code is rejected, the
word problem over `S₅` sees the order of its factors, and the size of a pure oracle circuit counts
wires.
-/

namespace CslibFrontierTests.PureReductionMagnification

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.BalancedFormula

/-! ### The order of the labels -/

example : labelOrder 2 = [[], [false], [true]] := by
  simp [labelOrder, paths]

example : labelOrder 3 = [[], [false], [true], [false, false], [false, true], [true, false],
    [true, true]] := by
  simp [labelOrder, paths]

/-- At depth four the subtrees of depth two hanging below the top come one after another. -/
example : labelOrder 4 = [[], [false], [true],
    [false, false], [false, false, false], [false, false, true],
    [false, true], [false, true, false], [false, true, true],
    [true, false], [true, false, false], [true, false, true],
    [true, true], [true, true, false], [true, true, true]] := by
  simp [labelOrder, paths]

/-! ### Balanced formula evaluation -/

/-- AND at the root, OR on the left and XOR on the right. -/
private def ops : List Bool → Connective
  | [] => .and
  | false :: _ => .or
  | true :: _ => .xor

/-- The four leaves of a tree of depth two, from left to right. -/
private def leaves (a b c d : Bool) : List Bool → Bool
  | [false, false] => a
  | [false, true] => b
  | [true, false] => c
  | [true, true] => d
  | _ => false

/-- `(0 ∨ 1) ∧ (1 ⊕ 0)` is true. -/
example : word 2 ops (leaves false true true false) ∈ balancedFormulaEvaluation :=
  word_mem_iff.2 (by simp [Connective.eval, ops, leaves])

/-- `(0 ∨ 1) ∧ (1 ⊕ 1)` is false. -/
example : word 2 ops (leaves false true true true) ∉ balancedFormulaEvaluation := fun h => by
  simpa [Connective.eval, ops, leaves] using word_mem_iff.1 h

/-- The letter of AND in the place of a leaf is rejected. -/
example : [false, true, false, true, false, false, false, true, false] ∉
    balancedFormulaEvaluation := by
  rw [mem_balancedFormulaEvaluation_iff (d := 1) rfl]
  rintro ⟨op, leaf, h, -⟩
  have h2 := (exists_ofFn_eq_word_iff (d := 1)
    ![false, true, false, true, false, false, false, true, false]).1 ⟨op, leaf, h⟩ ⟨2, by decide⟩
  rw [ite_eq_right (by decide)] at h2
  exact absurd h2 (by decide)

/-- Three set bits are not the letter of a connective. -/
example : [true, true, true, true, false, false, true, false, false] ∉
    balancedFormulaEvaluation := by
  rw [mem_balancedFormulaEvaluation_iff (d := 1) rfl]
  rintro ⟨op, leaf, h, -⟩
  have h0 := (exists_ofFn_eq_word_iff (d := 1)
    ![true, true, true, true, false, false, true, false, false]).1 ⟨op, leaf, h⟩ ⟨0, by decide⟩
  rw [ite_eq_left (by decide)] at h0
  obtain ⟨c, hc⟩ := h0
  cases c <;> exact absurd hc (by decide)

/-- A single bit is not a word: the words of depth zero are letters of three bits. -/
example : [true] ∉ balancedFormulaEvaluation := fun h => by
  obtain ⟨d, hd⟩ := exists_length_of_mem_balancedFormulaEvaluation h
  rw [List.length_singleton] at hd
  omega

/-! ### The word problem over `S₅` and connectivity in graphs of width five -/

/-- The product of two transpositions, in this order, is a member. -/
example : permWord [Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 1 2] ∈
    wordProblemS5 :=
  (permWord_cons_mem_wordProblemS5_iff _ _).2 (by simp)

/-- Their product in the other order is not. -/
example : permWord [Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 1 2] ∉
    wordProblemS5 := fun h =>
  absurd ((permWord_cons_mem_wordProblemS5_iff _ _).1 h) (by decide)

/-- A letter that is not a permutation matrix is rejected. -/
example : List.replicate 25 false ∉ wordProblemS5 := by
  rw [mem_wordProblemS5_iff]
  rintro ⟨ms, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_replicate, permWord, length_matrixWord, List.length_map,
    List.length_cons] at hlen
  obtain rfl : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact absurd h (by decide)

/-- The empty graph word connects exactly a vertex to itself. -/
example (s t : Fin 5) : [] ∈ w5STConn s t ↔ s = t :=
  (matrixWord_mem_w5STConn_iff s t []).trans (by simp)

/-- The graph with the single edge from `a` to `b` between two layers. -/
private def edge (a b : Fin 5) : Matrix (Fin 5) (Fin 5) Bool :=
  Matrix.of fun i j => decide (i = a ∧ j = b)

/-- The edge `0 → 1` followed by the edge `1 → 2` connects `0` to `2`. -/
example : matrixWord [edge 0 1, edge 1 2] ∈ w5STConn 0 2 :=
  (matrixWord_mem_w5STConn_iff _ _ _).2 (by decide)

/-- The same edges in the other order do not. -/
example : matrixWord [edge 1 2, edge 0 1] ∉ w5STConn 0 2 := fun h =>
  absurd ((matrixWord_mem_w5STConn_iff _ _ _).1 h) (by decide)

/-- Asking for entry `(0, 2)` of the product of the two edges gives a set bit. -/
example : List.ofFn (fun i => decide (i = finProdFinEquiv ((0 : Fin 5), (2 : Fin 5)))) ++
    matrixWord [edge 0 1, edge 1 2] ∈ w5STConnBits :=
  (ofFn_append_mem_w5STConnBits_iff _ _ _).2
    ((matrixWord_mem_w5STConn_iff _ _ _).2 (by decide))

/-- Asking for entry `(0, 1)` of the same product gives a bit that is not set. -/
example : List.ofFn (fun i => decide (i = finProdFinEquiv ((0 : Fin 5), (1 : Fin 5)))) ++
    matrixWord [edge 0 1, edge 1 2] ∉ w5STConnBits := fun h =>
  absurd ((matrixWord_mem_w5STConn_iff _ _ _).1 ((ofFn_append_mem_w5STConnBits_iff _ _ _).1 h))
    (by decide)

/-! ### The measures of pure oracle circuits -/

/-- One oracle gate reading three inputs has size three, its number of wires, and one query. -/
private def oneQuery : (pureOracleModel 1).Device 3 :=
  ⟨Circuit.oneGate (σ := oracleSignature) (.query 3) id, (Circuit.depth_oneGate _ _).le⟩

example : (pureOracleModel 1).size oneQuery = 3 :=
  Circuit.cost_program_oneGate (σ := oracleSignature) (.query 3) id OracleOp.arity

example : (pureOracleModel 1).queryCount oneQuery = 1 :=
  Circuit.cost_program_oneGate (σ := oracleSignature) (.query 3) id OracleOp.queryWeight

/-! ### The range `β ≥ 1` -/

/-- At `β = 1`, one oracle gate on all `n` bits decides connectivity, with `n` wires. -/
example : LocalPureClass 1 (fun _ => 1) (fun n => n) (fun _ => 1) (fun n => n)
    (w5STConn 0 2) (w5STConn 0 2)ᶜ := by
  simpa using localPureClass_w5STConn_of_one_le 0 2 le_rfl

end CslibFrontierTests.PureReductionMagnification
