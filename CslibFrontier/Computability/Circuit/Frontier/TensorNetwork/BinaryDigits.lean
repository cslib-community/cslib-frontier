/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Truncated
public import CslibFrontier.Foundations.Data.Polynomial.BinaryDigits
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Recovering natural tensor contractions from binary-digit polynomials

Replace each natural table entry by the polynomial of its binary digits. Its value at `2` is
the original entry, so evaluating the polynomial contraction at `2` recovers the natural
contraction. The coefficients of a local polynomial sum to at most the bit length of its entry.

If every entry has at most `B` bits, the polynomial contraction has degree at most
`(B - 1) * G.vertices.length` and coefficient sum at most
`2 ^ G.numEdges * B ^ G.vertices.length`. Thus precision
`G.numEdges + G.vertices.length * B.size + 1` suffices to recover every coefficient exactly.
The bounds apply to arbitrary explicit networks, including empty tables and isolated edges.

## Main definitions

* `ExplicitTensorNetwork.binaryEntry`: a table lookup returned as binary-digit coefficients.
* `ExplicitTensorNetwork.binaryDegreeBound`: the total degree bound.
* `ExplicitTensorNetwork.binaryPrecision`: a sufficient coefficient precision.

## Main results

* `ExplicitTensorNetwork.eval_two_polyContraction_binaryEntry`: evaluation recovers contraction.
* `ExplicitTensorNetwork.natDegree_polyContraction_binaryEntry_le`: the degree bound.
* `ExplicitTensorNetwork.eval_one_polyContraction_binaryEntry_le`: the coefficient-sum bound.
* `ExplicitTensorNetwork.eval_one_polyContraction_binaryEntry_le_prod` and
  `ExplicitTensorNetwork.evalCoeffList_truncContraction_localPrecision` use the product
  of local digit masses and the sum of their rounded logarithms (original results).
* `ExplicitTensorNetwork.evalCoeffList_truncContraction_binaryEntry`: exact recovery from the
  truncated contraction at the derived degree and precision.
-/

public section

namespace Cslib.Circuits.Frontier.ExplicitTensorNetwork

open Polynomial DescribedNetwork

/-- The binary digits of a table entry, least significant first, as natural coefficients. -/
@[expose] def binaryEntry (table : List ℕ) (bs : List Bool) : List ℕ :=
  (entry table bs).bits.map Bool.toNat

/-- The coefficient list has exactly the bit length of the entry. -/
@[simp] theorem length_binaryEntry (table : List ℕ) (bs : List Bool) :
    (binaryEntry table bs).length = (entry table bs).size := by
  simp only [binaryEntry, List.length_map, Nat.size_eq_bits_len]

/-- The degree bound when every table entry has at most `B` bits. -/
@[expose] def binaryDegreeBound (B : ℕ) (G : ExplicitTensorNetwork ℕ) : ℕ :=
  (B - 1) * G.vertices.length

/-- A coefficient precision for a network whose entries have at most `B` bits. -/
@[expose] def binaryPrecision (B : ℕ) (G : ExplicitTensorNetwork ℕ) : ℕ :=
  G.numEdges + G.vertices.length * B.size + 1

/-- A table entry satisfies any bit-length bound satisfied by every stored table value. -/
theorem size_entry_le {table : List ℕ} {B : ℕ}
    (h : ∀ n ∈ table, n.size ≤ B) (bs : List Bool) : (entry table bs).size ≤ B := by
  unfold entry
  rcases lt_or_ge (BitString.lsbValue bs) table.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi, Nat.size_zero]
    exact Nat.zero_le _

/-- Evaluation of the binary-digit contraction at `2` is the original natural contraction. -/
@[simp] theorem eval_two_polyContraction_binaryEntry (G : ExplicitTensorNetwork ℕ) :
    (G.polyContraction binaryEntry).eval 2 = G.contraction := by
  change (evalRingHom 2) (DescribedNetwork.contraction
    (fun t bs => binaryDigits (entry t bs)) G) = _
  rw [map_contraction]
  simpa only [coe_evalRingHom, eval_two_binaryDigits] using contraction_entry G

variable {G : ExplicitTensorNetwork ℕ} {B : ℕ}

/-- The degree of the binary-digit contraction is bounded by the entry bit lengths. -/
theorem natDegree_polyContraction_binaryEntry_le
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    (G.polyContraction binaryEntry).natDegree ≤ G.binaryDegreeBound B := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_list_prod_le _).trans ?_
  rw [List.map_map, binaryDegreeBound, mul_comm]
  exact List.sum_map_le_length_mul fun v hv =>
    (natDegree_binaryDigits_le _).trans (Nat.sub_le_sub_right (size_entry_le (h v hv) _) 1)

/-- The coefficient sum uses only the maximum digit mass needed at each vertex.
A zero bound at any vertex makes the whole contraction vanish at one. -/
theorem eval_one_polyContraction_binaryEntry_le_prod
    (b : List ℕ × List ℕ → ℕ)
    (h : ∀ v ∈ G.vertices, ∀ bs, (binaryDigits (entry v.2 bs)).eval 1 ≤ b v) :
    (G.polyContraction binaryEntry).eval 1 ≤ 2 ^ G.numEdges * (G.vertices.map b).prod := by
  change (evalRingHom 1) (DescribedNetwork.contraction
    (fun t bs => binaryDigits (entry t bs)) G) ≤ _
  rw [map_contraction, DescribedNetwork.contraction]
  refine (Finset.sum_le_card_nsmul _ _ (G.vertices.map b).prod fun x _ => ?_).trans_eq ?_
  · exact List.prod_le_prod fun v hv => h v hv _
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]

/-- The coefficient sum is at most the number of edge assignments times `B` per vertex. -/
theorem eval_one_polyContraction_binaryEntry_le
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    (G.polyContraction binaryEntry).eval 1 ≤ 2 ^ G.numEdges * B ^ G.vertices.length := by
  simpa only [List.map_const', List.prod_replicate] using
    (eval_one_polyContraction_binaryEntry_le_prod (G := G) (fun _ => B) fun v hv bs =>
      (eval_one_binaryDigits_le _).trans (size_entry_le (h v hv) bs))

/-- The derived precision strictly exceeds every coefficient of the polynomial contraction. -/
theorem eval_one_polyContraction_binaryEntry_lt_two_pow
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    (G.polyContraction binaryEntry).eval 1 < 2 ^ G.binaryPrecision B := by
  calc (G.polyContraction binaryEntry).eval 1
      ≤ 2 ^ G.numEdges * B ^ G.vertices.length := eval_one_polyContraction_binaryEntry_le h
    _ ≤ 2 ^ G.numEdges * (2 ^ B.size) ^ G.vertices.length :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self B).le _)
    _ = 2 ^ (G.numEdges + G.vertices.length * B.size) := by
      rw [← pow_mul, mul_comm B.size, ← pow_add]
    _ < 2 ^ G.binaryPrecision B := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- The truncated contraction at the derived parameters recovers the whole polynomial. -/
theorem ofCoeffList_truncContraction_binaryEntry
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    ofCoeffList (G.truncContraction binaryEntry (G.binaryPrecision B)
      (G.binaryDegreeBound B + 1)) = G.polyContraction binaryEntry :=
  ofCoeffList_coeffsBelow_mod
    (Nat.lt_succ_of_le (natDegree_polyContraction_binaryEntry_le h))
    (eval_one_polyContraction_binaryEntry_lt_two_pow h)

/-- Exact natural contraction by Horner evaluation of the recovered coefficient residues. -/
theorem evalCoeffList_truncContraction_binaryEntry
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    evalCoeffList 2 (G.truncContraction binaryEntry (G.binaryPrecision B)
      (G.binaryDegreeBound B + 1)) = G.contraction := by
  rw [← eval_ofCoeffList, ofCoeffList_truncContraction_binaryEntry h,
    eval_two_polyContraction_binaryEntry]

/-- Maximum population count among the stored entries. Evaluation at one sums the binary
digits. An empty table, like an all-zero table, has maximum zero. -/
@[expose] noncomputable def tablePopcount (table : List ℕ) : ℕ :=
  table.toFinset.sup fun n => (binaryDigits n).eval 1

/-- Local precision charges one rounded logarithm per vertex. A zero table contributes
zero to the sum since it already annihilates the product. -/
@[expose] noncomputable def localPrecision (G : ExplicitTensorNetwork ℕ) : ℕ :=
  G.numEdges + (G.vertices.map fun v => Nat.clog 2 (tablePopcount v.2)).sum + 1

/-- Exact reconstruction using the entry length for the truncation order and each
table's maximum population count for coefficient precision. -/
theorem evalCoeffList_truncContraction_localPrecision
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    evalCoeffList 2 (G.truncContraction binaryEntry G.localPrecision
      (G.binaryDegreeBound B + 1)) = G.contraction := by
  let b (v : List ℕ × List ℕ) := tablePopcount v.2
  have hmass (v) (_ : v ∈ G.vertices) (bs) :
      (binaryDigits (entry v.2 bs)).eval 1 ≤ b v := by
    unfold entry
    rcases lt_or_ge (BitString.lsbValue bs) v.2.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact Finset.le_sup (f := fun n => (binaryDigits n).eval 1)
        (List.mem_toFinset.mpr (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ hi]
      exact (eval_one_binaryDigits_le 0).trans (by simp)
  have hprod : (G.vertices.map b).prod ≤
      2 ^ (G.vertices.map fun v => Nat.clog 2 (b v)).sum := by
    rw [← Fin.prod_univ_fun_getElem, ← Fin.sum_univ_fun_getElem,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun _ _ => Nat.le_pow_clog (by decide : 1 < 2) _
  have heval : (G.polyContraction binaryEntry).eval 1 < 2 ^ G.localPrecision := by
    refine (eval_one_polyContraction_binaryEntry_le_prod b hmass).trans_lt ?_
    refine (Nat.mul_le_mul_left _ hprod).trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [← eval_ofCoeffList, ofCoeffList_coeffsBelow_mod
    (Nat.lt_succ_of_le (natDegree_polyContraction_binaryEntry_le h)) heval,
    eval_two_polyContraction_binaryEntry]

end Cslib.Circuits.Frontier.ExplicitTensorNetwork
