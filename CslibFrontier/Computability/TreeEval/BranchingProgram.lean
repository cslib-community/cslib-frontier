/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.MultiOutput
public import CslibFrontier.Computability.TreeEval.Encoding
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Pebbling.BinaryTree
import CslibFrontier.Computability.Pebbling.BranchingProgram
import Mathlib.Data.Fintype.BigOperators

/-!
# The branching-program state bound for binary Tree Evaluation

A coordinate of the input is one `ℓ`-bit word of the existing tree body. Fixed-width
blocking groups the bits without changing the order or contents of the encoded words.

## Main results

* `Cslib.TreeEval.exists_multiOutputBranchingProgram_eval`: for each binary tree height `h`,
  a bound of order `k^(h + 1)` states for alphabets of size `k = 2^ℓ`.

## References

* [Cook, McKenzie, Wehr, Braverman and Santhanam, *Pebbles and branching programs for tree
  evaluation*][CMWBS2012], arXiv:1005.2642v1, Theorem 24, equation (14).
-/

public section

namespace Cslib.TreeEval

open Cslib.BranchingPrograms Cslib.BitString
open MultiOutputBranchingProgram Pebbling

private theorem bodyLength_dvd (ℓ h : ℕ) : ℓ ∣ bodyLength ℓ h := by
  induction h with
  | zero => exact Nat.dvd_refl ℓ
  | succ h ih =>
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (ih.trans (Nat.dvd_mul_left _ _))

private theorem pathOffset_dvd (ℓ h : ℕ) (path : List Bool) : ℓ ∣ pathOffset ℓ h path := by
  induction path generalizing h with
  | nil => simpa only [pathOffset] using Nat.dvd_zero ℓ
  | cons b path ih =>
    cases h with
    | zero => exact Nat.dvd_zero ℓ
    | succ h =>
      refine Nat.dvd_add (Nat.dvd_add (Nat.dvd_mul_left _ _) ?_) (ih h)
      cases b
      · exact Nat.dvd_zero ℓ
      · exact bodyLength_dvd ℓ h

private theorem pathSpan_le (ℓ : ℕ) {h : ℕ} {path : List Bool} (hp : path.length ≤ h) :
    pathOffset ℓ h path + (if path.length < h then tableLength ℓ else ℓ) ≤ bodyLength ℓ h := by
  induction path generalizing h with
  | nil =>
    cases h with
    | zero => simp only [pathOffset, List.length_nil, Nat.lt_irrefl, ite_false, Nat.zero_add,
        bodyLength, Nat.le_refl]
    | succ h =>
      simpa only [pathOffset, List.length_nil, Nat.zero_lt_succ, ite_true, Nat.zero_add] using
        tableLength_le_bodyLength_of_pos (ℓ := ℓ) (Nat.succ_pos h)
  | cons b path ih =>
    cases h with
    | zero => simp at hp
    | succ h =>
      have hrec := ih (Nat.le_of_succ_le_succ hp)
      simp only [pathOffset, bodyLength, List.length_cons, Nat.succ_lt_succ_iff]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;> omega

private def valueAt {ℓ : ℕ} : {h : ℕ} → Ary.Tree 2 ℓ h → List Bool → BitString ℓ
  | _, T, [] => T.eval
  | _, .leaf a, _ :: _ => a
  | _, .node _ c, b :: path => valueAt (c (finTwoEquiv.symm b)) path

private def localOffset {ℓ h : ℕ} (T : Ary.Tree 2 ℓ h) (path : List Bool) : ℕ :=
  pathOffset ℓ h path + if path.length < h then
    (gateIndex fun j => valueAt T (path ++ [finTwoEquiv j])).val * ℓ else 0

private theorem node_values {ℓ h : ℕ} (T : Ary.Tree 2 ℓ h) (path : List Bool)
    (hp : path.length ≤ h) :
    match T.nodeAt (path.map finTwoEquiv.symm) with
    | .none => False
    | .leaf w => path.length = h ∧ valueAt T path = w
    | .gate f => path.length < h ∧
      valueAt T path = f fun j => valueAt T (path ++ [finTwoEquiv j]) := by
  induction T generalizing path with
  | leaf w =>
    cases path with
    | nil => exact ⟨rfl, rfl⟩
    | cons b path => simp at hp
  | node f c ih =>
    cases path with
    | nil =>
      exact ⟨Nat.zero_lt_succ _, congrArg f (funext fun j => by
        simp only [List.nil_append, valueAt, Equiv.symm_apply_apply])⟩
    | cons b path =>
      simpa only [List.map_cons, Ary.Tree.nodeAt_node_cons, List.length_cons,
        Nat.succ_inj, Nat.succ_lt_succ_iff, valueAt, List.cons_append] using
        ih (finTwoEquiv.symm b) path (Nat.le_of_succ_le_succ hp)

private theorem getElem_localOffset {ℓ h : ℕ} (T : Ary.Tree 2 ℓ h) (path : List Bool)
    (hp : path.length ≤ h) (i : Fin ℓ) :
    T.body[localOffset T path + i.val]? = some (valueAt T path i) := by
  have hn := node_values T path hp
  cases he : T.nodeAt (path.map finTwoEquiv.symm) with
  | none =>
    rw [he] at hn
    exact hn.elim
  | leaf a =>
    rw [he] at hn
    obtain ⟨hd, hv⟩ := hn
    simpa only [localOffset, hd, Nat.lt_irrefl, ite_false, Nat.add_zero, hv] using
      T.getElem_body_leaf he i
  | gate f =>
    rw [he] at hn
    obtain ⟨hd, hv⟩ := hn
    rw [localOffset, ite_eq_left hd, Nat.add_assoc, T.getElem_body_gate he, tableBit_gateIndex, hv]
    have hk := (gateIndex fun j => valueAt T (path ++ [finTwoEquiv j])).isLt
    rw [tableLength]
    exact (Nat.add_lt_add_left i.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt hk))

private theorem localOffset_mem {ℓ h : ℕ} (T : Ary.Tree 2 ℓ h) (path : List Bool)
    (hp : path.length ≤ h) : localOffset T path ∈ T.thriftyBitOffsets := by
  induction T generalizing path with
  | leaf a =>
    cases path with
    | nil => exact rfl
    | cons b path => simp at hp
  | node f c ih =>
    cases path with
    | nil =>
      apply Or.inl
      simp only [localOffset, pathOffset, List.length_nil, Nat.zero_lt_succ, ite_true,
        Nat.zero_add, List.nil_append, valueAt, Equiv.symm_apply_apply, Set.mem_singleton_iff]
    | cons b path =>
      have hlen := Nat.le_of_succ_le_succ hp
      cases b
      · refine Or.inr (Or.inl ⟨localOffset (c 0) path, ih 0 path hlen, ?_⟩)
        simp only [localOffset, pathOffset, Bool.false_eq_true, ite_false, Nat.add_zero, valueAt,
          List.length_cons, Nat.succ_lt_succ_iff, List.cons_append, Nat.add_assoc,
          show finTwoEquiv.symm false = 0 from rfl]
      · refine Or.inr (Or.inr ⟨localOffset (c 1) path, ih 1 path hlen, ?_⟩)
        simp only [localOffset, pathOffset, ite_true, valueAt, List.length_cons,
          Nat.succ_lt_succ_iff, List.cons_append, Nat.add_assoc,
          show finTwoEquiv.symm true = 1 from rfl]

private def childWords {ℓ h : ℕ} {v : BinaryTreeVertex h} (hv : v.path.length < h)
    (a : {u // (completeBinaryTree h).Adj u v} → BitString ℓ) : Fin 2 → BitString ℓ :=
  fun b => a ⟨⟨v.path ++ [finTwoEquiv b], by
    simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt hv⟩,
    completeBinaryTree_adj.2 ⟨finTwoEquiv b, rfl⟩⟩

private def queryOffset {ℓ h : ℕ} (v : BinaryTreeVertex h)
    (a : {u // (completeBinaryTree h).Adj u v} → BitString ℓ) : ℕ :=
  pathOffset ℓ h v.path + if hv : v.path.length < h then
    (gateIndex (childWords hv a)).val * ℓ else 0

private theorem queryOffset_dvd {ℓ h : ℕ} (v : BinaryTreeVertex h)
    (a : {u // (completeBinaryTree h).Adj u v} → BitString ℓ) : ℓ ∣ queryOffset v a := by
  unfold queryOffset
  refine Nat.dvd_add (pathOffset_dvd ℓ h v.path) ?_
  split
  · exact Nat.dvd_mul_left _ _
  · exact Nat.dvd_zero _

private theorem queryOffset_add_le {ℓ h : ℕ} (v : BinaryTreeVertex h)
    (a : {u // (completeBinaryTree h).Adj u v} → BitString ℓ) :
    queryOffset v a + ℓ ≤ bodyLength ℓ h := by
  have hspan := pathSpan_le ℓ v.length_le
  unfold queryOffset
  split
  · rename_i hv
    have hk := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt (gateIndex (childWords hv a)).isLt)
    rw [Nat.succ_mul] at hk
    simp only [ite_eq_left hv, tableLength] at hspan
    omega
  · rename_i hv
    simpa only [ite_eq_right hv, Nat.add_zero] using hspan

private def queryWord {ℓ h : ℕ} (hℓ : 0 < ℓ) (v : BinaryTreeVertex h)
    (a : {u // (completeBinaryTree h).Adj u v} → BitString ℓ) : Fin (bodyLength ℓ h / ℓ) :=
  ⟨queryOffset v a / ℓ, by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hℓ).2
    rw [Nat.succ_mul, Nat.div_mul_cancel (queryOffset_dvd v a)]
    exact queryOffset_add_le v a⟩

private theorem queryWord_bitOffset {ℓ h : ℕ} (hℓ : 0 < ℓ) (T : Ary.Tree 2 ℓ h)
    (v : BinaryTreeVertex h) :
    (queryWord hℓ v (fun u => valueAt T u.val.path)).val * ℓ = localOffset T v.path := by
  change queryOffset v _ / ℓ * ℓ = _
  rw [Nat.div_mul_cancel (queryOffset_dvd v _), queryOffset, localOffset]
  by_cases hv : v.path.length < h
  · rw [dite_eq_left hv, ite_eq_left hv]
    rfl
  · rw [dite_eq_right hv, ite_eq_right hv]

/-- Binary Tree Evaluation on `ℓ`-bit words has a deterministic word-query branching program
of size at most `c * (2^ℓ)^(h+1)`, with `c` independent of `ℓ`. The input is the sequence of
words of the existing `Tree.body`, and `h` counts edges, not levels. Every queried word is a leaf
or a gate entry at its actual child values. This is a binary, power-of-two-alphabet form of the
function bound in [CMWBS2012], equation (14). -/
theorem exists_multiOutputBranchingProgram_eval (h : ℕ) :
    ∃ c : ℕ, ∀ ℓ : ℕ,
      ∃ P : MultiOutputBranchingProgram (Fin (bodyLength ℓ h / ℓ)) (BitString ℓ) (BitString ℓ),
        P.size ≤ c * (2 ^ ℓ) ^ (h + 1) ∧ P.HasLabelledSinks ∧
        ∀ T : Ary.Tree 2 ℓ h,
          let x := block (ofList (_ * _) T.body)
          P.eval x = [T.eval] ∧
            ∀ i ∈ P.nodes.queriedCoords x P.start, i.val * ℓ ∈ T.thriftyBitOffsets := by
  have hpebble : BlackPebblable (completeBinaryTree h) (h + 1 + 1) (BinaryTreeVertex.root h) := by
    simpa only [BinaryTreeVertex.root_path, List.length_nil, Nat.sub_zero] using
      blackPebblable_completeBinaryTree (BinaryTreeVertex.root h)
  obtain ⟨ms, C, hm, ht⟩ := hpebble
  refine ⟨ms.length + 1, fun ℓ => ?_⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · let a : BitString 0 := fun i => i.elim0
    let P : MultiOutputBranchingProgram (Fin (bodyLength 0 h / 0)) (BitString 0) (BitString 0) :=
      ⟨Nodes.empty.node (.sink [a]), 0⟩
    have hv (v : Fin P.size) : v = P.start := Subsingleton.elim (α := Fin 1) v P.start
    refine ⟨P, ?_, ⟨?_, ?_⟩, fun T => ?_⟩
    · change 1 ≤ (ms.length + 1) * (2 ^ 0) ^ (h + 1)
      simp only [pow_zero, one_pow, Nat.mul_one]
      omega
    · intro b
      rw [Subsingleton.elim b a]
      exact ⟨P.start, rfl, fun v _ => hv v⟩
    · intro v
      rw [hv v]
      exact ⟨a, rfl⟩
    · exact ⟨congrArg (fun b => [b]) (Subsingleton.elim a T.eval),
        fun i _ => (Nat.not_lt_zero _ (by simpa only [Nat.div_zero] using i.isLt)).elim⟩
  · obtain ⟨P, hsize, -, hsinks, hP⟩ :=
      exists_multiOutputBranchingProgram_of_mTr hm ht (queryWord hℓ)
    refine ⟨P, ?_, hsinks, fun T => ?_⟩
    · have hc : Fintype.card (BitString ℓ) = 2 ^ ℓ := by
        change Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      refine hsize.trans ?_
      rw [hc, Nat.add_mul, Nat.one_mul]
      apply Nat.add_le_add_left
      calc
        2 ^ ℓ = (2 ^ ℓ) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ ℓ) ^ (h + 1) := Nat.pow_le_pow_right (Nat.two_pow_pos ℓ) (by omega)
    · let x := block (ofList (bodyLength ℓ h / ℓ * ℓ) T.body)
      let value (v : BinaryTreeVertex h) := valueAt T v.path
      have heq (v : BinaryTreeVertex h) : value v =
          x (queryWord hℓ v (fun u => value u.val)) := by
        funext i
        change valueAt T v.path i =
          T.body.getD (i.val + ℓ * (queryWord hℓ v (fun u => valueAt T u.val.path)).val) false
        rw [Nat.mul_comm ℓ, Nat.add_comm i.val, queryWord_bitOffset, List.getD_eq_getElem?_getD,
          getElem_localOffset T _ v.length_le]
        rfl
      obtain ⟨he, hq⟩ := hP x value fun v _ => heq v
      refine ⟨he.trans (congrArg (fun b => [b]) ?_), fun i hi => ?_⟩
      · cases T <;> rfl
      · obtain ⟨v, -, rfl⟩ := hq i hi
        rw [queryWord_bitOffset]
        exact localOffset_mem T _ v.length_le

private example {ℓ h : ℕ} (T : Ary.Tree 2 ℓ h) :
    List.ofFn (ofList (bodyLength ℓ h / ℓ * ℓ) T.body) = T.body :=
  ofFn_ofList (T.length_body.trans (Nat.div_mul_cancel (bodyLength_dvd ℓ h)).symm)

private example :
    ∃ P : MultiOutputBranchingProgram (Fin 0) (BitString 0) (BitString 0),
      ∀ T : Ary.Tree 2 0 1, P.eval (fun i => i.elim0) = [T.eval] := by
  obtain ⟨_, h⟩ := exists_multiOutputBranchingProgram_eval 1
  obtain ⟨P, -, -, heval⟩ := h 0
  exact ⟨P, fun T => (congrArg P.eval (Subsingleton.elim _ _)).trans (heval T).1⟩

private example :
    ∃ P : MultiOutputBranchingProgram (Fin 1) (BitString 1) (BitString 1),
      ∀ b : Bool, P.eval (fun _ _ => b) = [fun _ => b] := by
  obtain ⟨_, h⟩ := exists_multiOutputBranchingProgram_eval 0
  obtain ⟨P, -, -, heval⟩ := h 1
  refine ⟨P, fun b => ?_⟩
  have hinput : block (ofList (1 * 1) (Ary.Tree.leaf (d := 2) fun _ : Fin 1 => b).body) =
      fun _ _ => b := by
    cases b <;> decide
  rw [← hinput]
  exact (heval _).1

private example :
    let tree (b : Bool) : Ary.Tree 2 1 1 :=
      .node (fun x _ => x 0 0 && !x 1 0) (fun j => .leaf fun _ => if j = 0 then b else !b)
    ∃ P : MultiOutputBranchingProgram (Fin 6) (BitString 1) (BitString 1),
      ∀ b : Bool, P.eval (block (ofList 6 (tree b).body)) = [fun _ => b] := by
  dsimp only
  obtain ⟨_, h⟩ := exists_multiOutputBranchingProgram_eval 1
  obtain ⟨P, -, -, heval⟩ := h 1
  refine ⟨P, fun b => ?_⟩
  cases b <;> exact (heval _).1

end Cslib.TreeEval
