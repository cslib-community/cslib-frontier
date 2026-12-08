/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CoefficientCount

/-!
# Checking ordered parse records

The verifier maintains the required degrees and gate slots of the nodes still to be read.
It consumes one preorder record per transition. A valid leaf removes the next required
node. A valid branch replaces that node with its left and right children. For a single root
whose degree is at most the table's degree bound, complete accepted streams are exactly its
parse choices' preorder words. This gives the ordered record check used in Lemma 16.2.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.PendingNode`: the degree and gate slot of an unread node.
* `Cslib.Circuits.Arithmetic.ParseTable.scan`: check records and return the pending stack.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.scan_eq_some_nil_iff`: the checker accepts exactly the
  complete preorder words.
* `Cslib.Circuits.Arithmetic.ParseTable.scan_preorder`: a complete subtree consumes its own
  records and leaves later siblings and records available to the surrounding scan.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

variable {m s n : ℕ}

/-- The expected degree and gate slot for one unread node of a parse tree. -/
structure PendingNode (s : ℕ) where
  /-- The required degree of the subtree rooted at this node. -/
  degree : ℕ
  /-- The gate slot of this node in the parse table. -/
  gate : Fin (s + 1)
deriving DecidableEq

/-- Check a stream of records against the pending nodes. Return the remaining stack
after consuming the whole stream, or fail at the first invalid record. -/
@[expose] def scan : List (PendingNode s) → List (Param m s n) → Option (List (PendingNode s))
  | todo, [] => some todo
  | [], _ :: _ => none
  | ⟨d, g⟩ :: todo, .inl (a, _) :: tail =>
      if d = 1 ∧ a = g then scan todo tail else none
  | ⟨d, g⟩ :: todo, .inr (a, k, e, l, r) :: tail =>
      if a = g ∧ k.val = d ∧ 0 < e.val ∧ e.val < d then
        scan (⟨e.val, l⟩ :: ⟨d - e.val, r⟩ :: todo) tail
      else none

/-- A valid subtree consumes precisely its own records, independently of the pending
siblings and the records that follow. -/
theorem scan_preorder (d : ℕ) (hd : d ≤ n) (g : Fin (s + 1)) :
    ∀ (t : (derivations m s n d g).Choice) todo tail,
      scan (⟨d, g⟩ :: todo) ((derivations m s n d g).preorder t ++ tail) = scan todo tail := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations]; intro t; exact t.elim
    | 1 =>
      rw [derivations]
      intro t todo tail
      simp [Derivations.leaves, scan]
    | d + 2 =>
      rw [derivations]
      rintro ⟨e, l, r, a, b⟩ todo tail
      have he := e.isLt
      simp only [Derivations.branches, List.cons_append, List.append_assoc, scan,
        deg_val hd, deg_val (show (e : ℕ) + 1 ≤ n by omega)]
      simp only [Nat.zero_lt_succ, show (e : ℕ) + 1 < d + 2 by omega, and_self,
        ite_true, Nat.succ_sub_succ_eq_sub]
      rw [ih (e + 1) (by omega) (by omega), ih (d + 1 - e) (by omega) (by omega)]

private theorem exists_preorder_prefix (d : ℕ) (hd : d ≤ n) (g : Fin (s + 1)) :
    ∀ todo (xs : List (Param m s n)), scan (⟨d, g⟩ :: todo) xs = some [] →
      ∃ (t : (derivations m s n d g).Choice) (tail : List (Param m s n)),
        xs = (derivations m s n d g).preorder t ++ tail ∧ scan todo tail = some [] := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    intro todo xs h
    cases xs with
    | nil => simp [scan] at h
    | cons x xs =>
      rcases x with ⟨a, i⟩ | ⟨a, k, e, l, r⟩
      · simp only [scan] at h
        split at h
        · rename_i hh
          obtain ⟨rfl, rfl⟩ := hh
          rw [derivations]
          exact ⟨i, xs, rfl, h⟩
        · contradiction
      · simp only [scan] at h
        split at h
        · rename_i hh
          obtain ⟨rfl, hk, he, hed⟩ := hh
          obtain ⟨d, rfl⟩ : ∃ u, d = u + 2 := ⟨d - 2, by omega⟩
          let j : Fin (d + 1) := ⟨e.val - 1, by omega⟩
          have hj : (j : ℕ) + 1 = e.val := by dsimp [j]; omega
          have hr : d + 1 - j.val = d + 2 - e.val := by omega
          rw [← hr, ← hj] at h
          obtain ⟨tl, mid, hxs, hmid⟩ := ih (j + 1) (by omega) (by omega) l _ xs h
          obtain ⟨tr, tail, hm, ht⟩ := ih (d + 1 - j) (by omega) (by omega) r _ mid hmid
          rw [derivations]
          refine ⟨⟨j, l, r, tl, tr⟩, tail, ?_, ht⟩
          have hk' : k = deg n (d + 2) := Fin.ext (by rw [deg_val hd, hk])
          have he' : e = deg n (j + 1) := Fin.ext (by rw [deg_val (by omega), hj])
          simp only [Derivations.branches, List.cons_append, List.cons.injEq, List.append_assoc]
          exact ⟨by rw [← hk', ← he'], by rw [hxs, hm]⟩
        · contradiction

/-- At an in-range root, the scan accepts exactly its complete preorder words. -/
theorem scan_eq_some_nil_iff (d : ℕ) (hd : d ≤ n) (g : Fin (s + 1)) (xs : List (Param m s n)) :
    scan [⟨d, g⟩] xs = some [] ↔ ∃ t : (derivations m s n d g).Choice,
      (derivations m s n d g).preorder t = xs := by
  constructor
  · intro h
    obtain ⟨t, tail, ht, htail⟩ := exists_preorder_prefix d hd g [] xs h
    cases tail <;> simp_all [scan]
  · rintro ⟨t, rfl⟩
    simpa [scan] using scan_preorder d hd g t [] []

end Cslib.Circuits.Arithmetic.ParseTable
