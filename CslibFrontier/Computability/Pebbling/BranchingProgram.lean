/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.MultiOutput
public import CslibFrontier.Computability.Pebbling.Basic
import Cslib.Foundations.Semantics.LTS.Execution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Branching programs from black pebblings

The program uses its state to remember the values at the pebbled vertices. Only placements
of new pebbles need an input query; removals can be built into the successor of the preceding
query. A state about to place a fresh pebble in the non-sliding game holds at most one fewer
pebble than the budget.

## Main results

* `Cslib.Pebbling.exists_multiOutputBranchingProgram_of_mTr`: a state and query bound from a
  black pebbling of a computational dependency graph.

## References

* [Cook, McKenzie, Wehr, Braverman and Santhanam, *Pebbles and branching programs for tree
  evaluation*][CMWBS2012], arXiv:1005.2642v1, Theorem 10(i).
-/

public section

namespace Cslib.Pebbling

open Cslib.BranchingPrograms
open MultiOutputBranchingProgram
open scoped BigOperators

private abbrev Active {V : Type*} (S : ℕ → Finset V) (n : ℕ) :=
  {i : Fin n // ¬ S (i.val + 1) ⊆ S i.val}

private abbrev Node {V : Type*} (S : ℕ → Finset V) (n : ℕ) (α : Type*) :=
  (Σ i : Active S n, S i.val.val → α) ⊕ α

private def rank {V α : Type*} {S : ℕ → Finset V} {n : ℕ} : Node S n α → ℕ :=
  Sum.elim (fun s => n - s.1.val.val) (fun _ => 0)

/-- Skip moves that only forget values, stopping at the next query or at an output sink. -/
private def advance {V α : Type*} [DecidableEq V] {S : ℕ → Finset V} {n : ℕ}
    {target : V} (ht : target ∈ S n) (i : ℕ) (hi : i ≤ n) (a : S i → α) :
    {w : Node S n α // rank w ≤ n - i} :=
  if hj : i < n then
    if hsub : S (i + 1) ⊆ S i then
      let w := advance ht (i + 1) (by omega) (fun u => a ⟨u, hsub u.property⟩)
      ⟨w.val, w.property.trans (Nat.sub_le_sub_left (Nat.le_succ i) n)⟩
    else ⟨.inl ⟨⟨⟨i, hj⟩, hsub⟩, a⟩, le_rfl⟩
  else ⟨.inr (a ⟨target, by rwa [show i = n by omega]⟩), Nat.zero_le _⟩
termination_by n - i

private theorem BlackStep.fresh_placement {V : Type*} [DecidableEq V] {G : Digraph V}
    {A B : Finset V} {m : Move V} (h : BlackStep G A m B) (hBA : ¬ B ⊆ A) :
    ∃ v, m = .place v ∧ v ∉ A ∧ B = insert v A ∧ ∀ u, G.Adj u v → u ∈ A := by
  cases h with
  | @place v hv =>
    exact ⟨v, rfl, fun hm => hBA (by rw [Finset.insert_eq_of_mem hm]), rfl, hv⟩
  | remove => exact (hBA (Finset.erase_subset _ _)).elim

/-- A non-sliding black pebbling of budget `p + 1` gives a deterministic program with at most
`ms.length * (Fintype.card α)^p + Fintype.card α` states. `query v` selects the input coordinate
of the entry in `v`'s table at the given values of its predecessors. Any assignment `value`
satisfying those local table equations at the placed vertices gives the output at `target`.
Every query reads a table entry at the actual predecessor values. -/
theorem exists_multiOutputBranchingProgram_of_mTr
    {V ι α : Type*} [DecidableEq V] [Fintype α] [Nonempty α]
    {G : Digraph V} {p : ℕ} {ms : List (Move V)} {C : Finset V} {target : V}
    (h : (blackPebbleGame G (p + 1)).MTr ∅ ms C) (htarget : target ∈ C)
    (query : (v : V) → ({u // G.Adj u v} → α) → ι) :
    ∃ P : MultiOutputBranchingProgram ι α α,
      P.size ≤ ms.length * Fintype.card α ^ p + Fintype.card α ∧
      P.RunsInTime ms.length ∧ P.HasLabelledSinks ∧
      ∀ (x : ι → α) (value : V → α),
        (∀ v, Move.place v ∈ ms → value v = x (query v (fun u => value u.val))) →
        P.eval x = [value target] ∧
          ∀ [DecidableEq ι], ∀ i ∈ P.nodes.queriedCoords x P.start,
            ∃ v, Move.place v ∈ ms ∧ i = query v (fun u => value u.val) := by
  classical
  obtain ⟨cs, he⟩ := LTS.Execution.of_mTr h
  let S (i : ℕ) : Finset V := cs[i]?.getD ∅
  have hs (i : ℕ) (hi : i < cs.length) : S i = cs[i] := by
    simp only [S, List.getElem?_eq_getElem hi, Option.getD_some]
  have hs0 : S 0 = ∅ := (hs 0 he.length_ss_pos).trans he.start
  have hlast : S ms.length = C := (hs _ (by rw [he.length]; omega)).trans he.last'
  have hstep (i : Fin ms.length) :
      (blackPebbleGame G (p + 1)).Tr (S i.val) ms[i.val] (S (i.val + 1)) := by
    have hn := i.isLt
    rw [hs _ (by rw [he.length]; omega), hs _ (by rw [he.length]; omega)]
    exact he.trans _ hn
  choose v hmove hnew hconfig hpred using
    fun i : Active S ms.length => (hstep i.val).1.fresh_placement i.property
  let addr (i : Active S ms.length) (a : S i.val.val → α) : ι :=
    query (v i) fun u => a ⟨u, hpred i u u.property⟩
  let store (i : Active S ms.length) (a : S i.val.val → α) (b : α) (u : S (i.val.val + 1)) : α :=
    if hu : u.val = v i then b else a ⟨u, by
      have hm : u.val ∈ insert (v i) (S i.val.val) := hconfig i ▸ u.property
      exact (Finset.mem_insert.mp hm).resolve_left hu⟩
  have ht : target ∈ S ms.length := hlast ▸ htarget
  have : IsEmpty (S 0) := ⟨fun u => Finset.notMem_empty u.val (hs0 ▸ u.property)⟩
  let entry := advance ht 0 (Nat.zero_le _) (isEmptyElim : S 0 → α)
  let node : Node S ms.length α → Step ι α α (Node S ms.length α) := Sum.elim
    (fun ⟨i, a⟩ => .branch (addr i a) (fun _ => [])
      (fun b => (advance ht (i.val.val + 1) i.val.isLt (store i a b)).val))
    (fun a => .sink [a])
  let B : Graph ι α α (Node S ms.length α) := ⟨entry.val, node, rank, by
    rintro (⟨i, a⟩ | a) j em nxt b hb
    · change Step.branch _ _ _ = _ at hb
      cases hb
      exact (advance ht _ _ _).property.trans_lt (by change _ < ms.length - i.val.val; omega)
    · cases hb⟩
  obtain ⟨P, hsize, -, htime, e, hstart, hnode⟩ := B.exists_program_runsInTime
  have hactive (i : Active S ms.length) : (S i.val.val).card ≤ p := by
    have hc := (hstep i.val).2
    rw [hconfig i, Finset.card_insert_of_notMem (hnew i)] at hc
    exact Nat.le_of_succ_le_succ hc
  refine ⟨P, ?_, fun x => (htime x).trans (by simpa only [B, Nat.sub_zero] using entry.property),
    ?_, ?_⟩
  · rw [hsize, Fintype.card_sum, Fintype.card_sigma]
    gcongr
    calc
      _ ≤ ∑ _i : Active S ms.length, Fintype.card α ^ p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Fintype.card_fun, Fintype.card_coe]
        exact Nat.pow_le_pow_right Fintype.card_pos (hactive i)
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))
  · refine ⟨?_, ?_⟩
    · intro a
      refine ⟨e (.inr a), hnode (.inr a), fun w hw => ?_⟩
      obtain ⟨w, rfl⟩ := e.surjective w
      rw [hnode] at hw
      rcases w with ⟨i, f⟩ | b
      · change Step.branch _ _ _ = _ at hw
        cases hw
      · change Step.sink [b] = .sink [a] at hw
        cases hw
        rfl
    · intro w
      obtain ⟨w, rfl⟩ := e.surjective w
      rw [hnode]
      rcases w with ⟨i, f⟩ | a
      · exact fun _ => rfl
      · exact ⟨a, rfl⟩
  · intro x value hvalue
    have correct [DecidableEq ι] (i : ℕ) : ∀ hi : i ≤ ms.length,
        let w := e (advance ht i hi (fun u => value u.val)).val
        P.nodes.eval x w = [value target] ∧
          ∀ j ∈ P.nodes.queriedCoords x w,
            ∃ z, Move.place z ∈ ms ∧ j = query z (fun u => value u.val) := by
      apply (measure (fun i : ℕ => ms.length - i)).wf.induction i
      intro i ih hi
      dsimp only
      rw [advance]
      split
      · rename_i hj
        split
        · exact ih (i + 1) (show ms.length - (i + 1) < ms.length - i by omega) (by omega)
        · rename_i hsub
          let k : Active S ms.length := ⟨⟨i, hj⟩, hsub⟩
          have hm : Move.place (v k) ∈ ms := hmove k ▸ List.getElem_mem _
          have ha : addr k (fun u => value u.val) = query (v k) (fun u => value u.val) := rfl
          have hval := hvalue (v k) hm
          have hstore : store k (fun u => value u.val) (x (addr k (fun u => value u.val))) =
              fun u => value u.val := by
            funext u
            dsimp only [store]
            split
            · rename_i hu
              rw [ha, ← hval, hu]
            · rfl
          have hb := hnode (Sum.inl ⟨k, fun u => value u.val⟩)
          change _ = Step.branch (addr k (fun u => value u.val)) (fun _ => [])
            (fun b => e (advance ht (i + 1) (by omega)
              (store k (fun u => value u.val) b)).val) at hb
          rw [(P.nodes.eval_of_stepOf_branch x hb).1, List.nil_append,
            P.nodes.queriedCoords_eq_match_stepOf, hb]
          dsimp only
          rw [hstore]
          obtain ⟨he, hq⟩ :=
            ih (i + 1) (show ms.length - (i + 1) < ms.length - i by omega) (by omega)
          refine ⟨he, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with (rfl | hj)
          · exact ⟨v k, hm, ha⟩
          · exact hq j hj
      · have hb := hnode (Sum.inr (value target))
        change _ = Step.sink [value target] at hb
        rw [P.nodes.queriedCoords_eq_match_stepOf, hb]
        exact ⟨(P.nodes.eval_of_stepOf_sink x hb).1, fun _ hj => (Finset.notMem_empty _ hj).elim⟩
    have h0 : (fun u : S 0 => value u.val) = isEmptyElim := Subsingleton.elim _ _
    have hfinal [DecidableEq ι] := correct 0 (Nat.zero_le _)
    have hinit : e (advance ht 0 (Nat.zero_le _) (fun u => value u.val)).val = P.start := by
      rw [h0, hstart]
    simp only [hinit] at hfinal
    refine ⟨hfinal.1, ?_⟩
    intro inst j hj
    exact (@hfinal inst).2 j hj

private example :
    ∃ P : MultiOutputBranchingProgram Unit Bool Bool,
      P.size ≤ 3 ∧ P.eval (fun _ => false) = [false] ∧ P.eval (fun _ => true) = [true] := by
  let G : Digraph Unit := ⟨fun _ _ => False⟩
  have hs : (blackPebbleGame G 1).Tr ∅ (.place ()) {()} :=
    ⟨.place (fun _ h => h.elim), by simp⟩
  have h : (blackPebbleGame G 1).MTr ∅ [.place ()] {()} := .stepL hs .refl
  obtain ⟨P, hsize, -, -, hP⟩ := exists_multiOutputBranchingProgram_of_mTr (p := 0) h
    (Finset.mem_singleton_self ()) (α := Bool) (fun _ _ => ())
  exact ⟨P, by simpa using hsize, (hP _ (fun _ => false) (fun _ _ => rfl)).1,
    (hP _ (fun _ => true) (fun _ _ => rfl)).1⟩

end Cslib.Pebbling
