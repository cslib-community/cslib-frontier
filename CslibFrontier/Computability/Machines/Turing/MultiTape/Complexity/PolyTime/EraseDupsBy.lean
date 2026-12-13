/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.List.Dedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Erasing duplicates in polynomial time

`List.eraseDupsBy r l` keeps each entry of `l` that is related by `r` to no entry kept before it.
It is a left fold that appends at most one entry at a time (`List.eraseDupsBy_eq_foldl`), so a
polynomial-time comparison, which may capture the original input, makes it polynomial-time
(`Turing.MultiTapeTM.ComputableInPolyTime.eraseDupsByWithInput`).

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.eraseDupsByWithInput`: erasing duplicates of a
  computed framed list with a computed comparison.
* `Turing.MultiTapeTM.ComputableInPolyTime.dedup`: removing duplicate entries (`List.dedup`,
  keeping last occurrences) of a computed framed list by reversing around `eraseDupsByWithInput`.
* `Turing.MultiTapeTM.ComputableInPolyTime.decide_nodup`,
  `Turing.MultiTapeTM.ComputableInPolyTime.decide_nodup_bits`: deciding `List.Nodup` on a
  computed framed list (and its `fun_prop` specialization to bit strings).
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Erase the entries of a computed framed list related by `r x` to an earlier kept entry. Each
step of the fold appends at most one entry of the list, so the accumulator stays polynomially
bounded. -/
@[fun_prop]
theorem eraseDupsByWithInput {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {r : γ → α → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hr : ComputableInPolyTime (fun p : (γ × α) × α => r p.1.1 p.1.2 p.2)
      (encProd (encProd encIn encA) encA) encBool) :
    ComputableInPolyTime (fun x => (list x).eraseDupsBy (r x)) encIn (encList encA) := by
  have hstep : ComputableInPolyTime
      (fun q : (γ × List α) × α => if q.1.2.any (r q.1.1 q.2) then q.1.2 else q.1.2 ++ [q.2])
      (encProd (encProd encIn (encList encA)) encA) (encList encA) := by
    have htest : ComputableInPolyTime
        (fun q : ((γ × List α) × α) × α => r q.1.1.1 q.1.2 q.2)
        (encProd (encProd (encProd encIn (encList encA)) encA) encA) encBool :=
      hr.comp (((fst _ _).fst'.fst'.prod (fst _ _).snd').prod (snd _ _))
    exact ite (anyWithInput (fst _ _).snd' htest) (fst _ _).snd'
      (listAppend' (fst _ _).snd' (cons' (snd _ _) (const [])))
  have hfold := foldlWithInput_of_bounded_growth (encIn := encIn) (encA := encA)
    (encB := encList encA) (list := list) (init := fun _ => [])
    (step := fun x kept a => if kept.any (r x a) then kept else kept ++ [a])
    (const _) ⟨hlist, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList encA (list x)).length + 1)
    ⟨((PolyBounded.const 2).mul hlist.polyBounded_length).add (.const 1),
      fun x kept a ha => by
        have := SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _ a ha
        split
        · omega
        · simp only [encList_append, encList_cons, encList_nil, List.append_nil,
            List.length_append, length_delimit]
          omega⟩
  simpa only [← List.eraseDupsBy_eq_foldl] using hfold

private theorem dedup_eq_reverse_eraseDupsBy_reverse {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup = (l.reverse.eraseDupsBy fun a b => decide (a = b)).reverse := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.eraseDupsBy_eq_foldl, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← List.eraseDupsBy_eq_foldl]
    have hany : ((xs.reverse.eraseDupsBy fun x y => decide (x = y)).any fun y => decide (a = y)) =
        decide (a ∈ xs) := by
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, decide_eq_true_eq, List.mem_eraseDupsBy_eq, List.mem_reverse]
      exact ⟨fun ⟨b, hb, h⟩ => h ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    rw [hany]
    by_cases h : a ∈ xs
    · simp only [List.dedup_cons_of_mem h, h, decide_true, ↓reduceIte, ih]
    · simp only [List.dedup_cons_of_notMem h, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, ih]

/-- Remove duplicate entries of a computed framed list, keeping the last occurrence of each entry
(`List.dedup`), by reversing around `eraseDupsByWithInput`. -/
@[fun_prop]
theorem dedup {γ α : Type} [DecidableEq α] {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).dedup) encIn (encList encA) := by
  have herase : ComputableInPolyTime
      (fun x => (list x).reverse.eraseDupsBy fun a b => decide (a = b)) encIn (encList encA) :=
    eraseDupsByWithInput ((listReverse encA).comp hlist) (decide_eq' (fst _ _).snd' (snd _ _))
  exact ((listReverse encA).comp herase).of_enc_eq fun x => by
    simp only [Function.comp_apply, dedup_eq_reverse_eraseDupsBy_reverse]

/-- Decide whether a computed framed list has no duplicate entries by comparing it with the result
of erasing duplicates by equality (`eraseDupsByWithInput`). -/
theorem decide_nodup {γ α : Type} [DecidableEq α] {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => decide (list x).Nodup) encIn encBool := by
  have herase : ComputableInPolyTime
      (fun x => (list x).eraseDupsBy fun a b => decide (a = b)) encIn (encList encA) :=
    eraseDupsByWithInput hlist (decide_eq' (fst _ _).snd' (snd _ _))
  exact (herase.decide_eq' hlist).of_enc_eq fun x => by
    simp only [encBool_apply, ← Bool.beq_eq_decide_eq]
    change [decide (list x).Nodup] = [(list x).eraseDups == list x]
    simp only [Bool.beq_eq_decide_eq, List.eraseDups_eq_self]

/-- Decide whether a computed framed list of bit strings has no duplicate entries. Fixing the
element encoding to `encBits` avoids an ambiguous `List Bool` encoding metavariable during
`fun_prop` search. -/
@[fun_prop]
theorem decide_nodup_bits {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List (List Bool)}
    (hlist : ComputableInPolyTime list encIn (encList encBits)) :
    ComputableInPolyTime (fun x => decide (list x).Nodup) encIn encBool :=
  decide_nodup hlist

end Turing.MultiTapeTM.ComputableInPolyTime
