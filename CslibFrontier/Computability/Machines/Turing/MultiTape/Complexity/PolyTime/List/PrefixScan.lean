/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-time prefix scans over framed lists

Computes `List.findIdx`, `List.takeWhile`, and `List.dropWhile` for input-dependent polynomial-time
predicates over framed lists.

`listFindIdxWithInput` computes `List.findIdx` via a bounded-growth left fold maintaining a
`(found, index) : Bool × ℕ` accumulator in `encProd encBool encUnary`: once a matching element is
seen the state stays frozen, and otherwise the unary counter increments by `1`, so the encoded
accumulator grows by at most `1` bit per list element. `listTakeWhileWithInput` and
`listDropWhileWithInput` then slice the list at the first index where the negated predicate holds
using `listTakeWithInput` and `listDropWithInput`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.listFindIdxWithInput`: first matching index in unary.
* `Turing.MultiTapeTM.ComputableInPolyTime.listTakeWhileWithInput`: maximal prefix satisfying a
  predicate.
* `Turing.MultiTapeTM.ComputableInPolyTime.listDropWhileWithInput`: suffix after dropping the
  maximal prefix satisfying a predicate.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
  {xs : α → List β} {pred : α → β → Bool}

private theorem foldl_findIdx_true (p : β → Bool) (l : List β) (n : ℕ) :
    l.foldl (fun (st : Bool × ℕ) b =>
      if st.1 then st else if p b then (true, st.2) else (false, st.2 + 1)) (true, n) =
      (true, n) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_findIdx_false (p : β → Bool) (l : List β) (n : ℕ) :
    (l.foldl (fun (st : Bool × ℕ) b =>
      if st.1 then st else if p b then (true, st.2) else (false, st.2 + 1)) (false, n)).2 =
      n + l.findIdx p := by
  induction l generalizing n with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.findIdx_cons]
    cases h : p b
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, foldl_findIdx_true, Nat.add_zero]

private theorem takeWhile_eq_take_findIdx (p : β → Bool) (l : List β) :
    l.takeWhile p = l.take (l.findIdx fun b => !p b) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases h : p b <;> simp [List.findIdx_cons, h, ih]

private theorem dropWhile_eq_drop_findIdx (p : β → Bool) (l : List β) :
    l.dropWhile p = l.drop (l.findIdx fun b => !p b) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases h : p b <;> simp [List.findIdx_cons, h, ih]

/-- Finding the first index in a framed list satisfying a polynomial-time input-dependent predicate
is polynomial-time with unary output. -/
@[fun_prop]
theorem listFindIdxWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).findIdx (pred a)) enc encUnary := by
  let step : α → Bool × ℕ → β → Bool × ℕ := fun a st b =>
    if st.1 then st else if pred a b then (true, st.2) else (false, st.2 + 1)
  have hstep : ComputableInPolyTime (fun q : (α × (Bool × ℕ)) × β => step q.1.1 q.1.2 q.2)
      (encProd (encProd enc (encProd encBool encUnary)) encB) (encProd encBool encUnary) := by
    dsimp only [step]
    fun_prop
  have hfold := foldlWith_of_bounded_growth (encA := encB) (encB := encProd encBool encUnary)
    (step := step) id' hx (const (false, 0)) hstep (growth := fun _ => 1) (.const 1)
    (fun _ st _ _ => by
      dsimp only [step]
      split_ifs <;> simp)
  simpa only [Function.comp_def, step, foldl_findIdx_false, Nat.zero_add] using
    (snd encBool encUnary).comp hfold

/-- Taking the maximal prefix of a framed list satisfying a polynomial-time input-dependent
predicate is polynomial-time. -/
@[fun_prop]
theorem listTakeWhileWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).takeWhile (pred a)) enc (encList encB) := by
  have hidx := listFindIdxWithInput (pred := fun a b => !pred a b) hx (bool_not.comp hp)
  simpa only [takeWhile_eq_take_findIdx] using listTakeWithInput hx hidx

/-- Dropping the maximal prefix of a framed list satisfying a polynomial-time input-dependent
predicate is polynomial-time. -/
@[fun_prop]
theorem listDropWhileWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).dropWhile (pred a)) enc (encList encB) := by
  have hidx := listFindIdxWithInput (pred := fun a b => !pred a b) hx (bool_not.comp hp)
  simpa only [dropWhile_eq_drop_findIdx] using listDropWithInput hx hidx

end Turing.MultiTapeTM.ComputableInPolyTime
