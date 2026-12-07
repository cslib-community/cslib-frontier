/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card

/-!
# Binary output summaries

A write-only binary output has three observations for acceptance by exactly `[true]`: empty,
accepting, and other. A summary suffices to update this observation when the machine emits a bit.
Unlike `Turing.OutView`, this summary groups `[false]` with words of length at least two.

## Main definitions

* `Turing.OutputSummary`: the three observations used to test acceptance.
* `Turing.OutputSummary.equivFin`: their finite codes `0`, `1`, and `2`.
* `Turing.OutputSummary.ofList`, `Turing.OutputSummary.toList`, `Turing.OutputSummary.toOption`:
  summarize an output and convert to its canonical word or `Option Bool`.
* `Turing.OutputSummary.append`: update the summary after an optional emission.
-/

@[expose] public section

namespace Turing

/-- Three-value summary of the write-only binary output tape sufficient to determine `[true]`
acceptance: empty (`[]`), exactly `[true]`, or any other word. -/
inductive OutputSummary where
  /-- Empty output `[]`. -/
  | empty
  /-- Exactly the accepting output `[true]`. -/
  | accept
  /-- Any output other than `[]` and `[true]`. -/
  | other
  deriving DecidableEq, Repr

namespace OutputSummary

instance : Fintype OutputSummary where
  elems := {.empty, .accept, .other}
  complete x := by cases x <;> simp

@[simp]
lemma card : Fintype.card OutputSummary = 3 := rfl

/-- Summarize a binary output word. -/
def ofList (w : List Bool) : OutputSummary :=
  if w = [] then .empty else if w = [true] then .accept else .other

@[simp]
lemma ofList_true : ofList [true] = .accept := rfl

@[simp]
lemma ofList_false : ofList [false] = .other := rfl

/-- A canonical representative word realizing a given `OutputSummary`. -/
def toList : OutputSummary → List Bool
  | .empty => []
  | .accept => [true]
  | .other => [false]

@[simp]
lemma toList_empty : toList .empty = [] := rfl

@[simp]
lemma toList_accept : toList .accept = [true] := rfl

@[simp]
lemma toList_other : toList .other = [false] := rfl

/-- Convert an `OutputSummary` to an `Option Bool` (`none` for `.empty`, `some true` for
`.accept`, and `some false` for `.other`). -/
def toOption : OutputSummary → Option Bool
  | .empty => none
  | .accept => some true
  | .other => some false

@[simp]
lemma toOption_empty : toOption .empty = none := rfl

@[simp]
lemma toOption_accept : toOption .accept = some true := rfl

@[simp]
lemma toOption_other : toOption .other = some false := rfl

lemma ofList_toOption (o : OutputSummary) : ofList o.toOption.toList = o := by
  cases o <;> rfl

lemma toOption_eq_some_true_iff {o : OutputSummary} : o.toOption = some true ↔ o = .accept := by
  cases o <;> simp [toOption]

@[simp]
lemma ofList_toList (o : OutputSummary) : ofList o.toList = o := by
  cases o <;> rfl

@[simp]
lemma ofList_nil : ofList [] = .empty := rfl

@[simp]
lemma ofList_cons_cons (a b : Bool) (w : List Bool) : ofList (a :: b :: w) = .other := by
  simp [ofList]

lemma ofList_eq_accept_iff {w : List Bool} : ofList w = .accept ↔ w = [true] := by
  unfold ofList
  split_ifs <;> simp_all

/-- The representative word is empty, a singleton true, or a singleton false. -/
lemma toList_ofList (w : List Bool) :
    (ofList w).toList = if w = [] then [] else if w = [true] then [true] else [false] := by
  unfold ofList
  split_ifs <;> rfl

/-- Update an output summary when appending an optional output bit. -/
def append : OutputSummary → Option Bool → OutputSummary
  | o, none => o
  | .empty, some true => .accept
  | _, some _ => .other

/-- `ofList` is a homomorphism with respect to appending an optional output bit. -/
lemma ofList_append (w : List Bool) (sym : Option Bool) :
    ofList (w ++ sym.toList) = (ofList w).append sym := by
  rcases sym with _ | b
  · simp [append]
  · rcases w with _ | ⟨a, rest⟩
    · cases b <;> rfl
    · cases a <;> cases rest <;> cases b <;> rfl

/-- Appending the same suffix preserves equality of output summaries. -/
lemma ofList_append_eq_of_eq {w w' : List Bool} (h : ofList w = ofList w') (more : List Bool) :
    ofList (w ++ more) = ofList (w' ++ more) := by
  induction more using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton more symbol ih =>
    have hsym : [symbol] = (some symbol).toList := rfl
    rw [← List.append_assoc, ← List.append_assoc, hsym, ofList_append, ofList_append, ih]

lemma ofList_toOption_append (w more : List Bool) :
    ofList ((ofList w).toOption.toList ++ more) = ofList (w ++ more) :=
  ofList_append_eq_of_eq (ofList_toOption _) more

/-- Encode empty output as zero, the accepting output as one, and all other outputs as two. -/
@[simps apply]
def equivFin : OutputSummary ≃ Fin 3 where
  toFun
    | .empty => ⟨0, by decide⟩
    | .accept => ⟨1, by decide⟩
    | .other => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .accept
    | ⟨2, _⟩ => .other
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | lia

end OutputSummary

end Turing
