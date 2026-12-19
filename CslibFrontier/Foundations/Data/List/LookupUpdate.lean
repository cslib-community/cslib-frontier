/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Function.update bridges and order-preserving in-place updates for association lists

## Main definitions

* `Cslib.ForMathlib.List.upsertAssoc`: order-preserving in-place association-list update (replaces
  the first matching key in place or appends at the end if absent).

## Main results

* `Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate`: extending an association list updates
  `List.lookup` via `Function.update`.
* `Cslib.ForMathlib.List.contains_cons_eq_functionUpdate`: extending a list updates
  `List.contains` via `Function.update`.
* `Cslib.ForMathlib.List.lookup_upsertAssoc`: lookup law for `upsertAssoc`.
* `Cslib.ForMathlib.List.lookup_map_pair`: key-dependent value projection commutes with
  `List.lookup`.
* `Cslib.ForMathlib.List.map_pair_upsertAssoc`, `Cslib.ForMathlib.List.map_upsertAssoc`:
  key-dependent and value-only projections commute with `upsertAssoc`.
* `Cslib.ForMathlib.List.map_fst_upsertAssoc_of_mem`,
  `Cslib.ForMathlib.List.map_fst_upsertAssoc_of_notMem`,
  `Cslib.ForMathlib.List.nodup_map_fst_upsertAssoc`: key-list evolution and `Nodup` preservation
  for `upsertAssoc`.
-/

public section

/-- Looking up in an association list extended by an entry equals a `Function.update`. -/
theorem Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate {α β : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (k : α) (b : β) (l : List (α × β)) :
    (fun x => ((k, b) :: l).lookup x) = Function.update (fun x => l.lookup x) k (some b) := by
  funext x
  simp [List.lookup_cons_eq_ite, Function.update]

/-- Containment in a list extended by an entry equals a `Function.update` to `true`. -/
theorem Cslib.ForMathlib.List.contains_cons_eq_functionUpdate {α : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (k : α) (l : List α) :
    (fun x => (k :: l).contains x) = Function.update (fun x => l.contains x) k true := by
  funext x
  by_cases h : x = k <;> simp [Function.update, h]

/-- Upsert `(k, v)` into an association list in place: replaces the first entry with key `k`,
or appends `(k, v)` at the end when `k` is absent, preserving insertion order without growing
duplicates on updates. -/
@[expose] def Cslib.ForMathlib.List.upsertAssoc {α β : Type*} [DecidableEq α] (k : α) (v : β) :
    List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' = k then (k, v) :: rest else (k', v') :: upsertAssoc k v rest

/-- Looking up `k'` in `upsertAssoc k v xs` returns `some v` when `k' = k` and `xs.lookup k'`
otherwise. -/
@[simp, scoped grind =] theorem Cslib.ForMathlib.List.lookup_upsertAssoc {α β : Type*}
    [BEq α] [LawfulBEq α] [DecidableEq α] (k k' : α) (v : β) (xs : List (α × β)) :
    (Cslib.ForMathlib.List.upsertAssoc k v xs).lookup k' =
      if k' = k then some v else xs.lookup k' := by
  induction xs with
  | nil => simp [Cslib.ForMathlib.List.upsertAssoc, List.lookup_cons_eq_ite]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc]
    by_cases ha : a = k
    · subst ha
      by_cases hka : k' = a <;> simp [hka, List.lookup_cons_eq_ite]
    · simp only [ha, ↓reduceIte, List.lookup_cons_eq_ite, ih]
      by_cases hka : k' = a
      · subst hka
        simp only [ha, ↓reduceIte]
      · simp only [hka, ↓reduceIte]

/-- Key-dependent value projection commutes with `List.lookup` at every key `k`. -/
theorem Cslib.ForMathlib.List.lookup_map_pair {α β γ : Type*} [BEq α] [LawfulBEq α]
    (f : α → β → γ) (xs : List (α × β)) (k : α) :
    (xs.map fun e => (e.1, f e.1 e.2)).lookup k = (xs.lookup k).map (f k) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.lookup_cons]
    cases h : (k == a)
    · simp only [ih]
    · simp only [beq_iff_eq.mp h, Option.map_some]

/-- Key-dependent value projection commutes with `upsertAssoc`. -/
theorem Cslib.ForMathlib.List.map_pair_upsertAssoc {α β γ : Type*} [DecidableEq α]
    (f : α → β → γ) (k : α) (v : β) (xs : List (α × β)) :
    (Cslib.ForMathlib.List.upsertAssoc k v xs).map (fun e => (e.1, f e.1 e.2)) =
      Cslib.ForMathlib.List.upsertAssoc k (f k v) (xs.map fun e => (e.1, f e.1 e.2)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc, List.map_cons]
    split_ifs <;> simp only [List.map_cons, ih]

/-- Value projection commutes with `upsertAssoc`. -/
@[simp] theorem Cslib.ForMathlib.List.map_upsertAssoc {α β γ : Type*} [DecidableEq α]
    (f : β → γ) (k : α) (v : β) (xs : List (α × β)) :
    (Cslib.ForMathlib.List.upsertAssoc k v xs).map (fun e => (e.1, f e.2)) =
      Cslib.ForMathlib.List.upsertAssoc k (f v) (xs.map (fun e => (e.1, f e.2))) :=
  Cslib.ForMathlib.List.map_pair_upsertAssoc (fun _ => f) k v xs

/-- Updating an existing key via `upsertAssoc` leaves the key list `l.map Prod.fst` unchanged. -/
theorem Cslib.ForMathlib.List.map_fst_upsertAssoc_of_mem {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : k ∈ l.map Prod.fst) :
    (Cslib.ForMathlib.List.upsertAssoc k v l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc]
    by_cases hk : k' = k
    · subst hk
      simp
    · simp only [hk, ↓reduceIte, List.map_cons]
      have htl : k ∈ tl.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (Ne.symm hk)
      exact congrArg (k' :: ·) (ih htl)

/-- Inserting a fresh key via `upsertAssoc` appends that key to `l.map Prod.fst`. -/
theorem Cslib.ForMathlib.List.map_fst_upsertAssoc_of_notMem {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : k ∉ l.map Prod.fst) :
    (Cslib.ForMathlib.List.upsertAssoc k v l).map Prod.fst = l.map Prod.fst ++ [k] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    have hne : k' ≠ k := fun heq => h (by simp [heq])
    have htl : k ∉ tl.map Prod.fst := fun hm => h (by simp [hm])
    simp only [Cslib.ForMathlib.List.upsertAssoc, hne, ↓reduceIte, List.map_cons, List.cons_append]
    exact congrArg (k' :: ·) (ih htl)

/-- `upsertAssoc` preserves uniqueness of keys `(l.map Prod.fst).Nodup`. -/
theorem Cslib.ForMathlib.List.nodup_map_fst_upsertAssoc {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : (l.map Prod.fst).Nodup) :
    ((Cslib.ForMathlib.List.upsertAssoc k v l).map Prod.fst).Nodup := by
  by_cases hm : k ∈ l.map Prod.fst
  · rw [Cslib.ForMathlib.List.map_fst_upsertAssoc_of_mem k v l hm]
    exact h
  · rw [Cslib.ForMathlib.List.map_fst_upsertAssoc_of_notMem k v l hm, List.nodup_append]
    refine ⟨h, List.nodup_singleton k, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun heq => hm (heq ▸ ha)
