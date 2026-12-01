/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
public import Mathlib.Data.List.OfFn

/-!
# Concatenations of prefix-free words and the unary code

Concatenating `n` words, each from a prefix-free set, gives a prefix-free set
(`Cslib.BitString.isPrefixFree_flatten_ofFn`), and the concatenation determines the words
(`Cslib.BitString.flatten_ofFn_injective`). The unary code `1^n 0` of a natural number
(`Cslib.BitString.unary`) is prefix-free and injective.

## Main definitions

* `Cslib.BitString.unary`.

## Main results

* `Cslib.BitString.isPrefixFree_flatten_ofFn`, `Cslib.BitString.flatten_ofFn_injective`.
* `Cslib.BitString.isPrefixFree_range_unary`, `Cslib.BitString.unary_injective`.
-/

public section

namespace Cslib.BitString

open InformationTheory

variable {ι : Type*}

/-- The words obtained by concatenating `n` words from `S`, in order. -/
@[expose] def concatSet (S : Set (List ι)) (n : ℕ) : Set (List ι) :=
  {w | ∃ ws : Fin n → List ι, (∀ i, ws i ∈ S) ∧ w = (List.ofFn ws).flatten}

/-- **Concatenations of words from a prefix-free set are prefix-free.** -/
theorem isPrefixFree_flatten_ofFn {S : Set (List ι)} (hS : IsPrefixFree S) (n : ℕ) :
    IsPrefixFree (concatSet S n) := by
  induction n with
  | zero =>
    rintro _ ⟨ws, -, rfl⟩ _ ⟨ws', -, rfl⟩ -
    simp
  | succ n ih =>
    refine (hS.bind_append (T := fun _ => concatSet S n) fun _ _ => ih).anti ?_
    rintro _ ⟨ws, hws, rfl⟩
    refine ⟨ws 0, hws 0, (List.ofFn (Fin.tail ws)).flatten, ⟨Fin.tail ws, fun i => hws _, rfl⟩, ?_⟩
    rw [List.ofFn_succ, List.flatten_cons]
    rfl

/-- **The concatenation determines the words.** -/
theorem flatten_ofFn_injective {S : Set (List ι)} (hS : IsPrefixFree S) {n : ℕ}
    {ws ws' : Fin n → List ι} (hws : ∀ i, ws i ∈ S) (hws' : ∀ i, ws' i ∈ S)
    (h : (List.ofFn ws).flatten = (List.ofFn ws').flatten) : ws = ws' := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, htail⟩ := append_inj_of_isPrefixFree hS (hws 0) (hws' 0) h
    have ht := ih (ws := Fin.tail ws) (ws' := Fin.tail ws') (fun i => hws _) (fun i => hws' _)
      htail
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun ht j

/-! ### The unary code -/

/-- The unary code `1^n 0`. -/
@[expose] def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by simp [unary]

theorem unary_succ (n : ℕ) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

theorem isPrefixFree_range_unary : IsPrefixFree (Set.range unary) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hp
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [unary, List.replicate_succ] at hp
  | succ a ih =>
    cases b with
    | zero => simp [unary, List.replicate_succ] at hp
    | succ b =>
      rw [unary_succ, unary_succ, List.cons_prefix_cons] at hp
      rw [unary_succ, unary_succ, ih b hp.2]

theorem unary_injective : Function.Injective unary := by
  intro a b h
  have := congrArg List.length h
  simpa using this

end Cslib.BitString
