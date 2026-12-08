/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Coding.PrefixFree
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import Mathlib.Data.List.OfFn

/-!
# Concatenations of prefix-free words

Concatenating `n` words, each from a prefix-free set, gives a prefix-free set
(`Cslib.BitString.isPrefixFree_flatten_ofFn`), and the concatenation determines the words
(`Cslib.BitString.flatten_ofFn_injective`).

## Main definitions

* `Cslib.BitString.concatSet`: concatenations of a fixed number of words from a set.

## Main results

* `Cslib.BitString.isPrefixFree_flatten_ofFn`, `Cslib.BitString.flatten_ofFn_injective`.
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
    exact funext (Fin.cases h0 (congrFun ht))

end Cslib.BitString
