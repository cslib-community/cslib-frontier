/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate (Lean core, beside `List.mapM_map` in `Init/Data/List/Monadic.lean`)

public import CslibFrontier.Init

/-!
# Mapping over the result of a monadic list traversal

Core `List.mapM_map` moves a function applied to the input list of `List.mapM` into the traversed
program. This module provides the companion for the output list, `List.map_mapM`: mapping a
function over the list that `l.mapM f` returns is traversing with `f` and applying that function
to each result. It is a general list lemma destined for Lean core.

`List.foldlM_map_eq_mapM` separates a monadic traversal from a pure fold when each action
depends only on the current input and the accumulator is updated purely.
-/

public section

namespace List

universe u v w

/-- Mapping `g` over the results of a traversal is traversing with `g` applied to each result. -/
theorem map_mapM {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w} {β γ : Type u}
    (f : α → m β) (g : β → γ) (l : List α) :
    map g <$> l.mapM f = l.mapM fun a => g <$> f a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [← ih, map_bind, bind_map_left, Functor.map_map]

/-- Traversals with actions that agree on the members of the list are equal. -/
theorem mapM_congr_left {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w} {β : Type u}
    {l : List α} {f g : α → m β} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mapM_cons, mapM_cons, h a mem_cons_self, ih fun b hb => h b (mem_cons_of_mem _ hb)]

/-- A monadic fold with state-independent actions and pure updates traverses first and folds
the results. -/
theorem foldlM_map_eq_mapM {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type w} {α β : Type u} (items : List ι)
    (sample : ι → m α) (update : β → α → β) (initial : β) :
    items.foldlM (fun state i => update state <$> sample i) initial =
      List.foldl update initial <$> items.mapM sample := by
  induction items generalizing initial with
  | nil => simp
  | cons i items ih =>
    simp only [List.foldlM_cons, List.mapM_cons, ← bind_pure_comp, bind_assoc, pure_bind]
    refine congrArg _ (funext fun value => ?_)
    simpa only [List.foldl_cons, ← bind_pure_comp] using ih (update initial value)

end List
