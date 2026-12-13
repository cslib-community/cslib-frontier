/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate (Lean core, beside `List.mapM_map` in `Init/Data/List/Monadic.lean`)

public import CslibFrontier.Init
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all Init.Data.List.Control

/-!
# Monadic list mapping and filtering lemmas

Core `List.mapM_map` moves a function applied to the input list of `List.mapM` into the traversed
program. This module provides the companion for the output list (`List.map_mapM`), congruence
(`List.mapM_congr_left`), and pure-test / monad-morphism equations for core `List.filterM`
(`List.filterM_pure`, `Cslib.IsMonadHom.map_filterM`). Core defines `List.filterM` through the
accumulator `List.filterAuxM` without exposing the body, so this module imports
`Init.Data.List.Control` with `import all`, as core's own `Init.Data.List.Monadic` does.

## Main results

* `List.map_mapM`: mapping over the output of `List.mapM`.
* `List.mapM_congr_left`: pointwise congruence for `List.mapM`.
* `List.filterM_pure`: with pure tests, `List.filterM` is `List.filter`.
* `Cslib.IsMonadHom.map_filterM`: monad morphisms commute with `List.filterM`.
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
theorem mapM_congr_left {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
    {l : List α} {f g : α → m β} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  unfold mapM
  generalize ([] : List β) = acc
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [mapM.loop, h a mem_cons_self, ih fun b hb => h b (mem_cons_of_mem _ hb)]

end List

namespace List

private theorem filterAuxM_pure {α : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (p : α → Bool) (xs acc : List α) :
    filterAuxM (fun x => (pure (p x) : m Bool)) xs acc = pure ((xs.filter p).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterAuxM, pure_bind, ih, filter_cons]
    cases p x <;> simp

/-- With pure tests, core `List.filterM` is `List.filter`. -/
@[simp] theorem filterM_pure {α : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (p : α → Bool) (xs : List α) :
    xs.filterM (fun x => (pure (p x) : m Bool)) = pure (xs.filter p) := by
  simp only [filterM, filterAuxM_pure, pure_bind, append_nil, reverse_reverse]

end List

namespace Cslib

private theorem IsMonadHom.map_filterAuxM {α : Type} {m n : Type → Type*} [Monad m] [Monad n]
    {f : {γ : Type} → m γ → n γ} (hf : IsMonadHom m n f) (p : α → m Bool) (xs acc : List α) :
    f (List.filterAuxM p xs acc) = List.filterAuxM (fun x => f (p x)) xs acc := by
  induction xs generalizing acc with
  | nil => exact hf.map_pure _
  | cons x xs ih =>
    simp only [List.filterAuxM, hf.map_bind, ih]

/-- Monad morphisms commute with core `List.filterM`. -/
theorem IsMonadHom.map_filterM {α : Type} {m n : Type → Type*} [Monad m] [Monad n]
    {f : {γ : Type} → m γ → n γ} (hf : IsMonadHom m n f) (p : α → m Bool) (xs : List α) :
    f (xs.filterM p) = xs.filterM (fun x => f (p x)) := by
  simp only [List.filterM, hf.map_bind, hf.map_filterAuxM, hf.map_pure]

end Cslib
