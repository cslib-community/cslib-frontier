/-
Copyright (c) 2027 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Polynomial-time operations on composite tables

## Main results

* `prodFn_iff`, `sumFn_iff`, `prodFn_apply`, `sumFn_apply`: construct and read composite tables.
* `prodFn_list`, `sumFn_list`: enumerate composite tables in canonical order.
* `flattenFinFn`, `unflattenFinFn_word`: convert between row-major lists and table words with
  runtime dimensions.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {ι κ δ γ : Type} {source : γ ↪ List Bool} {e : δ ↪ List Bool}

/-- Construct or read a product table as its curried rows. -/
theorem prodFn_iff {rows : (ι → κ → δ) ↪ List Bool} {f : γ → ι × κ → δ} :
    ComputableInPolyTime f source (encProdFn rows) ↔
      ComputableInPolyTime (fun a => Function.curry (f a)) source rows :=
  ⟨fun h => h.of_enc_eq fun _ => rfl, fun h => h.of_enc_eq fun _ => rfl⟩

/-- Construct a sum table from its branches or recover either branch. -/
theorem sumFn_iff {left : (ι → δ) ↪ List Bool} {right : (κ → δ) ↪ List Bool}
    {f : γ → ι ⊕ κ → δ} :
    ComputableInPolyTime f source (encSumFn left right) ↔
      ComputableInPolyTime (fun a i => f a (.inl i)) source left ∧
      ComputableInPolyTime (fun a j => f a (.inr j)) source right := by
  constructor
  · intro h
    have pair : ComputableInPolyTime (fun a => (f a ∘ Sum.inl, f a ∘ Sum.inr))
        source (encProd left right) := h.of_enc_eq fun _ => rfl
    exact ⟨pair.fst', pair.snd'⟩
  · rintro ⟨hl, hr⟩
    exact (hl.prod hr).of_enc_eq fun _ => rfl

/-- Lookup by a computed pair of indices in a rectangular product table. -/
theorem prodFn_apply {m n : ℕ} {f : γ → Fin m × Fin n → δ}
    {idx : γ → Fin m × Fin n} {ei : (Fin m × Fin n) ↪ List Bool}
    (hf : ComputableInPolyTime f source (encProdFn (encFinFn m (encFinFn n e))))
    (hi : ComputableInPolyTime idx source ei) :
    ComputableInPolyTime (fun a => f a (idx a)) source e :=
  hi.finite_cases fun p => (finFn_apply e p.2).comp
    ((finFn_apply _ p.1).comp (prodFn_iff.mp hf))

/-- Lookup by a computed tagged index in a pair of canonical tables. -/
theorem sumFn_apply {m n : ℕ} {f : γ → Fin m ⊕ Fin n → δ}
    {idx : γ → Fin m ⊕ Fin n} {ei : (Fin m ⊕ Fin n) ↪ List Bool}
    (hf : ComputableInPolyTime f source (encSumFn (encFinFn m e) (encFinFn n e)))
    (hi : ComputableInPolyTime idx source ei) :
    ComputableInPolyTime (fun a => f a (idx a)) source e := by
  apply hi.finite_cases (branch := fun i a => f a i)
  rintro (i | j)
  · exact (finFn_apply e i).comp (sumFn_iff.mp hf).1
  · exact (finFn_apply e j).comp (sumFn_iff.mp hf).2

private theorem rows_eq {m n : ℕ} (e : δ ↪ List Bool) (f : Fin m → Fin n → δ) :
    encFinFn m (encFinFn n e) f =
      encList (encList e) (List.ofFn fun i => List.ofFn (f i)) := by
  rw [encFinFn_apply]
  change _ = encList (encList e) (List.ofFn (List.ofFn ∘ f))
  rw [← List.map_ofFn]
  generalize List.ofFn f = rows
  induction rows with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, encList_cons, encFinFn_apply, ih]

/-- Flatten a table whose dimensions may vary with the input. Only the table word is needed. -/
theorem flattenFinFn {m n : γ → ℕ} {f : (a : γ) → Fin (m a) → Fin (n a) → δ}
    (hf : ComputableInPolyTime (fun a => encFinFn (m a) (encFinFn (n a) e) (f a))
      source encBits) :
    ComputableInPolyTime (fun a => (List.ofFn fun i => List.ofFn (f a i)).flatten)
      source (encList e) := by
  refine (flatten e).comp (g := fun a => List.ofFn fun i => List.ofFn (f a i)) ?_
  exact hf.of_enc_eq fun a => (rows_eq e (f a)).symm

/-- Enumerate a product table with the second coordinate varying fastest. -/
theorem prodFn_list {m n : ℕ} {f : γ → Fin m × Fin n → δ}
    (hf : ComputableInPolyTime f source (encProdFn (encFinFn m (encFinFn n e)))) :
    ComputableInPolyTime (fun a => (List.ofFn fun i : Fin m =>
      List.ofFn fun j : Fin n => f a (i, j)).flatten) source (encList e) :=
  flattenFinFn (m := fun _ => m) (n := fun _ => n) (f := fun a => Function.curry (f a))
    (hf.of_enc_eq fun _ => rfl)

/-- Enumerate both summands in order, omitting the frame between them. -/
theorem sumFn_list {m n : ℕ} {f : γ → Fin m ⊕ Fin n → δ}
    (hf : ComputableInPolyTime f source (encSumFn (encFinFn m e) (encFinFn n e))) :
    ComputableInPolyTime (fun a => List.ofFn (f a ∘ Sum.inl) ++ List.ofFn (f a ∘ Sum.inr))
      source (encList e) :=
  (listAppend e).comp ((ofFn_finFn (sumFn_iff.mp hf).1).prod (ofFn_finFn (sumFn_iff.mp hf).2))

/-- Tabulate a padded rectangular table from a flat list and two computed unary dimensions.
The output is the word of the dependent table, as required by `enc_structure`. -/
theorem unflattenFinFn_word {m n : γ → ℕ} {xs : γ → List δ}
    (hm : ComputableInPolyTime m source encUnary)
    (hn : ComputableInPolyTime n source encUnary)
    (hx : ComputableInPolyTime xs source (encList e)) (fallback : δ) :
    ComputableInPolyTime (fun a => encFinFn (m a) (encFinFn (n a) e)
      (unflattenFinFn (m a) (n a) (xs a) fallback)) source encBits := by
  let cell (a : γ) (i j : ℕ) := (xs a).getD (i * n a + j) fallback
  have hrow := fst source encUnary
  have hcol := fst (encProd source encUnary) encUnary
  have hc := listGetDWithInput ((hx.comp hrow).comp hcol)
    (unary_add' ((unary_mul' (snd source encUnary) (hn.comp hrow)).comp hcol)
      (snd _ encUnary)) fallback
  have hr := listTabulate (g := fun p : γ × ℕ => cell p.1 p.2) (hn.comp hrow) hc
  have ht := listTabulate (g := fun a i => (List.range (n a)).map (cell a i)) hm hr
  apply ht.of_enc_eq
  intro a
  simp only [encBits_apply, rows_eq, List.map_range_eq_ofFn]
  rfl

end Turing.MultiTapeTM.ComputableInPolyTime
