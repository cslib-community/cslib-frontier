/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Scoped variables and typed environments

A `ScopedVar Γ i` is a typed de Bruijn index selecting a binder of sort `i` from a context `Γ`,
with the head as the nearest binder. `ScopedEnv D Γ` assigns to each variable of sort `i` in `Γ`
a value in `D i`. This module provides definitions and interface simplification lemmas shared by
first-order operator logics (where sorts are relation arities) and second-order least-fixed-point
logic (where sorts are mixed-tuple shapes).

## Main definitions

* `Cslib.Logic.ScopedVar`: typed de Bruijn index into a list of sorts, with `split` and `lift`.
* `Cslib.Logic.ScopedEnv`: sort-indexed valuation of a context, with `empty`, `cons`, and
  `append`.
-/

public section

universe u v

namespace Cslib.Logic

/-- A typed de Bruijn index into a context `Γ`, with the head as the nearest binder. -/
inductive ScopedVar {ι : Type u} : List ι → ι → Type u
  /-- The most recently bound variable. -/
  | here {Γ : List ι} {i : ι} : ScopedVar (i :: Γ) i
  /-- A variable bound before the most recent binder. -/
  | there {Γ : List ι} {i j : ι} : ScopedVar Γ i → ScopedVar (j :: Γ) i

namespace ScopedVar

/-- Distinguish a locally bound variable from a variable in the outer context. -/
@[expose] def split {ι : Type u} {Γ : List ι} {i : ι} (Δ : List ι) :
    ScopedVar (Δ ++ Γ) i → ScopedVar Δ i ⊕ ScopedVar Γ i :=
  match Δ with
  | [] => fun r => .inr r
  | _ :: Δ => fun r => match r with
    | .here => .inl .here
    | .there r => match split Δ r with
      | .inl r => .inl (.there r)
      | .inr r => .inr r

/-- Lift an outer variable through a list of new binders. -/
@[expose] def lift {ι : Type u} {Γ : List ι} {i : ι} (Δ : List ι) (r : ScopedVar Γ i) :
    ScopedVar (Δ ++ Γ) i :=
  match Δ with
  | [] => r
  | _ :: Δ => .there (lift Δ r)

/-- Splitting a lifted variable recovers the outer variable. -/
@[simp] theorem split_lift {ι : Type u} {Γ : List ι} {i : ι} (Δ : List ι) (r : ScopedVar Γ i) :
    split Δ (lift Δ r) = .inr r := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => simp [split, lift, ih]

end ScopedVar

/-- A valuation of all variables in a typed context `Γ`, assigning each variable of sort `i`
a value in `D i`. -/
@[ext]
structure ScopedEnv {ι : Type u} (D : ι → Type v) (Γ : List ι) where
  /-- Look up the value assigned to a variable in the context. -/
  get : ∀ {i}, ScopedVar Γ i → D i

namespace ScopedEnv

instance {ι : Type u} {D : ι → Type v} {Γ : List ι} :
    CoeFun (ScopedEnv D Γ) (fun _ => ∀ {i}, ScopedVar Γ i → D i) where
  coe e := e.get

/-- The unique valuation of an empty context. -/
@[expose] def empty {ι : Type u} {D : ι → Type v} : ScopedEnv D [] :=
  ⟨fun r => nomatch r⟩

/-- Extend a valuation by local values, without changing the outer values. -/
@[expose] def append {ι : Type u} {D : ι → Type v} {Γ Δ : List ι}
    (δ : ScopedEnv D Δ) (outer : ScopedEnv D Γ) : ScopedEnv D (Δ ++ Γ) :=
  ⟨fun r => Sum.elim (fun r => δ r) (fun r => outer r) (r.split Δ)⟩

/-- Add one value as the nearest binder. -/
@[expose] def cons {ι : Type u} {D : ι → Type v} {Γ : List ι} {i : ι}
    (x : D i) (outer : ScopedEnv D Γ) : ScopedEnv D (i :: Γ) :=
  ⟨fun
    | .here => x
    | .there r => outer r⟩

/-- Looking up the nearest binder in an extended valuation returns the newly bound value. -/
@[simp] theorem cons_here {ι : Type u} {D : ι → Type v} {Γ : List ι} {i : ι}
    (x : D i) (outer : ScopedEnv D Γ) : cons x outer .here = x := rfl

/-- Looking up an outer variable in an extended valuation ignores the new binder. -/
@[simp] theorem cons_there {ι : Type u} {D : ι → Type v} {Γ : List ι} {i j : ι}
    (x : D j) (outer : ScopedEnv D Γ) (r : ScopedVar Γ i) :
    cons x outer (.there r) = outer r := rfl

/-- Extending by an empty context leaves a valuation unchanged. -/
@[simp] theorem append_empty {ι : Type u} {D : ι → Type v} {Γ : List ι}
    (outer : ScopedEnv D Γ) : append empty outer = outer := rfl

/-- Extending by a `cons` valuation commutes with `append`. -/
@[simp] theorem append_cons {ι : Type u} {D : ι → Type v} {Γ Δ : List ι} {i : ι}
    (x : D i) (δ : ScopedEnv D Δ) (outer : ScopedEnv D Γ) :
    append (cons x δ) outer = cons x (append δ outer) := by
  ext j r
  cases r with
  | here => rfl
  | there r =>
    simp only [append, cons, ScopedVar.split]
    cases r.split Δ <;> rfl

/-- Outer variables retain their meanings under a binder. -/
@[simp] theorem append_lift {ι : Type u} {D : ι → Type v} {Γ Δ : List ι}
    (δ : ScopedEnv D Δ) (outer : ScopedEnv D Γ) {i : ι} (r : ScopedVar Γ i) :
    append δ outer (r.lift Δ) = outer r := by
  simp [append]

end ScopedEnv

end Cslib.Logic
