/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Fixed-arity constraint languages and Boolean Schaefer polymorphisms

The existing CSP syntax is retained. A language over a domain `D` supplies `arity : Rel → ℕ` and
the existing list semantics `sem : Rel → List D → Bool`; only lists of the declared arity are used.
`CSP.WellFormed` checks this condition on every constraint, `CSP.relation` gives the `arity R`-ary
relation denoted by each symbol, and `CSP.HasPolymorphism` defines common coordinatewise
polymorphisms over arbitrary `D` (with `CSP.booleanRelation` as the `D = Bool` specialization).
The language, including its arities and truth tables, is fixed independently of the input instance
[Chen2006CSP], Definitions 3.1–3.3. Relation symbols need not be finite for these semantic
definitions.

`CSP.HasSchaeferPolymorphism` is the six-case Boolean criterion of [Chen2006CSP], Theorem 3.20.
The constants are **unary** operations: they preserve an empty relation vacuously. Empty and
nullary relations are allowed. This module defines the criterion, not its complexity dichotomy.

## Main definitions

* `Cslib.Logic.PL.CSP.WellFormed`, `Cslib.Logic.PL.CSP.validArity`: exact-arity condition and guard.
* `Cslib.Logic.PL.CSP.relation`, `Cslib.Logic.PL.CSP.booleanRelation`: a relation on its declared
  finite set of coordinates over an arbitrary domain `D` (and its `Bool` specialization).
* `Cslib.Logic.PL.CSP.HasPolymorphism`: a common polymorphism of all relations in a language.
* `Cslib.Logic.PL.CSP.HasSchaeferPolymorphism`: constants, AND, OR, majority or minority.
* `Cslib.Logic.PL.CSP.paritySem`: the Boolean relation alphabet selecting even or odd parity,
  the linear equations over `F₂` (`Cslib.Logic.PL.CSP.paritySem_three` at arity three).
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V J : Type*}

/-- Every constraint scope has the arity declared by its relation symbol. Repeated variables
are allowed and count as distinct positions in the scope. -/
@[expose] def WellFormed (arity : Rel → ℕ) (F : CSP Rel V) : Prop :=
  ∀ c ∈ F, c.scope.length = arity c.rel

/-- Executable exact-arity guard for an instance of a fixed constraint language. -/
@[expose] def validArity (arity : Rel → ℕ) (F : CSP Rel V) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)

/-- The exact-arity guard agrees with the semantic well-formedness condition. -/
@[simp] theorem validArity_eq_true_iff (arity : Rel → ℕ) (F : CSP Rel V) :
    validArity arity F = true ↔ WellFormed arity F := by
  simp [validArity, WellFormed, List.all_eq_true]

/-- Well-formedness is decidable by the executable exact-arity guard. -/
instance (arity : Rel → ℕ) (F : CSP Rel V) : Decidable (WellFormed arity F) :=
  decidable_of_iff (validArity arity F = true) (validArity_eq_true_iff arity F)

/-- The relation belonging to a symbol, evaluated only at its declared arity over domain `D`. -/
@[expose] def relation {D : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) (R : Rel) :
    Set (Fin (arity R) → D) :=
  {a | sem R (List.ofFn a) = true}

/-- Membership in `CSP.relation`. -/
@[simp] theorem mem_relation_iff {D : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {R : Rel} {a : Fin (arity R) → D} :
    a ∈ relation arity sem R ↔ sem R (List.ofFn a) = true :=
  Iff.rfl

/-- A satisfied exact-arity constraint witnesses that its relation is nonempty. -/
theorem relation_nonempty_of_eval {D : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {c : Constraint Rel V} (hc : c.scope.length = arity c.rel) {σ : V → D}
    (hσ : c.eval sem σ = true) : (relation arity sem c.rel).Nonempty := by
  refine ⟨fun i => σ (c.scope[i.val]'(hc.symm ▸ i.isLt)), ?_⟩
  rw [mem_relation_iff]
  have hof : (List.ofFn fun i : Fin (arity c.rel) =>
      σ (c.scope[i.val]'(hc.symm ▸ i.isLt))) = c.scope.map σ :=
    List.ext_getElem (by simp [hc]) fun j hj _ => by simp
  simpa only [hof, Constraint.eval] using hσ

/-- The Boolean (`D = Bool`) specialization of `CSP.relation`. -/
abbrev booleanRelation (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (R : Rel) :
    Set (Fin (arity R) → Bool) :=
  relation arity sem R

/-- A common coordinatewise polymorphism of a fixed constraint language over domain `D`. -/
@[expose] def HasPolymorphism {D : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (f : (J → D) → D) : Prop :=
  ∀ R, IsPolymorphism f (relation arity sem R)

/-- The six common-polymorphism cases of Boolean Schaefer: unary false, unary true, binary
AND, binary OR, ternary majority and ternary parity (minority). -/
@[expose] def HasSchaeferPolymorphism (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) : Prop :=
  HasPolymorphism arity sem (fun _ : Fin 1 → Bool => false) ∨
  HasPolymorphism arity sem (fun _ : Fin 1 → Bool => true) ∨
  HasPolymorphism arity sem (fun a : Fin 2 → Bool => a 0 && a 1) ∨
  HasPolymorphism arity sem (fun a : Fin 2 → Bool => a 0 || a 1) ∨
  HasPolymorphism arity sem (Cslib.majority 3) ∨
  HasPolymorphism arity sem (Cslib.parity 3)

/-- A unary constant preserves precisely those nonempty relations containing its constant
tuple. Empty relations impose no condition, unlike preservation by a nullary constant. -/
theorem hasPolymorphism_const_iff {D : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (b : D) :
    HasPolymorphism arity sem (fun _ : Fin 1 → D => b) ↔
      ∀ R, (relation arity sem R).Nonempty →
        (fun _ => b) ∈ relation arity sem R := by
  constructor
  · intro h R ⟨a, ha⟩
    exact h R (fun _ => a) (fun _ => ha)
  · intro h R a ha
    exact h R ⟨a 0, ha 0⟩

/-- The relation symbol `b` asks that the XOR of the local bits equal `b`. This semantics works
at every arity; the three-variable reduction in
`CslibFrontier.Computability.PCP.Approximation.ThreeXOR` explicitly assumes scopes of length
three. -/
@[expose] def paritySem (b : Bool) (bits : List Bool) : Bool :=
  bits.foldl Bool.xor false == b

/-- On three bits, `paritySem` is precisely the three-variable XOR equation. -/
@[simp]
theorem paritySem_three (b x y z : Bool) :
    paritySem b [x, y, z] = ((x ^^ y ^^ z) == b) := by
  cases x <;> rfl

end Cslib.Logic.PL.CSP
