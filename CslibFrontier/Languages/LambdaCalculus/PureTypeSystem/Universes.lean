/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Morphism

/-!
# Predicative universes and universe translation

Natural-number sorts have the axioms `i : i + 1` and product rules `(i, j, max i j)`. This is
a predicative pure type system without an implicit cumulativity rule. Raising every universe
index by a fixed amount preserves arbitrary derivations. Sort axioms and product formation
are functional. The maximum rule supports dependent products across arbitrary universe levels.

## Main results

* `Universes.raise_typing`: every derivation can be shifted uniformly to higher universe levels.
* `Universes.functional`: universe axioms and product formation have unique results.
* `Universes.identity_typing`: the polymorphic identity is derivable at every universe level.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem.Universes

/-- Predicative universes with successor axioms and maximum product levels. -/
@[expose] def specification : Specification Nat where
  axioms i j := j = i + 1
  rule i j k := k = max i j

/-- Universe axioms and product formation have unique result sorts. -/
theorem functional : specification.Functional where
  axiom_unique h h' := h.trans h'.symm
  rule_unique h h' := h.trans h'.symm

/-- Uniformly raise every universe in a typing derivation by the same natural number. -/
theorem raise_typing (k : Nat) {Γ : List (Term Nat)} {t A : Term Nat}
    (h : Typing specification Γ t A) :
    Typing specification (Γ.map (Term.mapSorts (· + k)))
      (t.mapSorts (· + k)) (A.mapSorts (· + k)) := by
  apply h.map
    { sortMap := (· + k)
      map_axioms := ?_
      map_rule := ?_ }
  · intro i j h
    change j + k = (i + k) + 1
    change j = i + 1 at h
    omega
  · intro i j r h
    change r + k = max (i + k) (j + k)
    change r = max i j at h
    omega

/-- Identity polymorphic over the types of one universe level. -/
@[expose] def identity (i : Nat) : Term Nat :=
  .lam (.sort i) (.lam (.bvar 0) (.bvar 0))

/-- The type of the universe-polymorphic identity. -/
@[expose] def identityType (i : Nat) : Term Nat :=
  .pi (.sort i) (.pi (.bvar 0) (.bvar 1))

/-- Every universe level supports the closed polymorphic identity. -/
theorem identity_typing (i : Nat) : Typing specification [] (identity i) (identityType i) := by
  have hs : Typing specification [] (.sort i) (.sort (i + 1)) := .sort rfl
  have hA : Typing specification [.sort i] (.bvar 0) (.sort i) := .var hs
  have hi : specification.rule i i i := by simp [specification]
  have ht : Typing specification [.sort i] (.pi (.bvar 0) (.bvar 1)) (.sort i) :=
    .pi hA (.weaken hA hA) hi
  have hid : Typing specification [.sort i] (.lam (.bvar 0) (.bvar 0))
      (.pi (.bvar 0) (.bvar 1)) := .lam hA (.weaken hA hA) hi (.var hA)
  exact .lam hs ht (show specification.rule (i + 1) i (i + 1) by
    simp [specification, Nat.le_succ]) hid

end Cslib.LambdaCalculus.PureTypeSystem.Universes
