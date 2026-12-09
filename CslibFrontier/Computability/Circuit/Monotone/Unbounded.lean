/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Monotone.Basic

/-!
# Monotone circuits of unbounded fan-in

The basis of conjunction and disjunction of `m` arguments, for every `m`, without negation. The
constants are the conjunction and the disjunction of no arguments. `MonotoneAC i` is the class of
languages decided by such circuits of polynomial size and depth `O((log n) ^ i)`, the monotone
version of `ACⁱ` [Arora and Barak, Section 6.7][AroraBarak09] (`Cslib.Circuits.Boolean.AC`). The
classes are nonuniform.

## Main definitions

* `Cslib.Circuits.Monotone.Unbounded.signature`, `Cslib.Circuits.Monotone.Unbounded.interpretation`:
  the basis.
* `Cslib.Circuits.Monotone.Unbounded.ofBinary`: the monotone basis of fan-in two inside it.
* `Cslib.Circuits.Monotone.MonotoneAC`: the monotone `AC` hierarchy.

## Main results

* `Cslib.Circuits.Monotone.MonotoneAC_subset_AC`: **monotone `ACⁱ ⊆ ACⁱ`**.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Monotone

namespace Unbounded

/-- Conjunction and disjunction of `m` arguments, for every `m`. -/
inductive Op where
  /-- Conjunction of `m` arguments. -/
  | and (m : ℕ)
  /-- Disjunction of `m` arguments. -/
  | or (m : ℕ)
  deriving DecidableEq

/-- The arity of an operation. -/
abbrev Op.arity : Op → ℕ
  | .and m => m
  | .or m => m

/-- The signature of conjunction and disjunction of unbounded fan-in. It is reducible, so that case
analysis on its operations sees their arities. -/
abbrev signature : Signature :=
  ⟨Op, Op.arity⟩

/-- The Boolean meaning of the operations. -/
@[expose] def interpretation : Interpretation signature Bool
  | .and _, x => decide (∀ j, x j = true)
  | .or _, x => decide (∃ j, x j = true)

/-- `interpretation (.and m)` is `true` exactly when all `m` arguments are `true`. -/
@[simp] theorem interpretation_and (m : ℕ) (x : Fin m → Bool) :
    interpretation (.and m) x = decide (∀ j, x j = true) :=
  rfl

/-- `interpretation (.or m)` is `true` exactly when at least one of its `m` arguments is `true`. -/
@[simp] theorem interpretation_or (m : ℕ) (x : Fin m → Bool) :
    interpretation (.or m) x = decide (∃ j, x j = true) :=
  rfl

/-- The monotone basis of fan-in two inside the basis of unbounded fan-in: the constants are the
conjunction and the disjunction of nothing. -/
def ofBinary : Monotone.signature.Hom signature where
  toFun
    | .const true => .and 0
    | .const false => .or 0
    | .and => .and 2
    | .or => .or 2
  arity_eq op := by rcases op with (_ | _) | _ | _ <;> rfl

/-- The embedding `ofBinary` preserves the meaning of every operation. -/
instance preserves_ofBinary : ofBinary.Preserves Monotone.interpretation interpretation :=
  ⟨fun op x => by
    rcases op with (_ | _) | _ | _
    · exact decide_eq_false fun ⟨j, _⟩ => j.elim0
    · exact decide_eq_true fun j => j.elim0
    · change decide (∀ j : Fin 2, x (Fin.cast rfl j) = true) = (x 0 && x 1)
      simp [Fin.forall_fin_two, Bool.decide_and]
    · change decide (∃ j : Fin 2, x (Fin.cast rfl j) = true) = (x 0 || x 1)
      simp [Fin.exists_fin_two, Bool.decide_or]⟩

/-- The monotone basis of unbounded fan-in inside the De Morgan basis of unbounded fan-in. -/
def toDeMorgan : signature.Hom Boolean.Unbounded.signature where
  toFun
    | .and m => .and m
    | .or m => .or m
  arity_eq op := by cases op <;> rfl

/-- The embedding `toDeMorgan` preserves the meaning of every operation. -/
instance preserves_toDeMorgan :
    toDeMorgan.Preserves interpretation Boolean.Unbounded.interpretation :=
  ⟨fun op _ => by cases op <;> rfl⟩

end Unbounded

/-- **Monotone `ACⁱ`**: polynomial size and depth `O((log n) ^ i)` with AND and OR gates of
unbounded fan-in and no negation. -/
@[expose] def MonotoneAC (i : ℕ) : Set (Language Bool) :=
  Boolean.PolylogDepth Unbounded.interpretation i

/-- The monotone `AC` hierarchy is monotone in the exponent. -/
theorem MonotoneAC_mono {i j : ℕ} (hij : i ≤ j) : MonotoneAC i ⊆ MonotoneAC j :=
  Boolean.PolylogDepth.mono_exponent hij

/-- **Monotone `ACⁱ ⊆ ACⁱ`.** -/
theorem MonotoneAC_subset_AC (i : ℕ) : MonotoneAC i ⊆ Boolean.AC i :=
  Boolean.PolylogDepth.mono Unbounded.toDeMorgan

end Cslib.Circuits.Monotone
