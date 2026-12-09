module
-- upstream: local-only (tests)

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.QueryComplexity.Defs
import CslibFrontier.Foundations.Data.BitString.Toggle
import Mathlib.Data.Fin.VecNotation

/-! # Checked examples of `Cslib.BitString` coordinate toggling and cube update lemmas -/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.BitString.Toggle

open Cslib Cslib.BitString Finset
open scoped BigOperators

-- Definitional equality with upstream `Cslib.BitString.flipBlock` on `Fin n`.
example {n : ℕ} (B : Finset (Fin n)) (x : BitString n) :
    toggleOn B x = flipBlock B x := rfl

-- Concrete toggle evaluations on `Fin 3` and on a non-`Fin` coordinate type (`Bool`).
example :
    toggleOn ({0, 2} : Finset (Fin 3)) ![true, false, false] = ![false, false, true] ∧
      toggleOn (∅ : Finset Bool) (fun b => b) = (fun b => b) ∧
      toggleOn ({true} : Finset Bool) (fun _ => false) true = true ∧
      toggleOn ({true} : Finset Bool) (fun _ => false) false = false ∧
      toggleOn ({0, 2} : Finset (Fin 3)) (fun _ => false) 2 = true ∧
      toggleOn (Finset.univ.filter fun i : Fin 3 =>
          (![true, false, false] : BitString 3) i ≠ ![false, true, false] i)
        ![true, false, false] = ![false, true, false] := by
  refine ⟨by decide, toggleOn_empty _, ?_, ?_, ?_, toggleOn_filter_ne _ _⟩
  · simp
  · exact toggleOn_singleton_of_ne (by decide) _
  · rw [toggleOn_false]; decide

-- Involution, singleton update, insert factorization, and membership-iff agreement.
example {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ι → Bool) (i : ι) (hi : i ∉ T) :
    toggleOn T (toggleOn T x) = x ∧
      toggleOn {i} x = Function.update x i (!x i) ∧
      toggleOn (insert i T) x = toggleOn {i} (toggleOn T x) ∧
      toggleOn T x i = x i :=
  ⟨toggleOn_toggleOn T x, toggleOn_singleton i x, toggleOn_insert hi,
    toggleOn_apply_of_notMem hi⟩

example {ι : Type*} [DecidableEq ι] {T U : Finset ι} {i : ι} (h : i ∈ T ↔ i ∈ U)
    (x : ι → Bool) :
    toggleOn T x i = toggleOn U x i :=
  toggleOn_apply_eq_of_iff h

example {ι : Type*} [DecidableEq ι] (T : Finset ι) : Function.Involutive (toggleOn T) :=
  toggleOn_involutive T

-- Pivotal coordinate existence, update-equivalence, and single-flip injectivity.
example : ∃ x : Bool → Bool, ∃ i : Bool,
    (fun y => y true) (Function.update x i (!x i)) ≠ (fun y => y true) x :=
  exists_pivotal_update_of_nonconstant (f := fun y : Bool → Bool => y true)
    ⟨fun _ => false, fun _ => true, by decide⟩

example {ι α : Type*} [DecidableEq ι] (f : (ι → Bool) → α) (i : ι) (x : ι → Bool) :
    f (Function.update x i false) = f (Function.update x i true) ↔
      f (Function.update x i (!x i)) = f x :=
  apply_update_false_eq_true_iff_flip f i x

example (x : Fin 3 → Bool) :
    Function.Injective fun i => Function.update x i (!x i) :=
  update_flip_injective x

-- Computable `isolatedPoints` via `decide` on parity (every point is isolated) and negation.
private def xor2 (x : BitString 2) : Bool := x 0 ^^ x 1

example :
    (isolatedPoints xor2 true).card = 2 ∧
      ![true, false] ∈ isolatedPoints xor2 true ∧
      isolatedPoints (fun x => !xor2 x) false = isolatedPoints xor2 true :=
  ⟨by decide, by decide, isolatedPoints_not xor2 false⟩

-- Cube sums and expectations under single-coordinate updates.
example (i : Fin 3) (F : (Fin 3 → Bool) → ℕ) :
    ∑ x, F (Function.update x i (!x i)) = ∑ x, F x :=
  sum_update_flip i F

example (i : Fin 3) (F : (Fin 3 → Bool) → ℚ) :
    𝔼 x, F (Function.update x i (!x i)) = 𝔼 x, F x :=
  expect_update_flip i F

example (i : Fin 3) (φ : (Fin 3 → Bool) → ℕ) :
    ∑ x, (φ (Function.update x i false) + φ (Function.update x i true)) =
      ∑ x, φ x + ∑ x, φ x :=
  sum_update_false_add_true i φ

end CslibFrontierTests.Foundations.Data.BitString.Toggle
