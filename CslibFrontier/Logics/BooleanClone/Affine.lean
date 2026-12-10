/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Logics.BooleanClone.Basic
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Tactic.FinCases

/-!
# Affine Boolean clones and the four-ary even-parity invariant

This module defines the four-ary even-parity relation
`{(x₀, x₁, x₂, x₃) ∈ Bool⁴ | x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = false}` (`evenParity4`), proves that preserving
`evenParity4` is equivalent to `Cslib.BitString.IsAffine`
(`isPolymorphism_evenParity4_iff_isAffine`), and proves that every operation in a positive-arity
Boolean clone containing ternary parity (`Cslib.parity 3`) and omitting both binary disjunction
(`Cslib.Logic.BooleanClone.orOp`) and ternary majority (`Cslib.majority 3`) preserves
`evenParity4`. Together with the four-generator Boolean clone classification, this isolates the
affine branch of Post's lattice for relational-clone and polymorphism-based constraint satisfaction
arguments.

## Main definitions

* `Cslib.Logic.BooleanClone.evenParity4`: the four-ary even-parity relation on `Bool`.

## Main results

* `Cslib.Logic.BooleanClone.evenParity4_selfDual`: `evenParity4` is closed under
  coordinatewise Boolean negation.
* `Cslib.Logic.BooleanClone.evenParity4_separatesCoordinates`: distinct coordinates are
  separated by tuples in `evenParity4`.
* `Cslib.Logic.BooleanClone.isPolymorphism_evenParity4_of_parity_clone`: every
  positive-arity operation in a Boolean clone containing ternary parity and excluding `orOp` and
  `majority 3` preserves `evenParity4`.
* `Cslib.Logic.BooleanClone.isPolymorphism_evenParity4_iff_isAffine`: preserving `evenParity4` is
  equivalent to `Cslib.BitString.IsAffine`.
-/

public section

namespace Cslib.Logic.BooleanClone

/-- The four-ary even-parity relation on `Bool`: tuples `(x₀, x₁, x₂, x₃)` with
`x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = false`. -/
@[expose] def evenParity4 : Set (Fin 4 → Bool) :=
  {a | ((a 0 ^^ a 1) ^^ (a 2 ^^ a 3)) = false}

/-- The four-ary even-parity relation is nonempty (inhabited by the all-`false` tuple). -/
theorem evenParity4_nonempty : evenParity4.Nonempty :=
  ⟨fun _ => false, rfl⟩

/-- The four-ary even-parity relation is closed under coordinatewise Boolean negation. -/
theorem evenParity4_selfDual {a : Fin 4 → Bool} (ha : a ∈ evenParity4) :
    (fun i => !(a i)) ∈ evenParity4 :=
  (by decide : ∀ x y z w : Bool, ((x ^^ y) ^^ (z ^^ w)) = false →
    ((!x ^^ !y) ^^ (!z ^^ !w)) = false) (a 0) (a 1) (a 2) (a 3) ha

/-- Distinct coordinates of `evenParity4` are separated by tuples in the relation. -/
theorem evenParity4_separatesCoordinates {i j : Fin 4} (hij : i ≠ j) :
    ∃ a ∈ evenParity4, a i ≠ a j := by
  let u : Fin 4 → Bool := ![true, true, false, false]
  let v : Fin 4 → Bool := ![true, false, true, false]
  by_cases h : u i ≠ u j
  · exact ⟨u, rfl, h⟩
  · refine ⟨v, rfl, ?_⟩
    revert i j hij h
    decide

/-- Every positive-arity operation in a Boolean clone containing `Cslib.parity 3` and omitting
`Cslib.Logic.BooleanClone.orOp` and `Cslib.majority 3` preserves the four-ary even-parity relation
`evenParity4`. -/
theorem isPolymorphism_evenParity4_of_parity_clone (C : Cslib.Logic.BooleanClone)
    (hpar : Cslib.parity 3 ∈ C.operations 3)
    (hor : Cslib.Logic.BooleanClone.orOp ∉ C.operations 2)
    (hmaj : Cslib.majority 3 ∉ C.operations 3)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ C.operations n) :
    Cslib.Logic.IsPolymorphism f evenParity4 := by
  have hminor4 {k : ℕ} {G : (Fin 4 → Bool) → Bool} (hG : G ∈ C.operations 4)
      (i₀ i₁ i₂ i₃ : Fin k) :
      (fun x : Fin k → Bool => G ![x i₀, x i₁, x i₂, x i₃]) ∈ C.operations k := by
    convert C.minor (by decide) i₀.pos hG ![i₀, i₁, i₂, i₃] using 3
    funext i
    fin_cases i <;> rfl
  have hsquare : ∀ (H : (Fin 4 → Bool) → Bool), H ∈ C.operations 4 →
      (((H ![false, true, true, true] ^^ H ![false, true, true, false]) ^^
        (H ![false, true, false, true] ^^ H ![false, true, false, false])) = true) → False := by
    intro H hH hbad
    have hpar3 : (fun x : Fin 3 → Bool => ((x 0 ^^ x 1) ^^ x 2)) ∈ C.operations 3 :=
      (by decide : Cslib.parity 3 = fun x => ((x 0 ^^ x 1) ^^ x 2)) ▸ hpar
    have hxor3 {f₀ f₁ f₂ : (Fin 4 → Bool) → Bool}
        (h₀ : f₀ ∈ C.operations 4) (h₁ : f₁ ∈ C.operations 4) (h₂ : f₂ ∈ C.operations 4) :
        (fun x => ((f₀ x ^^ f₁ x) ^^ f₂ x)) ∈ C.operations 4 :=
      C.comp (m := 3) (n := 4) (by decide) (by decide) hpar3 (g := ![f₀, f₁, f₂])
        (Fin.forall_fin_succ.mpr ⟨h₀, Fin.forall_fin_two.mpr ⟨h₁, h₂⟩⟩)
    let r : (Fin 4 → Bool) → Bool := fun x =>
      (H x ^^ H ![x 0, x 1, x 2, x 0]) ^^ H ![x 0, x 1, x 0, x 3]
    have hr : r ∈ C.operations 4 := hxor3 hH (hminor4 hH 0 1 2 0) (hminor4 hH 0 1 0 3)
    let s : (Fin 4 → Bool) → Bool := fun x => (r x ^^ r ![x 0, x 1, x 0, x 0]) ^^ x 0
    have hs : s ∈ C.operations 4 := hxor3 hr (hminor4 hr 0 1 0 0) (C.projection 0)
    let t : (Fin 3 → Bool) → Bool := fun u => s ![u 0, u 1, u 1, u 2]
    have ht : t ∈ C.operations 3 := hminor4 hs 0 1 1 2
    have ht_eq (u0 u1 u2 : Bool) : t ![u0, u1, u2] =
        (((H ![u0, u1, u1, u2] ^^ H ![u0, u1, u1, u0]) ^^
          (H ![u0, u1, u0, u2] ^^ H ![u0, u1, u0, u0])) ^^ u0) := by
      dsimp only [t, s, r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact (by decide : ∀ a b c d e : Bool,
        ((((a ^^ b) ^^ c) ^^ ((d ^^ d) ^^ d)) ^^ e) = (((a ^^ b) ^^ (c ^^ d)) ^^ e)) _ _ _ _ _
    have ht_eq1 (u0 u2 : Bool) : t ![u0, u0, u2] = u0 := by
      rw [ht_eq, Bool.xor_self, Bool.false_xor]
    have ht_eq2 (u0 u1 : Bool) : t ![u0, u1, u0] = u0 := by
      rw [ht_eq, Bool.xor_self, Bool.xor_self, Bool.false_xor, Bool.false_xor]
    have ht011 : t ![false, true, true] = true := by
      rw [ht_eq, hbad, Bool.xor_false]
    cases ht100 : t ![true, false, false]
    · apply hmaj
      convert ht using 1
      funext u
      rw [show u = ![u 0, u 1, u 2] from funext fun i => by fin_cases i <;> rfl]
      cases u 0 <;> cases u 1 <;> cases u 2 <;>
        simp only [ht_eq1, ht_eq2, ht011, ht100] <;> decide
    · apply hor
      convert C.minor (m := 3) (n := 2) (by decide) (by decide) ht ![0, 1, 1] using 1
      funext u
      rw [show u ∘ ![0, 1, 1] = ![u 0, u 1, u 1] from funext fun i => by fin_cases i <;> rfl]
      cases h0 : u 0 <;> cases h1 : u 1 <;>
        simp only [orOp, h0, h1, ht_eq1, ht011, ht100] <;> decide
  intro a ha
  by_contra hnot
  let basisRow : Fin 4 → Fin 4 → Bool :=
    ![![false, true, true, true], ![false, true, false, false],
      ![false, false, true, false], ![false, false, false, true]]
  let expr : (Fin 4 → Bool) → (Fin 4 → Bool) → Bool := fun t x =>
    match t 0, t 1, t 2 with
    | false, false, false => x 0
    | true, true, false => x 1
    | true, false, true => x 2
    | true, false, false => x 3
    | false, true, true => Cslib.parity 3 (x ∘ ![0, 1, 2])
    | false, true, false => Cslib.parity 3 (x ∘ ![0, 1, 3])
    | false, false, true => Cslib.parity 3 (x ∘ ![0, 2, 3])
    | true, true, true => Cslib.parity 3 (x ∘ ![1, 2, 3])
  have hexpr_val (t : Fin 4 → Bool) (ht : t ∈ evenParity4) (j : Fin 4) :
      expr t (basisRow j) = t j :=
    (by decide : ∀ t : Fin 4 → Bool, ((t 0 ^^ t 1) ^^ (t 2 ^^ t 3)) = false →
      ∀ j : Fin 4, expr t (basisRow j) = t j) t ht j
  have hexpr_mem (t : Fin 4 → Bool) : expr t ∈ C.operations 4 := by
    unfold expr
    cases t 0 <;> cases t 1 <;> cases t 2 <;>
      first | exact C.projection _ | exact C.minor (by decide) (by decide) hpar _
  let h : (Fin 4 → Bool) → Bool := fun x => f (fun i => expr (a i) x)
  have hh_mem : h ∈ C.operations 4 :=
    C.comp (m := n) (n := 4) (C.arity_pos hf) (by decide) hf (fun i => hexpr_mem (a i))
  have hh_row (j : Fin 4) : h (basisRow j) = f (fun i => a i j) :=
    congrArg f (funext fun i => hexpr_val (a i) (ha i) j)
  have hh_bad : (((h (basisRow 0) ^^ h (basisRow 1)) ^^
      (h (basisRow 2) ^^ h (basisRow 3))) = true) := by
    rw [hh_row 0, hh_row 1, hh_row 2, hh_row 3]
    exact Bool.eq_true_of_not_eq_false hnot
  rcases (by decide : ∀ v1 v2 v3 v4 v5 v6 v7 : Bool,
      ((v1 ^^ v4) ^^ (v5 ^^ v6)) = true →
      ((v1 ^^ v2) ^^ (v3 ^^ v4)) = true ∨
      ((v2 ^^ v4) ^^ (v5 ^^ v7)) = true ∨
      ((v3 ^^ v4) ^^ (v6 ^^ v7)) = true)
      (h ![false, true, true, true]) (h ![false, true, true, false])
      (h ![false, true, false, true]) (h ![false, true, false, false])
      (h ![false, false, true, false]) (h ![false, false, false, true])
      (h ![false, false, false, false]) hh_bad with hb1 | hb2 | hb3
  · exact hsquare h hh_mem hb1
  · exact hsquare _ (hminor4 hh_mem 0 2 3 0) hb2
  · exact hsquare _ (hminor4 hh_mem 0 2 0 3) hb3

/-- Preserving `evenParity4` is equivalent to `BitString.IsAffine`. -/
theorem isPolymorphism_evenParity4_iff_isAffine {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPolymorphism f evenParity4 ↔ BitString.IsAffine f := by
  have hiff : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = false ↔ d = a + b + c := by decide
  constructor
  · intro hf x y z
    exact (hiff _ _ _ _).mp
      (hf (fun j ↦ ![x j, y j, z j, (x + y + z) j]) fun j ↦ (hiff _ _ _ _).mpr rfl)
  · intro hf a ha
    have h3 : (fun j ↦ a j 3) = (fun j ↦ a j 0) + (fun j ↦ a j 1) + (fun j ↦ a j 2) :=
      funext fun j ↦ (hiff _ _ _ _).mp (ha j)
    have haff := hf (fun j ↦ a j 0) (fun j ↦ a j 1) (fun j ↦ a j 2)
    rw [← h3] at haff
    exact (hiff _ _ _ _).mpr haff

end Cslib.Logic.BooleanClone
