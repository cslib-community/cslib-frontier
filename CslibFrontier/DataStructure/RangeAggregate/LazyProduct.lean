/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Which uniform updates can use a segment's length and product?

A segment cache containing only its length and ordered product cannot in general support an
arbitrary elementwise update. `Compatible f` states the exact information requirement: two
segments with the same cached information still have the same product after applying `f`.

For a monoid of input values and a group of output values, `compatible_iff_affine` proves that
this happens precisely when `f x = c * φ x`, where `φ` is a monoid homomorphism and `c`
commutes with its image. The updated product is then `c ^ length * φ product`.
Neither monoid is assumed commutative. The necessity proof uses only pairs of elements;
`compatible_iff_pairs` makes this finite arity criterion explicit and works even when the output
is only a monoid.

`SegmentSummary.mapAffine_correct` is the cache-level client. The result classifies which
uniform updates this particular cache can represent; it does not assert a machine running time.
This is a direct algebraic development, with no claim of priority for the characterization.

## Main definitions

* `Compatible`: preservation of the information in a length-and-product cache.
* `SegmentSummary`: the cached length and ordered product of a segment.
* `SegmentSummary.mapAffine`: update a cache using an affine homomorphism.

## Main results

* `compatible_iff_affine`: complete algebraic characterization of compatible updates.
* `compatible_iff_pairs`: checking pairs suffices for all finite segments.
* `leftMul_compatible_iff`: uniform left multiplication works exactly for central multipliers.
* `SegmentSummary.mapAffine_correct`: the concrete summary update agrees with elementwise mapping.
-/

public section

namespace Cslib.DataStructure.RangeAggregate

variable {M N : Type*} [Monoid M]

section Monoid

variable [Monoid N]

/-- An elementwise update is compatible with a length-and-product cache if equal cache values
imply equal updated products. Lists retain their order; commutativity is not assumed. -/
@[expose] def Compatible (f : M → N) : Prop :=
  ∀ xs ys : List M, xs.length = ys.length → xs.prod = ys.prod →
    (xs.map f).prod = (ys.map f).prod

/-- Ordered products of affine homomorphic images depend only on length and product.
Commutation is required only between the constant and the homomorphism's image. -/
theorem prod_map_affine (c : N) (φ : M →* N) (hc : ∀ x, Commute c (φ x))
    (xs : List M) :
    (xs.map (fun x => c * φ x)).prod = c ^ xs.length * φ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, map_mul]
    calc
      c * φ x * (c ^ xs.length * φ xs.prod) =
          c * ((φ x * c ^ xs.length) * φ xs.prod) := by simp only [mul_assoc]
      _ = c * ((c ^ xs.length * φ x) * φ xs.prod) := by
        rw [((hc x).symm.pow_right xs.length).eq]
      _ = c ^ (xs.length + 1) * (φ x * φ xs.prod) := by
        rw [pow_succ']
        simp only [mul_assoc]

/-- Equality on pairs with the same product is sufficient for compatibility on all lengths,
even without inverses. The equation is necessary by comparing `[x,y]` with `[x*y,1]`. -/
theorem compatible_iff_pairs (f : M → N) :
    Compatible f ↔ ∀ x y, f x * f y = f (x * y) * f 1 := by
  constructor
  · intro h x y
    simpa using h [x, y] [x * y, 1] rfl (by simp)
  · intro hm
    have hmap (x : M) (xs : List M) :
        ((x :: xs).map f).prod = f ((x :: xs).prod) * f 1 ^ xs.length := by
      induction xs generalizing x with
      | nil => simp
      | cons y xs ih =>
        have hi := ih y
        simp only [List.map_cons, List.prod_cons] at hi
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [hi, ← mul_assoc, hm, mul_assoc, pow_succ']
    intro xs ys hlen hprod
    cases xs with
    | nil =>
      have : ys = [] := List.length_eq_zero_iff.mp hlen.symm
      subst ys
      rfl
    | cons x xs =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        rw [hmap, hmap, hprod, Nat.succ.inj hlen]

/-- The data cached for one segment. -/
structure SegmentSummary (M : Type*) where
  /-- Number of elements, needed even when their product is the identity. -/
  length : ℕ
  /-- Product in left-to-right order. -/
  product : M
  deriving DecidableEq, Repr

namespace SegmentSummary

/-- Compute the semantic cache value of a segment. -/
@[expose] def ofList (xs : List M) : SegmentSummary M :=
  ⟨xs.length, xs.prod⟩

/-- Apply an affine homomorphism directly to the cached summary. Its correctness condition
is stated in `mapAffine_correct`. -/
@[expose] def mapAffine (c : N) (φ : M →* N) (s : SegmentSummary M) : SegmentSummary N :=
  ⟨s.length, c ^ s.length * φ s.product⟩

/-- The cached update equals recomputing the summary after updating every element. -/
theorem mapAffine_correct (c : N) (φ : M →* N) (hc : ∀ x, Commute c (φ x))
    (xs : List M) :
    mapAffine c φ (ofList xs) = ofList (xs.map fun x => c * φ x) := by
  simp only [mapAffine, ofList, List.length_map, prod_map_affine c φ hc]

end SegmentSummary

end Monoid

section Group

variable [Group N]

/-- The pair criterion constructs the normalized homomorphism rather than assuming one. -/
private theorem affine_of_pairs (f : M → N)
    (hmul : ∀ x y, f x * f y = f (x * y) * f 1) :
    ∃ c : N, ∃ φ : M →* N, (∀ x, Commute c (φ x)) ∧ ∀ x, f x = c * φ x := by
  have hc (x : M) : Commute (f 1) (f x) := by
    change f 1 * f x = f x * f 1
    simpa only [one_mul] using hmul 1 x
  let φ : M →* N :=
    { toFun := fun x => (f 1)⁻¹ * f x
      map_one' := inv_mul_cancel (f 1)
      map_mul' := by
        intro x y
        calc
          (f 1)⁻¹ * f (x * y) =
              (f 1)⁻¹ * (f x * f y * (f 1)⁻¹) := by
            rw [hmul x y]
            simp only [mul_inv_cancel_right]
          _ = (f 1)⁻¹ * (f x * ((f 1)⁻¹ * f y)) := by
            rw [mul_assoc (f x) (f y) ((f 1)⁻¹), ← (hc y).inv_left.eq]
          _ = ((f 1)⁻¹ * f x) * ((f 1)⁻¹ * f y) := (mul_assoc _ _ _).symm }
  refine ⟨f 1, φ, ?_, ?_⟩
  · intro x
    exact (Commute.inv_right_self (f 1)).mul_right (hc x)
  · intro x
    exact (mul_inv_cancel_left (f 1) (f x)).symm

/-- An elementwise update into a group is compatible with a length-and-product cache exactly
when it is a homomorphism followed by multiplication by a constant commuting with its image.
The input needs only a monoid structure. -/
theorem compatible_iff_affine (f : M → N) :
    Compatible f ↔
      ∃ c : N, ∃ φ : M →* N, (∀ x, Commute c (φ x)) ∧ ∀ x, f x = c * φ x := by
  constructor
  · intro h
    exact affine_of_pairs f ((compatible_iff_pairs f).mp h)
  · rintro ⟨c, φ, hc, hf⟩ xs ys hlen hprod
    have hfun : f = fun x => c * φ x := funext hf
    rw [hfun, prod_map_affine c φ hc, prod_map_affine c φ hc, hlen, hprod]

end Group

/-- In a left-cancellative monoid, uniform left multiplication can update a length-and-product cache
precisely when the multiplier is central. Noncommuting multipliers require richer cached
information. -/
theorem leftMul_compatible_iff {G : Type*} [LeftCancelMonoid G] (c : G) :
    Compatible (fun x : G => c * x) ↔ ∀ x, Commute c x := by
  constructor
  · intro h x
    have hp := h [x, 1] [1, x] rfl (by simp)
    have he : c * (x * c) = c * (c * x) := by
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, one_mul, mul_assoc] using hp
    exact (mul_left_cancel he).symm
  · intro hc xs ys hlen hprod
    have hformula := prod_map_affine c (MonoidHom.id G) hc
    simp only [MonoidHom.id_apply] at hformula
    rw [hformula xs, hformula ys, hlen, hprod]

end Cslib.DataStructure.RangeAggregate
