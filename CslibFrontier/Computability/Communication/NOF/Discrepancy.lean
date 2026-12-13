/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Protocol
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
public import Mathlib.Data.Fintype.Pi

/-!
# Cylinder intersections and multiparty NOF discrepancy

A set of inputs is a *cylinder in the `i`-th dimension* when membership does not depend on the
`i`-th part of the input, and a *cylinder intersection* is an intersection of cylinders, one in each
dimension (`NOF.IsCylinder`, `NOF.IsCylinderIntersection`) [Jukna, Section 5.4, p. 140][Jukna2012].
A cylinder in the `i`-th dimension is a set of inputs determined by what player `i` sees, so
cylinder intersections are exactly the view cylinders (`ViewProtocol.IsViewCylinder NOF.view`) of
the NOF observation map (`NOF.isCylinderIntersection_iff_isViewCylinder`,
`NOF.isCylinderIntersection_iff`).

Accordingly, `NOF.cylinderIntersection` and `NOF.discrepancy`
[Jukna, Section 5.5, p. 143][Jukna2012] are reducible abbreviations for
`ViewProtocol.viewCylinder NOF.view` and `ViewProtocol.discrepancy NOF.view`, so the
Babai–Nisan–Szegedy discrepancy lower bounds (`ViewProtocol.two_mul_le_two_pow_mul_discrepancy`,
`ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy`) [BabaiNisanSzegedy1992] apply
directly without wrapper re-exports.

## Main definitions

* `Cslib.Communication.NOF.IsCylinder`, `Cslib.Communication.NOF.IsCylinderIntersection`:
  cylinders and cylinder intersections.
* `Cslib.Communication.NOF.cylinderIntersection`: reducible shorthand for
  `ViewProtocol.viewCylinder NOF.view`.
* `Cslib.Communication.NOF.discrepancy`: reducible shorthand for
  `ViewProtocol.discrepancy NOF.view`.

## Main results

* `Cslib.Communication.NOF.isCylinderIntersection_iff_isViewCylinder`,
  `Cslib.Communication.NOF.isCylinderIntersection_iff`: cylinder intersections are exactly the NOF
  view cylinders `cylinderIntersection φ`.
* `Cslib.Communication.NOF.Protocol.isCylinderIntersection_leaf`: the inputs reaching a leaf of a
  protocol form a cylinder intersection.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
-/

public section

namespace Cslib.Communication.NOF

open Probability

universe u v

variable {ι : Type u} {X : ι → Type v}

/-! ### Cylinder intersections -/

/-- A set of inputs is a *cylinder in the `i`-th dimension* when membership does not depend on the
`i`-th part of the input. -/
@[expose] def IsCylinder [DecidableEq ι] (i : ι) (C : Set (∀ j, X j)) : Prop :=
  ∀ x (a : X i), Function.update x i a ∈ C ↔ x ∈ C

/-- A *cylinder intersection* is an intersection of cylinders, one in each dimension. -/
@[expose] def IsCylinderIntersection [DecidableEq ι] (C : Set (∀ j, X j)) : Prop :=
  ∃ D : ι → Set (∀ j, X j), (∀ i, IsCylinder i (D i)) ∧ C = ⋂ i, D i

/-- The cylinder intersection of the tests `φ i`: the inputs `x` such that every player `i` accepts
what they see, `φ i (view i x) = true`. -/
abbrev cylinderIntersection (φ : ∀ i, View X i → Bool) : Set (∀ j, X j) :=
  ViewProtocol.viewCylinder view φ

/-- **Cylinder intersections are NOF view cylinders**: membership in an `i`-th cylinder is
determined solely by player `i`'s forehead view `view i x`. -/
theorem isCylinderIntersection_iff_isViewCylinder [DecidableEq ι] {C : Set (∀ j, X j)} :
    IsCylinderIntersection C ↔ ViewProtocol.IsViewCylinder view C := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨fun i => {v | ∃ y ∈ D i, view i y = v}, Set.ext fun x => ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
    have hxy : Function.update y i (x i) = x := funext fun j =>
      if hj : j = i then hj ▸ Function.update_self ..
      else (Function.update_of_ne hj ..).trans (congrFun hyx ⟨j, hj⟩)
    exact hxy ▸ (hD i y (x i)).mpr hy
  · rintro ⟨S, rfl⟩
    exact ⟨fun i => {x | view i x ∈ S i},
      fun _ _ _ => by simp only [Set.mem_ofPred_eq, view_update_self],
      Set.ext fun _ => by simp⟩

/-- **Cylinder intersections are the sets of inputs passing a test of every player**. -/
theorem isCylinderIntersection_iff [DecidableEq ι] {C : Set (∀ j, X j)} :
    IsCylinderIntersection C ↔ ∃ φ : ∀ i, View X i → Bool, C = cylinderIntersection φ :=
  isCylinderIntersection_iff_isViewCylinder.trans ViewProtocol.isViewCylinder_iff

/-- **Leaves are cylinder intersections**: the inputs reaching a given leaf form a cylinder
intersection. -/
theorem Protocol.isCylinderIntersection_leaf [DecidableEq ι] {Z : Type*} (p : Protocol X Z)
    (l : Fin p.leafCount) : IsCylinderIntersection {x | p.leaf x = l} :=
  isCylinderIntersection_iff_isViewCylinder.mpr (ViewProtocol.isViewCylinder_leaf view p l)

/-! ### Discrepancy -/

/-- The *discrepancy* of `f : (∀ i, X i) → Bool` under a distribution `ν` on inputs: the largest
imbalance `|ν(C ∩ f⁻¹ false) - ν(C ∩ f⁻¹ true)|` of `f` on a cylinder intersection
`C = cylinderIntersection φ`, written as the signed sum `|∑_{x ∈ C} ν(x) (-1)^{f x}|`. -/
noncomputable abbrev discrepancy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) : ℝ :=
  ViewProtocol.discrepancy view ν f

end Cslib.Communication.NOF
