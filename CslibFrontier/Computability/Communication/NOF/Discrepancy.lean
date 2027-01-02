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

Equivalently, cylinder intersections are the sets that contain the centers of all strict stars
whose arms they contain (`NOF.isStarClosed_iff_isViewCylinder`).

Accordingly, `NOF.cylinderIntersection` and `NOF.discrepancy`
[Jukna, Section 5.5, p. 143][Jukna2012] are reducible abbreviations for
`ViewProtocol.viewCylinder NOF.view` and `ViewProtocol.discrepancy NOF.view`, so the
Babai–Nisan–Szegedy discrepancy lower bounds (`ViewProtocol.two_mul_le_two_pow_mul_discrepancy`,
`ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy`) [BabaiNisanSzegedy1992] apply
directly without wrapper re-exports.

## Main definitions

* `Cslib.Communication.NOF.IsCylinder`, `Cslib.Communication.NOF.IsCylinderIntersection`:
  cylinders and cylinder intersections.
* `Cslib.Communication.NOF.IsStarClosed`: closure under taking the centers of strict stars.
* `Cslib.Communication.NOF.cylinderIntersection`: reducible shorthand for
  `ViewProtocol.viewCylinder NOF.view`.
* `Cslib.Communication.NOF.discrepancy`: reducible shorthand for
  `ViewProtocol.discrepancy NOF.view`.

## Main results

* `Cslib.Communication.NOF.isCylinderIntersection_iff_isViewCylinder`,
  `Cslib.Communication.NOF.isCylinderIntersection_iff`: cylinder intersections are exactly the NOF
  view cylinders `cylinderIntersection φ`.
* `Cslib.Communication.NOF.isStarClosed_iff_isViewCylinder`: Jukna's star-closure characterization
  of cylinder intersections.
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

/-- A set is *star-closed* when it contains the center `x` of every strict star whose arms it
contains. An arm for player `i` agrees with `x` on that player's view and differs at coordinate
`i`. -/
@[expose] def IsStarClosed (C : Set (∀ j, X j)) : Prop :=
  ∀ x, (∀ i, ∃ y ∈ C, view i y = view i x ∧ y i ≠ x i) → x ∈ C

/-- **Jukna, Proposition 5.8** [Jukna2012]
([author draft](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf), §5.4, printed pp. 138–140 /
PDF pp. 145–147): a set is star-closed if and only if it is a cylinder intersection, expressed
as a view cylinder via `isCylinderIntersection_iff_isViewCylinder`. This formulation also allows
infinitely many players and arbitrary coordinate types. -/
theorem isStarClosed_iff_isViewCylinder {C : Set (∀ j, X j)} :
    IsStarClosed C ↔ ViewProtocol.IsViewCylinder view C := by
  constructor
  · intro hC
    refine ⟨fun i => view i '' C, Set.ext fun x => ?_⟩
    change x ∈ C ↔ ∀ i, view i x ∈ view i '' C
    refine ⟨fun hx i => Set.mem_image_of_mem (view i) hx, fun hx => ?_⟩
    classical
    by_cases hxC : x ∈ C
    · exact hxC
    · refine hC x fun i => ?_
      obtain ⟨y, hy, hview⟩ := hx i
      refine ⟨y, hy, hview, fun hi => hxC ?_⟩
      have hyx : y = x := by
        funext j
        by_cases hji : j = i
        · subst j
          exact hi
        · exact congrFun hview ⟨j, hji⟩
      exact hyx ▸ hy
  · rintro ⟨S, rfl⟩ x hx i
    obtain ⟨y, hy, hview, -⟩ := hx i
    rw [← hview]
    exact hy i

-- Player 0 rejects when both visible bits are true; each single flip from zero passes.
private example :
    let C : Set (Fin 3 → Bool) := {x | ¬ (x 1 = true ∧ x 2 = true)}
    IsCylinderIntersection C ∧ (fun _ => true) ∉ C ∧
      ∃ x ∈ C, ∀ i, ∃ y ∈ C, view i y = view i x ∧ y i ≠ x i := by
  intro C
  have hViews : ViewProtocol.IsViewCylinder view C := by
    refine ⟨fun i => {v | ∀ (h₁ : (1 : Fin 3) ≠ i) (h₂ : (2 : Fin 3) ≠ i),
      ¬ (v ⟨1, h₁⟩ = true ∧ v ⟨2, h₂⟩ = true)}, Set.ext fun x => ?_⟩
    exact ⟨fun hx _ _ _ => hx, fun hx => hx 0 (by decide) (by decide)⟩
  let center : Fin 3 → Bool := fun _ => false
  have hStar (i : Fin 3) : ∃ y ∈ C, view i y = view i center ∧ y i ≠ center i := by
    refine ⟨Function.update center i true, ?_, view_update_self i center true, ?_⟩
    · change ¬ (Function.update center i true 1 = true ∧ Function.update center i true 2 = true)
      rintro ⟨h₁, h₂⟩
      by_cases hi : (1 : Fin 3) = i
      · subst i
        rw [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] at h₂
        exact Bool.false_ne_true h₂
      · rw [Function.update_of_ne hi] at h₁
        exact Bool.false_ne_true h₁
    · rw [Function.update_self]
      exact Ne.symm Bool.false_ne_true
  exact ⟨isCylinderIntersection_iff_isViewCylinder.mpr hViews, fun h => h ⟨rfl, rfl⟩,
    center, isStarClosed_iff_isViewCylinder.mpr hViews center hStar, hStar⟩

-- The two off-diagonal arms lie in the set, but their center (false, false) does not.
private example : ¬ IsCylinderIntersection {x : Bool → Bool | x false ≠ x true} := by
  intro hC
  have hClosed :=
    isStarClosed_iff_isViewCylinder.mpr (isCylinderIntersection_iff_isViewCylinder.mp hC)
  let center : Bool → Bool := fun _ => false
  have hcenter : center ∈ {x : Bool → Bool | x false ≠ x true} := by
    refine hClosed center fun i =>
      ⟨Function.update center i true, ?_, view_update_self i center true, ?_⟩
    · change Function.update center i true false ≠ Function.update center i true true
      cases i with
      | false =>
        simpa only [Function.update_self, Function.update_of_ne (Ne.symm Bool.false_ne_true),
          center] using Ne.symm Bool.false_ne_true
      | true =>
        simpa only [Function.update_self, Function.update_of_ne Bool.false_ne_true, center]
          using Bool.false_ne_true
    · rw [Function.update_self]
      exact Ne.symm Bool.false_ne_true
  exact hcenter rfl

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
