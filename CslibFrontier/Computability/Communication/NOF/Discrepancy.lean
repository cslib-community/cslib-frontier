/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Leaf
public import CslibFrontier.Computability.Communication.NOF.Randomized
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Cylinder intersections and the multiparty discrepancy bound

A set of inputs is a *cylinder in the `i`-th dimension* when membership does not depend on the
`i`-th part of the input, and a *cylinder intersection* is an intersection of cylinders, one in each
dimension (`NOF.IsCylinder`, `NOF.IsCylinderIntersection`) [Jukna, Section 5.4, p. 140][Jukna2012].
A cylinder in the `i`-th dimension is a set of inputs determined by what player `i` sees, so
cylinder intersections are exactly the view cylinders (`ViewProtocol.IsViewCylinder NOF.view`) of
the NOF observation map (`NOF.isCylinderIntersection_iff_isViewCylinder`,
`NOF.isCylinderIntersection_iff`).

Accordingly, leaf constancy (`NOF.Protocol.isCylinderIntersection_leaf`), NOF discrepancy
(`NOF.discrepancy`) [Jukna, Section 5.5, p. 143][Jukna2012], and the Babai–Nisan–Szegedy
discrepancy lower bounds (`NOF.Protocol.two_mul_le_two_pow_mul_discrepancy`,
`NOF.PublicCoin.two_mul_le_two_pow_mul_discrepancy`) [BabaiNisanSzegedy1992] all specialize
`Cslib.Communication.ViewProtocol`'s unified discrepancy infrastructure directly to `NOF.view`.

## Main definitions

* `Cslib.Communication.NOF.IsCylinder`, `Cslib.Communication.NOF.IsCylinderIntersection`:
  cylinders and cylinder intersections.
* `Cslib.Communication.NOF.cylinderIntersection`: the cylinder intersection of a family of tests.
* `Cslib.Communication.NOF.discrepancy`: the discrepancy of a Boolean function under a
  distribution.

## Main results

* `Cslib.Communication.NOF.isCylinderIntersection_iff_isViewCylinder`,
  `Cslib.Communication.NOF.isCylinderIntersection_iff`: cylinder intersections are exactly the NOF
  view cylinders `cylinderIntersection φ`.
* `Cslib.Communication.NOF.Protocol.isCylinderIntersection_leaf`: the inputs reaching a leaf of a
  protocol form a cylinder intersection.
* `Cslib.Communication.NOF.Protocol.abs_sum_mul_signVal_le`: correlation with a protocol on a
  cylinder intersection.
* `Cslib.Communication.NOF.Protocol.two_mul_le_two_pow_mul_discrepancy`,
  `Cslib.Communication.NOF.PublicCoin.two_mul_le_two_pow_mul_discrepancy`: the discrepancy bound.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
-/

@[expose] public section

namespace Cslib.Communication.NOF

open Finset BitString Probability

universe u v

variable {ι : Type u} {X : ι → Type v}

/-! ### Cylinder intersections -/

/-- A set of inputs is a *cylinder in the `i`-th dimension* when membership does not depend on the
`i`-th part of the input. -/
def IsCylinder [DecidableEq ι] (i : ι) (C : Set (∀ j, X j)) : Prop :=
  ∀ x (a : X i), Function.update x i a ∈ C ↔ x ∈ C

/-- A *cylinder intersection* is an intersection of cylinders, one in each dimension. -/
def IsCylinderIntersection [DecidableEq ι] (C : Set (∀ j, X j)) : Prop :=
  ∃ D : ι → Set (∀ j, X j), (∀ i, IsCylinder i (D i)) ∧ C = ⋂ i, D i

/-- The cylinder intersection of the tests `φ i`: the inputs `x` such that every player `i` accepts
what they see, `φ i (view i x) = true`. -/
def cylinderIntersection (φ : ∀ i, View X i → Bool) : Set (∀ j, X j) :=
  ViewProtocol.viewCylinder view φ

@[simp] theorem mem_cylinderIntersection {φ : ∀ i, View X i → Bool} {x : ∀ j, X j} :
    x ∈ cylinderIntersection φ ↔ ∀ i, φ i (view i x) = true :=
  Iff.rfl

/-- With finitely many players, membership in a cylinder intersection is decidable. -/
instance decidableMemCylinderIntersection [Fintype ι] (φ : ∀ i, View X i → Bool) :
    DecidablePred (· ∈ cylinderIntersection φ) :=
  ViewProtocol.decidableMemViewCylinder view φ

@[simp] theorem cylinderIntersection_true :
    cylinderIntersection (fun _ _ => true : ∀ i, View X i → Bool) = Set.univ :=
  ViewProtocol.viewCylinder_true view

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

section Discrepancy

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

/-- The *discrepancy* of `f : (∀ i, X i) → Bool` under a distribution `ν` on inputs: the largest
imbalance `|ν(C ∩ f⁻¹ false) - ν(C ∩ f⁻¹ true)|` of `f` on a cylinder intersection
`C = cylinderIntersection φ`, written as the signed sum `|∑_{x ∈ C} ν(x) (-1)^{f x}|`. -/
noncomputable def discrepancy (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) : ℝ :=
  ViewProtocol.discrepancy view ν f

variable {ν : PMF (∀ i, X i)} {f : (∀ i, X i) → Bool}

theorem abs_sum_le_discrepancy (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool)
    (φ : ∀ i, View X i → Bool) :
    |∑ x with x ∈ cylinderIntersection φ, (ν x).toReal * signVal (f x)| ≤ discrepancy ν f :=
  ViewProtocol.abs_sum_le_discrepancy view ν f φ

theorem discrepancy_nonneg : 0 ≤ discrepancy ν f :=
  ViewProtocol.discrepancy_nonneg

theorem discrepancy_le_one : discrepancy ν f ≤ 1 :=
  ViewProtocol.discrepancy_le_one

/-- The discrepancy is attained on some cylinder intersection. -/
theorem exists_abs_sum_eq_discrepancy (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) :
    ∃ φ : ∀ i, View X i → Bool,
      |∑ x with x ∈ cylinderIntersection φ, (ν x).toReal * signVal (f x)| = discrepancy ν f :=
  ViewProtocol.exists_abs_sum_eq_discrepancy view ν f

/-! ### The discrepancy bound -/

namespace Protocol

/-- **Correlation with a protocol on a cylinder intersection**: on the cylinder intersection of the
tests `φ`, the correlation under `ν` of `f` with the output of a protocol is at most `2 ^ depth`
times the discrepancy of `f` under `ν`. -/
theorem abs_sum_mul_signVal_le (p : Protocol X Bool) (ν : PMF (∀ i, X i))
    (f : (∀ i, X i) → Bool) (φ : ∀ i, View X i → Bool) :
    |∑ x with x ∈ cylinderIntersection φ,
        (ν x).toReal * signVal (f x) * signVal (p.run x)| ≤ 2 ^ p.depth * discrepancy ν f :=
  ViewProtocol.abs_sum_mul_signVal_le view p ν f φ

/-- The correlation under `ν` of `f` with the output of a protocol is `1 - 2 ε`, where `ε` is the
probability that the protocol errs on inputs drawn from `ν`. -/
theorem sum_mul_signVal_eq (p : Protocol X Bool) (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) :
    ∑ x, (ν x).toReal * signVal (f x) * signVal (p.run x) =
      1 - 2 * p.distributionalError ν (fun x b => f x = b) :=
  ViewProtocol.sum_mul_signVal_eq view p ν f

/-- **The discrepancy bound** for deterministic protocols, generalising
[Jukna, Section 5.5, p. 143][Jukna2012] (stated there for the uniform distribution and exact
protocols) to any distribution and advantage, as in [BabaiNisanSzegedy1992]: a protocol erring
with probability at most `1 / 2 - γ` on inputs drawn from `ν` has `2 γ ≤ 2 ^ depth · disc_ν(f)`. -/
theorem two_mul_le_two_pow_mul_discrepancy (p : Protocol X Bool) {γ : ℝ}
    (hp : p.distributionalError ν (fun x b => f x = b) ≤ 1 / 2 - γ) :
    2 * γ ≤ 2 ^ p.depth * discrepancy ν f :=
  ViewProtocol.two_mul_le_two_pow_mul_discrepancy view p hp

/-- **The discrepancy bound for exact protocols**: a protocol computing `f` has
`1 ≤ 2 ^ depth · disc_ν(f)`, that is, it sends at least `log₂ (1 / disc_ν(f))` bits. -/
theorem one_le_two_pow_mul_discrepancy {p : Protocol X Bool} (hp : p.run = f)
    (ν : PMF (∀ i, X i)) : 1 ≤ 2 ^ p.depth * discrepancy ν f :=
  ViewProtocol.one_le_two_pow_mul_discrepancy view hp ν

/-- **The discrepancy bound** for exact protocols: if `f` has communication complexity at most `c`,
then `1 ≤ 2 ^ c · disc_ν(f)` for every distribution `ν`. -/
theorem one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le {c : ℕ}
    (h : Protocol.ecomplexityFun f ≤ c) (ν : PMF (∀ i, X i)) :
    1 ≤ 2 ^ c * discrepancy ν f :=
  ViewProtocol.one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le view h ν

end Protocol

namespace PublicCoin

/-- **The discrepancy bound** for public-coin protocols: a public-coin protocol sending at most `c`
bits and computing `f` with error at most `1 / 2 - γ` on every input has
`2 γ ≤ 2 ^ c · disc_ν(f)` for every distribution `ν`. -/
theorem Solves.two_mul_le_two_pow_mul_discrepancy {μ : PublicCoin X Bool} {γ : ℝ} {c : ℕ}
    (hμ : μ.Solves (1 / 2 - γ) (fun x b => f x = b) Set.univ) (hc : μ.depth ≤ c)
    (ν : PMF (∀ i, X i)) : 2 * γ ≤ 2 ^ c * discrepancy ν f :=
  ViewProtocol.PublicCoin.Solves.two_mul_le_two_pow_mul_discrepancy view hμ hc ν

/-- **The discrepancy bound**, generalising [Jukna, Section 5.5, p. 143][Jukna2012] (stated there
for the uniform distribution) [BabaiNisanSzegedy1992]: if `f` has public-coin
communication complexity at most `c` with error `1 / 2 - γ`, then `2 γ ≤ 2 ^ c · disc_ν(f)` for
every distribution `ν`. -/
theorem two_mul_le_two_pow_mul_discrepancy {γ : ℝ} {c : ℕ}
    (h : ecomplexityFun (1 / 2 - γ) f ≤ c) (ν : PMF (∀ i, X i)) :
    2 * γ ≤ 2 ^ c * discrepancy ν f :=
  ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy view h ν

end PublicCoin

end Discrepancy

end Cslib.Communication.NOF
