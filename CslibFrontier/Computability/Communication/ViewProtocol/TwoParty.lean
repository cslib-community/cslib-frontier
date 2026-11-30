/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Distributional
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
import Mathlib.Data.Fintype.Prod

/-!
# Two-party protocols as view-indexed protocols

Two-party communication protocols (`Cslib.Communication.Protocol X Y Z`) retain their domain-named
`.alice` and `.bob` constructors and curried `X → Y → Z` execution across two-party developments.
This module equips `Protocol X Y Z` with a structure-preserving equivalence
`Protocol.viewProtocolEquiv : Protocol X Y Z ≃ ViewProtocol (TwoPartyView X Y) Z` over the
two-player view map `twoPartyView` (Alice = `false`, Bob = `true`), preserving execution, depth,
leaf count, distributional error, and rectangles as view cylinders.

Through this equivalence, two-party discrepancy and corruption bounds (`Communication.Discrepancy`,
`Communication.Corruption`) and the two-player NOF bridge (`Communication.NOF.TwoParty`) derive
directly from the unified `ViewProtocol` infrastructure without duplicating proofs.

## Main definitions

* `Cslib.Communication.TwoPartyView`, `Cslib.Communication.twoPartyView`: the two-player view
  types (universe-lifted to `max u v`) and observation map on `X × Y`.
* `Cslib.Communication.Protocol.toViewProtocol`,
  `Cslib.Communication.Protocol.ofViewProtocol`,
  `Cslib.Communication.Protocol.viewProtocolEquiv`: equivalence between `Protocol X Y Z` and
  `ViewProtocol (TwoPartyView X Y) Z`.

## Main results

* `Cslib.Communication.Protocol.run_toViewProtocol`,
  `Cslib.Communication.Protocol.depth_toViewProtocol`,
  `Cslib.Communication.Protocol.leafCount_toViewProtocol`,
  `Cslib.Communication.Protocol.distributionalError_toViewProtocol`: preservation of semantics and
  cost across the equivalence.
* `Cslib.Communication.sum_viewCylinder_twoPartyView`,
  `Cslib.Communication.sum_rect_eq_sum_viewCylinder_twoPartyView`: correspondence between
  combinatorial rectangles `A ×ˢ B` and view cylinders of `twoPartyView`.
-/

public section

namespace Cslib.Communication

open Finset Probability

universe u v w

/-- Player-indexed view types for a two-party protocol between Alice (`false`, holding `X`) and
Bob (`true`, holding `Y`), lifted to `max u v` so `X` and `Y` may inhabit distinct universes. -/
abbrev TwoPartyView (X : Type u) (Y : Type v) : Bool → Type (max u v)
  | false => ULift.{v} X
  | true => ULift.{u} Y

/-- Observation map of a two-party protocol on `X × Y`: Alice (`false`) sees `q.1`, Bob (`true`)
sees `q.2`. -/
@[expose] def twoPartyView {X : Type u} {Y : Type v} :
    ∀ b : Bool, X × Y → TwoPartyView X Y b
  | false, q => ULift.up q.1
  | true, q => ULift.up q.2

@[simp] theorem twoPartyView_false {X : Type u} {Y : Type v} (q : X × Y) :
    twoPartyView false q = ULift.up q.1 :=
  rfl

@[simp] theorem twoPartyView_true {X : Type u} {Y : Type v} (q : X × Y) :
    twoPartyView true q = ULift.up q.2 :=
  rfl

namespace Protocol

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Embed a two-party protocol as a view-indexed protocol over `TwoPartyView X Y`. -/
@[expose] def toViewProtocol : Protocol X Y Z → ViewProtocol (TwoPartyView X Y) Z
  | output z => .output z
  | alice send p₀ p₁ => .speak false (fun x => send x.down) p₀.toViewProtocol p₁.toViewProtocol
  | bob send p₀ p₁ => .speak true (fun y => send y.down) p₀.toViewProtocol p₁.toViewProtocol

/-- Recover a two-party protocol from a view-indexed protocol over `TwoPartyView X Y`. -/
@[expose] def ofViewProtocol : ViewProtocol (TwoPartyView X Y) Z → Protocol X Y Z
  | .output z => output z
  | .speak false send p₀ p₁ =>
      alice (fun x => send (ULift.up x)) (ofViewProtocol p₀) (ofViewProtocol p₁)
  | .speak true send p₀ p₁ =>
      bob (fun y => send (ULift.up y)) (ofViewProtocol p₀) (ofViewProtocol p₁)

/-- Equivalence between two-party protocols and view-indexed protocols over `TwoPartyView X Y`. -/
@[expose] def viewProtocolEquiv (X : Type u) (Y : Type v) (Z : Type w) :
    Protocol X Y Z ≃ ViewProtocol (TwoPartyView X Y) Z where
  toFun := toViewProtocol
  invFun := ofViewProtocol
  left_inv p := by induction p <;> simp [toViewProtocol, ofViewProtocol, *]
  right_inv p := by
    induction p with
    | output _ => rfl
    | speak b send p₀ p₁ ih₀ ih₁ => cases b <;> simp [toViewProtocol, ofViewProtocol, ih₀, ih₁]

@[simp] theorem run_toViewProtocol (p : Protocol X Y Z) (q : X × Y) :
    p.toViewProtocol.run twoPartyView q = p.run q.1 q.2 := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toViewProtocol, ih₀, ih₁]

@[simp] theorem depth_toViewProtocol (p : Protocol X Y Z) :
    p.toViewProtocol.depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toViewProtocol, ih₀, ih₁]

@[simp] theorem leafCount_toViewProtocol (p : Protocol X Y Z) :
    p.toViewProtocol.leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toViewProtocol, ih₀, ih₁]

@[simp] theorem run_ofViewProtocol (p : ViewProtocol (TwoPartyView X Y) Z) (x : X) (y : Y) :
    (ofViewProtocol p).run x y = p.run twoPartyView (x, y) := by
  induction p with
  | output _ => rfl
  | speak b _ _ _ ih₀ ih₁ => cases b <;> simp [ofViewProtocol, ih₀, ih₁]

@[simp] theorem depth_ofViewProtocol (p : ViewProtocol (TwoPartyView X Y) Z) :
    (ofViewProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | speak b _ _ _ ih₀ ih₁ => cases b <;> simp [ofViewProtocol, ih₀, ih₁]

@[simp] theorem distributionalError_toViewProtocol (p : Protocol X Y Z) (ν : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    p.toViewProtocol.distributionalError twoPartyView ν (fun q z => R q.1 q.2 z) =
      p.distributionalError ν R := by
  simp only [ViewProtocol.distributionalError, RandomizedCost.distributionalError,
    ViewProtocol.randomizedCost, distributionalError, PMF.errorProb, run_toViewProtocol]

end Protocol

/-! ### Rectangles as two-party view cylinders -/

section Cylinders

variable {X : Type u} {Y : Type v}

theorem mem_viewCylinder_twoPartyView {φ : ∀ b, TwoPartyView X Y b → Bool} {q : X × Y} :
    q ∈ ViewProtocol.viewCylinder twoPartyView φ ↔
      φ false (ULift.up q.1) = true ∧ φ true (ULift.up q.2) = true := by
  simp [ViewProtocol.mem_viewCylinder, Bool.forall_bool]

/-- A sum over a view cylinder of `twoPartyView` is a sum over the corresponding combinatorial
rectangle. -/
theorem sum_viewCylinder_twoPartyView [Fintype X] [Fintype Y] {M : Type*} [AddCommMonoid M]
    (φ : ∀ b, TwoPartyView X Y b → Bool) (g : X × Y → M) :
    ∑ q with q ∈ ViewProtocol.viewCylinder twoPartyView φ, g q =
      ∑ x with φ false (ULift.up x) = true, ∑ y with φ true (ULift.up y) = true, g (x, y) := by
  rw [← sum_product']
  refine sum_congr ?_ fun _ _ => rfl
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_viewCylinder_twoPartyView]

/-- Every combinatorial rectangle `A ×ˢ B` is a view cylinder of `twoPartyView`. -/
theorem sum_rect_eq_sum_viewCylinder_twoPartyView [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {M : Type*} [AddCommMonoid M]
    (A : Finset X) (B : Finset Y) (g : X × Y → M) :
    ∑ x ∈ A, ∑ y ∈ B, g (x, y) =
      ∑ q with q ∈ ViewProtocol.viewCylinder twoPartyView
        (fun b => match b with
          | false => fun x => decide (x.down ∈ A)
          | true => fun y => decide (y.down ∈ B)), g q := by
  rw [sum_viewCylinder_twoPartyView]
  simp

end Cylinders

end Cslib.Communication
