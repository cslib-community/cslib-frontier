/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Elementary Cut Semimetric and Metric-Cone Predicates

Lightweight pure-Mathlib leaf module (`BFS = 1` on `CslibFrontier.Init`) providing the shared
elementary `{0, 1}` cut indicators (`subsetCutMetric`, `subsetCutNat`), positive cut-cone
membership predicates (`InCutCone`, `MemFinsetCutCone`), and Schoenberg negative-type quadratic-form
predicate (`HasNegativeType`) reused across `MetricCones`, `SpectralTrees`, `PartyTensor`, and
`Contracting` circuit lower bounds.

## Main definitions

* `Cslib.Geometry.MetricCones.HasNegativeType`: Schoenberg zero-sum quadratic-form negative-type
  condition `∑ x, ∑ y, c x * c y * d x y ≤ 0` for all `∑ x, c x = 0`.
* `Cslib.Geometry.MetricCones.subsetCutMetric`: real `{0, 1}` elementary cut semimetric of a finite
  subset `S : Finset α`.
* `Cslib.Geometry.MetricCones.subsetCutNat`: natural-number `{0, 1}` elementary cut indicator of
  `S : Finset α` for decidable kernel certificates.
* `Cslib.Geometry.MetricCones.InCutCone`: membership in the finite positive cut cone `CUT(α)` via a
  `Fin m`-indexed nonnegative linear combination of `subsetCutMetric`.
* `Cslib.Geometry.MetricCones.MemFinsetCutCone`: membership in the positive cut cone `CUT(V)` on a
  finite type `[Fintype V]` via nonnegative weights `w : Finset V → ℝ`.

## Main results

* `Cslib.Geometry.MetricCones.subsetCutMetric_self`,
  `Cslib.Geometry.MetricCones.subsetCutMetric_comm`,
  `Cslib.Geometry.MetricCones.subsetCutMetric_nonneg`,
  `Cslib.Geometry.MetricCones.subsetCutMetric_triangle`,
  `Cslib.Geometry.MetricCones.subsetCutMetric_compl`,
  `Cslib.Geometry.MetricCones.subsetCutMetric_eq_abs_sub`: basic semimetric identities for
  `subsetCutMetric`.
* `Cslib.Geometry.MetricCones.cast_subsetCutNat`:
  `(subsetCutNat S x y : ℝ) = subsetCutMetric S x y`.
* `Cslib.Geometry.MetricCones.InCutCone.smul`, `Cslib.Geometry.MetricCones.InCutCone.comp`:
  nonnegative scaling and pullback closure of `InCutCone`.
* `Cslib.Geometry.MetricCones.memFinsetCutCone_of_family`: fiberwise grouping from any
  finite-indexed nonnegative cut family into `MemFinsetCutCone`.
* `Cslib.Geometry.MetricCones.memFinsetCutCone_iff_inCutCone`: equivalence between
  `MemFinsetCutCone` and `InCutCone` on any `[Fintype V] [DecidableEq V]`.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Geometry.MetricCones

/-- A finite kernel `d : X → X → ℝ` satisfies the Schoenberg negative-type quadratic-form condition
if `∑ x, ∑ y, c x * c y * d x y ≤ 0` for every zero-sum weight vector `c : X → ℝ`. -/
@[expose] def HasNegativeType {X : Type*} [Fintype X] (d : X → X → ℝ) : Prop :=
  ∀ c : X → ℝ, ∑ x : X, c x = 0 → ∑ x : X, ∑ y : X, c x * c y * d x y ≤ 0

/-- Elementary `{0, 1}` cut semimetric associated with `S : Finset α`: `0` when `x` and `y` lie on
the same side of `S`, and `1` when `S` separates them. -/
@[expose] def subsetCutMetric {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) : ℝ :=
  if decide (x ∈ S) = decide (y ∈ S) then 0 else 1

@[simp]
theorem subsetCutMetric_self {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    subsetCutMetric S x x = 0 := by
  simp [subsetCutMetric]

theorem subsetCutMetric_comm {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) :
    subsetCutMetric S x y = subsetCutMetric S y x := by
  simp only [subsetCutMetric, eq_comm]

theorem subsetCutMetric_nonneg {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) :
    0 ≤ subsetCutMetric S x y := by
  unfold subsetCutMetric
  split_ifs <;> norm_num

theorem subsetCutMetric_triangle {α : Type*} [DecidableEq α] (S : Finset α) (x y z : α) :
    subsetCutMetric S x z ≤ subsetCutMetric S x y + subsetCutMetric S y z := by
  unfold subsetCutMetric
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
    simp [hx, hy, hz]

theorem subsetCutMetric_compl {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (x y : α) :
    subsetCutMetric Sᶜ x y = subsetCutMetric S x y := by
  unfold subsetCutMetric
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

theorem subsetCutMetric_eq_abs_sub {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) :
    subsetCutMetric S x y =
      |(if x ∈ S then (1 : ℝ) else 0) - (if y ∈ S then 1 else 0)| := by
  unfold subsetCutMetric
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

/-- Elementary `{0, 1}` cut indicator of `S : Finset α` valued in `ℕ`, suitable for kernel
`decide` evaluations. -/
@[expose] def subsetCutNat {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) : ℕ :=
  if decide (x ∈ S) = decide (y ∈ S) then 0 else 1

@[simp]
theorem cast_subsetCutNat {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) :
    (subsetCutNat S x y : ℝ) = subsetCutMetric S x y := by
  unfold subsetCutNat subsetCutMetric
  split_ifs <;> norm_num

/-- Membership in the positive cut cone `CUT(α)`: `dist` is a finite nonnegative linear combination
of elementary cut semimetrics `subsetCutMetric (S k)`. -/
@[expose] def InCutCone {α : Type*} [DecidableEq α] (dist : α → α → ℝ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (S : Fin m → Finset α),
    (∀ k, 0 ≤ w k) ∧ ∀ u v, dist u v = ∑ k : Fin m, w k * subsetCutMetric (S k) u v

theorem InCutCone.smul {α : Type*} [DecidableEq α] {dist : α → α → ℝ}
    (h : InCutCone dist) {c : ℝ} (hc : 0 ≤ c) :
    InCutCone fun u v => c * dist u v := by
  obtain ⟨m, w, S, hw, hdist⟩ := h
  refine ⟨m, fun k => c * w k, S, fun k => mul_nonneg hc (hw k), fun u v => ?_⟩
  dsimp only
  rw [hdist u v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem InCutCone.comp {α β : Type*} [Finite α] [DecidableEq α] [DecidableEq β]
    {dist : β → β → ℝ} (h : InCutCone dist) (π : α → β) :
    InCutCone fun u v => dist (π u) (π v) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨m, w, S, hw, hdist⟩ := h
  refine ⟨m, w, fun k => Finset.univ.filter fun u : α => π u ∈ S k, hw, fun u v => ?_⟩
  dsimp only
  rw [hdist (π u) (π v)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [subsetCutMetric]

/-- Membership of `d` in the positive cut cone `CUT` generated by `Finset` cut semimetrics on a
finite vertex type `V`. -/
@[expose] def MemFinsetCutCone {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) : Prop :=
  ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
    ∀ x y, d x y = ∑ S : Finset V, w S * subsetCutMetric S x y

/-- Fiberwise grouping of any `Fintype`-indexed nonnegative family of `Finset` cut semimetrics into
`MemFinsetCutCone`. -/
theorem memFinsetCutCone_of_family {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (d : V → V → ℝ) (f : ι → Finset V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ x y, d x y = ∑ i, w i * subsetCutMetric (f i) x y) :
    MemFinsetCutCone d := by
  refine ⟨fun S => ∑ i ∈ Finset.univ.filter (fun i => f i = S), w i,
    fun _ => Finset.sum_nonneg fun i _ => hw i, fun x y => ?_⟩
  rw [hd x y]
  symm
  calc ∑ S : Finset V, (∑ i ∈ Finset.univ.filter (fun i => f i = S), w i) * subsetCutMetric S x y
      = ∑ S : Finset V, ∑ i ∈ Finset.univ.filter (fun i => f i = S),
          w i * subsetCutMetric (f i) x y := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).right]
    _ = ∑ i : ι, w i * subsetCutMetric (f i) x y :=
        Finset.sum_fiberwise Finset.univ f (fun i => w i * subsetCutMetric (f i) x y)

/-- On any finite decidable vertex type, `MemFinsetCutCone` and `InCutCone` coincide. -/
theorem memFinsetCutCone_iff_inCutCone {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) :
    MemFinsetCutCone d ↔ InCutCone d := by
  constructor
  · rintro ⟨w, hw, hd⟩
    let e := (Fintype.equivFin (Finset V)).symm
    refine ⟨Fintype.card (Finset V), fun k => w (e k), e, fun k => hw (e k), fun x y => ?_⟩
    rw [hd x y]
    exact (Equiv.sum_comp e (fun S => w S * subsetCutMetric S x y)).symm
  · rintro ⟨m, w, S, hw, hd⟩
    exact memFinsetCutCone_of_family d S w hw hd

end Cslib.Geometry.MetricCones
