/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi

/-!
# Separation from the open negative orthant

A convex set of real vectors that approaches the origin and misses the open negative orthant
has a nonzero nonnegative supporting functional at the origin.

## Main results

* `Cslib.Geometry.exists_weights_of_disjoint_negOrthant`
-/

public section

namespace Cslib.Geometry

open Finset

variable {E : Type*}

/-- The open negative orthant consists of vectors with every coordinate strictly negative. -/
def negOrthant (E : Type*) : Set (E → ℝ) := {x | ∀ e, x e < 0}

@[simp] theorem mem_negOrthant {x : E → ℝ} : x ∈ negOrthant E ↔ ∀ e, x e < 0 := Iff.rfl

private theorem negOrthant_eq_pi : negOrthant E = Set.univ.pi (fun _ => Set.Iio 0) :=
  Set.ext fun _ => by simp

theorem convex_negOrthant : Convex ℝ (negOrthant E) := by
  rw [negOrthant_eq_pi]
  exact convex_pi fun _ _ => convex_Iio _

theorem isOpen_negOrthant [Finite E] : IsOpen (negOrthant E) := by
  rw [negOrthant_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio

/-- A convex set disjoint from the open negative orthant with the origin in its closure
admits nonnegative weights, positive in some coordinate, whose weighted sum is nonnegative
throughout the set. -/
theorem exists_weights_of_disjoint_negOrthant [Fintype E] {K : Set (E → ℝ)}
    (hconv : Convex ℝ K) (hdisj : Disjoint (negOrthant E) K) (hzero : 0 ∈ closure K) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ (∃ e, 0 < w e) ∧ ∀ x ∈ K, 0 ≤ ∑ e, w e * x e := by
  classical
  obtain ⟨f, u, hlt, hge⟩ := geometric_hahn_banach_open convex_negOrthant isOpen_negOrthant
    hconv hdisj
  have hclosed (x : E → ℝ) (hx : ∀ e, x e ≤ 0) : f x ≤ u := by
    apply closure_minimal (t := f ⁻¹' Set.Iic u) (fun y hy => (hlt y hy).le)
      (isClosed_Iic.preimage f.continuous)
    simpa only [negOrthant_eq_pi, closure_pi_set, closure_Iio, Set.mem_pi, Set.mem_Iic] using
      fun e _ => hx e
  have hu : u = 0 := by
    apply le_antisymm
    · have := closure_minimal (t := f ⁻¹' Set.Ici u) hge (isClosed_Ici.preimage f.continuous) hzero
      simpa using this
    · simpa using hclosed 0 fun _ => le_rfl
  subst u
  let w (e : E) := f (Pi.single e 1)
  have hw (e : E) : 0 ≤ w e := by
    have h := hclosed (-Pi.single e 1) fun j => by
      simp only [Pi.neg_apply, neg_nonpos, Pi.single_apply]
      split_ifs <;> norm_num
    simpa [w] using h
  have hf (x : E → ℝ) : f x = ∑ e, w e * x e := by
    change f.toLinearMap x = _
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine sum_congr rfl fun e _ => ?_
    have hb : (fun j : E => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
      funext j
      simp only [Pi.single_apply, eq_comm]
    rw [hb, smul_eq_mul, mul_comm]
    rfl
  refine ⟨w, hw, ?_, fun x hx => hf x ▸ hge x hx⟩
  by_contra! h
  have hz (e : E) : w e = 0 := le_antisymm (h e) (hw e)
  simpa [hf, hz] using hlt (fun _ => -1) (fun _ => by norm_num)

end Cslib.Geometry
