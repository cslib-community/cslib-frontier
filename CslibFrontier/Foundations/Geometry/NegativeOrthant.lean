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

A nonempty convex set of real vectors disjoint from the open negative orthant admits nonzero
nonnegative weights whose weighted sum is nonnegative throughout the set.

## Main definitions

* `Cslib.Geometry.negOrthant`: the set of vectors with all coordinates strictly negative.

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

/-- A nonempty convex set disjoint from the open negative orthant admits nonnegative weights,
positive in some coordinate, whose weighted sum is nonnegative throughout the set. -/
theorem exists_weights_of_disjoint_negOrthant [Fintype E] {K : Set (E → ℝ)}
    (hconv : Convex ℝ K) (hdisj : Disjoint (negOrthant E) K) (hK : K.Nonempty) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ (∃ e, 0 < w e) ∧ ∀ x ∈ K, 0 ≤ ∑ e, w e * x e := by
  classical
  obtain ⟨f, u, hlt, hge⟩ := geometric_hahn_banach_open convex_negOrthant isOpen_negOrthant
    hconv hdisj
  have hclosed (x : E → ℝ) (hx : ∀ e, x e ≤ 0) : f x ≤ u := by
    apply closure_minimal (t := f ⁻¹' Set.Iic u) (fun y hy => (hlt y hy).le)
      (isClosed_Iic.preimage f.continuous)
    simpa only [negOrthant_eq_pi, closure_pi_set, closure_Iio, Set.mem_pi, Set.mem_Iic] using
      fun e _ => hx e
  have hu : 0 ≤ u := by simpa using hclosed 0 fun _ => le_rfl
  let w (e : E) := f (Pi.single e 1)
  have hw (e : E) : 0 ≤ w e := by
    by_contra! he
    have hc : (u + 1) / w e ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) he.le
    have h := hclosed (((u + 1) / w e) • Pi.single e 1) fun j => by
      refine mul_nonpos_of_nonpos_of_nonneg hc ?_
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    rw [map_smul, smul_eq_mul, show f (Pi.single e 1) = w e from rfl,
      div_mul_cancel₀ _ he.ne] at h
    linarith
  have hf (x : E → ℝ) : f x = ∑ e, w e * x e := by
    change f.toLinearMap x = ∑ e, f.toLinearMap (Pi.single e 1) * x e
    have hb (e : E) : (fun j : E => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
      funext j
      simp only [Pi.single_apply, eq_comm]
    simpa only [hb, smul_eq_mul, mul_comm] using f.toLinearMap.pi_apply_eq_sum_univ x
  refine ⟨w, hw, ?_, fun x hx => hf x ▸ hu.trans (hge x hx)⟩
  by_contra! h
  have hz (e : E) : w e = 0 := le_antisymm (h e) (hw e)
  obtain ⟨x, hx⟩ := hK
  have hsep := (hlt (fun _ => -1) (fun _ => by norm_num)).trans_le (hge x hx)
  simp [hf, hz] at hsep

end Cslib.Geometry
