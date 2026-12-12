/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simultaneous compression of sums of subspaces

A family of linear maps presents one subspace per vertex. We want to compress every domain
to the same smaller space, while preserving the sums on as many hyperedges as possible.
The same compression at a vertex must serve every edge through it.

## Main results

* `Cslib.exists_compression_preserving_edge_sums` bounds the number of lost edge sums
  by twice the number of edges divided by the field size minus one.

This is an original finite counting argument motivated by binary linear covering codes.
The two strata in the kernel count correspond to tuples of full and partial support.
-/

open Finset

namespace Cslib

variable {K X U V I J E : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private theorem sum_fiber_le {A Y : Type*} [AddCommGroup A] [Fintype A] [DecidableEq V]
    (s : Finset Y) (f : Y → A →+ V)
    (h : ∀ y ∈ s, s.card ≤ Nat.card (f y).range) :
    ∑ y ∈ s, #{a | f y a = 0} ≤ Fintype.card A := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  apply Nat.le_of_mul_le_mul_right _ hs.card_pos
  rw [sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => Fintype.card A) fun y hy => ?_) ?_
  · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_left _ (h y hy)).trans_eq (AddSubgroup.card_ker_mul_card_range (f y))
  · simp [mul_comm]

private theorem kernel_charge {Y : Type*} [AddCommGroup Y] [Module K Y] [Fintype Y]
    [Finite K] [DecidableEq V] (T : Y →ₗ[K] V) (p : Prop) [Decidable p]
    (hp : p → ¬Function.Injective T) :
    1 + (if p then Nat.card K - 1 else 0) ≤ #{y | T y = 0} := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change _ ≤ Nat.card T.ker
  split
  · rename_i h
    obtain ⟨y, hy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt LinearMap.ker_eq_bot.mp (hp h))
    have hle := Nat.card_le_card_of_injective (fun c : K => (⟨c • y,
      T.ker.smul_mem c hy⟩ : T.ker))
      (fun _ _ he => smul_left_injective K hn (congrArg Subtype.val he))
    have : 0 < Nat.card K := Nat.card_pos
    omega
  · exact Nat.card_pos

variable [Fintype J]

private def evalSum (M : I → U →ₗ[K] V) (e : J ↪ I) (x : J → X) :
    (I → X →ₗ[K] U) →+ V where
  toFun A := ∑ j, M (e j) (A (e j) (x j))
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]

private theorem mem_evalSum (M : I → U →ₗ[K] V) (e : J ↪ I) (x : J → X) (y : J → U)
    (hy : ∀ j, x j = 0 → y j = 0) :
    ∑ j, M (e j) (y j) ∈ (evalSum M e x).range := by
  classical
  have : ∀ j, ∃ A : X →ₗ[K] U, A (x j) = y j := by
    intro j
    by_cases h : x j = 0
    · exact ⟨0, (hy j h).symm⟩
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K h
    exact ⟨f.smulRight (y j), by simp [hf]⟩
  choose A hA using this
  refine ⟨Function.extend e A 0, ?_⟩
  change ∑ j, M (e j) ((Function.extend e A 0) (e j) (x j)) = _
  simp only [e.injective.extend_apply, hA]

private theorem count_edge [Fintype X] [DecidableEq J]
    [Fintype (I → X →ₗ[K] U)] [DecidableEq V] (M : I → U →ₗ[K] V) (e : J ↪ I)
    (hsize : Nat.card (Set.range fun y : J → U => ∑ j, M (e j) (y j)) = Nat.card (J → X))
    (hbig : ∀ j, Nat.card {x : J → X // ∃ l, x l = 0} ≤ Nat.card (M (e j)).range) :
    ∑ x : J → X, #{A | evalSum M e x A = 0} ≤ 3 * Fintype.card (I → X →ₗ[K] U) := by
  classical
  let p (x : J → X) := ∃ j, x j = 0
  let s := (univ : Finset (J → X)).erase 0
  let f := evalSum M e (X := X)
  have hpart : ∑ x ∈ s with p x, #{A | f x A = 0} ≤ Fintype.card (I → X →ₗ[K] U) := by
    apply sum_fiber_le _ f
    intro x hx
    have : Finite (f x).range := Finite.Set.finite_range (f x)
    have hne := (mem_erase.mp (mem_filter.mp hx).1).1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hsub : ((M (e j)).range : Set V) ⊆ (f x).range := by
      rintro _ ⟨u, rfl⟩
      have h := mem_evalSum M e x (fun l => if l = j then u else 0) (by
        intro l hl
        have hn : l ≠ j := fun he => hj (he ▸ hl)
        simp [hn])
      simpa [apply_ite, map_zero] using h
    refine (card_le_card (filter_subset_filter p (subset_univ s))).trans ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (hbig j).trans (Nat.card_le_card_of_injective
      (Set.inclusion hsub) (Set.inclusion_injective hsub))
  have hfull : ∑ x ∈ s with ¬ p x, #{A | f x A = 0} ≤ Fintype.card (I → X →ₗ[K] U) := by
    apply sum_fiber_le _ f
    intro x hx
    have : Finite (f x).range := Finite.Set.finite_range (f x)
    have hsub : (Set.range fun y : J → U => ∑ j, M (e j) (y j)) ⊆ (f x).range := by
      rintro _ ⟨y, rfl⟩
      exact mem_evalSum M e x y fun j hj => ((mem_filter.mp hx).2 ⟨j, hj⟩).elim
    refine (card_le_univ _).trans ?_
    rw [← Nat.card_eq_fintype_card, ← hsize]
    exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have h := Nat.add_le_add hpart hfull
  rw [sum_filter_add_sum_filter_not] at h
  rw [← add_sum_erase _ _ (mem_univ 0)]
  have hzero : #{A | evalSum M e (0 : J → X) A = 0} ≤ Fintype.card (I → X →ₗ[K] U) :=
    card_le_univ _
  exact (Nat.add_le_add hzero h).trans_eq (by omega)

private theorem range_eq_of_injective [Finite U]
    (M : I → U →ₗ[K] V) (e : J ↪ I) (A : I → X →ₗ[K] U)
    (hsize : Nat.card (Set.range fun y : J → U => ∑ j, M (e j) (y j)) = Nat.card (J → X))
    (hinj : Function.Injective fun x : J → X => ∑ j, M (e j) (A (e j) (x j))) :
    Set.range (fun x : J → X => ∑ j, M (e j) (A (e j) (x j))) =
      Set.range (fun y : J → U => ∑ j, M (e j) (y j)) := by
  have hsub : Set.range (fun x : J → X => ∑ j, M (e j) (A (e j) (x j))) ⊆
      Set.range (fun y : J → U => ∑ j, M (e j) (y j)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun j => A (e j) (x j), rfl⟩
  exact Set.Finite.eq_of_subset_of_card_le (Set.finite_range _) hsub
    (hsize.trans (Nat.card_congr (Equiv.ofInjective _ hinj))).le

private theorem compress_finite
    [Finite K] [Finite I] [Finite E] [Finite U] [Finite X]
    (M : I → U →ₗ[K] V) (edge : E → J ↪ I)
    (hsize : ∀ e, Nat.card (Set.range fun y : J → U => ∑ j, M (edge e j) (y j)) =
      Nat.card (J → X))
    (hbig : ∀ e j, Nat.card {x : J → X // ∃ l, x l = 0} ≤ Nat.card (M (edge e j)).range) :
    ∃ A : I → X →ₗ[K] U, Nat.card {e : E //
      Set.range (fun x : J → X => ∑ j, M (edge e j) (A (edge e j) (x j))) ≠
      Set.range (fun y : J → U => ∑ j, M (edge e j) (y j))} * (Nat.card K - 1) ≤
        2 * Nat.card E := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite X
  have : Finite (X →ₗ[K] U) := Finite.of_injective (fun g : X →ₗ[K] U => (g : X → U))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let := Fintype.ofFinite (I → X →ₗ[K] U)
  let bad (A : I → X →ₗ[K] U) (e : E) :=
    Set.range (fun x : J → X => ∑ j, M (edge e j) (A (edge e j) (x j))) ≠
      Set.range (fun y : J → U => ∑ j, M (edge e j) (y j))
  let cost (A : I → X →ₗ[K] U) (e : E) := if bad A e then Nat.card K - 1 else 0
  have he (e : E) : ∑ A, cost A e ≤ ∑ _ : I → X →ₗ[K] U, (2 : ℕ) := by
    have hc : ∑ A, (1 + cost A e) ≤ 3 * Fintype.card (I → X →ₗ[K] U) := by
      have h := count_edge M (edge e) (hsize e) (hbig e)
      simp only [Finset.card_filter] at h
      rw [sum_comm] at h
      refine le_trans (sum_le_sum fun A _ => ?_) h
      let T : (J → X) →ₗ[K] V :=
        ∑ j, ((M (edge e j)).comp (A (edge e j))).comp (LinearMap.proj j)
      have ht (x : J → X) : T x = evalSum M (edge e) x A := by
        simp [T, evalSum, LinearMap.sum_apply]
      have hp : bad A e → ¬Function.Injective T := by
        intro hb hi
        apply hb
        apply range_eq_of_injective M (edge e) A (hsize e)
        simpa only [Function.Injective, ht, evalSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hi
      simpa only [Finset.card_filter, ht] using kernel_charge T (bad A e) hp
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at hc
    rw [sum_const, card_univ, smul_eq_mul]
    omega
  have h := sum_le_sum (s := univ) fun e _ => he e
  rw [sum_comm, sum_comm (f := fun (_ : E) (_ : I → X →ₗ[K] U) => (2 : ℕ))] at h
  obtain ⟨A, _, hA⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨A, ?_⟩
  simp only [cost, ← sum_filter, sum_const, smul_eq_mul, card_univ] at hA
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card (α := E), mul_comm 2]
  exact hA

/-- Compress a family of subspaces presented by `M i` using one linear map `A i` per vertex.
Each edge is an embedding of the same position type `J`. Assume its original sum has the
size of `J → X` and each incident vertex image is at least as large as the set of tuples
with a zero coordinate. Then at most a `2 / (|K| - 1)` fraction of edges lose part of their sum.
There are no restrictions on intersections between edges. -/
public theorem exists_compression_preserving_edge_sums
    [Finite K] [Finite E] [Finite U] [Finite X]
    (M : I → U →ₗ[K] V) (edge : E → J ↪ I)
    (hsize : ∀ e, Nat.card (Set.range fun y : J → U => ∑ j, M (edge e j) (y j)) =
      Nat.card (J → X))
    (hbig : ∀ e j, Nat.card {x : J → X // ∃ l, x l = 0} ≤ Nat.card (M (edge e j)).range) :
    ∃ A : I → X →ₗ[K] U, Nat.card {e : E //
      Set.range (fun x : J → X => ∑ j, M (edge e j) (A (edge e j) (x j))) ≠
      Set.range (fun y : J → U => ∑ j, M (edge e j) (y j))} * (Nat.card K - 1) ≤
        2 * Nat.card E := by
  classical
  let S := Set.range (fun p : E × J => edge p.1 p.2)
  let inc (e : E) : J ↪ S :=
    ⟨fun j => ⟨edge e j, (e, j), rfl⟩, fun _ _ h => (edge e).injective (congrArg Subtype.val h)⟩
  obtain ⟨A, hA⟩ := compress_finite (fun i : S => M i.val) inc hsize hbig
  let F := Function.extend (Subtype.val : S → I) A 0
  have hf (e : E) (j : J) : F (edge e j) = A (inc e j) :=
    Subtype.val_injective.extend_apply A 0 (inc e j)
  refine ⟨F, ?_⟩
  simp only [hf]
  exact hA

end Cslib
