/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the Quantum Collision Lower Bound

Non-vacuous strict-`module` checks for
`CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound`:
* concrete `1`-to-`1` and `2`-to-`1` functions on `Fin 4` witnessing `isTwoToOne_card_image`,
  `collision_tv_dist_oneToOne` (`0`), and `collision_tv_dist_twoToOne` (`3 / 4`);
* a concrete degree-`2` indicator-product polynomial on `Fin 2` witnessing
  `collision_isIndPoly_lower_bound` and `d = 0` impossibility;
* a concrete non-vacuous `n = 2, T = 2` `runValue` collision distinguisher witnessing
  `collision_query_lower_bound` and `collision_query_lower_bound_measureOut`, plus `T = 0`
  impossibility;
* birthday-paradox embedding counts (`IsTwoToOne.card_injective_comp` at `k = 2` and `k = 3` on
  `Fin 4`) and `IsIndPolyMap` closure under constants, sums, expectations, and arbitrary
  pre- and post-composition (`IsIndPolyMap.comp`).
-/

public section

namespace CslibFrontierTests.QuantumCollisionLowerBound

open Cslib.Quantum
open scoped BigOperators Cslib.Probability.PMF

/-! ### Concrete `1`-to-`1` and `2`-to-`1` witnesses on `Fin 4` -/

/-- Concrete injective witness on `Fin 4`: identity has canonical `k = 2` statistical distance `0`
from uniform. -/
theorem witness_tv_dist_oneToOne :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 4 × Fin 4)).map
        (Prod.map (id : Fin 4 → Fin 4) id))
      (Cslib.Probability.PMF.uniformOfFintype (Fin 4 × Fin 4)) = 0 :=
  collision_tv_dist_oneToOne (f := (id : Fin 4 → Fin 4)) Function.injective_id

/-- Concrete `2`-to-`1` map `x ↦ x / 2` on `Fin 4`. -/
def halfFin4 (x : Fin 4) : Fin 4 := ⟨x.val / 2, by omega⟩

private theorem halfFin4_isTwoToOne : IsTwoToOne halfFin4 := by
  intro y
  fin_cases y <;> decide

/-- Concrete `2`-to-`1` witness on `Fin 4`: `x ↦ x / 2` has image size `2` and canonical `k = 2`
statistical distance `3 / 4 ≥ 2 / 3` from uniform. -/
theorem witness_twoToOne_fin4 :
    2 * (Finset.univ.image halfFin4).card = 4 ∧
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 4 × Fin 4)).map
        (Prod.map halfFin4 halfFin4))
      (Cslib.Probability.PMF.uniformOfFintype (Fin 4 × Fin 4)) = 3 / 4 :=
  ⟨isTwoToOne_card_image halfFin4_isTwoToOne, collision_tv_dist_twoToOne halfFin4_isTwoToOne⟩

/-! ### Concrete indicator-product polynomial witness on `Fin 2` -/

private def eqIndPoly2 (f : Fin 2 → Fin 2) : ℝ :=
  if f 0 = f 1 then 1 else 0

private theorem isTwoToOne_fin2_eq {f : Fin 2 → Fin 2} (hf : IsTwoToOne f) : f 0 = f 1 := by
  rcases hf (f 0) with h0 | h2
  · exfalso
    have hpos : 0 < (Finset.univ.filter fun x : Fin 2 => f x = f 0).card :=
      Finset.card_pos.2 ⟨0, by simp⟩
    omega
  · have hsub : Finset.univ.filter (fun x : Fin 2 => f x = f 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h2)
    have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun x : Fin 2 => f x = f 0) := by
      rw [hsub]
      exact Finset.mem_univ 1
    exact (Finset.mem_filter.1 h1).2.symm

private theorem eqIndPoly2_isIndPolyMap : IsIndPolyMap 2 eqIndPoly2 := by
  refine ⟨fun u => if u.1 = id ∧ u.2 0 = u.2 1 then 1 else 0, fun f => ?_⟩
  have hsum :
      (∑ u : (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
        (if u.1 = id ∧ u.2 0 = u.2 1 then (1 : ℝ) else 0) *
          ∏ j : Fin 2, if f (u.1 j) = u.2 j then (1 : ℝ) else 0) =
      ∑ y : Fin 2, (if f 0 = y then (1 : ℝ) else 0) * (if f 1 = y then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ xs : Fin 2 → Fin 2,
        (∑ ys : Fin 2 → Fin 2,
          (if xs = id ∧ ys 0 = ys 1 then (1 : ℝ) else 0) *
            ∏ j : Fin 2, if f (xs j) = ys j then (1 : ℝ) else 0) =
        if xs = id then
          ∑ ys : Fin 2 → Fin 2,
            (if ys 0 = ys 1 then (1 : ℝ) else 0) *
              ∏ j : Fin 2, if f (id j) = ys j then (1 : ℝ) else 0
        else 0 := by
      intro xs
      by_cases hxs : xs = id
      · subst hxs
        simp
      · simp [hxs]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ ys : Fin 2 → Fin 2,
          (if ys 0 = ys 1 then (1 : ℝ) else 0) *
            ∏ j : Fin 2, if f (id j) = ys j then (1 : ℝ) else 0) =
        ∑ y0 : Fin 2, ∑ y1 : Fin 2,
          (if y0 = y1 then (1 : ℝ) else 0) *
            ((if f 0 = y0 then (1 : ℝ) else 0) * (if f 1 = y1 then (1 : ℝ) else 0)) := by
      let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun ys => (ys 0, ys 1)
          invFun := fun p j => if j = 0 then p.1 else p.2
          left_inv := fun ys => by
            funext j
            fin_cases j <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [e, Fin.prod_univ_two]
    rw [h2]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
    by_cases h0 : f 0 = y <;> by_cases h1 : f 1 = y <;> simp [h0, h1, Ne.symm]
  dsimp only
  rw [hsum]
  simp only [eqIndPoly2, Fin.sum_univ_two]
  generalize f 0 = a
  generalize f 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- Concrete non-vacuous instantiation of `collision_isIndPoly_lower_bound` at `n = 2, d = 2`,
plus `d = 0` impossibility. -/
theorem witness_collision_isIndPoly :
    2 ≤ 9600 * 2 ^ 3 ∧
    ∀ P : (Fin 2 → Fin 2) → ℝ, IsIndPolyMap 0 P → (∀ f, P f ∈ Set.Icc (0 : ℝ) 1) →
      ¬ ((∀ f, Function.Injective f → P f ≤ 1 / 3) ∧ (∀ f, IsTwoToOne f → 2 / 3 ≤ P f)) := by
  refine ⟨collision_isIndPoly_lower_bound (n := 2) (d := 2) ⟨1, rfl⟩ eqIndPoly2_isIndPolyMap
    (fun f => by simp only [eqIndPoly2]; split_ifs <;> norm_num)
    (a := 0) (b := 1) (by norm_num)
    (fun f hf => by
      have hne : f 0 ≠ f 1 := fun h => absurd (hf h) (by decide)
      simp [eqIndPoly2, hne])
    (fun f hf => by simp [eqIndPoly2, isTwoToOne_fin2_eq hf]), ?_⟩
  rintro P hP hIcc ⟨h1, h2⟩
  have h := collision_isIndPoly_lower_bound (n := 2) (d := 0) ⟨1, rfl⟩ hP hIcc
    (a := 1 / 3) (b := 2 / 3) (by norm_num) h1 h2
  omega

/-! ### Non-vacuous `n = 2, T = 2` `runValue` collision distinguisher and `T = 0` impossibility -/

private noncomputable def step2 (a : Fin 2) :
    EuclideanSpace ℂ (ZMod 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod 2) :=
  addStep (a.val : ZMod 2)

private def swapIdxEquiv : (Fin 2 × ZMod 2 × Unit) ≃ (Fin 2 × ZMod 2 × Unit) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 + 1, p.2)
  left_inv := fun ⟨i, _, _⟩ => by fin_cases i <;> rfl
  right_inv := fun ⟨i, _, _⟩ => by fin_cases i <;> rfl

private noncomputable def U2 (k : ℕ) :
    ValueState (Fin 2) (ZMod 2) Unit →ₗᵢ[ℂ] ValueState (Fin 2) (ZMod 2) Unit :=
  if k = 1 then
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapIdxEquiv).toLinearIsometry
  else
    LinearIsometry.id

private noncomputable def init2 : ValueState (Fin 2) (ZMod 2) Unit :=
  ket (0, (0 : ZMod 2), ())

private def out2 : Fin 2 × ZMod 2 × Unit → Bool :=
  fun (_, v, _) => decide (v = 0)

private theorem valueOracle_step2_ket (f : Fin 2 → Fin 2) (i : Fin 2) (v₀ : ZMod 2) :
    valueOracle step2 f (ket (i, v₀, ())) = ket (i, v₀ + (f i).val, ()) := by
  ext ⟨j, v, u⟩
  have hu : u = () := rfl
  subst hu
  simp only [valueOracle_apply]
  by_cases hj : j = i
  · subst hj
    have hslice : (WithLp.toLp 2 fun v' : ZMod 2 => (ket (j, v₀, ()) :
        ValueState (Fin 2) (ZMod 2) Unit).ofLp (j, v', ())) = ket v₀ := by
      ext v'
      simp [ket_apply]
    rw [hslice, step2, addStep_ket, add_comm]
    simp [ket_apply]
  · have hz : (WithLp.toLp 2 fun v' : ZMod 2 => (ket (i, v₀, ()) :
        ValueState (Fin 2) (ZMod 2) Unit).ofLp (j, v', ())) = 0 := by
      ext v'
      simp [ket_apply, hj]
    rw [hz, map_zero]
    simp [ket_apply, hj]

private theorem runValue_dist2 (f : Fin 2 → Fin 2) :
    runValue step2 U2 init2 f 2 =
      ket (1, ((f 0).val : ZMod 2) + ((f 1).val : ZMod 2), ()) := by
  have h0 : runValue step2 U2 init2 f 0 = ket (0, (0 : ZMod 2), ()) := by
    simp [runValue, U2, init2]
  have h1 : runValue step2 U2 init2 f 1 = ket (1, ((f 0).val : ZMod 2), ()) := by
    rw [runValue, h0, valueOracle_step2_ket, zero_add]
    ext ⟨j, v, u⟩
    have hu : u = () := rfl
    subst hu
    simp only [U2, ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.piLpCongrLeft_apply, swapIdxEquiv, ket_apply]
    fin_cases j <;> simp
  rw [runValue, h1, valueOracle_step2_ket]
  simp [U2]

private theorem dist2_oneToOne (f : Fin 2 → Fin 2) (hf : Function.Injective f) :
    measureProb (runValue step2 U2 init2 f 2)
      (Finset.univ.filter fun p => out2 p = true) ≤ 1 / 3 := by
  rw [runValue_dist2, measureProb_ket]
  have hne : ((f 0).val : ZMod 2) + ((f 1).val : ZMod 2) ≠ 0 := by
    have h01 : f 0 ≠ f 1 := fun h => absurd (hf h) (by decide)
    revert h01
    generalize f 0 = a
    generalize f 1 = b
    fin_cases a <;> fin_cases b <;> decide
  simp [out2, hne]

private theorem dist2_twoToOne (f : Fin 2 → Fin 2) (hf : IsTwoToOne f) :
    2 / 3 ≤ measureProb (runValue step2 U2 init2 f 2)
      (Finset.univ.filter fun p => out2 p = true) := by
  rw [runValue_dist2, measureProb_ket]
  have heq : ((f 0).val : ZMod 2) + ((f 1).val : ZMod 2) = 0 := by
    rw [isTwoToOne_fin2_eq hf]
    generalize ((f 1).val : ZMod 2) = z
    fin_cases z <;> decide
  simp [out2, heq]
  norm_num

/-- Concrete non-vacuous instantiation of `collision_query_lower_bound` and
`collision_query_lower_bound_measureOut` at `n = 2, T = 2`. -/
theorem witness_collision_query_lower_bound :
    2 ≤ 76800 * 2 ^ 3 ∧ 2 ≤ 76800 * 2 ^ 3 :=
  ⟨collision_query_lower_bound (n := 2) ⟨1, rfl⟩ step2 U2 (ψ₀ := init2) (norm_ket _) 2
      (Finset.univ.filter fun p => out2 p = true) dist2_oneToOne dist2_twoToOne,
    collision_query_lower_bound_measureOut (n := 2) ⟨1, rfl⟩ step2 U2 (ψ₀ := init2) (norm_ket _) 2
      out2
      (fun f hf => by
        rw [measureOut_eq_ofReal_measureProb]
        exact ENNReal.ofReal_le_ofReal (dist2_oneToOne f hf))
      (fun f hf => by
        rw [measureOut_eq_ofReal_measureProb]
        exact ENNReal.ofReal_le_ofReal (dist2_twoToOne f hf))⟩

/-- Concrete `T = 0` impossibility at `n = 2`: no `0`-query algorithm solves Collision
on `Fin 2`. -/
theorem witness_collision_zero_query_impossible {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin 2 → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin 2) V W →ₗᵢ[ℂ] ValueState (Fin 2) V W)
    {ψ₀ : ValueState (Fin 2) V W} (hψ₀ : ‖ψ₀‖ = 1) (S : Finset (Fin 2 × V × W)) :
    ¬ ((∀ f, Function.Injective f → measureProb (runValue step U ψ₀ f 0) S ≤ 1 / 3) ∧
       (∀ f, IsTwoToOne f → 2 / 3 ≤ measureProb (runValue step U ψ₀ f 0) S)) := by
  rintro ⟨h1, h2⟩
  have h := collision_query_lower_bound (n := 2) ⟨1, rfl⟩ step U hψ₀ 0 S h1 h2
  omega

/-- Birthday-paradox embedding count for `halfFin4` (`N = 4`) both within (`k = 2`, count `8`)
and above (`k = 3`, count `0`) the `2 * k ≤ N` threshold. -/
theorem witness_card_injective_comp_twoToOne :
    (Finset.univ.filter fun e : Fin 2 ↪ Fin 4 => Function.Injective (halfFin4 ∘ e)).card = 8 ∧
    (Finset.univ.filter fun e : Fin 3 ↪ Fin 4 => Function.Injective (halfFin4 ∘ e)).card = 0 := by
  refine ⟨?_, ?_⟩
  · rw [halfFin4_isTwoToOne.card_injective_comp]
    decide
  · rw [halfFin4_isTwoToOne.card_injective_comp]
    decide

/-- Closure of `IsIndPolyMap 2` under constants, linear combinations, finite sums, uniform
expectations, and non-bijective pre- and post-composition (`Fin 3 → Fin 4` into `Fin 2 → Fin 2`). -/
theorem witness_isIndPolyMap_closure {P : (Fin 2 → Fin 2) → ℝ} (hP : IsIndPolyMap 2 P)
    (r : Fin 4 → Fin 2) (h : Fin 2 → Fin 3) :
    IsIndPolyMap 2 (fun g : Fin 3 → Fin 4 =>
      (1 : ℝ) + ∑ _i ∈ Finset.range 2,
        2 * 𝔼 (π : Equiv.Perm (Fin 2)), P (r ∘ g ∘ (h ∘ π))) :=
  (IsIndPolyMap.const (by decide) 1).add <|
    IsIndPolyMap.sum (Finset.range 2)
      (fun _ g => 2 * 𝔼 (π : Equiv.Perm (Fin 2)), P (r ∘ g ∘ (h ∘ π))) fun _ _ =>
      (IsIndPolyMap.expect (fun (π : Equiv.Perm (Fin 2)) g => P (r ∘ g ∘ (h ∘ π))) fun π =>
        hP.comp r (h ∘ π)).smul 2

end CslibFrontierTests.QuantumCollisionLowerBound
