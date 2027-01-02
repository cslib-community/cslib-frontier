/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.WeightedEffectiveResistance
public import CslibFrontier.Probability.MarkovChain.Conductance
public import CslibFrontier.Probability.MarkovChain.HittingTime
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Commute time for a weighted walk

Normalize each row of a symmetric nonnegative weight matrix to obtain a walk. With connected
positive support, the sum of the two opposite expected hitting times is the total row weight
times the effective resistance. A diagonal weight adds holding probability and contributes once
to the total row weight, but does not contribute to the electrical current. The formula also
holds at coincident endpoints, even for a zero-weight singleton.

First-step conditioning gives the current equation away from the target, and conservation
determines the current at the target. Subtracting two target potentials and scaling gives a
unit-current potential.

## Main results

* `Cslib.Probability.MarkovChain.hittingTime_add_hittingTime_ofSymmetricWeights`:
  the weighted commute-time identity.
* `Cslib.Probability.MarkovChain.weightedEffectiveResistance_triangle`: the triangle inequality.
-/

public section

open Finset Matrix Cslib.ForMathlib.Matrix
open scoped ENNReal

namespace Cslib.Probability.MarkovChain

variable {V : Type*} [Fintype V] {A : Matrix V V ℝ}

private theorem rowSum_pos_of_pos (h_nonneg : ∀ x y, 0 ≤ A x y) {x y : V}
    (hxy : 0 < A x y) : 0 < ∑ z, A x z :=
  hxy.trans_le (single_le_sum (fun z _ ↦ h_nonneg x z) (mem_univ y))

private theorem rowSum_pos_of_reachable_ne (h_nonneg : ∀ x y, 0 ≤ A x y) {x v : V}
    (h : Relation.ReflTransGen (fun s t ↦ 0 < A s t) x v) (hxv : x ≠ v) :
    0 < ∑ y, A x y := by
  obtain ⟨y, hxy, _⟩ := h.cases_head.resolve_left hxv
  exact rowSum_pos_of_pos h_nonneg hxy

private theorem totalWeight_pos_of_reachable_ne (h_nonneg : ∀ x y, 0 ≤ A x y) {u v : V}
    (h : Relation.ReflTransGen (fun s t ↦ 0 < A s t) u v) (huv : u ≠ v) :
    0 < ∑ x, ∑ y, A x y :=
  (rowSum_pos_of_reachable_ne h_nonneg h huv).trans_le
    (single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ h_nonneg x y) (mem_univ u))

variable [DecidableEq V]

private theorem ofSymmetricWeights_rowSum_apply_of_pos (h_nonneg : ∀ x y, 0 ≤ A x y)
    {x : V} (hx : 0 < ∑ y, A x y) (y : V) :
    ofSymmetricWeights A (fun z ↦ ∑ t, A z t) h_nonneg (fun _ ↦ le_rfl) x y =
      ENNReal.ofReal (A x y / ∑ z, A x z) := by
  rw [ofSymmetricWeights_apply_of_pos A (fun z ↦ ∑ t, A z t) h_nonneg (fun _ ↦ le_rfl) hx]
  simp only [sub_self, ite_self, add_zero]

private theorem hittingTime_rowSum_ne_top (h_nonneg : ∀ x y, 0 ≤ A x y)
    (h_conn : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y) (v x : V) :
    let P := ofSymmetricWeights A (fun z ↦ ∑ t, A z t) h_nonneg (fun _ ↦ le_rfl)
    hittingTime P v x ≠ ⊤ := by
  intro P
  refine hittingTime_ne_top (S := Set.univ) (by simp) (fun y _ ↦ ?_) (Set.mem_univ x)
  refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) y v (h_conn y v)
  have ha := rowSum_pos_of_pos h_nonneg hab
  change ofSymmetricWeights A (fun z ↦ ∑ t, A z t) h_nonneg (fun _ ↦ le_rfl) a b ≠ 0
  rw [ofSymmetricWeights_rowSum_apply_of_pos h_nonneg ha]
  exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos hab ha)

private theorem laplacian_mulVec_hittingTime_toReal (hA : A.IsSymm)
    (h_nonneg : ∀ x y, 0 ≤ A x y)
    (h_conn : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y) (v : V) :
    let w := fun x ↦ ∑ y, A x y
    let P := ofSymmetricWeights A w h_nonneg (fun _ ↦ le_rfl)
    A.laplacian *ᵥ (fun x ↦ (hittingTime P v x).toReal) =
      fun x ↦ w x - if x = v then ∑ z, w z else 0 := by
  intro w P
  let H (x : V) := (hittingTime P v x).toReal
  change A.laplacian *ᵥ H = _
  have hoff (x : V) (hxv : x ≠ v) : (A.laplacian *ᵥ H) x = w x := by
    have hwx : 0 < w x := rowSum_pos_of_reachable_ne h_nonneg (h_conn x v) hxv
    have hterm (y : V) : P x y * hittingTime P v y ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hittingTime_rowSum_ne_top h_nonneg h_conn v y)
    have hprob (y : V) : (P x y).toReal = A x y / w x :=
      (congrArg ENNReal.toReal (ofSymmetricWeights_rowSum_apply_of_pos h_nonneg hwx y)).trans
        (ENNReal.toReal_ofReal (div_nonneg (h_nonneg x y) hwx.le))
    have hstep : H x = 1 + ∑ y, A x y / w x * H y := by
      have h := congrArg ENNReal.toReal (hittingTime_eq_of_ne (P := P) hxv)
      rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun y _ ↦ hterm y),
        ENNReal.toReal_one, ENNReal.toReal_sum fun y _ ↦ hterm y] at h
      simpa only [H, ENNReal.toReal_mul, hprob] using h
    have hcancel (y : V) : w x * (A x y / w x * H y) = A x y * H y := by
      rw [← mul_assoc, mul_comm (w x), div_mul_cancel₀ _ hwx.ne']
    have hscaled := congrArg (w x * ·) hstep
    simp only [mul_add, mul_one, mul_sum, hcancel] at hscaled
    simp only [laplacian_mulVec_apply_eq_sum, mul_sub, sum_sub_distrib, ← sum_mul]
    linarith only [hscaled]
  funext x
  by_cases hxv : x = v
  · subst x
    have hsum := sum_laplacian_mulVec_eq_zero hA H
    have hoffSum : (∑ x : {x // x ≠ v}, (A.laplacian *ᵥ H) x) =
        ∑ x : {x // x ≠ v}, w x := sum_congr rfl fun x _ ↦ hoff x x.property
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v, hoffSum] at hsum
    rw [ite_eq_left rfl, Fintype.sum_eq_add_sum_subtype_ne w v]
    linarith only [hsum]
  · simpa only [ite_eq_right hxv, sub_zero] using hoff x hxv

/-- For the walk obtained by normalizing the rows of a symmetric nonnegative weight matrix
with connected positive support, the sum of the two opposite expected hitting times is
the total entry weight times the effective resistance. -/
theorem hittingTime_add_hittingTime_ofSymmetricWeights (hA : A.IsSymm)
    (h_nonneg : ∀ x y, 0 ≤ A x y)
    (h_conn : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y) (u v : V) :
    let P := ofSymmetricWeights A (fun x ↦ ∑ y, A x y) h_nonneg (fun _ ↦ le_rfl)
    hittingTime P v u + hittingTime P u v =
      ENNReal.ofReal ((∑ x, ∑ y, A x y) * weightedEffectiveResistance hA h_nonneg h_conn u v) := by
  intro P
  by_cases huv : u = v
  · subst v
    simp only [hittingTime_self, weightedEffectiveResistance_self, add_zero, mul_zero,
      ENNReal.ofReal_zero]
  let w (x : V) := ∑ y, A x y
  let M := ∑ x, w x
  have hM : 0 < M := totalWeight_pos_of_reachable_ne h_nonneg (h_conn u v) huv
  let H (v x : V) := (hittingTime P v x).toReal
  let φ : V → ℝ := M⁻¹ • (H v - H u)
  have hφ : A.laplacian *ᵥ φ = Pi.single u 1 - Pi.single v 1 := by
    change A.laplacian *ᵥ (M⁻¹ • (H v - H u)) = _
    rw [mulVec_smul, mulVec_sub, laplacian_mulVec_hittingTime_toReal hA h_nonneg h_conn v,
      laplacian_mulVec_hittingTime_toReal hA h_nonneg h_conn u]
    funext x
    change M⁻¹ * ((w x - if x = v then M else 0) - (w x - if x = u then M else 0)) =
      (Pi.single u 1 : V → ℝ) x - (Pi.single v 1 : V → ℝ) x
    have hcurrent (t : V) : M⁻¹ * (if x = t then M else 0) = (Pi.single t 1 : V → ℝ) x := by
      by_cases h : x = t <;>
        simp only [h, ↓reduceIte, Pi.single_apply, inv_mul_cancel₀ hM.ne', mul_zero]
    rw [sub_sub_sub_cancel_left, mul_sub, hcurrent, hcurrent]
  have hv : hittingTime P v u ≠ ⊤ := hittingTime_rowSum_ne_top h_nonneg h_conn v u
  have hu : hittingTime P u v ≠ ⊤ := hittingTime_rowSum_ne_top h_nonneg h_conn u v
  have hreal : (hittingTime P v u + hittingTime P u v).toReal =
      M * weightedEffectiveResistance hA h_nonneg h_conn u v := by
    rw [weightedEffectiveResistance_eq_voltage hA h_nonneg h_conn hφ, ENNReal.toReal_add hv hu]
    simp only [φ, H, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hittingTime_self,
      ENNReal.toReal_zero, sub_zero, zero_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hM.ne',
      one_mul, sub_neg_eq_add]
  change _ = ENNReal.ofReal (M * weightedEffectiveResistance hA h_nonneg h_conn u v)
  rw [← hreal, ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hv, hu⟩)]

/-- Weighted effective resistance satisfies the triangle inequality, by the two hitting-time
triangle inequalities. -/
theorem weightedEffectiveResistance_triangle (hA : A.IsSymm)
    (h_nonneg : ∀ x y, 0 ≤ A x y)
    (h_conn : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y) (u v z : V) :
    weightedEffectiveResistance hA h_nonneg h_conn u z ≤
      weightedEffectiveResistance hA h_nonneg h_conn u v +
      weightedEffectiveResistance hA h_nonneg h_conn v z := by
  let R := weightedEffectiveResistance hA h_nonneg h_conn
  have hn (x y : V) : 0 ≤ R x y := weightedEffectiveResistance_nonneg hA h_nonneg h_conn x y
  by_cases huz : u = z
  · subst z
    rw [weightedEffectiveResistance_self]
    exact add_nonneg (hn u v) (hn v u)
  let M := ∑ x, ∑ y, A x y
  have hM : 0 < M := totalWeight_pos_of_reachable_ne h_nonneg (h_conn u z) huz
  let P := ofSymmetricWeights A (fun x ↦ ∑ y, A x y) h_nonneg (fun _ ↦ le_rfl)
  have htri : hittingTime P z u + hittingTime P u z ≤
      (hittingTime P v u + hittingTime P u v) + (hittingTime P z v + hittingTime P v z) :=
    (add_le_add (hittingTime_le_add (P := P) v z u) (hittingTime_le_add (P := P) v u z)).trans_eq
      (by ac_rfl)
  rw [hittingTime_add_hittingTime_ofSymmetricWeights hA h_nonneg h_conn u z,
    hittingTime_add_hittingTime_ofSymmetricWeights hA h_nonneg h_conn u v,
    hittingTime_add_hittingTime_ofSymmetricWeights hA h_nonneg h_conn v z,
    ← ENNReal.ofReal_add (mul_nonneg hM.le (hn u v)) (mul_nonneg hM.le (hn v z)), ← mul_add] at htri
  exact (mul_le_mul_iff_of_pos_left hM).mp
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM.le (add_nonneg (hn u v) (hn v z)))).mp htri)

private example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    ∃ (hA : A.IsSymm) (hn : ∀ x y, 0 ≤ A x y)
      (hc : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y),
      let P := ofSymmetricWeights A (fun x ↦ ∑ y, A x y) hn (fun _ ↦ le_rfl)
      weightedEffectiveResistance hA hn hc 0 0 = 0 ∧
        hittingTime P 0 0 + hittingTime P 0 0 = 0 := by
  intro A
  have hA : A.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hn (x y : Fin 1) : 0 ≤ A x y := le_rfl
  have hc (x y : Fin 1) : Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y := by
    rw [Subsingleton.elim y x]
  refine ⟨hA, hn, hc, weightedEffectiveResistance_self hA hn hc 0, ?_⟩
  rw [hittingTime_add_hittingTime_ofSymmetricWeights hA hn hc 0 0]
  simp only [weightedEffectiveResistance_self, mul_zero, ENNReal.ofReal_zero]

private example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![7, 2; 2, 11]
    ∃ (hA : A.IsSymm) (hn : ∀ x y, 0 ≤ A x y)
      (hc : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y),
      let P := ofSymmetricWeights A (fun x ↦ ∑ y, A x y) hn (fun _ ↦ le_rfl)
      weightedEffectiveResistance hA hn hc 0 1 = 1 / 2 ∧
        hittingTime P 1 0 + hittingTime P 0 1 = 11 ∧
        hittingTime P 1 0 = ENNReal.ofReal (9 / 2) ∧
        hittingTime P 0 1 = ENNReal.ofReal (13 / 2) ∧
        weightedEffectiveResistance hA hn hc 0 1 ≤ (A 0 1)⁻¹ ∧
        weightedEffectiveResistance hA hn hc 0 0 ≤ (A 0 0)⁻¹ := by
  intro A
  have hA : A.IsSymm := by
    refine Matrix.IsSymm.ext fun x y ↦ ?_
    fin_cases x <;> fin_cases y <;> rfl
  have hpos (x y : Fin 2) : 0 < A x y := by
    fin_cases x <;> fin_cases y <;> norm_num [A]
  have hn (x y : Fin 2) : 0 ≤ A x y := (hpos x y).le
  have hc (x y : Fin 2) : Relation.ReflTransGen (fun s t ↦ 0 < A s t) x y := .single (hpos x y)
  let φ : Fin 2 → ℝ := ![1 / 2, 0]
  have hφ : A.laplacian *ᵥ φ = Pi.single 0 1 - Pi.single 1 1 := by
    funext x
    fin_cases x <;>
      norm_num [laplacian_mulVec_apply_eq_sum, A, φ, Fin.sum_univ_two,
        Pi.sub_apply, Pi.single_apply]
  have hR : weightedEffectiveResistance hA hn hc 0 1 = 1 / 2 := by
    rw [weightedEffectiveResistance_eq_voltage hA hn hc hφ]
    norm_num [φ]
  let P := ofSymmetricWeights A (fun x ↦ ∑ y, A x y) hn (fun _ ↦ le_rfl)
  have hfirst (x v : Fin 2) (hxv : x ≠ v) :
      (hittingTime P v x).toReal =
        1 + (A x x / ∑ y, A x y) * (hittingTime P v x).toReal := by
    have ht : hittingTime P v x ≠ ⊤ := hittingTime_rowSum_ne_top hn hc v x
    have hstep : hittingTime P v x = 1 + P x x * hittingTime P v x := by
      have h := hittingTime_eq_of_ne (P := P) hxv
      rw [sum_eq_single x] at h
      · exact h
      · intro y _ hyx
        have hyv : y = v := by omega
        rw [hyv, hittingTime_self, mul_zero]
      · intro hx
        exact (hx (mem_univ x)).elim
    have hw := rowSum_pos_of_pos hn (hpos x x)
    have hp : P x x = ENNReal.ofReal (A x x / ∑ y, A x y) :=
      ofSymmetricWeights_rowSum_apply_of_pos hn hw x
    have hr := congrArg ENNReal.toReal hstep
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ht),
      ENNReal.toReal_one, ENNReal.toReal_mul, hp,
      ENNReal.toReal_ofReal (div_nonneg (hn x x) hw.le)] at hr
    exact hr
  have h01 : hittingTime P 1 0 = ENNReal.ofReal (9 / 2) := by
    rw [← ENNReal.ofReal_toReal (hittingTime_rowSum_ne_top hn hc 1 0)]
    congr 1
    have h := hfirst 0 1 (by decide)
    norm_num [A, Fin.sum_univ_two] at h
    linarith only [h]
  have h10 : hittingTime P 0 1 = ENNReal.ofReal (13 / 2) := by
    rw [← ENNReal.ofReal_toReal (hittingTime_rowSum_ne_top hn hc 0 1)]
    congr 1
    have h := hfirst 1 0 (by decide)
    norm_num [A, Fin.sum_univ_two] at h
    linarith only [h]
  refine ⟨hA, hn, hc, hR, ?_, h01, h10,
    weightedEffectiveResistance_le_inv_of_pos hA hn hc (hpos 0 1),
    weightedEffectiveResistance_le_inv_of_pos hA hn hc (hpos 0 0)⟩
  rw [hittingTime_add_hittingTime_ofSymmetricWeights hA hn hc 0 1, hR]
  norm_num [A, Fin.sum_univ_two]

end Cslib.Probability.MarkovChain
