/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.SliceBoundedness
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Quantum.Algebra.GatedAgreement

/-!
# Commutation of evaluated slice effects

The evaluated slice commutator is controlled by agreement with the point
measurements, the diagonal test, the failures charged to the slice majorants,
and agreement with a commuting copy of the polynomial measurements. The product
replacements follow the proof of Lemma 11.1 in [JNVWY2020LowIndividualDegree].

## Main results

* `Cslib.PCP.LowIndividualDegree.evaluatedSlice_successfulPairDefect_le` bounds
  the averaged squared commutators of the successful evaluated effects.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Finset MvPolynomial
open scoped BigOperators Real

variable {F A : Type*} {m d : ℕ} [Fintype F]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable [Field F] [DecidableEq F]

/-- Agreement with the point measurement, the diagonal loss, the failure charge and
the polynomial copy defect bound the commutators of the successful evaluated effects. -/
theorem evaluatedSlice_successfulPairDefect_le_atDegrees
    (S : CommutingStrategy (Question F (m + 1)) (Question F (m + 1))
      (Answer F (m + 1)) (Answer F (m + 1)) A)
    (hPoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLine : ∀ L, (S.bob (.diagonal L)).IsProjective) (degree D : ℕ)
    (M : F → Measurement (Option (BoundedPolynomial F m d)) A) (hM : ∀ x, (M x).IsProjective)
    (Z : F → A) (hZ : ∀ x, 0 ≤ Z x)
    (hbound : ∀ x (g : BoundedPolynomial F m d),
      averagePolynomialPointEffect (fun u => decodedPoint S.alice (Fin.snoc u x)) g ≤ Z x)
    (hMP : ∀ x w g a, Commute ((M x).effect g) ((decodedPoint S.alice w).effect a))
    (hMZ : ∀ x y g, Commute ((M x).effect g) (Z y))
    (N : F → Measurement (Option (BoundedPolynomial F m d)) A) (hN : ∀ x, (N x).IsProjective)
    (hMN : ∀ x y a b, Commute ((M x).effect a) ((N y).effect b))
    {η ζ ξ : ℝ}
    (hcopy : (𝔼 x, Measurement.successfulCopyDefect S.state (M x) (N x)) ≤ ξ)
    (hfail : (𝔼 x : F, (S.state ((M x).effect none * Z x)).re) ≤ ζ) :
    let P (w : Point F (m + 1)) :=
      evaluatePolynomialMeasurement (M (w (Fin.last m))) (Fin.init w)
    (𝔼 w, Measurement.successfulMismatch S.state (P w) (decodedPoint S.alice w)) ≤ η →
    (𝔼 u, 𝔼 v, Measurement.successfulPairDefect S.state (P u) (P v)) ≤
      2 * (4 * √(2 * η) + 2 * √(64 * (m + 1 : ℝ) *
        (1 - (branchGameWithDiagonalCap (F := F) m degree D .diagonal).commutingWinProb S)) +
          2 * √ζ + 2 * √ξ) := by
  intro P hη
  let R (w : Point F (m + 1)) :=
    evaluatePolynomialMeasurement (N (w (Fin.last m))) (Fin.init w)
  have hPR (u v : Point F (m + 1)) (a b : Option F) :
      Commute ((P u).effect a) ((R v).effect b) :=
    Measurement.commute_map_map (M _) (N _) (hMN _ _)
      (Option.map fun g => eval (Fin.init u) g.val)
      (Option.map fun g => eval (Fin.init v) g.val) a b
  have hξ : (𝔼 w, Measurement.successfulCopyDefect S.state (P w) (R w)) ≤ ξ := by
    refine (expect_le_expect fun w _ => Measurement.successfulCopyDefect_map_le S.state (M _)
      (N _) (hM _) (hN _) (fun a b => hMN _ _ (some a) (some b))
      (fun g => eval (Fin.init w) g.val)).trans ?_
    rw [← Fintype.expect_fin_snoc]
    simpa only [Fin.snoc_last, Fintype.expect_const] using hcopy
  let Q (u : Point F (m + 1)) := decodedPoint S.alice u
  let p (u : Point F (m + 1)) (a : F) := (P u).effect (some a)
  let b (u : Point F (m + 1)) (a : F) := (Q u).effect a
  let G (u : Point F (m + 1)) := (P u).successfulEffect
  let δ := 64 * (m + 1 : ℝ) *
    (1 - (branchGameWithDiagonalCap (F := F) m degree D .diagonal).commutingWinProb S)
  let defect (u : Point F (m + 1)) := ∑ a : F, S.state.norm (p u a - G u * b u a) ^ 2
  let score (f : Point F (m + 1) → Point F (m + 1) → F → F → A) :=
    𝔼 u, 𝔼 v, ∑ a : F, ∑ c : F, (S.state (f u v a c)).re
  -- Expand the squared commutator into the first and last of these averaged products.
  let s0 := score fun u v a c => p u a * p v c * p u a * p v c
  let s1 := score fun u v a c => p u a * p v c * p u a * (G v * b v c)
  let s2 := score fun u v a c => p u a * p v c * p u a * b v c
  let s3 := score fun u v a c => p u a * p v c * G u * (b v c * b u a)
  let s4 := score fun u v a c => p u a * p v c * G u * (b u a * b v c)
  let s5 := score fun u v a c => p u a * p v c * (b u a * b v c)
  let s6 := score fun u v a c => p u a * p v c * b v c
  let s7 := score fun u v a c => p u a * p v c
  let s8 := score fun u v a c => p v c * p u a * p v c
  have hP (u : Point F (m + 1)) : (P u).IsProjective :=
    (hM _).map (Option.map fun g => eval (Fin.init u) g.val)
  have hQ (u : Point F (m + 1)) : (Q u).IsProjective := (hPoint u).map decodePoint
  have hPQ (u v : Point F (m + 1)) (a : Option F) (c : F) :
      Commute ((P u).effect a) ((Q v).effect c) :=
    (Measurement.commute_map_right (M _) _ _ (fun g => (hMP _ _ g c).symm) a).symm
  have hPZ (u : Point F (m + 1)) (x : F) (a : Option F) :
      Commute ((P u).effect a) (Z x) :=
    (Measurement.commute_map_right (M _) _ _ (fun g => (hMZ _ _ g).symm) a).symm
  have hdefect₀ (u : Point F (m + 1)) : 0 ≤ defect u :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hdefect : (𝔼 u, defect u) ≤ 2 * η := by
    have he (u : Point F (m + 1)) :
        defect u = 2 * Measurement.successfulMismatch S.state (P u) (Q u) := by
      simpa only [defect, p, G, b, P, evaluatePolynomialMeasurement_successfulEffect] using
        evaluatedSlice_gated_stateDist_eq S.state (M (u (Fin.last m))) (Q u)
          (hM _) (hQ u) (fun g a => hMP _ _ g a) (Fin.init u)
    simpa only [he, ← mul_expect] using mul_le_mul_of_nonneg_left hη zero_le_two
  have hscore (f g : Point F (m + 1) → Point F (m + 1) → F → F → A) :
      score f - score g = 𝔼 z : Point F (m + 1) × Point F (m + 1),
        ∑ a : F, ∑ c : F, ((S.state (f z.1 z.2 a c)).re - (S.state (g z.1 z.2 a c)).re) := by
    simp only [score, Fintype.expect_prod_type, sum_sub_distrib, expect_sub_distrib]
  -- Replacing one slice effect by its gated point effect costs `√(2 η)`.
  have hrep (f g : Point F (m + 1) → Point F (m + 1) → F → F → A)
      (w : Point F (m + 1) × Point F (m + 1) → Point F (m + 1))
      (hw : (𝔼 z, defect (w z)) = 𝔼 u, defect u)
      (h : ∀ z, |∑ a : F, ∑ c : F, (S.state (f z.1 z.2 a c)).re -
        ∑ a : F, ∑ c : F, (S.state (g z.1 z.2 a c)).re| ≤ √(defect (w z))) :
      |score f - score g| ≤ √(2 * η) := by
    rw [hscore]
    exact Fintype.abs_expect_le_sqrt_of_expect_le _ (fun z => defect (w z))
      (fun z => hdefect₀ (w z)) (fun z => by simpa only [sum_sub_distrib] using h z)
      (hw ▸ hdefect)
  -- Replace each slice effect by its gated point effect, charging the omitted failure terms.
  have h01 : |s0 - s1| ≤ √(2 * η) := hrep _ _ Prod.snd (Fintype.expect_comp_snd defect)
    fun z => Measurement.abs_sum_sandwich_replace_le S.state (P z.1) (P z.2) (hP z.1)
      (fun c => G z.2 * b z.2 c)
  have h12 : |s1 - s2| ≤ √ζ := by
    let loss (u v : Point F (m + 1)) :=
      ∑ a : F, ∑ c : F, (S.state (p u a * p v c * p u a * (P v).effect none * b v c)).re
    have he : s2 - s1 = 𝔼 u, 𝔼 v, loss u v := by
      simp only [s2, s1, score, loss, Measurement.effect_none_eq_one_sub_successfulEffect,
        mul_sub, sub_mul, mul_one, map_sub, Complex.sub_re, sum_sub_distrib, expect_sub_distrib,
        mul_assoc, G]
    rw [abs_sub_comm, he]
    simp only [Fintype.expect_eq_expect_snoc (loss _)]
    have hfixed (u : Point F (m + 1)) :
        |𝔼 x : F, 𝔼 v : Point F m, loss u (Fin.snoc v x)| ≤ √ζ :=
      Fintype.abs_expect_le_sqrt_of_expect_le _
        (fun x => (S.state ((M x).effect none * Z x)).re)
        (fun x => S.state.re_apply_nonneg ((hMZ x x none).mul_nonneg ((M x).nonneg none) (hZ x)))
        (fun x => by
          simpa only [loss, b, p, P, Fin.snoc_last, Fin.init_snoc,
            evaluatePolynomialMeasurement_effect_none] using
            abs_average_evaluated_sandwich_failure_le S.state (M x) (P u) (hM x) (hP u)
              (fun v => Q (Fin.snoc v x)) (Z x) (hZ x) (hbound x)
              (fun a v c => hMP x (Fin.snoc v x) a c) (fun a v c => hPQ u (Fin.snoc v x) a c)
              (fun a => hMZ x x a) (hPZ u x)) hfail
    exact (abs_expect_le _ _).trans
      ((expect_le_expect fun u _ => hfixed u).trans_eq (Fintype.expect_const _))
  have h23 : |s2 - s3| ≤ √(2 * η) := hrep _ _ Prod.fst (Fintype.expect_comp_fst defect)
    fun z => Measurement.abs_sum_matching_replace_le
      S.state (P z.1) (P z.2) (hP z.1) (Q z.1) (Q z.2) (hPQ z.1 z.2) (hPQ z.2 z.2)
  have h34 : |s3 - s4| ≤ √δ := by
    rw [hscore]
    refine Fintype.abs_expect_le_sqrt_of_expect_le _
      (fun z => Measurement.pairCommutatorDefect S.state (Q z.1) (Q z.2))
      (fun z => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun z => by
        simpa only [sum_sub_distrib] using (abs_sub_comm _ _).trans_le
          (Measurement.abs_sum_mul_pointOrder_sub_le S.state (P z.1) (P z.2)
            (hP z.1) (hP z.2) (Q z.1) (Q z.2) (G z.1) (P z.1).successfulEffect_mem_Icc)) ?_
    simpa only [Fintype.expect_prod_type] using
      decodedPoint_pairCommutatorDefect_le_atDegrees S hPoint hLine degree D
  have h45 : |s4 - s5| ≤ √δ + √ζ := by
    rw [abs_sub_comm, hscore, Fintype.expect_prod_type]
    have he (u v : Point F (m + 1)) (a c : F) :
        p u a * p v c * (b u a * b v c) - p u a * p v c * G u * (b u a * b v c) =
        p u a * p v c * (P u).effect none * (b u a * b v c) := by
      dsimp only [G]
      rw [Measurement.effect_none_eq_one_sub_successfulEffect]
      noncomm_ring
    simpa only [← Complex.sub_re, ← map_sub, he] using
      abs_average_evaluated_failure_pointProduct_le_atDegrees
        S hPoint hLine degree D M hM Z hZ hbound hMP hMZ hfail
  have h56 : |s5 - s6| ≤ √(2 * η) := hrep _ _ Prod.fst (Fintype.expect_comp_fst defect)
    fun z => Measurement.abs_sum_matching_drop_le S.state (P z.1) (P z.2)
      (hP z.1) (Q z.1) (Q z.2) (hPQ z.1 z.1) (hPQ z.2 z.1) (hPQ z.2 z.2)
  have h67 : |s6 - s7| ≤ √(2 * η) := hrep _ _ Prod.snd (Fintype.expect_comp_snd defect)
    fun z => Measurement.abs_sum_right_drop_le S.state (P z.1) (P z.2) (hP z.2) (Q z.2)
  -- Insert the commuting copy to move the final evaluated effect to the front.
  have h78 : |s7 - s8| ≤ 2 * √ξ := by
    rw [hscore]
    refine (abs_expect_le _ _).trans ((expect_le_expect
      (g := fun z => 2 * √(Measurement.successfulCopyDefect S.state (P z.2) (R z.2)))
      fun z _ => ?_).trans ?_)
    · simpa only [sum_sub_distrib] using Measurement.abs_sum_sandwich_copy_le
        S.state (P z.1) (P z.2) (R z.2) (hP z.2) (hPR z.1 z.2) (hPR z.2 z.2)
    · rw [Fintype.expect_comp_snd
          (fun w => 2 * √(Measurement.successfulCopyDefect S.state (P w) (R w))), ← mul_expect]
      exact mul_le_mul_of_nonneg_left
        ((Fintype.expect_sqrt_le_sqrt_expect _ (fun z => sum_nonneg fun _ _ => sq_nonneg _)).trans
          (Real.sqrt_le_sqrt hξ)) (by norm_num)
  rw [Measurement.mean_successfulPairDefect_eq S.state P hP]
  change 2 * (s8 - s0) ≤ 2 * (4 * √(2 * η) + 2 * √δ + 2 * √ζ + 2 * √ξ)
  linarith [neg_abs_le (s0 - s1), neg_abs_le (s1 - s2), neg_abs_le (s2 - s3),
    neg_abs_le (s3 - s4), neg_abs_le (s4 - s5), neg_abs_le (s5 - s6),
    neg_abs_le (s6 - s7), neg_abs_le (s7 - s8)]

/-- Agreement with the point measurement, the diagonal loss, the failure charge and
the polynomial copy defect bound the commutators of the successful evaluated effects. -/
theorem evaluatedSlice_successfulPairDefect_le
    (S : CommutingStrategy (Question F (m + 1)) (Question F (m + 1))
      (Answer F (m + 1)) (Answer F (m + 1)) A)
    (hPoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLine : ∀ L, (S.bob (.diagonal L)).IsProjective) (degree : ℕ)
    (M : F → Measurement (Option (BoundedPolynomial F m d)) A) (hM : ∀ x, (M x).IsProjective)
    (Z : F → A) (hZ : ∀ x, 0 ≤ Z x)
    (hbound : ∀ x (g : BoundedPolynomial F m d),
      averagePolynomialPointEffect (fun u => decodedPoint S.alice (Fin.snoc u x)) g ≤ Z x)
    (hMP : ∀ x w g a, Commute ((M x).effect g) ((decodedPoint S.alice w).effect a))
    (hMZ : ∀ x y g, Commute ((M x).effect g) (Z y))
    (N : F → Measurement (Option (BoundedPolynomial F m d)) A) (hN : ∀ x, (N x).IsProjective)
    (hMN : ∀ x y a b, Commute ((M x).effect a) ((N y).effect b))
    {η ζ ξ : ℝ}
    (hcopy : (𝔼 x, Measurement.successfulCopyDefect S.state (M x) (N x)) ≤ ξ)
    (hfail : (𝔼 x : F, (S.state ((M x).effect none * Z x)).re) ≤ ζ) :
    let P (w : Point F (m + 1)) :=
      evaluatePolynomialMeasurement (M (w (Fin.last m))) (Fin.init w)
    (𝔼 w, Measurement.successfulMismatch S.state (P w) (decodedPoint S.alice w)) ≤ η →
    (𝔼 u, 𝔼 v, Measurement.successfulPairDefect S.state (P u) (P v)) ≤
      2 * (4 * √(2 * η) + 2 * √(64 * (m + 1 : ℝ) *
        (1 - (branchGame (F := F) m degree .diagonal).commutingWinProb S)) +
          2 * √ζ + 2 * √ξ) := by
  rw [branchGame_eq_withDiagonalCap]
  exact evaluatedSlice_successfulPairDefect_le_atDegrees S hPoint hLine degree ((m + 1) * degree)
    M hM Z hZ hbound hMP hMZ N hN hMN hcopy hfail

end Cslib.PCP.LowIndividualDegree
