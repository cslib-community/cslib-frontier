/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.HadamardClass
import CslibFrontier.Foundations.Geometry.CAT0.Toolkit

/-!
# From barycenters to directions

**[OpenAI2026HamiltonianPermanent, proof of Theorem 7.1, first part].** Let `q` be a distribution
on `L` layouts `b_ℓ : Fin n → Bool`, `z_{ℓ, v}` points of a member `Y` of a class of Hadamard
spaces, and `u_i` the `q`-barycenter of the points `z_{ℓ, b_ℓ(i)}` selected by the row `i`.
If the rows are separated, `n⁻² ∑_{i, i'} d(u_i, u_{i'})² ≥ s² > 0` (the conclusion of
[OpenAI2026HamiltonianPermanent, Lemma 7.2]), then in the tangent cone at the barycenter `p` of the
`u_i`, which is a member of the class, the points `x_i = log_p(u_i) / σ`, `σ² = n⁻¹ ∑ d(p, u_i)²`,
and `Z_{ℓ, v} = log_p(z_{ℓ, v})` satisfy (`Cslib.CAT0.HadamardClass.exists_score`):

* the `x_i` are centered and `∑_i |x_i|² = n`;
* `d(Z_{ℓ, 0}, Z_{ℓ, 1}) ≤ d(z_{ℓ, 0}, z_{ℓ, 1})`, and `|Z_{ℓ, v}| ≤ D` if the `z` have diameter
  at most `D`;
* the expected score is large: `∑_ℓ q_ℓ ∑_i ⟨x_i, Z_{ℓ, b_ℓ(i)}⟩ ≥ n σ ≥ n s / 2`.

The logarithm preserves distances to `p` and contracts pairwise distances. The variance
inequality of the barycenter `u_i` at `p` gives `∑_ℓ q_ℓ ⟨log u_i, log z_{ℓ, b_ℓ(i)}⟩ ≥ d(p, u_i)²`,
and the triangle inequality gives `σ ≥ s / 2`.

## Main results

* `Cslib.CAT0.HadamardClass.exists_score`: the expected score from separated row barycenters.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Theorem 7.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0

/-- A positive-weight barycenter of points in a closed ball lies in that ball. -/
private theorem IsBarycenter.dist_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : 0 < ∑ i, w i)
    {x : ι → X} {b : X} (hb : IsBarycenter w x b) (y : X) {D : ℝ}
    (hD : ∀ i, dist y (x i) ≤ D) : dist y b ≤ D := by
  have hy : IsBarycenter w (fun _ => y) y := fun z => by
    simp [← sum_mul]
  apply le_of_mul_le_mul_left _ hw1
  calc (∑ i, w i) * dist y b ≤ ∑ i, w i * dist y (x i) := hy.sum_mul_dist_le hw hb
    _ ≤ (∑ i, w i) * D := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hD i) (hw i)

namespace HadamardClass

variable (M : HadamardClass)

/-- **From barycenters to directions** [OpenAI2026HamiltonianPermanent, proof of Theorem 7.1]:
separated row barycenters give, in the tangent cone at their barycenter, centered rows with
`∑ |x_i|² = n`, suppliers with the same distance and radius bounds, and expected score at least
`n s / 2`. -/
theorem exists_score {Y : Type} [MetricSpace Y] (hY : M.Mem Y) {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (b : ι → Fin n → Bool) (q : ι → ℝ) (hq : ∀ ℓ, 0 ≤ q ℓ)
    (hq1 : ∑ ℓ, q ℓ = 1)
    (z : ι → Bool → Y) (u : Fin n → Y)
    (hu : ∀ i, IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i))
    {s : ℝ} (hs : 0 < s) (hsep : s ^ 2 ≤ (∑ i, ∑ i', dist (u i) (u i') ^ 2) / (n : ℝ) ^ 2)
    {D : ℝ} (hD : ∀ ℓ v ℓ' v', dist (z ℓ v) (z ℓ' v') ≤ D) :
    ∃ (C : Type) (_ : MetricSpace C) (K : EuclideanCone C) (x : Fin n → C)
      (Z : ι → Bool → C), M.Mem C ∧ K.Centered x ∧ ∑ i, dist K.tip (x i) ^ 2 = n ∧
      (∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ dist (z ℓ false) (z ℓ true)) ∧
      (∀ ℓ v, dist K.tip (Z ℓ v) ≤ D) ∧
      n * s / 2 ≤ ∑ ℓ, q ℓ * ∑ i, pairing K.tip (x i) (Z ℓ (b ℓ i)) := by
  have := M.cat0 Y hY
  have : Nonempty Y := ⟨u ⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, hp⟩ := exists_isBarycenter (fun _ : Fin n => (1 : ℝ)) (fun _ => zero_le_one) u
  set V := ∑ i, dist p (u i) ^ 2
  -- the spread `σ² = V / n` is at least `s² / 4`
  have hV : (n : ℝ) * s ^ 2 ≤ 4 * V := by
    have hpair : ∑ i, ∑ i', dist (u i) (u i') ^ 2 ≤ 4 * n * V := by
      calc ∑ i, ∑ i', dist (u i) (u i') ^ 2
          ≤ ∑ i, ∑ i', (2 * dist p (u i) ^ 2 + 2 * dist p (u i') ^ 2) := by
            refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
            have h0 := dist_triangle (u i) p (u i')
            rw [dist_comm (u i) p] at h0
            have h2 := pow_le_pow_left₀ dist_nonneg h0 2
            nlinarith [sq_nonneg (dist p (u i) - dist p (u i'))]
        _ = 4 * n * V := by
            simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul, V]
            ring
    rw [le_div_iff₀ (by positivity)] at hsep
    nlinarith
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => sq_nonneg _
  have hVpos : 0 < V := by
    have := mul_pos hn' (pow_pos hs 2)
    linarith
  set σ := Real.sqrt (V / n)
  have hσ2 : σ ^ 2 = V / n := Real.sq_sqrt (div_nonneg hV0 hn'.le)
  have hsσ : s / 2 ≤ σ := by
    rw [show s / 2 = Real.sqrt ((s / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hn']; nlinarith)
  have hσ : 0 < σ := by linarith
  obtain ⟨T, hC⟩ := M.exists_tangentCone hY p
  let K := T.cone
  let log := T.log
  have hinv : 0 ≤ 1 / σ := by positivity
  refine ⟨T.C, inferInstance, K, fun i => K.dilate (1 / σ) (log (u i)), fun ℓ v => log (z ℓ v),
    hC, fun w => ?_, ?_, fun ℓ => T.dist_log_le _ _, fun ℓ v => ?_, ?_⟩
  · -- centered
    have h := T.centered u hp w
    simp only [Function.comp_apply] at h
    simp only [K.pairing_dilate_right hinv, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hinv h
  · -- normalization
    simp only [K.dist_tip_dilate hinv, log, K, T.dist_tip_log, mul_pow, ← mul_sum]
    change (1 / σ) ^ 2 * V = n
    rw [div_pow, one_pow, hσ2]
    field_simp [hVpos.ne']
  · -- radius
    rw [show dist K.tip (log (z ℓ v)) = dist p (z ℓ v) from T.dist_tip_log _, dist_comm]
    refine IsBarycenter.dist_le (fun _ => zero_le_one)
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; exact hn')
      hp (z ℓ v)
      fun i => ?_
    exact IsBarycenter.dist_le hq (by rw [hq1]; exact one_pos) (hu i) (z ℓ v)
      fun ℓ' => hD ℓ v ℓ' _
  · -- the score
    have hrow (i : Fin n) : dist p (u i) ^ 2 ≤
        ∑ ℓ, q ℓ * pairing K.tip (log (u i)) (log (z ℓ (b ℓ i))) := by
      have hb := hu i p
      rw [hq1, one_mul] at hb
      have hterm (ℓ : ι) : (dist p (u i) ^ 2 + dist p (z ℓ (b ℓ i)) ^ 2 -
          dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2 ≤
          pairing K.tip (log (u i)) (log (z ℓ (b ℓ i))) :=
        T.pairing_le_pairing_log (u i) (z ℓ (b ℓ i))
      calc dist p (u i) ^ 2 ≤ ∑ ℓ, q ℓ * ((dist p (u i) ^ 2 + dist p (z ℓ (b ℓ i)) ^ 2 -
            dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2) := by
            have e : ∑ ℓ, q ℓ * ((dist p (u i) ^ 2 + dist p (z ℓ (b ℓ i)) ^ 2 -
                dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2) =
                (dist p (u i) ^ 2 * ∑ ℓ, q ℓ + ∑ ℓ, q ℓ * dist p (z ℓ (b ℓ i)) ^ 2 -
                  ∑ ℓ, q ℓ * dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2 := by
              have ht (ℓ : ι) : q ℓ * ((dist p (u i) ^ 2 + dist p (z ℓ (b ℓ i)) ^ 2 -
                  dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2) = (dist p (u i) ^ 2 * q ℓ +
                    q ℓ * dist p (z ℓ (b ℓ i)) ^ 2 - q ℓ * dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2 := by
                ring
              rw [sum_congr rfl fun ℓ _ => ht ℓ, ← sum_div, sum_sub_distrib, sum_add_distrib,
                ← mul_sum]
            rw [e, hq1]
            linarith
        _ ≤ _ := sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hterm ℓ) (hq ℓ)
    calc (n : ℝ) * s / 2 ≤ n * σ := by nlinarith
      _ = 1 / σ * V := by
          rw [show V = n * σ ^ 2 by rw [hσ2]; field_simp]
          field_simp
      _ ≤ 1 / σ * ∑ i, ∑ ℓ, q ℓ * pairing K.tip (log (u i)) (log (z ℓ (b ℓ i))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hrow i) hinv
      _ = ∑ ℓ, q ℓ * ∑ i, pairing K.tip (K.dilate (1 / σ) (log (u i))) (log (z ℓ (b ℓ i))) := by
          simp only [K.pairing_dilate_left hinv, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun ℓ _ => sum_congr rfl fun i _ => by ring

end HadamardClass

end Cslib.CAT0
