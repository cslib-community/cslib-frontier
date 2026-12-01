/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Geometry.CAT0.Cone
import CslibFrontier.Foundations.Geometry.CAT0.CheapCenter
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Common suppliers

The step "from the placement to a supplier for each list" in the proof of the pointwise certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF], from a placement `z` of the arrays and the labels
in a complete CAT(0) space `X` (`Cslib.Placement.exists_commonSuppliers`).

Work in the `ℓ²` power `Y = X^G` over the arrays `G = (Fin d)^J`. Each list label `f` gives the
point `p_f = (z(g, f))_g`; label changes put them in the ball about the reference point `p_*` of
radius `ρ = √(|G| c_rep)`. Shifting digit `r` by the site `i` is an isometry `T_{r,i}` of `Y`, and
digit moves put `p_f` in the cheap set of `i` (displacement at most `√(|G| c_chp)`) whenever
`i ∈ S_f`. The *coordinate exchange* inequality [OpenAI2026HamiltonianPermanent, Equation (7.1)],
a hypothesis here (`Cslib.Placement.CoordinateExchange`), turns the spread of the placement into
the spread of every point of the ball under the `T_{r,i}`. The center `o` of the cheap sets
(`Cslib.CAT0.exists_cheapCenter`) and the tangent cone at `o`
[OpenAI2026HamiltonianPermanent, Section 7.4], also a hypothesis (`Cslib.Placement.TangentCone`),
give centered points `U_i` with `∑ |U_i|² = d` and suppliers `Z_f` with `|Z_f|² ≤ 4 c_rep` and
`⟨U_i, Z_f⟩ ≥ β_i` whenever `i ∈ S_f`, where `∑ β_i ≥ d (κ / √J - √c_chp) / 2` if the spread of
the placement exceeds `|G| (κ + 2 √c_rep)` in `ℓ²` norm. The manuscript takes for the convex set
of `i` the closed convex hull of the `p_f` with `i ∈ S_f`; the cheap set contains it.

Distances in `Y` are not averaged over `G`, unlike the manuscript; the suppliers are dilated by
`|G|^{-1/2}` at the end.

The coordinate exchange and the tangent cones are hypotheses: their proofs for the spaces of the
manuscript are open, tracked by #8623.

## Main definitions

* `Cslib.Placement.CoordinateExchange`: the coordinate exchange inequality for digit arrays.
* `Cslib.Placement.TangentCone`: a tangent cone at a point, with its logarithm map.

## Main results

* `Cslib.Placement.exists_commonSuppliers`.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 8][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Equation (7.1) and
  Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Metric Cslib.CAT0

namespace Cslib.Placement

/-- **Coordinate exchange** [OpenAI2026HamiltonianPermanent, Equation (7.1)] for maps from the
arrays `(Fin d)^J` of `J` digits into `X`: for independent uniform arrays `g, g'`, the mean of
`|T(g) T(g')|²` is at most the sum over digits `r` of the mean of `|T(g) T(g^{(r)})|²`, where
`g^{(r)}` is `g` with digit `r` resampled. Taken as a hypothesis; its proof is open (#8623). -/
@[expose] def CoordinateExchange (X : Type) [MetricSpace X] (J d : ℕ) : Prop :=
  ∀ T : (Fin J → Fin d) → X,
    (∑ g, ∑ g', dist (T g) (T g') ^ 2) * d ≤
      (Fintype.card (Fin J → Fin d) : ℝ) *
        ∑ r, ∑ g, ∑ a, dist (T g) (T (Function.update g r a)) ^ 2

/-- A *tangent cone* at a point `o` [OpenAI2026HamiltonianPermanent, Section 7.4]: a Euclidean cone
and a logarithm map that sends distances to `o` to norms, does not increase distances, and sends
points with barycenter `o` to centered points. Taken as a hypothesis; its existence in the spaces of
the manuscript is open (#8623). -/
structure TangentCone (Y : Type) [MetricSpace Y] (o : Y) where
  /-- The cone. -/
  C : Type
  [metric : MetricSpace C]
  /-- The cone structure. -/
  cone : EuclideanCone C
  /-- The logarithm map. -/
  log : Y → C
  dist_tip_log : ∀ y, dist cone.tip (log y) = dist o y
  dist_log_le : ∀ y y', dist (log y) (log y') ≤ dist y y'
  centered : ∀ {n : ℕ} (v : Fin n → Y), IsBarycenter (fun _ => 1) v o → cone.Centered (log ∘ v)

attribute [instance] TangentCone.metric

/-! ### Two inequalities -/

/-- Minkowski for three nonnegative terms: if `a ≤ b + c + e`, then `‖a‖₂ ≤ ‖b‖₂ + ‖c‖₂ + ‖e‖₂`. -/
private theorem sqrt_sum_sq_le {ι : Type*} [Fintype ι] (a b c e : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i ≤ b i + c i + e i) :
    √(∑ i, a i ^ 2) ≤ √(∑ i, b i ^ 2) + √(∑ i, c i ^ 2) + √(∑ i, e i ^ 2) := by
  have hnorm (x : ι → ℝ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = √(∑ i, x i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h1 : √(∑ i, a i ^ 2) ≤ √(∑ i, (b i + c i + e i) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i) (h i) 2)
  have h2 : (WithLp.toLp 2 (fun i => b i + c i + e i) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 b + WithLp.toLp 2 c + WithLp.toLp 2 e := rfl
  calc √(∑ i, a i ^ 2) ≤ √(∑ i, (b i + c i + e i) ^ 2) := h1
    _ = ‖(WithLp.toLp 2 b + WithLp.toLp 2 c + WithLp.toLp 2 e : EuclideanSpace ℝ ι)‖ := by
        rw [← h2, hnorm]
    _ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι)‖ + ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ι)‖ +
          ‖(WithLp.toLp 2 e : EuclideanSpace ℝ ι)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = _ := by rw [hnorm, hnorm, hnorm]

/-! ### Common suppliers -/

variable {X : Type} [MetricSpace X] [CompleteCAT0Space X] {J d : ℕ} {D : Type}

/-- **Common suppliers.** From a placement `z` of the arrays with the labels `D` and the reference
label `none`, in which changing the label moves a point by at most `√c_rep` and shifting a digit by
an element of the list of the label moves it by at most `√c_chp`, with spread
`√(∑_{g,g'} |z(g, none) z(g', none)|²) ≥ |G| (κ + 2 √c_rep)` and `√c_chp < κ / √J`, the coordinate
exchange in `X` and tangent cones of `X^G`: some cone has centered points `U_i` with
`∑ |U_i|² = d`, and suppliers `Z_f` with `|Z_f|² ≤ 4 c_rep` and `⟨U_i, Z_f⟩ ≥ β_i` whenever
`i ∈ S_f`, where `∑ β_i ≥ d (κ / √J - √c_chp) / 2`. -/
theorem exists_commonSuppliers [NeZero d] [NeZero J] (S : D → Finset (Fin d))
    (hcover : ∀ i, ∃ f, i ∈ S f) (z : (Fin J → Fin d) × Option D → X) {crep cchp κ : ℝ}
    (hzrep : ∀ g f, dist (z (g, some f)) (z (g, none)) ^ 2 ≤ crep)
    (hzchp : ∀ f, ∀ i ∈ S f, ∀ (g : Fin J → Fin d) (r : Fin J),
      dist (z (g, some f)) (z (g + Pi.single r i, some f)) ^ 2 ≤ cchp)
    (hE2 : CoordinateExchange X J d)
    (tc : ∀ o : PiLp 2 (fun _ : Fin J → Fin d => X), TangentCone _ o)
    (hspread : (Fintype.card (Fin J → Fin d) : ℝ) * (κ + 2 * √crep) ≤
      √(∑ g, ∑ g', dist (z (g, none)) (z (g', none)) ^ 2))
    (hgap : √cchp < κ / √J) :
    ∃ o, ∃ (U : Fin d → (tc o).C) (Z : D → (tc o).C) (β : Fin d → ℝ),
      (tc o).cone.Centered U ∧ ∑ i, dist (tc o).cone.tip (U i) ^ 2 = d ∧
      (∀ f, dist (tc o).cone.tip (Z f) ^ 2 ≤ 4 * crep) ∧
      (∀ f i, i ∈ S f → β i ≤ pairing (tc o).cone.tip (U i) (Z f)) ∧
      d * (κ / √J - √cchp) / 2 ≤ ∑ i, β i := by
  classical
  set nG : ℝ := (Fintype.card (Fin J → Fin d) : ℝ) with hnG
  have hnG0 : 0 < nG := by rw [hnG]; exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hJ0 : (0 : ℝ) < J := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne J))
  have hcrep : 0 ≤ crep := by
    obtain ⟨f, -⟩ := hcover 0
    exact (sq_nonneg _).trans (hzrep 0 f)
  have hκ0 : 0 ≤ κ :=
    ((div_pos_iff_of_pos_right (Real.sqrt_pos.2 hJ0)).1
      ((Real.sqrt_nonneg cchp).trans_lt hgap)).le
  -- The points of the reports and the shifts.
  set pt : Option D → PiLp 2 (fun _ : (Fin J → Fin d) => X) :=
    fun o' => WithLp.toLp 2 fun g => z (g, o')
  set shift : Fin J → Fin d → PiLp 2 (fun _ : (Fin J → Fin d) => X) →
      PiLp 2 (fun _ : (Fin J → Fin d) => X) :=
    fun r i w => WithLp.toLp 2 fun g => w (g + Pi.single r i)
  have hshift_sq (r : Fin J) (i : Fin d) (w w' : PiLp 2 (fun _ : (Fin J → Fin d) => X)) :
      dist (shift r i w) (shift r i w') ^ 2 = dist w w' ^ 2 := by
    rw [PiLp.dist_sq_eq_sum, PiLp.dist_sq_eq_sum]
    simp only [shift]
    exact Equiv.sum_comp (Equiv.addRight (Pi.single r i : (Fin J → Fin d))) fun g =>
        dist (w g) (w' g) ^ 2
  have hT : ∀ r i, Isometry (shift r i) := fun r i => Isometry.of_dist_eq fun w w' =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (hshift_sq r i w w')
  set ρ := √(nG * crep) with hρ
  set s := √(nG * cchp) with hs
  -- Report moves put the report points in the ball.
  have hrep (f : D) : dist (pt (some f)) (pt none) ≤ ρ := by
    rw [hρ, ← Real.sqrt_sq dist_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.dist_sq_eq_sum]
    simp only [pt]
    calc ∑ g : (Fin J → Fin d), dist (z (g, some f)) (z (g, none)) ^ 2
        ≤ ∑ _g : (Fin J → Fin d), crep := Finset.sum_le_sum fun g _ => hzrep g f
      _ = nG * crep := by simp [hnG]
  -- Cheap moves put the report points in the cheap sets of their sites.
  have hcheap (f : D) (i : Fin d) (hi : i ∈ S f) (r : Fin J) :
      dist (pt (some f)) (shift r i (pt (some f))) ≤ s := by
    rw [hs, ← Real.sqrt_sq dist_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.dist_sq_eq_sum]
    simp only [pt, shift]
    calc ∑ g : (Fin J → Fin d), dist (z (g, some f)) (z (g + Pi.single r i, some f)) ^ 2
        ≤ ∑ _g : (Fin J → Fin d), cchp := Finset.sum_le_sum fun g _ => hzchp f i hi g r
      _ = nG * cchp := by simp [hnG]
  have hne (i : Fin d) : (cheapSet (pt none) ρ s shift i).Nonempty := by
    obtain ⟨f, hf⟩ := hcover i
    exact ⟨pt (some f), mem_cheapSet.2 ⟨hrep f, hcheap f i hf⟩⟩
  -- The spread of every point of the ball.
  set A : PiLp 2 (fun _ : (Fin J → Fin d) => X) → ℝ := fun w => ∑ g, ∑ g',
      dist (w g) (w g') ^ 2 with hA
  have hAw (w : PiLp 2 (fun _ : (Fin J → Fin d) => X)) (hw : w ∈ closedBall (pt none) ρ) :
      nG * κ ≤ √(A w) := by
    have hmink := sqrt_sum_sq_le (ι := (Fin J → Fin d) × (Fin J → Fin d))
      (fun q => dist (pt none q.1) (pt none q.2)) (fun q => dist (pt none q.1) (w q.1))
      (fun q => dist (w q.1) (w q.2)) (fun q => dist (w q.2) (pt none q.2))
      (fun _ => dist_nonneg) (fun q => dist_triangle4 _ _ _ _)
    have hpair (F : (Fin J → Fin d) → ℝ) : √(∑ q : (Fin J → Fin d) × (Fin J → Fin d),
        F q.1 ^ 2) = √nG * √(∑ g, F g ^ 2) := by
      rw [Fintype.sum_prod_type, ← Real.sqrt_mul hnG0.le]
      congr 1
      simp [Finset.sum_const, hnG, Finset.mul_sum]
    have hpair' (F : (Fin J → Fin d) → ℝ) : √(∑ q : (Fin J → Fin d) × (Fin J → Fin d),
        F q.2 ^ 2) = √nG * √(∑ g, F g ^ 2) := by
      rw [← hpair, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    have hd1 : √(∑ g, dist (pt none g) (w g) ^ 2) ≤ ρ := by
      rw [← PiLp.dist_sq_eq_sum, Real.sqrt_sq dist_nonneg, dist_comm]
      exact hw
    have hd2 : √(∑ g, dist (w g) (pt none g) ^ 2) ≤ ρ := by
      rw [← PiLp.dist_sq_eq_sum, Real.sqrt_sq dist_nonneg]
      exact hw
    have hA' : √(∑ q : (Fin J → Fin d) × (Fin J → Fin d), dist (w q.1) (w q.2) ^ 2) = √(A w) := by
      rw [hA, Fintype.sum_prod_type]
    have hp : √(∑ q : (Fin J → Fin d) × (Fin J → Fin d), dist (pt none q.1) (pt none q.2) ^ 2) =
        √(∑ g, ∑ g', dist (z (g, none)) (z (g', none)) ^ 2) := by
      rw [Fintype.sum_prod_type]
    rw [hpair (fun g => dist (pt none g) (w g)), hpair' (fun g => dist (w g) (pt none g)),
      hA'] at hmink
    have hρ' : √nG * ρ = nG * √crep := by
      rw [hρ, Real.sqrt_mul hnG0.le, ← mul_assoc, Real.mul_self_sqrt hnG0.le]
    rw [hp] at hmink
    have h1 := mul_le_mul_of_nonneg_left hd1 (Real.sqrt_nonneg nG)
    have h2 := mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg nG)
    linarith
  have hspread' : ∀ w ∈ closedBall (pt none) ρ,
      (κ * √(nG / J)) ^ 2 * (Fintype.card (Fin J) * Fintype.card (Fin d)) ≤
        ∑ r, ∑ i, dist w (shift r i w) ^ 2 := by
    intro w hw
    have hE := hE2 fun g => w g
    -- Resampling digit `r` is shifting it by a uniform site.
    have hupd (g : (Fin J → Fin d)) (r : Fin J) (i : Fin d) : Function.update g r (g r + i) =
        g + Pi.single r i := by
      rw [Pi.update_eq_sub_add_single, Pi.single_add]; abel
    have hres (r : Fin J) (g : (Fin J → Fin d)) : ∑ a, dist (w g) (w (Function.update g r a)) ^ 2 =
        ∑ i, dist (w g) (w (g + Pi.single r i)) ^ 2 := by
      rw [← Equiv.sum_comp (Equiv.addLeft (g r)) fun a =>
          dist (w g) (w (Function.update g r a)) ^ 2]
      simp only [Equiv.coe_addLeft, hupd]
    have hsum : ∑ r, ∑ i, dist w (shift r i w) ^ 2 =
        ∑ r, ∑ g, ∑ a, dist (w g) (w (Function.update g r a)) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hres, PiLp.dist_sq_eq_sum, shift]
      exact Finset.sum_comm
    have hAk : (nG * κ) ^ 2 ≤ A w := by
      have := hAw w hw
      have h0 : 0 ≤ nG * κ := mul_nonneg hnG0.le hκ0
      calc (nG * κ) ^ 2 ≤ √(A w) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = A w := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            sq_nonneg _)
    rw [hsum]
    simp only [Fintype.card_fin]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnG0.le hJ0.le)]
    have hE' : A w * d ≤ nG * ∑ r, ∑ g, ∑ a, dist (w g) (w (Function.update g r a)) ^ 2 := hE
    have key : κ ^ 2 * nG * d ≤ ∑ r, ∑ g, ∑ a, dist (w g) (w (Function.update g r a)) ^ 2 := by
      have : (nG * κ) ^ 2 * d ≤ nG * ∑ r, ∑ g, ∑ a, dist (w g) (w (Function.update g r a)) ^ 2 :=
        (mul_le_mul_of_nonneg_right hAk hd0.le).trans hE'
      have e : (nG * κ) ^ 2 * d = nG * (κ ^ 2 * nG * d) := by ring
      rw [e] at this
      exact le_of_mul_le_mul_left this hnG0
    calc κ ^ 2 * (nG / J) * (J * d) = κ ^ 2 * nG * d := by field_simp
      _ ≤ _ := key
  -- The center.
  have : Nonempty (Fin J) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  obtain ⟨o, hoB, v, hvK, hbary, hproj, hσ⟩ := exists_cheapCenter (pt none) ρ s (κ * √(nG / J))
    shift hT hne hspread'
  simp only [Fintype.card_fin] at hσ
  set σ := √((∑ i, dist o (v i) ^ 2) / d) with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hks : κ * √(nG / J) - s = √nG * (κ / √J - √cchp) := by
    rw [hs, Real.sqrt_mul hnG0.le, Real.sqrt_div hnG0.le]
    field_simp
  have hσpos : 0 < σ := by
    have : 0 < κ * √(nG / J) - s := by
      rw [hks]; exact mul_pos (Real.sqrt_pos.2 hnG0) (by linarith)
    linarith
  have hσsq : σ ^ 2 = (∑ i, dist o (v i) ^ 2) / d :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd0.le)
  -- The tangent cone at the center.
  have hσinv : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ0
  have hGinv : 0 ≤ (√nG)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine ⟨o, fun i => (tc o).cone.dilate σ⁻¹ ((tc o).log (v i)),
      fun f => (tc o).cone.dilate (√nG)⁻¹ ((tc o).log (pt (some f))),
    fun i => dist o (v i) ^ 2 / (σ * √nG), ?_, ?_, ?_, ?_, ?_⟩
  · -- Centered.
    intro y
    have hc := (tc o).centered v hbary y
    simp only [(tc o).cone.pairing_dilate_right hσinv, ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hσinv hc
  · -- Unit mean square.
    have hsumpos : 0 < ∑ i, dist o (v i) ^ 2 := by
      have : 0 < σ ^ 2 := by positivity
      rw [hσsq] at this
      exact (div_pos_iff_of_pos_right hd0).1 this
    simp only [(tc o).cone.dist_tip_dilate hσinv, mul_pow, (tc o).dist_tip_log, ← Finset.mul_sum,
        inv_pow]
    rw [hσsq]
    field_simp
  · -- Bounded suppliers.
    intro f
    rw [(tc o).cone.dist_tip_dilate hGinv, (tc o).dist_tip_log, mul_pow, inv_pow,
        Real.sq_sqrt hnG0.le]
    have h1 : dist o (pt (some f)) ≤ 2 * ρ := by
      have := dist_triangle o (pt none) (pt (some f))
      rw [mem_closedBall] at hoB
      linarith [hrep f, dist_comm (pt none) (pt (some f))]
    have h2 : dist o (pt (some f)) ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    rw [mul_pow, hρ, Real.sq_sqrt (mul_nonneg hnG0.le hcrep)] at h2
    rw [inv_mul_le_iff₀ hnG0]
    linarith
  · -- Every incidence.
    intro f i hi
    rw [(tc o).cone.pairing_dilate_left hσinv, (tc o).cone.pairing_dilate_right hGinv]
    have hpK : pt (some f) ∈ cheapSet (pt none) ρ s shift i :=
      mem_cheapSet.2 ⟨hrep f, hcheap f i hi⟩
    have hpr := hproj i _ hpK
    have hpair : dist o (v i) ^ 2 ≤
        pairing (tc o).cone.tip ((tc o).log (v i)) ((tc o).log (pt (some f))) := by
      have hl := (tc o).dist_log_le (v i) (pt (some f))
      have hl2 : dist ((tc o).log (v i)) ((tc o).log (pt (some f))) ^ 2 ≤
          dist (v i) (pt (some f)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hl 2
      rw [pairing, (tc o).dist_tip_log, (tc o).dist_tip_log]
      linarith
    calc dist o (v i) ^ 2 / (σ * √nG) = σ⁻¹ * ((√nG)⁻¹ * dist o (v i) ^ 2) := by
          field_simp
      _ ≤ σ⁻¹ * ((√nG)⁻¹ *
          pairing (tc o).cone.tip ((tc o).log (v i)) ((tc o).log (pt (some f)))) := by
          gcongr
  · -- The sum of the `β_i`.
    have hsum : ∑ i, dist o (v i) ^ 2 / (σ * √nG) = d * σ / √nG := by
      rw [← Finset.sum_div, show ∑ i, dist o (v i) ^ 2 = d * σ ^ 2 by
        rw [hσsq]; field_simp]
      have : 0 < √nG := Real.sqrt_pos.2 hnG0
      field_simp
    rw [hsum, div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.2 hnG0)]
    have h2 : √nG * (κ / √J - √cchp) ≤ 2 * σ := by rw [← hks]; exact hσ
    nlinarith

end Cslib.Placement
