/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Tables
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import CslibFrontier.Probability.Minimax
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# The binary lamp certificate from barycentric separation

This is the conditional step of [OpenAI2026HamiltonianPermanent, Theorem 7.1], using the
conclusion of Lemma 7.2 as a hypothesis. Barycentric separation for classes without ports
remains open in [#8623](https://github.com/cslib-community/cslib-frontier/issues/8623).

A layout `b : Fin n → Bool` is *balanced* when each bit occurs on at least `n / 4` rows
(`Cslib.CAT0.IsBalanced`).
Write `m = log₂ n`. For a finite nonempty family of `L` balanced layouts,
`Cslib.CAT0.BarycentricSeparation` assumes that each probability vector on the layouts admits
suppliers in a class member. Each pair has distance at most one, the family has diameter
at most `C √(m + log₂ L)`, and the row barycenters have root-mean-square separation at least
`c / √m`.

`Cslib.CAT0.ProductClass.exists_lampCertificate_of_barycentricSeparation` gives a Euclidean
cone in the class with unit centered rows and two suppliers per layout at distance at most
one. Each supplier has norm at most `C √(2m + log₂ L)`, and each layout scores at least
`c n / (4 √m)`. These are explicit bounds in terms of the separation constants. The
manuscript states the corresponding orders of growth with absolute constants.

For each probability vector, the tangent-cone score (`Cslib.CAT0.HadamardClass.exists_score`)
gives a configuration with expected score at least `n s / 2`, where `s = c / √m`. A finite
subcover of the simplex and finite minimax give a mixture with score at least `n s / 4` on
every layout. The product of cones realizes the mixture by dilating each factor by the square
root of its weight. Applying this to all cyclic translates of the layouts gives unit rows,
while preserving centering and each score. The translates add `log₂ n` to the logarithmic
term in the radius.

Both bits of a balanced layout occur on at least a quarter of the alphabet, as in
[OpenAI2026HamiltonianPermanent, Section 7]. The condition is independent of the ambient
geometry and is preserved by cyclic translations of the alphabet.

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

## Main definitions

* `Cslib.CAT0.ProductClass`: a Hadamard class closed under finite `ℓ²` products.
* `Cslib.CAT0.BarycentricSeparation`: the separation hypothesis with explicit constants.
* `Cslib.CAT0.IsBalanced`: the quarter-size condition on both fibers.

## Main results

* `Cslib.CAT0.ProductClass.exists_lampCertificate_of_barycentricSeparation`.
* `Cslib.CAT0.IsBalanced.translate`: balance is preserved by a cyclic shift.
* `Cslib.CAT0.HadamardClass.exists_score`: the expected score from separated row barycenters.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Theorem 7.1 and
  Lemma 7.2][OpenAI2026HamiltonianPermanent]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Theorem 7.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

section

open Finset

namespace Cslib.CAT0

/-- A layout of `n` rows is *balanced* if it takes each value on at least `n / 4` rows. -/
@[expose] def IsBalanced {n : ℕ} (b : Fin n → Bool) : Prop :=
  ∀ v, (n : ℝ) / 4 ≤ #{i | b i = v}

/-- A cyclic translate of a balanced layout is balanced. -/
theorem IsBalanced.translate {n : ℕ} [NeZero n] {b : Fin n → Bool} (hb : IsBalanced b)
    (t : Fin n) : IsBalanced fun i => b (i + t) := by
  intro v
  have h : #{i | b (i + t) = v} = #{i | b i = v} :=
    Finset.card_equiv (Equiv.addRight t) fun i => by simp
  rw [h]
  exact hb v

end Cslib.CAT0

end

/-! ### From barycenters to directions -/

section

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
              sum_ring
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
          sum_ring [K.pairing_dilate_left hinv]

end HadamardClass

end Cslib.CAT0

end

/-! ### The binary lamp certificate from barycentric separation -/

section

open Finset Real

namespace Cslib.CAT0

/-! ### The class and the hypothesis -/

/-- A class of Hadamard spaces (`Cslib.CAT0.HadamardClass`) that is also closed under finite `ℓ²`
products, as in [OpenAI2026HamiltonianPermanent, Section 7]. -/
structure ProductClass extends HadamardClass where
  /-- Closure under finite `ℓ²` products, with the factors allowed to differ. -/
  pi : ∀ (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, MetricSpace (Y k)], (∀ k, Mem (Y k)) →
    Mem (PiLp 2 Y)

/-- **Barycentric separation** [OpenAI2026HamiltonianPermanent, Lemma 7.2], as a proposition
about a class with constants `c` and `C`: for `n ≥ 2` rows, `m = log₂ n`, finitely many balanced
layouts `b_ℓ` and any distribution `q` on them, a member has points `z_{ℓ,0}, z_{ℓ,1}` with
`d(z_{ℓ,0}, z_{ℓ,1}) ≤ 1` and all distances at most `C √(m + log₂ L)`, whose row barycenters
`u_i = bar_q z_{ℓ, b_ℓ(i)}` satisfy `(𝔼_{i,i'} d(u_i, u_{i'})²)^{1/2} ≥ c / √m`. -/
@[expose] def BarycentricSeparation (M : HadamardClass) (c C : ℝ) : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [Nonempty ι], 2 ≤ n → ∀ b : ι → Fin n → Bool,
    (∀ ℓ, IsBalanced (b ℓ)) → ∀ q : ι → ℝ, (∀ ℓ, 0 ≤ q ℓ) → ∑ ℓ, q ℓ = 1 →
    ∃ (Y : Type) (_ : MetricSpace Y) (z : ι → Bool → Y) (u : Fin n → Y), M.Mem Y ∧
      (∀ ℓ, dist (z ℓ false) (z ℓ true) ≤ 1) ∧
      (∀ ℓ v ℓ' v', dist (z ℓ v) (z ℓ' v') ≤ C * √(logb 2 n + logb 2 (Fintype.card ι))) ∧
      (∀ i, IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) ∧
      (c / √(logb 2 n)) ^ 2 ≤ (∑ i, ∑ i', dist (u i) (u i') ^ 2) / (n : ℝ) ^ 2

/-! ### Configurations -/

/-- A *configuration* for `n` rows and the layouts `ι` in a member of a class: a cone with centered
rows of total squared norm `n`, and two suppliers per layout at distance at most one, of norm at
most `D`. -/
private structure LampConfig (M : HadamardClass) (n : ℕ) (ι : Type*) (D : ℝ) where
  /-- The space. -/
  Y : Type
  [inst : MetricSpace Y]
  /-- The cone structure. -/
  K : EuclideanCone Y
  /-- The rows. -/
  x : Fin n → Y
  /-- The two suppliers of each layout. -/
  Z : ι → Bool → Y
  /-- The underlying space is in the class. -/
  mem : M.Mem Y
  /-- The rows are centered at the tip. -/
  centered : K.Centered x
  /-- The total squared norm of the rows. -/
  norm_sq : ∑ i, dist K.tip (x i) ^ 2 = n
  /-- The two suppliers on each layout are at distance at most one. -/
  close : ∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ 1
  /-- The norm bound on every supplier. -/
  radius : ∀ ℓ v, dist K.tip (Z ℓ v) ≤ D

attribute [instance] LampConfig.inst

namespace LampConfig

variable {M : HadamardClass} {n : ℕ} {ι : Type*} {D : ℝ}

/-- The score of a configuration at a layout: `∑_i ⟨x_i, Z_{ℓ, b_ℓ(i)}⟩`. -/
private noncomputable def score (c : LampConfig M n ι D) (b : ι → Fin n → Bool) (ℓ : ι) : ℝ :=
  ∑ i, pairing c.K.tip (c.x i) (c.Z ℓ (b ℓ i))

end LampConfig

/-! ### Mixing finitely many configurations -/

/-- **A finite mixture.** If against every distribution on the layouts some configuration has
expected score at least `v`, then for every `v' < v` finitely many configurations, with weights,
have mean score at least `v'` on every layout. The open sets of distributions on which a
configuration scores above `v'` cover the compact simplex; a finite subcover and the minimax
theorem for finite games give the weights. -/
private theorem exists_mix_of_forall {ι : Type*} [Fintype ι] [Nonempty ι] {S : Type*}
    (s : S → ι → ℝ) {v v' : ℝ} (hvv : v' < v)
    (h : ∀ q : Convexity.StdSimplex ℝ ι, ∃ σ, v ≤ ∑ ℓ, q.weights ℓ * s σ ℓ) :
    ∃ (K : ℕ) (σ : Fin K → S) (w : Fin K → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ ℓ, v' ≤ ∑ k, w k * s (σ k) ℓ := by
  classical
  set U : S → Set (Convexity.StdSimplex ℝ ι) := fun σ => {q | v' < ∑ ℓ, q.weights ℓ * s σ ℓ}
  have hw : Continuous fun q : Convexity.StdSimplex ℝ ι => fun ℓ => q.weights ℓ :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  have hopen (σ : S) : IsOpen (U σ) :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun ℓ _ =>
      ((continuous_apply ℓ).comp hw).mul continuous_const)
  have hcover : Set.univ ⊆ ⋃ σ, U σ := fun q _ => by
    obtain ⟨σ, hσ⟩ := h q
    exact Set.mem_iUnion.2 ⟨σ, lt_of_lt_of_le hvv hσ⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hmem (q : Convexity.StdSimplex ℝ ι) : ∃ σ ∈ t, v' < ∑ ℓ, q.weights ℓ * s σ ℓ := by
    obtain ⟨σ, hσ, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ q))
    exact ⟨σ, hσ, hq⟩
  have hne : Nonempty t := by
    obtain ⟨ℓ₀⟩ := ‹Nonempty ι›
    obtain ⟨σ, hσ, -⟩ := hmem (.single ℓ₀)
    exact ⟨⟨σ, hσ⟩⟩
  obtain ⟨p, hp⟩ := Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le
    (K := ℝ) (I := t) (J := ι) (fun σ ℓ => -s σ ℓ) (c := -v') fun q => by
      obtain ⟨σ, hσ, hq⟩ := hmem q
      refine ⟨⟨σ, hσ⟩, ?_⟩
      simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff]
      exact hq.le
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, fun k => (e.symm k).val, fun k => p.weights (e.symm k),
    fun k => p.weights_nonneg _, ?_, fun ℓ => ?_⟩
  · rw [e.symm.sum_comp fun i => p.weights i]
    have := p.total
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  · have := hp ℓ
    simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at this
    rw [e.symm.sum_comp fun i => p.weights i * s i.val ℓ]
    exact this

namespace LampConfig

variable {M : ProductClass} {n : ℕ} {ι : Type*} {D : ℝ}

private theorem mix_centered {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (y : PiLp 2 fun k => (c k).Y) :
    ∑ i, pairing (EuclideanCone.piFamily fun k => (c k).K).tip y
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i)) ≤ 0 := by
  simp only [EuclideanCone.pairing_piFamily_tip]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun k _ => ?_
  change ∑ i, pairing (c k).K.tip (y k) ((c k).K.dilate (√(w k)) ((c k).x i)) ≤ 0
  simp only [(c k).K.pairing_dilate_right (sqrt_nonneg _), ← Finset.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) ((c k).centered (y k))

private theorem mix_norm_sq {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ i, dist (EuclideanCone.piFamily fun k => (c k).K).tip
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i)) ^ 2 = n := by
  simp only [EuclideanCone.dist_piFamily_tip_sq]
  change ∑ i, ∑ k, dist (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).x i)) ^ 2 = n
  have hk (i : Fin n) (k : κ) : dist (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).x i)) ^ 2 =
      w k * dist (c k).K.tip ((c k).x i) ^ 2 := by
    rw [(c k).K.dist_tip_dilate (sqrt_nonneg _), mul_pow, sq_sqrt (hw k)]
  simp only [hk]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (c _).norm_sq, ← Finset.sum_mul, hw1, one_mul]

private theorem mix_close {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ℓ : ι) :
    dist (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ false))
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ true)) ≤ 1 := by
  refine (pow_le_pow_iff_left₀ dist_nonneg zero_le_one two_ne_zero).1 ?_
  rw [PiLp.dist_sq_eq_sum, one_pow]
  change ∑ k, dist ((c k).K.dilate (√(w k)) ((c k).Z ℓ false))
    ((c k).K.dilate (√(w k)) ((c k).Z ℓ true)) ^ 2 ≤ 1
  calc ∑ k, dist ((c k).K.dilate (√(w k)) ((c k).Z ℓ false))
        ((c k).K.dilate (√(w k)) ((c k).Z ℓ true)) ^ 2
      = ∑ k, w k * dist ((c k).Z ℓ false) ((c k).Z ℓ true) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(c k).K.dist_dilate_dilate (sqrt_nonneg _), mul_pow, sq_sqrt (hw k)]
    _ ≤ ∑ k, w k * 1 := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (pow_le_one₀ dist_nonneg ((c k).close ℓ)) (hw k)
    _ = 1 := by simp [hw1]

private theorem mix_radius {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hD : 0 ≤ D) (ℓ : ι) (v : Bool) :
    dist (EuclideanCone.piFamily fun k => (c k).K).tip
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ v)) ≤ D := by
  refine (pow_le_pow_iff_left₀ dist_nonneg hD two_ne_zero).1 ?_
  rw [EuclideanCone.dist_piFamily_tip_sq]
  change ∑ k, dist (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).Z ℓ v)) ^ 2 ≤ D ^ 2
  calc ∑ k, dist (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).Z ℓ v)) ^ 2
      = ∑ k, w k * dist (c k).K.tip ((c k).Z ℓ v) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(c k).K.dist_tip_dilate (sqrt_nonneg _), mul_pow, sq_sqrt (hw k)]
    _ ≤ ∑ k, w k * D ^ 2 := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg ((c k).radius ℓ v) 2) (hw k)
    _ = D ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **The weighted product** of finitely many configurations: the `ℓ²` product of their cones,
with the points of the factor `k` dilated by `√w_k`. -/
private noncomputable def mix {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hD : 0 ≤ D) :
    LampConfig M.toHadamardClass n ι D where
  Y := PiLp 2 fun k => (c k).Y
  K := EuclideanCone.piFamily fun k => (c k).K
  x i := WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i)
  Z ℓ v := WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ v)
  mem := M.pi κ _ fun k => (c k).mem
  centered := mix_centered c w
  norm_sq := mix_norm_sq c w hw hw1
  close := mix_close c w hw hw1
  radius := mix_radius c w hw hw1 hD

/-- The scores of the weighted product are the weighted means of the scores. -/
private theorem score_mix {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hD : 0 ≤ D) (b : ι → Fin n → Bool)
    (ℓ : ι) : (mix c w hw hw1 hD).score b ℓ = ∑ k, w k * (c k).score b ℓ := by
  simp only [score]
  change ∑ i, pairing (EuclideanCone.piFamily fun k => (c k).K).tip
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i))
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ (b ℓ i))) = _
  simp only [EuclideanCone.pairing_piFamily_tip]
  change ∑ i, ∑ k, pairing (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).x i))
      ((c k).K.dilate (√(w k)) ((c k).Z ℓ (b ℓ i))) = _
  sum_ring [fun k => (c k).K.pairing_dilate_left (sqrt_nonneg (w k)),
    fun k => (c k).K.pairing_dilate_right (sqrt_nonneg (w k)), ← mul_assoc,
    fun k => mul_self_sqrt (hw k)]

/-- **Symmetrization over the cyclic translates.** A configuration for the translates
`(ℓ, t) ↦ (i ↦ b_ℓ(i + t))` scoring at least `v` on each of them gives, in the product of `n`
copies, unit centered rows `x_i = n^{-1/2} (X_{i+t})_t` and suppliers
`Z_{ℓ,v} = n^{-1/2} (Z_{(ℓ,-t),v})_t` with the same bounds, scoring at least `v` on every layout. -/
private theorem symmetrize [NeZero n] (c : LampConfig M.toHadamardClass n (ι × Fin n) D)
    (hD : 0 ≤ D) (b : ι → Fin n → Bool) {v : ℝ}
    (hv : ∀ ℓ t, v ≤ c.score (fun p i => b p.1 (i + p.2)) (ℓ, t)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (K : EuclideanCone Y) (x : Fin n → Y) (Z : ι → Bool → Y),
      M.Mem Y ∧ (∀ i, dist K.tip (x i) = 1) ∧ K.Centered x ∧
      (∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ 1) ∧ (∀ ℓ u, dist K.tip (Z ℓ u) ≤ D) ∧
      ∀ ℓ, v ≤ ∑ i, pairing K.tip (x i) (Z ℓ (b ℓ i)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨PiLp 2 fun _ : Fin n => c.Y, inferInstance, c.K.pi (Fin n),
    fun i => c.K.symmetrize fun t => c.x (i + t), fun ℓ u => c.K.symmetrize fun t => c.Z (ℓ, -t) u,
    M.pi (Fin n) _ fun _ => c.mem, fun i => c.K.symmetrize_unit c.x c.norm_sq i,
    c.K.centered_symmetrize c.x c.centered, fun ℓ => ?_, fun ℓ u => ?_, fun ℓ => ?_⟩
  · -- the suppliers stay close
    have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt hn.le
    have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn
    change dist ((c.K.pi (Fin n)).dilate (√(n : ℝ))⁻¹ (WithLp.toLp 2 fun t => c.Z (ℓ, -t) false))
      ((c.K.pi (Fin n)).dilate (√(n : ℝ))⁻¹ (WithLp.toLp 2 fun t => c.Z (ℓ, -t) true)) ≤ 1
    rw [(c.K.pi (Fin n)).dist_dilate_dilate (inv_nonneg.2 hs.le)]
    have hd : dist (WithLp.toLp 2 fun t => c.Z (ℓ, -t) false)
        (WithLp.toLp 2 fun t => c.Z (ℓ, -t) true) ≤ √(n : ℝ) := by
      refine (pow_le_pow_iff_left₀ dist_nonneg hs.le two_ne_zero).1 ?_
      rw [PiLp.dist_sq_eq_sum, hsq]
      calc ∑ t, dist (c.Z (ℓ, -t) false) (c.Z (ℓ, -t) true) ^ 2 ≤ ∑ _t : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => pow_le_one₀ dist_nonneg (c.close _)
        _ = n := by simp
    calc (√(n : ℝ))⁻¹ * dist (WithLp.toLp 2 fun t => c.Z (ℓ, -t) false)
          (WithLp.toLp 2 fun t => c.Z (ℓ, -t) true) ≤ (√(n : ℝ))⁻¹ * √(n : ℝ) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hs.le)
      _ = 1 := inv_mul_cancel₀ hs.ne'
  · -- the radius
    refine (pow_le_pow_iff_left₀ dist_nonneg hD two_ne_zero).1 ?_
    exact c.K.symmetrize_norm_sq_le _ fun t => pow_le_pow_left₀ dist_nonneg (c.radius _ u) 2
  · -- every layout scores
    simp only [c.K.pairing_symmetrize, ← Finset.sum_div]
    rw [le_div_iff₀ hn, Finset.sum_comm]
    have ht (t : Fin n) : ∑ i, pairing c.K.tip (c.x (i + t)) (c.Z (ℓ, -t) (b ℓ i)) =
        c.score (fun p i => b p.1 (i + p.2)) (ℓ, -t) := by
      rw [score]
      have e := Equiv.sum_comp (Equiv.addRight t)
        fun k => pairing c.K.tip (c.x k) (c.Z (ℓ, -t) (b ℓ (k + -t)))
      simp only [Equiv.coe_addRight, add_neg_cancel_right] at e
      exact e
    simp only [ht]
    calc v * n = ∑ _t : Fin n, v := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t _ => hv ℓ (-t)

end LampConfig

/-! ### Theorem 7.1 -/

/-- The conditional certificate step of [OpenAI2026HamiltonianPermanent, Theorem 7.1],
assuming barycentric separation with constants `c` and `C` as in Lemma 7.2.
For `n ≥ 2` rows, `m = log₂ n`, and every finite nonempty list of balanced
layouts `b_ℓ`, some Euclidean cone in the class has unit centered rows `x_i` and suppliers
`Z_{ℓ,0}, Z_{ℓ,1}` with `d(Z_{ℓ,0}, Z_{ℓ,1}) ≤ 1`, `|Z_{ℓ,v}| ≤ C √(2 m + log₂ L)` and
`∑_i ⟨x_i, Z_{ℓ, b_ℓ(i)}⟩ ≥ c n / (4 √m)` for every layout. -/
theorem ProductClass.exists_lampCertificate_of_barycentricSeparation (M : ProductClass)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (h : BarycentricSeparation M.toHadamardClass c C)
    {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → Fin n → Bool) (hb : ∀ ℓ, IsBalanced (b ℓ)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (K : EuclideanCone Y) (x : Fin n → Y) (Z : ι → Bool → Y),
      M.Mem Y ∧ (∀ i, dist K.tip (x i) = 1) ∧ K.Centered x ∧
      (∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ 1) ∧
      (∀ ℓ v, dist K.tip (Z ℓ v) ≤ C * √(2 * logb 2 n + logb 2 (Fintype.card ι))) ∧
      ∀ ℓ, c * n / (4 * √(logb 2 n)) ≤ ∑ i, pairing K.tip (x i) (Z ℓ (b ℓ i)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin (Fintype.card ι)) := ⟨e (Classical.arbitrary ι)⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set m := logb 2 (n : ℝ) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, Real.le_logb_iff_rpow_le one_lt_two hn0]
    norm_num
    exact_mod_cast hn
  have hm0 : 0 < √m := sqrt_pos.2 (by linarith)
  -- the translates (reindexed onto `Fin (Fintype.card ι) : Type`)
  let b₀ : Fin (Fintype.card ι) → Fin n → Bool := b ∘ e.symm
  set b' : Fin (Fintype.card ι) × Fin n → Fin n → Bool := fun p i => b₀ p.1 (i + p.2) with hb'def
  have hb' : ∀ p, IsBalanced (b' p) := fun p => (hb (e.symm p.1)).translate p.2
  set D := C * √(2 * m + logb 2 (Fintype.card ι)) with hD
  have hcard : logb 2 (n : ℝ) + logb 2 (Fintype.card (Fin (Fintype.card ι) × Fin n)) =
      2 * m + logb 2 (Fintype.card ι) := by
    have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.logb_mul hι.ne' hn0.ne', ← hm]
    ring
  have hD0 : 0 ≤ D := mul_nonneg hC (sqrt_nonneg _)
  set s := c / √m with hs
  have hs0 : 0 < s := div_pos hc hm0
  -- a configuration for every distribution
  have hcfg (q : Convexity.StdSimplex ℝ (Fin (Fintype.card ι) × Fin n)) :
      ∃ σ : LampConfig M.toHadamardClass n (Fin (Fintype.card ι) × Fin n) D,
        n * s / 2 ≤ ∑ p, q.weights p * σ.score b' p := by
    have hq1 : ∑ p, q.weights p = 1 := by
      have := q.total
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    obtain ⟨Y, _, z, u, hY, hz1, hzD, hu, hsep⟩ :=
      h n (Fin (Fintype.card ι) × Fin n) hn b' hb' (fun p => q.weights p)
        (fun p => q.weights_nonneg p) hq1
    rw [hcard] at hzD
    obtain ⟨Cn, _, K, x, Z, hCn, hcent, hnorm, hZ1, hZD, hscore⟩ :=
      M.toHadamardClass.exists_score hY (by omega) b' (fun p => q.weights p)
        (fun p => q.weights_nonneg p) hq1 z u hu hs0 hsep hzD
    exact ⟨⟨Cn, K, x, Z, hCn, hcent, hnorm, fun p => (hZ1 p).trans (hz1 p), hZD⟩, hscore⟩
  -- finitely many configurations, mixed
  obtain ⟨k, σ, w, hw, hw1, hmix⟩ := exists_mix_of_forall
    (fun (σ : LampConfig M.toHadamardClass n (Fin (Fintype.card ι) × Fin n) D) p => σ.score b' p)
    (v := n * s / 2) (v' := n * s / 4) (by nlinarith) hcfg
  set mixed := LampConfig.mix σ w hw hw1 hD0
  have hscore (ℓ : Fin (Fintype.card ι)) (t : Fin n) : n * s / 4 ≤ mixed.score b' (ℓ, t) := by
    rw [LampConfig.score_mix]
    exact hmix (ℓ, t)
  obtain ⟨Y, _, K, x, Z, hY, hunit, hcent, hclose, hrad, hsc⟩ :=
    mixed.symmetrize hD0 b₀ hscore
  refine ⟨Y, inferInstance, K, x, fun ℓ => Z (e ℓ), hY, hunit, hcent, fun ℓ => hclose (e ℓ),
    fun ℓ => hrad (e ℓ), fun ℓ => ?_⟩
  calc c * n / (4 * √m) = n * s / 4 := by rw [hs]; field_simp
    _ ≤ _ := by simpa [b₀] using hsc (e ℓ)

end Cslib.CAT0

end
