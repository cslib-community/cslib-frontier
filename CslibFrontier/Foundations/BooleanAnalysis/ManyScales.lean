/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.ManyScales.Lifetimes
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential

/-!
# One real polynomial at many scales

The *scale mixture* `νₘ` chooses a scale `j` uniformly from `1, …, m` and then sets each bit of
the cube independently with probability `θʲ / 2`, where `θ = 2⁻²⁴`
(`Cslib.BitString.scaleMixture`). A real polynomial of degree at most `κ m / 20` that is nonzero
at the all-false point is nonzero with probability at least `1.8 / 3 ^ κ` under `νₘ`
(`Cslib.BitString.le_prob_scaleMixture`, Theorem 5.1). So a polynomial of low degree cannot be
zero on most inputs at many scales at once. Modulo a prime this fails: the polynomial
`1 - (x₁ + ⋯ + xₙ) ^ (p - 1)` is nonzero only where the weight is divisible by `p`.

The proof sets the variables to `0` in `m` random rounds, keeping a fraction `θ` each time
(`CslibFrontier.Foundations.BooleanAnalysis.ManyScales.Lifetimes`). Most rounds are good
(Lemma 5.3, `CslibFrontier.Foundations.BooleanAnalysis.ManyScales.Score`). In a good round the
support of the polynomial has cubeDensity at least `2^(1 - κ)` up to a loss `exp (-Y)`
(`Cslib.BitString.IsGoodRound.le_density_support`, Lemma 5.7): the union of the supports of the
derivatives by the nearly durable sets is large by the Schwartz–Zippel lemma, and each later
union is admissible, so it is smaller than the one before by at most the growth of its step. And
the expected loss is at most `0.34 κ` whatever the degree (`Cslib.BitString.expect_totalLoss_le`,
Lemma 5.6), by the growth of supports (Lemma 2.1) for the `O(κ b)` admissible unions of degree
`O(κ b)` in step `b`, whose freed variables have cubeDensity `θᵇ`.

This is Section 5 of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.BitString.maxGrowth`, `Cslib.BitString.loss`, `Cslib.BitString.totalLoss`,
  `Cslib.BitString.scaleMixture`.

## Main results

* `Cslib.BitString.expect_totalLoss_le`: **Lemma 5.6**, averaged over the variables left.
* `Cslib.BitString.IsGoodRound.le_density_support`: **Lemma 5.7**.
* `Cslib.BitString.le_prob_scaleMixture`: **Theorem 5.1**.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Section 5][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset Function Real Cslib.Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝓑 : Finset (Set (ι → Bool))}

/-! ### The growth lemma for several supports at once -/

/-- The largest factor by which a set in `𝓑` grows when the coordinates in `R` are freed, or `1`
if `𝓑` is empty. -/
noncomputable def maxGrowth (𝓑 : Finset (Set (ι → Bool))) (R : Finset ι) : ℝ :=
  𝓑.fold max 1 fun B => cubeDensity (cylinder B R) / cubeDensity B

theorem maxGrowth_pos (𝓑 : Finset (Set (ι → Bool))) (R : Finset ι) : 0 < maxGrowth 𝓑 R :=
  (lt_fold_max _).2 (.inl one_pos)

theorem density_cylinder_le_maxGrowth {B : Set (ι → Bool)} (hB : B ∈ 𝓑) (ne : B.Nonempty)
    (R : Finset ι) : cubeDensity (cylinder B R) ≤ maxGrowth 𝓑 R * cubeDensity B :=
  (div_le_iff₀ (cubeDensity_pos ne)).1 ((le_fold_max _).2 (.inr ⟨B, hB, le_rfl⟩))

theorem maxGrowth_le_sum (ne : ∀ B ∈ 𝓑, B.Nonempty) (R : Finset ι) :
    maxGrowth 𝓑 R ≤ 1 + ∑ B ∈ 𝓑, (cubeDensity (cylinder B R) / cubeDensity B - 1) := by
  have grows (B) (hB : B ∈ 𝓑) : 0 ≤ cubeDensity (cylinder B R) / cubeDensity B - 1 :=
    sub_nonneg.2 ((one_le_div (cubeDensity_pos (ne B hB))).2
      (cubeDensity_mono (subset_cylinder B R)))
  exact (fold_max_le _).2 ⟨by linarith [sum_nonneg grows], fun B hB => by
    linarith [single_le_sum grows hB]⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem one_add_sq_le_exp {z : ℝ} (hz : 0 ≤ z) : 1 + z ^ 2 ≤ exp z := by
  refine le_trans ?_ (sum_le_exp_of_nonneg hz 4)
  norm_num [sum_range_succ, Nat.factorial]
  nlinarith [mul_nonneg hz (sq_nonneg (z - 3 / 2))]

/-- Taking the worst of the supports in `𝓑` raises the exponent `δ` of Lemma 2.1 by at most
`√(#𝓑 δ)`. Here `z` is any upper bound on that root. -/
theorem expect_log_maxGrowth_le {k : ℕ} {η δ z : ℝ} {p : ι → ℝ}
    (h : ∀ B ∈ 𝓑, B.Nonempty ∧ IsSupport k B) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hpη : ∀ i, p i ≤ η) (hδ : 3 * k * η ^ (1 / 3 : ℝ) = δ)
    (hz : 0 ≤ z) (few : #𝓑 * δ ≤ z ^ 2) :
    ((randomSubset p hp).expect fun R => log (maxGrowth 𝓑 R)) ≤ δ + z := by
  refine ((randomSubset p hp).expect_log_le_log_expect fun R => maxGrowth_pos 𝓑 R).trans ?_
  have hpos : 0 < (randomSubset p hp).expect (maxGrowth 𝓑) := by
    obtain ⟨R, -, hR⟩ := (randomSubset p hp).exists_pmf_ne_zero_le_expect (maxGrowth 𝓑)
    exact (maxGrowth_pos 𝓑 R).trans_le hR
  rw [log_le_iff_le_exp hpos]
  have one_le : 1 ≤ exp δ := one_le_exp (hδ ▸ mul_nonneg (by positivity) (rpow_nonneg hη.1 _))
  have tangent : exp δ - 1 ≤ δ * exp δ := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp (-δ)) (exp_pos δ).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  calc (randomSubset p hp).expect (maxGrowth 𝓑)
      ≤ (randomSubset p hp).expect fun R =>
          1 + ∑ B ∈ 𝓑, (cubeDensity (cylinder B R) / cubeDensity B - 1) :=
        FinDist.expect_mono _ (maxGrowth_le_sum fun B hB => (h B hB).1)
    _ ≤ exp δ + ∑ _B ∈ 𝓑, δ * exp δ := by
        rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_sum]
        refine add_le_add one_le (sum_le_sum fun B hB => tangent.trans' ?_)
        rw [FinDist.expect_sub, FinDist.expect_const]
        refine sub_le_sub_right ?_ 1
        have hdiv :
            ((randomSubset p hp).expect fun R => cubeDensity (cylinder B R) / cubeDensity B) =
            ((randomSubset p hp).expect fun R => cubeDensity (cylinder B R)) / cubeDensity B := by
          simp only [div_eq_mul_inv, FinDist.expect_mul_const]
        rw [hdiv, div_le_iff₀ (cubeDensity_pos (h B hB).1), ← hδ]
        exact expect_density_cylinder_le (h B hB).2 hη hp hpη
    _ = exp δ * (1 + #𝓑 * δ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ exp (δ + z) := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [one_add_sq_le_exp hz]) (exp_pos δ).le

/-! ### The loss in a round -/

/-- The loss `ln X_b` in step `b`: the logarithm of the largest growth of an admissible union
along the variables of lifetime exactly `b`. -/
noncomputable def loss (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (b : ℕ) : ℝ :=
  log (maxGrowth (admissibleUnions κ b Q (afterRounds b life)) {i | life i = b})

/-- The total loss `Y` in the steps `1, …, m`. -/
noncomputable def totalLoss (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (m : ℕ) : ℝ :=
  ∑ b ∈ Icc 1 m, loss κ Q life b

theorem totalLoss_nonneg (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (m : ℕ) :
    0 ≤ totalLoss κ Q life m :=
  sum_nonneg fun _ _ => log_nonneg ((le_fold_max _).2 (.inl le_rfl))

private theorem keptFraction_pow_cube_root (b : ℕ) :
    (keptFraction ^ b) ^ (1 / 3 : ℝ) = (1 / 256) ^ b := by
  rw [show keptFraction = (1 / 256) ^ 3 by norm_num [keptFraction], pow_right_comm,
    ← rpow_natCast _ 3, ← rpow_mul (by positivity)]
  norm_num

/-- The expected loss in step `b`. The number `4.25` is just above `√18`. -/
theorem expect_loss_le (κ : ℕ) (P : Multilinear ι) (m j : ℕ) {b : ℕ} (hb : 0 < b) :
    ((lifetimes ι m).expect fun L =>
      loss κ (P.atRound (fun i => (L i : ℕ)) j) (afterRounds j fun i => (L i : ℕ)) b) ≤
      9 * κ * (b * (1 / 256) ^ b) + 4.25 * κ * (b * (1 / 16) ^ b) := by
  refine expect_lifetimes_le hb
    (fun T later R => log (maxGrowth (admissibleUnions κ b (P.restrict T) later) R))
    fun T later p hp hpθ => expect_log_maxGrowth_le (k := 3 * (κ * b)) (fun B hB => ?_)
      (keptFraction_pow_mem_Icc b) hp hpθ ?_ (by positivity) ?_
  · obtain ⟨D, hD, rfl⟩ := mem_admissibleUnions.1 hB
    exact ⟨hD.nonempty, hD.low_degree⟩
  · rw [keptFraction_pow_cube_root]
    push_cast
    ring
  · have few : (#(admissibleUnions κ b (P.restrict T) later) : ℝ) ≤ 2 * (κ * b) :=
      mod_cast card_admissibleUnions_le κ b _ later
    refine (mul_le_mul_of_nonneg_right few (by positivity)).trans ?_
    rw [show (1 / 256 : ℝ) = 1 / 16 * (1 / 16) by norm_num, mul_pow (1 / 16 : ℝ)]
    generalize (1 / 16 : ℝ) ^ b = q
    nlinarith [sq_nonneg ((κ : ℝ) * b * q)]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_natCast_mul_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) :
    ∑ i ∈ s, (i : ℝ) * x ^ i ≤ x / (1 - x) ^ 2 :=
  sum_le_hasSum s (fun _ _ => by positivity)
    (hasSum_coe_mul_geometric_of_norm_lt_one ((Real.norm_of_nonneg h0).trans_lt h1))

/-- **Lemma 5.6**, averaged over the variables left in round `j`: the expected total loss is at
most `0.34 κ`, whatever the degree of the polynomial. -/
theorem expect_totalLoss_le (κ : ℕ) (P : Multilinear ι) (m j : ℕ) :
    ((lifetimes ι m).expect fun L =>
      totalLoss κ (P.atRound (fun i => (L i : ℕ)) j) (afterRounds j fun i => (L i : ℕ)) m) ≤
      0.34 * κ :=
  calc _ ≤ ∑ b ∈ Icc 1 m, (9 * κ * (b * (1 / 256) ^ b) + 4.25 * κ * (b * (1 / 16) ^ b) : ℝ) := by
        simp only [totalLoss]
        rw [FinDist.expect_sum]
        exact sum_le_sum fun b hb => expect_loss_le κ P m j (mem_Icc.1 hb).1
    _ ≤ 9 * κ * (1 / 256 / (1 - 1 / 256) ^ 2) + 4.25 * κ * (1 / 16 / (1 - 1 / 16) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        gcongr <;> exact sum_natCast_mul_pow_le (by norm_num) (by norm_num) _
    _ ≤ 0.34 * κ := by
        norm_num
        linarith [κ.cast_nonneg (α := ℝ)]

/-! ### The support in a good round -/

variable {κ b D D' : ℕ} {life : ι → ℕ} {Q : Multilinear ι} {S W : Finset ι}

/-- **Step 1.** A candidate is large, and a set that contains it is durable. -/
theorem le_of_mem_candidates (hW : W ∈ candidates κ (afterRounds b life) D') (sub : W ⊆ S) :
    D' ≤ #W ∧ D' ≤ durability κ life S :=
  have durable := (mem_candidates.1 hW).2
  ⟨durable.trans (durability_le_card _ _ _),
    durable.trans (durability_mono κ (afterRounds_le b life) sub)⟩

/-- **Step 2.** The derivatives by candidates have low degree. -/
theorem deriv_mem_lowDegree_of_mem_candidates
    (best : ∀ S ∈ Q.monomials, #S + durability κ life S < 2 * D + κ)
    (hW : W ∈ candidates κ (afterRounds b life) (D - κ * b)) :
    Q.deriv W ∈ lowDegree ℝ ι (2 * (κ * b) + κ - 1) := by
  refine Multilinear.deriv_mem_lowDegree fun S hS sub => ?_
  have := best S hS
  have := le_of_mem_candidates hW sub
  omega

/-- **Step 3.** The right guess is admissible. -/
theorem admissible_of_best (hb : 0 < b)
    (best : ∀ S ∈ Q.monomials, #S + durability κ life S < 2 * D + κ)
    (hS : S ∈ Q.monomials) (durable : D ≤ durability κ life S) :
    Admissible κ b Q (afterRounds b life) (D - κ * b) where
  nonempty := (Q.support_deriv_nonempty hS (filter_subset _ S)).mono fun _ hx =>
    ⟨_, filter_mem_candidates durable b, hx⟩
  near_largest := by
    rintro D' ⟨x, W, hW, hx⟩
    obtain ⟨S', hS', sub⟩ := Q.exists_monomial_of_deriv_ne_zero hx
    have := best S' hS'
    have := le_of_mem_candidates hW sub
    have := card_le_card sub
    have := Nat.le_mul_of_pos_right κ hb
    omega
  low_degree := .biUnion fun W hW =>
    ⟨_, lowDegree_mono (by have := Nat.le_mul_of_pos_right κ hb; omega)
      (deriv_mem_lowDegree_of_mem_candidates best hW), rfl⟩

/-- **Lemma 5.7.** In a good round, the support has cubeDensity at least `2^(1 - κ)` times
`exp (-Y)`, where `Y` is the total loss. -/
theorem IsGoodRound.le_density_support (good : IsGoodRound κ Q life) (hκ : 0 < κ) {m : ℕ}
    (bounded : ∀ i, life i ≤ m) :
    2 / 2 ^ κ * exp (-totalLoss κ Q life m) ≤ cubeDensity (support Q.eval) := by
  obtain ⟨S, hS, top, nearly_durable⟩ := good
  let D := durability κ life S
  have best (S') (hS' : S' ∈ Q.monomials) : #S' + durability κ life S' < 2 * D + κ := by
    have : score κ life S' ≤ score κ life S := top ▸ le_sup hS'
    simp only [score] at this
    omega
  let B (b : ℕ) := derivUnion κ Q (afterRounds b life) (D - κ * b)
  have first : 2 / 2 ^ κ ≤ cubeDensity (B 0) := by
    have hW := filter_mem_candidates (le_refl D) 0
    calc (2 / 2 ^ κ : ℝ) = 1 / 2 ^ (2 * (κ * 0) + κ - 1) := by
          rw [mul_zero, mul_zero, zero_add, pow_sub₀ _ two_ne_zero (Nat.succ_le_of_lt hκ)]
          field_simp
          norm_num
      _ ≤ _ := one_div_two_pow_le_density_support (deriv_mem_lowDegree_of_mem_candidates best hW)
          (Q.support_deriv_nonempty hS (filter_subset _ S))
      _ ≤ cubeDensity (B 0) := cubeDensity_mono fun _ hx => ⟨_, hW, hx⟩
  have step (b : ℕ) :
      cubeDensity (B b) * exp (-loss κ Q life (b + 1)) ≤ cubeDensity (B (b + 1)) := by
    have admissible := admissible_of_best b.succ_pos best hS le_rfl
    rw [loss, exp_neg, exp_log (maxGrowth_pos _ _), mul_inv_le_iff₀ (maxGrowth_pos _ _),
      mul_comm]
    exact (cubeDensity_mono (derivUnion_subset_cylinder κ Q life D b)).trans
      (density_cylinder_le_maxGrowth (mem_admissibleUnions.2 ⟨_, admissible, rfl⟩)
        admissible.nonempty _)
  have chain (b : ℕ) : 2 / 2 ^ κ * exp (-totalLoss κ Q life b) ≤ cubeDensity (B b) := by
    induction b with
    | zero => simpa [totalLoss] using first
    | succ b ih =>
      rw [totalLoss, sum_Icc_succ_top b.succ_pos, neg_add, exp_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans (step b)
  exact (chain m).trans (cubeDensity_mono (derivUnion_subset_support bounded))

/-! ### Many scales -/

omit [Fintype ι] [DecidableEq ι] in
/-- Jensen's inequality on an event of probability at least `q`, by way of the tangent to `exp`
at `-a`. -/
private theorem mul_exp_le_expect {Ω : Type*} [Fintype Ω] {ν : FinDist ℝ Ω} {G : Ω → Prop}
    {Y Z : Ω → ℝ} {c q a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hY : ∀ ω, 0 ≤ Y ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (likely : q ≤ ν.prob G) (small : ν.expect Y ≤ q * a)
    (large : ∀ ω, G ω → c * exp (-Y ω) ≤ Z ω) : c * exp (-a) * q ≤ ν.expect Z := by
  classical
  calc c * exp (-a) * q ≤ c * exp (-a) * (ν.prob G * (a + 1) - ν.expect Y) := by
        gcongr
        nlinarith
    _ = ν.expect fun ω => c * exp (-a) * ((if G ω then 1 else 0) * (a + 1) - Y ω) := by
        rw [FinDist.expect_const_mul, FinDist.expect_sub, FinDist.expect_mul_const,
          FinDist.prob_eq_expect_ite]
    _ ≤ ν.expect Z := FinDist.expect_mono _ fun ω => ?_
  split_ifs with h
  · calc _ ≤ c * exp (-a) * exp (a - Y ω) := by
          gcongr
          linarith [add_one_le_exp (a - Y ω)]
      _ = c * exp (-Y ω) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ Z ω := large ω h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hY ω])).trans (hZ ω)

variable {m d : ℕ} [NeZero m]

/-- **Lemma 5.3**, for a random round: if the degree is at most `κ m / 20`, at least nine
tenths of the rounds are good. -/
theorem prob_isGoodRound_ge {P : Multilinear ι} (h0 : ∅ ∈ P.monomials)
    (degree : ∀ S ∈ P.monomials, #S ≤ d) (hκ : 0 < κ) (low : 20 * d ≤ κ * m) (life : ι → ℕ) :
    0.9 ≤ (FinDist.uniform ℝ (Fin m)).prob fun j =>
      IsGoodRound κ (P.atRound life ((j : ℕ) + 1)) (afterRounds ((j : ℕ) + 1) life) := by
  classical
  let good (j : ℕ) := IsGoodRound κ (P.atRound life (j + 1)) (afterRounds (j + 1) life)
  have few : #{j ∈ range m | ¬good j} * 10 ≤ m :=
    Nat.le_of_mul_le_mul_left (by linarith [card_not_isGoodRound_le h0 degree κ life m]) hκ
  have rare : ((FinDist.uniform ℝ (Fin m)).prob fun j => ¬good j) ≤ 1 / 10 := by
    rw [FinDist.prob_uniform]
    have hcard : (#(univ.filter fun j : Fin m => ¬good j) : ℝ) = #{j ∈ range m | ¬good j} := by
      congr 1
      rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range (fun j => if ¬good j then 1 else 0)]
    rw [hcard, Fintype.card_fin, div_le_div_iff₀ (mod_cast NeZero.pos m) (by norm_num), one_mul]
    exact_mod_cast few
  rw [FinDist.prob_compl] at rare
  change _ ≤ (FinDist.uniform ℝ (Fin m)).prob fun j => good (j : ℕ)
  linarith

variable (ι m) in
/-- The scale mixture `νₘ`: choose a scale `j` uniformly from `1, …, m`, and then set each bit
independently with probability `θʲ / 2`. -/
@[expose] noncomputable def scaleMixture : FinDist ℝ (ι → Bool) :=
  (FinDist.uniform ℝ (Fin m)).bind fun j => FinDist.pi fun _ =>
    FinDist.coin (keptFraction ^ (j.val + 1) / 2)
      (by have := keptFraction_pow_mem_Icc (j.val + 1); linarith [this.1])
      (by have := keptFraction_pow_mem_Icc (j.val + 1); linarith [this.2])

omit [DecidableEq ι] in
private theorem exp_mul_le_two_thirds_pow (κ : ℕ) :
    (2 / 3 : ℝ) ^ κ ≤ exp (-(κ * (0.34 / 0.9))) := by
  rw [← mul_neg, exp_natCast_mul]
  refine pow_le_pow_left₀ (by norm_num) ?_ κ
  have h := Real.exp_bound' (x := 17 / 45) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, Nat.succ_eq_add_one, zero_add] at h
  have h2 : exp (17 / 45) ≤ 3 / 2 := h.trans (by norm_num)
  rw [show (0.34 / 0.9 : ℝ) = 17 / 45 by norm_num, exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
  linarith

/-- **Theorem 5.1 (one polynomial at many scales).** A real function on the cube of degree at
most `κ m / 20` that is nonzero at the all-false point is nonzero with probability at least
`1.8 / 3 ^ κ` under the scale mixture `νₘ`. -/
theorem le_prob_scaleMixture {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι d)
    (h0 : f (fun _ => false) ≠ 0) (hκ : 0 < κ) (low : 20 * d ≤ κ * m) :
    1.8 / 3 ^ κ ≤ (scaleMixture ι m).prob fun x => f x ≠ 0 := by
  classical
  obtain ⟨P, degree, rfl⟩ := Multilinear.exists_eval_eq hf
  -- Choose random lifetimes `L` and a random round `j`; the polynomial of the round is
  -- `P.atRound (L ·) (j + 1)`, with the lifetimes that remain after `j + 1` rounds.
  let experiment := (lifetimes ι m).prod (FinDist.uniform ℝ (Fin m))
  have hL (L : ι → Fin (m + 1)) : (0.9 : ℝ) ≤ (FinDist.uniform ℝ (Fin m)).prob fun j =>
      IsGoodRound κ (P.atRound (fun i => (L i : ℕ)) ((j : ℕ) + 1))
        (afterRounds ((j : ℕ) + 1) fun i => (L i : ℕ)) :=
    prob_isGoodRound_ge (Multilinear.empty_mem_monomials h0) degree hκ low _
  have mostly_good : 0.9 ≤ experiment.prob fun ω =>
      IsGoodRound κ (P.atRound (fun i => (ω.1 i : ℕ)) ((ω.2 : ℕ) + 1))
        (afterRounds ((ω.2 : ℕ) + 1) fun i => (ω.1 i : ℕ)) := by
    rw [FinDist.prob_prod]
    exact le_trans (le_of_eq (FinDist.expect_const (lifetimes ι m) (0.9 : ℝ)).symm)
      (FinDist.expect_mono _ hL)
  have small_loss : (experiment.expect fun ω =>
      totalLoss κ (P.atRound (fun i => (ω.1 i : ℕ)) ((ω.2 : ℕ) + 1))
        (afterRounds ((ω.2 : ℕ) + 1) fun i => (ω.1 i : ℕ)) m) ≤ 0.9 * (κ * (0.34 / 0.9)) := by
    rw [FinDist.expect_prod, FinDist.expect_comm]
    calc _ ≤ (FinDist.uniform ℝ (Fin m)).expect fun _ => 0.34 * (κ : ℝ) :=
          FinDist.expect_mono _ fun j => expect_totalLoss_le κ P m ((j : ℕ) + 1)
      _ = _ := by rw [FinDist.expect_const]; ring
  have large_support (ω : (ι → Fin (m + 1)) × Fin m)
      (good : IsGoodRound κ (P.atRound (fun i => (ω.1 i : ℕ)) ((ω.2 : ℕ) + 1))
        (afterRounds ((ω.2 : ℕ) + 1) fun i => (ω.1 i : ℕ))) :
      2 / 2 ^ κ * exp (-totalLoss κ (P.atRound (fun i => (ω.1 i : ℕ)) ((ω.2 : ℕ) + 1))
        (afterRounds ((ω.2 : ℕ) + 1) fun i => (ω.1 i : ℕ)) m) ≤
        cubeDensity (support (P.atRound (fun i => (ω.1 i : ℕ)) ((ω.2 : ℕ) + 1)).eval) :=
    good.le_density_support hκ fun i =>
      (afterRounds_le _ _ i).trans (Nat.lt_succ_iff.1 (ω.1 i).isLt)
  calc (1.8 / 3 ^ κ : ℝ) = 2 / 2 ^ κ * (2 / 3) ^ κ * 0.9 := by
        rw [div_pow]
        field_simp
        norm_num
    _ ≤ 2 / 2 ^ κ * exp (-(κ * (0.34 / 0.9))) * 0.9 := by
        gcongr
        exact exp_mul_le_two_thirds_pow κ
    _ ≤ experiment.expect fun ω =>
          cubeDensity (support (P.atRound (fun i => (ω.1 i : ℕ)) ((ω.2 : ℕ) + 1)).eval) :=
        mul_exp_le_expect (by positivity) (by positivity) (fun _ => totalLoss_nonneg _ _ _ _)
          (fun _ => cubeDensity_nonneg _) mostly_good small_loss large_support
    _ = (scaleMixture ι m).prob fun x => P.eval x ≠ 0 := by
        rw [FinDist.expect_prod, FinDist.expect_comm, scaleMixture, FinDist.prob_bind]
        exact FinDist.expect_congr _ fun j => expect_density_atRound P (j := (j : ℕ) + 1) j.isLt

end Cslib.BitString
