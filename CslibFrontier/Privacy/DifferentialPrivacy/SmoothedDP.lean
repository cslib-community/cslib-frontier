/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Smoothed, mixture, and TV-proximity characterizations of approximate differential privacy

This module establishes three structural characterizations of approximate `(ε, δ)`-differential
privacy (and symmetric hockey-stick indistinguishability) for discrete distributions `P, Q : PMF α`
and mechanisms `M : D → PMF R`:

1. **Mixture characterization** (`hockeyStick_le_iff_exists_mixture`,
   `DifferentiallyPrivate.iff_exists_mixture`): for `0 ≤ ε` and `δ ≤ 1`, symmetric hockey-stick
   divergence at most `δ` at factor `exp ε` holds if and only if `P` and `Q` decompose as
   `(1 - δ)`-mixtures `P = (1 - δ) P₀ + δ P₁`, `Q = (1 - δ) Q₀ + δ Q₁` with
   `(ε, 0)`-indistinguishable core components `P₀, Q₀`. At `ε = 0`, `P₀ = Q₀` recovers the
   common-component mixture characterization of total variation distance
   (`closeTo_iff_exists_mixture`), complementing `DifferentiallyPrivate.zero_iff_closeTo`
   [Vadhan2016, §1.6, p. 9].
2. **Smoothed differential privacy** (`hockeyStick_le_iff_exists_smoothed`,
   `DifferentiallyPrivate.iff_exists_smoothed`) [Vadhan2016, §1.6, Lemma 1.5]: for `0 ≤ ε` and
   `δ < 1`, symmetric hockey-stick divergence at most `δ` holds if and only if there exist joint
   distributions `J₁, J₂ : PMF (Bool × α)` with second marginals `P, Q` whose `true`-events each
   have probability at least `1 - δ` and whose conditioned second marginals
   `Probability.PMF.conditionalSnd J₁ true`, `Probability.PMF.conditionalSnd J₂ true` are
   `(ε, 0)`-indistinguishable. Because discrete atoms cannot be split by deterministic subsets
   `S ⊆ α` (for example, `(3/4, 1/4)` vs `(1/4, 3/4)` at `ε = 0, δ = 1/2`), the events are modeled
   as randomized Boolean couplings `Bool × α`; `δ < 1` ensures `Pr[E] ≥ 1 - δ > 0` so conditioning
   is genuinely supported and excludes disjoint point masses at `δ = 1`.
3. **Single `δ`-TV-close intermediate distribution** (`hockeyStick_le_iff_exists_closeTo`,
   `exists_closeTo_of_hockeyStick_le`, `DifferentiallyPrivate.exists_closeTo`): for `0 ≤ ε` and any
   `δ : ℝ≥0∞`, there exists `P' : PMF α` with `CloseTo P P' δ` and `(ε, 0)`-indistinguishable from
   `Q` if and only if `hockeyStick (exp ε) P Q ≤ δ` and `hockeyStick (exp ε) Q P ≤ exp ε * δ`.
   The asymmetric factor `exp ε * δ` in the reverse direction is exact (attained by `P = pure true`,
   `Q = (1/3, 2/3)`, `ε = log 2`, `δ = 1/3`); symmetric `(ε, δ)`-indistinguishability implies it as
   a corollary since `1 ≤ exp ε`.

## Main results

* `Cslib.Privacy.hockeyStick_le_iff_exists_mixture`,
  `Cslib.Privacy.DifferentiallyPrivate.iff_exists_mixture`: mixture characterization for `0 ≤ ε`,
  `δ ≤ 1`.
* `Cslib.Privacy.hockeyStick_le_iff_exists_smoothed`,
  `Cslib.Privacy.DifferentiallyPrivate.iff_exists_smoothed`: smoothed-DP randomized-event
  conditioning characterization for `0 ≤ ε`, `δ < 1` [Vadhan2016, §1.6, Lemma 1.5].
* `Cslib.Privacy.hockeyStick_le_iff_exists_closeTo`,
  `Cslib.Privacy.exists_closeTo_of_hockeyStick_le`,
  `Cslib.Privacy.DifferentiallyPrivate.exists_closeTo`: exact asymmetric characterization and
  symmetric forward corollary via a single `δ`-TV-close intermediate distribution.
* `Cslib.Privacy.closeTo_iff_exists_mixture`,
  `Cslib.Privacy.DifferentiallyPrivate.zero_iff_closeTo`: `ε = 0` total-variation specializations
  [Vadhan2016, §1.6, p. 9].

## References

* [Vadhan2016]
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

variable {α : Type*}

/-! ### Helper constructors -/

/-- Normalize a weight function `w : α → ℝ≥0∞` of positive finite total mass `m` to a `PMF α`. -/
private noncomputable def normalizeWeight (w : α → ℝ≥0∞) {m : ℝ≥0∞} (hm0 : m ≠ 0)
    (hm_top : m ≠ ⊤) (hsum : ∑' a, w a = m) : PMF α :=
  ⟨fun a => w a / m, by
    have h : ∑' a, w a / m = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, hsum, ENNReal.mul_inv_cancel hm0 hm_top]
    exact h ▸ CompleteLattice.summable.hasSum⟩

@[simp]
private theorem normalizeWeight_apply (w : α → ℝ≥0∞) {m : ℝ≥0∞} (hm0 : m ≠ 0)
    (hm_top : m ≠ ⊤) (hsum : ∑' a, w a = m) (a : α) :
    normalizeWeight w hm0 hm_top hsum a = w a / m :=
  rfl

/-- Convex combination of two finite-mass weight functions `u, v : α → ℝ≥0∞` whose total masses
bracket `1`, yielding a `PMF α` that stays pointwise between `u` and `v`. -/
private theorem exists_pmf_between_weights {u v : α → ℝ≥0∞} (huv : ∀ a, u a ≤ v a)
    (hu : ∑' a, u a ≤ 1) (hv : 1 ≤ ∑' a, v a) (hv_top : ∑' a, v a ≠ ⊤) :
    ∃ R : PMF α, (∀ a, u a ≤ R a) ∧ (∀ a, R a ≤ v a) := by
  set mu := ∑' a, u a with hmu
  set mv := ∑' a, v a with hmv
  have hu_top : mu ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  rcases eq_or_lt_of_le hu with hu1 | hu1
  · exact ⟨⟨u, hu1 ▸ CompleteLattice.summable.hasSum⟩, fun _ => le_rfl, huv⟩
  have hmu_lt : mu.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hu_top ENNReal.one_ne_top).mpr hu1
  have hmv_ge : 1 ≤ mv.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hv_top).mpr hv
  have hden : 0 < mv.toReal - mu.toReal := by linarith
  set t := (1 - mu.toReal) / (mv.toReal - mu.toReal)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hθ : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) ht0, sub_add_cancel, ENNReal.ofReal_one]
  have hsum : ∑' a, (ENNReal.ofReal (1 - t) * u a + ENNReal.ofReal t * v a) = 1 := by
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← hmu, ← hmv,
      ← ENNReal.ofReal_toReal hu_top, ← ENNReal.ofReal_toReal hv_top,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    congr 1; linear_combination div_mul_cancel₀ (1 - mu.toReal) hden.ne'
  refine ⟨⟨fun a => ENNReal.ofReal (1 - t) * u a + ENNReal.ofReal t * v a,
      hsum ▸ CompleteLattice.summable.hasSum⟩, fun a => ?_, fun a => ?_⟩
  · calc u a = ENNReal.ofReal (1 - t) * u a + ENNReal.ofReal t * u a := by
          rw [← add_mul, hθ, one_mul]
      _ ≤ ENNReal.ofReal (1 - t) * u a + ENNReal.ofReal t * v a := by gcongr; exact huv a
  · calc ENNReal.ofReal (1 - t) * u a + ENNReal.ofReal t * v a
        ≤ ENNReal.ofReal (1 - t) * v a + ENNReal.ofReal t * v a := by gcongr; exact huv a
      _ = v a := by rw [← add_mul, hθ, one_mul]

/-- Pointwise mixture bound: if `P = (1 - δ) P₀ + δ P₁`, `Q = (1 - δ) Q₀ + δ Q₁`, and
`P₀ ≤ c * Q₀`, then `hockeyStick c P Q ≤ δ`. -/
private theorem hockeyStick_le_of_mixture {P Q P₀ Q₀ P₁ Q₁ : PMF α} {c δ : ℝ≥0∞}
    (hP : ∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a)
    (hQ : ∀ a, Q a = (1 - δ) * Q₀ a + δ * Q₁ a)
    (h0 : ∀ a, P₀ a ≤ c * Q₀ a) :
    Probability.PMF.hockeyStick c P Q ≤ δ := by
  calc Probability.PMF.hockeyStick c P Q
      = ∑' a, (P a - c * Q a) := rfl
    _ ≤ ∑' a, δ * P₁ a := tsum_le_tsum fun a => tsub_le_iff_left.mpr <| by
        calc P a = (1 - δ) * P₀ a + δ * P₁ a := hP a
          _ ≤ (1 - δ) * (c * Q₀ a) + δ * P₁ a := by gcongr; exact h0 a
          _ = c * ((1 - δ) * Q₀ a) + δ * P₁ a := by ring
          _ ≤ c * ((1 - δ) * Q₀ a + δ * Q₁ a) + δ * P₁ a := by gcongr; exact le_self_add
          _ = c * Q a + δ * P₁ a := by rw [← hQ a]
    _ = δ := by rw [ENNReal.tsum_mul_left, P₁.tsum_coe, mul_one]

/-- From a sub-probability weight `p ≤ P` with `∑' p = 1 - δ` (`δ ≤ 1`), build the residual
probability distribution `P₁` such that `P = p + δ * P₁`. -/
private theorem exists_residual_of_subprob (P : PMF α) {p : α → ℝ≥0∞} {δ : ℝ≥0∞}
    (hδ : δ ≤ 1) (hpP : ∀ a, p a ≤ P a) (hsum : ∑' a, p a = 1 - δ) :
    ∃ P₁ : PMF α, ∀ a, P a = p a + δ * P₁ a := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · have hPeq : ∀ a, P a = p a := fun a => by
      have hdiff : ∑' x, (P x - p x) = 0 := by
        have hadd : ∑' x, p x + ∑' x, (P x - p x) = 1 := by
          rw [← tsum_add, tsum_congr fun x => add_tsub_cancel_of_le (hpP x), P.tsum_coe]
        rw [hsum, tsub_zero] at hadd
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
      exact le_antisymm (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hdiff a)) (hpP a)
    exact ⟨P, fun a => by rw [zero_mul, add_zero, hPeq a]⟩
  · have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ
    have hrsum : ∑' a, (P a - p a) = δ := by
      have hadd : (1 - δ) + ∑' a, (P a - p a) = (1 - δ) + δ := by
        calc (1 - δ) + ∑' a, (P a - p a)
            = ∑' a, p a + ∑' a, (P a - p a) := by rw [hsum]
          _ = ∑' a, P a := by
              rw [← tsum_add]; exact tsum_congr fun a => add_tsub_cancel_of_le (hpP a)
          _ = 1 := P.tsum_coe
          _ = (1 - δ) + δ := (tsub_add_cancel_of_le hδ).symm
      exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp hadd
    refine ⟨normalizeWeight (fun a => P a - p a) hδ0 hδ_top hrsum, fun a => ?_⟩
    rw [normalizeWeight_apply, mul_comm, ENNReal.div_mul_cancel hδ0 hδ_top,
      add_tsub_cancel_of_le (hpP a)]

/-! ### Mixture characterization -/

/-- **Mixture characterization of approximate differential privacy**: for `0 ≤ ε` and `δ ≤ 1`,
two distributions `P, Q : PMF α` have symmetric hockey-stick divergence at most `δ` at factor
`exp ε` if and only if they decompose as `(1 - δ)`-mixtures `P = (1 - δ) P₀ + δ P₁` and
`Q = (1 - δ) Q₀ + δ Q₁` whose core components `P₀, Q₀` are `(ε, 0)`-indistinguishable. -/
theorem hockeyStick_le_iff_exists_mixture (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ∧
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤ δ ↔
      ∃ P₀ Q₀ P₁ Q₁ : PMF α,
        (∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a) ∧
        (∀ a, Q a = (1 - δ) * Q₀ a + δ * Q₁ a) ∧
        (∀ a, P₀ a ≤ ENNReal.ofReal (Real.exp ε) * Q₀ a) ∧
        (∀ a, Q₀ a ≤ ENNReal.ofReal (Real.exp ε) * P₀ a) := by
  set c := ENNReal.ofReal (Real.exp ε)
  have hc : 1 ≤ c := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  refine ⟨fun ⟨hPQ, hQP⟩ => ?_, fun ⟨P₀, Q₀, P₁, Q₁, hP, hQ, h0, h0'⟩ =>
    ⟨hockeyStick_le_of_mixture hP hQ h0, hockeyStick_le_of_mixture hQ hP h0'⟩⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ1
  · exact ⟨P, P, P, Q, fun a => by simp, fun a => by simp,
      fun a => le_mul_of_one_le_left' hc, fun a => le_mul_of_one_le_left' hc⟩
  obtain ⟨p, q, hpP, hqQ, hpq, hqp, hsum, hmass⟩ :=
    Probability.PMF.exists_subprob_of_hockeyStick_le P Q hc hPQ hQP
  have hm_ge : 1 - δ ≤ ∑' a, p a := tsub_le_iff_right.mpr hmass
  have h1δ0 : 1 - δ ≠ 0 := (tsub_pos_of_lt hδ1).ne'
  have h1δ_top : 1 - δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hp0 : ∑' a, p a ≠ 0 := (lt_of_lt_of_le (tsub_pos_of_lt hδ1) hm_ge).ne'
  have hp_top : ∑' a, p a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hpP).trans P.tsum_coe.le)
  set s := (1 - δ) / ∑' a, p a
  have hs_le : s ≤ 1 :=
    (ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl hp_top)).mpr (by simpa only [one_mul])
  have hp'_sum : ∑' a, s * p a = 1 - δ := by
    rw [ENNReal.tsum_mul_left, ENNReal.div_mul_cancel hp0 hp_top]
  have hq'_sum : ∑' a, s * q a = 1 - δ := by
    rw [ENNReal.tsum_mul_left, ← hsum, ENNReal.div_mul_cancel hp0 hp_top]
  obtain ⟨P₁, hP₁⟩ := exists_residual_of_subprob P hδ
    (fun a => (mul_le_mul' hs_le (hpP a)).trans_eq (one_mul _)) hp'_sum
  obtain ⟨Q₁, hQ₁⟩ := exists_residual_of_subprob Q hδ
    (fun a => (mul_le_mul' hs_le (hqQ a)).trans_eq (one_mul _)) hq'_sum
  let P₀ := normalizeWeight (fun a => s * p a) h1δ0 h1δ_top hp'_sum
  let Q₀ := normalizeWeight (fun a => s * q a) h1δ0 h1δ_top hq'_sum
  refine ⟨P₀, Q₀, P₁, Q₁, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [hP₁ a, normalizeWeight_apply, mul_comm (1 - δ), ENNReal.div_mul_cancel h1δ0 h1δ_top]
  · rw [hQ₁ a, normalizeWeight_apply, mul_comm (1 - δ), ENNReal.div_mul_cancel h1δ0 h1δ_top]
  · rw [normalizeWeight_apply, normalizeWeight_apply, ← mul_div_assoc]
    exact ENNReal.div_le_div_right ((mul_le_mul_right (hpq a) s).trans_eq (mul_left_comm s c _)) _
  · rw [normalizeWeight_apply, normalizeWeight_apply, ← mul_div_assoc]
    exact ENNReal.div_le_div_right ((mul_le_mul_right (hqp a) s).trans_eq (mul_left_comm s c _)) _

/-! ### Smoothed DP: randomized-event conditioning characterization (Vadhan 2016, Lemma 1.5) -/

/-- Backward direction of smoothed DP: if `J₁, J₂ : PMF (Bool × α)` have second marginals `P, Q`,
`true`-event probabilities at least `1 - δ`, and `c`-bounded conditional second marginals given
`true`, then `hockeyStick c P Q ≤ δ`. -/
private theorem hockeyStick_le_of_smoothed {P Q : PMF α} {J₁ J₂ : PMF (Bool × α)} {c δ : ℝ≥0∞}
    (hJ₁ : J₁.map Prod.snd = P) (hJ₂ : J₂.map Prod.snd = Q)
    (hE₁ : 1 - δ ≤ (J₁.map Prod.fst) true) (hE₂ : 1 - δ ≤ (J₂.map Prod.fst) true)
    (hcond : ∀ a, Probability.PMF.conditionalSnd J₁ true a ≤
      c * Probability.PMF.conditionalSnd J₂ true a) :
    Probability.PMF.hockeyStick c P Q ≤ δ := by
  rcases le_or_gt 1 δ with hδ | hδ
  · exact (Probability.PMF.hockeyStick_le_one c P Q).trans hδ
  have hmarg (J : PMF (Bool × α)) (a : α) : (J.map Prod.snd) a = J (true, a) + J (false, a) := by
    classical
    rw [PMF.map_apply, tsum_prod', tsum_bool, add_comm]
    simp
  set pE := (J₁.map Prod.fst) true
  set qE := (J₂.map Prod.fst) true
  have h1δ_top : 1 - δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hp_le (a : α) : P a - c * Q a ≤
      (pE - (1 - δ)) * Probability.PMF.conditionalSnd J₁ true a + J₁ (false, a) := by
    set tail := (pE - (1 - δ)) * Probability.PMF.conditionalSnd J₁ true a + J₁ (false, a)
    refine tsub_le_iff_left.mpr ?_
    calc P a = pE * Probability.PMF.conditionalSnd J₁ true a + J₁ (false, a) := by
          rw [← hJ₁, hmarg, Probability.PMF.marginal_mul_conditionalSnd]
      _ = (1 - δ) * Probability.PMF.conditionalSnd J₁ true a + tail := by
          rw [← add_assoc, ← add_mul, add_tsub_cancel_of_le hE₁]
      _ ≤ c * ((1 - δ) * Probability.PMF.conditionalSnd J₂ true a) + tail := by
          rw [← mul_left_comm]; gcongr; exact hcond a
      _ ≤ c * (qE * Probability.PMF.conditionalSnd J₂ true a) + tail := by gcongr
      _ ≤ c * Q a + tail := by
          rw [← hJ₂, hmarg, Probability.PMF.marginal_mul_conditionalSnd]; gcongr; exact le_self_add
  have hrem : (pE - (1 - δ)) + (J₁.map Prod.fst) false = δ := by
    have hadd : (1 - δ) + ((pE - (1 - δ)) + (J₁.map Prod.fst) false) = (1 - δ) + δ := by
      rw [← add_assoc, add_tsub_cancel_of_le hE₁, Probability.PMF.apply_true_add_apply_false,
        tsub_add_cancel_of_le hδ.le]
    exact (ENNReal.add_right_inj h1δ_top).mp hadd
  calc Probability.PMF.hockeyStick c P Q
      ≤ ∑' a, ((pE - (1 - δ)) * Probability.PMF.conditionalSnd J₁ true a + J₁ (false, a)) :=
        tsum_le_tsum hp_le
    _ = (pE - (1 - δ)) + (J₁.map Prod.fst) false := by
        rw [tsum_add, ENNReal.tsum_mul_left, (Probability.PMF.conditionalSnd J₁ true).tsum_coe,
          mul_one, ← Probability.PMF.map_fst_apply]
    _ = δ := hrem

/-- **Approximate DP as smoothed DP** [Vadhan2016, §1.6, Lemma 1.5]: for `0 ≤ ε` and `δ < 1`, two
distributions `P, Q : PMF α` have symmetric hockey-stick divergence at most `δ` at factor `exp ε`
if and only if there exist randomized-event couplings `J₁, J₂ : PMF (Bool × α)` with second
marginals `P, Q`, event probabilities `Pr[fst = true] ≥ 1 - δ`, and `(ε, 0)`-indistinguishable
conditioned distributions `conditionalSnd J₁ true`, `conditionalSnd J₂ true`. -/
theorem hockeyStick_le_iff_exists_smoothed (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ∧
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤ δ ↔
      ∃ J₁ J₂ : PMF (Bool × α),
        J₁.map Prod.snd = P ∧ J₂.map Prod.snd = Q ∧
        1 - δ ≤ (J₁.map Prod.fst) true ∧ 1 - δ ≤ (J₂.map Prod.fst) true ∧
        (∀ a, Probability.PMF.conditionalSnd J₁ true a ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₂ true a) ∧
        (∀ a, Probability.PMF.conditionalSnd J₂ true a ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₁ true a) := by
  refine ⟨fun h => ?_, fun ⟨J₁, J₂, hJ₁, hJ₂, hE₁, hE₂, h12, h21⟩ =>
    ⟨hockeyStick_le_of_smoothed hJ₁ hJ₂ hE₁ hE₂ h12,
      hockeyStick_le_of_smoothed hJ₂ hJ₁ hE₂ hE₁ h21⟩⟩
  obtain ⟨P₀, Q₀, P₁, Q₁, hP, hQ, h0, h0'⟩ :=
    (hockeyStick_le_iff_exists_mixture P Q hε hδ.le).mp h
  have h1δ_top : 1 - δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ.le
  let q : I := ⟨(1 - δ).toReal, ENNReal.toReal_nonneg,
    by simpa using (ENNReal.toReal_le_toReal h1δ_top ENNReal.one_ne_top).mpr tsub_le_self⟩
  have hq_true : Probability.PMF.coin q true = 1 - δ := by
    simp [Probability.PMF.coin_apply, q, ENNReal.ofReal_toReal h1δ_top]
  have hq_false : Probability.PMF.coin q false = δ := by
    have hsum := Probability.PMF.apply_true_add_apply_false (Probability.PMF.coin q)
    rw [hq_true] at hsum
    exact (ENNReal.add_right_inj h1δ_top).mp (hsum.trans (tsub_add_cancel_of_le hδ.le).symm)
  have htrue_supp : true ∈ (Probability.PMF.coin q).support := by
    rw [PMF.mem_support_iff, hq_true]; exact (tsub_pos_of_lt hδ).ne'
  let J₁ : PMF (Bool × α) :=
    (Probability.PMF.coin q).bind fun b => (if b then P₀ else P₁).map (b, ·)
  let J₂ : PMF (Bool × α) :=
    (Probability.PMF.coin q).bind fun b => (if b then Q₀ else Q₁).map (b, ·)
  have hmix (R₀ R₁ : PMF α) (a : α) :
      ((Probability.PMF.coin q).bind fun b => (if b then R₀ else R₁).map (b, ·)).map Prod.snd a =
        (1 - δ) * R₀ a + δ * R₁ a := by
    rw [Probability.PMF.map_snd_bind_pair, PMF.bind_apply, tsum_bool, add_comm]
    simp [hq_true, hq_false]
  refine ⟨J₁, J₂, PMF.ext fun a => (hmix P₀ P₁ a).trans (hP a).symm,
    PMF.ext fun a => (hmix Q₀ Q₁ a).trans (hQ a).symm, ?_, ?_, ?_, ?_⟩
  · rw [Probability.PMF.map_fst_bind_pair, hq_true]
  · rw [Probability.PMF.map_fst_bind_pair, hq_true]
  · intro a
    rw [Probability.PMF.conditionalSnd_bind_pair _ _ true htrue_supp,
      Probability.PMF.conditionalSnd_bind_pair _ _ true htrue_supp]
    simpa only [↓reduceIte] using h0 a
  · intro a
    rw [Probability.PMF.conditionalSnd_bind_pair _ _ true htrue_supp,
      Probability.PMF.conditionalSnd_bind_pair _ _ true htrue_supp]
    simpa only [↓reduceIte] using h0' a

/-! ### Single `δ`-TV-close intermediate distribution characterization -/

/-- **Single `δ`-TV-close distribution characterization**: for `0 ≤ ε` and any `δ : ℝ≥0∞`, there
exists `P' : PMF α` within total variation distance `δ` of `P` and `(ε, 0)`-indistinguishable from
`Q` if and only if `hockeyStick (exp ε) P Q ≤ δ` and `hockeyStick (exp ε) Q P ≤ exp ε * δ`. The
asymmetric `exp ε * δ` bound in the reverse direction is sharp. -/
theorem hockeyStick_le_iff_exists_closeTo (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ≥0∞) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ ∧
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤
        ENNReal.ofReal (Real.exp ε) * δ ↔
      ∃ P' : PMF α, Probability.CloseTo P P' δ ∧
        (∀ a, P' a ≤ ENNReal.ofReal (Real.exp ε) * Q a) ∧
        (∀ a, Q a ≤ ENNReal.ofReal (Real.exp ε) * P' a) := by
  set c := ENNReal.ofReal (Real.exp ε)
  have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le zero_lt_one hc1).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_inv (x : ℝ≥0∞) : c * (c⁻¹ * x) = x := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  have hinv_mul (x : ℝ≥0∞) : c⁻¹ * (c * x) = x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  constructor
  · rintro ⟨hPQ, hQP⟩
    set w : α → ℝ≥0∞ := fun a => min (max (P a) (c⁻¹ * Q a)) (c * Q a)
    have hlow : ∀ a, c⁻¹ * Q a ≤ w a := fun a =>
      le_min (le_max_right _ _) (mul_le_mul_left ((ENNReal.inv_le_one.mpr hc1).trans hc1) (Q a))
    have hhigh : ∀ a, w a ≤ c * Q a := fun a => min_le_right _ _
    have hPw : ∀ a, P a - w a = P a - c * Q a := fun a => by
      rcases le_or_gt (P a) (c * Q a) with h | h
      · rw [tsub_eq_zero_of_le (le_min (le_max_left _ _) h), tsub_eq_zero_of_le h]
      · simp only [w, min_eq_right (h.le.trans (le_max_left _ _))]
    have hwP : ∀ a, w a - P a = c⁻¹ * (Q a - c * P a) := fun a => by
      rcases le_or_gt (c⁻¹ * Q a) (P a) with h | h
      · rw [tsub_eq_zero_of_le ((min_le_left _ _).trans (max_le le_rfl h)),
          tsub_eq_zero_of_le (hmul_inv (Q a) ▸ mul_le_mul_right h c), mul_zero]
      · have hwa : w a = c⁻¹ * Q a :=
          le_antisymm ((min_le_left _ _).trans (max_le h.le le_rfl)) (hlow a)
        rw [hwa, ENNReal.mul_sub (fun _ _ => ENNReal.inv_ne_top.mpr hc0), hinv_mul]
    have hscale (r : ℝ≥0∞) : ∑' a, r * Q a = r := by rw [ENNReal.tsum_mul_left, Q.tsum_coe, mul_one]
    rcases le_total (∑' a, w a) 1 with hM | hM
    · obtain ⟨P', hwP', hP'c⟩ := exists_pmf_between_weights hhigh hM
        (by rw [hscale]; exact hc1) (by rw [hscale]; exact hc_top)
      refine ⟨P', Probability.closeTo_iff_tsum_tsub_le.mpr ?_, hP'c,
        fun a => hmul_inv (Q a) ▸ mul_le_mul_right ((hlow a).trans (hwP' a)) c⟩
      exact (tsum_le_tsum fun a => tsub_le_tsub_left (hwP' a) (P a)).trans
        ((tsum_congr hPw).trans_le hPQ)
    · have hw_top : ∑' a, w a ≠ ⊤ :=
        ne_top_of_le_ne_top hc_top ((tsum_le_tsum hhigh).trans_eq (hscale c))
      obtain ⟨P', hinvP', hP'w⟩ := exists_pmf_between_weights hlow
        (by rw [hscale]; exact ENNReal.inv_le_one.mpr hc1) hM hw_top
      refine ⟨P', (Probability.closeTo_iff_tsum_tsub_le.mpr ?_).symm,
        fun a => (hP'w a).trans (hhigh a), fun a => hmul_inv (Q a) ▸ mul_le_mul_right (hinvP' a) c⟩
      calc ∑' a, (P' a - P a) ≤ ∑' a, (w a - P a) :=
            tsum_le_tsum fun a => tsub_le_tsub_right (hP'w a) (P a)
        _ = c⁻¹ * Probability.PMF.hockeyStick c Q P := by
            rw [tsum_congr hwP, ENNReal.tsum_mul_left]; rfl
        _ ≤ δ := (mul_le_mul_right hQP c⁻¹).trans_eq (hinv_mul δ)
  · rintro ⟨P', hclose, hP'Q, hQP'⟩
    refine ⟨?_, ?_⟩
    · have h1 := (Probability.PMF.hockeyStick_mul_le 1 c P P' Q)
      rw [one_mul, one_mul, (Probability.PMF.hockeyStick_eq_zero_iff c P' Q).mpr hP'Q,
        add_zero] at h1
      exact h1.trans ((Probability.PMF.hockeyStick_one_le_iff_closeTo P P' δ).mpr hclose)
    · have h2 := (Probability.PMF.hockeyStick_mul_le c 1 Q P' P)
      rw [mul_one, (Probability.PMF.hockeyStick_eq_zero_iff c Q P').mpr hQP', zero_add] at h2
      exact h2.trans (mul_le_mul_right
        ((Probability.PMF.hockeyStick_one_le_iff_closeTo P' P δ).mpr hclose.symm) c)

/-- Symmetric forward corollary of `hockeyStick_le_iff_exists_closeTo`: symmetric
`(ε, δ)`-indistinguishability for `0 ≤ ε` yields a distribution `P'` within TV distance `δ` of `P`
that is `(ε, 0)`-indistinguishable from `Q`. -/
theorem exists_closeTo_of_hockeyStick_le (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hPQ : Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) P Q ≤ δ)
    (hQP : Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) Q P ≤ δ) :
    ∃ P' : PMF α, Probability.CloseTo P P' δ ∧
      (∀ a, P' a ≤ ENNReal.ofReal (Real.exp ε) * Q a) ∧
      (∀ a, Q a ≤ ENNReal.ofReal (Real.exp ε) * P' a) :=
  (hockeyStick_le_iff_exists_closeTo P Q hε δ).mp
    ⟨hPQ, hQP.trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)))⟩

/-! ### `ε = 0` total-variation specialization -/

/-- Total-variation (`ε = 0`) specialization of `hockeyStick_le_iff_exists_mixture`: for `δ ≤ 1`,
`CloseTo P Q δ` holds if and only if `P` and `Q` share a common `(1 - δ)` mixture component `P₀`. -/
theorem closeTo_iff_exists_mixture (P Q : PMF α) {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    Probability.CloseTo P Q δ ↔
      ∃ P₀ P₁ Q₁ : PMF α,
        (∀ a, P a = (1 - δ) * P₀ a + δ * P₁ a) ∧
        (∀ a, Q a = (1 - δ) * P₀ a + δ * Q₁ a) := by
  have hhs : Probability.CloseTo P Q δ ↔
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp 0)) P Q ≤ δ ∧
        Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp 0)) Q P ≤ δ := by
    rw [Real.exp_zero, ENNReal.ofReal_one, Probability.PMF.hockeyStick_one_comm Q P, and_self,
      Probability.PMF.hockeyStick_one_le_iff_closeTo]
  rw [hhs, hockeyStick_le_iff_exists_mixture P Q le_rfl hδ]
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul]
  constructor
  · rintro ⟨P₀, Q₀, P₁, Q₁, hP, hQ, hPQ, hQP⟩
    have hEq : Q₀ = P₀ := PMF.ext fun a => le_antisymm (hQP a) (hPQ a)
    exact ⟨P₀, P₁, Q₁, hP, hEq ▸ hQ⟩
  · rintro ⟨P₀, P₁, Q₁, hP, hQ⟩
    exact ⟨P₀, P₀, P₁, Q₁, hP, hQ, fun _ => le_rfl, fun _ => le_rfl⟩

/-! ### Mechanism-level wrappers -/

namespace DifferentiallyPrivate

variable {D R : Type*}

/-- Setting `ε = 0` in approximate differential privacy is equivalent to statistical closeness
`CloseTo (M x) (M y) δ` on adjacent datasets [Vadhan2016, §1.6, p. 9]. -/
theorem zero_iff_closeTo {Adj : D → D → Prop} {M : D → PMF R} {δ : ℝ≥0∞} :
    DifferentiallyPrivate Adj M 0 δ ↔
      ∀ ⦃x y⦄, Adj x y → Probability.CloseTo (M x) (M y) δ := by
  simp only [DifferentiallyPrivate, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    Probability.CloseTo]

/-- Mechanism-level mixture characterization: under symmetric adjacency, `0 ≤ ε`, and `δ ≤ 1`,
`M` is `(ε, δ)`-differentially private if and only if adjacent output laws decompose as
`(1 - δ)`-mixtures with `(ε, 0)`-indistinguishable core components. -/
theorem iff_exists_mixture {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y → ∃ P₀ Q₀ P₁ Q₁ : PMF R,
        (∀ r, M x r = (1 - δ) * P₀ r + δ * P₁ r) ∧
        (∀ r, M y r = (1 - δ) * Q₀ r + δ * Q₁ r) ∧
        (∀ r, P₀ r ≤ ENNReal.ofReal (Real.exp ε) * Q₀ r) ∧
        (∀ r, Q₀ r ≤ ENNReal.ofReal (Real.exp ε) * P₀ r) := by
  rw [iff_hockeyStick_le]
  exact ⟨fun h x y hxy => (hockeyStick_le_iff_exists_mixture (M x) (M y) hε hδ).mp
      ⟨h hxy, h (hAdj hxy)⟩,
    fun h x y hxy => ((hockeyStick_le_iff_exists_mixture (M x) (M y) hε hδ).mpr (h hxy)).1⟩

/-- Mechanism-level smoothed-DP characterization [Vadhan2016, §1.6, Lemma 1.5]: under symmetric
adjacency, `0 ≤ ε`, and `δ < 1`, `M` is `(ε, δ)`-differentially private if and only if for every
adjacent pair `x, y`, there exist randomized-event couplings `J₁, J₂ : PMF (Bool × R)` with
second marginals `M x, M y`, event probabilities at least `1 - δ`, and `(ε, 0)`-indistinguishable
conditioned laws given `true`. -/
theorem iff_exists_smoothed {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : δ < 1) :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y⦄, Adj x y → ∃ J₁ J₂ : PMF (Bool × R),
        J₁.map Prod.snd = M x ∧ J₂.map Prod.snd = M y ∧
        1 - δ ≤ (J₁.map Prod.fst) true ∧ 1 - δ ≤ (J₂.map Prod.fst) true ∧
        (∀ r, Probability.PMF.conditionalSnd J₁ true r ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₂ true r) ∧
        (∀ r, Probability.PMF.conditionalSnd J₂ true r ≤
          ENNReal.ofReal (Real.exp ε) * Probability.PMF.conditionalSnd J₁ true r) := by
  rw [iff_hockeyStick_le]
  exact ⟨fun h x y hxy => (hockeyStick_le_iff_exists_smoothed (M x) (M y) hε hδ).mp
      ⟨h hxy, h (hAdj hxy)⟩,
    fun h x y hxy => ((hockeyStick_le_iff_exists_smoothed (M x) (M y) hε hδ).mpr (h hxy)).1⟩

/-- Mechanism-level single-`δ`-TV-close corollary: if `M` is `(ε, δ)`-differentially private with
`0 ≤ ε`, then for any mutually adjacent datasets `x, y`, there exists `P' : PMF R` within total
variation distance `δ` of `M x` and `(ε, 0)`-indistinguishable from `M y`. -/
theorem exists_closeTo {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε)
    {x y : D} (hxy : Adj x y) (hyx : Adj y x) :
    ∃ P' : PMF R, Probability.CloseTo (M x) P' δ ∧
      (∀ r, P' r ≤ ENNReal.ofReal (Real.exp ε) * M y r) ∧
      (∀ r, M y r ≤ ENNReal.ofReal (Real.exp ε) * P' r) :=
  exists_closeTo_of_hockeyStick_le (M x) (M y) hε
    (iff_hockeyStick_le.mp hM hxy) (iff_hockeyStick_le.mp hM hyx)

end DifferentiallyPrivate

end Cslib.Privacy
