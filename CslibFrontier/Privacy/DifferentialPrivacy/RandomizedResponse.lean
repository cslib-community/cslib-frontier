/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Renyi
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing

/-!
# Randomized response

Randomized response [DworkRoth2014, §3.2] is a survey protocol for a yes/no question. The
respondent flips a coin. On tails they answer truthfully; on heads they flip a second coin and
answer "Yes" on heads and "No" on tails. `randomizedResponse truth` is this protocol as a
`ProbComp Bool` program over fair coins, with `true` for "Yes" and for a truthful answer. The
privacy statements apply `DifferentiallyPrivate` to its output law
`ProbComp.eval (randomizedResponse truth)`: the protocol is a finite program, and only its
semantics is a `PMF`.

For a general truthful probability `p ∈ [0, 1]`, `randomizedResponseLaw p truth` is the discrete
output distribution that outputs `truth` with probability `p` and `!truth` with probability `1 - p`
[Mironov2017, §VI-A]. For `p = 3 / 4` it coincides with `ProbComp.eval (randomizedResponse truth)`
(`eval_randomizedResponse_eq_randomizedResponseLaw`). For every `p ∈ (0, 1)` and every finite
order `1 < α`, `randomizedResponseLaw p` satisfies
`(α, log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1))`-Rényi differential
privacy (`renyiDifferentiallyPrivate_randomizedResponseLaw`, tight by
`renyiDifferentiallyPrivate_randomizedResponseLaw_iff`, and for any binary predicate `f : D → Bool`
by `renyiDifferentiallyPrivate_randomizedResponseLaw_comp`) [Mironov2017, Proposition 5].

The fair-coin protocol agrees with the truth with probability `3/4`
(`eval_randomizedResponse_apply`), so it is `(ln 3, 0)`-differentially private for a single
respondent (`differentiallyPrivate_randomizedResponse`) [DworkRoth2014, Claim 3.5], and `ln 3` is
optimal (`differentiallyPrivate_randomizedResponse_iff`). Specializing `p = 3 / 4` gives the
order-`α` Rényi differential privacy bound `renyiDifferentiallyPrivate_randomizedResponse`.

`randomizedResponseSurvey x` lets each of `n` respondents answer independently. It is
`(ln 3, 0)`-private for Hamming adjacency (`differentiallyPrivate_randomizedResponseSurvey`), and
satisfies the same order-`α` Rényi differential privacy bound
(`renyiDifferentiallyPrivate_randomizedResponseSurvey`). The expected number of "Yes" answers is
`n / 4 + (number of true "Yes") / 2` (`sum_eval_randomizedResponseSurvey_mul_card`), so twice the
fraction of "Yes" answers minus `1/2` is an unbiased estimator of the true fraction
(`sum_eval_randomizedResponseSurvey_mul_estimator`) [DworkRoth2014, §2.3].

## Main definitions

* `Cslib.Privacy.randomizedResponseLaw`: output distribution of binary randomized response with
  truthful probability `p ∈ [0, 1]` [Mironov2017, §VI-A].
* `Cslib.Privacy.randomizedResponse`: one respondent's two-fair-coin randomized response
  (`p = 3 / 4`).
* `Cslib.Privacy.randomizedResponseSurvey`: `n` independent respondents.

## Main results

* `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseLaw`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseLaw_iff`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseLaw_comp`: exact order-`α` (`1 < α`)
  Rényi differential privacy for arbitrary truthful probability `p ∈ (0, 1)`
  [Mironov2017, Proposition 5].
* `Cslib.Privacy.differentiallyPrivate_randomizedResponse`,
  `Cslib.Privacy.differentiallyPrivate_randomizedResponse_iff`: the two-fair-coin protocol is
  exactly `(ln 3, 0)`-private [DworkRoth2014, Claim 3.5].
* `Cslib.Privacy.differentiallyPrivate_randomizedResponseSurvey`: the survey is
  `(ln 3, 0)`-private for Hamming adjacency.
* `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponse`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseSurvey`: `p = 3 / 4` specialization of
  order-`α` Rényi differential privacy [Mironov2017, Proposition 5].
* `Cslib.Privacy.sum_eval_randomizedResponseSurvey_mul_estimator`: the unbiased estimator.

## References

* [DworkRoth2014]
* [Mironov2017]
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

/-- Binary randomized response with truthful probability `p ∈ [0, 1]` [Mironov2017, §VI-A]:
outputs `truth` with probability `p` and `!truth` with probability `1 - p`. -/
noncomputable def randomizedResponseLaw (p : I) (truth : Bool) : PMF Bool :=
  (Probability.PMF.coin p).map fun truthful => if truthful then truth else !truth

/-- Binary randomized response with truthful probability `p` agrees with `truth` with probability
`p` and flips it with probability `1 - p`. -/
theorem randomizedResponseLaw_apply (p : I) (truth answer : Bool) :
    randomizedResponseLaw p truth answer =
      if answer = truth then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  simp only [randomizedResponseLaw, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Probability.PMF.coin_apply, ite_true, Bool.false_eq_true, ite_false]
  cases truth <;> cases answer <;> simp

/-- Randomized response [DworkRoth2014, §3.2]: flip a coin; on tails (`truthful = true`) answer
truthfully, and on heads answer with a second fair coin. -/
noncomputable def randomizedResponse (truth : Bool) : ProbComp Bool := do
  let truthful ← ProbComp.uniform Bool
  if truthful then return truth else ProbComp.uniform Bool

/-- Randomized response agrees with the truth with probability `3/4`. -/
theorem eval_randomizedResponse_apply (truth answer : Bool) :
    ProbComp.eval (randomizedResponse truth) answer = if answer = truth then 3 / 4 else 1 / 4 := by
  simp only [randomizedResponse, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply,
    tsum_fintype, Fintype.sum_bool, Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    ite_true, Bool.false_eq_true, ite_false, ProbComp.eval_pure, PMF.pure_apply]
  have h1 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have h3 : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ = 3 / 4 := by
    ennreal_to_real
    norm_num
  cases truth <;> cases answer <;> simp [h1, h3]

/-- The two-fair-coin protocol `randomizedResponse` has output law
`randomizedResponseLaw (3 / 4)`. -/
theorem eval_randomizedResponse_eq_randomizedResponseLaw (truth : Bool) :
    ProbComp.eval (randomizedResponse truth) =
      randomizedResponseLaw ⟨3 / 4, by norm_num, by norm_num⟩ truth := by
  ext answer
  rw [eval_randomizedResponse_apply, randomizedResponseLaw_apply]
  split_ifs <;> ennreal_to_real
  norm_num

/-- Randomized response is `(ln 3, 0)`-differentially private for a single respondent, whose
datum may change arbitrarily [DworkRoth2014, Claim 3.5]. -/
theorem differentiallyPrivate_randomizedResponse :
    DifferentiallyPrivate (fun _ _ => True) (fun truth => ProbComp.eval (randomizedResponse truth))
      (Real.log 3) 0 := by
  refine DifferentiallyPrivate.of_apply_le fun x y _ r => ?_
  rw [Real.exp_log (by norm_num), ENNReal.ofReal_ofNat, eval_randomizedResponse_apply,
    eval_randomizedResponse_apply]
  split_ifs <;> ennreal_to_real <;> norm_num

/-- `ln 3` is optimal: randomized response is `(ε, 0)`-differentially private exactly when
`ln 3 ≤ ε`. -/
theorem differentiallyPrivate_randomizedResponse_iff {ε : ℝ} :
    DifferentiallyPrivate (fun _ _ => True) (fun truth => ProbComp.eval (randomizedResponse truth))
      ε 0 ↔ Real.log 3 ≤ ε := by
  refine ⟨fun h => ?_, fun h => differentiallyPrivate_randomizedResponse.mono h le_rfl⟩
  have key := DifferentiallyPrivate.iff_apply_le.mp h (x := true) (y := false) trivial true
  simp only [eval_randomizedResponse_apply, ite_true, Bool.true_eq_false, ite_false] at key
  ennreal_to_real at key
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

/-- The survey in which each of `n` respondents independently applies randomized response to
their own answer. -/
noncomputable def randomizedResponseSurvey {n : ℕ} (x : Fin n → Bool) : ProbComp (Fin n → Bool) :=
  OracleComp.pi fun i => randomizedResponse (x i)

/-- The survey's answers are independent randomized responses. -/
theorem eval_randomizedResponseSurvey {n : ℕ} (x : Fin n → Bool) :
    ProbComp.eval (randomizedResponseSurvey x) =
      Probability.PMF.pi fun i => ProbComp.eval (randomizedResponse (x i)) :=
  ProbComp.eval_pi _

/-- The randomized-response survey is `(ln 3, 0)`-differentially private for Hamming
adjacency. -/
theorem differentiallyPrivate_randomizedResponseSurvey (n : ℕ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x)) (Real.log 3) 0 := by
  simp only [eval_randomizedResponseSurvey]
  exact DifferentiallyPrivate.pi (M := fun _ truth => ProbComp.eval (randomizedResponse truth))
    (Real.log_nonneg (by norm_num)) fun _ => differentiallyPrivate_randomizedResponse

private lemma ofReal_mul_div_rpow_sub_one {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal a * (ENNReal.ofReal a / ENNReal.ofReal b) ^ (α - 1) =
      ENNReal.ofReal (a ^ α * b ^ (1 - α)) := by
  rw [← ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_rpow_of_pos (div_pos ha hb),
    ← ENNReal.ofReal_mul ha.le]
  congr 1
  have hpow : a * a ^ (α - 1) = a ^ α := by
    simpa only [Real.rpow_one, add_sub_cancel] using (Real.rpow_add ha 1 (α - 1)).symm
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le,
    show -(α - 1) = 1 - α by ring, ← mul_assoc, hpow]

private theorem renyiMoment_randomizedResponseLaw_ne {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℝ} {x y : Bool} (hxy : x ≠ y) :
    Probability.renyiMoment α (randomizedResponseLaw p x) (randomizedResponseLaw p y) =
      ENNReal.ofReal ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) := by
  have hq0 : 0 < (1 : ℝ) - p := sub_pos.mpr hp1
  have h1 := ofReal_mul_div_rpow_sub_one (α := α) hp0 hq0
  have h2 := ofReal_mul_div_rpow_sub_one (α := α) hq0 hp0
  have hnn1 : 0 ≤ (p : ℝ) ^ α * (1 - p) ^ (1 - α) := by positivity
  have hnn2 : 0 ≤ (1 - p : ℝ) ^ α * (p : ℝ) ^ (1 - α) := by positivity
  rw [Probability.renyiMoment, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> try exact absurd rfl hxy
  · simp only [randomizedResponseLaw_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      h1, h2]
    rw [← ENNReal.ofReal_add hnn2 hnn1]
    exact congrArg ENNReal.ofReal (add_comm _ _)
  · simp only [randomizedResponseLaw_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      h1, h2]
    rw [← ENNReal.ofReal_add hnn1 hnn2]

/-- Binary randomized response with truthful probability `p ∈ (0, 1)` satisfies
`(α, log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1))`-Rényi differential
privacy for every finite order `1 < α` [Mironov2017, Proposition 5]. -/
theorem renyiDifferentiallyPrivate_randomizedResponseLaw {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw p) α
      (Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
        (α - 1)) := by
  set M : ℝ := (p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)
  have hM1 : 1 ≤ M := ENNReal.one_le_ofReal.mp <| by
    simpa only [renyiMoment_randomizedResponseLaw_ne hp0 hp1 (by decide : true ≠ false)] using
      Probability.PMF.one_le_renyiMoment hα
        (randomizedResponseLaw p true) (randomizedResponseLaw p false)
  have hε_nn : 0 ≤ Real.log M / (α - 1) := div_nonneg (Real.log_nonneg hM1) (sub_pos.mpr hα).le
  refine ⟨hα, hε_nn, fun x y _ => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [Probability.PMF.renyiDiv_le_ofReal_iff hα _ _ hε_nn,
      renyiMoment_randomizedResponseLaw_ne hp0 hp1 hxy,
      mul_div_cancel₀ _ (sub_pos.mpr hα).ne', Real.exp_log (zero_lt_one.trans_le hM1)]

/-- Exactness of Mironov's binary randomized response RDP bound [Mironov2017, Proposition 5]:
for `p ∈ (0, 1)`, `randomizedResponseLaw p` is `(α, ε)`-Rényi differentially private against
arbitrary bit changes if and only if `1 < α` and
`log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1) ≤ ε`. -/
theorem renyiDifferentiallyPrivate_randomizedResponseLaw_iff {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α ε : ℝ} :
    RenyiDifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw p) α ε ↔
      1 < α ∧
        Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
          (α - 1) ≤ ε := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hα, hε⟩ =>
    (renyiDifferentiallyPrivate_randomizedResponseLaw hp0 hp1 hα).mono hε⟩
  set M : ℝ := (p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)
  have hq0 : 0 < (1 : ℝ) - p := sub_pos.mpr hp1
  have hM0 : 0 < M := by positivity
  have hmom := (Probability.PMF.renyiDiv_le_ofReal_iff h.1 _ _ h.2.1).mp
    (h.2.2 (x := true) (y := false) trivial)
  rw [renyiMoment_randomizedResponseLaw_ne hp0 hp1 (by decide : true ≠ false),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hmom
  rw [div_le_iff₀ (sub_pos.mpr h.1), mul_comm ε (α - 1)]
  exact (Real.log_le_iff_le_exp hM0).mpr hmom

/-- **Mironov's binary randomized response RDP bound** [Mironov2017, Proposition 5]: for any
binary predicate `f : D → Bool`, any adjacency relation `Adj`, any truthful probability
`p ∈ (0, 1)`, and every finite order `1 < α`, applying `randomizedResponseLaw p` to `f` satisfies
`(α, log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1))`-Rényi differential
privacy. -/
theorem renyiDifferentiallyPrivate_randomizedResponseLaw_comp {D : Type*} (Adj : D → D → Prop)
    (f : D → Bool) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate Adj (fun x => randomizedResponseLaw p (f x)) α
      (Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
        (α - 1)) :=
  let h := renyiDifferentiallyPrivate_randomizedResponseLaw hp0 hp1 hα
  ⟨h.1, h.2.1, fun _ _ _ => h.2.2 trivial⟩

/-- The two-fair-coin protocol `randomizedResponse` satisfies
`(α, log ((3 / 4) · 3 ^ (α - 1) + (1 / 4) · 3 ^ (1 - α)) / (α - 1))`-Rényi differential privacy
for every finite order `1 < α` (the `p = 3 / 4` specialization of [Mironov2017, Proposition 5]). -/
theorem renyiDifferentiallyPrivate_randomizedResponse {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (fun truth => ProbComp.eval (randomizedResponse truth)) α
      (Real.log ((3 / 4) * (3 : ℝ) ^ (α - 1) + (1 / 4) * (3 : ℝ) ^ (1 - α)) / (α - 1)) := by
  have h := renyiDifferentiallyPrivate_randomizedResponseLaw
    (p := ⟨3 / 4, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) hα
  have hfun : (fun truth => ProbComp.eval (randomizedResponse truth)) =
      randomizedResponseLaw ⟨3 / 4, by norm_num, by norm_num⟩ :=
    funext eval_randomizedResponse_eq_randomizedResponseLaw
  have hterm1 : ((3 / 4 : ℝ) ^ α) * (1 - 3 / 4 : ℝ) ^ (1 - α) = (3 / 4) * (3 : ℝ) ^ (α - 1) := by
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), add_sub_cancel, Real.rpow_one,
      show (3 : ℝ) ^ α = 3 * (3 : ℝ) ^ (α - 1) by
        simpa only [Real.rpow_one, add_sub_cancel] using
          (Real.rpow_add (by norm_num : (0 : ℝ) < 3) 1 (α - 1))]
    ring
  have hterm2 : (1 - 3 / 4 : ℝ) ^ α * (3 / 4 : ℝ) ^ (1 - α) = (1 / 4) * (3 : ℝ) ^ (1 - α) := by
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), mul_left_comm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), add_sub_cancel, Real.rpow_one]
    ring
  rw [hfun]
  simpa only [Subtype.coe_mk, hterm1, hterm2] using h

/-- The `n`-respondent randomized-response survey satisfies the same order-`α` Rényi differential
privacy bound under `HammingAdjacent` for every `1 < α`. -/
theorem renyiDifferentiallyPrivate_randomizedResponseSurvey (n : ℕ) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x)) α
      (Real.log ((3 / 4) * (3 : ℝ) ^ (α - 1) + (1 / 4) * (3 : ℝ) ^ (1 - α)) / (α - 1)) := by
  simp only [eval_randomizedResponseSurvey]
  exact RenyiDifferentiallyPrivate.pi (M := fun _ truth => ProbComp.eval (randomizedResponse truth))
    hα (renyiDifferentiallyPrivate_randomizedResponse hα).2.1
    fun _ => renyiDifferentiallyPrivate_randomizedResponse hα

/-- The expected number of "Yes" answers is `n / 4 + (number of true "Yes") / 2`
[DworkRoth2014, §2.3]. -/
theorem sum_eval_randomizedResponseSurvey_mul_card {n : ℕ} (x : Fin n → Bool) :
    ∑ answers, (ProbComp.eval (randomizedResponseSurvey x) answers).toReal *
        (Finset.univ.filter fun i => answers i = true).card =
      n / 4 + (Finset.univ.filter fun i => x i = true).card / 2 := by
  have hcard (a : Fin n → Bool) : ((Finset.univ.filter fun i => a i = true).card : ℝ) =
      ∑ i, if a i = true then 1 else 0 := by
    rw [Finset.card_filter]
    push_cast; rfl
  simp only [hcard, eval_randomizedResponseSurvey]
  rw [Probability.PMF.sum_pi_mul_sum (fun i => ProbComp.eval (randomizedResponse (x i)))
    (fun _ b => if b = true then (1 : ℝ) else 0)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero,
    eval_randomizedResponse_apply]
  rw [show (n : ℝ) / 4 + (∑ i, if x i = true then (1 : ℝ) else 0) / 2 =
      ∑ i, (1 / 4 + (if x i = true then (1 : ℝ) else 0) / 2) by sum_ring [Fintype.card_fin]]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> norm_num

/-- The estimator `2 · (fraction of "Yes" answers) - 1/2` is unbiased for the fraction of
respondents whose true answer is "Yes" [DworkRoth2014, §2.3]. -/
theorem sum_eval_randomizedResponseSurvey_mul_estimator {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) :
    ∑ answers, (ProbComp.eval (randomizedResponseSurvey x) answers).toReal *
        (2 * ((Finset.univ.filter fun i => answers i = true).card / n) - 1 / 2) =
      (Finset.univ.filter fun i => x i = true).card / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set μ := ProbComp.eval (randomizedResponseSurvey x)
  calc ∑ answers, (μ answers).toReal *
        (2 * ((Finset.univ.filter fun i => answers i = true).card / n) - 1 / 2)
      = 2 / n * ∑ answers, (μ answers).toReal *
            (Finset.univ.filter fun i => answers i = true).card -
          1 / 2 * ∑ answers, (μ answers).toReal := by sum_ring [mul_sub]
    _ = (Finset.univ.filter fun i => x i = true).card / n := by
        rw [sum_eval_randomizedResponseSurvey_mul_card, Probability.PMF.sum_toReal]
        field_simp
        ring

end Cslib.Privacy
