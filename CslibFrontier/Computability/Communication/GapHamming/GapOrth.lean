/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Amplification
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Computability.Communication.GapHamming.BinomialMass
import CslibFrontier.Computability.Communication.GapHamming.Corruption
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive Communication Lower Bound for Gap Orthogonality

This module defines the partial **Gap Orthogonality** relation `GapOrthRel` and proves the
unrestricted interactive public-coin lower bound `R_{1/3}(GAPORT_n) = Ω(n)`
(`PublicCoin.le_mul_ecomplexity_gapOrth_add`) [Sherstov2012].

Summing the uniform rectangle corruption inequality (`gapOrth_rectangle_corrupted`) over the
accepting leaves of a deterministic protocol and combining it with the uniform YES mass bound
(`uniform_signInner_small_ge`) yields a deterministic distributional-error lower bound at error
`≤ 10⁻⁹`. Amplifying any `1 / 3`-error public-coin protocol for a partial Boolean relation
(`amplify_partial_rel`) and applying Yao's minimax step finishes the proof.

## Main definitions

* `Cslib.Communication.GapOrthRel`: the partial Gap Orthogonality relation with thresholds `a, b`.

## Main results

* `Cslib.Communication.amplify_partial_rel`: error amplification for partial Boolean relations.
* `Cslib.Communication.PublicCoin.le_mul_ecomplexity_gapOrth_add`: `R_{1/3}(GAPORT_n) = Ω(n)`.

## References

* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset MeasureTheory Probability Real
open scoped BigOperators ENNReal

/-- The **Gap Orthogonality relation** on `n`-bit strings with thresholds `a` and `b`: requires
output `true` when `|⟨x, y⟩| ≤ a`, and `false` when `b < |⟨x, y⟩|`. -/
@[expose] def GapOrthRel (n : ℕ) (a b : ℝ) (x y : BitString n) (out : Bool) : Prop :=
  (|(signInner x y : ℝ)| ≤ a → out = true) ∧
  (b < |(signInner x y : ℝ)| → out = false)

/-- Relate uniform YES mass accepted by `p` and NO mass falsely accepted by `p` to the
distributional error `E` of `p` on `GapOrthRel`. -/
private theorem gapOrth_det_yes_no_bounds {n : ℕ}
    (p : Protocol (BitString n) (BitString n) Bool) :
    let ν := PMF.uniformOfFintype (BitString n × BitString n)
    let E := p.distributionalError ν (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
    (ν.toOuterMeasure {q | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8}).toReal ≤
      (∑ q : BitString n × BitString n,
        if p.run q.1 q.2 = true ∧ |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 then (ν q).toReal
        else 0) + E ∧
    (∑ q : BitString n × BitString n,
      if p.run q.1 q.2 = true ∧ Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)| then (ν q).toReal
      else 0) ≤ E := by
  classical
  intro ν E
  have hE_eq : E = ∑ q : BitString n × BitString n,
      if GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) q.1 q.2 (p.run q.1 q.2) then 0
      else (ν q).toReal := PMF.errorProb_eq_sum _ ν p
  refine ⟨?_, ?_⟩
  · rw [PMF.toOuterMeasure_apply_toReal, hE_eq, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    by_cases h1 : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8
    · cases hp : p.run q.1 q.2
      · have hnot : ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) q.1 q.2 false :=
          fun h => Bool.noConfusion (h.1 h1)
        simp [h1, hnot]
      · simp only [Set.mem_ofPred_eq, h1, and_self, ↓reduceIte]
        split_ifs
        · linarith
        · linarith [ENNReal.toReal_nonneg (a := ν q)]
    · simp only [Set.mem_ofPred_eq, h1, and_false, ↓reduceIte, zero_add]
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  · rw [hE_eq]
    refine sum_le_sum fun q _ => ?_
    by_cases hp : p.run q.1 q.2 = true
    · by_cases h2 : Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|
      · have hnot : ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) q.1 q.2 true :=
          fun h => Bool.noConfusion (h.2 h2)
        simp only [hp, h2, and_self, ↓reduceIte, hnot]
        exact le_rfl
      · simp only [hp, h2, and_false, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    · have hpf : p.run q.1 q.2 = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, false_and, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg

/-- Leaf-summed corruption inequality for a deterministic protocol on `GapOrthRel`. -/
private theorem gapOrth_det_error_comb {n : ℕ} (hn : 256 ≤ n)
    (p : Protocol (BitString n) (BitString n) Bool) :
    let ν := PMF.uniformOfFintype (BitString n × BitString n)
    let E := p.distributionalError ν (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
    (1 / 1000000 : ℝ) * ((1 / 256 : ℝ) - E) ≤
      E + (2 : ℝ) ^ p.depth * (2 * Real.exp (-(n : ℝ) / 500000)) := by
  classical
  intro ν E
  set ε : ℝ := 1 / 1000000
  set δ : ℝ := 2 * Real.exp (-(n : ℝ) / 500000)
  let w : BitString n → BitString n → ℝ := fun x y =>
    ε * (if |(signInner x y : ℝ)| ≤ Real.sqrt n / 8 then (ν (x, y)).toReal else 0) -
      (if Real.sqrt n / 4 < |(signInner x y : ℝ)| then (ν (x, y)).toReal else 0)
  have hsum := p.sum_filter_run_le_mul true w (K := δ) fun i _ => by
    have hcorr := gapOrth_rectangle_corrupted hn {x | x ∈ p.leafAlice i} {y | y ∈ p.leafBob i}
    simp only [w, sum_sub_distrib, ← mul_sum]
    linarith
  have hleaves : (#{i | p.leafOutput i = true} : ℝ) * δ ≤ (2 : ℝ) ^ p.depth * δ := by
    have h1 : #{i | p.leafOutput i = true} ≤ 2 ^ p.depth :=
      (card_le_univ _).trans (by simpa using p.leafCount_le_two_pow_depth)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have hw_eq : ∑ q : BitString n × BitString n with p.run q.1 q.2 = true, w q.1 q.2 =
      ε * (∑ q : BitString n × BitString n,
        if p.run q.1 q.2 = true ∧ |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 then (ν q).toReal
        else 0) -
      (∑ q : BitString n × BitString n,
        if p.run q.1 q.2 = true ∧ Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)| then (ν q).toReal
        else 0) := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [w]
    by_cases hp : p.run q.1 q.2 = true <;>
      by_cases h1 : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 <;>
      by_cases h2 : Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)| <;> simp [hp, h1, h2]
  obtain ⟨hyes_split, hno_le_E⟩ := gapOrth_det_yes_no_bounds p
  have h1 := mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr ((uniform_signInner_small_ge hn).trans hyes_split))
    (by norm_num [ε] : (0 : ℝ) ≤ ε)
  linarith [hsum, hleaves, hw_eq, hno_le_E]

/-- Deterministic corruption lower bound for `GapOrthRel n (√n / 8) (√n / 4)` under the uniform
distribution: if a depth-`d` deterministic protocol has distributional error `≤ 10⁻⁹`, then
`n ≤ 500000 * d + 11500000`. -/
private theorem le_of_det_gapOrth_error_le {n : ℕ} (p : Protocol (BitString n) (BitString n) Bool)
    (herr : p.distributionalError (PMF.uniformOfFintype (BitString n × BitString n))
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) ≤ 1 / 1000000000) :
    n ≤ 500000 * p.depth + 11500000 := by
  by_cases hn : n < 256
  · omega
  push Not at hn
  have hcomb := gapOrth_det_error_comb hn p
  have h2e9 : (2 : ℝ) / 1000000000 ≤ (2 : ℝ) ^ (p.depth + 1) * Real.exp (-(n : ℝ) / 500000) := by
    have hpow : (2 : ℝ) ^ p.depth * (2 * Real.exp (-(n : ℝ) / 500000)) =
        (2 : ℝ) ^ (p.depth + 1) * Real.exp (-(n : ℝ) / 500000) := by
      rw [pow_succ]
      ring
    linarith
  have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_le : Real.exp ((n : ℝ) / 500000 - 22) ≤ Real.exp ((p.depth + 1 : ℕ) : ℝ) := by
    real_log [h2e9, h52,
      show ((2 : ℝ) / 1000000000)⁻¹ ≤ (5 / 2 : ℝ) ^ (22 : ℕ) by norm_num,
      show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]]
  cast_linarith [Real.exp_le_exp.mp hexp_le]

/-- Pointwise amplification of a partial relation on a single input `(x, y)` where the relation
reduces to matching a fixed Boolean value `target`. -/
private theorem amplify_partial_rel_const {X Y : Type*} {R : X → Y → Bool → Prop}
    {μ : PublicCoin X Y Bool} {ε : ℝ} (hε : ε ≤ 1 / 2) {x : X} {y : Y} (target : Bool)
    (hrel : ∀ b : Bool, R x y b ↔ target = b) (hpt : μ.errorProb R x y ≤ ε) (r : ℕ) :
    (μ.amplify r).errorProb R x y ≤ (4 * ε * (1 - ε)) ^ r := by
  have hsol_pt : μ.Solves ε (fun _ _ b => target = b) {x} {y} := by
    intro x' hx' y' hy'
    rw [Set.mem_singleton_iff] at hx' hy'
    subst x'
    subst y'
    simpa only [PublicCoin.errorProb, PMF.errorProb, hrel] using hpt
  have hamp := (PublicCoin.Solves.amplify (f := fun _ _ => target) hsol_pt hε r) x rfl y rfl
  simpa only [PublicCoin.errorProb, PMF.errorProb, hrel] using hamp

/-- Amplify any public-coin protocol solving a partial Boolean relation `(P x y → b = true) ∧
(Q x y → b = false)` with error `ε ≤ 1 / 2` to error `(4 ε (1 - ε)) ^ r` at `2 r` times depth. -/
theorem amplify_partial_rel {X Y : Type*} {P Q : X → Y → Prop}
    {μ : PublicCoin X Y Bool} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsol : μ.Solves ε (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) Set.univ Set.univ)
    (r : ℕ) :
    (μ.amplify r).Solves ((4 * ε * (1 - ε)) ^ r)
      (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) Set.univ Set.univ := by
  intro x _ y _
  have hnonneg : 0 ≤ (4 * ε * (1 - ε)) ^ r := by
    have hε0 : 0 ≤ ε := (PublicCoin.errorProb_nonneg (μ := μ)
      (R := fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) (x := x) (y := y)).trans
      (hsol x trivial y trivial)
    exact pow_nonneg (by nlinarith) r
  by_cases hP : P x y
  · by_cases hQ : Q x y
    · have h1 : μ.errorProb (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) x y = 1 := by
        unfold PublicCoin.errorProb PMF.errorProb
        have heq : {p : Protocol X Y Bool |
            ¬((P x y → p.run x y = true) ∧ (Q x y → p.run x y = false))} = Set.univ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rintro ⟨ht, hf⟩
          exact Bool.noConfusion ((ht hP).symm.trans (hf hQ))
        rw [heq, PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one]
      linarith [hsol x trivial y trivial]
    · exact amplify_partial_rel_const hε true (fun b => by simp [hP, hQ, eq_comm])
        (hsol x trivial y trivial) r
  · by_cases hQ : Q x y
    · exact amplify_partial_rel_const hε false (fun b => by simp [hP, hQ, eq_comm])
        (hsol x trivial y trivial) r
    · have h0 : (μ.amplify r).errorProb
          (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) x y = 0 := by
        unfold PublicCoin.errorProb PMF.errorProb
        have heq : {p : Protocol X Y Bool |
            ¬((P x y → p.run x y = true) ∧ (Q x y → p.run x y = false))} = ∅ := by
          ext p
          simp [hP, hQ]
        rw [heq, measure_empty, ENNReal.toReal_zero]
      linarith

/-- Amplification decay bound `(4 * (1 / 3) * (1 - 1 / 3)) ^ (6 * m) ≤ (1 / 2) ^ m`. -/
private theorem amplify_one_third_six_mul_le (m : ℕ) :
    (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * m) ≤ (1 / 2 : ℝ) ^ m := by
  rw [show 4 * (1 / 3 : ℝ) * (1 - 1 / 3) = 8 / 9 by norm_num, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-- **Unrestricted interactive `R_{1/3}(GAPORT_n) = Ω(n)` lower bound** [Sherstov2012]:
`(n : ℕ∞) ≤ 180000000 * R_{1/3}(GAPORT_n) + 11500000`. -/
theorem PublicCoin.le_mul_ecomplexity_gapOrth_add (n : ℕ) :
    (n : ℕ∞) ≤
      180000000 * PublicCoin.ecomplexity (1 / 3)
        (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) Set.univ Set.univ + 11500000 := by
  cases h : PublicCoin.ecomplexity (1 / 3)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe c =>
      obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp h.le
      have hamp_sol := amplify_partial_rel (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hsol 180
      have hamp_depth : (μ.amplify 180).depth ≤ ((2 * 180 * c : ℕ) : ℕ∞) :=
        PublicCoin.depth_amplify_le hdepth 180
      have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 180 ≤ 1 / 1000000000 :=
        (amplify_one_third_six_mul_le 30).trans (by norm_num)
      have hamp_sol' := hamp_sol.mono h89 subset_rfl subset_rfl
      obtain ⟨p, hp_supp, hp_err⟩ := hamp_sol'.exists_distributionalError_le
        (PMF.uniformOfFintype (BitString n × BitString n)) (fun _ _ => ⟨trivial, trivial⟩)
      have hp_depth : p.depth ≤ 360 * c := by
        have h1 : (p.depth : ℕ∞) ≤ ((2 * 180 * c : ℕ) : ℕ∞) :=
          (PublicCoin.depth_le_depth hp_supp).trans hamp_depth
        have h2 : p.depth ≤ 2 * 180 * c := Nat.cast_le.mp h1
        omega
      have hlb := le_of_det_gapOrth_error_le p hp_err
      have hfin : n ≤ 180000000 * c + 11500000 := by omega
      exact_mod_cast hfin

end Cslib.Communication
