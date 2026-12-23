/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Contraction
public import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Estimates
import CslibFrontier.Foundations.CryptoNotes.Probability.Bernoulli
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two channels on a uniform bit

These are the two numerical cases in the proof of Lemma 3.6. In each, one outcome of the channel
arises from both values of
the bit, and merging these two sources loses a constant fraction of the relative entropy. The paper
bounds the loss by its
second derivative, and here it is bounded by the log-sum inequality with a remainder.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open Law _root_.Real Cslib.CryptoNotes.Real
open Cslib.Probability (binaryKL binaryKL_eq_mul_log binaryKL_nonneg)

/-- The divergence of a `p`-coin from a `q`-coin is the binary divergence. -/
private theorem klDiv_coin {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    klDiv (coin p) (coin q) = binaryKL p q := by
  rw [binaryKL_eq_mul_log q0 q1]
  simp [klDiv_eq_sum, mass_coin p0 p1, mass_coin q0.le q1.le]

private theorem term_bounds {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 < q) :
    p - q ≤ p * log (p / q) ∧ p * log (p / q) ≤ p * (p / q - 1) := by
  rcases p0.eq_or_lt with rfl | p0
  · simpa using q0.le
  refine ⟨?_, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p0 q0)) p0.le⟩
  have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos p0 q0)) p0.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ p0.ne'] at this

/-- The binary divergence is at most the binary `χ²` divergence. -/
private theorem binaryKL_le_sq_div {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    binaryKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  rw [binaryKL_eq_mul_log q0 q1]
  have := q0.ne'
  have := (sub_pos.2 q1).ne'
  refine (add_le_add (term_bounds p0 q0).2 (term_bounds (sub_nonneg.2 p1) (sub_pos.2
      q1)).2).trans_eq ?_
  field_simp
  ring

/-- The function `x log (x / u)` lies above its tangent at `u` by a quadratic margin. -/
theorem tangent_add_sq_le_mul_log {x u M : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hxM : x + u ≤ M) (huM : 2
    * u ≤ M) :
    x - u + (x - u) ^ 2 / M ≤ x * log x - x * log u := by
  have := hu.ne'
  obtain rfl | pos := hx.eq_or_lt
  · have : (0 - u) ^ 2 / M ≤ u := (div_le_iff₀ (by linarith)).2 (by nlinarith)
    linarith
  have := pos.ne'
  rw [← mul_sub, ← log_div pos.ne' hu.ne']
  obtain small | large := le_total x u
  · calc _ ≤ x - u + (x - u) ^ 2 / (2 * u) := by gcongr
      _ = x * ((x / u - (x / u)⁻¹) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sub_inv_div_two_le_log (div_pos pos hu) ((div_le_one
          hu).2 small)) hx
  · have := (add_pos pos hu).ne'
    have bound := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div hu).2 large))
    rw [add_sub_cancel, show x / u - 1 + 2 = (x + u) / u by field_simp; ring] at bound
    calc _ ≤ x - u + (x - u) ^ 2 / (x + u) := by gcongr
      _ = x * (2 * (x / u - 1) / ((x + u) / u)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hx

/-- One outcome has probability `a q`, against `a / 2` for a uniform bit, and another has
probability `c` in both cases.
Merging them loses a constant times the relative entropy of the bit. -/
theorem merging_loses {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (a * q + c) * log ((a * q + c) / (a * (1 / 2) + c)) + a * c ^ 2 / ((a + 2 * c) * (2 * a + 3
        * c)) * binaryKL q (1 / 2) ≤
      a * (q * log (q / (1 / 2))) := by
  have total : 0 < a * (1 / 2) + c := by positivity
  have hu : 0 < (a * q + c) / (a * (1 / 2) + c) := by positivity
  have below : (a * q + c) / (a * (1 / 2) + c) ≤ (a * 1 + c) / (a * (1 / 2) + c) := by gcongr
  have two : (a * 1 + c) / (a * (1 / 2) + c) ≤ 2 := (div_le_iff₀ total).2 (by linarith)
  have mean := mul_div_cancel₀ (a * q + c) total.ne'
  have margin : a * c ^ 2 / ((a + 2 * c) * (2 * a + 3 * c)) * binaryKL q (1 / 2) ≤
      a / 2 * ((2 * q - (a * q + c) / (a * (1 / 2) + c)) ^ 2 / (2 + (a * 1 + c) / (a * (1 / 2)
          + c))) := by
    refine (mul_le_mul_of_nonneg_left (binaryKL_le_sq_div q0 q1 (by
        norm_num) (by norm_num)) (by positivity)).trans_eq ?_
    field_simp
    ring
  generalize (a * q + c) / (a * (1 / 2) + c) = u at *
  generalize (a * 1 + c) / (a * (1 / 2) + c) = u₁ at *
  have first := tangent_add_sq_le_mul_log (x := 2 * q) (M :=
      2 + u₁) (by linarith) hu (by linarith) (by linarith)
  have second := log_le_sub_one_of_pos hu
  rw [show q / (1 / 2) = 2 * q by ring]
  linarith [mul_le_mul_of_nonneg_left first ha.le, mul_le_mul_of_nonneg_left second hc.le]

/-- For a channel on a uniform bit, it is enough to try all coins as inputs. -/
theorem contracts_of_coins {Z : Type} {T : Bool → Law Z} {η : ℝ}
    (h : ∀ q, 0 ≤ q → q ≤ 1 → klDiv ((coin q).bind T) ((coin (1 / 2)).bind T) ≤ η
        * binaryKL q (1 / 2)) :
    Contracts (unif Bool) T η 0 := by
  intro Q _
  obtain ⟨q, q0, q1, rfl⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ Q = coin q := ⟨_, Q.pr_nonneg _, Q.pr_le_one _,
      Q.map_eq_coin id⟩
  rw [← coin_half, klDiv_coin q0 q1 (by norm_num) (by norm_num), add_zero]
  exact h q q0 q1

/-- The paper's `p`. With `1/2` in its place, both channels below would contract by `1/2` for
reasons of convexity alone. -/
def bias : ℝ := 53 / 100

theorem ex_coin_bias (φ : Bool → ℝ) : (coin bias).ex φ = 53 / 100 * φ true + (1 - 53 / 100)
    * φ false :=
  ex_coin (p := 53 / 100) (by norm_num) (by norm_num) φ

/-- The channel that keeps a one with probability `p` contracts by `1/2`. -/
theorem contracts_and_coin : Contracts (unif Bool) (fun b =>
    (coin bias).map (b && ·)) (1 / 2) 0 := by
  have output {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : ((coin q).bind fun b =>
      (coin bias).map (b && ·)) = coin (53 / 100 * q) :=
    Law.ext' fun φ => by
      rw [ex_coin (p := 53 / 100 * q) (by linarith) (by linarith)]
      simp only [ex_bind, ex_map, ex_coin q0 q1, ex_coin_bias, Bool.true_and, Bool.false_and]
      ring
  refine contracts_of_coins fun q q0 q1 => ?_
  have loss := merging_loses (a := 53 / 100) (c := 47 / 100) (q :=
      1 - q) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have nonneg := binaryKL_nonneg (p := 1 / 2) ⟨q0, q1⟩ ⟨by norm_num, by norm_num⟩
  have zero (q : ℝ) : 1 - 53 / 100 * q = 53 / 100 * (1 - q) + 47 / 100 := by ring
  rw [output q0 q1, output (by
      norm_num) (by norm_num), klDiv_coin (by linarith) (by linarith) (by norm_num) (by norm_num)]
  simp only [binaryKL_eq_mul_log (p := 1 / 2) (by norm_num) (by norm_num),
    binaryKL_eq_mul_log (p := 53 / 100 * (1 / 2)) (by norm_num) (by norm_num), zero, sub_sub_cancel,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    mul_div_mul_left _ _ (show (53 / 100 : ℝ) ≠ 0 by norm_num)] at loss nonneg ⊢
  linarith

/-- The channel that erases a zero with probability `1/2` and a one with probability `p` contracts
by a little less than `1/2`. -/
theorem contracts_biased_erase :
    Contracts (unif Bool) (fun b =>
        (coin (if b then bias else 1 / 2)).map fun erase => if erase then none else some b)
      (1 / 2 - 1 / 300) 0 := by
  have output {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (z : Option Bool) :
      ((coin q).bind fun b =>
          (coin (if b then bias else 1 / 2)).map fun erase =>
          if erase then none else some b).mass z =
        match z with
        | none => 3 / 100 * q + 1 / 2
        | some true => 47 / 100 * q
        | some false => 1 / 2 * (1 - q) := by
    simp only [mass, pr, ex_bind, ex_map, ex_coin q0 q1, ite_true, Bool.false_eq_true, ite_false,
        ex_coin_bias,
      ex_coin (p := 1 / 2) (by norm_num) (by norm_num)]
    rcases z with _ | _ | _ <;> simp <;> ring
  refine contracts_of_coins fun q q0 q1 => ?_
  have loss := merging_loses (a := 3 / 100) (c := 1 / 2) (by norm_num) (by norm_num) q0 q1
  have nonneg := binaryKL_nonneg (p := 1 / 2) ⟨q0, q1⟩ ⟨by norm_num, by norm_num⟩
  simp only [klDiv_eq_sum, Fintype.sum_option, Fintype.sum_bool, output q0 q1, output (q :=
      1 / 2) (by norm_num) (by norm_num)]
  simp only [binaryKL_eq_mul_log (p := 1 / 2) (by norm_num) (by norm_num),
    mul_div_mul_left _ _ (show (47 / 100 : ℝ) ≠ 0 by norm_num),
    mul_div_mul_left _ _ (show (1 / 2 : ℝ) ≠ 0 by norm_num)] at loss nonneg ⊢
  linarith

end MonotoneMatching.Removal

end Cslib.CryptoNotes
