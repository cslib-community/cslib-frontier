/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Probability.Uniform
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Probability.PMF
import Mathlib.Tactic.Linarith

/-!
# Shared lemmas for residuosity-to-factoring reductions

Group-independent steps shared across reductions from decisional residuosity assumptions
(decisional composite residuosity, quadratic residuosity, and higher residuosity) to integer
factoring (`ModulusFactoringHard`):

* `Cslib.Crypto.nat_pow_mod_eq_one_iff_zmod` and `Cslib.Crypto.val_pow_mod_eq_one_iff`: bridge
  between `Nat` modular exponentiation `y ^ t % M = 1` and `(y : ZMod M) ^ t = 1` (or `u ^ t = 1`
  for a unit `u : (ZMod M)ˣ`) when `1 < M`.
* `Cslib.Crypto.two_mul_succProbability_uniform_factorTest_le`: if a Boolean factoring-based test
  on a uniform challenge `a : α d` accepts iff the candidate pair is a nontrivial factorization of
  `modulus d` and a predicate `P d a` holds for at most half of `α d`, then twice its acceptance
  probability is at most the factoring success probability.
* `Cslib.Crypto.Game.succProbability_le_two_mul_advantage`: if twice the success probability of
  `game₂` is at most that of `game₁`, then the success probability of `game₁` is at most twice
  `Game.advantage game₁ game₂`.
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal ENNReal

/-- For `1 < M`, `y ^ t % M = 1` if and only if `(y : ZMod M) ^ t = 1`. -/
theorem nat_pow_mod_eq_one_iff_zmod {M y t : ℕ} [Fact (1 < M)] :
    y ^ t % M = 1 ↔ (y : ZMod M) ^ t = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod]
  refine ⟨fun h => by rw [h, Nat.cast_one], fun h => ?_⟩
  simpa only [ZMod.val_natCast, Nat.mod_mod, ZMod.val_one] using congrArg ZMod.val h

/-- For `1 < M` and a unit `u : (ZMod M)ˣ`, `(u : ZMod M).val ^ t % M = 1` if and only if
`u ^ t = 1`. -/
theorem val_pow_mod_eq_one_iff {M : ℕ} [Fact (1 < M)] (u : (ZMod M)ˣ) (t : ℕ) :
    (u : ZMod M).val ^ t % M = 1 ↔ u ^ t = 1 := by
  rw [nat_pow_mod_eq_one_iff_zmod, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_one, ← Units.ext_iff]

private theorem two_mul_tsum_uniform_factorTest_le {α : Type*} [Fintype α] [Nonempty α]
    (N : ℕ) (dist : PMF (ℕ × ℕ)) (test : α → ℕ × ℕ → Bool)
    (P : α → Prop) [DecidablePred P]
    (htest : ∀ a ab, test a ab = decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N ∧ P a))
    (hcard : 2 * (Finset.univ.filter fun a : α => P a).card ≤ Fintype.card α) :
    (2 : ℝ≥0∞) * (∑' a : α, (PMF.uniformOfFintype α) a *
        ∑' ab : ℕ × ℕ, dist ab * if test a ab = true then 1 else 0) ≤
      ∑' ab : ℕ × ℕ, dist ab * if decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N) = true
        then 1 else 0 := by
  have hswap : (2 : ℝ≥0∞) * (∑' a : α, (PMF.uniformOfFintype α) a *
        ∑' ab : ℕ × ℕ, dist ab * if test a ab = true then 1 else 0) =
      ∑' ab : ℕ × ℕ, dist ab * ((2 : ℝ≥0∞) * ∑' a : α, (PMF.uniformOfFintype α) a *
        if test a ab = true then 1 else 0) := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ab => tsum_congr fun a => by ring
  rw [hswap]
  refine tsum_le_tsum fun ab => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hfac : 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N
  · simp only [htest, hfac.1, hfac.2.1, hfac.2.2, true_and, decide_eq_true_eq, ↓reduceIte]
    rw [tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hcard_le :
        (2 : ℝ≥0∞) * ((Finset.univ.filter fun a : α => P a).card : ℝ≥0∞) ≤
          (Fintype.card α : ℝ≥0∞) := by
      exact_mod_cast hcard
    calc (2 : ℝ≥0∞) * ((Finset.univ.filter fun a : α => P a).card : ℝ≥0∞) *
          (Fintype.card α : ℝ≥0∞)⁻¹
        ≤ (Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by gcongr
      _ ≤ 1 := ENNReal.mul_inv_le_one _
  · have hf : ∀ a : α, test a ab = false := fun a => by
      rw [htest]
      exact decide_eq_false fun h => hfac ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hf, hfac]

/-- If, for every descriptor `d` in `(setup n).support`, a Boolean test `test d a ab` on a uniform
challenge `a : α d` and candidate factors `ab` accepts iff `ab` is a nontrivial factorization of
`modulus d` and `P d a` holds, where `P d` holds for at most half of `α d`, then twice the success
probability of the uniform-challenge reduction is at most the factoring success probability of `F`.
-/
theorem two_mul_succProbability_uniform_factorTest_le
    {D : Type*} {α : D → Type*} [∀ d, Fintype (α d)] [∀ d, Nonempty (α d)]
    (setup : ℕ → PMF D) (modulus : D → ℕ) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (test : ∀ d, α d → ℕ × ℕ → Bool)
    (P : ∀ d, α d → Prop) [∀ d, DecidablePred (P d)]
    (htest : ∀ d ∈ (setup n).support, ∀ (a : α d) (ab : ℕ × ℕ),
      test d a ab = decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = modulus d ∧ P d a))
    (hcard : ∀ d ∈ (setup n).support,
      2 * (Finset.univ.filter fun a : α d => P d a).card ≤ Fintype.card (α d)) :
    2 * Game.succProbability ((setup n).bind fun d =>
        (PMF.uniformOfFintype (α d)).bind fun a =>
          (ProbComp.eval (F n (modulus d))).bind fun ab => PMF.pure (test d a ab)) ≤
      Game.succProbability (modulusFactoringGame (fun k => (setup k).map modulus) F n) := by
  rw [Game.succProbability, Game.succProbability, ← ENNReal.toNNReal_ofNat 2,
    ← ENNReal.toNNReal_mul]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  unfold modulusFactoringGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
    PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d => ?_
  by_cases h0 : setup n d = 0
  · simp [h0]
  · rw [mul_left_comm (2 : ℝ≥0∞)]
    exact mul_le_mul_of_nonneg_left
      (two_mul_tsum_uniform_factorTest_le (modulus d) (ProbComp.eval (F n (modulus d)))
        (test d) (P d) (htest d h0) (hcard d h0))
      zero_le

/-- If twice the success probability of `game₂` is at most that of `game₁`, then the success
probability of `game₁` is at most twice `Game.advantage game₁ game₂`. -/
theorem Game.succProbability_le_two_mul_advantage {game₁ game₂ : Game}
    (h : 2 * Game.succProbability game₂ ≤ Game.succProbability game₁) :
    Game.succProbability game₁ ≤ 2 * Game.advantage game₁ game₂ := by
  rw [Game.advantage, NNReal.nndist_eq]
  set p := Game.succProbability game₁
  set q := Game.succProbability game₂
  have hle : q ≤ p := le_trans
    (by simpa using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2) zero_le) h
  refine (NNReal.coe_le_coe.mp ?_).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
  rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_sub hle]
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at h
  linarith

end Cslib.Crypto
