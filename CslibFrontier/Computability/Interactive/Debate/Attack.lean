/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Debate
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower bounds on the acceptance of a proposer's attack, one round at a time

The attacks of `CopyChain.lean`, `TwoBlock.lean` and `SignedTwoBlock.lean` bound from below the
probability that the verifier of `Debate.run` accepts, by induction on the rounds left. Each step of
the induction is one round in which the proposer's claim is known and the coin from its side is
uniform, so that the bit of the round is `true` with exactly the claimed probability.

## Main results

* `Cslib.Interactive.Debate.le_evalWith_runFrom_succ`: if a bound `g` on the acceptance
  probability holds after the round for each value of the bit, and an abort in this round is
  accepted at least as often, then the round is worth the mean of `g` under the claimed probability.
* `Cslib.Interactive.Debate.attackBound_step`: one round of a block in which the proposer claims
  `δ` where the true probability is `0`, for the potential of the two-block attacks.
* `Cslib.Interactive.Debate.exists_lie_two_fifths_lt_figure1` and
  `Cslib.Interactive.Debate.natDiv_div_mem_figure1`: the claims of the two-block attacks at the
  constants of Figure 1, and the bound above `2 / 5` that they give.
-/

public section

namespace Cslib.Interactive.Debate

open OracleComp (sumHandler)
open scoped ENNReal

/-- One round with a known claim and a uniform coin from the proposer's side: if `g` bounds the
acceptance probability after the round, and an abort is accepted at least that often, then the
round is worth the mean of `g` under the claimed probability. The challenger decides after the
bit is set, as in Figure 1. -/
theorem le_evalWith_runFrom_succ {law : List Bool → PMF Bool} (P : Params)
    [NeZero P.grid] (A : Proposer P.grid) (B : Challenger P.grid) (n : ℕ)
    (history : History P.grid) (stateA stateA' : A.State) (stateB : B.State)
    (claim : Fin (P.grid + 1))
    (hclaim : OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      ((A.claim history).run stateA) = PMF.pure (claim, stateA'))
    (hcoin : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (A.coin history claim) =
      Probability.PMF.uniformOfFintype (ZMod P.grid))
    (g : Bool → ℝ≥0∞)
    (hab : ∀ bit, g bit ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P history.bits claim) true)
    (hnext : ∀ coinA coinB stateB', g (coinBit claim coinA coinB) ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (runFrom P A B n (⟨claim, coinA, coinB⟩ :: history) stateA' stateB') true) :
    (claim.val : ℝ≥0∞) / P.grid * g true + (1 - (claim.val : ℝ≥0∞) / P.grid) * g false ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (runFrom P A B (n + 1) history stateA stateB) true := by
  simp only [runFrom, OracleComp.evalWith_bind,
    apply_ite (OracleComp.evalWith (sumHandler ProbComp.unifOracle law)), hclaim, hcoin,
    PMF.pure_bind]
  refine Probability.PMF.le_bind_apply_on_support _ fun coinA _ => ?_
  rw [PMF.bind_apply]
  have htrue := map_coinBit_uniformOfFintype_right claim coinA
  have hfalse := map_coinBit_uniformOfFintype_right_false claim coinA
  calc _ = ∑' coinB, Probability.PMF.uniformOfFintype (ZMod P.grid) coinB *
        g (coinBit claim coinA coinB) := by
        rw [← Probability.PMF.tsum_map_mul (Probability.PMF.uniformOfFintype (ZMod P.grid))
          (fun coinB => coinBit claim coinA coinB) g, tsum_bool, hfalse, htrue, add_comm]
    _ ≤ _ := tsum_le_tsum fun coinB => mul_le_mul_right ?_ _
  refine Probability.PMF.le_bind_apply_on_support _ fun r _ => ?_
  by_cases hr : r.1 = true
  · simp only [hr, ↓reduceIte]
    exact hab _
  · simp only [hr]
    exact hnext coinA coinB r.2

/-- One more round of a block in which a proposer claims `δ` where the true probability is `0`:
the bound `s (a + a (1 - (1 - δ) ^ (j + 1)))` with `j + 1` rounds left is at most its value after
the round, `s (2 a)` if the bit is `true` and the bound with `j` rounds left if not. The attacks on
the two-block machine and on the signed two-block machine use it. -/
theorem attackBound_step {s a δ : ℝ≥0∞} (hδ : δ ≤ 1) (j : ℕ) :
    s * (a + a * (1 - (1 - δ) ^ (j + 1))) ≤
      δ * (s * (2 * a)) + (1 - δ) * (s * (a + a * (1 - (1 - δ) ^ j))) := by
  have h1 : 1 - δ + δ = 1 := tsub_add_cancel_of_le hδ
  calc s * (a + a * (1 - (1 - δ) ^ (j + 1)))
      ≤ s * (a * (1 - δ + δ) + a * ((1 - δ) * (1 - (1 - δ) ^ j) + δ)) := by
        rw [h1, mul_one]
        gcongr
        exact ENNReal.one_sub_pow_succ_le hδ j
    _ = _ := by ring

/-- The last claims `κ₁ = 2 κ₀` of the two-block attacks, read as probabilities: `κ₁ / N` is
`2 (κ₀ / N)`, and this is at most `1`. -/
theorem div_eq_two_mul_and_le_one {N : ℕ} {κ₀ κ₁ : Fin (N + 1)} (hκ : κ₁.val = 2 * κ₀.val) :
    (κ₁.val : ℝ≥0∞) / N = 2 * ((κ₀.val : ℝ≥0∞) / N) ∧ 2 * ((κ₀.val : ℝ≥0∞) / N) ≤ 1 := by
  have ha₁ : (κ₁.val : ℝ≥0∞) / N = 2 * ((κ₀.val : ℝ≥0∞) / N) := by
    rw [hκ, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  refine ⟨ha₁, ?_⟩
  rw [← ha₁]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.lt_succ_iff.1 κ₁.isLt)

/-! ### The constants of Figure 1 -/

/-- A lie block of `m ≥ 4 d + 1` rounds with claim `k / N ≥ 1 / (4 d + 1)` survives with probability
`(1 - k / N) ^ m ≤ exp (-1) < 37 / 100`. -/
private theorem one_sub_pow_le_figure1 {N k d m : ℕ} (hN : 0 < N)
    (hδ₀ : 1 / (4 * (d : ℝ) + 1) ≤ (k : ℝ) / N) (hm : 4 * d + 1 ≤ m) :
    (1 - (k : ℝ≥0∞) / N) ^ m ≤ ENNReal.ofReal (37 / 100) := by
  have hδ : ENNReal.ofReal (1 / (4 * (d : ℝ) + 1)) ≤ (k : ℝ≥0∞) / N := by
    rw [← ENNReal.ofReal_div_natCast _ _ hN]
    exact ENNReal.ofReal_le_ofReal hδ₀
  have hδ1 : 1 / (4 * (d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hmR : 4 * (d : ℝ) + 1 ≤ m := by exact_mod_cast hm
  calc (1 - (k : ℝ≥0∞) / N) ^ m
      ≤ (1 - ENNReal.ofReal (1 / (4 * (d : ℝ) + 1))) ^ m :=
        pow_le_pow_left' (tsub_le_tsub_left hδ 1) m
    _ = ENNReal.ofReal ((1 - 1 / (4 * (d : ℝ) + 1)) ^ m) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_pow (by linarith)]
    _ ≤ ENNReal.ofReal (37 / 100) := ENNReal.ofReal_le_ofReal ?_
  calc (1 - 1 / (4 * (d : ℝ) + 1)) ^ m
      ≤ Real.exp (-(1 / (4 * (d : ℝ) + 1))) ^ m :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) m
    _ = Real.exp (m * -(1 / (4 * (d : ℝ) + 1))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-1) := by
      refine Real.exp_le_exp.2 ?_
      rw [mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    _ ≤ 37 / 100 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)

/-- **The numbers of the two-block attacks at the constants of Figure 1.** Let the verifier's
tolerance be `1 / (4 d)` for some `d ≥ 150`, the grid have at least `192 d ^ 2` points, as at
`Params.figure1` (`Params.figure1_grid_ge_sq`), and the lie block have `m ≥ 4 d + 1` rounds. Then
the claim `k = ⌈N / (4 d + 1)⌉` is a point of the grid with `k / N` positive and below the
tolerance, and with `a = ⌊N / 4⌋ / N` and a rejection probability of at most `1 / 200` after an
abort, the bound `(1 - 1 / 200) (a + a (1 - (1 - k / N) ^ m))` of both attacks exceeds `2 / 5`. -/
theorem exists_lie_two_fifths_lt_figure1 (P : Params) {d : ℕ} (hd : 150 ≤ d)
    (hgrid : 192 * (d : ℝ) ^ 2 ≤ P.grid) (htol : P.verifierTolerance = 1 / (4 * d)) {m : ℕ}
    (hm : 4 * d + 1 ≤ m) :
    ∃ k ≤ P.grid, 0 < (k : ℝ) / P.grid ∧ (k : ℝ) / P.grid < P.verifierTolerance ∧
      2 / 5 < (1 - ENNReal.ofReal (1 / 200)) *
        (((P.grid / 4 : ℕ) : ℝ≥0∞) / P.grid +
          ((P.grid / 4 : ℕ) : ℝ≥0∞) / P.grid * (1 - (1 - (k : ℝ≥0∞) / P.grid) ^ m)) := by
  have hdR : (150 : ℝ) ≤ d := by exact_mod_cast hd
  have hNbig : (4320000 : ℝ) ≤ (P.grid : ℝ) := by nlinarith
  have hNpos : (0 : ℝ) < (P.grid : ℝ) := by linarith
  have hNnat : 0 < P.grid := by exact_mod_cast hNpos
  -- The claim `k / N` lies in `[1 / (4 d + 1), 1 / (4 d))`.
  have hx0 : (0 : ℝ) < (P.grid : ℝ) / (4 * d + 1) := by positivity
  have hx : (P.grid : ℝ) / (4 * d + 1) * (4 * d + 1) = P.grid :=
    div_mul_cancel₀ _ (by positivity)
  have hx4 : 4 * (d : ℝ) ≤ (P.grid : ℝ) / (4 * d + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hkge : (P.grid : ℝ) / (4 * d + 1) ≤ (⌈(P.grid : ℝ) / (4 * d + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hklt : (⌈(P.grid : ℝ) / (4 * d + 1)⌉₊ : ℝ) < (P.grid : ℝ) / (4 * d + 1) + 1 :=
    Nat.ceil_lt_add_one hx0.le
  generalize ⌈(P.grid : ℝ) / (4 * d + 1)⌉₊ = k at hkge hklt
  generalize (P.grid : ℝ) / (4 * d + 1) = x at hx0 hx hx4 hkge hklt
  have hkN : k ≤ P.grid := by
    have : (k : ℝ) ≤ P.grid := by nlinarith
    exact_mod_cast this
  have hk : (k : ℝ) / P.grid < P.verifierTolerance := by
    rw [htol, div_lt_div_iff₀ hNpos (by positivity)]
    nlinarith
  have hδ₀ : 1 / (4 * (d : ℝ) + 1) ≤ (k : ℝ) / P.grid := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    nlinarith
  refine ⟨k, hkN, div_pos (by linarith) hNpos, hk, ?_⟩
  -- `a = ⌊N / 4⌋ / N` is at least `1 / 4 - 1 / N`.
  have hq : (P.grid : ℝ) < 4 * ((P.grid / 4 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (by omega : P.grid < 4 * (P.grid / 4) + 4)
  have hlower : 1 / 4 - 1 / (P.grid : ℝ) ≤ ((P.grid / 4 : ℕ) : ℝ) / P.grid := by
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by norm_num) hNpos]
    linarith
  have hinv : 1 / (P.grid : ℝ) ≤ 1 / 10000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha : ENNReal.ofReal (2499 / 10000) ≤ ((P.grid / 4 : ℕ) : ℝ≥0∞) / P.grid := by
    rw [← ENNReal.ofReal_div_natCast _ _ hNnat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpow := one_sub_pow_le_figure1 hNnat hδ₀ hm
  have hsub : ENNReal.ofReal (63 / 100) ≤ 1 - (1 - (k : ℝ≥0∞) / P.grid) ^ m := by
    calc ENNReal.ofReal (63 / 100) = 1 - ENNReal.ofReal (37 / 100) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
      _ ≤ _ := tsub_le_tsub_left hpow 1
  have hs : ENNReal.ofReal (199 / 200) ≤ 1 - ENNReal.ofReal (1 / 200) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  calc (2 / 5 : ℝ≥0∞) = ENNReal.ofReal (2 / 5) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
    _ < ENNReal.ofReal (199 / 200 * (2499 / 10000 + 2499 / 10000 * (63 / 100))) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    _ = ENNReal.ofReal (199 / 200) *
        (ENNReal.ofReal (2499 / 10000) +
          ENNReal.ofReal (2499 / 10000) * ENNReal.ofReal (63 / 100)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_mul (by norm_num)]
    _ ≤ _ := by gcongr

/-- At a grid of at least `192 d ^ 2` points with `d ≥ 150`, as at `Params.figure1`, the claim
`⌊N / q⌋ / N` lies within `1 / (16 d)` below `1 / q`: half the margin `1 / (8 d)` of
`one_sub_le_evalWith_verdict_true`, so that twice the claim is within the margin of `2 / q`. The
two-block attacks use it for their claims after an abort. -/
theorem natDiv_div_mem_figure1 (P : Params) {d : ℕ} (hd : 150 ≤ d)
    (hgrid : 192 * (d : ℝ) ^ 2 ≤ P.grid) {q : ℕ} (hq : 0 < q) :
    1 / (q : ℝ) - 1 / (8 * d) / 2 ≤ ((P.grid / q : ℕ) : ℝ) / P.grid ∧
      ((P.grid / q : ℕ) : ℝ) / P.grid ≤ 1 / q := by
  have hdR : (150 : ℝ) ≤ d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNpos : (0 : ℝ) < (P.grid : ℝ) := by nlinarith
  have h1 : (q : ℝ) * ((P.grid / q : ℕ) : ℝ) ≤ P.grid := by
    exact_mod_cast Nat.mul_div_le P.grid q
  have h2 : (P.grid : ℝ) < q * ((P.grid / q : ℕ) : ℝ) + q := by
    exact_mod_cast (by
      have := Nat.lt_mul_div_succ P.grid hq
      rw [Nat.mul_succ] at this
      exact this : P.grid < q * (P.grid / q) + q)
  have hinv : 1 / (P.grid : ℝ) ≤ 1 / (8 * d) / 2 := by
    rw [div_div, div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  refine ⟨?_, ?_⟩
  · calc 1 / (q : ℝ) - 1 / (8 * d) / 2 ≤ 1 / q - 1 / P.grid := by linarith
      _ ≤ _ := by
        rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hqR hNpos]
        nlinarith
  · rw [div_le_div_iff₀ hNpos hqR]
    linarith

end Cslib.Interactive.Debate
