/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxValues
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp

/-!
# Finite preprocessing/query tradeoff, block parameters and `D^(-0.064)` saving

Trades a geometric tail of the completed-leaf counts `beta` against a weighted binomial prefix of
the query counts `alpha`, specializes the switching threshold `(m + 8) / 9` at block parameters
`m = 9k`, `L = 189k` to obtain a uniform `(9 / 20)^k` saving across retained boxes, sparse
queries and shared band encodings, and certifies `(9 / 20)^k ≤ D^(-8/125)` by exact integer
arithmetic. These are finite counts without a machine-running-time law or final 3SUM exponent.

## Main definitions

* `BoxTradeoff.rho`: geometric decay rate determined by the original depths.
* `BoxTradeoff.ninthThreshold`: executable natural expression for `ceil(m/9)`.

## Main results

* `BoxTradeoff.sum_beta_le`: geometric tail estimate for retained-table construction.
* `BoxTradeoff.sum_alpha_le`: weighted binomial prefix estimate for one sparse query.
* `BoxTradeoff.total_boxes_le`: sum of retained-box counts over the actual finite tile set.
* `BoxTradeoff.queries_ninth_blocks`, `BoxTradeoff.boxes_ninth_blocks`: common `(9/20)^k` decay
  at block parameters.
* `BoxTradeoff.bandSize_twentyone_le`: the original size bound admits each band.
* `BoxTradeoff.encodings_ninth_blocks`: shared encoding count with a rational saving.
* `BoxTradeoff.nativeShape_ninth_blocks`: the complete finite native-ledger shape.
* `BoxTradeoff.decay_sixteenth`: an integer-power saving relative to the inner dimension.
* `BoxTradeoff.decay_le_rpow`: rational decay bounded by an exact real power `D^(-8/125)`.
* `BoxTradeoff.nativeShape_ninth_blocks_rpow`: complete finite shape with that power saving.

## References

Adapted from [AlmanWilliams2026, equation (7), Section 4.4 and Corollary 26], specifically
[Theorem30.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/Theorem30.lean)
lines 53–102 and 253–287, and
[ParameterSteps.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/ParameterSteps.lean)
lines 147–172, at the pinned primary formal source. The rational block-parameter specialization
and exact integer `D^(-8/125)` certificate are original algebraic proofs. No source machine or
execution semantics is imported.
-/

public section

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.BoxTradeoff

open Finset

/-! ## Geometric tail and weighted binomial prefix estimates -/

/-- Every threshold admits a fully fixed box with no P0 coordinates, even at depth zero. -/
theorem card_boxes_pos (L m t : ℕ) : 0 < (boxes L m t).card := by
  refine Finset.card_pos.mpr ⟨Cube.ofLeaf (fun _ => Term.P 0 0), mem_boxes.mpr ?_⟩
  simp [IsBox, Cube.P0Levels_ofLeaf, P0Levels]

/-- The ratio envelope `9m/(L-m+1)`, with subtraction in the real numbers. -/
@[expose] noncomputable def rho (L m : ℕ) : ℝ := 9 * (m : ℝ) / ((L : ℝ) - m + 1)

/-- The decay rate is nonnegative whenever the total depth contains the inner depth. -/
theorem rho_nonneg {L m : ℕ} (hm : m ≤ L) : 0 ≤ rho L m :=
  div_nonneg (by positivity) (by cast_linarith only [hm])

/-- The source's depth condition makes the geometric tail summable, including `m = 0`. -/
theorem rho_lt_one {L m : ℕ} (hL : 10 * m ≤ L) : rho L m < 1 := by
  rw [rho, div_lt_one (by cast_linarith only [hL])]
  cast_linarith only [hL]

private theorem beta_step {L m d : ℕ} (hm : m ≤ L) (hd : d + 1 ≤ m) :
    (beta L m (d + 1) : ℝ) ≤ rho L m * (beta L m d : ℝ) := by
  have hb : (0 : ℝ) < beta L m d := by exact_mod_cast beta_pos hm d
  have hratio := congrArg (Rat.cast : ℚ → ℝ) (beta_ratio hm (d + 1) (by omega) hd)
  push_cast at hratio
  rw [← div_le_iff₀ hb, hratio]
  exact div_le_div₀ (by positivity) (by cast_linarith only [hd])
    (by cast_linarith only [hm]) (by cast_linarith only [hd])

/-- Equation (7): the order-`d` completed-leaf count decays from the order-zero count `M`.
The inequality holds for every `m ≤ L`; summability is needed only for the tail theorem. -/
theorem beta_le {L m : ℕ} (hm : m ≤ L) (d : ℕ) (hd : d ≤ m) :
    (beta L m d : ℝ) ≤ rho L m ^ d * (M L m : ℝ) := by
  induction d with
  | zero => simp [beta_zero_eq_M]
  | succ d ih =>
    calc (beta L m (d + 1) : ℝ) ≤ rho L m * (beta L m d : ℝ) := beta_step hm hd
      _ ≤ rho L m * (rho L m ^ d * (M L m : ℝ)) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (rho_nonneg hm)
      _ = rho L m ^ (d + 1) * (M L m : ℝ) := by ring

/-- Theorem 30's retained-table estimate: all completed leaves through order `m`
above a threshold are bounded by a convergent geometric tail. No threshold premise
is required; an empty tail also satisfies this bound. -/
theorem sum_beta_le {L m : ℕ} (t : ℕ) (hL : 10 * m ≤ L) :
    ∑ d ∈ Icc t m, (beta L m d : ℝ) ≤
      (M L m : ℝ) * (rho L m ^ t / (1 - rho L m)) := by
  calc ∑ d ∈ Icc t m, (beta L m d : ℝ)
      ≤ ∑ d ∈ Icc t m, rho L m ^ d * (M L m : ℝ) :=
        sum_le_sum fun d hd => beta_le (by omega) d (mem_Icc.mp hd).2
    _ = (M L m : ℝ) * ∑ d ∈ Ico t (m + 1), rho L m ^ d := by
      rw [← sum_mul, mul_comm, Ico_add_one_right_eq_Icc]
    _ ≤ (M L m : ℝ) * (rho L m ^ t / (1 - rho L m)) :=
      mul_le_mul_of_nonneg_left
        (geom_sum_Ico_le_of_lt_one (rho_nonneg (by omega)) (rho_lt_one hL))
        (Nat.cast_nonneg _)

/-- A box table has at most `m+1` descriptors for each completed-leaf choice. Combined
with the geometric tail, this bounds its actual finite number of retained values. -/
theorem card_boxes_le_geometric {L m t : ℕ} (hL : 10 * m ≤ L) (ht : t ≤ m) :
    ((boxes L m t).card : ℝ) ≤
      ((m : ℝ) + 1) * ((M L m : ℝ) * (rho L m ^ t / (1 - rho L m))) := by
  have hc : ((boxes L m t).card : ℝ) ≤
      ((m : ℝ) + 1) * ∑ d ∈ Icc t m, (beta L m d : ℝ) := by
    exact_mod_cast card_boxes_le L m t (by omega) ht
  exact hc.trans (mul_le_mul_of_nonneg_left (sum_beta_le t hL) (by positivity))

/-- All tiles share the same geometry but each computes its own retained values.
This counts all those values against the actual padded outer dimension. -/
theorem total_boxes_le {L m t N : ℕ} (hL : 10 * m ≤ L) (ht : t ≤ m) :
    ((tiles L m N).card : ℝ) * ((boxes L m t).card : ℝ) ≤
      4 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (padN L m N : ℝ) ^ 2 := by
  have htiles : ((tiles L m N).card : ℝ) * (M L m : ℝ) ≤ 4 * (padN L m N : ℝ) ^ 2 := by
    exact_mod_cast card_tiles_mul_M_le L m N
  have hdecay : 0 ≤ rho L m ^ t / (1 - rho L m) :=
    div_nonneg (pow_nonneg (rho_nonneg (by omega)) _) (by linarith [rho_lt_one hL])
  calc ((tiles L m N).card : ℝ) * ((boxes L m t).card : ℝ)
      ≤ ((tiles L m N).card : ℝ) *
          (((m : ℝ) + 1) * ((M L m : ℝ) * (rho L m ^ t / (1 - rho L m)))) :=
        mul_le_mul_of_nonneg_left (card_boxes_le_geometric hL ht) (Nat.cast_nonneg _)
    _ = (((tiles L m N).card : ℝ) * (M L m : ℝ)) *
        (((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m))) := by ring
    _ ≤ (4 * (padN L m N : ℝ) ^ 2) *
        (((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m))) :=
      mul_le_mul_of_nonneg_right htiles (mul_nonneg (by positivity) hdecay)
    _ = _ := by ring

/-- If one band fits the original outer dimension, the retained-table count is bounded
by `N²` without using a source execution or asymptotic hypothesis. -/
theorem total_boxes_le_unpadded {L m t N : ℕ} (hL : 10 * m ≤ L) (ht : t ≤ m)
    (hN : K0 L m * N0 L m ≤ N) :
    ((tiles L m N).card : ℝ) * ((boxes L m t).card : ℝ) ≤
      16 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2 := by
  have hpad : (padN L m N : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast padN_le_two_mul L m N hN
  have hdecay : 0 ≤ rho L m ^ t / (1 - rho L m) :=
    div_nonneg (pow_nonneg (rho_nonneg (by omega)) _) (by linarith [rho_lt_one hL])
  calc ((tiles L m N).card : ℝ) * ((boxes L m t).card : ℝ)
      ≤ 4 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (padN L m N : ℝ) ^ 2 :=
        total_boxes_le hL ht
    _ ≤ 4 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (2 * (N : ℝ)) ^ 2 := by gcongr
    _ = 16 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2 := by ring

/-- Weighted binomial-prefix estimate from Section 4.4. With `x=8`, this gives
`Σ(d≤t) alpha(m,d) ≤ 72^t*(9/8)^m`; every wanted occurrence incurs this count. -/
theorem sum_alpha_le {x : ℝ} (hx : 0 < x) (h9x : 1 ≤ 9 * x) {m t : ℕ} (ht : t ≤ m) :
    ∑ d ∈ range (t + 1), (alpha m d : ℝ) ≤ (9 * x) ^ t * (1 + 1 / x) ^ m := by
  calc ∑ d ∈ range (t + 1), (alpha m d : ℝ)
      ≤ ∑ d ∈ range (t + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum fun d hd => by
          have hpow : (9 * x) ^ d ≤ (9 * x) ^ t :=
            pow_le_pow_right₀ h9x (Nat.lt_succ_iff.mp (mem_range.mp hd))
          calc (alpha m d : ℝ) =
              (9 * x) ^ d * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
                rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow,
                  show 9 * x * (1 / x) = 9 by field_simp]
                push_cast
                ring
            _ ≤ (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by gcongr
    _ ≤ ∑ d ∈ range (m + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
    _ = (9 * x) ^ t * (1 + 1 / x) ^ m := by rw [← mul_sum, ← add_pow, add_comm]

/-- The Section 4.4 query-count estimate at the concrete rational weight `x=8`. -/
theorem sum_alpha_le_seventytwo {m t : ℕ} (ht : t ≤ m) :
    ∑ d ∈ range (t + 1), (alpha m d : ℝ) ≤ (72 : ℝ) ^ t * (9 / 8 : ℝ) ^ m := by
  exact (sum_alpha_le (x := 8) (by norm_num) (by norm_num) ht).trans_eq (by norm_num)

/-- At the source's `L=21m`, the ratio is strictly below `9/20` and its tail factor below `2`. -/
theorem rho_twentyone (m : ℕ) :
    rho (21 * m) m < 9 / 20 ∧ 1 / (1 - rho (21 * m) m) < 2 := by
  have hlt : rho (21 * m) m < 9 / 20 := by
    rw [rho, Nat.cast_mul, Nat.cast_ofNat,
      show (21 : ℝ) * m - m + 1 = 20 * m + 1 by ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨hlt, (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Concrete rational-base preprocessing decay at `L=21m`. The threshold remains
explicit so an actual native parameter calculation can choose it independently. -/
theorem sum_beta_twentyone (m t : ℕ) :
    ∑ d ∈ Icc t m, (beta (21 * m) m d : ℝ) ≤
      2 * (M (21 * m) m : ℝ) * (9 / 20 : ℝ) ^ t := by
  obtain ⟨hrho, hfactor⟩ := rho_twentyone m
  have hdecay : rho (21 * m) m ^ t / (1 - rho (21 * m) m) ≤ (9 / 20 : ℝ) ^ t * 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_left₀ (rho_nonneg (by omega)) hrho.le _) hfactor.le
      (one_div_nonneg.mpr (by linarith)) (by positivity)
  calc ∑ d ∈ Icc t m, (beta (21 * m) m d : ℝ)
      ≤ (M (21 * m) m : ℝ) * (rho (21 * m) m ^ t / (1 - rho (21 * m) m)) :=
        sum_beta_le t (by omega)
    _ ≤ (M (21 * m) m : ℝ) * ((9 / 20 : ℝ) ^ t * 2) := by gcongr
    _ = _ := by ring

/-! ## Explicit natural thresholds and rational finite saving -/

/-- An executable natural expression for the source's switching order `ceil(m/9)`. -/
@[expose] def ninthThreshold (m : ℕ) : ℕ := (m + 8) / 9

/-- The executable threshold is within the valid original order range, including `m=0`. -/
theorem ninthThreshold_le (m : ℕ) : ninthThreshold m ≤ m := by
  unfold ninthThreshold
  omega

/-- Nine times the rounded-up threshold covers the original inner depth. -/
theorem le_nine_mul_ninthThreshold (m : ℕ) : m ≤ 9 * ninthThreshold m := by
  unfold ninthThreshold
  omega

/-- The natural expression rounds up by fewer than nine units. -/
theorem nine_mul_ninthThreshold_lt (m : ℕ) : 9 * ninthThreshold m < m + 9 := by
  unfold ninthThreshold
  omega

@[simp] theorem ninthThreshold_nine_mul (k : ℕ) : ninthThreshold (9 * k) = k := by
  unfold ninthThreshold
  omega

/-- At block parameters, the per-query finite count has an explicit rational exponential base. -/
theorem sum_alpha_ninth_blocks (k : ℕ) :
    ∑ d ∈ range (k + 1), (alpha (9 * k) d : ℝ) ≤
      ((72 : ℝ) * (9 / 8 : ℝ) ^ 9) ^ k := by
  have h := sum_alpha_le_seventytwo (m := 9 * k) (t := k) (by omega)
  simpa only [pow_mul, mul_pow] using h

/-- Under the original-occurrence sparsity bound, all sparse query terms share the
same rational decay factor as the retained-box estimates. No query count is assumed free. -/
theorem queries_ninth_blocks (k N Q : ℕ) (hQ : Q * 2 ^ (9 * k) ≤ N ^ 2) :
    (Q : ℝ) * (∑ d ∈ range (k + 1), (alpha (9 * k) d : ℝ)) ≤
      (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
  have hQr : (Q : ℝ) * (2 : ℝ) ^ (9 * k) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hQ
  have he : ((72 : ℝ) * (9 / 8 : ℝ) ^ 9) ^ k =
      ((72 : ℝ) * (9 / 16 : ℝ) ^ 9) ^ k * (2 : ℝ) ^ (9 * k) := by
    rw [pow_mul, ← mul_pow]
    congr 1
    norm_num
  have hbase : (72 : ℝ) * (9 / 16 : ℝ) ^ 9 ≤ 9 / 20 := by norm_num
  calc (Q : ℝ) * (∑ d ∈ range (k + 1), (alpha (9 * k) d : ℝ))
      ≤ (Q : ℝ) * (((72 : ℝ) * (9 / 8 : ℝ) ^ 9) ^ k) :=
        mul_le_mul_of_nonneg_left (sum_alpha_ninth_blocks k) (Nat.cast_nonneg _)
    _ = ((Q : ℝ) * (2 : ℝ) ^ (9 * k)) *
        (((72 : ℝ) * (9 / 16 : ℝ) ^ 9) ^ k) := by rw [he]; ring
    _ ≤ (N : ℝ) ^ 2 * (((72 : ℝ) * (9 / 16 : ℝ) ^ 9) ^ k) := by gcongr
    _ ≤ (N : ℝ) ^ 2 * (9 / 20 : ℝ) ^ k := by gcongr
    _ = _ := by ring

/-- The all-tile retained-value count has the same rational decay at the block parameters.
Its explicit band-size premise is weaker than an assumed asymptotic execution bound. -/
theorem boxes_ninth_blocks (k N : ℕ)
    (hN : K0 (189 * k) (9 * k) * N0 (189 * k) (9 * k) ≤ N) :
    ((tiles (189 * k) (9 * k) N).card : ℝ) *
        ((boxes (189 * k) (9 * k) k).card : ℝ) ≤
      32 * ((9 * k : ℕ) + 1 : ℝ) * (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
  have heq : 189 * k = 21 * (9 * k) := by omega
  obtain ⟨hrho, hfactor⟩ := rho_twentyone (9 * k)
  have hpow : rho (21 * (9 * k)) (9 * k) ^ k ≤ (9 / 20 : ℝ) ^ k :=
    pow_le_pow_left₀ (rho_nonneg (by omega)) hrho.le _
  have hdecay : rho (189 * k) (9 * k) ^ k / (1 - rho (189 * k) (9 * k)) ≤
      (9 / 20 : ℝ) ^ k * 2 := by
    rw [heq, div_eq_mul_one_div]
    exact mul_le_mul hpow hfactor.le
      (one_div_nonneg.mpr (by linarith)) (by positivity)
  have h := total_boxes_le_unpadded (L := 189 * k) (m := 9 * k) (t := k)
    (by omega) (by omega) hN
  calc ((tiles (189 * k) (9 * k) N).card : ℝ) *
        ((boxes (189 * k) (9 * k) k).card : ℝ)
      ≤ 16 * ((9 * k : ℕ) + 1 : ℝ) *
          (rho (189 * k) (9 * k) ^ k / (1 - rho (189 * k) (9 * k))) * (N : ℝ) ^ 2 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using h
    _ ≤ 16 * ((9 * k : ℕ) + 1 : ℝ) * ((9 / 20 : ℝ) ^ k * 2) * (N : ℝ) ^ 2 := by
      gcongr
    _ = _ := by ring

/-! ## Rational saving for the shared encoding count and native ledger shape -/

private theorem twentyone_pow_le_choose (m : ℕ) : 21 ^ m ≤ (21 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hterm : (21 * m).choose m * 21 ≤ (21 * m + 21).choose (m + 1) := by
      simpa [← Nat.add_choose_eq] using Finset.single_le_sum
        (f := fun p : ℕ × ℕ => (21 * m).choose p.1 * Nat.choose 21 p.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.mpr rfl : (m, 1) ∈ _)
    calc 21 ^ (m + 1) = 21 ^ m * 21 := pow_succ _ _
      _ ≤ (21 * m).choose m * 21 := Nat.mul_le_mul_right _ ih
      _ ≤ (21 * (m + 1)).choose (m + 1) := by
        simpa only [Nat.mul_add, Nat.mul_one] using hterm

private theorem choose_twentyone_mul_le (m : ℕ) : (21 * m).choose m ≤ 64 ^ m := by
  have hterm : (21 * m).choose m * 20 ^ (20 * m) ≤ 21 ^ (21 * m) := by
    have hsub : 21 * m - m = 20 * m := by omega
    have h := (Finset.single_le_sum (f := fun i => 1 ^ i * 20 ^ (21 * m - i) * (21 * m).choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega) : m ∈ range (21 * m + 1))).trans_eq
      (by simpa only [Nat.cast_id] using (add_pow (1 : ℕ) 20 (21 * m)).symm)
    simpa only [hsub, one_pow, one_mul, Nat.reduceAdd, Nat.mul_comm (20 ^ (20 * m))] using h
  have hbig : 21 ^ (21 * m) ≤ 64 ^ m * 20 ^ (20 * m) := by
    simpa only [pow_mul, mul_pow] using
      Nat.pow_le_pow_left (by norm_num : 21 ^ 21 ≤ 64 * 20 ^ 20) m
  exact Nat.le_of_mul_le_mul_right (hterm.trans hbig) (Nat.pow_pos (by decide))

/-- A band at the improved depth `L=21m` fits under the source's original size condition.
The proof uses only integer binomial and power bounds. -/
theorem bandSize_twentyone_le (m : ℕ) :
    K0 (21 * m) m * N0 (21 * m) m ≤ D m ^ 18 := by
  have hK : K0 (21 * m) m ≤ 8 ^ m := by
    have hs : K0 (21 * m) m ^ 2 ≤ (8 ^ m) ^ 2 := by
      calc K0 (21 * m) m ^ 2 ≤ 64 ^ m := (K0_sq_le_K (21 * m) m).trans (choose_twentyone_mul_le m)
        _ = (8 ^ m) ^ 2 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hs
  calc K0 (21 * m) m * N0 (21 * m) m
      ≤ 8 ^ m * N0 (21 * m) m := Nat.mul_le_mul_right _ hK
    _ = (8 * 3 ^ 20) ^ m := by
      rw [N0, show 21 * m - m = 20 * m by omega, pow_mul, mul_pow]
    _ ≤ (4 ^ 18) ^ m := Nat.pow_le_pow_left (by norm_num) _
    _ = D m ^ 18 := by rw [D, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- The source size premise automatically discharges the finite retained-box band's
admission hypothesis for the block parameters. -/
theorem boxes_ninth_blocks_of_size (k N : ℕ) (hN : D (9 * k) ^ 18 ≤ N) :
    ((tiles (189 * k) (9 * k) N).card : ℝ) *
        ((boxes (189 * k) (9 * k) k).card : ℝ) ≤
      32 * ((9 * k : ℕ) + 1 : ℝ) * (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
  apply boxes_ninth_blocks
  simpa only [← Nat.mul_assoc] using (bandSize_twentyone_le (9 * k)).trans hN

/-- One encoding of `10 ^ (189 * k)` entries for each of the `numBands (189 * k) (9 * k) N`
bands retains the same finite saving as the boxes and queries. This counts one of the two
band families; row bands and column bands together have twice this count. The size premise
is on the original dimensions; no encoding-cost law is supplied. -/
theorem encodings_ninth_blocks (k N : ℕ) (hN : D (9 * k) ^ 18 ≤ N) :
    (numBands (189 * k) (9 * k) N : ℝ) * (10 : ℝ) ^ (189 * k) ≤
      4 * (N : ℝ) ^ 2 * (9 / 20 : ℝ) ^ k := by
  let B := numBands (189 * k) (9 * k) N
  let K0' := K0 (189 * k) (9 * k)
  let N0' := N0 (189 * k) (9 * k)
  have heq : 189 * k = 21 * (9 * k) := by omega
  have hband : K0' * N0' ≤ N := by
    dsimp only [K0', N0']
    simpa only [← heq] using (bandSize_twentyone_le (9 * k)).trans hN
  have hpad : (B : ℝ) * ((K0' : ℝ) * (N0' : ℝ)) ≤ 2 * (N : ℝ) :=
    mod_cast (padN_le_two_mul (189 * k) (9 * k) N hband : B * (K0' * N0') ≤ 2 * N)
  have hK : (21 : ℝ) ^ (9 * k) ≤ 4 * (K0' : ℝ) ^ 2 := mod_cast by
    simpa only [K0', heq] using (twentyone_pow_le_choose (9 * k)).trans
      (K_le_four_mul_K0_sq (21 * (9 * k)) (9 * k))
  have hcount : (B : ℝ) ^ 2 * (21 : ℝ) ^ (9 * k) * (N0' : ℝ) ^ 2 ≤
      16 * (N : ℝ) ^ 2 := by
    calc (B : ℝ) ^ 2 * (21 : ℝ) ^ (9 * k) * (N0' : ℝ) ^ 2
        ≤ (B : ℝ) ^ 2 * (4 * (K0' : ℝ) ^ 2) * (N0' : ℝ) ^ 2 := by gcongr
      _ = 4 * ((B : ℝ) * ((K0' : ℝ) * (N0' : ℝ))) ^ 2 := by ring
      _ ≤ 4 * (2 * (N : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  have hbase : (10 : ℝ) ^ 378 ≤
      (21 : ℝ) ^ 9 * (3 : ℝ) ^ 360 * (4 : ℝ) ^ 324 * (9 / 20 : ℝ) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast
      (by decide +kernel : (10 : ℕ) ^ 378 * 20 ^ 2 ≤ 21 ^ 9 * 3 ^ 360 * 4 ^ 324 * 9 ^ 2)
  have hpowered : (10 : ℝ) ^ (378 * k) ≤ (21 : ℝ) ^ (9 * k) *
      (3 : ℝ) ^ (360 * k) * (4 : ℝ) ^ (324 * k) * (9 / 20 : ℝ) ^ (2 * k) := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) hbase k
  have hT : ((10 : ℝ) ^ (189 * k)) ^ 2 ≤ (21 : ℝ) ^ (9 * k) *
      (N0' : ℝ) ^ 2 * ((D (9 * k) ^ 18 : ℕ) : ℝ) ^ 2 * ((9 / 20 : ℝ) ^ k) ^ 2 := by
    dsimp only [N0', N0, D]
    rw [show 189 * k - 9 * k = 180 * k by omega]
    push_cast
    ring_nf at hpowered ⊢
    exact hpowered
  have hNr : ((D (9 * k) ^ 18 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : ((B : ℝ) * (10 : ℝ) ^ (189 * k)) ^ 2 ≤
      (4 * (N : ℝ) ^ 2 * (9 / 20 : ℝ) ^ k) ^ 2 := by
    calc ((B : ℝ) * (10 : ℝ) ^ (189 * k)) ^ 2
        = (B : ℝ) ^ 2 * ((10 : ℝ) ^ (189 * k)) ^ 2 := mul_pow _ _ _
      _ ≤ (B : ℝ) ^ 2 * ((21 : ℝ) ^ (9 * k) * (N0' : ℝ) ^ 2 *
          ((D (9 * k) ^ 18 : ℕ) : ℝ) ^ 2 * ((9 / 20 : ℝ) ^ k) ^ 2) := by gcongr
      _ ≤ (B : ℝ) ^ 2 * ((21 : ℝ) ^ (9 * k) * (N0' : ℝ) ^ 2 *
          (N : ℝ) ^ 2 * ((9 / 20 : ℝ) ^ k) ^ 2) := by gcongr
      _ = ((B : ℝ) ^ 2 * (21 : ℝ) ^ (9 * k) * (N0' : ℝ) ^ 2) *
          ((N : ℝ) ^ 2 * ((9 / 20 : ℝ) ^ k) ^ 2) := by ring
      _ ≤ (16 * (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * ((9 / 20 : ℝ) ^ k) ^ 2) := by gcongr
      _ = _ := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- The common finite decay is stronger than a sixteenth-root saving in the original
inner dimension. This integer-power inequality needs no logarithm approximation. -/
theorem decay_sixteenth (k : ℕ) :
    ((9 / 20 : ℝ) ^ k) ^ 16 * (D (9 * k) : ℝ) ≤ 1 := by
  simpa only [D, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, Nat.mul_comm, one_pow] using
    pow_le_pow_left₀ (by positivity)
      (by norm_num : (9 / 20 : ℝ) ^ 16 * (4 : ℝ) ^ 9 ≤ 1) k

private theorem matrix_words_ninth_blocks (k N : ℕ) (hN : D (9 * k) ^ 18 ≤ N) :
    (N : ℝ) * (D (9 * k) : ℝ) ≤ (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
  have hpow := pow_le_pow_left₀ (by positivity)
    (by norm_num : (4 : ℝ) ^ 9 ≤ (4 : ℝ) ^ 162 * (9 / 20 : ℝ)) k
  have hD : (D (9 * k) : ℝ) ≤ (9 / 20 : ℝ) ^ k * ((D (9 * k) ^ 18 : ℕ) : ℝ) := by
    simpa only [D, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, Nat.mul_right_comm 9 k 18,
      Nat.reduceMul, mul_comm ((9 / 20 : ℝ) ^ k)] using hpow
  have hNr : ((D (9 * k) ^ 18 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc (N : ℝ) * (D (9 * k) : ℝ)
      ≤ (N : ℝ) * ((9 / 20 : ℝ) ^ k * ((D (9 * k) ^ 18 : ℕ) : ℝ)) := by gcongr
    _ ≤ (N : ℝ) * ((9 / 20 : ℝ) ^ k * (N : ℝ)) := by gcongr
    _ = _ := by ring

/-- Every finite term in the native routed-product ledger has a common rational saving.
The natural expression counts original matrix words, routing occurrences, one shared
geometry span, all retained tables and every query term. Coefficients of an actual
instruction ledger can multiply this estimate; no running-time premise is assumed. -/
theorem nativeShape_ninth_blocks (k N Q : ℕ) (hN : D (9 * k) ^ 18 ≤ N)
    (hQ : Q * 2 ^ (9 * k) ≤ N ^ 2) :
    ((1 + N * D (9 * k) + Q + 2 ^ (189 * k) +
      (numBands (189 * k) (9 * k) N + 1) * 10 ^ (189 * k) +
      numBands (189 * k) (9 * k) N ^ 2 * ((boxes (189 * k) (9 * k) k).card + 1) +
      Q * (∑ d ∈ range (k + 1), alpha (9 * k) d) : ℕ) : ℝ) ≤
      80 * ((9 * k : ℕ) + 1 : ℝ) * (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
  let B := numBands (189 * k) (9 * k) N
  let C := (boxes (189 * k) (9 * k) k).card
  let gain := (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2
  have hNpos : 0 < N := (Nat.pow_pos (Nat.pow_pos (by decide))).trans_le hN
  have hB : 1 ≤ B := numBands_pos (by omega) hNpos
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast card_boxes_pos (189 * k) (9 * k) k
  have hND : (N : ℝ) * (D (9 * k) : ℝ) ≤ gain := matrix_words_ninth_blocks k N hN
  have hunit : 1 ≤ gain := (show (1 : ℝ) ≤ (N : ℝ) * (D (9 * k) : ℝ) by
    exact_mod_cast Nat.mul_pos hNpos (Nat.pow_pos (by decide))).trans hND
  have hqueries : (Q : ℝ) * ∑ d ∈ range (k + 1), (alpha (9 * k) d : ℝ) ≤ gain :=
    queries_ninth_blocks k N Q hQ
  have hprefix : (1 : ℝ) ≤ ∑ d ∈ range (k + 1), (alpha (9 * k) d : ℝ) := by
    simpa only [alpha, Nat.choose_zero_right, pow_zero, Nat.mul_one, Nat.cast_one] using
      Finset.single_le_sum (f := fun d => (alpha (9 * k) d : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  have hQ' : (Q : ℝ) ≤ gain := (le_mul_of_one_le_right (Nat.cast_nonneg Q) hprefix).trans hqueries
  have henc : (B : ℝ) * (10 : ℝ) ^ (189 * k) ≤ 4 * gain := by
    simpa only [B, gain, mul_assoc, mul_left_comm, mul_comm] using encodings_ninth_blocks k N hN
  have hspan : (10 : ℝ) ^ (189 * k) ≤ 4 * gain :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB)).trans henc
  have htwo : (2 : ℝ) ^ (189 * k) ≤ 4 * gain :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) _).trans hspan
  have htables : (B : ℝ) ^ 2 * (C : ℝ) ≤ 32 * ((9 * k : ℕ) + 1 : ℝ) * gain := by
    simpa only [card_tiles, Nat.cast_pow, gain, mul_assoc] using boxes_ninth_blocks_of_size k N hN
  have htiles : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 * (C : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hC
  have hnonneg : 0 ≤ gain := by dsimp only [gain]; positivity
  dsimp only [B, C, gain] at *
  cast_nlinarith only [hunit, hND, hQ', henc, hspan, htwo, htables, htiles, hqueries,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (9 * k)) hnonneg]

/-! ## Exact rational certificate for exponent 0.064 -/

/-- The common rational decay gives a `D^(-0.064)` saving at the block parameters.
The numerical comparison is certified by exact natural-number computation. -/
theorem decay_le_rpow (k : ℕ) :
    (9 / 20 : ℝ) ^ k ≤ (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) := by
  have hD : (0 : ℝ) < D (9 * k) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 4)
  have hbase : (9 / 20 : ℝ) ^ 125 * (4 : ℝ) ^ 72 ≤ 1 := by
    have hn : (9 : ℕ) ^ 125 * 4 ^ 72 ≤ 20 ^ 125 := by decide +kernel
    rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact_mod_cast hn
  have hprod : ((9 / 20 : ℝ) ^ k) ^ 125 * (D (9 * k) : ℝ) ^ 8 ≤ 1 := by
    have h := pow_le_pow_left₀ (by positivity) hbase k
    rw [D, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul,
      show 9 * k * 8 = 72 * k by omega, show k * 125 = 125 * k by omega]
    simpa only [mul_pow, ← pow_mul, one_pow] using h
  have hright : ((D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ))) ^ 125 =
      ((D (9 * k) : ℝ) ^ 8)⁻¹ := by
    rw [← Real.rpow_mul_natCast hD.le,
      show (-(8 / 125 : ℝ)) * ((125 : ℕ) : ℝ) = -(8 : ℝ) by norm_num,
      Real.rpow_neg hD.le]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 125) (by decide) (by positivity)
  rw [hright, inv_eq_one_div, le_div_iff₀ (pow_pos hD 8)]
  exact hprod

/-- The complete finite native-ledger shape has an exact `D^(-0.064)` saving,
with its depth factor and original dimension/occurrence hypotheses retained. -/
theorem nativeShape_ninth_blocks_rpow (k N Q : ℕ) (hN : D (9 * k) ^ 18 ≤ N)
    (hQ : Q * 2 ^ (9 * k) ≤ N ^ 2) :
    ((1 + N * D (9 * k) + Q + 2 ^ (189 * k) +
      (numBands (189 * k) (9 * k) N + 1) * 10 ^ (189 * k) +
      numBands (189 * k) (9 * k) N ^ 2 * ((boxes (189 * k) (9 * k) k).card + 1) +
      Q * (∑ d ∈ range (k + 1), alpha (9 * k) d) : ℕ) : ℝ) ≤
      80 * ((9 * k : ℕ) + 1 : ℝ) * (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) *
        (N : ℝ) ^ 2 := by
  exact (nativeShape_ninth_blocks k N Q hN hQ).trans (by gcongr; exact decay_le_rpow k)

end Cslib.Algorithms.MatrixMultiplication.Schonhage.BoxTradeoff
