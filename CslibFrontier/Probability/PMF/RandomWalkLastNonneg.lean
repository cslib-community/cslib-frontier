/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.Analysis.SpecialFunctions.BinomialSeries
import CslibFrontier.Probability.PMF.CoinMajority
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ExactCoupling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Last nonnegative step of a negatively drifted simple random walk

For a length-`N` binary random walk `w : Fin N → Bool` (`true ↦ +1`, `false ↦ -1`) with step-up
probabilities bounded by `p < 1 / 2`, this module studies the last step `walkLastNonneg w ∈
{0, ..., N}` at which the partial sum `walkSum w d` is nonnegative.

Working entirely over finite `PMF` distributions and passing to the horizon limit `M → ∞` using the
central-binomial generating series (`Real.hasSum_centralBinom_div_four_pow_mul_pow_two_mul`) and
the Appendix A series (`hasSum_mul_centralBinom_mul_pow`), we prove the finite-horizon expectation
and exponential tail bounds used in the Approximate Laplace Projection (ALP) analysis
[AumullerLebedaPagh2021, Lemmas 4.6, 4.9, Appendix A], together with monotone-coupling domination
for heterogeneous independent Bernoulli steps `ps t ≤ p`.

## Main definitions

* `Cslib.Probability.PMF.walkSum`: partial sum `∑_{t < d} (if w t then 1 else -1)` of a binary walk.
* `Cslib.Probability.PMF.walkLastNonneg`: last step `d ≤ N` with `0 ≤ walkSum w d`.

## Main results

* `Cslib.Probability.PMF.hasSum_mul_centralBinom_mul_pow`: closed-form generating series
  `∑' j, j * C(2j, j) * (p (1 - p))^j = 2 p (1 - p) / (1 - 2 p)^3`
  [AumullerLebedaPagh2021, Appendix A].
* `Cslib.Probability.PMF.iid_coin_lastNonneg_expect_le`: finite-horizon expected last nonnegative
  step bound `E[walkLastNonneg] ≤ 4 p (1 - p) / (1 - 2 p)^2` [AumullerLebedaPagh2021, Lemma 4.6].
* `Cslib.Probability.PMF.iid_coin_lastNonneg_tail_lt`: finite-horizon exponential tail bound
  `Pr[τ ≤ walkLastNonneg] < (4 p (1 - p))^(τ / 2) / (√π (1 - 2 p))` for `0 < p < 1 / 2` and `0 < τ`
  [AumullerLebedaPagh2021, Lemma 4.9].
* `Cslib.Probability.PMF.piFin_coin_lastNonneg_expect_le`,
  `Cslib.Probability.PMF.piFin_coin_lastNonneg_tail_lt`: monotone-coupling extensions to
  heterogeneous independent coins `ps t ≤ p`.

## References

* [M. Aumüller, C. J. Lebeda, and R. Pagh, *Differentially Private Sparse Vectors with Low Error,
  Optimal Space, and Fast Access*][AumullerLebedaPagh2021], §4.2 (Lemmas 4.6 and 4.9) and
  Appendix A (arXiv:2106.10068v2).
-/

open scoped ENNReal unitInterval BigOperators

public section

namespace Cslib.Probability.PMF

/-! ### Partial sums and last nonnegative step -/

/-- Partial sum `S_d` of a length-`N` binary walk (`true ↦ +1`, `false ↦ -1`) at step `d ≤ N`. -/
@[expose] def walkSum {N : ℕ} (w : Fin N → Bool) (d : ℕ) : ℤ :=
  ∑ t : Fin N, if t.val < d then (if w t then (1 : ℤ) else -1) else 0

/-- Last step `d ∈ {0, ..., N}` at which `walkSum w d ≥ 0`. -/
@[expose] def walkLastNonneg {N : ℕ} (w : Fin N → Bool) : ℕ :=
  (Finset.range (N + 1) |>.filter fun d => 0 ≤ walkSum w d).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simp [walkSum]⟩⟩

@[simp] theorem walkSum_zero {N : ℕ} (w : Fin N → Bool) : walkSum w 0 = 0 := by
  simp [walkSum]

theorem walkSum_succ {N : ℕ} (w : Fin N → Bool) {d : ℕ} (hd : d < N) :
    walkSum w (d + 1) = walkSum w d + (if w ⟨d, hd⟩ then (1 : ℤ) else -1) := by
  simp only [walkSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d, hd⟩ : Fin N)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d, hd⟩ : Fin N))]
  simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hne : t.val ≠ d := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
  have hiff : t.val < d + 1 ↔ t.val < d := by omega
  simp [hiff]

theorem walkSum_mono {N : ℕ} {w₁ w₂ : Fin N → Bool} (hle : ∀ t, w₁ t ≤ w₂ t) (d : ℕ) :
    walkSum w₁ d ≤ walkSum w₂ d :=
  Finset.sum_le_sum fun t _ => by
    by_cases ht : t.val < d
    · simp only [ht, ↓reduceIte]
      have h := hle t
      cases h1 : w₁ t <;> cases h2 : w₂ t
      · simp
      · simp
      · rw [h1, h2] at h
        exact absurd h (by decide)
      · simp
    · simp [ht]

theorem walkLastNonneg_le {N : ℕ} (w : Fin N → Bool) : walkLastNonneg w ≤ N :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

theorem zero_le_walkSum_walkLastNonneg {N : ℕ} (w : Fin N → Bool) :
    0 ≤ walkSum w (walkLastNonneg w) :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.range (N + 1) |>.filter fun d => 0 ≤ walkSum w d) _)).2

theorem le_walkLastNonneg {N : ℕ} (w : Fin N → Bool) {d : ℕ} (hd : d ≤ N)
    (hsum : 0 ≤ walkSum w d) : d ≤ walkLastNonneg w :=
  Finset.le_max' _ d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), hsum⟩)

theorem walkLastNonneg_mono {N : ℕ} {w₁ w₂ : Fin N → Bool} (hle : ∀ t, w₁ t ≤ w₂ t) :
    walkLastNonneg w₁ ≤ walkLastNonneg w₂ :=
  le_walkLastNonneg w₂ (walkLastNonneg_le w₁)
    ((zero_le_walkSum_walkLastNonneg w₁).trans (walkSum_mono hle _))

private theorem walkSum_lt_zero_of_walkLastNonneg_lt {N : ℕ} (w : Fin N → Bool) {d : ℕ}
    (hd : d ≤ N) (hgt : walkLastNonneg w < d) : walkSum w d < 0 := by
  by_contra h
  push Not at h
  exact absurd (le_walkLastNonneg w hd h) (not_le.mpr hgt)

private theorem walkSum_castLE {N M : ℕ} (hNM : N ≤ M) (w : Fin M → Bool) {d : ℕ} (hd : d ≤ N) :
    walkSum (fun t : Fin N => w (Fin.castLE hNM t)) d = walkSum w d := by
  simp only [walkSum]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => Fin.castLE hNM t)
    (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht)
    (fun t₁ _ t₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨t.val, lt_of_lt_of_le ht hd⟩, by simp [ht], rfl⟩)
    (fun _ _ => rfl)

private theorem walkLastNonneg_castLE_le {N M : ℕ} (hNM : N ≤ M) (w : Fin M → Bool) :
    walkLastNonneg (fun t : Fin N => w (Fin.castLE hNM t)) ≤ walkLastNonneg w := by
  set d := walkLastNonneg (fun t : Fin N => w (Fin.castLE hNM t))
  have hdN : d ≤ N := walkLastNonneg_le _
  have hsum : 0 ≤ walkSum w d := by
    rw [← walkSum_castLE hNM w hdN]
    exact zero_le_walkSum_walkLastNonneg _
  exact le_walkLastNonneg w (hdN.trans hNM) hsum

private theorem walkSum_add {N : ℕ} (w : Fin N → Bool) {k r : ℕ} (hkr : k + r ≤ N) :
    walkSum w (k + r) = walkSum w k +
      walkSum (fun t : Fin (N - k) => w ⟨k + t.val, by omega⟩) r := by
  induction r with
  | zero => simp [walkSum_zero]
  | succ r ih =>
    rw [← add_assoc, walkSum_succ w (by omega), ih (by omega),
      walkSum_succ (fun t : Fin (N - k) => w ⟨k + t.val, by omega⟩) (by omega), add_assoc]

/-! ### Central-binomial generating series (Appendix A) -/

private theorem two_mul_choose_neg_three_halves (k : ℕ) :
    2 * Ring.choose (-3 / 2 : ℝ) k * (-4 : ℝ) ^ k =
      ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrc : Ring.choose (-3 / 2 : ℝ) (k + 1) =
        Ring.choose (-3 / 2 : ℝ) k * (-3 / 2 - (k : ℝ)) / ((k : ℝ) + 1) := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-3 / 2 : ℝ) (k + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-3 / 2 : ℝ) k
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, h2, Nat.factorial_succ, nsmul_eq_mul,
        nsmul_eq_mul, pow_one, pow_zero, mul_one] at h1
      have hf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h1' : (k.factorial : ℝ) * Ring.choose (-3 / 2 : ℝ) k * (-3 / 2 - (k : ℝ)) =
          ((k : ℝ) + 1) * (k.factorial : ℝ) * Ring.choose (-3 / 2 : ℝ) (k + 1) := by
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
      have hcancel := mul_left_cancel₀ hf (show (k.factorial : ℝ) *
          (((k : ℝ) + 1) * Ring.choose (-3 / 2 : ℝ) (k + 1)) =
          (k.factorial : ℝ) * (Ring.choose (-3 / 2 : ℝ) k * (-3 / 2 - (k : ℝ))) by linarith [h1'])
      rw [eq_div_iff hk1]
      linarith
    have hcb : ((k + 2 : ℕ) : ℝ) * (Nat.centralBinom (k + 2) : ℝ) =
        2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (k + 1)
    simp only [Nat.centralBinom_eq_two_mul_choose] at hcb
    rw [hrc, pow_succ]
    have hmul :
        2 * (Ring.choose (-3 / 2 : ℝ) k * (-3 / 2 - (k : ℝ)) / ((k : ℝ) + 1)) *
            ((-4 : ℝ) ^ k * (-4 : ℝ)) =
          (2 * Ring.choose (-3 / 2 : ℝ) k * (-4 : ℝ) ^ k) *
            (2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
      field_simp
      ring
    rw [hmul, ih]
    push_cast at hcb ⊢
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
    linarith

/-- Exact generating series of Appendix A [AumullerLebedaPagh2021, Appendix A, p. 14]:
for `0 ≤ p < 1 / 2` and `q = 1 - p`, `∑' j, j * C(2j, j) * (p q)^j = 2 p q / (q - p)^3`. -/
theorem hasSum_mul_centralBinom_mul_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) :
    HasSum (fun j : ℕ => (j : ℝ) * ((2 * j).choose j : ℝ) * (p * (1 - p)) ^ j)
      (2 * p * (1 - p) / (1 - 2 * p) ^ 3) := by
  set z : ℝ := p * (1 - p)
  have h12p : 0 < 1 - 2 * p := by linarith
  have h14z : 1 - 4 * z = (1 - 2 * p) ^ 2 := by
    dsimp only [z]
    ring
  have hz0 : 0 ≤ z := mul_nonneg hp0 (by linarith)
  have hz4 : 4 * z < 1 := by nlinarith [sq_pos_of_pos h12p]
  have hbase := (Real.hasSum_choose_mul_pow (a := -3 / 2) (x := -4 * z)
    (by
      rw [show (-4 : ℝ) * z = -(4 * z) by ring, abs_neg, abs_of_nonneg (by positivity)]
      exact hz4)).mul_left (2 * z)
  have hrhs : 2 * z * (1 + -4 * z) ^ (-3 / 2 : ℝ) = 2 * p * (1 - p) / (1 - 2 * p) ^ 3 := by
    rw [show 1 + -4 * z = (1 - 2 * p) ^ 2 by linarith [h14z],
      ← Real.rpow_natCast (1 - 2 * p) 2, ← Real.rpow_mul h12p.le]
    norm_num
    dsimp only [z]
    ring
  rw [hrhs] at hbase
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hbase.congr_fun fun k => ?_
  calc ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) * (p * (1 - p)) ^ (k + 1)
      = (2 * Ring.choose (-3 / 2 : ℝ) k * (-4 : ℝ) ^ k) * (z * z ^ k) := by
          rw [two_mul_choose_neg_three_halves k, pow_succ']
    _ = 2 * z * (Ring.choose (-3 / 2 : ℝ) k * (-4 * z) ^ k) := by
          rw [mul_pow (-4 : ℝ) z k]
          ring

/-- Generating series of central binomial coefficients:
`∑' j, C(2j, j) * (p (1 - p))^j = 1 / (1 - 2p)` for `0 ≤ p < 1 / 2`. -/
private theorem hasSum_centralBinom_mul_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) :
    HasSum (fun j : ℕ => ((2 * j).choose j : ℝ) * (p * (1 - p)) ^ j) (1 / (1 - 2 * p)) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  set z : ℝ := Real.sqrt (4 * p * (1 - p))
  have h4pq0 : 0 ≤ 4 * p * (1 - p) := by nlinarith
  have h4pq1 : 4 * p * (1 - p) < 1 := by nlinarith [sq_pos_of_pos h12p]
  have hz2 : z ^ 2 = 4 * p * (1 - p) := Real.sq_sqrt h4pq0
  have hz_abs : |z| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    by_contra h
    push Not at h
    have hsq : 1 ≤ z ^ 2 := by nlinarith
    linarith
  have h := Real.hasSum_centralBinom_div_four_pow_mul_pow_two_mul hz_abs
  have hrhs : 1 / Real.sqrt (1 - z ^ 2) = 1 / (1 - 2 * p) := by
    rw [hz2, show 1 - 4 * p * (1 - p) = (1 - 2 * p) ^ 2 by ring, Real.sqrt_sq h12p.le]
  rw [hrhs] at h
  refine h.congr_fun fun j => ?_
  rw [Nat.centralBinom_eq_two_mul_choose, pow_mul, hz2,
    show 4 * p * (1 - p) = 4 * (p * (1 - p)) by ring, mul_pow (4 : ℝ)]
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h4j]

/-! ### Finite-horizon decomposition and `stayNegProb` limit -/

/-- Probability that an i.i.d. `coin p` walk of length `r` stays strictly negative for all steps
`1 ≤ d ≤ r`. -/
@[expose] noncomputable def stayNegProb (p : I) (r : ℕ) : ℝ :=
  ((iid (coin p) r).toOuterMeasure
    {w : Fin r → Bool | ∀ d, 1 ≤ d → d ≤ r → walkSum w d < 0}).toReal

/-- `stayNegProb p` is antitone in the horizon length `r`. -/
theorem stayNegProb_antitone (p : I) : Antitone (stayNegProb p) := by
  refine antitone_nat_of_succ_le fun r => ?_
  have hmap : (iid (coin p) (r + 1)).map
      (fun w : Fin (r + 1) → Bool => fun t : Fin r => w (Fin.castLE (Nat.le_succ r) t)) =
      iid (coin p) r := by
    ext v
    rw [← iid_map_init (coin p) r]
    rfl
  rw [stayNegProb, stayNegProb, ← hmap, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((iid (coin p) (r + 1)).toOuterMeasure.mono ?_)
  intro w hw d hd1 hdr
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, walkSum_castLE (Nat.le_succ r) w hdr] using
    hw d hd1 (hdr.trans (Nat.le_succ r))

/-- Return probability to zero at step `2 * j` of a `coin p` random walk:
`P(walkSum w (2 * j) = 0) = C(2 * j, j) * (p * (1 - p))^j`. -/
theorem iid_coin_walkSum_zero_even (p : I) (j : ℕ) :
    ((iid (coin p) (2 * j)).toOuterMeasure
      {w : Fin (2 * j) → Bool | walkSum w (2 * j) = 0}).toReal =
      ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j := by
  have hev : {w : Fin (2 * j) → Bool | walkSum w (2 * j) = 0} =
      {w | Cslib.BitString.weight w = j} := Set.ext fun w => by
    have hcard : (Finset.univ.filter fun t : Fin (2 * j) => w t = true).card +
        (Finset.univ.filter fun t : Fin (2 * j) => w t = false).card = 2 * j := by
      simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * j)))) (fun t => w t = true)
    have h1 : (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * j) => w t = true),
        if w t then (1 : ℤ) else -1) =
        ((Finset.univ.filter fun t : Fin (2 * j) => w t = true).card : ℤ) := by
      rw [Finset.sum_congr rfl fun t ht => ite_eq_left (Finset.mem_filter.mp ht).2]
      simp
    have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * j) => ¬ w t = true),
        if w t then (1 : ℤ) else -1) =
        -((Finset.univ.filter fun t : Fin (2 * j) => w t = false).card : ℤ) := by
      have hf : Finset.univ.filter (fun t : Fin (2 * j) => ¬ w t = true) =
          Finset.univ.filter (fun t : Fin (2 * j) => w t = false) :=
        Finset.filter_congr fun t _ => by cases w t <;> simp
      rw [hf, Finset.sum_congr rfl fun t ht => by
        rw [ite_eq_right (by simp [(Finset.mem_filter.mp ht).2])]]
      simp
    have hws : walkSum w (2 * j) =
        ((Finset.univ.filter fun t : Fin (2 * j) => w t = true).card : ℤ) -
          ((Finset.univ.filter fun t : Fin (2 * j) => w t = false).card : ℤ) := by
      simp only [walkSum, Fin.is_lt, ↓reduceIte]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Fin (2 * j) => w t = true), h1, h2]
      ring
    have hw : Cslib.BitString.weight w =
        (Finset.univ.filter fun t : Fin (2 * j) => w t = true).card := rfl
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hev, iid_coin_weight_toReal p (2 * j) (fun k => k = j), Finset.sum_filter,
    Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun hj =>
      absurd (Finset.mem_range.mpr (by omega)) hj)]
  simp only [↓reduceIte]
  rw [show 2 * j - j = j by omega, mul_pow]
  ring

private theorem walkSum_even_of_eq_zero {N : ℕ} (w : Fin N → Bool) {k : ℕ} (hk : k ≤ N)
    (h0 : walkSum w k = 0) : Even k := by
  have hpar : ∀ r : ℕ, r ≤ N → (walkSum w r : ℤ) % 2 = (r : ℤ) % 2 := by
    intro r hr
    induction r with
    | zero => simp [walkSum_zero]
    | succ r ih =>
      rw [walkSum_succ w (by omega)]
      have hih := ih (by omega)
      cases w ⟨r, by omega⟩ <;> simp <;> omega
  have h := hpar k hk
  rw [h0] at h
  exact Nat.even_iff.mpr (by omega)

private theorem walkLastNonneg_eq_iff_prefix_suffix {M k : ℕ} (hk : k < M) (w : Fin M → Bool) :
    walkLastNonneg w = k ↔
      walkSum (fun t : Fin k => w (Fin.castLE hk.le t)) k = 0 ∧
        ∀ d, 1 ≤ d → d ≤ M - k →
          walkSum (fun t : Fin (M - k) => w ⟨k + t.val, by omega⟩) d < 0 := by
  constructor
  · intro heq
    have hge : 0 ≤ walkSum w k := heq ▸ zero_le_walkSum_walkLastNonneg w
    have hlt : walkSum w (k + 1) < 0 :=
      walkSum_lt_zero_of_walkLastNonneg_lt w (Nat.succ_le_of_lt hk) (by omega)
    rw [walkSum_succ w hk] at hlt
    have hzero : walkSum w k = 0 := by
      cases hwk : w ⟨k, hk⟩
      · simp only [hwk, Bool.false_eq_true, ↓reduceIte] at hlt
        omega
      · simp only [hwk, ↓reduceIte] at hlt
        omega
    refine ⟨(walkSum_castLE hk.le w le_rfl).trans hzero, fun d hd1 hdr => ?_⟩
    have hlt' : walkSum w (k + d) < 0 :=
      walkSum_lt_zero_of_walkLastNonneg_lt w (by omega) (by omega)
    rw [walkSum_add w (by omega), hzero, zero_add] at hlt'
    exact hlt'
  · rintro ⟨hpref, hsuff⟩
    rw [walkSum_castLE hk.le w le_rfl] at hpref
    refine le_antisymm ?_ (le_walkLastNonneg w hk.le (le_of_eq hpref.symm))
    by_contra hgt
    push Not at hgt
    have hd1 : 1 ≤ walkLastNonneg w - k := by omega
    have hdr : walkLastNonneg w - k ≤ M - k := by
      have := walkLastNonneg_le w
      omega
    have hneg := hsuff (walkLastNonneg w - k) hd1 hdr
    have hadd := walkSum_add w (k := k) (r := walkLastNonneg w - k) (by omega)
    rw [Nat.add_sub_of_le hgt.le, hpref, zero_add] at hadd
    linarith [zero_le_walkSum_walkLastNonneg w]

private def splitFinBool {M k : ℕ} (hk : k ≤ M) :
    (Fin M → Bool) ≃ (Fin k → Bool) × (Fin (M - k) → Bool) where
  toFun w := (fun t => w (Fin.castLE hk t), fun t => w ⟨k + t.val, by omega⟩)
  invFun uv t := if ht : t.val < k then uv.1 ⟨t.val, ht⟩ else uv.2 ⟨t.val - k, by omega⟩
  left_inv w := funext fun t => by
    by_cases ht : t.val < k
    · simp [ht]
    · simp only [ht, ↓reduceDIte]
      congr 1
      exact Fin.ext <| by
        dsimp only
        omega
  right_inv := fun ⟨u, v⟩ => Prod.ext
    (funext fun t => by simp [t.isLt])
    (funext fun t => by
      have hge : ¬ k + t.val < k := by omega
      simp only [hge, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp))

private theorem iid_splitFinBool_apply (p : I) {M k : ℕ} (hk : k ≤ M) (w : Fin M → Bool) :
    iid (coin p) M w =
      iid (coin p) k (splitFinBool hk w).1 * iid (coin p) (M - k) (splitFinBool hk w).2 := by
  simp only [iid_apply]
  have hcard : (Finset.univ : Finset (Fin M)) =
      (Finset.univ.filter fun t : Fin M => t.val < k) ∪
        (Finset.univ.filter fun t : Fin M => ¬ t.val < k) := by
    ext t
    by_cases ht : t.val < k
    · simp [ht]
    · simp [ht]
      omega
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin M => t.val < k)
      (Finset.univ.filter fun t : Fin M => ¬ t.val < k) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  conv_lhs => rw [hcard, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ => ⟨Fin.castLE hk t, by simp [t.isLt], rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun t ht => ⟨t.val - k, by
        have := (Finset.mem_filter.mp ht).2
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ h => by
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        have hv : t₁.val - k = t₂.val - k := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun t _ => ⟨⟨k + t.val, by omega⟩, by simp, Fin.ext (by simp)⟩)
      (fun t ht => by
        have h1 := (Finset.mem_filter.mp ht).2
        congr 2
        exact Fin.ext <| by
          dsimp only
          omega)

/-- Exact factorization of `P(walkLastNonneg w = k)` for `k < M` into the return probability to
zero at step `k` and the negative-excursion probability `stayNegProb p (M - k)`. -/
theorem iid_coin_walkLastNonneg_eq_of_lt (p : I) {M k : ℕ} (hk : k < M) :
    ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal =
      if k % 2 = 0 then
        ((k.choose (k / 2) : ℝ) * ((p : ℝ) * (1 - p)) ^ (k / 2)) * stayNegProb p (M - k)
      else 0 := by
  classical
  by_cases hpar : k % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hkj : k = 2 * (k / 2) := by omega
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have hsum_eq :
        ∑ w : Fin M → Bool,
            ((iid (coin p) M w).toReal * if w ∈ {w | walkLastNonneg w = k} then (1 : ℝ) else 0) =
          ∑ uv : (Fin k → Bool) × (Fin (M - k) → Bool),
            if walkSum uv.1 k = 0 ∧ ∀ d, 1 ≤ d → d ≤ M - k → walkSum uv.2 d < 0 then
              (iid (coin p) k uv.1).toReal * (iid (coin p) (M - k) uv.2).toReal
            else 0 :=
      Fintype.sum_equiv (splitFinBool hk.le) _ _ fun w => by
        simp only [Set.mem_ofPred_eq, walkLastNonneg_eq_iff_prefix_suffix hk w,
          iid_splitFinBool_apply p hk.le w, ENNReal.toReal_mul, mul_ite, mul_one, mul_zero,
          splitFinBool, Equiv.coe_fn_mk]
        congr 1
    rw [hsum_eq, Fintype.sum_prod_type]
    have hsep :
        ∑ u : Fin k → Bool, ∑ v : Fin (M - k) → Bool,
          (if walkSum u k = 0 ∧ ∀ d, 1 ≤ d → d ≤ M - k → walkSum v d < 0 then
            (iid (coin p) k u).toReal * (iid (coin p) (M - k) v).toReal
          else 0) =
        (∑ u : Fin k → Bool, (iid (coin p) k u).toReal *
            if walkSum u k = 0 then (1 : ℝ) else 0) *
          (∑ v : Fin (M - k) → Bool, (iid (coin p) (M - k) v).toReal *
            if ∀ d, 1 ≤ d → d ≤ M - k → walkSum v d < 0 then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : walkSum u k = 0 <;> by_cases hv : ∀ d, 1 ≤ d → d ≤ M - k → walkSum v d < 0 <;>
        simp [hu, hv]
    have h1 : (∑ u : Fin k → Bool, (iid (coin p) k u).toReal *
        if walkSum u k = 0 then (1 : ℝ) else 0) =
        ((iid (coin p) k).toOuterMeasure {u : Fin k → Bool | walkSum u k = 0}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Set.mem_ofPred_eq]
    have h2 : (∑ v : Fin (M - k) → Bool, (iid (coin p) (M - k) v).toReal *
        if ∀ d, 1 ≤ d → d ≤ M - k → walkSum v d < 0 then (1 : ℝ) else 0) =
        stayNegProb p (M - k) := by
      rw [stayNegProb, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> rfl
    rw [hsep, h1, h2]
    congr 1
    have heven : ∀ j : ℕ, k = 2 * j →
        ((iid (coin p) k).toOuterMeasure {u : Fin k → Bool | walkSum u k = 0}).toReal =
          (k.choose (k / 2) : ℝ) * ((p : ℝ) * (1 - p)) ^ (k / 2) := by
      rintro j rfl
      simpa only [Nat.mul_div_right _ two_pos] using iid_coin_walkSum_zero_even p j
    exact heven (k / 2) hkj
  · simp only [hpar, ↓reduceIte]
    have hempty : {w : Fin M → Bool | walkLastNonneg w = k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => by
        have h0 := ((walkLastNonneg_eq_iff_prefix_suffix hk w).mp hw).1
        exact hpar (Nat.even_iff.mp (walkSum_even_of_eq_zero _ le_rfl h0))
    simp [hempty]

/-- Chernoff upper bound for a negatively drifted `coin p` walk (`p < 1 / 2`):
`P(0 ≤ walkSum w M) ≤ (2 * √(p * (1 - p)))^M`. -/
theorem iid_coin_walkSum_nonneg_le {p : I} (hp1 : (p : ℝ) < 1 / 2) (M : ℕ) :
    ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | 0 ≤ walkSum w M}).toReal ≤
      (2 * Real.sqrt ((p : ℝ) * (1 - p))) ^ M := by
  rcases p.property.1.eq_or_lt with hp_eq | hp_pos
  · cases M with
    | zero =>
      simpa only [pow_zero, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (iid (coin p) 0) _)
    | succ M =>
      have hsub : {w : Fin (M + 1) → Bool | 0 ≤ walkSum w (M + 1)} ∩
          (iid (coin p) (M + 1)).support = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw, hs⟩ => by
        rw [← piFin_const, mem_support_piFin_iff] at hs
        have hall : ∀ t, w t = false := fun t => by
          cases hwt : w t
          · rfl
          · exact absurd (by simp [hwt, ← hp_eq, coin_apply]) ((PMF.mem_support_iff _ _).mp (hs t))
        have hneg : walkSum w (M + 1) = -((M + 1 : ℕ) : ℤ) := by
          simp only [walkSum, Fin.is_lt, ↓reduceIte, hall, Bool.false_eq_true, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
        change 0 ≤ walkSum w (M + 1) at hw
        omega
      rw [← PMF.toOuterMeasure_apply_inter_support, hsub]
      simp [← hp_eq]
  · have hq_pos : 0 < 1 - (p : ℝ) := by linarith
    set r : ℝ := Real.sqrt ((1 - (p : ℝ)) / p)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)
    have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr ((one_le_div hp_pos).mpr (by linarith))
    have hprod_eq (w : Fin M → Bool) :
        r ^ walkSum w M = ∏ t : Fin M, if w t then r else r⁻¹ := by
      have hz : ∀ s : Finset (Fin M),
          r ^ (∑ t ∈ s, if w t then (1 : ℤ) else -1) = ∏ t ∈ s, if w t then r else r⁻¹ := fun s =>
        Finset.induction_on s (by simp) fun a s ha ih => by
          rw [Finset.sum_insert ha, zpow_add₀ hr_pos.ne', Finset.prod_insert ha, ih]
          cases w a <;> simp
      simpa only [walkSum, Fin.is_lt, ↓reduceIte] using hz Finset.univ
    have hmgf : ∑ w : Fin M → Bool, (iid (coin p) M w).toReal * r ^ walkSum w M =
        (2 * Real.sqrt ((p : ℝ) * (1 - p))) ^ M := by
      simp_rw [iid_apply, ENNReal.toReal_prod, hprod_eq, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun _ b => (coin p b).toReal * (if b then r else r⁻¹),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Fintype.sum_bool]
      simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
      have hsq : ∀ a : ℝ, 0 ≤ a → a ^ 2 = (p : ℝ) * (1 - p) →
          a = Real.sqrt ((p : ℝ) * (1 - p)) := fun a ha h =>
        ((Real.sqrt_eq_iff_eq_sq (by positivity) ha).mpr h.symm).symm
      have hr1' := hsq ((p : ℝ) * r) (by positivity) (by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hq_pos.le hp_pos.le)]
        field_simp [hp_pos.ne'])
      have hr2' := hsq ((1 - (p : ℝ)) * r⁻¹) (by positivity) (by
        rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hq_pos.le hp_pos.le)]
        field_simp [hp_pos.ne', hq_pos.ne'])
      linarith
    rw [toOuterMeasure_toReal_eq_sum_ite, ← hmgf]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : 0 ≤ walkSum w M
    · simpa only [Set.mem_ofPred_eq, hw, ↓reduceIte, mul_one] using
        le_mul_of_one_le_right (a := (iid (coin p) M w).toReal) ENNReal.toReal_nonneg <| by
          rw [← Int.toNat_of_nonneg hw, zpow_natCast]
          exact one_le_pow₀ hr1
    · simpa only [Set.mem_ofPred_eq, hw, ↓reduceIte, mul_zero] using
        mul_nonneg (a := (iid (coin p) M w).toReal) ENNReal.toReal_nonneg (zpow_nonneg hr_pos.le _)

/-- Upper limit bound on `stayNegProb`: for `p < 1 / 2` and any `ε > 0`, there exists a horizon
`R` with `stayNegProb p R ≤ (1 - 2 * p) + ε`. -/
theorem exists_stayNegProb_le {p : I} (hp1 : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, stayNegProb p R ≤ (1 - 2 * (p : ℝ)) + ε := by
  have h12p : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hinv : Filter.Tendsto
      (fun K : ℕ => (∑ j ∈ Finset.range K, ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j)⁻¹)
      Filter.atTop (nhds (1 - 2 * (p : ℝ))) := by
    simpa only [one_div, inv_inv] using
      (hasSum_centralBinom_mul_pow p.property.1 hp1).tendsto_sum_nat.inv₀ (by positivity)
  obtain ⟨K, hK⟩ := (hinv.eventually (gt_mem_nhds
    (by linarith : 1 - 2 * (p : ℝ) < 1 - 2 * p + ε))).exists_forall_of_atTop
  refine ⟨2 * (K + 1) + 1, ?_⟩
  set M := 2 * (K + 1) + 1
  have hpq0 : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
  have hpart : ∑ k ∈ Finset.range (M + 1),
      ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal = 1 := by
    rw [← sum_toReal (iid (coin p) M)]
    simp_rw [toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ =>
      (Finset.sum_eq_single (walkLastNonneg w) (fun k _ hk => by simp [Ne.symm hk])
        (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (walkLastNonneg_le w)))
          hnot)).trans (by simp)
  have hge_sum : stayNegProb p M *
      (∑ j ∈ Finset.range (K + 1), ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j) ≤ 1 := by
    calc stayNegProb p M *
            (∑ j ∈ Finset.range (K + 1), ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j)
        = ∑ j ∈ Finset.range (K + 1),
            stayNegProb p M * (((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1),
            ((iid (coin p) M).toOuterMeasure
              {w : Fin M → Bool | walkLastNonneg w = 2 * j}).toReal := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [iid_coin_walkLastNonneg_eq_of_lt p (Nat.mul_lt_mul_of_pos_left
            (Finset.mem_range.mp hj) two_pos |>.trans (Nat.lt_succ_self _))]
          simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ two_pos]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (stayNegProb_antitone p (Nat.sub_le M (2 * j)))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpq0 j))
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal := by
          rw [← Finset.sum_image (f := fun k =>
            ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal)
            (g := fun j => 2 * j) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left two_pos h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
            (fun _ _ _ => ENNReal.toReal_nonneg)
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.mul_lt_mul_of_pos_left
            (Finset.mem_range.mp hj) two_pos |>.trans (Nat.lt_succ_self _)))
      _ = 1 := hpart
  have hSpos : 0 < ∑ j ∈ Finset.range (K + 1),
      ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j := by
    have hle := Finset.single_le_sum
      (f := fun j => ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpq0 j))
      (Finset.mem_range.mpr (Nat.succ_pos K))
    simp at hle
    linarith
  have hinv := (le_div_iff₀ hSpos).mpr hge_sum
  rw [one_div] at hinv
  exact hinv.trans (hK (K + 1) (Nat.le_succ K)).le

/-! ### Unified finite-horizon limit bound for monotone observables -/

private theorem iid_map_castLE {α : Type*} (μ : PMF α) {N M : ℕ} (hNM : N ≤ M) :
    (iid μ M).map (fun w : Fin M → α => fun t : Fin N => w (Fin.castLE hNM t)) = iid μ N := by
  induction hNM with
  | refl =>
    have hfun : (fun (w : Fin N → α) (t : Fin N) => w (Fin.castLE le_rfl t)) = id := rfl
    rw [hfun, PMF.map_id]
  | @step M hNM ih =>
    have hcomp :
        (fun (w : Fin (M + 1) → α) (t : Fin N) => w (Fin.castLE (Nat.le_succ_of_le hNM) t)) =
          (fun (w : Fin M → α) (t : Fin N) => w (Fin.castLE hNM t)) ∘ Fin.init := rfl
    rw [hcomp, ← PMF.map_comp, iid_map_init, ih]

private theorem iid_coin_expect_walkLastNonneg_eq_sum (p : I) (M : ℕ) (g : ℕ → ℝ) :
    expect (iid (coin p) M) (fun w => g (walkLastNonneg w)) =
      ∑ k ∈ Finset.range (M + 1),
        ((iid (coin p) M).toOuterMeasure
          {w : Fin M → Bool | walkLastNonneg w = k}).toReal * g k := by
  simp_rw [expect, toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (walkLastNonneg w) (fun k _ hk => by simp [Ne.symm hk])
    (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (walkLastNonneg_le w))) hnot)]
  simp

private theorem iid_coin_walkLastNonneg_eq_top_le {p : I} (hp1 : (p : ℝ) < 1 / 2) (M : ℕ) :
    ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = M}).toReal ≤
      (2 * Real.sqrt ((p : ℝ) * (1 - p))) ^ M := by
  have hsub : {w : Fin M → Bool | walkLastNonneg w = M} ⊆
      {w : Fin M → Bool | 0 ≤ walkSum w M} := fun w hw => by
    change walkLastNonneg w = M at hw
    have h0 := zero_le_walkSum_walkLastNonneg w
    rwa [hw] at h0
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((iid (coin p) M).toOuterMeasure.mono hsub)).trans (iid_coin_walkSum_nonneg_le hp1 M)

private theorem iid_coin_tail_window_le {p : I} {M m R : ℕ} (hM : M = m + R)
    {g : ℕ → ℝ} (hg_lin : ∀ k, g k ≤ (k : ℝ) + 1)
    (hr1 : 2 * Real.sqrt ((p : ℝ) * (1 - p)) ≤ 1) :
    ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ m),
        ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal * g k ≤
      (R : ℝ) * ((M : ℝ) + 1) * (2 * Real.sqrt ((p : ℝ) * (1 - p))) ^ m := by
  set r : ℝ := 2 * Real.sqrt ((p : ℝ) * (1 - p))
  have hpq0 : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
  have hr0 : 0 ≤ r := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hcard_le : ((Finset.range M).filter (fun k => ¬ k ≤ m)).card ≤ R := by
    refine (Finset.card_le_card fun k hk => Finset.mem_Ico.mpr
      ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2),
        Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩).trans ?_
    rw [Nat.card_Ico, hM]
    omega
  refine (Finset.sum_le_sum fun k hk => ?_).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  rw [iid_coin_walkLastNonneg_eq_of_lt p hkM]
  by_cases hpar : k % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hkj : 2 * (k / 2) = k := by omega
    have hcb : (k.choose (k / 2) : ℝ) ≤ 4 ^ (k / 2) := by
      have := Nat.centralBinom_le_four_pow (k / 2)
      rw [Nat.centralBinom_eq_two_mul_choose, hkj] at this
      exact_mod_cast this
    have h4 : (4 : ℝ) ^ (k / 2) * ((p : ℝ) * (1 - p)) ^ (k / 2) = r ^ k := by
      have hr2 : (4 : ℝ) * ((p : ℝ) * (1 - p)) = r ^ 2 := by
        rw [show r = 2 * Real.sqrt ((p : ℝ) * (1 - p)) from rfl, mul_pow, Real.sq_sqrt hpq0]
        ring
      rw [← mul_pow, hr2, ← pow_mul, hkj]
    have hterm_nn : 0 ≤ (k.choose (k / 2) : ℝ) * ((p : ℝ) * (1 - p)) ^ (k / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpq0 _)
    rw [mul_comm]
    exact mul_le_mul ((hg_lin k).trans (by exact_mod_cast Nat.succ_le_succ hkM.le))
      ((mul_le_of_le_one_right hterm_nn
        ((ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans_eq
          ENNReal.toReal_one)).trans
        ((mul_le_mul_of_nonneg_right hcb (pow_nonneg hpq0 _)).trans
          (h4.trans_le (pow_le_pow_of_le_one hr0 hr1
            (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2).le))))
      (mul_nonneg hterm_nn ENNReal.toReal_nonneg) (by positivity)
  · simp only [hpar, ↓reduceIte, zero_mul]
    positivity

/-- Bulk-region bound: for `M = m + R` with `stayNegProb p R ≤ c`, the contribution of
`walkLastNonneg w ≤ m` to `E[g (walkLastNonneg)]` is at most `c * S`. -/
theorem iid_coin_bulk_expect_le {p : I} {M m R : ℕ} (hM : M = m + R) {c : ℝ}
    (hc : 0 ≤ c) (hR : stayNegProb p R ≤ c) {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) {S : ℝ}
    (hsum : HasSum (fun j : ℕ => ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j * g (2 * j)) S) :
    ∑ k ∈ (Finset.range M).filter (fun k => k ≤ m),
        ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal * g k ≤
      c * S := by
  have hpq0 : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
  set T := (Finset.range M).filter (fun k => k ≤ m ∧ k % 2 = 0)
  have hle_even :
      ∑ k ∈ (Finset.range M).filter (fun k => k ≤ m),
          ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = k}).toReal * g k ≤
        ∑ k ∈ T, c * (((2 * (k / 2)).choose (k / 2) : ℝ) *
          ((p : ℝ) * (1 - p)) ^ (k / 2) * g (2 * (k / 2))) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases hkm : k ≤ m
    · rw [iid_coin_walkLastNonneg_eq_of_lt p (Finset.mem_range.mp hk)]
      by_cases hpar : k % 2 = 0
      · simp only [hkm, hpar, and_self, ↓reduceIte]
        rw [show 2 * (k / 2) = k by omega, mul_right_comm, mul_comm (_ * _) (stayNegProb p _),
          mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((stayNegProb_antitone p (by omega : R ≤ M - k)).trans hR)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hpq0 _) (hg0 k)))
      · simp [hkm, hpar]
    · simp [hkm]
  refine hle_even.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← Finset.sum_image (f := fun j =>
      ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j * g (2 * j))
    (g := fun k => k / 2) (fun a ha b hb hab => by
      have := (Finset.mem_filter.mp ha).2.2
      have := (Finset.mem_filter.mp hb).2.2
      dsimp only at hab
      omega)]
  exact sum_le_hasSum _ (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hpq0 j)) (hg0 (2 * j))) hsum

/-- Unified finite-horizon expectation bound for any monotone nonnegative linearly-bounded
observable `g` of `walkLastNonneg`: if `∑' j, C(2j, j) (p (1 - p))^j * g (2j) = S`, then
`E[g (walkLastNonneg)] ≤ (1 - 2 p) * S`. -/
theorem iid_coin_expect_walkLastNonneg_le_of_hasSum {p : I} (hp1 : (p : ℝ) < 1 / 2)
    (N : ℕ) {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hg_mono : Monotone g)
    (hg_lin : ∀ k, g k ≤ (k : ℝ) + 1) {S : ℝ}
    (hsum : HasSum (fun j : ℕ => ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j * g (2 * j)) S) :
    expect (iid (coin p) N) (fun w => g (walkLastNonneg w)) ≤ (1 - 2 * (p : ℝ)) * S := by
  have h12p : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hpq0 : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
  have hS0 : 0 ≤ S := hsum.nonneg fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hpq0 j)) (hg0 (2 * j))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, hR⟩ := exists_stayNegProb_le hp1 (ε := ε / (2 * (S + 1))) (by positivity)
  set r : ℝ := 2 * Real.sqrt ((p : ℝ) * (1 - p))
  have hr0 : 0 ≤ r := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hr1 : r < 1 := by
    have hsq : r ^ 2 = 4 * (p : ℝ) * (1 - p) := by
      rw [show r = 2 * Real.sqrt ((p : ℝ) * (1 - p)) from rfl, mul_pow, Real.sq_sqrt hpq0]
      ring
    nlinarith [sq_pos_of_pos h12p]
  have htend : Filter.Tendsto (fun m : ℕ => ((R + 1 : ℕ) : ℝ) * ((m + R + 1 : ℕ) : ℝ) * r ^ m)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) * r ^ m) Filter.atTop (nhds 0) := by
      simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((R + 1 : ℕ) : ℝ)
    simpa only [mul_zero, add_zero] using
      ((h1.add h2).const_mul ((R + 1 : ℕ) : ℝ)).congr fun m => by
        push_cast
        ring
  obtain ⟨L, hL⟩ :=
    (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists_forall_of_atTop
  set m := max L N
  set M := m + R
  have hNM : N ≤ M := le_trans (le_max_right L N) (Nat.le_add_right m R)
  have hmono : expect (iid (coin p) N) (fun w => g (walkLastNonneg w)) ≤
      expect (iid (coin p) M) (fun w => g (walkLastNonneg w)) := by
    rw [← iid_map_castLE (coin p) hNM, expect, expect]
    have hpush := tsum_map_toReal_mul (iid (coin p) M) (Set.toFinite _)
      (fun w : Fin M → Bool => fun t : Fin N => w (Fin.castLE hNM t))
      (fun w => g (walkLastNonneg w))
    rw [tsum_fintype, tsum_fintype] at hpush
    rw [hpush]
    exact Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hg_mono (walkLastNonneg_castLE_le hNM w)) ENNReal.toReal_nonneg
  rw [iid_coin_expect_walkLastNonneg_eq_sum p M g, Finset.sum_range_succ,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => k ≤ m)] at hmono
  have hbulk := iid_coin_bulk_expect_le (M := M) (m := m) (R := R) rfl (by positivity) hR hg0 hsum
  have hmid := iid_coin_tail_window_le (p := p) (M := M) (m := m) (R := R) rfl hg_lin hr1.le
  have htop :
      ((iid (coin p) M).toOuterMeasure {w : Fin M → Bool | walkLastNonneg w = M}).toReal * g M ≤
        ((M : ℝ) + 1) * r ^ m :=
    (mul_comm _ _).le.trans <| mul_le_mul (hg_lin M)
      ((iid_coin_walkLastNonneg_eq_top_le hp1 M).trans
        (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right m R)))
      ENNReal.toReal_nonneg (by positivity)
  have hLm : (R : ℝ) * ((M : ℝ) + 1) * r ^ m + ((M : ℝ) + 1) * r ^ m < ε / 2 := by
    simpa only [M, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hL m (le_max_left L N)
  have hSfrac : ε / (2 * (S + 1)) * S ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **Finite-horizon expected last nonnegative step of a negatively drifted random walk**
[AumullerLebedaPagh2021, Lemma 4.6, p. 7]: for any horizon `N` and step-up probability
`p < 1 / 2`, `E[walkLastNonneg] ≤ 4 p (1 - p) / (1 - 2 p)^2`. -/
theorem iid_coin_lastNonneg_expect_le {p : I} (hp1 : (p : ℝ) < 1 / 2) (N : ℕ) :
    expect (iid (coin p) N) (fun w => (walkLastNonneg w : ℝ)) ≤
      4 * (p : ℝ) * (1 - p) / (1 - 2 * p) ^ 2 := by
  have h12p : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hsum : HasSum (fun j : ℕ => ((2 * j).choose j : ℝ) * ((p : ℝ) * (1 - p)) ^ j *
      ((2 * j : ℕ) : ℝ)) (4 * (p : ℝ) * (1 - p) / (1 - 2 * p) ^ 3) := by
    have h := (hasSum_mul_centralBinom_mul_pow p.property.1 hp1).mul_left 2
    refine (h.congr_fun fun j => by
      push_cast
      ring).trans_eq ?_
    congr 1
    ring
  have hle := iid_coin_expect_walkLastNonneg_le_of_hasSum hp1 N
    (fun k => Nat.cast_nonneg k) (fun _ _ h => Nat.cast_le.mpr h) (fun k => by linarith) hsum
  refine hle.trans_eq ?_
  field_simp [h12p.ne']

/-- Strict central-binomial upper bound: for every `a ≥ 1`, `C(2a, a) < 4^a / √π`. -/
theorem centralBinom_lt_four_pow_div_sqrt_pi {a : ℕ} (ha : 1 ≤ a) :
    ((2 * a).choose a : ℝ) < 4 ^ a / Real.sqrt Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  rw [lt_div_iff₀ hsqrt, ← Nat.centralBinom_eq_two_mul_choose]
  rcases ha.eq_or_lt with rfl | ha2
  · simp only [Nat.centralBinom, pow_one]
    have h2 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    have hlt : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
      exact Real.pi_lt_four
    nlinarith
  · have hsq := Real.sq_centralBinom_div_four_pow_le ha
    have ha_real : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
    have hlt_sq : ((Nat.centralBinom a : ℝ) / 4 ^ a) ^ 2 < 1 / Real.pi := by
      refine hsq.trans_lt ?_
      rw [div_lt_div_iff₀ (by positivity) hpi]
      nlinarith
    have hdiv_lt : (Nat.centralBinom a : ℝ) / 4 ^ a < 1 / Real.sqrt Real.pi := by
      by_contra h
      push Not at h
      have hsq' : (1 / Real.sqrt Real.pi) ^ 2 ≤ ((Nat.centralBinom a : ℝ) / 4 ^ a) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
      rw [div_pow, one_pow, Real.sq_sqrt hpi.le] at hsq'
      linarith
    rw [div_lt_div_iff₀ (by positivity) hsqrt] at hdiv_lt
    linarith

/-- Geometric-series upper bound on the tail of `∑ C(2j, j) (p (1 - p))^j` for `2 j ≥ τ > 0`. -/
theorem hasSum_centralBinom_tail_lt {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hτ : 0 < τ) :
    ∃ S : ℝ,
      HasSum (fun j : ℕ =>
        ((2 * j).choose j : ℝ) * (p * (1 - p)) ^ j *
          if τ ≤ ((2 * j : ℕ) : ℝ) then (1 : ℝ) else 0) S ∧
      S < (4 * p * (1 - p)) ^ ⌈τ / 2⌉₊ / (Real.sqrt Real.pi * (1 - 2 * p) ^ 2) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  have h4pq0 : 0 < 4 * p * (1 - p) := by nlinarith
  have h4pq1 : 4 * p * (1 - p) < 1 := by nlinarith [sq_pos_of_pos h12p]
  set j₀ : ℕ := ⌈τ / 2⌉₊
  have hj₀_pos : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let f : ℕ → ℝ := fun j =>
    ((2 * j).choose j : ℝ) * (p * (1 - p)) ^ j * if τ ≤ ((2 * j : ℕ) : ℝ) then (1 : ℝ) else 0
  have hf_sum : Summable f :=
    (hasSum_centralBinom_mul_pow hp0.le hp1).summable.of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by nlinarith) j))
        (by split_ifs <;> norm_num))
      (fun j => by
        dsimp only [f]
        split_ifs
        · simp
        · rw [mul_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by nlinarith) j))
  have hshift : HasSum (fun n : ℕ => f (n + j₀)) (∑' n : ℕ, f (n + j₀)) :=
    (hf_sum.comp_injective (add_left_injective j₀)).hasSum
  have hsum_f : HasSum f (∑' n : ℕ, f (n + j₀)) := by
    rw [← hasSum_nat_add_iff' j₀]
    have hzero : ∑ i ∈ Finset.range j₀, f i = 0 := Finset.sum_eq_zero fun i hi => by
      have hceil : (i : ℝ) < τ / 2 := Nat.lt_ceil.mp (Finset.mem_range.mp hi)
      have hnot : ¬ τ ≤ ((2 * i : ℕ) : ℝ) := by
        push_cast
        linarith
      simp only [f, hnot, ↓reduceIte, mul_zero]
    simpa [hzero] using hshift
  have hgeom : HasSum (fun n : ℕ => (4 * p * (1 - p)) ^ (n + j₀) / Real.sqrt Real.pi)
      ((4 * p * (1 - p)) ^ j₀ / (Real.sqrt Real.pi * (1 - 2 * p) ^ 2)) := by
    have hg := ((hasSum_geometric_of_lt_one h4pq0.le h4pq1).mul_left
      ((4 * p * (1 - p)) ^ j₀)).div_const (Real.sqrt Real.pi)
    have hval : (4 * p * (1 - p)) ^ j₀ * (1 - 4 * p * (1 - p))⁻¹ / Real.sqrt Real.pi =
        (4 * p * (1 - p)) ^ j₀ / (Real.sqrt Real.pi * (1 - 2 * p) ^ 2) := by
      rw [show 1 - 4 * p * (1 - p) = (1 - 2 * p) ^ 2 by ring]
      field_simp [h12p.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hval] at hg
    exact hg.congr_fun fun n => by rw [pow_add, mul_comm ((4 * p * (1 - p)) ^ n)]
  have hterm_lt : ∀ n : ℕ, f (n + j₀) < (4 * p * (1 - p)) ^ (n + j₀) / Real.sqrt Real.pi := by
    intro n
    have hge : τ ≤ ((2 * (n + j₀) : ℕ) : ℝ) := by
      have hceil : τ / 2 ≤ (j₀ : ℝ) := Nat.le_ceil (τ / 2)
      push_cast
      linarith
    simp only [f, hge, ↓reduceIte, mul_one]
    calc ((2 * (n + j₀)).choose (n + j₀) : ℝ) * (p * (1 - p)) ^ (n + j₀)
        < (4 ^ (n + j₀) / Real.sqrt Real.pi) * (p * (1 - p)) ^ (n + j₀) :=
          mul_lt_mul_of_pos_right (centralBinom_lt_four_pow_div_sqrt_pi (by omega))
            (pow_pos (by nlinarith) _)
      _ = (4 * p * (1 - p)) ^ (n + j₀) / Real.sqrt Real.pi := by
          rw [div_mul_eq_mul_div, ← mul_pow, mul_assoc]
  refine ⟨∑' n : ℕ, f (n + j₀), hsum_f, ?_⟩
  rw [← hgeom.tsum_eq]
  exact hshift.summable.tsum_lt_tsum (i := 0) (fun n => (hterm_lt n).le) (hterm_lt 0) hgeom.summable

/-- **Finite-horizon tail bound for the last nonnegative step of a negatively drifted random walk**
[AumullerLebedaPagh2021, Lemma 4.9, p. 8]: for `0 < p < 1 / 2`, horizon `N`, and `0 < τ`,
`Pr[τ ≤ walkLastNonneg] < (4 p (1 - p))^(τ / 2) / (√π (1 - 2 p))`. -/
theorem iid_coin_lastNonneg_tail_lt {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((iid (coin p) N).toOuterMeasure {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal <
      (4 * (p : ℝ) * (1 - p)) ^ (τ / 2) / (Real.sqrt Real.pi * (1 - 2 * p)) := by
  have h12p : 0 < 1 - 2 * (p : ℝ) := by linarith
  have h4pq0 : 0 < 4 * (p : ℝ) * (1 - p) := by nlinarith
  have h4pq1 : 4 * (p : ℝ) * (1 - p) < 1 := by nlinarith [sq_pos_of_pos h12p]
  obtain ⟨S, hsum_f, hstrict⟩ := hasSum_centralBinom_tail_lt hp0 hp1 hτ
  have hmon : Monotone (fun k : ℕ => if τ ≤ (k : ℝ) then (1 : ℝ) else 0) := fun a b hab => by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans (Nat.cast_le.mpr hab)) h2
    · norm_num
    · exact le_rfl
  have heq : ((iid (coin p) N).toOuterMeasure
        {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal =
      expect (iid (coin p) N) (fun w => if τ ≤ (walkLastNonneg w : ℝ) then (1 : ℝ) else 0) := by
    rw [toOuterMeasure_toReal_eq_sum_ite, expect]
    rfl
  have hle_tail :
      ((iid (coin p) N).toOuterMeasure {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal ≤
        (1 - 2 * (p : ℝ)) * S := by
    rw [heq]
    exact iid_coin_expect_walkLastNonneg_le_of_hasSum hp1 N
      (fun k => by split_ifs <;> norm_num) hmon
      (fun k => by split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k]) hsum_f
  have hpow_le : (4 * (p : ℝ) * (1 - p)) ^ ⌈τ / 2⌉₊ ≤ (4 * (p : ℝ) * (1 - p)) ^ (τ / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h4pq0 h4pq1.le (Nat.le_ceil (τ / 2))
  calc ((iid (coin p) N).toOuterMeasure {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal
      ≤ (1 - 2 * (p : ℝ)) * S := hle_tail
    _ < (1 - 2 * (p : ℝ)) *
          ((4 * (p : ℝ) * (1 - p)) ^ ⌈τ / 2⌉₊ / (Real.sqrt Real.pi * (1 - 2 * p) ^ 2)) :=
        mul_lt_mul_of_pos_left hstrict h12p
    _ = (4 * (p : ℝ) * (1 - p)) ^ ⌈τ / 2⌉₊ / (Real.sqrt Real.pi * (1 - 2 * p)) := by
        field_simp [h12p.ne']
    _ ≤ (4 * (p : ℝ) * (1 - p)) ^ (τ / 2) / (Real.sqrt Real.pi * (1 - 2 * p)) :=
        div_le_div_of_nonneg_right hpow_le (by positivity)

/-! ### Monotone coupling for heterogeneous independent coins -/

private theorem exists_coin_monotone_coupling {p₁ p₂ : I} (hle : (p₁ : ℝ) ≤ (p₂ : ℝ)) :
    ∃ γ : PMF (Bool × Bool), IsCoupling γ (coin p₁) (coin p₂) ∧
      ∀ uv ∈ γ.support, uv.1 ≤ uv.2 := by
  have hp1 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have hsub : 0 ≤ (p₂ : ℝ) - (p₁ : ℝ) := sub_nonneg.mpr hle
  have hq2 : 0 ≤ 1 - (p₂ : ℝ) := sub_nonneg.mpr p₂.property.2
  let w : Fin 3 → ℝ≥0∞ :=
    ![ENNReal.ofReal p₁, ENNReal.ofReal ((p₂ : ℝ) - p₁), ENNReal.ofReal (1 - p₂)]
  have hw : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add hp1 hsub, ← ENNReal.ofReal_add (by linarith) hq2]
    norm_num
  let pts : Fin 3 → Bool × Bool := ![(true, true), (false, true), (false, false)]
  refine ⟨(PMF.ofFintype w hw).map pts, ⟨?_, ?_⟩, ?_⟩
  · ext b
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [Function.comp_apply, pts, PMF.ofFintype_apply, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, coin_apply]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← ENNReal.ofReal_add hsub hq2, show (p₂ : ℝ) - p₁ + (1 - p₂) = 1 - p₁ by ring]
    · simp
  · ext b
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [Function.comp_apply, pts, PMF.ofFintype_apply, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, coin_apply]
    cases b
    · simp
    · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_add hp1 hsub, show (p₁ : ℝ) + ((p₂ : ℝ) - p₁) = p₂ by ring]
  · intro uv huv
    rw [PMF.mem_support_map_iff] at huv
    obtain ⟨i, -, rfl⟩ := huv
    fin_cases i <;> decide

private theorem exists_piFin_coin_monotone_coupling {N : ℕ} (ps : Fin N → I) (p : I)
    (hle : ∀ t, (ps t : ℝ) ≤ (p : ℝ)) :
    ∃ γ : PMF ((Fin N → Bool) × (Fin N → Bool)),
      IsCoupling γ (piFin fun t => coin (ps t)) (iid (coin p) N) ∧
      ∀ uv ∈ γ.support, ∀ t, uv.1 t ≤ uv.2 t := by
  choose c hcoup hord using fun t : Fin N => exists_coin_monotone_coupling (hle t)
  refine ⟨(piFin c).map (fun v => (fun t => (v t).1, fun t => (v t).2)), ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    change (piFin c).map (fun v t => Prod.fst (v t)) = _
    rw [← piFin_map]
    exact congrArg piFin (funext fun t => (hcoup t).1)
  · rw [PMF.map_comp, ← piFin_const]
    change (piFin c).map (fun v t => Prod.snd (v t)) = _
    rw [← piFin_map]
    exact congrArg piFin (funext fun t => (hcoup t).2)
  · intro uv huv t
    rw [PMF.mem_support_map_iff] at huv
    obtain ⟨v, hv, rfl⟩ := huv
    exact hord t (v t) ((mem_support_piFin_iff c v).mp hv t)

/-- Monotone-coupling expectation domination for heterogeneous independent coins `ps t ≤ p < 1 / 2`.
-/
theorem piFin_coin_lastNonneg_expect_le {N : ℕ} (ps : Fin N → I) {p : I}
    (hp1 : (p : ℝ) < 1 / 2) (hle : ∀ t, (ps t : ℝ) ≤ (p : ℝ)) :
    expect (piFin fun t => coin (ps t)) (fun w => (walkLastNonneg w : ℝ)) ≤
      4 * (p : ℝ) * (1 - p) / (1 - 2 * p) ^ 2 := by
  obtain ⟨γ, ⟨h1, h2⟩, hord⟩ := exists_piFin_coin_monotone_coupling ps p hle
  have hexp_le :
      expect (piFin fun t => coin (ps t)) (fun w => (walkLastNonneg w : ℝ)) ≤
        expect (iid (coin p) N) (fun w => (walkLastNonneg w : ℝ)) := by
    rw [← h1, ← h2, expect, expect]
    have hpush1 := tsum_map_toReal_mul γ (Set.toFinite _) Prod.fst (fun w => (walkLastNonneg w : ℝ))
    have hpush2 := tsum_map_toReal_mul γ (Set.toFinite _) Prod.snd (fun w => (walkLastNonneg w : ℝ))
    rw [tsum_fintype, tsum_fintype] at hpush1 hpush2
    rw [hpush1, hpush2]
    refine Finset.sum_le_sum fun uv _ => ?_
    by_cases huv : uv ∈ γ.support
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (walkLastNonneg_mono (hord uv huv)))
        ENNReal.toReal_nonneg
    · simp [(γ.apply_eq_zero_iff uv).mpr huv]
  exact hexp_le.trans (iid_coin_lastNonneg_expect_le hp1 N)

/-- Monotone-coupling tail domination for heterogeneous independent coins `ps t ≤ p` with
`0 < p < 1 / 2` and `0 < τ`. -/
theorem piFin_coin_lastNonneg_tail_lt {N : ℕ} (ps : Fin N → I) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hle : ∀ t, (ps t : ℝ) ≤ (p : ℝ))
    {τ : ℝ} (hτ : 0 < τ) :
    ((piFin fun t => coin (ps t)).toOuterMeasure
      {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal <
      (4 * (p : ℝ) * (1 - p)) ^ (τ / 2) / (Real.sqrt Real.pi * (1 - 2 * p)) := by
  obtain ⟨γ, ⟨h1, h2⟩, hord⟩ := exists_piFin_coin_monotone_coupling ps p hle
  have hprob_le :
      ((piFin fun t => coin (ps t)).toOuterMeasure
        {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal ≤
      ((iid (coin p) N).toOuterMeasure
        {w : Fin N → Bool | τ ≤ (walkLastNonneg w : ℝ)}).toReal := by
    rw [← h1, ← h2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
      ← PMF.toOuterMeasure_apply_inter_support γ (Prod.fst ⁻¹' _)]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (γ.toOuterMeasure.mono ?_)
    intro uv huv
    have h1' : τ ≤ (walkLastNonneg uv.1 : ℝ) := huv.1
    exact h1'.trans (Nat.cast_le.mpr (walkLastNonneg_mono (hord uv huv.2)))
  exact hprob_le.trans_lt (iid_coin_lastNonneg_tail_lt hp0 hp1 N hτ)

end Cslib.Probability.PMF
