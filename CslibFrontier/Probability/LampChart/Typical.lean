/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.BalancedLayout
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.LampChart.Reports
import CslibFrontier.Probability.BernsteinUniform
import CslibFrontier.Probability.PMF.Expect

/-!
# Typical reports of a balanced layout

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "Identifying a word from its reports"].**
For a balanced layout, a single report bit has entropy at least half a bit. Reading the first
`⌊r / (2H)⌋` letters of a length-`r` batch, where `H` is the entropy of the layout bit, gives
mean report information within two bits of `r / 2`. The probability of a report with atypical
cell size admits an explicit finite two-sided Bernstein bound.

The manuscript uses tolerance `δ r / 4` and gives an exponential estimate for sufficiently
large batches. The bound here keeps the tolerance as a parameter and tracks the rounding
loss explicitly. The parameter choice for the full separation argument remains open in
[#8623](https://github.com/cslib-community/cslib-frontier/issues/8623).

## Main definitions

* `Cslib.Probability.LampChart.Report.cell`: the batches with a given report.
* `Cslib.Probability.LampChart.Report.IsTypical`: the two-sided cell-size condition.
* `Cslib.Probability.LampChart.Report.readCount`: the prefix length chosen from the bit entropy.

## Main results

* `Cslib.Probability.LampChart.Report.readCount_le`: the chosen prefix fits in the batch.
* `Cslib.Probability.LampChart.Report.card_not_isTypical_le`: the number of batches giving an
  atypical report.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real Cslib.Probability.PMF
open scoped BigOperators

namespace Cslib.Probability.LampChart.Report

variable {n : ℕ} (β : Fin n → Bool)

private noncomputable def bitLaw [NeZero n] : PMF Bool := (uniformOfFintype (Fin n)).map β

/-- The cell of a report consists of the batches that yield it. -/
@[expose] def cell (count : ℕ) {r : ℕ} (ρ : Fin r → Bool) : Finset (Fin r → Fin n) :=
  univ.filter fun y => read β count y = ρ

/-- A batch belongs to a report cell exactly when its readout equals that report. -/
@[simp] theorem mem_cell {count r : ℕ} {ρ : Fin r → Bool} {y : Fin r → Fin n} :
    y ∈ cell β count ρ ↔ read β count y = ρ := by simp [cell]

/-- The information of a batch is the sum of the surprisals of its read letters. -/
private noncomputable def info [NeZero n] (count : ℕ) {r : ℕ} (y : Fin r → Fin n) : ℝ :=
  ∑ k : Fin r, if (k : ℕ) < count then surprisal (bitLaw β) (β (y k)) else 0

/-- A report is typical when its cell has between `2^{-(r/2 + t)} n^r` and
`2^{-(r/2 - t)} n^r` batches. -/
@[expose] def IsTypical (count : ℕ) (t : ℝ) {r : ℕ} (ρ : Fin r → Bool) : Prop :=
  (2 : ℝ) ^ (-((r : ℝ) / 2 + t)) * (n : ℝ) ^ r ≤ #(cell β count ρ) ∧
    (#(cell β count ρ) : ℝ) ≤ (2 : ℝ) ^ (-((r : ℝ) / 2 - t)) * (n : ℝ) ^ r

/-- The prefix length `⌊r / (2H)⌋` for bit entropy `H` under uniform letters. -/
@[expose] noncomputable def readCount [NeZero n] (r : ℕ) : ℕ :=
  ⌊(r : ℝ) / (2 * entropy ((uniformOfFintype (Fin n)).map β))⌋₊

variable {β} [NeZero n]

private theorem bitLaw_mass (v : Bool) : (bitLaw β v).toReal = (#{x | β x = v} : ℝ) / n := by
  simpa [bitLaw, Finset.dens, Fintype.card_fin] using toReal_uniformOfFintype_map_apply β v

private theorem quarter_le_mass (hb : CAT0.IsBalanced β) (v : Bool) :
    1 / 4 ≤ (bitLaw β v).toReal := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [bitLaw_mass, le_div_iff₀ hn]
  linarith [hb v]

private theorem mass_add : (bitLaw β true).toReal + (bitLaw β false).toReal = 1 := by
  simpa only [Fintype.sum_bool] using sum_toReal (bitLaw β)

private theorem mass_le_three_quarters (hb : CAT0.IsBalanced β) (v : Bool) :
    (bitLaw β v).toReal ≤ 3 / 4 := by
  cases v <;> linarith [mass_add (β := β), quarter_le_mass hb true, quarter_le_mass hb false]

private theorem surprisal_le_two (hb : CAT0.IsBalanced β) (v : Bool) :
    surprisal (bitLaw β) v ≤ 2 := by
  refine surprisal_le_of_mass_ge _ _ ?_
  calc (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
    _ ≤ _ := quarter_le_mass hb v

private theorem entropy_eq_expect :
    entropy (bitLaw β) = 𝔼 x, surprisal (bitLaw β) (β x) := by
  rw [entropy_eq_sum_surprisal]
  exact sum_uniformOfFintype_map_mul β (surprisal (bitLaw β))

private theorem entropy_le_one : entropy (bitLaw β) ≤ 1 := by
  simpa using entropy_le_log_card (bitLaw β)

private theorem half_le_entropy (hb : CAT0.IsBalanced β) : 1 / 2 ≤ entropy (bitLaw β) := by
  have log_half : logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, logb_inv, logb_self_eq_one (by norm_num)]
  have lower (v : Bool) {q : ℝ} (hq : (bitLaw β v).toReal ≤ q) :
      -logb 2 q ≤ surprisal (bitLaw β) v :=
    neg_le_neg (logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le (by norm_num) (quarter_le_mass hb v)) hq)
  have hhalf (v : Bool) (hv : (bitLaw β v).toReal ≤ 1 / 2) :
      1 ≤ surprisal (bitLaw β) v := by
    simpa only [log_half, neg_neg] using lower v hv
  have hlog : logb 2 ((3 / 4 : ℝ) ^ (3 : ℕ)) ≤ logb 2 (1 / 2) :=
    logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  rw [logb_pow, log_half] at hlog
  have hthird (v : Bool) : 1 / 3 ≤ surprisal (bitLaw β) v := by
    linarith [lower v (mass_le_three_quarters hb v)]
  have hsum := mass_add (β := β)
  have ht := quarter_le_mass hb true
  have hf := quarter_le_mass hb false
  rw [entropy_eq_sum_surprisal, Fintype.sum_bool]
  by_cases h : (bitLaw β true).toReal ≤ 1 / 2
  · nlinarith [hhalf true h, hthird false]
  · nlinarith [hhalf false (by linarith), hthird true]

/-- The read prefix of a balanced layout is at most the batch length. -/
theorem readCount_le (hb : CAT0.IsBalanced β) (r : ℕ) : readCount β r ≤ r := by
  have h := half_le_entropy hb
  change ⌊(r : ℝ) / (2 * entropy (bitLaw β))⌋₊ ≤ r
  have hdiv : (r : ℝ) / (2 * entropy (bitLaw β)) ≤ r :=
    div_le_self (Nat.cast_nonneg _) (by linarith)
  exact_mod_cast (Nat.floor_le (by positivity)).trans hdiv

private theorem abs_readCount_mul_entropy_sub_le (hb : CAT0.IsBalanced β) (r : ℕ) :
    |(readCount β r : ℝ) * entropy (bitLaw β) - r / 2| ≤ 2 := by
  have h := half_le_entropy hb
  have h1 := entropy_le_one (β := β)
  have he : 0 < 2 * entropy (bitLaw β) := by linarith
  have hlo := Nat.floor_le (show 0 ≤ (r : ℝ) / (2 * entropy (bitLaw β)) by positivity)
  have hhi := Nat.lt_floor_add_one ((r : ℝ) / (2 * entropy (bitLaw β)))
  have hm : (r : ℝ) / (2 * entropy (bitLaw β)) * entropy (bitLaw β) = r / 2 := by
    field_simp
  change (readCount β r : ℝ) ≤ _ at hlo
  change _ < (readCount β r : ℝ) + 1 at hhi
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Cells -/

/-- **The cell of a report** has `2^{-I(y)} n^r` batches. -/
private theorem card_cell_read (hb : CAT0.IsBalanced β) (c : ℕ) {r : ℕ} (y : Fin r → Fin n) :
    (#(cell β c (read β c y)) : ℝ) = (2 : ℝ) ^ (-info β c y) * (n : ℝ) ^ r := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set S : Fin r → Finset (Fin n) := fun k =>
    if (k : ℕ) < c then univ.filter fun x => β x = β (y k) else univ with hS
  have hcell : cell β c (read β c y) = Fintype.piFinset S := by
    ext y'
    simp only [mem_cell, Fintype.mem_piFinset, funext_iff]
    refine forall_congr' fun k => ?_
    by_cases hk : (k : ℕ) < c <;> simp [hS, hk]
  rw [hcell, Fintype.card_piFinset, Nat.cast_prod, info, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num), ← Fin.prod_const r (n : ℝ), ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (k : ℕ) < c
  · simp only [hS, hk, ↓reduceIte]
    rw [surprisal, neg_neg, Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith [quarter_le_mass hb (β (y k))]), bitLaw_mass]
    field_simp
  · simp [hS, hk]

/-- A batch whose information is within `t` of `r / 2` has a typical report. -/
private theorem isTypical_read_of_info (hb : CAT0.IsBalanced β) (c : ℕ) {t : ℝ} {r : ℕ}
    (y : Fin r → Fin n) (h : |info β c y - r / 2| ≤ t) : IsTypical β c t (read β c y) := by
  rw [IsTypical, card_cell_read hb]
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ r := by positivity
  rw [abs_le] at h
  constructor
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hn
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hn

open Classical in
/-- **Atypical reports are rare**: with `⌊r / (2H)⌋` read letters and `2 ≤ t`, at most a fraction
`2 exp (-(t - 2)² / (2 (4 r + 2 (t - 2)/3)))` of the batches have atypical reports. -/
theorem card_not_isTypical_le (hb : CAT0.IsBalanced β) (r : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    (#{y : Fin r → Fin n | ¬IsTypical β (readCount β r) t
        (read β (readCount β r) y)} : ℝ) ≤
      2 * exp (-(t - 2) ^ 2 / (2 * (4 * r + 2 * (t - 2) / 3))) * (n : ℝ) ^ r := by
  classical
  set c := readCount β r
  set H := entropy (bitLaw β) with hHdef
  have hH := half_le_entropy hb
  have hH2 := entropy_le_one (β := β)
  have hcr : c ≤ r := readCount_le hb r
  have hcm := abs_readCount_mul_entropy_sub_le hb r
  -- centered letters
  set f : Fin r → Fin n → ℝ := fun k x =>
    if (k : ℕ) < c then surprisal (bitLaw β) (β x) - H else 0 with hf
  have hsum (y : Fin r → Fin n) : ∑ k, f k (y k) = info β c y - c * H := by
    have centered (k : Fin r) : f k (y k) =
        (if (k : ℕ) < c then surprisal (bitLaw β) (β (y k)) else 0) -
          (if (k : ℕ) < c then H else 0) := by
      simp only [hf]
      split_ifs <;> ring
    rw [sum_congr rfl fun k _ => centered k, sum_sub_distrib, info]
    congr 1
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hcr]
  have hmean (k : Fin r) : 𝔼 x, f k x = 0 := by
    simp only [hf]
    split_ifs
    · rw [Finset.expect_sub_distrib, Finset.expect_const univ_nonempty, hHdef,
        ← entropy_eq_expect, sub_self]
    · simp
  have habs (k : Fin r) (x : Fin n) : |f k x| ≤ 2 := by
    simp only [hf]
    split_ifs
    · rw [abs_le]
      constructor <;> linarith [surprisal_nonneg (bitLaw β) (β x), surprisal_le_two hb (β x)]
    · simp
  have hvar (k : Fin r) (g : Fin r → Fin n → ℝ) (hg : ∀ x, |g k x| ≤ 2) :
      𝔼 x, g k x ^ 2 ≤ 4 := by
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const univ_nonempty _))
    have := hg x
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hε : 0 ≤ t - 2 := by linarith
  have hup := ProbabilityTheory.card_filter_sum_ge_le_bernstein f (b := 2) (ε := t - 2)
    (s2 := fun _ => 4) (by norm_num) (fun _ => by norm_num) hε (fun k => (hmean k).le)
    (fun k x => (abs_le.1 (habs k x)).2) (fun k => hvar k f (habs k))
  have hlo := ProbabilityTheory.card_filter_sum_ge_le_bernstein (fun k x => -f k x) (b := 2)
    (ε := t - 2) (s2 := fun _ => 4) (by norm_num) (fun _ => by norm_num) hε
    (fun k => by rw [Finset.expect_neg_distrib, hmean k, neg_zero])
    (fun k x => by linarith [(abs_le.1 (habs k x)).1])
    (fun k => hvar k (fun k x => -f k x) fun x => by rw [abs_neg]; exact habs k x)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_fun] at hup hlo
  push_cast at hup hlo
  -- atypical batches have a large deviation
  have hsub : (univ.filter fun y : Fin r → Fin n => ¬IsTypical β c t (read β c y)) ⊆
      (univ.filter fun y : Fin r → Fin n => t - 2 ≤ ∑ k, f k (y k)) ∪
        (univ.filter fun y : Fin r → Fin n => t - 2 ≤ ∑ k, -f k (y k)) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
    by_contra hcon
    push Not at hcon
    refine hy (isTypical_read_of_info hb c y ?_)
    rw [sum_neg_distrib, hsum] at hcon
    rw [abs_le] at hcm ⊢
    constructor <;> linarith [hcon.1, hcon.2]
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at this
  have e : -(t - 2) ^ 2 / (2 * ((r : ℝ) * 4 + 2 * (t - 2) / 3)) =
      -(t - 2) ^ 2 / (2 * (4 * r + 2 * (t - 2) / 3)) := by ring_nf
  rw [e] at hup hlo
  linarith

end Cslib.Probability.LampChart.Report
