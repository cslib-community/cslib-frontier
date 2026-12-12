/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.LampCertificate
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.LampChart.Reports
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform

/-!
# Typical reports of a balanced layout

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "Identifying a word from its reports"].**
For a balanced layout, a single report bit has entropy at least half a bit. Reading the first
`⌊r / (2H)⌋` letters of a length-`r` batch, where `H` is the entropy of the layout bit, gives
mean report information within one bit of `r / 2`. The probability of a report with atypical
cell size admits an explicit finite two-sided Hoeffding bound.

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

private noncomputable def letterInfo [NeZero n] (count : ℕ) {r : ℕ} (k : Fin r) (x : Fin n) : ℝ :=
  if (k : ℕ) < count then surprisal (bitLaw β) (β x) else 0

/-- The information of a batch is the sum of the surprisals of its read letters. -/
private noncomputable def info [NeZero n] (count : ℕ) {r : ℕ} (y : Fin r → Fin n) : ℝ :=
  ∑ k, letterInfo β count k (y k)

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

private theorem mass_le_three_quarters (hb : CAT0.IsBalanced β) (v : Bool) :
    (bitLaw β v).toReal ≤ 3 / 4 := by
  have hsum := toReal_true_add_toReal_false (bitLaw β)
  cases v <;> linarith [quarter_le_mass hb true, quarter_le_mass hb false]

private theorem surprisal_le_two (hb : CAT0.IsBalanced β) (v : Bool) :
    surprisal (bitLaw β) v ≤ 2 := by
  refine surprisal_le_of_mass_ge _ _ ?_
  calc (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
    _ ≤ _ := quarter_le_mass hb v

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
  have hsum := toReal_true_add_toReal_false (bitLaw β)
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
    |(readCount β r : ℝ) * entropy (bitLaw β) - r / 2| ≤ 1 := by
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
  · simp only [hS, letterInfo, hk, ↓reduceIte]
    rw [surprisal, neg_neg, Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith [quarter_le_mass hb (β (y k))]), bitLaw_mass]
    field_simp
  · simp [hS, letterInfo, hk]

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
/-- **Atypical reports are rare**: with `0 < r`, `⌊r / (2H)⌋` read letters, and `1 ≤ t`, at most a
fraction `2 exp (-(t - 1)² / (2 r))` of the batches have atypical reports. -/
theorem card_not_isTypical_le (hb : CAT0.IsBalanced β) (r : ℕ) (hr : 0 < r) {t : ℝ} (ht : 1 ≤ t) :
    (#{y : Fin r → Fin n | ¬IsTypical β (readCount β r) t
        (read β (readCount β r) y)} : ℝ) ≤
      2 * exp (-(t - 1) ^ 2 / (2 * r)) * (n : ℝ) ^ r := by
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let c := readCount β r
  let p := uniformOfFintype (Fin n)
  let score := letterInfo β c (r := r)
  have hmean : (∑ k, ∑ x, (p x).toReal * score k x) = c * entropy (bitLaw β) := by
    have h := entropy_map_eq_sum p β
    change entropy (bitLaw β) = ∑ x, (p x).toReal * surprisal (bitLaw β) (β x) at h
    simp_rw [score, letterInfo, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, ← h]
    rw [← sum_filter, sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
      min_eq_right (readCount_le hb r)]
  have hscore (k : Fin r) (x : Fin n) : score k x ∈ Set.Icc 0 2 := by
    dsimp only [score, letterInfo]
    split_ifs
    · exact ⟨surprisal_nonneg _ _, surprisal_le_two hb _⟩
    · exact ⟨le_rfl, by norm_num⟩
  have htail := pi_sum_abs_sub_mean_ge (fun _ : Fin r => p) score (bound := 2) (ε := t - 1)
    (by norm_num) (fun k x _ => hscore k x) (by linarith)
  rw [hmean, pi_uniformOfFintype, toOuterMeasure_uniformOfFintype_toReal] at htail
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at htail
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [div_le_iff₀ (pow_pos hn r)] at htail
  have hexponent : -2 * (t - 1) ^ 2 / ((r : ℝ) * 2 ^ 2) = -(t - 1) ^ 2 / (2 * r) := by
    rw [show (-2 : ℝ) * (t - 1) ^ 2 = 2 * (-(t - 1) ^ 2) by ring,
      show (r : ℝ) * 2 ^ 2 = 2 * (2 * r) by ring,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hexponent] at htail
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans htail
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  by_contra! h
  change |info β c y - c * entropy (bitLaw β)| < t - 1 at h
  refine hy (isTypical_read_of_info hb c y ?_)
  have hround : |(c : ℝ) * entropy (bitLaw β) - r / 2| ≤ 1 :=
    abs_readCount_mul_entropy_sub_le hb r
  rw [abs_le] at hround ⊢
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2, hround.1, hround.2]

end Cslib.Probability.LampChart.Report
