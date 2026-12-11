/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.SubcubeMethod
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basis-independent `AND_m` sparsity–degree–error lower bounds

Formalizes Theorems 3 and 16 of Alman, Chattopadhyay, and Williams
[AlmanChattopadhyayWilliams2025]: over every commutative ring `R` and every distinct Boolean basis
`a ≠ b : R`, any probabilistic polynomial for `andBool m` of sparsity `≤ S`, total degree `≤ D`,
and worst-case error `≤ ε` satisfies
`1 ≤ (2 ^ r + 1) * ε + S * Nat.choose D r * (k / m) ^ r` for all `1 ≤ r ≤ k ≤ m`.

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_sparsity_degree_error_tradeoff`: exact finite
  sparsity–degree–error tradeoff for `AND_m` over every commutative ring and distinct basis.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_degree_error_lb`: unbounded-sparsity
  degree–error lower bound `1 ≤ (2 ^ (D + 1) + 1) * ε` for `D < m`.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_andBool`: exponential
  simultaneous lower bound on sparsity, degree, and error for `AND_m`
  ([AlmanChattopadhyayWilliams2025], Theorems 3 & 16).

## Implementation notes

* Setting variables outside a uniformly random `k`-subset `A ⊆ Fin m` to `true` (via `liftTrue`)
  preserves `AND_m` as `AND_k` on `A` while shrinking every degree-`≤ D` monomial's intersection
  with `A` below `r` with high probability (`andBool_badDeg_card_le`).
* On each good subcube, shifting by `- a` gives a polynomial in `lowDegree R A (r - 1)` that is
  nonzero at the all-`true` point (`b - a ≠ 0`), so the all-ring Boolean Schwartz–Zippel lemma
  forces at least `2 ^ (k - r)` errors (`andBool_good_subcube_err_lb`).

## References

* [J. Alman, A. Chattopadhyay, and R. R. Williams, *Sparsity Lower Bounds for Probabilistic
  Polynomials*][AlmanChattopadhyayWilliams2025]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset BitString MvPolynomial

variable {R : Type*} [CommRing R]

/-- Lift an assignment `z : A → Bool` on a subset `A ⊆ Fin m` to `BitString m` by setting all
coordinates outside `A` to `true`. -/
private def liftTrue {m : ℕ} (A : Finset (Fin m)) (z : A → Bool) : BitString m :=
  fun i => if h : i ∈ A then z ⟨i, h⟩ else true

private theorem andBool_liftTrue {m : ℕ} (A : Finset (Fin m)) (z : A → Bool) :
    andBool m (liftTrue A z) = decide (∀ j : A, z j = true) := by
  rw [andBool, decide_eq_decide]
  constructor
  · intro h j
    have hj := h j.val
    simpa only [liftTrue, dite_eq_left j.property] using hj
  · intro h i
    by_cases hi : i ∈ A
    · simpa only [liftTrue, dite_eq_left hi] using h ⟨i, hi⟩
    · simp only [liftTrue, dite_eq_right hi]

private theorem andBool_good_subcube_err_lb {a b : R} (hab : a ≠ b)
    {m k r : ℕ} (p : MvPolynomial (Fin m) R) (A : Finset (Fin m)) (hcardA : #A = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hOne : MvPolynomial.eval (encodeBits a b (fun _ => true)) p = b)
    (hDeg : ∀ α ∈ p.support, #(α.support ∩ A) < r) :
    open Classical in
    (2 : ℝ) ^ (k - r) ≤ ∑ z : A → Bool,
      (if MvPolynomial.eval (encodeBits a b (liftTrue A z)) p =
          encodeBit a b (andBool m (liftTrue A z)) then (0 : ℝ) else 1) := by
  classical
  have hcardA' : Fintype.card A = k := by rw [Fintype.card_coe, hcardA]
  let Q : (A → Bool) → R := fun z => MvPolynomial.eval (encodeBits a b (liftTrue A z)) p - a
  -- Restricted to `A`, `Q` has Boolean degree at most `r - 1` and evaluates to `b - a ≠ 0` at `1`.
  have hQ_mem : Q ∈ lowDegree R A (r - 1) := by
    refine Submodule.sub_mem _ ?_ (const_mem_lowDegree (r - 1) a)
    refine eval_restrict_mem_lowDegree p
      (fun v z => encodeBit a b (liftTrue A z v)) A ?_ ?_ (r - 1) ?_
    · intro v hv
      exact ⟨b, funext fun z => by simp only [liftTrue, dite_eq_right hv, encodeBit_true]⟩
    · intro v hv
      exact ⟨a, b, ⟨v, hv⟩, funext fun z => by simp only [liftTrue, dite_eq_left hv]⟩
    · intro α hα
      exact Or.inr (Nat.le_sub_one_of_lt (hDeg α hα))
  have hQ_ne : Q (fun _ => true) ≠ 0 := by
    have hlift : liftTrue A (fun _ => true) = fun _ => true := by
      funext i
      simp only [liftTrue, dite_eq_ite, ite_self]
    change MvPolynomial.eval (encodeBits a b (liftTrue A (fun _ => true))) p - a ≠ 0
    rw [hlift, hOne]
    exact sub_ne_zero.2 hab.symm
  -- Apply the all-ring Boolean Schwartz–Zippel lower bound on the `k`-subcube `A → Bool`.
  refine sum_err_ge_two_pow_sub_of_lowDegree hcardA' hr1 hrk hQ_mem hQ_ne ?_ ?_
  · intro z
    split_ifs <;> simp
  · intro z hz hQz
    have hnotall : ¬ ∀ j : A, z j = true := fun hall => hz (funext hall)
    have hand : andBool m (liftTrue A z) = false := by
      rw [andBool_liftTrue]
      exact decide_eq_false hnotall
    simp only [hand, encodeBit_false, ite_eq_right (sub_ne_zero.1 hQz)]

private theorem andBool_badDeg_card_le {m S D k r : ℕ}
    (p : MvPolynomial (Fin m) R) (hS : p.support.card ≤ S) (hD : p.totalDegree ≤ D)
    (hm_pos : 0 < m) (hrk : r ≤ k) (hkm : k ≤ m) :
    open Classical in
    (#(((univ : Finset (Fin m)).powersetCard k).filter fun A =>
        ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) : ℝ) ≤
      (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r *
        (#((univ : Finset (Fin m)).powersetCard k) : ℝ) := by
  classical
  let subs : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powersetCard k
  have hsub_union :
      (subs.filter fun A => ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) ⊆
        p.support.biUnion fun α => subs.filter fun A => r ≤ #(α.support ∩ A) := by
    intro A hA
    simp only [mem_filter, not_forall, not_lt, mem_biUnion] at hA ⊢
    obtain ⟨α, hα, hge⟩ := hA.2
    exact ⟨α, hα, hA.1, hge⟩
  have hcard_nat :
      #(subs.filter fun A => ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) * m ^ r ≤
        S * Nat.choose D r * k ^ r * Nat.choose m k := by
    calc #(subs.filter fun A => ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) * m ^ r
        ≤ (∑ α ∈ p.support, #(subs.filter fun A => r ≤ #(α.support ∩ A))) * m ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support, #(subs.filter fun A => r ≤ #(α.support ∩ A)) * m ^ r := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _α ∈ p.support, Nat.choose D r * k ^ r * Nat.choose m k := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hαD : #α.support ≤ D := by
            have hle1 : #α.support ≤ α.sum fun _ e => e := by
              calc #α.support = ∑ _i ∈ α.support, 1 := by simp
                _ ≤ ∑ i ∈ α.support, α i := Finset.sum_le_sum fun i hi =>
                    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
            exact hle1.trans
              ((Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hα).trans hD)
          exact (card_powersetCard_inter_ge_le α.support hrk hkm).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose r hαD)))
      _ = p.support.card * (Nat.choose D r * k ^ r * Nat.choose m k) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (Nat.choose D r * k ^ r * Nat.choose m k) := Nat.mul_le_mul_right _ hS
      _ = S * Nat.choose D r * k ^ r * Nat.choose m k := by ring
  refine real_le_mul_div_pow (Nat.cast_pos.2 hm_pos) ?_
  rw [card_powersetCard_fin_real]
  exact_mod_cast hcard_nat

/-- **Exact finite sparsity–degree–error tradeoff for `AND_m` over every commutative ring `R` and
every basis `{a, b}` (`a ≠ b`):** for all `1 ≤ r ≤ k ≤ m`,
`1 ≤ (2 ^ r + 1) * ε + S * Nat.choose D r * (k / m) ^ r`. -/
theorem andBool_sparsity_degree_error_tradeoff {a b : R} (hab : a ≠ b)
    {m S D k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin m))
    (hS : P.SparsityLe S) (hD : P.DegreeLe D)
    (herr : P.ComputesWithError a b (andBool m) ε)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkm : k ≤ m) :
    1 ≤ ((2 : ℝ) ^ r + 1) * ε + (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r := by
  classical
  let subs : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powersetCard k
  have hsubs_pos : (0 : ℝ) < (#subs : ℝ) := card_powersetCard_fin_pos hkm
  let errInd (ω : P.Seed) (x : BitString m) : ℝ :=
    if MvPolynomial.eval (encodeBits a b x) (P.poly ω) = encodeBit a b (andBool m x)
      then 0 else 1
  have havg_upper := sum_subcube_errInd_le (k := k) P herr liftTrue
  let goodDeg (ω : P.Seed) (A : Finset (Fin m)) : Prop :=
    ∀ α ∈ (P.poly ω).support, #(α.support ∩ A) < r
  let goodOne (ω : P.Seed) : Prop :=
    MvPolynomial.eval (encodeBits a b (fun _ => true)) (P.poly ω) = b
  set badFrac : ℝ := (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r
  have hε0 : 0 ≤ ε := herr.error_nonneg (fun _ => true)
  by_cases hbad1 : 1 ≤ badFrac
  · nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) r]
  · push Not at hbad1
    -- Phase 1: Lower bound subcube errors for every seed that is correct at the all-`true` input.
    have hsum_good_A : ∀ ω : P.Seed, P.weight ω ≠ 0 → goodOne ω →
        (#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r) ≤
          ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
      intro ω hω hOne
      have hbad := andBool_badDeg_card_le (P.poly ω) (hS ω hω) (hD ω hω) (by omega) hrk hkm
      have hgood_lb : (#subs : ℝ) * (1 - badFrac) ≤ (#(subs.filter fun A => goodDeg ω A) : ℝ) := by
        have hpart := Finset.card_filter_add_card_filter_not (s := subs) (p := goodDeg ω)
        cast_linarith [hbad, hpart]
      calc (#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)
          ≤ (#(subs.filter fun A => goodDeg ω A) : ℝ) * (2 : ℝ) ^ (k - r) :=
            mul_le_mul_of_nonneg_right hgood_lb (by positivity)
        _ = ∑ _A ∈ subs.filter fun A => goodDeg ω A, (2 : ℝ) ^ (k - r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ subs.filter fun A => goodDeg ω A, ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_le_sum fun A hA => andBool_good_subcube_err_lb hab (P.poly ω) A
              (mem_powersetCard.1 (mem_filter.1 hA).1).2 hr1 hrk hOne (mem_filter.1 hA).2
        _ ≤ ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by
                dsimp only [errInd]
                split_ifs <;> norm_num
    -- Phase 2: At least `1 - ε` probability mass of seeds evaluates correctly at `fun _ => true`.
    have hweight_goodOne : 1 - ε ≤ ∑ ω ∈ univ with goodOne ω, P.weight ω := by
      have hand1 : andBool m (fun _ => true) = true := by
        simp [andBool]
      have hbadOne := herr.sum_weight_eval_ne_le_of_true hand1
      have hsplit : ∑ ω : P.Seed, P.weight ω =
          (∑ ω ∈ univ with goodOne ω, P.weight ω) +
            ∑ ω : P.Seed, (if goodOne ω then (0 : ℝ) else P.weight ω) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : goodOne ω <;> simp [h]
      linarith [P.sum_weight_eq_one]
    -- Phase 3: Double-count errors across seeds and `k`-subcubes and divide by `#subs * 2^(k - r)`.
    have hswap :
        ∑ A ∈ subs, ∑ z : A → Bool, ∑ ω : P.Seed, P.weight ω * errInd ω (liftTrue A z) =
          ∑ ω : P.Seed, P.weight ω * ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
      calc _ = ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω * ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_congr rfl fun A _ => (sum_weight_mul_sum_comm univ P.weight _).symm
        _ = ∑ ω : P.Seed, ∑ A ∈ subs, P.weight ω * ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    have hlow : (#subs : ℝ) * ((1 - ε) * (1 - badFrac)) * (2 : ℝ) ^ (k - r) ≤
        (#subs : ℝ) * (2 : ℝ) ^ k * ε := by
      have hstep : (1 - ε) * ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)) ≤
          ∑ ω : P.Seed, P.weight ω * ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
        calc (1 - ε) * ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r))
            ≤ (∑ ω ∈ univ with goodOne ω, P.weight ω) *
                ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)) :=
              mul_le_mul_of_nonneg_right hweight_goodOne (by
                have hnb : 0 ≤ 1 - badFrac := by linarith
                positivity)
          _ = ∑ ω ∈ univ with goodOne ω,
                P.weight ω * ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)) := Finset.sum_mul ..
          _ ≤ ∑ ω ∈ univ with goodOne ω,
                P.weight ω * ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              by_cases hw0 : P.weight ω = 0
              · simp [hw0]
              · exact mul_le_mul_of_nonneg_left
                  (hsum_good_A ω hw0 (mem_filter.1 hω).2) (P.weight_nonneg ω)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
              mul_nonneg (P.weight_nonneg ω) (Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by
                  dsimp only [errInd]
                  split_ifs <;> norm_num)
      linarith [hswap, havg_upper]
    have hdiv := div_pow_le_of_subcube_lb hsubs_pos hrk hlow
    have hbad0 : 0 ≤ badFrac := by positivity
    nlinarith

/-- **Unbounded-sparsity degree–error lower bound for `AND_m`** over every commutative ring `R`
and every basis `{a, b}` (`a ≠ b`): whenever `D < m`, every degree-`≤ D` probabilistic polynomial
for `andBool m` has error `ε` satisfying `1 ≤ (2 ^ (D + 1) + 1) * ε`. -/
theorem andBool_degree_error_lb {a b : R} (hab : a ≠ b)
    {m D : ℕ} {ε : ℝ} (P : ProbPoly R (Fin m))
    (hD : P.DegreeLe D)
    (herr : P.ComputesWithError a b (andBool m) ε)
    (hDm : D < m) :
    1 ≤ ((2 : ℝ) ^ (D + 1) + 1) * ε := by
  have h := andBool_sparsity_degree_error_tradeoff hab P
    (fun ω _ => Finset.le_sup (f := fun ω' => (P.poly ω').support.card) (mem_univ ω)) hD herr
    (k := m) (r := D + 1) (Nat.succ_pos D) hDm le_rfl
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self D)] at h
  simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using h

/-- **Alman–Chattopadhyay–Williams (ITCS 2025, Theorems 3 & 16):** for every commutative ring `R`,
every distinct basis `a ≠ b : R`, and all `d > 0` and `e > 0`, there exists `c ≥ 1` such that for
all sufficiently large `m`, `andBool m` has no `R`-probabilistic polynomial (with `a` = false,
`b` = true) simultaneously achieving sparsity `≤ 2 ^ (d * m / c)`, degree `≤ m / c`, and error
`≤ 2 ^ (-e * m / c)`. -/
theorem not_exists_probPoly_andBool {a b : R} (hab : a ≠ b)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ {S D : ℕ} {ε : ℝ} (P : ProbPoly R (Fin m)),
        (S : ℝ) ≤ (2 : ℝ) ^ (d * (m : ℝ) / c) →
        (D : ℝ) ≤ (m : ℝ) / c →
        ε ≤ (2 : ℝ) ^ (-(e * (m : ℝ) / c)) →
        P.SparsityLe S →
        P.DegreeLe D →
        ¬ P.ComputesWithError a b (andBool m) ε := by
  -- Phase 1: Choose subcube fraction `p` and constant `c ≥ 1` from `(d, e)`.
  let K : ℝ := (18 / e) * (2 : ℝ) ^ (3 * d / e)
  have hK_pos : 0 < K := by positivity
  let p : ℝ := min (1 / 2) K⁻¹
  have hp_pos : 0 < p := lt_min (by norm_num) (inv_pos.2 hK_pos)
  have hp_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_K : p * K ≤ 1 := by
    calc p * K ≤ K⁻¹ * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
      _ = 1 := inv_mul_cancel₀ hK_pos.ne'
  let c : ℝ := max 1 (e / p)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hec_le_p : e / c ≤ p := by
    rw [div_le_iff₀ hc_pos]
    have h2 := (div_le_iff₀ hp_pos).1 (le_max_right (1 : ℝ) (e / p))
    linarith
  refine ⟨c, hc1, ⌈18 * c / e⌉₊ + 1, fun m hm S D ε P hS_bd hD_bd hε_bd hS hD herr => ?_⟩
  -- Phase 2: Set subcube size `k = ⌊p * m⌋` and degree threshold `r = ⌊e * m / (2 * c)⌋`.
  have hm_ge : 18 * c / e ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  set r : ℕ := ⌊e * (m : ℝ) / (2 * c)⌋₊
  set k : ℕ := ⌊p * (m : ℝ)⌋₊
  have hem_ge : 9 ≤ e * (m : ℝ) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ he).1 hm_ge
    linarith
  have hr_ge_3 : 3 ≤ r := Nat.le_floor (by linarith)
  have hr_upper : (r : ℝ) ≤ e * (m : ℝ) / (2 * c) := Nat.floor_le (by positivity)
  have hr_lower : e * (m : ℝ) / (3 * c) ≤ (r : ℝ) := floor_half_ge_third hem_ge
  have hrk : r ≤ k := Nat.floor_mono (by
    have he2c : e / (2 * c) ≤ p := by
      have h1 : e / (2 * c) = (e / c) / 2 := by ring
      linarith
    calc e * (m : ℝ) / (2 * c) = (e / (2 * c)) * (m : ℝ) := by ring
      _ ≤ p * (m : ℝ) := mul_le_mul_of_nonneg_right he2c hm_pos.le)
  have hkm : k ≤ m := Nat.floor_le_of_le (by nlinarith)
  have htrade := andBool_sparsity_degree_error_tradeoff hab P hS hD herr
    (by omega : 1 ≤ r) hrk hkm
  -- Phase 3: Bound both terms of the tradeoff below `1 / 4` and `1 / 8`, contradicting `1 ≤ ...`.
  have hterm1 : ((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4 := by
    have h2r_ge : 8 * (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      have h3 : (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr_ge_3
      linarith
    refine term1_exp_le_quarter le_rfl (herr.error_nonneg fun _ => true) hr_upper h2r_ge ?_
    simpa only [Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), one_div] using hε_bd
  have hterm2 : (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r ≤ 1 / 8 := by
    have hDr : 3 * (D : ℝ) ≤ (9 / e) * (r : ℝ) := by
      calc 3 * (D : ℝ) ≤ 3 * ((m : ℝ) / c) := by linarith
        _ = (9 / e) * (e * (m : ℝ) / (3 * c)) := by
            field_simp [he.ne', hc_pos.ne']
            ring
        _ ≤ (9 / e) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_lower (by positivity)
    have hchoose_le : (Nat.choose D r : ℝ) ≤ (9 / e) ^ r :=
      choose_le_pow_of_three_mul_le (by omega) hDr
    have hkm_le : (k : ℝ) / (m : ℝ) ≤ p := (div_le_iff₀ hm_pos).2 (Nat.floor_le (by positivity))
    have hS_le : (S : ℝ) ≤ ((2 : ℝ) ^ (3 * d / e)) ^ r := by
      simpa only [one_mul] using sparsity_le_mul_rpow_r hd he hc_pos zero_le_one
        (by simpa only [one_mul] using hS_bd) hr_lower
    have hbase : (2 : ℝ) ^ (3 * d / e) * (9 / e) * p ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (3 * d / e) * (9 / e) * p = (p * K) / 2 := by
        simp only [K]
        ring
      linarith
    calc (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r
        ≤ ((2 : ℝ) ^ (3 * d / e)) ^ r * (9 / e) ^ r * p ^ r := by gcongr
      _ = ((2 : ℝ) ^ (3 * d / e) * (9 / e) * p) ^ r := by rw [← mul_pow, ← mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_ge_3
      _ = 1 / 8 := by norm_num
  linarith

end Cslib.Circuits.Boolean.ProbabilisticPoly
