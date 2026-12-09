/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial, probabilistic, and Kraft/AM-GM primitives

This module collects the self-contained combinatorial and probabilistic inequalities powering
the clamped-fiber sparse-flipping method:

## Main results

* `Cslib.Circuits.Boolean.IntegerMultWireLB.cauchy_schwarz_tail_bound`: sharp `1/4`
  Cauchy-Schwarz tail truncation on top-`r` weighted subsets.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.hammingBallCard_le_exp`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.card_hammingBall_le`: Hamming-ball cardinality and
  exponential upper bound `K(r, d) ≤ (e * r / d)^d`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.kraft_amgm_bound`: elementary AM-GM / Kraft length
  lower bound `n - 2^{-n} ∑_a L(a) ≤ log₂ M`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.bernWeight` and its exact expectation identities over
  `Finset (Fin N)`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.strict_markov_card`: strict Markov filtering bound.
-/

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB

open Finset Cslib

/-! ## Sharp `1/4` Cauchy-Schwarz Tail Truncation -/

/-- Pick the top `k` elements of `S` maximizing a real-valued weight `f`. -/
theorem exists_top_subset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    {k : ℕ} (hk : k ≤ S.card) :
    ∃ H ⊆ S, H.card = k ∧ ∀ u ∈ H, ∀ v ∈ S \ H, f v ≤ f u := by
  induction k with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, rfl, fun _ hu => absurd hu (by simp)⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨H, hHS, hHcard, hHmax⟩
    have hrem_ne : (S \ H).Nonempty := by
      have hcard : (S \ H).card = S.card - H.card := Finset.card_sdiff_of_subset hHS
      exact Finset.card_pos.mp (by omega)
    rcases Finset.exists_max_image (S \ H) f hrem_ne with ⟨u₀, hu₀, hu₀_max⟩
    have hu₀_notH : u₀ ∉ H := (Finset.mem_sdiff.mp hu₀).right
    have hu₀_S : u₀ ∈ S := (Finset.mem_sdiff.mp hu₀).left
    refine ⟨insert u₀ H, Finset.insert_subset hu₀_S hHS,
      by rw [Finset.card_insert_of_notMem hu₀_notH, hHcard], ?_⟩
    intro u hu v hv
    have hv_rem : v ∈ S \ H := by
      rw [Finset.mem_sdiff] at hv ⊢
      exact ⟨hv.left, fun hvH => hv.right (Finset.mem_insert_of_mem hvH)⟩
    rcases Finset.mem_insert.mp hu with rfl | huH
    · exact hu₀_max v hv_rem
    · exact hHmax u huH v hv_rem

/-- Sharp `1/4` Cauchy-Schwarz tail bound: removing the top `min r |S|` elements maximizing
`α u * β u` leaves residual sum at most `W₁ * W₂ / (4 * r)`. -/
theorem cauchy_schwarz_tail_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (α β : ι → ℝ)
    (hα : ∀ u ∈ S, 0 ≤ α u) (hβ : ∀ u ∈ S, 0 ≤ β u)
    {W₁ W₂ : ℝ} (hW₁ : ∑ u ∈ S, α u ≤ W₁) (hW₂ : ∑ u ∈ S, β u ≤ W₂)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ H ⊆ S, H.card = min r S.card ∧
      ∑ u ∈ S \ H, α u * β u ≤ W₁ * W₂ / (4 * r) := by
  have hW₁_nn : 0 ≤ W₁ := le_trans (Finset.sum_nonneg hα) hW₁
  have hW₂_nn : 0 ≤ W₂ := le_trans (Finset.sum_nonneg hβ) hW₂
  by_cases hle : S.card ≤ r
  · refine ⟨S, Subset.rfl, by simp [Nat.min_eq_right hle], ?_⟩
    simp only [sdiff_self]
    positivity
  · push Not at hle
    rcases exists_top_subset S (fun u => α u * β u) (le_of_lt hle) with ⟨H, hHS, hHcard, hHmax⟩
    refine ⟨H, hHS, by rw [Nat.min_eq_left (le_of_lt hle), hHcard], ?_⟩
    let p : ι → ℝ := fun u => Real.sqrt (α u * β u)
    set t : ℝ := ∑ u ∈ H, p u
    set U : ℝ := ∑ u ∈ S \ H, p u
    set T : ℝ := ∑ u ∈ S, p u
    have hT_eq : T = t + U := by
      dsimp [T, t, U]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHS]
    have hp_max : ∀ v ∈ S \ H, p v ≤ t / r := by
      intro v hv
      have hr_pos : (0 : ℝ) < r := by positivity
      rw [le_div_iff₀ hr_pos, mul_comm]
      have h1 : (r : ℝ) * p v = ∑ _u ∈ H, p v := by
        rw [Finset.sum_const, hHcard, nsmul_eq_mul]
      rw [h1]
      apply Finset.sum_le_sum
      intro u hu
      exact Real.sqrt_le_sqrt (hHmax u hu v hv)
    have htail : ∑ v ∈ S \ H, α v * β v ≤ (t / r) * U := by
      calc ∑ v ∈ S \ H, α v * β v
          = ∑ v ∈ S \ H, p v * p v := by
            apply Finset.sum_congr rfl
            intro v hv
            have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).left
            exact (Real.mul_self_sqrt (mul_nonneg (hα v hvS) (hβ v hvS))).symm
        _ ≤ ∑ v ∈ S \ H, (t / r) * p v := by
            apply Finset.sum_le_sum
            intro v hv
            exact mul_le_mul_of_nonneg_right (hp_max v hv) (Real.sqrt_nonneg _)
        _ = (t / r) * U := by rw [← Finset.mul_sum]
    have hquad : (t / r) * U ≤ T ^ 2 / (4 * r) := by
      have hr_pos : (0 : ℝ) < r := by positivity
      have h4 : 4 * (t * U) ≤ T ^ 2 := by
        rw [hT_eq]; nlinarith [sq_nonneg (t - U)]
      have h1 : (t / r) * U = (4 * (t * U)) / (4 * r) := by field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    have hCS : T ^ 2 ≤ (∑ u ∈ S, α u) * (∑ u ∈ S, β u) := by
      have hT_sqrt : T = ∑ u ∈ S, Real.sqrt (α u) * Real.sqrt (β u) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact Real.sqrt_mul (hα u hu) (β u)
      rw [hT_sqrt]
      have h := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun u => Real.sqrt (α u)) (fun u => Real.sqrt (β u))
      have hsq1 : ∑ u ∈ S, Real.sqrt (α u) ^ 2 = ∑ u ∈ S, α u :=
        Finset.sum_congr rfl (fun u hu => Real.sq_sqrt (hα u hu))
      have hsq2 : ∑ u ∈ S, Real.sqrt (β u) ^ 2 = ∑ u ∈ S, β u :=
        Finset.sum_congr rfl (fun u hu => Real.sq_sqrt (hβ u hu))
      rwa [hsq1, hsq2] at h
    have hT2_le : T ^ 2 ≤ W₁ * W₂ :=
      le_trans hCS (mul_le_mul hW₁ hW₂ (Finset.sum_nonneg hβ) hW₁_nn)
    exact le_trans htail (le_trans hquad (div_le_div_of_nonneg_right hT2_le (by positivity)))

/-! ## Hamming-Ball Bounds -/

/-- Exponential Hamming-ball upper bound: `K(r, d) ≤ (e * r / d)^d` for `1 ≤ d ≤ r`. -/
theorem hammingBallCard_le_exp {r d : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) :
    (hammingBallCard r d : ℝ) ≤ (Real.exp 1 * (r : ℝ) / (d : ℝ)) ^ d := by
  unfold hammingBallCard
  rw [Nat.min_eq_right hdr]
  set x : ℝ := (d : ℝ) / (r : ℝ)
  have hr1 : 1 ≤ r := le_trans hd hdr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hx_pos : 0 < x := div_pos hd_pos hr_pos
  have hx_le1 : x ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hdr)
  have h1 : x ^ d * (∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ)) ≤
      ∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ) * x ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ d ≤ x ^ j := pow_le_pow_of_le_one (le_of_lt hx_pos) hx_le1 hj_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have h2 : ∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ) * x ^ j ≤ (1 + x) ^ r := by
    have hsub : Finset.range (d + 1) ⊆ Finset.range (r + 1) :=
      Finset.range_mono (by omega)
    calc ∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ) * x ^ j
        ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * x ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (x + 1) ^ r := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro j _; ring
      _ = (1 + x) ^ r := by ring
  have h3 : (1 + x) ^ r ≤ (Real.exp 1) ^ d := by
    calc (1 + x) ^ r
        ≤ (Real.exp x) ^ r := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp x]) r
      _ = Real.exp ((r : ℝ) * x) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (d : ℝ) := by congr 1; dsimp [x]; field_simp
      _ = (Real.exp 1) ^ d := by rw [← Real.exp_natCast_mul, mul_one]
  have hcast : ((∑ j ∈ Finset.range (d + 1), Nat.choose r j : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ) := by push_cast; rfl
  rw [hcast]
  have hprod : x ^ d * (∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ)) ≤ (Real.exp 1) ^ d :=
    le_trans h1 (le_trans h2 h3)
  have hdiv := div_le_div_of_nonneg_right hprod (show (0 : ℝ) ≤ x ^ d by positivity)
  have hlhs : x ^ d * (∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ)) / x ^ d =
      ∑ j ∈ Finset.range (d + 1), (Nat.choose r j : ℝ) := by
    have : x ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hx_pos)
    field_simp
  have hrhs : (Real.exp 1) ^ d / x ^ d = (Real.exp 1 * (r : ℝ) / (d : ℝ)) ^ d := by
    rw [← div_pow]
    congr 1
    dsimp [x]
    field_simp
  linarith

/-- Binomial upper bound `C(m, q) ≤ (e * m / q)^q` for `1 ≤ q ≤ m`. -/
theorem choose_le_exp {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    (Nat.choose m q : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (q : ℝ)) ^ q := by
  have h1 : Nat.choose m q ≤ hammingBallCard m q := by
    unfold hammingBallCard
    rw [Nat.min_eq_right hqm]
    exact Finset.single_le_sum (f := fun j => Nat.choose m j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  exact le_trans (by exact_mod_cast h1) (hammingBallCard_le_exp hq hqm)

/-- Monotonicity of `hammingBallCard` in the ambient dimension. -/
theorem hammingBallCard_mono_left {r₁ r₂ d : ℕ} (h : r₁ ≤ r₂) :
    hammingBallCard r₁ d ≤ hammingBallCard r₂ d := by
  unfold hammingBallCard
  have hsub : Finset.range (min r₁ d + 1) ⊆ Finset.range (min r₂ d + 1) :=
    Finset.range_mono (by omega)
  calc ∑ j ∈ Finset.range (min r₁ d + 1), Nat.choose r₁ j
      ≤ ∑ j ∈ Finset.range (min r₁ d + 1), Nat.choose r₂ j :=
        Finset.sum_le_sum (fun j _ => Nat.choose_le_choose j h)
    _ ≤ ∑ j ∈ Finset.range (min r₂ d + 1), Nat.choose r₂ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Every Hamming ball has cardinality at least `1`. -/
theorem hammingBallCard_pos (r d : ℕ) : 1 ≤ hammingBallCard r d := by
  unfold hammingBallCard
  have h0 : 0 ∈ Finset.range (min r d + 1) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun j => Nat.choose r j) (fun _ _ => Nat.zero_le _) h0
  simpa using this

/-- Cardinality of a Hamming ball around a center `c : H₁ → Bool` of radius `d₁`. -/
theorem card_hammingBall_le {ι : Type*} [DecidableEq ι] (H₁ : Finset ι)
    (c : H₁ → Bool) (d₁ : ℕ) :
    (Finset.univ.filter (fun g : H₁ → Bool =>
      (Finset.univ.filter (fun u : H₁ => g u ≠ c u)).card ≤ d₁)).card ≤
      hammingBallCard H₁.card d₁ := by
  let diff : (H₁ → Bool) → Finset H₁ := fun g => Finset.univ.filter (fun u : H₁ => g u ≠ c u)
  have hdiff_inj : Function.Injective diff := by
    intro g₁ g₂ h
    funext u
    have hu : (g₁ u ≠ c u) ↔ (g₂ u ≠ c u) := by
      have := Finset.ext_iff.mp h u
      simpa [diff] using this
    cases h1 : g₁ u <;> cases h2 : g₂ u <;> cases hc : c u <;> simp_all
  let ball := Finset.univ.filter (fun g : H₁ → Bool => (diff g).card ≤ d₁)
  have himg_sub : ball.image diff ⊆
      (Finset.range (min H₁.card d₁ + 1)).biUnion
        (fun j => (Finset.univ : Finset H₁).powersetCard j) := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨g, hg, rfl⟩
    have hle1 : (diff g).card ≤ d₁ := (Finset.mem_filter.mp hg).right
    have hle2 : (diff g).card ≤ H₁.card := by
      calc (diff g).card ≤ (Finset.univ : Finset H₁).card := Finset.card_le_univ _
        _ = H₁.card := by simp
    refine Finset.mem_biUnion.mpr ⟨(diff g).card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  calc ball.card = (ball.image diff).card := (Finset.card_image_of_injective ball hdiff_inj).symm
    _ ≤ ((Finset.range (min H₁.card d₁ + 1)).biUnion
          (fun j => (Finset.univ : Finset H₁).powersetCard j)).card := Finset.card_le_card himg_sub
    _ ≤ ∑ j ∈ Finset.range (min H₁.card d₁ + 1),
          ((Finset.univ : Finset H₁).powersetCard j).card := Finset.card_biUnion_le
    _ = hammingBallCard H₁.card d₁ := by
        unfold hammingBallCard
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-! ## Kraft / AM-GM Length Bound and Bernoulli Weights -/

/-- AM-GM / Kraft length lower bound: if `∑_{a ∈ {0,1}^n} 2^{-L(a)} ≤ M` (`M > 0`),
then `n - 2^{-n} ∑_a L(a) ≤ log₂ M`. -/
theorem kraft_amgm_bound {n : ℕ} (L : BitString n → ℕ) {M : ℝ}
    (hkraft : ∑ a : BitString n, (2 : ℝ) ^ (-(L a : ℝ)) ≤ M) :
    (n : ℝ) - (∑ a : BitString n, (L a : ℝ)) / (2 ^ n : ℝ) ≤ Real.logb 2 M := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set μ : ℝ := (∑ a : BitString n, (L a : ℝ)) / (2 ^ n : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjensen : ∀ a : BitString n,
      1 + (μ - (L a : ℝ)) * Real.log 2 ≤ (2 : ℝ) ^ (μ - (L a : ℝ)) := by
    intro a
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    linarith [Real.add_one_le_exp ((μ - (L a : ℝ)) * Real.log 2)]
  have hsum_ge : (2 : ℝ) ^ n ≤ ∑ a : BitString n, (2 : ℝ) ^ (μ - (L a : ℝ)) := by
    calc (2 : ℝ) ^ n
        = ∑ a : BitString n, (1 + (μ - (L a : ℝ)) * Real.log 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              hcard, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, hcard]
          have hμ : (2 : ℝ) ^ n * μ = ∑ a : BitString n, (L a : ℝ) := by
            dsimp [μ]; field_simp
          rw [hμ]; ring
      _ ≤ ∑ a : BitString n, (2 : ℝ) ^ (μ - (L a : ℝ)) :=
          Finset.sum_le_sum (fun a _ => hjensen a)
  have hsum_eq : ∑ a : BitString n, (2 : ℝ) ^ (μ - (L a : ℝ)) =
      (2 : ℝ) ^ μ * ∑ a : BitString n, (2 : ℝ) ^ (-(L a : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h2_le : (2 : ℝ) ^ ((n : ℝ) - μ) ≤ M := by
    have hmul : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ μ * M := by
      have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ μ * M := by
        calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ μ * ∑ a : BitString n, (2 : ℝ) ^ (-(L a : ℝ)) := by
              rw [← hsum_eq]; exact hsum_ge
          _ ≤ (2 : ℝ) ^ μ * M := mul_le_mul_of_nonneg_left hkraft (by positivity)
      rwa [Real.rpow_natCast]
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)]
    linarith
  have hlog := Real.log_le_log (by positivity) h2_le
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  exact hlog

/-- Explicit Bernoulli(`ρ`) weight on subsets of `Fin N`. -/
@[expose] def bernWeight {N : ℕ} (ρ : ℝ) (J : Finset (Fin N)) : ℝ :=
  ρ ^ J.card * (1 - ρ) ^ (N - J.card)

/-- Bernoulli weights over the powerset of any subset `U` sum to `1`. -/
theorem sum_bernWeight_subset {N : ℕ} (ρ : ℝ) (U : Finset (Fin N)) :
    ∑ J ∈ U.powerset, ρ ^ J.card * (1 - ρ) ^ (U.card - J.card) = 1 := by
  have h := Finset.sum_powerset_apply_card (x := U)
    (f := fun k => ρ ^ k * (1 - ρ) ^ (U.card - k))
  rw [h]
  have hbin := add_pow ρ (1 - ρ) U.card
  rw [add_sub_cancel, one_pow] at hbin
  conv_rhs => rw [hbin]
  apply Finset.sum_congr rfl
  intro k _
  simp only [nsmul_eq_mul]
  ring

/-- Bernoulli weights over all subsets of `Fin N` sum to `1`. -/
theorem sum_bernWeight_univ {N : ℕ} (ρ : ℝ) :
    ∑ J : Finset (Fin N), bernWeight ρ J = 1 := by
  have h := sum_bernWeight_subset ρ (Finset.univ : Finset (Fin N))
  simpa [bernWeight, Finset.powerset_univ] using h

/-- Total Bernoulli weight of subsets disjoint from `T` is `(1 - ρ)^|T|`. -/
theorem sum_bernWeight_disjoint {N : ℕ} (ρ : ℝ) (T : Finset (Fin N)) :
    ∑ J : Finset (Fin N), (if Disjoint J T then bernWeight ρ J else 0) =
      (1 - ρ) ^ T.card := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun J : Finset (Fin N) => Disjoint J T)) =
      (Finset.univ \ T).powerset := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_powerset, Finset.subset_sdiff,
      Finset.subset_univ, true_and]
  rw [hfilt]
  have hcardU : (Finset.univ \ T).card = N - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
  calc ∑ J ∈ (Finset.univ \ T).powerset, bernWeight ρ J
      = ∑ J ∈ (Finset.univ \ T).powerset,
          (1 - ρ) ^ T.card * (ρ ^ J.card * (1 - ρ) ^ ((Finset.univ \ T).card - J.card)) := by
        apply Finset.sum_congr rfl
        intro J hJ
        have hJle : J.card ≤ (Finset.univ \ T).card :=
          Finset.card_le_card (Finset.mem_powerset.mp hJ)
        have hTle : T.card ≤ N := by simpa using Finset.card_le_univ T
        unfold bernWeight
        have hexp : N - J.card = T.card + ((Finset.univ \ T).card - J.card) := by omega
        rw [hexp, pow_add]; ring
    _ = (1 - ρ) ^ T.card *
          ∑ J ∈ (Finset.univ \ T).powerset,
            ρ ^ J.card * (1 - ρ) ^ ((Finset.univ \ T).card - J.card) := by
        rw [← Finset.mul_sum]
    _ = (1 - ρ) ^ T.card := by rw [sum_bernWeight_subset, mul_one]

/-- Total Bernoulli weight of subsets intersecting `T` is `1 - (1 - ρ)^|T|`. -/
theorem sum_bernWeight_inter_nonempty {N : ℕ} (ρ : ℝ) (T : Finset (Fin N)) :
    ∑ J : Finset (Fin N), (if (J ∩ T).Nonempty then bernWeight ρ J else 0) =
      1 - (1 - ρ) ^ T.card := by
  have hsplit : (∑ J : Finset (Fin N), (if (J ∩ T).Nonempty then bernWeight ρ J else 0)) +
      (∑ J : Finset (Fin N), (if Disjoint J T then bernWeight ρ J else 0)) =
      ∑ J : Finset (Fin N), bernWeight ρ J := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    by_cases h : Disjoint J T
    · have hne : ¬ (J ∩ T).Nonempty := by
        rw [Finset.disjoint_iff_inter_eq_empty] at h; simp [h]
      simp [h, hne]
    · have hne : (J ∩ T).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        rwa [Finset.disjoint_iff_inter_eq_empty] at h
      simp [h, hne]
  rw [sum_bernWeight_disjoint, sum_bernWeight_univ] at hsplit
  linarith

/-- Marginal Bernoulli inclusion weight of a single coordinate `j₀` is `ρ`. -/
theorem sum_bernWeight_mem {N : ℕ} (ρ : ℝ) (j₀ : Fin N) :
    ∑ J : Finset (Fin N), (if j₀ ∈ J then bernWeight ρ J else 0) = ρ := by
  have h := sum_bernWeight_inter_nonempty ρ ({j₀} : Finset (Fin N))
  simp only [Finset.card_singleton, pow_one, sub_sub_cancel] at h
  calc ∑ J : Finset (Fin N), (if j₀ ∈ J then bernWeight ρ J else 0)
      = ∑ J : Finset (Fin N), (if (J ∩ {j₀}).Nonempty then bernWeight ρ J else 0) := by
        apply Finset.sum_congr rfl
        intro J _
        have hiff : (j₀ ∈ J) ↔ (J ∩ {j₀}).Nonempty := by
          constructor
          · intro hj; exact ⟨j₀, Finset.mem_inter.mpr ⟨hj, Finset.mem_singleton_self _⟩⟩
          · rintro ⟨x, hx⟩
            rcases Finset.mem_inter.mp hx with ⟨hxJ, hx0⟩
            rwa [Finset.mem_singleton.mp hx0] at hxJ
        by_cases hm : j₀ ∈ J
        · simp only [hm, hiff.mp hm, ↓reduceIte]
        · simp only [hm, mt hiff.mpr hm, ↓reduceIte]
    _ = ρ := h

/-! ## Strict Markov Filtering and Shared Numerical Helpers -/

/-- Strict Markov filtering lemma: if `∑ s, f s ≤ S_tot` and `θ > 0`,
then strictly fewer than `θ * n` indices satisfy `f s > S_tot / (θ * n)`. -/
theorem strict_markov_card {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ)
    {S_tot θ : ℝ} (hθ : 0 < θ) (hsum : (∑ s : Fin n, (f s : ℝ)) ≤ S_tot) :
    ((Finset.univ.filter (fun s : Fin n => S_tot / (θ * n) < (f s : ℝ))).card : ℝ) < θ * n := by
  set bad := Finset.univ.filter (fun s : Fin n => S_tot / (θ * n) < (f s : ℝ))
  have hθn_pos : 0 < θ * (n : ℝ) := by positivity
  by_cases hemp : bad = ∅
  · rw [hemp]; simpa using hθn_pos
  · have hne : bad.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
    have hstrict : (bad.card : ℝ) * (S_tot / (θ * n)) < ∑ s ∈ bad, (f s : ℝ) := by
      calc (bad.card : ℝ) * (S_tot / (θ * n))
          = ∑ _s ∈ bad, (S_tot / (θ * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ s ∈ bad, (f s : ℝ) := Finset.sum_lt_sum_of_nonempty hne
            (fun s hs => (Finset.mem_filter.mp hs).right)
    have hle : ∑ s ∈ bad, (f s : ℝ) ≤ S_tot :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg (fun s => Nat.cast_nonneg _)) hsum
    have hS_pos : 0 < S_tot := by
      rcases hne with ⟨s₀, hs₀⟩
      have h0 : (0 : ℝ) ≤ S_tot :=
        le_trans (Finset.sum_nonneg (fun s _ => Nat.cast_nonneg _)) hsum
      by_contra hle0
      have hS0 : S_tot = 0 := le_antisymm (le_of_not_gt hle0) h0
      have hlt := (Finset.mem_filter.mp hs₀).right
      rw [hS0, zero_div] at hlt
      have : 0 < ∑ s ∈ bad, (f s : ℝ) := lt_of_le_of_lt (by simp [hS0]) hstrict
      linarith
    have hlt_S : (bad.card : ℝ) * (S_tot / (θ * n)) < S_tot := lt_of_lt_of_le hstrict hle
    have hrew : (bad.card : ℝ) * (S_tot / (θ * n)) = S_tot * ((bad.card : ℝ) / (θ * n)) := by ring
    rw [hrew] at hlt_S
    have hdiv1 : (bad.card : ℝ) / (θ * n) < 1 := (mul_lt_iff_lt_one_right hS_pos).mp hlt_S
    rwa [div_lt_one hθn_pos] at hdiv1

/-- Elementary numeric bound `e^{-2} < 0.136`. -/
theorem exp_neg_two_lt : Real.exp (-2) < 0.136 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  have he1 : 2.718 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith only [he1, h2]

/-- Exponential lower bound `n * (1 - e^{-2}) ≤ n * (1 - (1 - 2 / q)^q)` for `q ≥ 2`. -/
theorem mul_one_sub_exp_neg_two_le {n q : ℕ} {ρ : ℝ}
    (hq : 1 ≤ q) (hρ_def : ρ = 2 / (q : ℝ)) (hρ1 : ρ ≤ 1) :
    (n : ℝ) * (1 - Real.exp (-2)) ≤ (n : ℝ) * (1 - (1 - ρ) ^ q) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : (1 - ρ) ^ q ≤ Real.exp (-2) := by
    calc (1 - ρ) ^ q
        ≤ (Real.exp (-ρ)) ^ q := pow_le_pow_left₀ (by linarith only [hρ1])
            (by linarith only [Real.add_one_le_exp (-ρ)]) q
      _ = Real.exp ((q : ℝ) * (-ρ)) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (-2) := by congr 1; rw [hρ_def]; field_simp
  linarith only [h1]

/-- Base-2 logarithm bound on `Nat.choose m_good q` when `e * m_good / q ≤ n`. -/
theorem logb_choose_le_mul_log_div {n q m_good : ℕ} (hq1 : 1 ≤ q) (hq_le_m : q ≤ m_good)
    (hemq : Real.exp 1 * (m_good : ℝ) / (q : ℝ) ≤ (n : ℝ)) :
    Real.logb 2 (Nat.choose m_good q : ℝ) ≤ ((q : ℝ) * Real.log n) / Real.log 2 := by
  have hch := choose_le_exp hq1 hq_le_m
  have hch_n : (Nat.choose m_good q : ℝ) ≤ (n : ℝ) ^ q :=
    le_trans hch (pow_le_pow_left₀ (by positivity) hemq q)
  have hlog_ch : Real.log (Nat.choose m_good q : ℝ) ≤ (q : ℝ) * Real.log n := by
    calc Real.log (Nat.choose m_good q : ℝ)
        ≤ Real.log ((n : ℝ) ^ q) :=
          Real.log_le_log (by exact_mod_cast Nat.choose_pos hq_le_m) hch_n
      _ = (q : ℝ) * Real.log n := Real.log_pow _ _
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hlog_ch (le_of_lt (Real.log_pos (by norm_num)))

/-- Bounds on `q = ⌈6 * D⌉₊` and `ρ = 2 / q` whenever `1 < D`. -/
theorem ceil_six_mul_bounds {D : ℝ} (hD : 1 < D) :
    6 * D ≤ (⌈6 * D⌉₊ : ℝ) ∧ (⌈6 * D⌉₊ : ℝ) < 7 * D ∧ 7 ≤ ⌈6 * D⌉₊ ∧
      (2 : ℝ) / (⌈6 * D⌉₊ : ℝ) ≤ 1 := by
  have hge : 6 * D ≤ (⌈6 * D⌉₊ : ℝ) := Nat.le_ceil (6 * D)
  have hlt : (⌈6 * D⌉₊ : ℝ) < 6 * D + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlt7 : (⌈6 * D⌉₊ : ℝ) < 7 * D := by linarith
  have hge7 : 7 ≤ ⌈6 * D⌉₊ := by
    have : (6 : ℝ) < (⌈6 * D⌉₊ : ℝ) := by linarith
    have : 6 < ⌈6 * D⌉₊ := by exact_mod_cast this
    omega
  have hpos : (0 : ℝ) < (⌈6 * D⌉₊ : ℝ) := by positivity
  have hρ1 : (2 : ℝ) / (⌈6 * D⌉₊ : ℝ) ≤ 1 := by
    rw [div_le_one hpos]
    have : (7 : ℝ) ≤ (⌈6 * D⌉₊ : ℝ) := by exact_mod_cast hge7
    linarith
  exact ⟨hge, hlt7, hge7, hρ1⟩

/-- Upper bound `e * m / q ≤ n` when `q ≥ 7`, `m < n / 2 + 1`, and `n ≥ 2 ^ 11`. -/
theorem exp_one_mul_div_le_of_le_half_add_one {m q : ℕ} {n : ℝ}
    (hq : 7 ≤ q) (hm : (m : ℝ) < n / 2 + 1) (hn : (2 ^ 11 : ℝ) ≤ n) :
    Real.exp 1 * (m : ℝ) / (q : ℝ) ≤ n := by
  have hq_pos : (0 : ℝ) < q := by positivity
  rw [div_le_iff₀ hq_pos]
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hq7 : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith only [he1, hq7, hm, hn, hm0]

end Cslib.Circuits.Boolean.IntegerMultWireLB
