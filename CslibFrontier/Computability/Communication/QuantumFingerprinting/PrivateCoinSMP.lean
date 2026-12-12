/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical private-coin SMP lower bound (`Babai–Kimmel 1997`, `Ω(√n)` for `EQ_n`)

Formalizes the classical private-coin simultaneous-message-passing (SMP) model `PrivateCoinSMP`
and proves the Babai–Kimmel `Ω(√n)` lower bound for `equality` [BabaiKimmel1997],
[KushilevitzNisan1997] via Hoeffding's inequality [Hoeffding1963] and a union bound over Bob's
message alphabet `BitString c`.

## Main definitions

* `Cslib.Communication.PrivateCoinSMP`, `Cslib.Communication.PrivateCoinSMP.acceptProb`,
  `Cslib.Communication.PrivateCoinSMP.Computes`: classical private-coin SMP protocols.

## Main results

* `Cslib.Communication.PrivateCoinSMP.card_image_le_two_pow_mul`: Babai–Kimmel row-count bound
  `#(univ.image f) ≤ 2 ^ (t * c)`.
* `Cslib.Communication.PrivateCoinSMP.le_mul_of_computes_equality`,
  `Cslib.Communication.PrivateCoinSMP.sqrt_lower_bound_equality`,
  `Cslib.Communication.PrivateCoinSMP.sqrt_div_sub_one_le_of_computes_equality`:
  Babai–Kimmel `Ω(√n)` classical private-coin SMP lower bound for `equality`.

## References

* [L. Babai, P. G. Kimmel, *Randomized Simultaneous Messages: Solution of a Problem of Yao in
  Communication Complexity*][BabaiKimmel1997]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

section PrivateCoinSMPLB

/-- A **classical private-coin simultaneous-message-passing (SMP) protocol** with `c`-bit messages:
Alice and Bob sample messages independently from private distributions on `BitString c`, and the
referee accepts `(a, b)` with probability `referee a b ∈ [0, 1]` [KushilevitzNisan1997]. -/
structure PrivateCoinSMP (X Y : Type*) (c : ℕ) where
  /-- Alice's private-coin message distribution on `BitString c`. -/
  alice : X → PMF (BitString c)
  /-- Bob's private-coin message distribution on `BitString c`. -/
  bob : Y → PMF (BitString c)
  /-- Referee's acceptance probability `R(a, b) ∈ [0, 1]`. -/
  referee : BitString c → BitString c → ℝ
  /-- Referee probabilities lie in `[0, 1]`. -/
  referee_mem : ∀ a b, referee a b ∈ Set.Icc 0 1

namespace PrivateCoinSMP

variable {X Y : Type*} {c : ℕ}

/-- Acceptance probability `𝔼_{a ~ alice x, b ~ bob y} [referee a b]`. -/
@[expose] noncomputable def acceptProb (P : PrivateCoinSMP X Y c) (x : X) (y : Y) : ℝ :=
  ∑ a : BitString c, ∑ b : BitString c,
    ((P.alice x a).toReal * (P.bob y b).toReal) * P.referee a b

theorem acceptProb_le_one (P : PrivateCoinSMP X Y c) (x : X) (y : Y) :
    P.acceptProb x y ≤ 1 := by
  calc P.acceptProb x y
      ≤ ∑ a : BitString c, ∑ b : BitString c, (P.alice x a).toReal * (P.bob y b).toReal := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        have hmul : 0 ≤ (P.alice x a).toReal * (P.bob y b).toReal := by positivity
        exact mul_le_of_le_one_right hmul (P.referee_mem a b).2
    _ = (∑ a : BitString c, (P.alice x a).toReal) * (∑ b : BitString c, (P.bob y b).toReal) := by
        simp_rw [← mul_sum, ← sum_mul]
    _ = 1 := by rw [PMF.sum_toReal, PMF.sum_toReal, mul_one]

/-- `P` computes `f : X → Y → Bool` with two-sided error at most `ε`. -/
@[expose] def Computes (P : PrivateCoinSMP X Y c) (f : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, (f x y = true → 1 - ε ≤ P.acceptProb x y) ∧
         (f x y = false → P.acceptProb x y ≤ ε)

/-- Hoeffding + union bound over Bob's alphabet `BitString c`: whenever
`2 ^ (c + 1) * exp (-2 * t * δ ^ 2) < 1`, every input `x : X` admits a `t`-tuple of Alice messages
whose empirical referee score approximates `𝔼_{a ~ alice x}[referee a b]` within `t * δ`
simultaneously for every `b : BitString c`. -/
private theorem exists_good_alice_sample (P : PrivateCoinSMP X Y c) {t : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * δ ^ 2) < 1) (x : X) :
    ∃ S : Fin t → BitString c, ∀ b : BitString c,
      |(∑ i : Fin t, P.referee (S i) b) -
        (t : ℝ) * (∑ a : BitString c, (P.alice x a).toReal * P.referee a b)| < (t : ℝ) * δ := by
  let μ := PMF.pi (fun _ : Fin t => P.alice x)
  let bad (b : BitString c) : Set (Fin t → BitString c) :=
    {ω | (t : ℝ) * δ ≤ |(∑ i : Fin t, P.referee (ω i) b) -
      ∑ _ : Fin t, ∑ a : BitString c, (P.alice x a).toReal * P.referee a b|}
  have hbad_le (b : BitString c) :
      (μ.toOuterMeasure (bad b)).toReal ≤ 2 * Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
    have h := PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin t => P.alice x)
      (fun _ a => P.referee a b) (fun _ a _ => P.referee_mem a b) hδ
    simpa only [Fintype.card_fin] using h
  have hunion :
      (μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)).toReal < 1 := by
    calc (μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)).toReal
        ≤ ∑ b : BitString c, (μ.toOuterMeasure (bad b)).toReal :=
          PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ bad
      _ ≤ ∑ _ : BitString c, (2 * Real.exp (-2 * (t : ℝ) * δ ^ 2)) :=
          sum_le_sum fun b _ => hbad_le b
      _ = (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
          rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            pow_succ']
          ring
      _ < 1 := ht
  have hcompl_pos :
      0 < (μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)ᶜ).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl μ
      (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)]
  obtain ⟨S, hS, _⟩ := (PMF.toOuterMeasure_toReal_pos_iff μ _).mp hcompl_pos
  refine ⟨S, fun b => ?_⟩
  have hnot : S ∉ bad b := fun hb => hS (Set.mem_biUnion (Finset.mem_univ b) hb)
  simp only [bad, Set.mem_ofPred_eq, not_le, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hnot
  exact hnot

/-- Averaging a uniform per-message approximation over `P.bob y` yields the same approximation for
`P.acceptProb x y`. -/
private theorem abs_sample_score_sub_mul_acceptProb_lt (P : PrivateCoinSMP X Y c) {t : ℕ} {δ : ℝ}
    {x : X} {S : Fin t → BitString c}
    (hS : ∀ b : BitString c,
      |(∑ i : Fin t, P.referee (S i) b) -
        (t : ℝ) * (∑ a : BitString c, (P.alice x a).toReal * P.referee a b)| < (t : ℝ) * δ)
    (y : Y) :
    |(∑ i : Fin t, ∑ b : BitString c, (P.bob y b).toReal * P.referee (S i) b) -
      (t : ℝ) * P.acceptProb x y| < (t : ℝ) * δ := by
  have hrew :
      (∑ i : Fin t, ∑ b : BitString c, (P.bob y b).toReal * P.referee (S i) b) -
        (t : ℝ) * P.acceptProb x y =
      ∑ b : BitString c, (P.bob y b).toReal *
        ((∑ i : Fin t, P.referee (S i) b) -
          (t : ℝ) * (∑ a : BitString c, (P.alice x a).toReal * P.referee a b)) := by
    sum_ring [acceptProb]
  rw [hrew]
  obtain ⟨b₀, hb₀⟩ := (P.bob y).support_nonempty
  have hb₀_pos : 0 < (P.bob y b₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb₀) (PMF.apply_ne_top _ _)
  calc |∑ b : BitString c, (P.bob y b).toReal *
          ((∑ i : Fin t, P.referee (S i) b) -
            (t : ℝ) * (∑ a : BitString c, (P.alice x a).toReal * P.referee a b))|
      ≤ ∑ b : BitString c, |(P.bob y b).toReal *
          ((∑ i : Fin t, P.referee (S i) b) -
            (t : ℝ) * (∑ a : BitString c, (P.alice x a).toReal * P.referee a b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ b : BitString c, (P.bob y b).toReal * ((t : ℝ) * δ) := by
        refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
        · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hS b).le ENNReal.toReal_nonneg
        · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_lt_mul_of_pos_left (hS b₀) hb₀_pos
    _ = (t : ℝ) * δ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- **Babai–Kimmel (1997) private-coin SMP row-count lower bound**: if a `c`-bit private-coin SMP
protocol computes `f` with two-sided error `ε < 1 / 2`, then for every `t` satisfying the Hoeffding
union bound `2 ^ (c + 1) * exp (-2 * t * ((1 - 2 * ε) / 2) ^ 2) < 1`, the number of distinct rows
of `f` is at most `2 ^ (t * c)`. -/
theorem card_image_le_two_pow_mul [Fintype X] [DecidableEq (Y → Bool)]
    {t : ℕ} {f : X → Y → Bool} {ε : ℝ}
    (P : PrivateCoinSMP X Y c) (hP : P.Computes f ε) (hε : ε < 1 / 2)
    (ht : (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2) < 1) :
    #(Finset.univ.image f) ≤ 2 ^ (t * c) := by
  set δ : ℝ := (1 - 2 * ε) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (c + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith [show (2 : ℝ) ^ (c + 1) < 1 by simpa using ht]
  choose S hS using P.exists_good_alice_sample hδ.le ht
  -- Two inputs with the same tuple `S x` agree on every `y : Y`.
  have hdet (x x' : X) (heq : S x = S x') : f x = f x' := by
    funext y
    have h1 := P.abs_sample_score_sub_mul_acceptProb_lt (hS x) y
    have h2 := P.abs_sample_score_sub_mul_acceptProb_lt (hS x') y
    rw [heq] at h1
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht_pos
    cases hfx : f x y <;> cases hfx' : f x' y
    · rfl
    · exfalso
      have ha : P.acceptProb x y ≤ ε := (hP x y).2 hfx
      have hb : 1 - ε ≤ P.acceptProb x' y := (hP x' y).1 hfx'
      have h1' := (abs_lt.mp h1).2
      have h2' := (abs_lt.mp h2).1
      dsimp only [δ] at h1' h2'
      nlinarith
    · exfalso
      have ha : 1 - ε ≤ P.acceptProb x y := (hP x y).1 hfx
      have hb : P.acceptProb x' y ≤ ε := (hP x' y).2 hfx'
      have h1' := (abs_lt.mp h1).1
      have h2' := (abs_lt.mp h2).2
      dsimp only [δ] at h1' h2'
      nlinarith
    · rfl
  let decode : (Fin t → BitString c) → (Y → Bool) := Function.extend S f (fun _ _ => false)
  have hdecode (x : X) : decode (S x) = f x := by
    have hex : ∃ x' : X, S x' = S x := ⟨x, rfl⟩
    simpa only [decode, Function.extend_def, dite_eq_left hex] using hdet _ x hex.choose_spec
  have himg : Finset.univ.image f = (Finset.univ.image S).image decode := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (hdecode x).symm
  calc #(Finset.univ.image f)
      ≤ #(Finset.univ.image S) := by rw [himg]; exact Finset.card_image_le
    _ ≤ #(Finset.univ : Finset (Fin t → BitString c)) := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (t * c) := by
        rw [Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_fin, ← pow_mul,
          mul_comm]

/-- Specialization of Babai–Kimmel [BabaiKimmel1997] to `equality`: any `t` satisfying the
Hoeffding union bound satisfies `n ≤ t * c`. -/
theorem le_mul_of_computes_equality {n t : ℕ} {ε : ℝ}
    (P : PrivateCoinSMP (BitString n) (BitString n) c)
    (hP : P.Computes equality ε) (hε : ε < 1 / 2)
    (ht : (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2) < 1) :
    n ≤ t * c := by
  have hcard := P.card_image_le_two_pow_mul hP hε ht
  have hinj : Function.Injective (equality (X := BitString n)) := by
    intro x₁ x₂ h
    exact (by simpa [equality] using congrFun h x₁ : x₂ = x₁).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, BitString.card] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- **Babai–Kimmel (1997) `Ω(√n)` classical private-coin SMP lower bound for `equality`** (squared
form) [BabaiKimmel1997], [KushilevitzNisan1997]: every `c`-bit private-coin SMP protocol computing
`equality` with error `ε < 1 / 2` satisfies
`(1 - 2 * ε) ^ 2 * n ≤ 2 * Real.log 2 * (c + 1) ^ 2`. -/
theorem sqrt_lower_bound_equality {n : ℕ} {ε : ℝ}
    (P : PrivateCoinSMP (BitString n) (BitString n) c)
    (hP : P.Computes equality ε) (hε : ε < 1 / 2) :
    (1 - 2 * ε) ^ 2 * (n : ℝ) ≤ 2 * Real.log 2 * ((c + 1 : ℝ) ^ 2) := by
  have hε0 : 0 ≤ ε := by
    have hx := (hP (fun _ => false) (fun _ => false)).1 (by simp [equality])
    linarith [P.acceptProb_le_one (fun _ => false) (fun _ => false)]
  have hgap_pos : 0 < 1 - 2 * ε := by linarith
  have hgap_le : 1 - 2 * ε ≤ 1 := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htwo_log2 : (1 : ℝ) < 2 * Real.log 2 := by
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    real_log [h4]
  set B : ℝ := 2 * ((c + 1 : ℝ)) * Real.log 2 / (1 - 2 * ε) ^ 2
  have hB0 : 0 ≤ B := by positivity
  let t : ℕ := Nat.floor B + 1
  have ht_gt : B < (t : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one B
  have ht_le : (t : ℝ) ≤ B + 1 := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hB0]
  have hhoeff :
      (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2) < 1 := by
    have hexp_gt : ((c + 1 : ℝ)) * Real.log 2 < 2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right ht_gt (by positivity : 0 < (1 - 2 * ε) ^ 2 / 2)
      have hBmul : B * ((1 - 2 * ε) ^ 2 / 2) = ((c + 1 : ℝ)) * Real.log 2 := by
        simp only [B]; field_simp
      linarith [show 2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2 = (t : ℝ) * ((1 - 2 * ε) ^ 2 / 2) by ring]
    real_log
  have hntc : (n : ℝ) ≤ (t : ℝ) * (c : ℝ) := by
    exact_mod_cast P.le_mul_of_computes_equality hP hε hhoeff
  have hstep : (n : ℝ) ≤ (B + 1) * (c : ℝ) :=
    hntc.trans (mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg c))
  have hmul_gap : (1 - 2 * ε) ^ 2 * (n : ℝ) ≤
      (1 - 2 * ε) ^ 2 * ((B + 1) * (c : ℝ)) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  have hsimp : (1 - 2 * ε) ^ 2 * ((B + 1) * (c : ℝ)) =
      2 * Real.log 2 * ((c + 1 : ℝ) * (c : ℝ)) + (1 - 2 * ε) ^ 2 * (c : ℝ) := by
    simp only [B]; field_simp
  rw [hsimp] at hmul_gap
  have hgap2_le : (1 - 2 * ε) ^ 2 ≤ 1 := by nlinarith
  have hlast : (1 - 2 * ε) ^ 2 * (c : ℝ) ≤ 2 * Real.log 2 * (c + 1 : ℝ) := by nlinarith
  nlinarith

/-- Explicit square-root corollary of Babai–Kimmel [BabaiKimmel1997]:
`(1 - 2 * ε) * √(n / (2 * log 2)) - 1 ≤ c`. -/
theorem sqrt_div_sub_one_le_of_computes_equality {n : ℕ} {ε : ℝ}
    (P : PrivateCoinSMP (BitString n) (BitString n) c)
    (hP : P.Computes equality ε) (hε : ε < 1 / 2) :
    (1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2)) - 1 ≤ (c : ℝ) := by
  have hlog2 : (0 : ℝ) < 2 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hsq := P.sqrt_lower_bound_equality hP hε
  have hdiv : ((1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2))) ^ 2 ≤ ((c + 1 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ hlog2]
    linarith
  have hc1 : (0 : ℝ) ≤ (c + 1 : ℝ) := by positivity
  have hlhs : 0 ≤ (1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2)) := by
    have : 0 < 1 - 2 * ε := by linarith
    positivity
  have hle : (1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2)) ≤ (c + 1 : ℝ) := by
    nlinarith
  linarith

end PrivateCoinSMP

end PrivateCoinSMPLB

end Cslib.Communication
