/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Corruption
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.MerlinArthur.Defs
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Klauck's corruption method and `Ω(√n)` Merlin–Arthur lower bounds

This module proves Klauck's general corruption-method lower bound for Merlin–Arthur (`MA`)
communication protocols [Klauck][Klauck2003] and derives the `m · c = Ω(n)` tradeoffs and
`Ω(√n)` `MA` / `coMA` lower bounds for Set Disjointness and Inner Product modulo 2.

## Main results

* `Cslib.Communication.Corrupted.publicCoin_le`, `.ma_lower_bound`, `.ma_amplified_lower_bound`:
  averaging corruption over public-coin verifiers and Klauck's amplified `MA` lower bound.
* `Cslib.Communication.MAProtocol.disjointness_tradeoff`,
  `.le_mul_sq_ecomplexity_disjointness_add`: `m · c = Ω(n)` and `MA_{1/3}(DISJ_n) = Ω(√n)`.
* `Cslib.Communication.corrupted_uniform_dotProduct`, `.MAProtocol.dotProduct_tradeoff`,
  `.MAProtocol.le_mul_sq_ecomplexity_dotProduct_add`,
  `.MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add`: Lindsey-lemma corruption and `Ω(√n)`
  `MA` and `coMA` lower bounds for `x ⬝ᵥ y`.

## References

* [H. Klauck, *Rectangle Size Bounds and Threshold Covers in Communication Complexity*][Klauck2003]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib.Communication

open Finset Probability
open scoped ENNReal

/-! ### General `Corrupted` → `MA` lower bound -/

section CorruptionMA

private theorem ennreal_tsum_finset_sum {α β : Type*}
    (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' a : α, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a : α, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      rw [tsum_add, ih]

private theorem ofReal_sum_ite_toReal {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (ν : PMF α) :
    ENNReal.ofReal (∑ a ∈ s, if P a then (ν a).toReal else 0) =
      ∑ a ∈ s, if P a then ν a else 0 := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h, ENNReal.ofReal_toReal (PMF.apply_ne_top ν a)]

variable {X Y : Type*}

/-- Deterministic `ENNReal` corruption inequality for a single protocol `p` of depth at most
`c`. -/
private theorem Corrupted.protocol_le_ennreal [Fintype X] [Fintype Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {p : Protocol X Y Bool} {c : ℕ} (hdepth : p.depth ≤ c)
    (S : Finset (X × Y)) (hS : ∀ q ∈ S, f q.fst q.snd = true) :
    ENNReal.ofReal α * (∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) ≤
      (∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
      ENNReal.ofReal ((2 : ℝ) ^ c * δ) := by
  classical
  have hδ : 0 ≤ δ := hcorr.nonneg
  set w : X → Y → ℝ := fun x y =>
    α * (if f x y = true then (ν (x, y)).toReal else 0) -
      (if f x y = true then 0 else (ν (x, y)).toReal)
  have hsum := p.sum_filter_run_le_mul true w (K := δ) fun i _ => by
    have := hcorr {x | x ∈ p.leafAlice i} {y | y ∈ p.leafBob i}
    simp only [w, sum_sub_distrib, ← mul_sum]
    linarith
  have hleaves : (#{i | p.leafOutput i = true} : ℝ) * δ ≤ (2 : ℝ) ^ c * δ := by
    have hleaf : p.leafCount ≤ 2 ^ c :=
      p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right two_pos hdepth)
    have hcnt : (#{i | p.leafOutput i = true} : ℝ) ≤ (2 : ℝ) ^ c := by
      have h1 : #{i | p.leafOutput i = true} ≤ 2 ^ c :=
        (card_le_univ _).trans (by simpa using hleaf)
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hcnt hδ
  have hS_le :
      ∑ q ∈ S, (if p.run q.1 q.2 = true then (ν q).toReal else 0) ≤
      ∑ q : X × Y, (if p.run q.1 q.2 = true ∧ f q.1 q.2 = true then (ν q).toReal else 0) := by
    have h1 :
        ∑ q ∈ S, (if p.run q.1 q.2 = true then (ν q).toReal else 0) =
        ∑ q ∈ S, (if p.run q.1 q.2 = true ∧ f q.1 q.2 = true then (ν q).toReal else 0) :=
      sum_congr rfl fun q hq => by simp only [hS q hq, and_true]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun q _ _ => ?_
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hreal :
      α * (∑ q ∈ S, if p.run q.1 q.2 = true then (ν q).toReal else 0) ≤
        (∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0) +
        (2 : ℝ) ^ c * δ := by
    have hw_eq : ∑ q : X × Y with p.run q.1 q.2 = true, w q.1 q.2 =
        α * (∑ q : X × Y, if p.run q.1 q.2 = true ∧ f q.1 q.2 = true then (ν q).toReal else 0) -
        (∑ q : X × Y,
          if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0) := by
      rw [sum_filter, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      simp only [w]
      cases hfq : f q.1 q.2 <;> by_cases hpr : p.run q.1 q.2 = true <;> simp [hpr]
    have hα_mono := mul_le_mul_of_nonneg_left hS_le hα
    linarith
  have hof := ENNReal.ofReal_le_ofReal hreal
  have hnn : 0 ≤ ∑ q : X × Y,
      if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  rwa [ENNReal.ofReal_mul hα, ENNReal.ofReal_add hnn (by positivity),
    ofReal_sum_ite_toReal, ofReal_sum_ite_toReal] at hof

/-- Averaging `Corrupted` over an arbitrary (possibly infinite-support) public-coin protocol `μ`
of depth at most `c`: for every subset `S ⊆ f⁻¹(true)`,
`α * ∑_{q ∈ S} ν(q) · Pr[p(q) = 1] ≤ ∑_{f(q) = 0} ν(q) · Pr[p(q) = 1] + 2 ^ c · δ`. -/
theorem Corrupted.publicCoin_le [Fintype X] [Fintype Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {μ : PublicCoin X Y Bool} {c : ℕ} (hμ : μ.depth ≤ c)
    (S : Finset (X × Y)) (hS : ∀ q ∈ S, f q.fst q.snd = true) :
    α * (∑ q ∈ S, (ν q).toReal * (μ.toOuterMeasure {p | p.run q.fst q.snd = true}).toReal) ≤
      (∑ q : X × Y, if f q.fst q.snd = false then
        (ν q).toReal * (μ.toOuterMeasure {p | p.run q.fst q.snd = true}).toReal else 0) +
      (2 : ℝ) ^ c * δ := by
  classical
  have hδ : 0 ≤ δ := hcorr.nonneg
  have htsum :
      ∑' p : Protocol X Y Bool,
        μ p * (ENNReal.ofReal α * ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) ≤
      ∑' p : Protocol X Y Bool,
        μ p * ((∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
          ENNReal.ofReal ((2 : ℝ) ^ c * δ)) := by
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ μ.support
    · have hdepth : p.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_iff.mp hμ) p hp)
      exact mul_le_mul_right (hcorr.protocol_le_ennreal hα hdepth S hS) (μ p)
    · have h0 : μ p = 0 := by simpa [PMF.mem_support_iff] using hp
      simp [h0]
  have hmeas_eq (q : X × Y) :
      (∑' p : Protocol X Y Bool, μ p * if p.run q.1 q.2 = true then ν q else 0) =
        ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases h : p.run q.1 q.2 = true <;> simp [h, mul_comm]
  have hlhs :
      (∑' p : Protocol X Y Bool,
        μ p * (ENNReal.ofReal α * ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0)) =
      ENNReal.ofReal α * ∑ q ∈ S, ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} := by
    have hre : ∀ p : Protocol X Y Bool,
        μ p * (ENNReal.ofReal α * ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) =
        ENNReal.ofReal α * ∑ q ∈ S, μ p * if p.run q.1 q.2 = true then ν q else 0 := fun p => by
      rw [← mul_assoc, mul_comm (μ p), mul_assoc, mul_sum]
    simp_rw [hre, ENNReal.tsum_mul_left]
    congr 1
    rw [ennreal_tsum_finset_sum]
    exact sum_congr rfl fun q _ => hmeas_eq q
  have hrhs :
      (∑' p : Protocol X Y Bool,
        μ p * ((∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
          ENNReal.ofReal ((2 : ℝ) ^ c * δ))) =
      (∑ q : X × Y, if f q.1 q.2 = false then
        ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0) +
      ENNReal.ofReal ((2 : ℝ) ^ c * δ) := by
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    congr 1
    simp_rw [mul_sum]
    rw [ennreal_tsum_finset_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hfq : f q.1 q.2 = false
    · simp only [hfq, true_and, ite_true]
      exact hmeas_eq q
    · simp [hfq]
  rw [hlhs, hrhs] at htsum
  have hne_term (q : X × Y) :
      (if f q.1 q.2 = false then ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0) ≠ ⊤ := by
    split_ifs
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top ν q) (PMF.toOuterMeasure_ne_top μ _)
    · exact ENNReal.zero_ne_top
  have hreal_final := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun q _ => hne_term q, ENNReal.ofReal_ne_top⟩)
    htsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα,
    ENNReal.toReal_sum fun q _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top ν q) (PMF.toOuterMeasure_ne_top μ _),
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun q _ => hne_term q) ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum fun q _ => hne_term q,
    ENNReal.toReal_ofReal (by positivity)] at hreal_final
  have hterm1 : (∑ q ∈ S, (ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal) =
      ∑ q ∈ S, (ν q).toReal * (μ.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal :=
    sum_congr rfl fun q _ => ENNReal.toReal_mul
  have hterm2 :
      (∑ q : X × Y,
        (if f q.1 q.2 = false then
          ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0).toReal) =
      ∑ q : X × Y, if f q.1 q.2 = false then
        (ν q).toReal * (μ.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal else 0 :=
    sum_congr rfl fun q _ => by split_ifs <;> simp [ENNReal.toReal_mul]
  rwa [hterm1, hterm2] at hreal_final

/-- **Klauck's corruption lower bound for `MA` protocols** [Klauck][Klauck2003]: if `f`
is `(α, δ)`-corrupted on `true` under `ν` (`0 ≤ α`), then any `MAProtocol` solving `f` with error
`η`, proof length `m = M.proofBits`, and communication cost `≤ c` satisfies
`α * (1 - η) * ν(f⁻¹(true)) ≤ 2 ^ m * η * ν(f⁻¹(false)) + 2 ^ (m + c) * δ`. -/
theorem Corrupted.ma_lower_bound [Finite X] [Finite Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ η : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {M : MAProtocol X Y} {c : ℕ} (hsol : M.Solves η f) (hM : M.commCost ≤ c) :
    α * (1 - η) * (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal ≤
      (2 : ℝ) ^ M.proofBits * η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal +
      (2 : ℝ) ^ (M.proofBits + c) * δ := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hchoose : ∀ q : {q : X × Y // f q.1 q.2 = true},
      ∃ w : BitString M.proofBits, 1 - η ≤ M.acceptProb w q.val.1 q.val.2 :=
    fun q => hsol.1 q.val.1 q.val.2 q.property
  choose wit hwit using hchoose
  let S (w : BitString M.proofBits) : Finset (X × Y) :=
    univ.filter fun q => ∃ hq : f q.1 q.2 = true, wit ⟨q, hq⟩ = w
  have hper_w (w : BitString M.proofBits) :
      α * (1 - η) * (∑ q ∈ S w, (ν q).toReal) ≤
        η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal + (2 : ℝ) ^ c * δ := by
    have hS_true : ∀ q ∈ S w, f q.1 q.2 = true := fun q hq => (mem_filter.mp hq).2.1
    have hbase := hcorr.publicCoin_le hα ((M.depth_verifier_le_commCost w).trans hM)
      (S w) hS_true
    have hlhs_le :
        (1 - η) * (∑ q ∈ S w, (ν q).toReal) ≤
          ∑ q ∈ S w,
            (ν q).toReal * ((M.verifier w).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hft, hweq⟩ := (mem_filter.mp hq).2
      have hacc : 1 - η ≤ ((M.verifier w).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal := by
        rw [← hweq]
        exact hwit ⟨q, hft⟩
      rw [mul_comm (1 - η)]
      exact mul_le_mul_of_nonneg_left hacc ENNReal.toReal_nonneg
    have hrhs_le :
        (∑ q : X × Y, if f q.1 q.2 = false then
          (ν q).toReal * ((M.verifier w).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal else 0) ≤
        η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, mul_sum]
      refine sum_le_sum fun q _ => ?_
      by_cases hfq : f q.1 q.2 = false
      · simp only [hfq, Set.mem_ofPred_eq, ite_true]
        rw [mul_comm η]
        exact mul_le_mul_of_nonneg_left (hsol.2 q.1 q.2 hfq w) ENNReal.toReal_nonneg
      · simp [hfq]
    have hmul := mul_le_mul_of_nonneg_left hlhs_le hα
    rw [mul_assoc]
    linarith
  have hsum_w := sum_le_sum (s := (univ : Finset (BitString M.proofBits))) fun w _ => hper_w w
  have hpart :
      ∑ w : BitString M.proofBits, ∑ q ∈ S w, (ν q).toReal =
        (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal]
    have hfib := sum_fiberwise_of_maps_to
      (s := univ.filter fun q : X × Y => f q.1 q.2 = true)
      (t := (univ : Finset (BitString M.proofBits)))
      (g := fun q => if hq : f q.1 q.2 = true then wit ⟨q, hq⟩ else fun _ => false)
      (f := fun q => (ν q).toReal)
      (fun _ _ => mem_univ _)
    have h1 :
        ∑ w : BitString M.proofBits, ∑ q ∈ S w, (ν q).toReal =
        ∑ q ∈ univ.filter (fun q : X × Y => f q.1 q.2 = true), (ν q).toReal := by
      rw [← hfib]
      refine sum_congr rfl fun w _ => sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hq, rfl⟩
        exact ⟨hq, by simp [hq]⟩
      · rintro ⟨hq, hw⟩
        exact ⟨hq, by simpa [hq] using hw⟩
    rw [h1, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : f q.1 q.2 = true <;> simp [hq]
  rw [← mul_sum, hpart, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add] at hsum_w
  exact hsum_w

/-- **Amplified Klauck corruption lower bound**: combining `MAProtocol.Solves.amplify` with
`Corrupted.ma_lower_bound` yields a free repetition parameter `r : ℕ` trading proof length against
verifier communication. -/
theorem Corrupted.ma_amplified_lower_bound [Finite X] [Finite Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ ε : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α) (hε : ε ≤ 1 / 2)
    {M : MAProtocol X Y} {c : ℕ} (hsol : M.Solves ε f) (hM : M.commCost ≤ c) (r : ℕ) :
    let η := (4 * ε * (1 - ε)) ^ r
    α * (1 - η) * (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal ≤
      (2 : ℝ) ^ M.proofBits * η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal +
      (2 : ℝ) ^ (M.proofBits + 2 * r * c) * δ := by
  have h := hcorr.ma_lower_bound hα (hsol.amplify hε r) (M.commCost_amplify_le hM r)
  simpa only [MAProtocol.proofBits_amplify] using h

end CorruptionMA

/-! ### Klauck's `m · c = Ω(n)` and `Ω(√n)` lower bounds -/

section KlauckLowerBounds

/-- Arithmetic reduction for amplified `1 / 3`-error `MA` protocols: with `r = 6 * (m + k)`,
`(4 * (1 / 3) * (1 - 1 / 3)) ^ r = (8 / 9) ^ (6 * (m + k)) ≤ (1 / 2) ^ (m + k)`, so both the
amplified error and its `2 ^ m`-scaled union-bound product are at most `(1 / 2) ^ k`. -/
private theorem amplified_error_one_third_le (m k : ℕ) :
    (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k ∧
    (2 : ℝ) ^ m * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k := by
  have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ (m + k) := by
    rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) _
  refine ⟨h89.trans ?_, ?_⟩
  · rw [pow_add]
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_left (by positivity) h1
  · calc (2 : ℝ) ^ m * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k))
        ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + k) := mul_le_mul_of_nonneg_left h89 (by positivity)
      _ = (1 / 2 : ℝ) ^ k := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num

/-- Convert a multiplicative `m · c` tradeoff `n ≤ A * (m + 1) * (c + 1) + B` (`A ≠ 0`) into an
`Ω(√n)` lower bound on `MAProtocol.ecomplexity ε f`. -/
private theorem le_mul_sq_ecomplexity_add_of_tradeoff {X Y : Type*} {f : X → Y → Bool}
    {ε : ℝ} {n A B : ℕ} (hA : A ≠ 0)
    (htrade : ∀ (M : MAProtocol X Y) (c : ℕ), M.Solves ε f → M.commCost ≤ c →
      n ≤ A * (M.proofBits + 1) * (c + 1) + B) :
    (n : ℕ∞) ≤ (A : ℕ∞) * (MAProtocol.ecomplexity ε f + 1) ^ 2 + (B : ℕ∞) := by
  cases h : MAProtocol.ecomplexity ε f using ENat.recTopCoe with
  | top => simp [Nat.cast_ne_zero.mpr hA]
  | coe t =>
      obtain ⟨M, hsol, hcost⟩ := ENat.iInf_subtype_le_natCast_iff.mp h.le
      have hc_le : M.commCost ≤ (t : ℕ∞) := le_add_self.trans hcost
      have hm_le : M.proofBits ≤ t := Nat.cast_le.mp (le_self_add.trans hcost)
      have htr := htrade M t hsol hc_le
      have hsq : (M.proofBits + 1) * (t + 1) ≤ (t + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right (t + 1) (by omega)
      have hfin : n ≤ A * (t + 1) ^ 2 + B := by
        calc n ≤ A * (M.proofBits + 1) * (t + 1) + B := htr
          _ = A * ((M.proofBits + 1) * (t + 1)) + B := by ring
          _ ≤ A * (t + 1) ^ 2 + B := Nat.add_le_add_right (Nat.mul_le_mul_left A hsq) B
      exact_mod_cast hfin

/-- **Klauck's `MA` tradeoff for Set Disjointness** [Klauck][Klauck2003]: every
`MAProtocol` solving `disjointness` on `n`-bit strings with error `1 / 3`, proof length
`m = M.proofBits`, and verifier communication cost `≤ c` satisfies
`n ≤ 40320 * (m + 1) * (c + 1) + 2400`. -/
theorem MAProtocol.disjointness_tradeoff {n c : ℕ}
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (disjointness : BitString n → BitString n → Bool))
    (hM : M.commCost ≤ c) :
    n ≤ 40320 * (M.proofBits + 1) * (c + 1) + 2400 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set m₀ := (n - 1) / 2
  have hmn : 2 * m₀ + 1 ≤ n := by omega
  set U := Fin (2 * m₀ + 1)
  have hU : Fintype.card U = 2 * m₀ + 1 := Fintype.card_fin _
  set k := (m₀ + 1) / 48
  have hk : 48 * k ≤ m₀ + 1 := Nat.mul_div_le (m₀ + 1) 48
  let emb (s : Finset U) : BitString n := fun i => decide (i ∈ s.map (Fin.castLEEmb hmn))
  let M' : MAProtocol (Finset U) (Finset U) := M.comap emb emb
  have hsol' : M'.Solves (1 / 3) (fun x y : Finset U => decide (Disjoint x y)) := by
    have h := hsol.comap emb emb
    have hfun : (fun x y : Finset U => disjointness (emb x) (emb y)) =
        (fun x y : Finset U => decide (Disjoint x y)) :=
      funext₂ fun x y => disjointness_indicator (Fin.castLEEmb hmn) x y
    rwa [hfun] at h
  have hM' : M'.commCost ≤ c := (M.commCost_comap_le emb emb).trans hM
  set r := 6 * (M.proofBits + 7)
  have hbound :=
    (Disjointness.corrupted_hardDist hU hk).ma_amplified_lower_bound (by norm_num) (by norm_num)
      hsol' hM' r
  have hν_true : ((Disjointness.hardDist m₀ hU).toOuterMeasure
      {q | decide (Disjoint q.1 q.2) = true}).toReal = 1 / 2 :=
    Disjointness.hardDist_toOuterMeasure_disjoint hU
  have hν_false : ((Disjointness.hardDist m₀ hU).toOuterMeasure
      {q | decide (Disjoint q.1 q.2) = false}).toReal = 1 / 2 := by
    have hcompl : ({q : Finset U × Finset U | decide (Disjoint q.1 q.2) = false}) =
        ({q : Finset U × Finset U | decide (Disjoint q.1 q.2) = true})ᶜ := by
      ext q
      simp
    have hsum := PMF.toOuterMeasure_toReal_add_compl (Disjointness.hardDist m₀ hU)
      {q | decide (Disjoint q.1 q.2) = true}
    rw [hcompl]
    linarith
  dsimp only [M', proofBits_comap] at hbound
  rw [hν_true, hν_false] at hbound
  obtain ⟨hη_le, h2m_η⟩ := amplified_error_one_third_le M.proofBits 7
  have h128 : (1 / 2 : ℝ) ^ 7 = 1 / 128 := by norm_num
  rw [h128] at hη_le h2m_η
  set B := M.proofBits + 2 * r * c
  have h109 : (109 : ℝ) / 2304 ≤ (2 : ℝ) ^ B * (27 / 32 : ℝ) ^ k := by linarith
  have hnat : 109 * 32 ^ k ≤ 2304 * 2 ^ B * 27 ^ k := by
    have hreal : (109 : ℝ) * 32 ^ k ≤ 2304 * 2 ^ B * 27 ^ k := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h109
      linarith
    exact_mod_cast hreal
  have hk_le : k ≤ 5 * B + 24 :=
    (Disjointness.le_of_mul_pow_le (a := 109) (b := 2304) (d := 5) (by decide) hnat).trans
      (by omega)
  have hB_le : B ≤ 84 * (M.proofBits + 1) * (c + 1) := by
    have hr_eq : 2 * r = 12 * M.proofBits + 84 := by omega
    have hB_eq : B = M.proofBits + (12 * M.proofBits + 84) * c := by
      dsimp only [B]
      rw [hr_eq]
    nlinarith
  have hn_le : n ≤ 96 * k + 94 := by omega
  nlinarith

/-- **Klauck's `MA_{1/3}(DISJ_n) = Ω(√n)` lower bound** [Klauck][Klauck2003]. -/
theorem MAProtocol.le_mul_sq_ecomplexity_disjointness_add (n : ℕ) :
    (n : ℕ∞) ≤
      40320 * (MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1) ^ 2 + 2400 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    M.disjointness_tradeoff hsol hc

private theorem card_bitString_prod_real (n : ℕ) :
    (Fintype.card (BitString n × BitString n) : ℝ) = (2 : ℝ) ^ (2 * n) := by
  rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
    two_mul]

/-- **Uniform corruption of Inner Product mod 2** via Lindsey's lemma
(`BitString.sq_sum_signVal_dotProduct_le`): under the uniform distribution on
`BitString n × BitString n`, `x ⬝ᵥ y` is `(1, (1 / 2) ^ (n / 2))`-corrupted on both `true` and
`false`. -/
theorem corrupted_uniform_dotProduct (n : ℕ) (z : Bool) :
    Corrupted (PMF.uniformOfFintype (BitString n × BitString n))
      (fun x y : BitString n => x ⬝ᵥ y) z 1 ((1 / 2 : ℝ) ^ (n / 2)) := by
  intro A B
  have hmass (x y : BitString n) :
      ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal =
        1 / (2 : ℝ) ^ (2 * n) := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      card_bitString_prod_real, one_div]
  have hdiff :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (1 : ℝ) else 0) -
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (0 : ℝ) else 1) =
        BitString.signVal z * ∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    cases z <;> cases hxy : x ⬝ᵥ y <;> simp [BitString.signVal]
  have hlind := BitString.sq_sum_signVal_dotProduct_le A B
  have hA : (#A : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ A).trans_eq (by simp)
  have hB : (#B : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ B).trans_eq (by simp)
  have hsq : (∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) ^ 2 ≤ (2 : ℝ) ^ (3 * n) := by
    calc (∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) ^ 2
        ≤ (#A : ℝ) * #B * 2 ^ Fintype.card (Fin n) := hlind
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [Fintype.card_fin]
          gcongr
      _ = (2 : ℝ) ^ (3 * n) := by
          rw [← pow_add, ← pow_add]
          ring_nf
  have hsum_eq1 :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then
        ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) =
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 * n) := by
    simp_rw [hmass, sum_div, one_div, div_eq_mul_inv]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring
  have hsum_eq0 :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then 0 else
        ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal) =
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (0 : ℝ) else 1) / (2 : ℝ) ^ (2 * n) := by
    simp_rw [hmass, sum_div, one_div, div_eq_mul_inv]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [one_mul, hsum_eq1, hsum_eq0, ← sub_le_iff_le_add', ← sub_div, hdiff]
  have hsign_sq : (BitString.signVal z) ^ 2 = 1 := by
    cases z <;> norm_num [BitString.signVal]
  have hdiv_sq :
      ((BitString.signVal z * ∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) /
        (2 : ℝ) ^ (2 * n)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n / 2)) ^ 2 := by
    rw [div_pow, mul_pow, hsign_sq, one_mul, div_pow, one_pow,
      ← pow_mul (2 : ℝ) (2 * n) 2, div_pow, one_pow, ← pow_mul (2 : ℝ) (n / 2) 2]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow_le : (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ (n / 2 * 2) ≤ (2 : ℝ) ^ (2 * n * 2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans hpow_le
  exact le_of_sq_le_sq hdiv_sq (by positivity)

/-- Helper: under the uniform distribution on `BitString n × BitString n` (`1 ≤ n`), both `true`
and `false` values of `x ⬝ᵥ y` have probability at least `1 / 4`. -/
private theorem quarter_le_uniform_dotProduct {n : ℕ} (hn : 1 ≤ n) (z : Bool) :
    (1 / 4 : ℝ) ≤
      ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
        {q | q.1 ⬝ᵥ q.2 = z}).toReal := by
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, card_bitString_prod_real,
    div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
  have htrue : 2 * #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = true} + 2 ^ n =
      2 ^ n * 2 ^ n := by
    simpa using BitString.two_mul_card_dotProduct_eq_true_add_two_pow (ι := Fin n)
  have hall : #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = true} +
      #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = false} = 2 ^ n * 2 ^ n := by
    simpa [Fintype.card_fun, BitString] using card_filter_add_card_filter_not (s := univ)
      fun q : BitString n × BitString n => q.1 ⬝ᵥ q.2 = true
  have h2n : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hnat : 2 ^ n * 2 ^ n ≤ #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = z} * 4 := by
    cases z
    · nlinarith
    · nlinarith
  have hpow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [two_mul, pow_add]
  rw [hpow]
  exact_mod_cast hnat

/-- Shared `MA` tradeoff for `x ⬝ᵥ y` and `!(x ⬝ᵥ y)` (`z = true` or `z = false`). -/
private theorem dotProduct_tradeoff_aux {n c : ℕ} (z : Bool)
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (fun x y => decide (x ⬝ᵥ y = z)))
    (hM : M.commCost ≤ c) :
    n ≤ 72 * (M.proofBits + 1) * (c + 1) + 9 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set ν := PMF.uniformOfFintype (BitString n × BitString n)
  have hcorr : Corrupted ν (fun x y => decide (x ⬝ᵥ y = z)) true 1 ((1 / 2 : ℝ) ^ (n / 2)) := by
    intro A B
    have h := corrupted_uniform_dotProduct n z A B
    simpa only [decide_eq_true_eq] using h
  set r := 6 * (M.proofBits + 3)
  have hbound := hcorr.ma_amplified_lower_bound (by norm_num) (by norm_num) hsol hM r
  have hν_true : (1 / 4 : ℝ) ≤ (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = true}).toReal := by
    simpa [decide_eq_true_eq] using quarter_le_uniform_dotProduct hn z
  have hν_false : (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = false}).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
  obtain ⟨hη_le, h2m_η⟩ := amplified_error_one_third_le M.proofBits 3
  have h8 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rw [h8] at hη_le h2m_η
  have hη_nn : (0 : ℝ) ≤ (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r := by positivity
  set B := M.proofBits + 2 * r * c
  have hterm1 : (7 / 32 : ℝ) ≤
      1 * (1 - (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r) *
        (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = true}).toReal := by
    nlinarith
  have hterm2 : (2 : ℝ) ^ M.proofBits * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r *
      (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = false}).toReal ≤ 1 / 8 := by
    calc _ ≤ (2 : ℝ) ^ M.proofBits * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r * 1 :=
            mul_le_mul_of_nonneg_left hν_false (by positivity)
      _ ≤ 1 / 8 := by linarith
  have h16 : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (n / 2) := by linarith
  have hpow : (2 : ℕ) ^ (n / 2) ≤ 2 ^ (B + 4) := by
    have hreal : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ (B + 4) := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at h16
      rw [pow_add]
      linarith
    exact_mod_cast hreal
  have hdiv_le : n / 2 ≤ B + 4 := (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
  have hB_le : B ≤ 36 * (M.proofBits + 1) * (c + 1) := by
    have hr_eq : 2 * r = 12 * M.proofBits + 36 := by omega
    have hB_eq : B = M.proofBits + (12 * M.proofBits + 36) * c := by
      dsimp only [B]
      rw [hr_eq]
    nlinarith
  have h2div : n ≤ 2 * (n / 2) + 1 := by omega
  nlinarith

/-- **Klauck's `MA` tradeoff for Inner Product mod 2**: every `MAProtocol` solving `x ⬝ᵥ y` on
`n`-bit strings with error `1 / 3`, proof length `m`, and communication cost `≤ c` satisfies
`n ≤ 72 * (m + 1) * (c + 1) + 9`. -/
theorem MAProtocol.dotProduct_tradeoff {n c : ℕ}
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (fun x y : BitString n => x ⬝ᵥ y))
    (hM : M.commCost ≤ c) :
    n ≤ 72 * (M.proofBits + 1) * (c + 1) + 9 := by
  have hfun : (fun x y : BitString n => decide (x ⬝ᵥ y = true)) = (fun x y => x ⬝ᵥ y) :=
    funext₂ fun x y => by cases x ⬝ᵥ y <;> rfl
  exact dotProduct_tradeoff_aux true M (hfun.symm ▸ hsol) hM

/-- **`MA_{1/3}(IP_n) = Ω(√n)` lower bound**. -/
theorem MAProtocol.le_mul_sq_ecomplexity_dotProduct_add (n : ℕ) :
    (n : ℕ∞) ≤
      72 * (MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) + 1) ^ 2 + 9 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    M.dotProduct_tradeoff hsol hc

/-- **`coMA_{1/3}(IP_n) = Ω(√n)` lower bound**. -/
theorem MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add (n : ℕ) :
    (n : ℕ∞) ≤
      72 * (MAProtocol.coEcomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) + 1) ^ 2 + 9 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc => by
    have hfun : (fun x y : BitString n => decide (x ⬝ᵥ y = false)) =
        (fun x y => !(x ⬝ᵥ y)) := funext₂ fun x y => by cases x ⬝ᵥ y <;> rfl
    exact dotProduct_tradeoff_aux false M (hfun.symm ▸ hsol) hc

end KlauckLowerBounds

end Cslib.Communication
