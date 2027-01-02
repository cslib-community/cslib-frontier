/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.ManyScales.Score

/-!
# Random lifetimes

Each variable survives each round independently with probability `θ = 2⁻²⁴`
(`Cslib.BitString.keptFraction`), so its lifetime is geometric. Here lifetimes are cut off at
the number `m` of rounds (`Cslib.BitString.lifetimeDist`), which changes neither the law of the
set of variables left in round `j ≤ m` nor the bound `θᵇ` on the cubeDensity of the set of variables
that survive exactly `b` more rounds.

Two facts about random lifetimes are used. A uniform point of the cube of round `j` has
independent bits, each set with probability `θʲ / 2` (`Cslib.BitString.expect_density_atRound`).
And, given the variables left in round `j` and the lifetimes beyond round `j + b`, the set of the
variables that survive exactly `b` more rounds is an independent random set of rates at most `θᵇ`
(`Cslib.BitString.expect_lifetimes_le`): step `b` of Section 5.2 does not look ahead.

This is part of Sections 5.2 and 5.3 of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.BitString.keptFraction`, `Cslib.BitString.lifetimeDist`,
  `Cslib.BitString.lifetimes`.

## Main results

* `Cslib.BitString.prob_le_lifetime`: a variable survives `c ≤ m` rounds with probability `θᶜ`.
* `Cslib.BitString.expect_lifetimes_le`: not looking ahead.
* `Cslib.BitString.expect_density_atRound`: the cube of round `j`.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Sections 5.2 and 5.3][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability
open scoped BigOperators

/-- The fraction `θ = 2⁻²⁴` of the variables that is kept in a round. -/
@[expose] noncomputable def keptFraction : ℝ :=
  1 / 2 ^ 24

theorem keptFraction_mem_Icc : keptFraction ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> norm_num [keptFraction]

theorem keptFraction_pow_mem_Icc (b : ℕ) : keptFraction ^ b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg keptFraction_mem_Icc.1 b, pow_le_one₀ keptFraction_mem_Icc.1 keptFraction_mem_Icc.2⟩

/-- The mass of the lifetime `a` among `0, …, m`. -/
private noncomputable def lifetimeMass (m a : ℕ) : ℝ :=
  if a < m then keptFraction ^ a * (1 - keptFraction) else keptFraction ^ m

private theorem lifetimeMass_nonneg (m a : ℕ) : 0 ≤ lifetimeMass m a := by
  have := keptFraction_mem_Icc
  unfold lifetimeMass
  split_ifs
  · exact mul_nonneg (pow_nonneg this.1 _) (by linarith [this.2])
  · exact pow_nonneg this.1 _

/-- The masses of the lifetimes of at least `c ≤ m` sum to `θᶜ`. -/
private theorem sum_lifetimeMass {m c : ℕ} (hc : c ≤ m) :
    ∑ a ∈ range (m + 1), (if c ≤ a then lifetimeMass m a else 0) = keptFraction ^ c := by
  have hgeom : ∑ a ∈ Ico c m, lifetimeMass m a = keptFraction ^ c - keptFraction ^ m := by
    have h1 : ∀ a ∈ Ico c m, lifetimeMass m a = keptFraction ^ a * (1 - keptFraction) :=
      fun a ha => by simp only [lifetimeMass, (mem_Ico.1 ha).2, ite_true]
    rw [sum_congr rfl h1, ← sum_mul]
    have := geom_sum_Ico_mul keptFraction hc
    linarith
  rw [← sum_filter, show (range (m + 1)).filter (c ≤ ·) = Ico c (m + 1) by ext; simp; omega,
    sum_Ico_succ_top hc, hgeom]
  simp only [lifetimeMass, lt_irrefl, ite_false]
  ring

variable (m : ℕ)

/-- The law of the lifetime of a variable that survives each round with probability `θ`, cut off
at `m` rounds. -/
noncomputable def lifetimeDist : FinDist ℝ (Fin (m + 1)) where
  pmf a := lifetimeMass m a
  nonneg a := lifetimeMass_nonneg m a
  sum_eq_one := by
    rw [Fin.sum_univ_eq_sum_range (lifetimeMass m) (m + 1)]
    simpa using sum_lifetimeMass (m := m) (c := 0) (Nat.zero_le m)

variable {m}

/-- A variable survives `c` rounds with probability `θᶜ`, for `c ≤ m`. -/
theorem prob_le_lifetime (c : ℕ) :
    (lifetimeDist m).prob (fun a => c ≤ (a : ℕ)) = if c ≤ m then keptFraction ^ c else 0 := by
  classical
  have hpmf (a : Fin (m + 1)) : (lifetimeDist m).pmf a = lifetimeMass m a := rfl
  trans ∑ a : Fin (m + 1), if c ≤ (a : ℕ) then lifetimeMass m a else 0
  · exact sum_congr rfl fun a _ => by rw [hpmf]; congr
  rw [Fin.sum_univ_eq_sum_range (fun a => if c ≤ a then lifetimeMass m a else 0)]
  split_ifs with hc
  · exact sum_lifetimeMass hc
  · exact sum_eq_zero fun a ha => ite_eq_right (by simp at ha; omega)

/-- Given that a lifetime is between `j` and `j + b`, it is `j + b` with probability at most
`θᵇ`. -/
theorem prob_lifetime_eq_le (j b : ℕ) :
    (lifetimeDist m).prob (fun a => (a : ℕ) = j + b) ≤
      keptFraction ^ b * (lifetimeDist m).prob fun a => j ≤ (a : ℕ) ∧ (a : ℕ) ≤ j + b := by
  classical
  let D := lifetimeDist m
  have split (P Q : Fin (m + 1) → Prop) (h : ∀ a, ¬(P a ∧ Q a)) :
      D.prob (fun a => P a ∨ Q a) = D.prob P + D.prob Q := by
    simp only [FinDist.prob, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases hP : P a <;> by_cases hQ : Q a <;> simp_all
  have last : D.prob (fun a => j + b ≤ (a : ℕ)) =
      D.prob (fun a => (a : ℕ) = j + b) + D.prob fun a => j + b < (a : ℕ) := by
    rw [← split _ _ fun a => by omega]
    exact D.prob_congr fun a => by omega
  have window : D.prob (fun a => j ≤ (a : ℕ)) =
      (D.prob fun a => j ≤ (a : ℕ) ∧ (a : ℕ) ≤ j + b) + D.prob fun a => j + b < (a : ℕ) := by
    rw [← split _ _ fun a => by omega]
    exact D.prob_congr fun a => by omega
  have decay : D.prob (fun a => j + b ≤ (a : ℕ)) ≤
      keptFraction ^ b * D.prob fun a => j ≤ (a : ℕ) := by
    rw [prob_le_lifetime (j + b)]
    split_ifs
    · rw [prob_le_lifetime, ite_eq_left (by omega), pow_add, mul_comm]
    · exact mul_nonneg (keptFraction_pow_mem_Icc b).1 (D.prob_nonneg _)
  rw [last, window] at decay
  nlinarith [mul_le_of_le_one_left (D.prob_nonneg fun a => j + b < (a : ℕ))
    (keptFraction_pow_mem_Icc b).2]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Independent lifetimes of the variables, cut off at `m` rounds. -/
noncomputable def lifetimes (m : ℕ) : FinDist ℝ (ι → Fin (m + 1)) :=
  FinDist.pi fun _ => lifetimeDist m

variable {ι}

/-- **Not looking ahead.** Given the set `Tⱼ` of the variables left in round `j` and the lifetimes
beyond round `j + b`, the set of the variables that survive exactly `b` more rounds is an
independent random set of rates at most `θᵇ`. So any bound that holds for every such random set
holds on average over the lifetimes. -/
theorem expect_lifetimes_le {j b : ℕ} (hb : 0 < b) {c : ℝ}
    (φ : Finset ι → (ι → ℕ) → Finset ι → ℝ)
    (h : ∀ T later (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1), (∀ i, p i ≤ keptFraction ^ b) →
      (randomSubset p hp).expect (φ T later) ≤ c) :
    ((lifetimes ι m).expect fun L =>
      φ {i | j ≤ (L i : ℕ)} (afterRounds b (afterRounds j fun i => (L i : ℕ)))
        {i | afterRounds j (fun i => (L i : ℕ)) i = b}) ≤ c := by
  classical
  let view (a : Fin (m + 1)) : Bool × Fin (m + 1) :=
    (decide (j ≤ (a : ℕ)), ⟨(a : ℕ) - j - b, by omega⟩)
  let E (a : Fin (m + 1)) : Bool := decide ((a : ℕ) - j = b)
  have rare (v : Bool × Fin (m + 1)) :
      (lifetimeDist m).prob (fun a => view a = v ∧ E a = true) ≤
        keptFraction ^ b * (lifetimeDist m).prob fun a => view a = v := by
    by_cases hv : v = (true, 0)
    · subst hv
      refine ((lifetimeDist m).prob_mono fun a ha => ?_).trans
        ((prob_lifetime_eq_le j b).trans_eq ?_)
      · simp only [view, E, Prod.mk.injEq, decide_eq_true_eq, Fin.ext_iff, Fin.val_zero] at ha
        omega
      · congr 1
        exact (lifetimeDist m).prob_congr fun a => by
          simp only [view, Prod.mk.injEq, decide_eq_true_eq, Fin.ext_iff, Fin.val_zero]
          omega
    · have hzero : (lifetimeDist m).prob (fun a => view a = v ∧ E a = true) = 0 := by
        refine ((lifetimeDist m).prob_congr (Q := fun _ => False) fun a =>
          ⟨fun ⟨seen, hE⟩ => hv ?_, False.elim⟩).trans (FinDist.prob_false _)
        simp only [E, decide_eq_true_eq] at hE
        rw [← seen]
        simp only [view, Prod.mk.injEq, decide_eq_true_eq, Fin.ext_iff, Fin.val_zero]
        omega
      rw [hzero]
      exact mul_nonneg (keptFraction_pow_mem_Icc b).1 (FinDist.prob_nonneg _ _)
  have := FinDist.expect_pi_le_of_view (ι := ι) (lifetimeDist m) view E
    (keptFraction_pow_mem_Icc b).1 rare
    (fun v R => φ {i | (v i).1 = true} (fun i => ((v i).2 : ℕ)) {i | R i = true})
    fun v p hp hpθ => by
      have := h {i | (v i).1 = true} (fun i => ((v i).2 : ℕ)) p hp hpθ
      rwa [expect_randomSubset] at this
  refine le_of_eq_of_le (FinDist.expect_congr _ fun L => ?_) this
  congr 1

/-- A uniform point of the cube of round `j ≤ m` has independent bits, each set with probability
`θʲ / 2`: the expected cubeDensity of the support of the polynomial of round `j` is the probability
that the polynomial is nonzero at such a point. -/
theorem expect_density_atRound (P : Multilinear ι) {j : ℕ} (h : j ≤ m) :
    ((lifetimes ι m).expect fun L =>
      cubeDensity (Function.support (P.atRound (fun i => (L i : ℕ)) j).eval)) =
      (FinDist.pi fun _ : ι => FinDist.coin (keptFraction ^ j / 2)
        (by have := keptFraction_pow_mem_Icc j; linarith [this.1])
        (by have := keptFraction_pow_mem_Icc j; linarith [this.2])).prob
        fun x => P.eval x ≠ 0 := by
  classical
  let f (w : Fin (m + 1) × Bool) : Bool := decide (j ≤ (w.1 : ℕ)) && w.2
  have one_bit : ((lifetimeDist m).prod (FinDist.uniform ℝ Bool)).map f =
      FinDist.coin (keptFraction ^ j / 2)
        (by have := keptFraction_pow_mem_Icc j; linarith [this.1])
        (by have := keptFraction_pow_mem_Icc j; linarith [this.2]) := by
    have htrue : (((lifetimeDist m).prod (FinDist.uniform ℝ Bool)).map f).pmf true =
        keptFraction ^ j / 2 := by
      have hp := prob_le_lifetime (m := m) j
      rw [ite_eq_left h] at hp
      rw [FinDist.map_pmf, sum_filter, Fintype.sum_prod_type, ← hp, FinDist.prob, sum_div]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : j ≤ (a : ℕ) <;> simp [f, ha]
      ring
    ext b
    cases b
    · have hsum := (((lifetimeDist m).prod (FinDist.uniform ℝ Bool)).map f).sum_eq_one
      rw [Fintype.sum_bool, htrue] at hsum
      simp only [FinDist.coin_pmf, Bool.false_eq_true, ite_false]
      linarith
    · simpa using htrue
  have hdens (L : ι → Fin (m + 1)) :
      cubeDensity (Function.support (P.atRound (fun i => (L i : ℕ)) j).eval) =
        (FinDist.pi fun _ : ι => FinDist.uniform ℝ Bool).expect fun y =>
          if P.eval (fun i => f (L i, y i)) ≠ 0 then 1 else 0 := by
    rw [FinDist.expect_pi_uniform, cubeDensity]
    refine expect_congr rfl fun y _ => ?_
    simp only [Function.mem_support, Multilinear.atRound, Multilinear.eval_restrict, f,
      mem_filter, mem_univ, true_and]
  simp only [hdens]
  rw [lifetimes, FinDist.expect_pi_expect_pi, FinDist.prob_eq_expect_ite,
    FinDist.expect_pi_comp _ f (fun x => if P.eval x ≠ 0 then (1 : ℝ) else 0), one_bit]

end Cslib.BitString
