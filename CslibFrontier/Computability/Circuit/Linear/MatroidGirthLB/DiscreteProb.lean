/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Discrete Probability Micro-Library and Decidable Bridges

Provides decidable filter-cardinality bridges for `hammingWeight` and `matrixNNZ` over `ZMod 2`,
together with a lightweight finite discrete probability library `FinDist` supporting expectation,
event probability, union bounds, Markov's inequality, point masses (`dirac`), uniform
distributions (`uniform`), independent binary products (`prod`), and finite indexed products (`pi`)
with single-coordinate conditioning (`pi_prob_le_of_update`).

## Main definitions

* `Cslib.Circuits.Linear.MatroidGirthLB.FinDist`: discrete probability distribution on a finite
  type `Ω`.
* `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.expect`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.prob`: expectation and event probability.
* `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.dirac`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.uniform`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.prod`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.pi`: standard distribution constructors.
* `Cslib.Circuits.Linear.MatroidGirthLB.piSplitEquiv`: equivalence isolating a single coordinate of
  a dependent product.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.hammingWeight_eq_card_filter`,
  `Cslib.Circuits.Linear.MatroidGirthLB.matrixNNZ_eq_card_filter`: decidable cardinality bridges.
* `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.prob_exists_finset_le`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.markov_le`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.markov_strict_lt_quarter`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.prod_prob_le_of_good`,
  `Cslib.Circuits.Linear.MatroidGirthLB.FinDist.pi_prob_le_of_update`: union bounds, Markov
  inequalities, and conditioning lemmas used in the depth-2 and depth-3 barrier constructions.
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Decidable Bridge Lemmas for `hammingWeight` and `matrixNNZ` -/

/-- Decidable filter-cardinality formula for `hammingWeight` over `ZMod 2`. -/
theorem hammingWeight_eq_card_filter {n : ℕ} (v : Fin n → ZMod 2) :
    hammingWeight v = (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card := by
  rw [hammingWeight_eq_hammingNorm, hammingNorm]

/-- Decidable filter-cardinality formula for `matrixNNZ` over `ZMod 2`. -/
theorem matrixNNZ_eq_card_filter {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matrixNNZ M = (Finset.univ.filter (fun p : Fin m × Fin n => M p.1 p.2 ≠ 0)).card := by
  unfold matrixNNZ
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ## Finite Discrete Probability Micro-Library -/

/-- A discrete probability distribution on a finite type `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  /-- Probability mass function assigning a weight to each outcome. -/
  pmf : Ω → ℝ
  /-- Every outcome has nonnegative probability mass. -/
  nonneg : ∀ ω, 0 ≤ pmf ω
  /-- Total probability mass over all outcomes equals `1`. -/
  sum_eq_one : ∑ ω, pmf ω = 1

/-- Expectation of a real-valued function under `μ`. -/
@[expose] def FinDist.expect {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, μ.pmf ω * f ω

/-- Probability of an event `P` under `μ`. -/
@[expose] noncomputable def FinDist.prob {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if P ω then μ.pmf ω else 0

theorem FinDist.prob_eq_expect_ite {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (P : Ω → Prop)
    [DecidablePred P] :
    μ.prob P = μ.expect (fun ω => if P ω then (1 : ℝ) else 0) := by
  unfold FinDist.prob FinDist.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : P ω <;> simp only [h, ↓reduceIte, mul_one, mul_zero]

theorem FinDist.prob_nonneg {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (P : Ω → Prop) :
    0 ≤ μ.prob P := by
  classical
  exact Finset.sum_nonneg fun ω _ => by split_ifs; exacts [μ.nonneg ω, le_rfl]

theorem FinDist.prob_le_one {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (P : Ω → Prop) :
    μ.prob P ≤ 1 := by
  classical
  unfold FinDist.prob
  calc ∑ ω, (if P ω then μ.pmf ω else 0)
      ≤ ∑ ω, μ.pmf ω := Finset.sum_le_sum fun ω _ => by split_ifs; exacts [le_rfl, μ.nonneg ω]
    _ = 1 := μ.sum_eq_one

theorem FinDist.prob_mono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : μ.prob P ≤ μ.prob Q := by
  classical
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : P ω
  · simp only [hp, h ω hp, ↓reduceIte, le_refl]
  · simp only [hp, ↓reduceIte]
    split_ifs
    · exact μ.nonneg ω
    · exact le_rfl

theorem FinDist.prob_congr {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) : μ.prob P = μ.prob Q :=
  le_antisymm (μ.prob_mono (fun ω hp => (h ω).mp hp)) (μ.prob_mono (fun ω hq => (h ω).mpr hq))

theorem FinDist.prob_false {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) :
    μ.prob (fun _ => False) = 0 := by
  classical
  simp only [FinDist.prob, ↓reduceIte, Finset.sum_const_zero]

theorem FinDist.prob_true {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) :
    μ.prob (fun _ => True) = 1 := by
  classical
  simp only [FinDist.prob, ↓reduceIte, μ.sum_eq_one]

theorem FinDist.prob_or_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (P Q : Ω → Prop) :
    μ.prob (fun ω => P ω ∨ Q ω) ≤ μ.prob P + μ.prob Q := by
  classical
  unfold FinDist.prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : P ω <;> by_cases hq : Q ω <;>
    simp only [hp, hq, or_true, true_or, or_self, ↓reduceIte, add_zero, zero_add, le_refl,
      le_add_iff_nonneg_right, μ.nonneg ω]

/-- Finite union bound over a `Finset`. -/
theorem FinDist.prob_exists_finset_le {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (P : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, μ.prob (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, FinDist.prob_false, Finset.sum_empty,
      le_refl]
  | insert a s ha ih =>
    calc μ.prob (fun ω => ∃ i ∈ insert a s, P i ω)
        ≤ μ.prob (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) := by
          refine μ.prob_mono fun ω ⟨i, hi, hpi⟩ => ?_
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact Or.inl hpi
          · exact Or.inr ⟨i, his, hpi⟩
      _ ≤ μ.prob (P a) + μ.prob (fun ω => ∃ i ∈ s, P i ω) := μ.prob_or_le _ _
      _ ≤ μ.prob (P a) + ∑ i ∈ s, μ.prob (P i) := by linarith
      _ = ∑ i ∈ insert a s, μ.prob (P i) := by rw [Finset.sum_insert ha]

/-- Finite union bound over a `Fintype`. -/
theorem FinDist.prob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (μ : FinDist Ω)
    (P : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i, P i ω) ≤ ∑ i, μ.prob (P i) := by
  have h := μ.prob_exists_finset_le Finset.univ P
  refine le_trans (μ.prob_mono fun ω ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩) h

/-- Probabilistic method: an event of probability `< 1` fails at some outcome. -/
theorem FinDist.exists_not_of_prob_lt_one {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {P : Ω → Prop} (h : μ.prob P < 1) : ∃ ω, ¬ P ω := by
  by_contra hall
  push Not at hall
  have h1 : μ.prob P = 1 := by
    classical
    unfold FinDist.prob
    simp only [hall, ↓reduceIte, μ.sum_eq_one]
  linarith

/-- If three bad events have probability sum `< 1`, some outcome avoids all three. -/
theorem FinDist.exists_good_of_three_bad {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {B₁ B₂ B₃ : Ω → Prop} (h : μ.prob B₁ + μ.prob B₂ + μ.prob B₃ < 1) :
    ∃ ω, ¬ B₁ ω ∧ ¬ B₂ ω ∧ ¬ B₃ ω := by
  have hbad : μ.prob (fun ω => B₁ ω ∨ B₂ ω ∨ B₃ ω) < 1 := by
    have h1 := μ.prob_or_le B₁ (fun ω => B₂ ω ∨ B₃ ω)
    have h2 := μ.prob_or_le B₂ B₃
    linarith
  obtain ⟨ω, hω⟩ := μ.exists_not_of_prob_lt_one hbad
  push Not at hω
  exact ⟨ω, hω⟩

theorem FinDist.expect_nonneg {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.expect f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

theorem FinDist.expect_mono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem FinDist.expect_congr {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω = g ω) : μ.expect f = μ.expect g :=
  Finset.sum_congr rfl fun ω _ => by rw [h ω]

theorem FinDist.expect_const {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  simp only [FinDist.expect, ← Finset.sum_mul, μ.sum_eq_one, one_mul]

theorem FinDist.expect_add {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  simp only [FinDist.expect, mul_add, Finset.sum_add_distrib]

theorem FinDist.expect_const_mul {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  simp only [FinDist.expect, Finset.mul_sum, mul_left_comm]

theorem FinDist.expect_finset_sum {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Markov's inequality: `Pr[f ≥ t] ≤ E[f] / t` for `f ≥ 0` and `t > 0`. -/
theorem FinDist.markov_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    μ.prob (fun ω => t ≤ f ω) ≤ μ.expect f / t := by
  classical
  rw [le_div_iff₀ ht]
  unfold FinDist.prob FinDist.expect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (μ.nonneg ω)
  · simp only [zero_mul]
    exact mul_nonneg (μ.nonneg ω) (hf ω)

/-- Strict Markov's inequality at factor `4`: `Pr[f > 4 E[f]] < 1 / 4` when `f ≥ 0` and
`E[f] > 0`. -/
theorem FinDist.markov_strict_lt_quarter {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hpos : 0 < μ.expect f) :
    μ.prob (fun ω => 4 * μ.expect f < f ω) < 1 / 4 := by
  classical
  set t : ℝ := 4 * μ.expect f
  by_cases hzero : μ.prob (fun ω => t < f ω) = 0
  · linarith
  · have hposP : 0 < μ.prob (fun ω => t < f ω) :=
      lt_of_le_of_ne (μ.prob_nonneg _) (Ne.symm hzero)
    have hex : ∃ ω, t < f ω ∧ 0 < μ.pmf ω := by
      by_contra hno
      push Not at hno
      have h0 : μ.prob (fun ω => t < f ω) = 0 := by
        unfold FinDist.prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact le_antisymm (hno ω h) (μ.nonneg ω)
        · rfl
      linarith
    obtain ⟨ω₀, hω₀, hpmf₀⟩ := hex
    have hlt : μ.prob (fun ω => t < f ω) * t < μ.expect f := by
      unfold FinDist.prob FinDist.expect
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
      · split_ifs with h
        · exact mul_le_mul_of_nonneg_left h.le (μ.nonneg ω)
        · simp only [zero_mul]
          exact mul_nonneg (μ.nonneg ω) (hf ω)
      · simp only [hω₀, ↓reduceIte]
        exact mul_lt_mul_of_pos_left hω₀ hpmf₀
    nlinarith

/-- Point mass distribution at `a`. -/
@[expose] noncomputable def FinDist.dirac {Ω : Type*} [Fintype Ω] (a : Ω) : FinDist Ω := by
  classical
  exact
    { pmf := fun ω => if ω = a then 1 else 0
      nonneg := fun ω => by split_ifs <;> norm_num
      sum_eq_one := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] }

/-- Expectation under a Dirac point mass evaluates at the point. -/
theorem FinDist.dirac_expect {Ω : Type*} [Fintype Ω] (a : Ω) (f : Ω → ℝ) :
    (FinDist.dirac a).expect f = f a := by
  classical
  simp only [FinDist.dirac, FinDist.expect, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Uniform distribution on a nonempty finite type. -/
@[expose] noncomputable def FinDist.uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinDist Ω where
  pmf := fun _ => (Fintype.card Ω : ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_eq_one := by
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- Uniform event probability equals filtered cardinality divided by total cardinality. -/
theorem FinDist.uniform_prob {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    [DecidablePred P] :
    (FinDist.uniform Ω).prob P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [FinDist.prob_eq_expect_ite]
  unfold FinDist.expect FinDist.uniform
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Product of two independent distributions. -/
@[expose] def FinDist.prod {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  pmf := fun p => μ.pmf p.1 * ν.pmf p.2
  nonneg := fun p => mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

theorem FinDist.prod_expect {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect (fun a => ν.expect (fun b => f (a, b))) := by
  simp only [FinDist.expect, FinDist.prod]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem FinDist.prod_comm_expect {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = (ν.prod μ).expect (fun p => f (p.2, p.1)) := by
  unfold FinDist.expect FinDist.prod
  refine Fintype.sum_equiv (Equiv.prodComm α β) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  ring

theorem FinDist.prod_prob {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (P : α × β → Prop) :
    (μ.prod ν).prob P = μ.expect (fun a => ν.prob (fun b => P (a, b))) := by
  classical
  simp only [FinDist.prob_eq_expect_ite]
  exact μ.prod_expect ν _

theorem FinDist.prod_prob_right {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (P : α × β → Prop) :
    (μ.prod ν).prob P = ν.expect (fun b => μ.prob (fun a => P (a, b))) := by
  classical
  simp only [FinDist.prob_eq_expect_ite]
  rw [μ.prod_comm_expect ν, ν.prod_expect μ]

theorem FinDist.prod_prob_fst {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (P : α → Prop) :
    (μ.prod ν).prob (fun p => P p.1) = μ.prob P := by
  classical
  rw [μ.prod_prob]
  unfold FinDist.expect FinDist.prob
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P a <;>
    simp only [ha, ↓reduceIte, ν.sum_eq_one, mul_one, Finset.sum_const_zero, mul_zero]

theorem FinDist.prod_prob_snd {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (Q : β → Prop) :
    (μ.prod ν).prob (fun p => Q p.2) = ν.prob Q := by
  rw [μ.prod_prob]
  exact μ.expect_const (ν.prob Q)

theorem FinDist.prod_expect_fst {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (f : α → ℝ) :
    (μ.prod ν).expect (fun p => f p.1) = μ.expect f := by
  rw [μ.prod_expect]
  simp only [FinDist.expect_const]

theorem FinDist.prod_expect_snd {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (g : β → ℝ) :
    (μ.prod ν).expect (fun p => g p.2) = ν.expect g := by
  rw [μ.prod_expect]
  exact μ.expect_const (ν.expect g)

theorem FinDist.prod_prob_cond_le {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (E : α → Prop) (P : α × β → Prop) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a, E a → ν.prob (fun b => P (a, b)) ≤ δ) :
    (μ.prod ν).prob (fun p => E p.1 ∧ P p) ≤ δ := by
  rw [μ.prod_prob]
  calc μ.expect (fun a => ν.prob (fun b => E a ∧ P (a, b)))
      ≤ μ.expect (fun _ => δ) := by
        refine μ.expect_mono fun a => ?_
        by_cases ha : E a
        · exact le_trans (ν.prob_mono (fun _ hb => hb.2)) (h a ha)
        · have h0 : ν.prob (fun b => E a ∧ P (a, b)) = 0 := by
            classical
            simp only [FinDist.prob, ha, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [h0]
          exact hδ
    _ = δ := μ.expect_const δ

/-- Conditioning bound splitting off the complement of a good first-coordinate event `E`. -/
theorem FinDist.prod_prob_le_of_good {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (E : α → Prop) (P : α × β → Prop) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a, E a → ν.prob (fun b => P (a, b)) ≤ δ) :
    (μ.prod ν).prob P ≤ μ.prob (fun a => ¬ E a) + δ := by
  have hfst : (μ.prod ν).prob (fun p => ¬ E p.1) = μ.prob (fun a => ¬ E a) :=
    μ.prod_prob_fst ν (fun a => ¬ E a)
  calc (μ.prod ν).prob P
      ≤ (μ.prod ν).prob (fun p => ¬ E p.1 ∨ (E p.1 ∧ P p)) := by
        refine FinDist.prob_mono _ fun p hp => ?_
        by_cases he : E p.1
        · exact Or.inr ⟨he, hp⟩
        · exact Or.inl he
    _ ≤ (μ.prod ν).prob (fun p => ¬ E p.1) + (μ.prod ν).prob (fun p => E p.1 ∧ P p) :=
        (μ.prod ν).prob_or_le _ _
    _ ≤ μ.prob (fun a => ¬ E a) + δ := by
        rw [hfst]
        linarith [μ.prod_prob_cond_le ν E P hδ h]

/-- Symmetry of an i.i.d. pair `μ.prod μ` under swapping coordinates. -/
theorem FinDist.prod_swap_prob {α : Type*} [Fintype α] (μ : FinDist α) (P : α × α → Prop) :
    (μ.prod μ).prob (fun p => P (p.2, p.1)) = (μ.prod μ).prob P := by
  classical
  simp only [FinDist.prob_eq_expect_ite]
  exact (μ.prod_comm_expect μ (fun ω => if P ω then (1 : ℝ) else 0)).symm

/-- Independent product over a finite index type `ι`. -/
@[expose] def FinDist.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, FinDist (α i)) : FinDist (∀ i, α i) where
  pmf := fun f => ∏ i, (μ i).pmf (f i)
  nonneg := fun f => Finset.prod_nonneg (fun i _ => (μ i).nonneg (f i))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i x => (μ i).pmf x)]
    exact Finset.prod_eq_one (fun i _ => (μ i).sum_eq_one)

theorem FinDist.pi_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i, FinDist (α i)) (g : ∀ i, α i → ℝ) :
    (FinDist.pi μ).expect (fun f => ∏ i, g i (f i)) = ∏ i, (μ i).expect (g i) := by
  simp only [FinDist.expect, FinDist.pi]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).pmf x * g i x)).symm

/-- Splitting a dependent product type at a single coordinate `i₀`. -/
@[expose] def piSplitEquiv {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i₀ : ι) :
    (∀ i, α i) ≃ α i₀ × (∀ i : {i // i ≠ i₀}, α i.val) where
  toFun f := (f i₀, fun j => f j.val)
  invFun p i := if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = i₀
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext
    · simp only [↓reduceDIte]
    · rename_i j; simp only [j.property, ↓reduceDIte]

theorem FinDist.pi_pmf_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinDist (α i))
    (i₀ : ι) (x : α i₀) (g : ∀ i : {i // i ≠ i₀}, α i.val) :
    (FinDist.pi μ).pmf ((piSplitEquiv i₀).symm (x, g)) =
      (μ i₀).pmf x * ∏ j : {i // i ≠ i₀}, (μ j.val).pmf (g j) := by
  simp only [FinDist.pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  congr 1
  · simp only [piSplitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) ?_
    intro i hi
    simp only [piSplitEquiv, Equiv.coe_fn_symm_mk, (Finset.mem_erase.mp hi).1, ↓reduceDIte]

theorem FinDist.pi_expect_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinDist (α i))
    (i₀ : ι) (h : α i₀ → ℝ) :
    (FinDist.pi μ).expect (fun f => h (f i₀)) = (μ i₀).expect h := by
  let g : ∀ i, α i → ℝ := fun i x => if eq : i = i₀ then h (eq ▸ x) else 1
  have hEq : (fun f : ∀ i, α i => h (f i₀)) = (fun f => ∏ i, g i (f i)) := by
    funext f
    rw [Finset.prod_eq_single i₀]
    · simp only [g, ↓reduceDIte]
    · intro b _ hb; simp only [g, hb, ↓reduceDIte]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [hEq, FinDist.pi_expect_prod, Finset.prod_eq_single i₀]
  · simp only [g, ↓reduceDIte]
  · intro b _ hb
    have hgb : g b = fun _ => (1 : ℝ) := by funext x; simp only [g, hb, ↓reduceDIte]
    rw [hgb, (μ b).expect_const]
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

theorem FinDist.pi_prob_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinDist (α i))
    (i₀ : ι) (P : α i₀ → Prop) :
    (FinDist.pi μ).prob (fun f => P (f i₀)) = (μ i₀).prob P := by
  classical
  rw [FinDist.prob_eq_expect_ite, FinDist.prob_eq_expect_ite]
  exact FinDist.pi_expect_eval μ i₀ (fun x => if P x then (1 : ℝ) else 0)

/-- Single-coordinate conditioning bound for an independent product distribution. -/
theorem FinDist.pi_prob_le_of_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinDist (α i))
    (i₀ : ι) (P : (∀ i, α i) → Prop) {δ : ℝ}
    (h : ∀ f : ∀ i, α i, (μ i₀).prob (fun x => P (Function.update f i₀ x)) ≤ δ) :
    (FinDist.pi μ).prob P ≤ δ := by
  classical
  let νrest : FinDist (∀ i : {i // i ≠ i₀}, α i.val) :=
    FinDist.pi (fun j : {i // i ≠ i₀} => μ j.val)
  have hsum :
      (FinDist.pi μ).prob P =
        νrest.expect (fun g => (μ i₀).prob (fun x => P ((piSplitEquiv i₀).symm (x, g)))) := by
    unfold FinDist.prob FinDist.expect
    rw [← Fintype.sum_equiv (piSplitEquiv i₀).symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FinDist.pi_pmf_split]
    split_ifs
    · simp only [νrest, FinDist.pi, mul_comm]
    · simp only [mul_zero]
  rw [hsum]
  calc νrest.expect (fun g => (μ i₀).prob (fun x => P ((piSplitEquiv i₀).symm (x, g))))
      ≤ νrest.expect (fun _ => δ) := by
        refine νrest.expect_mono fun g => ?_
        obtain ⟨x₀⟩ : Nonempty (α i₀) := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          have h1 := (μ i₀).sum_eq_one
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at h1
        let f₀ : ∀ i, α i := (piSplitEquiv i₀).symm (x₀, g)
        have hupd : ∀ x, (piSplitEquiv i₀).symm (x, g) = Function.update f₀ i₀ x := by
          intro x
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [piSplitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, Function.update_self]
          · simp only [piSplitEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte,
              Function.update_of_ne hi, f₀]
        simp_rw [hupd]
        exact h f₀
    _ = δ := νrest.expect_const δ

/-- Every nonzero binary vector has Hamming weight at least `1`. -/
theorem hammingWeight_pos_of_ne_zero {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    1 ≤ hammingWeight x := by
  by_contra h0
  have hzero : hammingWeight x = 0 := by omega
  rw [hammingWeight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  apply hx; ext j
  by_contra hxj
  exact hzero (Finset.mem_univ j) hxj

/-- Symmetrized half-product existence lemma: if `mat (ω.2, ω.1) = (mat ω)ᵀ`, primal girth fails
with probability `< 1/4`, and expected wire count is positive, then there exists a sample achieving
both primal and dual girth `≥ d_eff` with wire count at most `4 E[wires]`. -/
theorem sym_half_exists_good {H : Type*} [Fintype H] {n d_eff : ℕ}
    (μH : FinDist H) (mat : H × H → Matrix (Fin n) (Fin n) (ZMod 2)) (wires : H × H → ℕ)
    (hswap : ∀ ω : H × H, (mat ω).transpose = mat (ω.2, ω.1))
    (hPg : (μH.prod μH).prob (fun ω => matroidGirth (mat ω) < d_eff) < 1 / 4)
    (hE_pos : 0 < (μH.prod μH).expect (fun ω => (wires ω : ℝ))) :
    ∃ ω : H × H, d_eff ≤ matroidGirth (mat ω) ∧ d_eff ≤ matroidCogirth (mat ω) ∧
      (wires ω : ℝ) ≤ 4 * (μH.prod μH).expect (fun ω => (wires ω : ℝ)) := by
  have hPcg : (μH.prod μH).prob (fun ω => matroidCogirth (mat ω) < d_eff) =
      (μH.prod μH).prob (fun ω => matroidGirth (mat ω) < d_eff) := by
    rw [(μH.prod μH).prob_congr fun ω => by unfold matroidCogirth; rw [hswap]]
    exact FinDist.prod_swap_prob μH (fun ω => matroidGirth (mat ω) < d_eff)
  have hPw := (μH.prod μH).markov_strict_lt_quarter (fun ω => Nat.cast_nonneg (wires ω)) hE_pos
  obtain ⟨ω, hg, hcg, hw⟩ := (μH.prod μH).exists_good_of_three_bad
    (B₁ := fun ω => matroidGirth (mat ω) < d_eff)
    (B₂ := fun ω => matroidCogirth (mat ω) < d_eff)
    (B₃ := fun ω => 4 * (μH.prod μH).expect (fun ω => (wires ω : ℝ)) < (wires ω : ℝ))
    (by linarith)
  exact ⟨ω, not_lt.mp hg, not_lt.mp hcg, not_lt.mp hw⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
