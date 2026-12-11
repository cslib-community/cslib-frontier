/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.ContinuousTatonnement
public import CslibFrontier.GameTheory.Market.Leontief
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Scarf's 1960 Tâtonnement Instability Counterexample

This file formalizes Scarf's classic 3-good, 3-consumer Leontief exchange economy ([Scarf1960];
cited via [CodenottiVaradarajan2007], locator unverified) and proves global non-convergence of
continuous Walrasian tâtonnement from every non-equal strictly positive initial price vector.

## Main definitions

* `Cslib.GameTheory.Market.scarfMarket`: Scarf's 3-good, 3-consumer `LeontiefExchangeMarket`
  where trader `i : Fin 3` holds one unit of good `i` and has Leontief utility `min (x_i, x_{i+1})`.
* `Cslib.GameTheory.Market.scarfDemand`: unique Marshallian demand bundle of trader `i` at strictly
  positive prices `p`.
* `Cslib.GameTheory.Market.scarfExcessDemand`: aggregate excess demand
  `p_j / (p_j + p_{j+1}) + p_{j-1} / (p_{j-1} + p_j) - 1`.

## Main results

* `Cslib.GameTheory.Market.scarfMarket_demandSet_eq` and
  `Cslib.GameTheory.Market.scarfMarket_excessDemand_eq`: exact connection from
  `LeontiefExchangeMarket` to `scarfDemand` and `scarfExcessDemand` on `posOrthant (Fin 3)`.
* `Cslib.GameTheory.Market.isWalrasianEquilibrium_scarfExcessDemand_iff`: the unique equilibrium
  ray is `p 0 = p 1 = p 2 > 0`.
* `Cslib.GameTheory.Market.scarf_sum_sq_const` and `Cslib.GameTheory.Market.scarf_prod_const`:
  both conserved quantities `∑ j, (p t j)^2 = ∑ j, (p 0 j)^2` and `∏ j, p t j = ∏ j, p 0 j`
  along positive continuous tâtonnement trajectories.
* `Cslib.GameTheory.Market.existsUnique_scarf_tatonnement`: global forward existence and
  uniqueness on `[0, ∞)` from any `p₀ ∈ posOrthant (Fin 3)`.
* `Cslib.GameTheory.Market.scarf_not_tendsto_of_ne` and
  `Cslib.GameTheory.Market.exists_scarf_tatonnement_not_tendsto`: non-convergence from every
  non-equal positive initial price vector.

## References

* [Scarf1960] (primary PDF unverified; cited via [CodenottiVaradarajan2007])
* [CodenottiVaradarajan2007] (section locator unverified)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter
open scoped Topology

/-! ### Scarf's 3-good, 3-consumer Leontief exchange market -/

/-- **Scarf's 1960 3-good, 3-consumer Leontief exchange economy** ([Scarf1960]; cited via
[CodenottiVaradarajan2007], locator unverified): trader `i : Fin 3` is endowed with one unit of
good `i` and has Leontief utility `min (x_i, x_{i+1})`. -/
def scarfMarket : LeontiefExchangeMarket (Fin 3) (Fin 3) where
  endowment i g := if g = i then 1 else 0
  proportion i g := if g = i ∨ g = i + 1 then 1 else 0
  endowment_nonneg i g := by
    by_cases h : g = i
    · simp only [h, ↓reduceIte]
      exact zero_le_one
    · simp only [h, ↓reduceIte]
      exact le_rfl
  proportion_nonneg i g := by
    by_cases h : g = i ∨ g = i + 1
    · simp only [h, ↓reduceIte]
      exact zero_le_one
    · simp only [h, ↓reduceIte]
      exact le_rfl

@[simp] theorem scarfMarket_endowment (i g : Fin 3) :
    scarfMarket.endowment i g = if g = i then 1 else 0 := by
  unfold scarfMarket
  rfl

@[simp] theorem scarfMarket_proportion (i g : Fin 3) :
    scarfMarket.proportion i g = if g = i ∨ g = i + 1 then 1 else 0 := by
  unfold scarfMarket
  rfl

/-- Unique Marshallian demand bundle of trader `i` in Scarf's economy at strictly positive prices
`p`. -/
noncomputable def scarfDemand (p : Fin 3 → ℝ) (i g : Fin 3) : ℝ :=
  if g = i ∨ g = i + 1 then p i / (p i + p (i + 1)) else 0

@[simp] theorem scarfDemand_apply (p : Fin 3 → ℝ) (i g : Fin 3) :
    scarfDemand p i g = if g = i ∨ g = i + 1 then p i / (p i + p (i + 1)) else 0 := by
  unfold scarfDemand
  rfl

/-- Aggregate excess demand of Scarf's 1960 economy:
`z_j(p) = p_j / (p_j + p_{j+1}) + p_{j-1} / (p_{j-1} + p_j) - 1`. -/
noncomputable def scarfExcessDemand (p : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  p j / (p j + p (j + 1)) + p (j - 1) / (p (j - 1) + p j) - 1

@[simp] theorem scarfExcessDemand_apply (p : Fin 3 → ℝ) (j : Fin 3) :
    scarfExcessDemand p j =
      p j / (p j + p (j + 1)) + p (j - 1) / (p (j - 1) + p j) - 1 := by
  unfold scarfExcessDemand
  rfl

private lemma fin3_sum_cyclic {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) (i : Fin 3) :
    ∑ g : Fin 3, f g = f i + f (i + 1) + f (i - 1) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change f 0 + f 1 + f 2 = f 0 + f ((0 : Fin 3) + 1) + f ((0 : Fin 3) - 1)
    have h1 : (0 : Fin 3) + 1 = 1 := by decide
    have h2 : (0 : Fin 3) - 1 = 2 := by decide
    rw [h1, h2]
  · change f 0 + f 1 + f 2 = f 1 + f ((1 : Fin 3) + 1) + f ((1 : Fin 3) - 1)
    have h1 : (1 : Fin 3) + 1 = 2 := by decide
    have h2 : (1 : Fin 3) - 1 = 0 := by decide
    rw [h1, h2]
    ac_rfl
  · change f 0 + f 1 + f 2 = f 2 + f ((2 : Fin 3) + 1) + f ((2 : Fin 3) - 1)
    have h1 : (2 : Fin 3) + 1 = 0 := by decide
    have h2 : (2 : Fin 3) - 1 = 1 := by decide
    rw [h1, h2]
    ac_rfl

private lemma fin3_sub_one_ne (i : Fin 3) : i - 1 ≠ i ∧ i - 1 ≠ i + 1 := by
  fin_cases i <;> decide

private lemma fin3_add_one_ne (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 1 + 1 := by
  fin_cases i <;> decide

private lemma scarfMarket_totalSupply (g : Fin 3) :
    scarfMarket.toExchangeMarket.totalSupply g = 1 := by
  rw [ExchangeMarket.totalSupply_eq_sum]
  simp only [LeontiefExchangeMarket.toExchangeMarket_endowment, scarfMarket_endowment]
  rw [sum_eq_single g (fun i _ hne => by simp only [Ne.symm hne, ↓reduceIte])
    (fun h => (h (mem_univ g)).elim)]
  simp only [↓reduceIte]

private lemma scarfMarket_income (p : Fin 3 → ℝ) (i : Fin 3) :
    scarfMarket.toExchangeMarket.income p i = p i := by
  rw [ExchangeMarket.income_eq, expenditure_eq_sum]
  simp only [LeontiefExchangeMarket.toExchangeMarket_endowment, scarfMarket_endowment]
  rw [sum_eq_single i (fun g _ hne => by simp only [hne, ↓reduceIte, mul_zero])
    (fun h => (h (mem_univ i)).elim)]
  simp only [↓reduceIte, mul_one]

private lemma scarfMarket_cost (p : Fin 3 → ℝ) (i : Fin 3) :
    expenditure p (scarfMarket.proportion i) = p i + p (i + 1) := by
  rw [expenditure_eq_sum, fin3_sum_cyclic _ i]
  have h1 : scarfMarket.proportion i i = 1 := by
    rw [scarfMarket_proportion, ite_eq_left_iff]
    exact fun h => absurd (Or.inl rfl) h
  have h2 : scarfMarket.proportion i (i + 1) = 1 := by
    rw [scarfMarket_proportion, ite_eq_left_iff]
    exact fun h => absurd (Or.inr rfl) h
  have h3 : scarfMarket.proportion i (i - 1) = 0 := by
    rw [scarfMarket_proportion, ite_eq_right_iff]
    exact fun h => absurd h (not_or.2 (fin3_sub_one_ne i))
  rw [h1, h2, h3, mul_one, mul_one, mul_zero, add_zero]

/-- At any strictly positive price vector `p`, each trader `i` in `scarfMarket` has the unique
Marshallian demand bundle `scarfDemand p i`. -/
theorem scarfMarket_demandSet_eq {p : Fin 3 → ℝ} (hp : p ∈ posOrthant (Fin 3)) (i : Fin 3) :
    scarfMarket.toExchangeMarket.demandSet p i = {scarfDemand p i} := by
  have hf := scarfMarket.proportion_nonneg i
  have hpos : ∃ g : Fin 3, 0 < scarfMarket.proportion i g :=
    ⟨i, by
      have h1 : scarfMarket.proportion i i = 1 := by
        rw [scarfMarket_proportion, ite_eq_left_iff]
        exact fun h => absurd (Or.inl rfl) h
      rw [h1]
      exact one_pos⟩
  have hp_nn : ∀ g, 0 ≤ p g := fun g => (hp g).le
  have hm : 0 ≤ scarfMarket.toExchangeMarket.income p i := by
    rw [scarfMarket_income]
    exact hp_nn i
  have hcost : 0 < expenditure p (scarfMarket.proportion i) := by
    rw [scarfMarket_cost]
    exact add_pos (hp i) (hp (i + 1))
  ext b
  constructor
  · intro hb
    rw [Set.mem_singleton_iff]
    rw [ExchangeMarket.mem_demandSet, LeontiefExchangeMarket.toExchangeMarket_utility] at hb
    ext g
    rw [eq_proportion_of_mem_demandSet_leontiefUtility hf hpos hp_nn hm hcost hb (hp g)]
    rw [scarfMarket_income, scarfMarket_cost, scarfDemand_apply, scarfMarket_proportion]
    by_cases hg : g = i ∨ g = i + 1
    · simp only [hg, ↓reduceIte, mul_one]
    · simp only [hg, ↓reduceIte, mul_zero]
  · intro hb
    rw [Set.mem_singleton_iff] at hb
    rw [hb]
    rw [ExchangeMarket.mem_demandSet, LeontiefExchangeMarket.toExchangeMarket_utility,
      mem_demandSet_leontiefUtility_iff hf hpos hp_nn hm hcost]
    refine ⟨⟨fun g => ?_, ?_⟩, fun g hg => ?_⟩
    · rw [scarfDemand_apply]
      by_cases hor : g = i ∨ g = i + 1
      · simp only [hor, ↓reduceIte]
        exact div_nonneg (hp i).le (add_pos (hp i) (hp (i + 1))).le
      · simp only [hor, ↓reduceIte]
        exact le_rfl
    · rw [expenditure_eq_sum, fin3_sum_cyclic _ i, scarfMarket_income]
      have h1 : scarfDemand p i i = p i / (p i + p (i + 1)) := by
        rw [scarfDemand_apply, ite_eq_left_iff]
        exact fun h => absurd (Or.inl rfl) h
      have h2 : scarfDemand p i (i + 1) = p i / (p i + p (i + 1)) := by
        rw [scarfDemand_apply, ite_eq_left_iff]
        exact fun h => absurd (Or.inr rfl) h
      have h3 : scarfDemand p i (i - 1) = 0 := by
        rw [scarfDemand_apply, ite_eq_right_iff]
        exact fun h => absurd h (not_or.2 (fin3_sub_one_ne i))
      rw [h1, h2, h3, mul_zero, add_zero]
      have hden : p i + p (i + 1) ≠ 0 := (add_pos (hp i) (hp (i + 1))).ne'
      exact le_of_eq (by field_simp)
    · have hor : g = i ∨ g = i + 1 := by
        by_contra hnot
        simp only [scarfMarket_proportion, hnot, ↓reduceIte] at hg
        exact lt_irrefl _ hg
      simp only [scarfMarket_income, scarfMarket_cost, scarfDemand_apply, scarfMarket_proportion,
        hor, ↓reduceIte, mul_one]
      exact le_rfl

/-- Aggregate excess demand of `scarfMarket` at optimal demand profiles for `p ∈ posOrthant (Fin 3)`
equals `scarfExcessDemand p`. -/
theorem scarfMarket_excessDemand_eq {p : Fin 3 → ℝ} (hp : p ∈ posOrthant (Fin 3))
    {x : Fin 3 → Fin 3 → ℝ} (hdem : ∀ i, x i ∈ scarfMarket.toExchangeMarket.demandSet p i) :
    scarfMarket.toExchangeMarket.excessDemand x = scarfExcessDemand p := by
  funext j
  have hx : ∀ i, x i = scarfDemand p i := fun i => by
    have hi := hdem i
    rwa [scarfMarket_demandSet_eq hp i, Set.mem_singleton_iff] at hi
  rw [ExchangeMarket.excessDemand_eq, scarfMarket_totalSupply]
  simp_rw [hx]
  rw [fin3_sum_cyclic (fun i => scarfDemand p i j) j, scarfExcessDemand_apply]
  have h1 : scarfDemand p j j = p j / (p j + p (j + 1)) := by
    rw [scarfDemand_apply, ite_eq_left_iff]
    exact fun h => absurd (Or.inl rfl) h
  have h2 : scarfDemand p (j - 1) j = p (j - 1) / (p (j - 1) + p j) := by
    rw [scarfDemand_apply, sub_add_cancel, ite_eq_left_iff]
    exact fun h => absurd (Or.inr rfl) h
  have h3 : scarfDemand p (j + 1) j = 0 := by
    rw [scarfDemand_apply, ite_eq_right_iff]
    exact fun h => absurd h (not_or.2 (fin3_add_one_ne j))
  rw [h1, h2, h3, add_zero]

/-! ### Structural properties, local Lipschitz continuity, and unique equilibrium ray -/

theorem scarfExcessDemand_eq_sub {p : Fin 3 → ℝ} (hp : p ∈ posOrthant (Fin 3)) (j : Fin 3) :
    scarfExcessDemand p j = p j / (p j + p (j + 1)) - p j / (p (j - 1) + p j) := by
  rw [scarfExcessDemand_apply]
  have hden : p (j - 1) + p j ≠ 0 := (add_pos (hp (j - 1)) (hp j)).ne'
  field_simp
  ring

theorem isHomogeneousDegZero_scarfExcessDemand : IsHomogeneousDegZero scarfExcessDemand := by
  intro c hc p hp
  funext j
  simp only [scarfExcessDemand_apply, Pi.smul_apply, smul_eq_mul]
  have hpj : 0 < p j := hp j
  have hpj1 : 0 < p (j + 1) := hp (j + 1)
  have hpj_1 : 0 < p (j - 1) := hp (j - 1)
  have h1 : c * p j + c * p (j + 1) ≠ 0 := by positivity
  have h2 : c * p (j - 1) + c * p j ≠ 0 := by positivity
  have h3 : p j + p (j + 1) ≠ 0 := (add_pos (hp j) (hp (j + 1))).ne'
  have h4 : p (j - 1) + p j ≠ 0 := (add_pos (hp (j - 1)) (hp j)).ne'
  field_simp

theorem satisfiesWalrasLaw_scarfExcessDemand : SatisfiesWalrasLaw scarfExcessDemand := by
  intro p hp
  rw [expenditure_eq_sum, Fin.sum_univ_three]
  simp only [scarfExcessDemand_apply]
  have h01_add : (0 : Fin 3) + 1 = 1 := by decide
  have h01_sub : (0 : Fin 3) - 1 = 2 := by decide
  have h11_add : (1 : Fin 3) + 1 = 2 := by decide
  have h11_sub : (1 : Fin 3) - 1 = 0 := by decide
  have h21_add : (2 : Fin 3) + 1 = 0 := by decide
  have h21_sub : (2 : Fin 3) - 1 = 1 := by decide
  rw [h01_add, h01_sub, h11_add, h11_sub, h21_add, h21_sub]
  have d01 : p 0 + p 1 ≠ 0 := (add_pos (hp 0) (hp 1)).ne'
  have d12 : p 1 + p 2 ≠ 0 := (add_pos (hp 1) (hp 2)).ne'
  have d20 : p 2 + p 0 ≠ 0 := (add_pos (hp 2) (hp 0)).ne'
  field_simp
  ring

theorem scarfExcessDemand_div_sum_eq_zero {p : Fin 3 → ℝ} (hp : p ∈ posOrthant (Fin 3)) :
    ∑ j : Fin 3, scarfExcessDemand p j / p j = 0 := by
  have hterm : ∀ j : Fin 3, scarfExcessDemand p j / p j =
      1 / (p j + p (j + 1)) - 1 / (p (j - 1) + p j) := fun j => by
    rw [scarfExcessDemand_eq_sub hp j]
    have hj : p j ≠ 0 := (hp j).ne'
    have h1 : p j + p (j + 1) ≠ 0 := (add_pos (hp j) (hp (j + 1))).ne'
    have h2 : p (j - 1) + p j ≠ 0 := (add_pos (hp (j - 1)) (hp j)).ne'
    field_simp
  simp_rw [hterm]
  rw [Fin.sum_univ_three]
  have h01_add : (0 : Fin 3) + 1 = 1 := by decide
  have h01_sub : (0 : Fin 3) - 1 = 2 := by decide
  have h11_add : (1 : Fin 3) + 1 = 2 := by decide
  have h11_sub : (1 : Fin 3) - 1 = 0 := by decide
  have h21_add : (2 : Fin 3) + 1 = 0 := by decide
  have h21_sub : (2 : Fin 3) - 1 = 1 := by decide
  rw [h01_add, h01_sub, h11_add, h11_sub, h21_add, h21_sub]
  ring

/-- The unique positive Walrasian equilibrium ray of Scarf's economy is `p 0 = p 1 = p 2 > 0`. -/
theorem isWalrasianEquilibrium_scarfExcessDemand_iff {p : Fin 3 → ℝ} :
    IsWalrasianEquilibrium scarfExcessDemand p ↔
      (∀ j, 0 < p j) ∧ p 0 = p 1 ∧ p 1 = p 2 := by
  constructor
  · intro heq
    have hz := satisfiesWalrasLaw_scarfExcessDemand.eq_zero_of_isWalrasianEquilibrium heq
    have h1 := congrFun hz 1
    rw [Pi.zero_apply, scarfExcessDemand_eq_sub heq.1 1, sub_eq_zero] at h1
    have h1add : (1 : Fin 3) + 1 = 2 := by decide
    have h1sub : (1 : Fin 3) - 1 = 0 := by decide
    rw [h1add, h1sub] at h1
    have hinv1 : (p 1 + p 2)⁻¹ = (p 0 + p 1)⁻¹ :=
      mul_left_cancel₀ (heq.1 1).ne' (by simpa only [div_eq_mul_inv] using h1)
    have hsum1 : p 1 + p 2 = p 0 + p 1 := inv_inj.1 hinv1
    have h0 := congrFun hz 0
    rw [Pi.zero_apply, scarfExcessDemand_eq_sub heq.1 0, sub_eq_zero] at h0
    have h0add : (0 : Fin 3) + 1 = 1 := by decide
    have h0sub : (0 : Fin 3) - 1 = 2 := by decide
    rw [h0add, h0sub] at h0
    have hinv0 : (p 0 + p 1)⁻¹ = (p 2 + p 0)⁻¹ :=
      mul_left_cancel₀ (heq.1 0).ne' (by simpa only [div_eq_mul_inv] using h0)
    have hsum0 : p 0 + p 1 = p 2 + p 0 := inv_inj.1 hinv0
    exact ⟨heq.1, by linarith, by linarith⟩
  · rintro ⟨hp, h01, h12⟩
    refine ⟨hp, fun j => ?_⟩
    rw [scarfExcessDemand_eq_sub hp j]
    fin_cases j
    · change p 0 / (p 0 + p ((0 : Fin 3) + 1)) - p 0 / (p ((0 : Fin 3) - 1) + p 0) ≤ 0
      have h0add : (0 : Fin 3) + 1 = 1 := by decide
      have h0sub : (0 : Fin 3) - 1 = 2 := by decide
      rw [h0add, h0sub, h01, h12, sub_self]
    · change p 1 / (p 1 + p ((1 : Fin 3) + 1)) - p 1 / (p ((1 : Fin 3) - 1) + p 1) ≤ 0
      have h1add : (1 : Fin 3) + 1 = 2 := by decide
      have h1sub : (1 : Fin 3) - 1 = 0 := by decide
      rw [h1add, h1sub, h01, h12, sub_self]
    · change p 2 / (p 2 + p ((2 : Fin 3) + 1)) - p 2 / (p ((2 : Fin 3) - 1) + p 2) ≤ 0
      have h2add : (2 : Fin 3) + 1 = 0 := by decide
      have h2sub : (2 : Fin 3) - 1 = 1 := by decide
      rw [h2add, h2sub, h01, h12, sub_self]

private lemma abs_div_add_sub_le {a b a' b' m M d : ℝ}
    (ha : m / 2 ≤ a) (hb : m / 2 ≤ b) (ha' : m / 2 ≤ a') (hb' : m / 2 ≤ b')
    (hb'M : b' ≤ 2 * M) (ha'M : a' ≤ 2 * M) (hm : 0 < m)
    (hda : |a - a'| ≤ d) (hdb : |b - b'| ≤ d) :
    |a / (a + b) - a' / (a' + b')| ≤ 4 * M / m ^ 2 * d := by
  have hab : 0 < a + b := by linarith
  have hab' : 0 < a' + b' := by linarith
  have heq : a / (a + b) - a' / (a' + b') =
      ((a - a') * b' + a' * (b' - b)) / ((a + b) * (a' + b')) := by
    field_simp [hab.ne', hab'.ne']
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hab hab')]
  have hd : 0 ≤ d := (abs_nonneg _).trans hda
  have h1 : |(a - a') * b'| ≤ 2 * M * d := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ b' by linarith)]
    calc |a - a'| * b' ≤ d * (2 * M) :=
          mul_le_mul hda hb'M (by linarith) hd
      _ = 2 * M * d := by ring
  have h2 : |a' * (b' - b)| ≤ 2 * M * d := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ a' by linarith), abs_sub_comm]
    calc a' * |b - b'| ≤ (2 * M) * d :=
          mul_le_mul ha'M hdb (abs_nonneg _) (by linarith)
      _ = 2 * M * d := by ring
  have hnum : |(a - a') * b' + a' * (b' - b)| ≤ 4 * M * d := by
    linarith [abs_add_le ((a - a') * b') (a' * (b' - b))]
  have hden : m ^ 2 ≤ (a + b) * (a' + b') := by nlinarith
  have hM : 0 ≤ M := by linarith
  calc _ ≤ (4 * M * d) / m ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * M / m ^ 2 * d := by ring

theorem locallyLipschitzOn_scarfExcessDemand :
    LocallyLipschitzOn (posOrthant (Fin 3)) scarfExcessDemand := by
  intro p₀ hp₀
  set m : ℝ := univ.inf' univ_nonempty p₀
  set M : ℝ := univ.sup' univ_nonempty p₀
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun g _ => hp₀ g
  set box : Set (Fin 3 → ℝ) := Set.Icc (fun _ => m / 2) (fun _ => 2 * M)
  have hbox_nhd : box ∈ 𝓝[posOrthant (Fin 3)] p₀ := nhdsWithin_le_nhds <| pi_Icc_mem_nhds
    (fun g => by linarith [inf'_le p₀ (mem_univ g)])
    (fun g => by linarith [hm, inf'_le p₀ (mem_univ g), le_sup' p₀ (mem_univ g)])
  set K_r : ℝ := 8 * M / m ^ 2
  have hmM : m ≤ M :=
    (inf'_le p₀ (mem_univ (0 : Fin 3))).trans (le_sup' p₀ (mem_univ (0 : Fin 3)))
  have hM : 0 ≤ M := hm.le.trans hmM
  have hKr_nn : 0 ≤ K_r := by positivity
  refine ⟨⟨K_r, hKr_nn⟩, box, hbox_nhd, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hKr_nn dist_nonneg)).2 fun j => ?_
  rw [Real.dist_eq, scarfExcessDemand_apply, scarfExcessDemand_apply]
  have hsub : (x j / (x j + x (j + 1)) + x (j - 1) / (x (j - 1) + x j) - 1) -
      (y j / (y j + y (j + 1)) + y (j - 1) / (y (j - 1) + y j) - 1) =
      (x j / (x j + x (j + 1)) - y j / (y j + y (j + 1))) +
        (x (j - 1) / (x (j - 1) + x j) - y (j - 1) / (y (j - 1) + y j)) := by ring
  rw [hsub]
  have hd : ∀ k : Fin 3, |x k - y k| ≤ dist x y := fun k =>
    (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y k)
  have h1 := abs_div_add_sub_le (hx.1 j) (hx.1 (j + 1)) (hy.1 j) (hy.1 (j + 1))
    (hy.2 (j + 1)) (hy.2 j) hm (hd j) (hd (j + 1))
  have h2 := abs_div_add_sub_le (hx.1 (j - 1)) (hx.1 j) (hy.1 (j - 1)) (hy.1 j)
    (hy.2 j) (hy.2 (j - 1)) hm (hd (j - 1)) (hd j)
  have hKeq : 4 * M / m ^ 2 * dist x y + 4 * M / m ^ 2 * dist x y = K_r * dist x y := by
    simp only [K_r]
    ring
  linarith [abs_add_le (x j / (x j + x (j + 1)) - y j / (y j + y (j + 1)))
    (x (j - 1) / (x (j - 1) + x j) - y (j - 1) / (y (j - 1) + y j))]

/-! ### Conservation laws, global existence, and instability -/

/-- **First conservation law**: `∑ j, (p t j)^2 = ∑ j, (p 0 j)^2` along every positive
continuous tâtonnement trajectory of Scarf's economy. -/
theorem scarf_sum_sq_const {p : ℝ → Fin 3 → ℝ}
    (hode : IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin 3, p t j ^ 2 = ∑ j : Fin 3, p 0 j ^ 2 :=
  sum_sq_eq_of_isContinuousTatonnementOn satisfiesWalrasLaw_scarfExcessDemand hode hp ht

private lemma scarf_prod_deriv_eq_zero {q : Fin 3 → ℝ} (hq : q ∈ posOrthant (Fin 3)) :
    (scarfExcessDemand q 0 * q 1 + q 0 * scarfExcessDemand q 1) * q 2 +
      q 0 * q 1 * scarfExcessDemand q 2 = 0 := by
  have hsum : scarfExcessDemand q 0 / q 0 + scarfExcessDemand q 1 / q 1 +
      scarfExcessDemand q 2 / q 2 = 0 := by
    simpa only [Fin.sum_univ_three] using scarfExcessDemand_div_sum_eq_zero hq
  have h0 : q 0 ≠ 0 := (hq 0).ne'
  have h1 : q 1 ≠ 0 := (hq 1).ne'
  have h2 : q 2 ≠ 0 := (hq 2).ne'
  calc (scarfExcessDemand q 0 * q 1 + q 0 * scarfExcessDemand q 1) * q 2 +
        q 0 * q 1 * scarfExcessDemand q 2
      = (q 0 * q 1 * q 2) * (scarfExcessDemand q 0 / q 0 +
          scarfExcessDemand q 1 / q 1 + scarfExcessDemand q 2 / q 2) := by
        field_simp
    _ = 0 := by rw [hsum, mul_zero]

/-- **Second conservation law**: `∏ j, p t j = ∏ j, p 0 j` along every positive continuous
tâtonnement trajectory of Scarf's economy. -/
theorem scarf_prod_const {p : ℝ → Fin 3 → ℝ}
    (hode : IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    ∏ j : Fin 3, p t j = ∏ j : Fin 3, p 0 j := by
  have heq : (fun τ => ∏ j : Fin 3, p τ j) = fun τ => p τ 0 * p τ 1 * p τ 2 :=
    funext fun τ => Fin.prod_univ_three (p τ)
  have hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun τ => ∏ j : Fin 3, p τ j) 0 s := fun s hs => by
    rw [heq]
    have hmul := ((hode s hs.1 0).fun_mul (hode s hs.1 1)).fun_mul (hode s hs.1 2)
    exact hmul.congr_deriv (scarf_prod_deriv_eq_zero (hp s hs.1))
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩

private lemma scarf_sum_sq_const_on_Icc {γ : ℝ → Fin 3 → ℝ} {a b S₀ : ℝ}
    (hγd : IsIntegralCurveOn γ (fun _ => scarfExcessDemand) (Set.Icc a b))
    (hγU : ∀ t ∈ Set.Icc a b, γ t ∈ posOrthant (Fin 3)) (ha : ∑ j : Fin 3, γ a j ^ 2 = S₀) :
    ∀ t ∈ Set.Icc a b, ∑ j : Fin 3, γ t j ^ 2 = S₀ := by
  have hd : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun τ => ∑ j : Fin 3, γ τ j ^ 2) 0 (Set.Ici t) t :=
    fun t ht => by
      have hd_pi := hasDerivWithinAt_pi.1
        ((hγd t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht))
      have hterm : ∀ j : Fin 3, HasDerivWithinAt (fun τ => γ τ j ^ 2)
          (2 * (γ t j * scarfExcessDemand (γ t) j)) (Set.Ici t) t := fun j => by
        convert (hd_pi j).pow 2 using 1
        simp only [Nat.reduceSub, pow_one]
        push_cast
        ring
      have hsum : HasDerivWithinAt (fun τ => ∑ j : Fin 3, γ τ j ^ 2)
          (∑ j : Fin 3, 2 * (γ t j * scarfExcessDemand (γ t) j)) (Set.Ici t) t :=
        HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => hterm j
      have h0 : ∑ j : Fin 3, 2 * (γ t j * scarfExcessDemand (γ t) j) = 0 := by
        have hwt := satisfiesWalrasLaw_scarfExcessDemand (hγU t (Set.Ico_subset_Icc_self ht))
        rw [expenditure_eq_sum] at hwt
        calc ∑ j : Fin 3, 2 * (γ t j * scarfExcessDemand (γ t) j)
            = 2 * ∑ j : Fin 3, γ t j * scarfExcessDemand (γ t) j := by rw [← mul_sum]
          _ = 0 := by rw [hwt, mul_zero]
      exact hsum.congr_deriv h0
  have hcont : ContinuousOn (fun τ => ∑ j : Fin 3, γ τ j ^ 2) (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j : Continuous fun q : Fin 3 → ℝ => q j).comp_continuousOn
        hγd.continuousOn).pow 2
  intro t ht
  exact (constant_of_has_deriv_right_zero hcont hd t ht).trans ha

private lemma scarf_prod_const_on_Icc {γ : ℝ → Fin 3 → ℝ} {a b P₀ : ℝ}
    (hγd : IsIntegralCurveOn γ (fun _ => scarfExcessDemand) (Set.Icc a b))
    (hγU : ∀ t ∈ Set.Icc a b, γ t ∈ posOrthant (Fin 3)) (ha : ∏ j : Fin 3, γ a j = P₀) :
    ∀ t ∈ Set.Icc a b, ∏ j : Fin 3, γ t j = P₀ := by
  have heq : (fun τ => ∏ j : Fin 3, γ τ j) = fun τ => γ τ 0 * γ τ 1 * γ τ 2 :=
    funext fun τ => Fin.prod_univ_three (γ τ)
  have hd : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun τ => ∏ j : Fin 3, γ τ j) 0 (Set.Ici t) t :=
    fun t ht => by
      rw [heq]
      have hd_pi := hasDerivWithinAt_pi.1
        ((hγd t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht))
      have hmul := ((hd_pi 0).fun_mul (hd_pi 1)).fun_mul (hd_pi 2)
      exact hmul.congr_deriv (scarf_prod_deriv_eq_zero (hγU t (Set.Ico_subset_Icc_self ht)))
  have hcont : ContinuousOn (fun τ => ∏ j : Fin 3, γ τ j) (Set.Icc a b) := by
    rw [heq]
    exact (((continuous_apply 0).comp_continuousOn hγd.continuousOn).mul
      ((continuous_apply 1).comp_continuousOn hγd.continuousOn)).mul
      ((continuous_apply 2).comp_continuousOn hγd.continuousOn)
  intro t ht
  exact (constant_of_has_deriv_right_zero hcont hd t ht).trans ha

private lemma scarf_mem_invariant_box {S₀ P₀ : ℝ} (hS₀ : 0 < S₀) (_hP₀ : 0 < P₀)
    {q : Fin 3 → ℝ} (hq : q ∈ posOrthant (Fin 3))
    (hsum : ∑ j : Fin 3, q j ^ 2 = S₀) (hprod : ∏ j : Fin 3, q j = P₀) :
    q ∈ Set.Icc (fun _ => P₀ / S₀) (fun _ => Real.sqrt S₀) := by
  refine ⟨fun j => (div_le_iff₀ hS₀).2 ?_, fun j => ?_⟩
  · rw [Fin.sum_univ_three] at hsum
    rw [Fin.prod_univ_three] at hprod
    fin_cases j
    · change P₀ ≤ q 0 * S₀
      have hmul : q 1 * q 2 ≤ q 1 ^ 2 + q 2 ^ 2 := by
        nlinarith [sq_nonneg (q 1 - q 2), mul_pos (hq 1) (hq 2)]
      nlinarith [hq 0, sq_nonneg (q 0)]
    · change P₀ ≤ q 1 * S₀
      have hmul : q 0 * q 2 ≤ q 0 ^ 2 + q 2 ^ 2 := by
        nlinarith [sq_nonneg (q 0 - q 2), mul_pos (hq 0) (hq 2)]
      nlinarith [hq 1, sq_nonneg (q 1)]
    · change P₀ ≤ q 2 * S₀
      have hmul : q 0 * q 1 ≤ q 0 ^ 2 + q 1 ^ 2 := by
        nlinarith [sq_nonneg (q 0 - q 1), mul_pos (hq 0) (hq 1)]
      nlinarith [hq 2, sq_nonneg (q 2)]
  · exact Real.le_sqrt_of_sq_le
      (hsum ▸ single_le_sum (fun k _ => sq_nonneg (q k)) (mem_univ j))

/-- **Global forward existence and uniqueness** for continuous tâtonnement in Scarf's 1960
economy from any strictly positive initial price vector `p₀ ∈ posOrthant (Fin 3)`. -/
theorem existsUnique_scarf_tatonnement {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ∈ posOrthant (Fin 3)) :
    ∃ p : ℝ → Fin 3 → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p ∧
      (∀ t ≥ 0, p t ∈ posOrthant (Fin 3)) ∧
      ∀ q : ℝ → Fin 3 → ℝ, q 0 = p₀ →
        IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) q →
        (∀ t ≥ 0, q t ∈ posOrthant (Fin 3)) → Set.EqOn q p (Set.Ici 0) := by
  set S₀ : ℝ := ∑ j : Fin 3, p₀ j ^ 2
  set P₀ : ℝ := ∏ j : Fin 3, p₀ j
  have hS₀ : 0 < S₀ := sum_pos (fun j _ => pow_pos (hp₀ j) 2) univ_nonempty
  have hP₀ : 0 < P₀ := prod_pos fun j _ => hp₀ j
  let K : Set (Fin 3 → ℝ) :=
    Set.Icc (fun _ => P₀ / S₀) (fun _ => Real.sqrt S₀) ∩
      ((fun q => ∑ j : Fin 3, q j ^ 2) ⁻¹' {S₀} ∩ (fun q => ∏ j : Fin 3, q j) ⁻¹' {P₀})
  have hK_comp : IsCompact K := by
    have hcont_sum : Continuous fun q : Fin 3 → ℝ => ∑ j : Fin 3, q j ^ 2 :=
      continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow 2
    have hcont_prod : Continuous fun q : Fin 3 → ℝ => ∏ j : Fin 3, q j :=
      continuous_finsetProd Finset.univ fun j _ => continuous_apply j
    exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter
      ((isClosed_singleton.preimage hcont_sum).inter (isClosed_singleton.preimage hcont_prod)))
      Set.inter_subset_left
  have hKU : K ⊆ posOrthant (Fin 3) := fun q hq j =>
    lt_of_lt_of_le (div_pos hP₀ hS₀) (hq.1.1 j)
  have hp₀K : p₀ ∈ K := ⟨scarf_mem_invariant_box hS₀ hP₀ hp₀ rfl rfl, rfl, rfl⟩
  have hinv : ∀ ⦃a b : ℝ⦄ ⦃γ : ℝ → Fin 3 → ℝ⦄, a ≤ b → γ a ∈ K →
      IsIntegralCurveOn γ (fun _ => scarfExcessDemand) (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, γ t ∈ posOrthant (Fin 3)) →
      ∀ t ∈ Set.Icc a b, γ t ∈ K := fun a b γ _ hγa hγd hγU t ht => by
    have hsum := scarf_sum_sq_const_on_Icc hγd hγU hγa.2.1 t ht
    have hprod := scarf_prod_const_on_Icc hγd hγU hγa.2.2 t ht
    exact ⟨scarf_mem_invariant_box hS₀ hP₀ (hγU t ht) hsum hprod, hsum, hprod⟩
  obtain ⟨p, hp0, hpd, hpK⟩ := exists_hasDerivAt_Ici_of_isCompact_invariant isOpen_posOrthant
    locallyLipschitzOn_scarfExcessDemand hK_comp hKU hinv hp₀K
  have hp_ode : IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p :=
    fun t ht => hasDerivAt_pi.1 (hpd t ht)
  refine ⟨p, hp0, hp_ode, fun t ht => hKU (hpK t ht), fun q hq0 hq_ode hq_pos => ?_⟩
  exact eqOn_Ici_of_isContinuousTatonnementOn (α := fun _ => (1 : ℝ))
    locallyLipschitzOn_scarfExcessDemand
    (fun s hs g => by simpa only [one_mul] using hq_ode s hs g) hq_pos
    (fun s hs g => by simpa only [one_mul] using hp_ode s hs g) (fun t ht => hKU (hpK t ht))
    (hq0.trans hp0.symm)

private lemma cubic_amgm_eq_zero_iff_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : (a + b + c) ^ 3 = 27 * (a * b * c)) : a = b ∧ b = c := by
  have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
      ((a + b) / 2 - c) ^ 2 * (4 * (a + b) + c) + 27 / 4 * c * (a - b) ^ 2 := by ring
  have h0 : ((a + b) / 2 - c) ^ 2 * (4 * (a + b) + c) + 27 / 4 * c * (a - b) ^ 2 = 0 := by
    linarith
  have h1 : 0 ≤ ((a + b) / 2 - c) ^ 2 * (4 * (a + b) + c) := by positivity
  have h2 : 0 ≤ 27 / 4 * c * (a - b) ^ 2 := by positivity
  have ht1 : ((a + b) / 2 - c) ^ 2 * (4 * (a + b) + c) = 0 := by linarith
  have ht2 : 27 / 4 * c * (a - b) ^ 2 = 0 := by linarith
  have hab : a - b = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 ht2).resolve_left (by positivity))
  have hbc : (a + b) / 2 - c = 0 :=
    sq_eq_zero_iff.1 ((mul_eq_zero.1 ht1).resolve_right (by positivity))
  exact ⟨by linarith, by linarith⟩

/-- **Scarf's 1960 instability theorem**: every positive continuous tâtonnement trajectory starting
off the equilibrium ray `p 0 0 = p 0 1 = p 0 2` fails to converge to any price vector `pStar`. -/
theorem scarf_not_tendsto_of_ne {p : ℝ → Fin 3 → ℝ}
    (hode : IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant (Fin 3))
    (hne : ¬ (p 0 0 = p 0 1 ∧ p 0 1 = p 0 2)) (pStar : Fin 3 → ℝ) :
    ¬ Tendsto p atTop (𝓝 pStar) := by
  intro hlim
  have hp_lim : ∀ j : Fin 3, Tendsto (fun t => p t j) atTop (𝓝 (pStar j)) := fun j =>
    (continuous_apply j).continuousAt.tendsto.comp hlim
  have hp_nn : ∀ j : Fin 3, 0 ≤ pStar j := fun j =>
    le_of_tendsto_of_tendsto tendsto_const_nhds (hp_lim j)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hp t ht j).le)
  have hprod_lim : ∏ j : Fin 3, pStar j = ∏ j : Fin 3, p 0 j := by
    rw [Fin.prod_univ_three]
    refine tendsto_nhds_unique (((hp_lim 0).mul (hp_lim 1)).mul (hp_lim 2)) ?_
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    symm
    dsimp only
    rw [← Fin.prod_univ_three, scarf_prod_const hode hp ht]
  have hP0_pos : 0 < ∏ j : Fin 3, p 0 j := prod_pos fun j _ => hp 0 le_rfl j
  have hpStar_pos : pStar ∈ posOrthant (Fin 3) := fun j => by
    refine lt_of_le_of_ne (hp_nn j) ?_
    intro hj
    have hzero : ∏ k : Fin 3, pStar k = 0 := by
      rw [Fin.prod_univ_three]
      fin_cases j
      · rw [show pStar 0 = 0 from hj.symm, zero_mul, zero_mul]
      · rw [show pStar 1 = 0 from hj.symm, mul_zero, zero_mul]
      · rw [show pStar 2 = 0 from hj.symm, mul_zero]
    linarith [hprod_lim]
  have hcurve : IsIntegralCurveOn p (fun _ => scarfExcessDemand) (Set.Ici 0) := fun t ht =>
    (hasDerivAt_pi.2 (hode t ht)).hasDerivWithinAt
  have hz0 := IsIntegralCurveOn.apply_eq_zero_of_tendsto_Ici
    locallyLipschitzOn_scarfExcessDemand.continuousOn hcurve hp hpStar_pos hlim
  have heq_star : IsWalrasianEquilibrium scarfExcessDemand pStar :=
    ⟨hpStar_pos, fun j => by rw [hz0, Pi.zero_apply]⟩
  obtain ⟨_, h01, h12⟩ := isWalrasianEquilibrium_scarfExcessDemand_iff.1 heq_star
  have hsum_lim : ∑ j : Fin 3, pStar j ^ 2 = ∑ j : Fin 3, p 0 j ^ 2 := by
    rw [Fin.sum_univ_three]
    refine tendsto_nhds_unique
      ((((hp_lim 0).pow 2).add ((hp_lim 1).pow 2)).add ((hp_lim 2).pow 2)) ?_
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    symm
    dsimp only
    rw [← Fin.sum_univ_three (fun j => p t j ^ 2), scarf_sum_sq_const hode hp ht]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h01, h12] at hsum_lim
  rw [Fin.prod_univ_three, Fin.prod_univ_three, h01, h12] at hprod_lim
  have hcubic : (p 0 0 ^ 2 + p 0 1 ^ 2 + p 0 2 ^ 2) ^ 3 =
      27 * (p 0 0 ^ 2 * p 0 1 ^ 2 * p 0 2 ^ 2) := by
    have hs : p 0 0 ^ 2 + p 0 1 ^ 2 + p 0 2 ^ 2 = 3 * pStar 2 ^ 2 := by linarith
    have hp_cube : p 0 0 ^ 2 * p 0 1 ^ 2 * p 0 2 ^ 2 = (pStar 2 ^ 2) ^ 3 := by
      calc p 0 0 ^ 2 * p 0 1 ^ 2 * p 0 2 ^ 2
          = (p 0 0 * p 0 1 * p 0 2) ^ 2 := by ring
        _ = (pStar 2 * pStar 2 * pStar 2) ^ 2 := by rw [← hprod_lim]
        _ = (pStar 2 ^ 2) ^ 3 := by ring
    rw [hs, hp_cube]
    ring
  obtain ⟨h01_sq, h12_sq⟩ := cubic_amgm_eq_zero_iff_eq
    (pow_pos (hp 0 le_rfl 0) 2) (pow_pos (hp 0 le_rfl 1) 2) (pow_pos (hp 0 le_rfl 2) 2) hcubic
  have h01_p0 : p 0 0 = p 0 1 := by
    nlinarith [hp 0 le_rfl 0, hp 0 le_rfl 1]
  have h12_p0 : p 0 1 = p 0 2 := by
    nlinarith [hp 0 le_rfl 1, hp 0 le_rfl 2]
  exact hne ⟨h01_p0, h12_p0⟩

/-- Existential corollary: from any non-equal positive initial price `p₀ ∈ posOrthant (Fin 3)`,
the unique continuous tâtonnement trajectory of Scarf's economy preserves `∑ p_j^2` and `∏ p_j` and
never converges to any limit `pStar`. -/
theorem exists_scarf_tatonnement_not_tendsto {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ∈ posOrthant (Fin 3))
    (hne : ¬ (p₀ 0 = p₀ 1 ∧ p₀ 1 = p₀ 2)) :
    ∃ p : ℝ → Fin 3 → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p ∧
      (∀ t ≥ 0, p t ∈ posOrthant (Fin 3)) ∧
      (∀ t ≥ 0, ∑ j : Fin 3, p t j ^ 2 = ∑ j : Fin 3, p₀ j ^ 2) ∧
      (∀ t ≥ 0, ∏ j : Fin 3, p t j = ∏ j : Fin 3, p₀ j) ∧
      ∀ pStar, ¬ Tendsto p atTop (𝓝 pStar) := by
  obtain ⟨p, hp0, hode, hp_pos, _⟩ := existsUnique_scarf_tatonnement hp₀
  refine ⟨p, hp0, hode, hp_pos,
    fun t ht => by simpa only [hp0] using scarf_sum_sq_const hode hp_pos ht,
    fun t ht => by simpa only [hp0] using scarf_prod_const hode hp_pos ht,
    scarf_not_tendsto_of_ne hode hp_pos (by simpa only [hp0] using hne)⟩

end Cslib.GameTheory.Market
