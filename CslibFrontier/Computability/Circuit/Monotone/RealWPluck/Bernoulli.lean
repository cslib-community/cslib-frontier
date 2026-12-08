/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Probability.Spread.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Product Bernoulli Measure Helpers on Finite Subsets

Consolidates the product `Ber(p)^U` distribution lemmas used across the spread lemma,
deterministic weighted-max spread plucking (`WPluck`), and Harnik–Raz circuit prefix approximation,
together with an exact equivalence bridge `bernoulliProb_eq_productProb` to
`Cslib.Probability.Spread.productProb`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.sum_bernoulliWeight`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliWeight_eq_prod`: normalization and coordinate
  product form of `bernoulliWeight`.
* `Cslib.Circuits.Monotone.RealWPluck.bernoulliExpect_eq_bernoulliAverage`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_eq_productProb`: exact bridges to
  `Cslib.BitString.bernoulliAverage` and `Cslib.Probability.Spread.productProb`.
* `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_mono_param`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_mono_event`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_subset`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_factor_disjoint`: monotonicity, union bounds,
  cylinder probabilities, and disjoint-support factorization under `Ber(p)^U`.
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-- Product Bernoulli weights are nonnegative for `p ∈ [0, 1]`. -/
theorem bernoulliWeight_nonneg {U : Type*} [Fintype U]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Y : Finset U) :
    0 ≤ bernoulliWeight p Y :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Coordinate-product form of `bernoulliWeight`. -/
theorem bernoulliWeight_eq_prod {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (Y : Finset U) :
    bernoulliWeight p Y = ∏ u : U, if u ∈ Y then p else 1 - p := by
  unfold bernoulliWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun u : U => u ∈ Y)).card = Y.card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : (Finset.univ.filter (fun u : U => u ∉ Y)).card = Fintype.card U - Y.card := by
    have hEq : Finset.univ.filter (fun u : U => u ∉ Y) = Finset.univ \ Y := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [h1, h2]

private def boolFinsetEquiv (U : Type*) [Fintype U] [DecidableEq U] : (U → Bool) ≃ Finset U where
  toFun x := Finset.univ.filter fun u => x u = true
  invFun Y u := decide (u ∈ Y)
  left_inv x := by
    funext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
  right_inv Y := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

private lemma bitString_bernoulliWeight_eq {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (Y : Finset U) :
    Cslib.BitString.bernoulliWeight p ((boolFinsetEquiv U).symm Y) = bernoulliWeight p Y := by
  rw [Cslib.BitString.bernoulliWeight, bernoulliWeight_eq_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [boolFinsetEquiv, Equiv.coe_fn_symm_mk, decide_eq_true_eq]

private theorem bernoulliAverage_eq_sum_finset {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (g : (U → Bool) → ℝ) :
    Cslib.BitString.bernoulliAverage p g =
      ∑ W : Finset U, bernoulliWeight p W * g ((boolFinsetEquiv U).symm W) := by
  unfold Cslib.BitString.bernoulliAverage
  rw [← Equiv.sum_comp (boolFinsetEquiv U).symm]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [bitString_bernoulliWeight_eq]

/-- Bridge between `bernoulliExpect` on `Finset U` and `Cslib.BitString.bernoulliAverage` on
`U → Bool`. -/
theorem bernoulliExpect_eq_bernoulliAverage {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (f : Finset U → ℝ) :
    bernoulliExpect p f =
      Cslib.BitString.bernoulliAverage p (fun x => f (Finset.univ.filter fun u => x u = true)) := by
  rw [bernoulliAverage_eq_sum_finset]
  unfold bernoulliExpect
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hset : (Finset.univ.filter fun u => (boolFinsetEquiv U).symm Y u = true) = Y :=
    (boolFinsetEquiv U).apply_symm_apply Y
  rw [hset]

/-- Total product Bernoulli weight sums to `1`, transported from
`Cslib.BitString.bernoulliAverage_const`. -/
theorem sum_bernoulliWeight {U : Type*} [Fintype U] (p : ℝ) :
    ∑ Y : Finset U, bernoulliWeight p Y = 1 := by
  classical
  have h := bernoulliExpect_eq_bernoulliAverage (U := U) p (fun _ => 1)
  rw [Cslib.BitString.bernoulliAverage_const] at h
  simpa only [bernoulliExpect, mul_one] using h

private theorem bernoulliProb_eq_bernoulliAverage {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (E : Finset U → Prop) [DecidablePred E] :
    bernoulliProb p E =
      Cslib.BitString.bernoulliAverage p
        (fun x => if E (Finset.univ.filter fun u => x u = true) then (1 : ℝ) else 0) := by
  have hprob : bernoulliProb p E =
      bernoulliExpect p (fun Y => if E Y then (1 : ℝ) else 0) := by
    unfold bernoulliProb bernoulliExpect
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hE : E Y <;> simp only [hE, ↓reduceIte, mul_one, mul_zero]
  rw [hprob, bernoulliExpect_eq_bernoulliAverage]

/-- Bridge to `Cslib.Probability.Spread.productProb`: `bernoulliProb p E` equals
`Cslib.Probability.Spread.productProb p {Y | E Y}` on every finite universe `U`. -/
theorem bernoulliProb_eq_productProb {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (E : Finset U → Prop) :
    bernoulliProb p E = Cslib.Probability.Spread.productProb p {Y : Finset U | E Y} := by
  classical
  rw [bernoulliProb_eq_bernoulliAverage]
  unfold Cslib.Probability.Spread.productProb
  refine congrArg (Cslib.BitString.bernoulliAverage p) (funext fun x => ?_)
  by_cases hE : E (Finset.univ.filter fun u => x u = true)
  · simp only [hE, ↓reduceIte, Set.indicator_of_mem (show _ ∈ {Y' | E Y'} from hE), Pi.one_apply]
  · simp only [hE, ↓reduceIte, Set.indicator_of_notMem (show _ ∉ {Y' | E Y'} from hE)]

/-- Monotonicity of `bernoulliProb` in the density parameter `p` for upward-closed events,
transported from `Cslib.Probability.Spread.theta_mono`. -/
theorem bernoulliProb_mono_param {U : Type*} [Fintype U]
    {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1)
    {E : Finset U → Prop} (hE : ∀ ⦃A B : Finset U⦄, A ⊆ B → E A → E B) :
    bernoulliProb p₁ E ≤ bernoulliProb p₂ E := by
  classical
  rw [bernoulliProb_eq_productProb, bernoulliProb_eq_productProb]
  exact Cslib.Probability.Spread.theta_mono hp₁0 hp₁₂ hp₂1
    (fun _ _ hAB hA => hE hAB hA) Finset.univ

/-- Independence factorization for `K ⊆ Y ∧ ∀ A ∈ H, ¬ A ⊆ Y` when every `A ∈ H` is disjoint from
`K`, proved via `Cslib.BitString.bernoulliAverage_sumElim`. -/
theorem bernoulliProb_factor_disjoint {U : Type*} [Fintype U]
    (p : ℝ) (K : Finset U) (H : Finset (Finset U))
    (hdisj : ∀ A ∈ H, Disjoint A K) :
    bernoulliProb p (fun Y => K ⊆ Y ∧ ∀ A ∈ H, ¬ A ⊆ Y) =
      p ^ K.card * bernoulliProb p (fun Y => ∀ A ∈ H, ¬ A ⊆ Y) := by
  classical
  let e : {u : U // u ∈ K} ⊕ {u : U // u ∉ K} ≃ U := Equiv.sumCompl (· ∈ K)
  let toSet (P₁ : {u : U // u ∈ K} → Bool) (P₂ : {u : U // u ∉ K} → Bool) : Finset U :=
    Finset.univ.filter fun u => Sum.elim P₁ P₂ (e.symm u) = true
  have hK_iff (P₁ : {u : U // u ∈ K} → Bool) (P₂ : {u : U // u ∉ K} → Bool) :
      K ⊆ toSet P₁ P₂ ↔ P₁ = fun _ => true := by
    simp only [Finset.subset_iff, toSet, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    refine ⟨fun h ⟨u, hu⟩ => ?_, fun h u hu => ?_⟩
    · have hu' := h hu
      rwa [Equiv.sumCompl_symm_apply_of_pos hu, Sum.elim_inl] at hu'
    · rw [Equiv.sumCompl_symm_apply_of_pos hu, Sum.elim_inl]
      exact h ⟨u, hu⟩
  have hH_indep (P₁ : {u : U // u ∈ K} → Bool) (P₂ : {u : U // u ∉ K} → Bool) :
      (∀ A ∈ H, ¬ A ⊆ toSet P₁ P₂) ↔ ∀ A ∈ H, ¬ A ⊆ toSet (fun _ => false) P₂ := by
    refine forall₂_congr fun A hA => not_congr (forall₂_congr fun u hu => ?_)
    have huK : u ∉ K := Finset.disjoint_left.mp (hdisj A hA) hu
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, e,
      Equiv.sumCompl_symm_apply_of_neg huK, Sum.elim_inr]
  let c : ℝ := Cslib.BitString.bernoulliAverage p fun P₂ : {u : U // u ∉ K} → Bool =>
    if ∀ A ∈ H, ¬ A ⊆ toSet (fun _ => false) P₂ then (1 : ℝ) else 0
  have hRHS : bernoulliProb p (fun Y => ∀ A ∈ H, ¬ A ⊆ Y) = c := by
    rw [bernoulliProb_eq_bernoulliAverage, ← Cslib.BitString.bernoulliAverage_reindex e,
      Cslib.BitString.bernoulliAverage_sumElim]
    have hinner : (fun P₁ => Cslib.BitString.bernoulliAverage p fun P₂ =>
        if ∀ A ∈ H, ¬ A ⊆ toSet P₁ P₂ then (1 : ℝ) else 0) = fun _ => c := by
      funext P₁
      exact congrArg (Cslib.BitString.bernoulliAverage p)
        (funext fun P₂ => if_congr (hH_indep P₁ P₂) rfl rfl)
    rw [show (fun P₁ : {u : U // u ∈ K} → Bool =>
        Cslib.BitString.bernoulliAverage p fun P₂ : {u : U // u ∉ K} → Bool =>
          if ∀ A ∈ H, ¬ A ⊆ Finset.univ.filter fun u => Sum.elim P₁ P₂ (e.symm u) = true
          then (1 : ℝ) else 0) = fun _ => c from hinner,
      Cslib.BitString.bernoulliAverage_const]
  have hLHS : bernoulliProb p (fun Y => K ⊆ Y ∧ ∀ A ∈ H, ¬ A ⊆ Y) = p ^ K.card * c := by
    rw [bernoulliProb_eq_bernoulliAverage, ← Cslib.BitString.bernoulliAverage_reindex e,
      Cslib.BitString.bernoulliAverage_sumElim]
    have hinner : (fun P₁ : {u : U // u ∈ K} → Bool => Cslib.BitString.bernoulliAverage p fun P₂ =>
        if K ⊆ toSet P₁ P₂ ∧ ∀ A ∈ H, ¬ A ⊆ toSet P₁ P₂ then (1 : ℝ) else 0) =
        fun P₁ => if P₁ = fun _ => true then c else 0 := by
      funext P₁
      by_cases hP₁ : P₁ = fun _ => true
      · simp only [hP₁, ↓reduceIte, c]
        refine congrArg (Cslib.BitString.bernoulliAverage p) (funext fun P₂ => ?_)
        exact (if_congr (and_congr (hK_iff _ P₂) (hH_indep _ P₂)) rfl rfl).trans
          (by simp only [true_and])
      · simp only [hP₁, ↓reduceIte]
        have hzero : (fun P₂ : {u : U // u ∉ K} → Bool =>
            if K ⊆ toSet P₁ P₂ ∧ ∀ A ∈ H, ¬ A ⊆ toSet P₁ P₂ then (1 : ℝ) else 0) = fun _ => 0 := by
          funext P₂
          have hnot : ¬ K ⊆ toSet P₁ P₂ := by rwa [hK_iff]
          simp only [hnot, false_and, ↓reduceIte]
        rw [hzero, Cslib.BitString.bernoulliAverage_const]
    rw [show (fun P₁ : {u : U // u ∈ K} → Bool =>
        Cslib.BitString.bernoulliAverage p fun P₂ : {u : U // u ∉ K} → Bool =>
          if K ⊆ (Finset.univ.filter fun u => Sum.elim P₁ P₂ (e.symm u) = true) ∧
            ∀ A ∈ H, ¬ A ⊆ Finset.univ.filter fun u => Sum.elim P₁ P₂ (e.symm u) = true
          then (1 : ℝ) else 0) = fun P₁ => if P₁ = fun _ => true then c else 0 from hinner]
    unfold Cslib.BitString.bernoulliAverage
    rw [Fintype.sum_eq_single (fun _ : {u : U // u ∈ K} => true)
      (fun P₁ hne => by simp only [hne, ↓reduceIte, mul_zero])]
    simp only [↓reduceIte, Cslib.BitString.bernoulliWeight, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  rw [hLHS, hRHS]

/-- Cylinder probability `Pr_{Y ~ Ber(p)^U}[T ⊆ Y] = p^{|T|}`. -/
theorem bernoulliProb_subset {U : Type*} [Fintype U] (p : ℝ) (T : Finset U) :
    bernoulliProb p (fun Y => T ⊆ Y) = p ^ T.card := by
  have h := bernoulliProb_factor_disjoint p T (∅ : Finset (Finset U)) (by
    intro A hA
    exact absurd hA (Finset.notMem_empty A))
  have h1 : (fun Y : Finset U => T ⊆ Y ∧ ∀ A ∈ (∅ : Finset (Finset U)), ¬ A ⊆ Y) =
      (fun Y : Finset U => T ⊆ Y) := by
    funext Y
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
  have h2 : bernoulliProb p (fun Y : Finset U => ∀ A ∈ (∅ : Finset (Finset U)), ¬ A ⊆ Y) = 1 := by
    classical
    unfold bernoulliProb
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, sum_bernoulliWeight]
  rw [h1, h2, mul_one] at h
  exact h

/-- Probability of the constant `True` event is `1`. -/
theorem bernoulliProb_true {U : Type*} [Fintype U] (p : ℝ) :
    bernoulliProb p (fun _ : Finset U => True) = 1 := by
  classical
  unfold bernoulliProb
  simp only [↓reduceIte, sum_bernoulliWeight]

/-- Probability of the constant `False` event is `0`. -/
theorem bernoulliProb_false {U : Type*} [Fintype U] (p : ℝ) :
    bernoulliProb p (fun _ : Finset U => False) = 0 := by
  classical
  unfold bernoulliProb
  simp only [↓reduceIte, Finset.sum_const_zero]

/-- Event probabilities are nonnegative for `p ∈ [0, 1]`. -/
theorem bernoulliProb_nonneg {U : Type*} [Fintype U] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset U → Prop) : 0 ≤ bernoulliProb p E := by
  classical
  unfold bernoulliProb
  refine Finset.sum_nonneg fun Y _ => ?_
  split_ifs
  · exact bernoulliWeight_nonneg hp0 hp1 Y
  · exact le_rfl

/-- Monotonicity of `bernoulliProb` under pointwise event implication. -/
theorem bernoulliProb_mono_event {U : Type*} [Fintype U] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset U → Prop} (h : ∀ Y, E₁ Y → E₂ Y) :
    bernoulliProb p E₁ ≤ bernoulliProb p E₂ := by
  classical
  unfold bernoulliProb
  refine Finset.sum_le_sum fun Y _ => ?_
  by_cases h1 : E₁ Y
  · simp only [h1, h Y h1, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact bernoulliWeight_nonneg hp0 hp1 Y
    · exact le_rfl

/-- Complement probability `Pr[¬ E] = 1 - Pr[E]`. -/
theorem bernoulliProb_compl {U : Type*} [Fintype U] (p : ℝ)
    (E : Finset U → Prop) :
    bernoulliProb p (fun Y => ¬ E Y) = 1 - bernoulliProb p E := by
  classical
  have hsum :
      bernoulliProb p (fun Y => ¬ E Y) + bernoulliProb p E =
      ∑ Y : Finset U, bernoulliWeight p Y := by
    unfold bernoulliProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hE : E Y
    · simp only [hE, not_true_eq_false, ↓reduceIte, zero_add]
    · simp only [hE, not_false_eq_true, ↓reduceIte, add_zero]
  rw [sum_bernoulliWeight] at hsum
  linarith

/-- Binary union bound under `Ber(p)^U`. -/
theorem bernoulliProb_or_le {U : Type*} [Fintype U] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : Finset U → Prop) :
    bernoulliProb p (fun Y => E₁ Y ∨ E₂ Y) ≤ bernoulliProb p E₁ + bernoulliProb p E₂ := by
  classical
  unfold bernoulliProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hw := bernoulliWeight_nonneg hp0 hp1 Y
  by_cases h1 : E₁ Y <;> by_cases h2 : E₂ Y
  · simp only [h1, h2, or_self, ↓reduceIte]; linarith
  · simp only [h1, h2, or_false, ↓reduceIte, add_zero, le_refl]
  · simp only [h1, h2, or_true, ↓reduceIte, zero_add, le_refl]
  · simp only [h1, h2, or_self, ↓reduceIte, add_zero, le_refl]

/-- Finite union bound over a `Finset α` under `Ber(p)^U`. -/
theorem bernoulliProb_exists_finset_le {U α : Type*} [Fintype U] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset α) (E : α → Finset U → Prop) :
    bernoulliProb p (fun Y => ∃ a ∈ s, E a Y) ≤ ∑ a ∈ s, bernoulliProb p (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, bernoulliProb_false,
      Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    have heq : (fun Y => ∃ b ∈ insert a s, E b Y) = (fun Y => E a Y ∨ ∃ b ∈ s, E b Y) := by
      funext Y
      apply propext
      constructor
      · rintro ⟨b, hb, h⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl h
        · exact Or.inr ⟨b, hb', h⟩
      · rintro (h | ⟨b, hb, h⟩)
        · exact ⟨a, Finset.mem_insert_self _ _, h⟩
        · exact ⟨b, Finset.mem_insert_of_mem hb, h⟩
    rw [heq, Finset.sum_insert ha]
    exact (bernoulliProb_or_le hp0 hp1 _ _).trans (add_le_add le_rfl ih)

/-- Finite union bound over a `Fintype α` under `Ber(p)^U`. -/
theorem bernoulliProb_exists_fintype_le {U α : Type*} [Fintype U] [Fintype α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : α → Finset U → Prop) :
    bernoulliProb p (fun Y => ∃ a : α, E a Y) ≤ ∑ a : α, bernoulliProb p (E a) := by
  have h := bernoulliProb_exists_finset_le hp0 hp1 (Finset.univ : Finset α) E
  simpa only [Finset.mem_univ, true_and] using h

end Cslib.Circuits.Monotone.RealWPluck
