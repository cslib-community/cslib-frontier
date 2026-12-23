/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Expectation
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Powerset

/-!
# The Efron–Stein decomposition

A function of independent coordinates is a sum of orthogonal components, one for each set of
coordinates. For a
uniform law on a product, rewrite with `unif_pi` first.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace EfronStein

variable {ι κ : Type*} [DecidableEq ι]

/-- The alternating sum over the subsets of `S`. -/
def altSum (S : Finset ι) (g : Finset ι → ℝ) : ℝ := ∑ T ∈ S.powerset, (-1) ^ (S.card + T.card) * g T

theorem altSum_insert {i : ι} {S : Finset ι} (h : i ∉ S) (g : Finset ι → ℝ) :
    altSum (insert i S) g = altSum S (fun T => g (insert i T)) - altSum S g := by
  rw [altSum, sum_powerset_insert h, altSum, altSum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun T hT => ?_
  rw [card_insert_of_notMem h, card_insert_of_notMem fun hi => h (mem_powerset.1 hT hi)]
  simp only [pow_add, pow_one]
  ring
omit [DecidableEq ι] in
/-- Möbius inversion for subsets. -/
theorem sum_altSum (U : Finset ι) (g : Finset ι → ℝ) : ∑ S ∈ U.powerset, altSum S g = g U := by
  have := (Classical.decEq ι : DecidableEq ι)
  induction U using Finset.induction_on generalizing g with
  | empty => simp [altSum]
  | insert i U h ih =>
    rw [sum_powerset_insert h, ← sum_add_distrib, ← ih fun T => g (insert i T)]
    exact sum_congr rfl fun S hS =>
        by rw [altSum_insert fun hi => h (mem_powerset.1 hS hi), add_sub_cancel]

variable [Fintype ι] {A : ι → Type*} (μ : ∀ i, Law (A i)) (f g : (∀ i, A i) → ℝ)

/-- The mean of `f` given the coordinates in `T`. -/
def condEx (T : Finset ι) (x : ∀ i, A i) : ℝ := (Law.pi μ).ex fun y => f (T.piecewise x y)

/-- The component of `f` that belongs to the set `S` of coordinates. -/
def component (S : Finset ι) (x : ∀ i, A i) : ℝ := altSum S fun T => condEx μ f T x

/-! ## Conditional means -/

@[simp] theorem condEx_univ : condEx μ f univ = f := funext fun x => by simp [condEx]
@[simp] theorem condEx_empty (x : ∀ i, A i) : condEx μ f ∅ x = (Law.pi μ).ex f := by simp [condEx]
theorem condEx_erase (i : ι) (x : ∀ i, A i) :
    condEx μ f (univ.erase i) x = (μ i).ex fun a => f (Function.update x i a) := by
  rw [← Law.ex_pi_apply μ i]
  exact Law.ex_congr _ fun y => congrArg f (funext fun j => by
    by_cases h : j = i <;> [(subst h; simp); simp [h]])
theorem condEx_congr {T : Finset ι} {x y : ∀ i, A i} (h : ∀ i ∈ T,
    x i = y i) : condEx μ f T x = condEx μ f T y :=
  Law.ex_congr _ fun z => congrArg f (funext fun i => by by_cases hi : i ∈ T <;> simp [hi, h])
theorem ex_condEx (T : Finset ι) : (Law.pi μ).ex (condEx μ f T) = (Law.pi μ).ex f :=
  (Law.ex_comm _ _ fun x y =>
      f (T.piecewise x y)).trans (congrArg (·.ex f) (Law.pi_resample μ (· ∈ T)))
theorem condEx_condEx (T U : Finset ι) (x : ∀ i,
    A i) : condEx μ (condEx μ f T) U x = condEx μ f (U ∩ T) x := by
  refine Eq.trans ?_ (ex_condEx μ (fun y => f ((U ∩ T).piecewise x y)) T)
  exact Law.ex_congr _ fun y => Law.ex_congr _ fun z => congrArg f (funext fun i => by
    by_cases hU : i ∈ U <;> by_cases hT : i ∈ T <;> simp [Finset.piecewise, hU, hT])
/-- Against a function of the coordinates in `T`, only the mean given those coordinates matters. -/
theorem ex_condEx_mul {T : Finset ι} (h : ∀ x y, (∀ i ∈ T, x i = y i) → g x = g y) :
    ((Law.pi μ).ex fun x => condEx μ f T x * g x) = (Law.pi μ).ex fun x => f x * g x := by
  rw [← ex_condEx μ (fun x => f x * g x) T]
  refine Law.ex_congr _ fun x => (Law.ex_mul_const _ _ _).symm.trans (Law.ex_congr _ fun y => ?_)
  exact congrArg _ (h _ _ fun i hi => (piecewise_eq_of_mem _ _ _ hi).symm)

/-! ## Components -/

theorem sum_powerset_component (T : Finset ι) (x : ∀ i, A i) : ∑ S ∈ T.powerset,
    component μ f S x = condEx μ f T x :=
  sum_altSum T _
/-- The components add up to the function. -/
theorem sum_component (x : ∀ i, A i) : ∑ S, component μ f S x = f x := by
  rw [← powerset_univ, sum_powerset_component, condEx_univ]
@[simp] theorem component_empty (x : ∀ i, A i) : component μ f ∅ x = (Law.pi μ).ex f :=
    by simp [component, altSum]
theorem component_singleton (i : ι) (x : ∀ i,
    A i) : component μ f {i} x = condEx μ f {i} x - (Law.pi μ).ex f :=
  (altSum_insert (notMem_empty i) _).trans (by simp [altSum])
/-- A component depends only on its own coordinates. -/
theorem component_congr {S : Finset ι} {x y : ∀ i, A i} (h : ∀ i ∈ S, x i = y i) :
    component μ f S x = component μ f S y :=
  sum_congr rfl fun _ hT => congrArg _ (condEx_congr μ f fun i hi => h i (mem_powerset.1 hT hi))
theorem component_condEx (S U : Finset ι) (x : ∀ i, A i) :
    component μ (condEx μ f U) S x = if S ⊆ U then component μ f S x else 0 := by
  simp only [component, condEx_condEx]
  split_ifs with h
  · exact sum_congr rfl fun T hT => by simp only [inter_eq_left.2 ((mem_powerset.1 hT).trans h)]
  · obtain ⟨i, hi, hU⟩ := not_subset.1 h
    rw [← insert_erase hi, altSum_insert (notMem_erase i S)]
    simp only [insert_inter_of_notMem hU, sub_self]
/-- Averaging over any of its coordinates kills a component. -/
theorem condEx_component (S U : Finset ι) (x : ∀ i, A i) :
    condEx μ (component μ f S) U x = if S ⊆ U then component μ f S x else 0 := by
  rw [← component_condEx]
  refine (Law.ex_sum _ _ _).trans (sum_congr rfl fun T _ =>
      (Law.ex_const_mul _ _ _).trans (congrArg _ ?_))
  exact (condEx_condEx μ f T U x).trans (inter_comm T U ▸ condEx_condEx μ f U T x).symm
/-- Components of different sets are orthogonal. -/
theorem ex_component_mul_component {S T : Finset ι} (h : S ≠ T) :
    ((Law.pi μ).ex fun x => component μ f S x * component μ g T x) = 0 := by
  have half (f g : (∀ i, A i) → ℝ) {S T : Finset ι} (h : ¬S ⊆ T) :
      ((Law.pi μ).ex fun x => component μ f S x * component μ g T x) = 0 := by
    rw [← ex_condEx_mul μ _ _ fun _ _ => component_congr μ g]
    simp [condEx_component, h]
  by_cases sub : S ⊆ T
  · simpa only [mul_comm] using half g f fun sub' => h (Subset.antisymm sub sub')
  · exact half f g sub
theorem ex_component_mul (S : Finset ι) :
    ((Law.pi μ).ex fun x =>
        component μ f S x * g x) = (Law.pi μ).ex fun x =>
        component μ f S x * component μ g S x := by
  conv_lhs => simp only [← sum_component μ g, mul_sum, Law.ex_sum]
  exact Fintype.sum_eq_single S fun T h => ex_component_mul_component μ f g h.symm
theorem plancherel :
    ∑ S, ((Law.pi μ).ex fun x =>
        component μ f S x * component μ g S x) = (Law.pi μ).ex fun x => f x * g x := by
  simp only [← ex_component_mul μ f g, ← Law.ex_sum, ← sum_mul, sum_component]

/-- The squared norm of a component. -/
def weight (S : Finset ι) : ℝ := (Law.pi μ).ex fun x => component μ f S x ^ 2

theorem weight_nonneg (S : Finset ι) : 0 ≤ weight μ f S := Law.ex_nonneg _ _ fun _ => sq_nonneg _
theorem parseval : ∑ S, weight μ f S = (Law.pi μ).ex fun x =>
    f x ^ 2 := by simp only [weight, sq, plancherel]
theorem variance_eq : (Law.pi μ).variance f = ∑ S ∈ univ.erase ∅, weight μ f S := by
  rw [Law.variance_eq, ← parseval, sum_erase_eq_sub (mem_univ ∅)]
  simp [weight]

/-! ## The Efron–Stein inequality -/

/-- The variances explained by single coordinates add up to at most the whole variance. -/
theorem sum_variance_condEx_le : ∑ i,
    (Law.pi μ).variance (condEx μ f {i}) ≤ (Law.pi μ).variance f := by
  have one (i : ι) : (Law.pi μ).variance (condEx μ f {i}) = weight μ f {i} := by
    simp only [Law.variance, weight, component_singleton, ex_condEx]
  rw [sum_congr rfl fun i _ =>
      one i, variance_eq, ← sum_image (g := fun i : ι => ({i} : Finset ι)) (by simp [Set.InjOn])]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 (by
      simp)) fun S _ _ => weight_nonneg μ f S

end EfronStein

end Cslib.CryptoNotes
