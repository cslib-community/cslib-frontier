/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Probability.Spread.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Bernoulli Measure Helpers on Finite Subsets

Consolidates the product `Ber(p)^U` distribution lemmas used across the spread lemma,
deterministic weighted-max spread plucking (`WPluck`), and Harnik–Raz circuit lower bounds,
together with an exact equivalence bridge `bernoulliProb_eq_productProb` to
`Cslib.Probability.Spread.productProb`.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.prodWeight`: joint product Bernoulli weight of `k`
  independent random subsets `W : Fin k → Finset U`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.sum_bernoulliWeight`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliWeight_eq_prod`: normalization and coordinate
  product form of `bernoulliWeight`.
* `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_eq_productProb`: exact equivalence with
  `Cslib.Probability.Spread.productProb`.
* `Cslib.Circuits.Monotone.RealWPluck.sum_prodWeight_biUnion`: exact law of the union of `k`
  independent `Ber(q)^U` subsets.
* `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_mono_param`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_mono_event`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_subset`,
  `Cslib.Circuits.Monotone.RealWPluck.bernoulliProb_factor_disjoint`: monotonicity, union bounds,
  cylinder probabilities, and disjoint-support factorization under `Ber(p)^U`.
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-- Binomial powerset identity `∑_{T ⊆ S} a^{|T|} b^{|S \ T|} = (a + b)^{|S|}`. -/
theorem sum_powerset_pow_mul_pow {U : Type*}
    (S : Finset U) (a b : ℝ) :
    ∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card) = (a + b) ^ S.card := by
  classical
  have h := Finset.prod_add (fun _ : U => a) (fun _ : U => b) S
  rw [Finset.prod_const] at h
  rw [h]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hsub : T ⊆ S := Finset.mem_powerset.mp hT
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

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

/-- Total product Bernoulli weight sums to `1`. -/
theorem sum_bernoulliWeight {U : Type*} [Fintype U] (p : ℝ) :
    ∑ Y : Finset U, bernoulliWeight p Y = 1 := by
  classical
  have h := sum_powerset_pow_mul_pow (Finset.univ : Finset U) p (1 - p)
  have hpow : (Finset.univ : Finset U).powerset = Finset.univ := by
    ext Y
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ]
  rw [hpow, Finset.card_univ, add_sub_cancel, one_pow] at h
  exact h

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

/-- Bridge to `Cslib.Probability.Spread.productProb`: `bernoulliProb p E` equals
`Cslib.Probability.Spread.productProb p {Y | E Y}` on every finite universe `U`. -/
theorem bernoulliProb_eq_productProb {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (E : Finset U → Prop) :
    bernoulliProb p E = Cslib.Probability.Spread.productProb p {Y : Finset U | E Y} := by
  classical
  have hprob : bernoulliProb p E =
      bernoulliExpect p (fun Y => ({Y' : Finset U | E Y'}).indicator 1 Y) := by
    unfold bernoulliProb bernoulliExpect
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hE : E Y
    · simp only [hE, ↓reduceIte, Set.indicator_of_mem (show Y ∈ {Y' | E Y'} from hE),
        Pi.one_apply, mul_one]
    · simp only [hE, ↓reduceIte, Set.indicator_of_notMem (show Y ∉ {Y' | E Y'} from hE),
        mul_zero]
  rw [hprob, bernoulliExpect_eq_bernoulliAverage]
  rfl

/-- Expectation over the union of two independent `Ber(q₁)^U` and `Ber(q₂)^U` subsets, transported
from `Cslib.BitString.bernoulliAverage_union`. -/
theorem sum_bernoulliWeight_union {U : Type*} [Fintype U] [DecidableEq U]
    (q₁ q₂ : ℝ) (f : Finset U → ℝ) :
    ∑ W₁ : Finset U, ∑ W₂ : Finset U,
      bernoulliWeight q₁ W₁ * bernoulliWeight q₂ W₂ * f (W₁ ∪ W₂) =
    bernoulliExpect (1 - (1 - q₁) * (1 - q₂)) f := by
  have hrate : q₁ + q₂ - q₁ * q₂ = 1 - (1 - q₁) * (1 - q₂) := by ring
  rw [bernoulliExpect_eq_bernoulliAverage, ← hrate, ← Cslib.BitString.bernoulliAverage_union,
    bernoulliAverage_eq_sum_finset]
  refine Finset.sum_congr rfl fun W₁ _ => ?_
  rw [bernoulliAverage_eq_sum_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W₂ _ => ?_
  have hunion :
      (Finset.univ.filter fun u : U =>
        ((boolFinsetEquiv U).symm W₁ u || (boolFinsetEquiv U).symm W₂ u) = true) = W₁ ∪ W₂ := by
    ext u
    simp only [boolFinsetEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
  rw [hunion, mul_assoc]

/-- `Fin.snoc` equivalence between `(Fin k → α) × α` and `Fin (k + 1) → α`. -/
@[expose] def snocEquiv {α : Type*} (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    ext i
    · simp only [Fin.init, Fin.snoc_castSucc]
    · simp only [Fin.snoc_last]
  right_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
    · intro j
      simp only [Fin.init, Fin.snoc_castSucc]

/-- Joint product Bernoulli weight of `k` independent random subsets `W : Fin k → Finset U`. -/
@[expose] def prodWeight {U : Type*} [Fintype U] (q : ℝ) {k : ℕ}
    (W : Fin k → Finset U) : ℝ :=
  ∏ i : Fin k, bernoulliWeight q (W i)

/-- Joint product Bernoulli weights are nonnegative for `q ∈ [0, 1]`. -/
theorem prodWeight_nonneg {U : Type*} [Fintype U]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} (W : Fin k → Finset U) :
    0 ≤ prodWeight q W :=
  Finset.prod_nonneg fun i _ => bernoulliWeight_nonneg hq0 hq1 (W i)

/-- Splitting `prodWeight` at the last coordinate via `Fin.snoc`. -/
theorem prodWeight_snoc {U : Type*} [Fintype U] (q : ℝ) {k : ℕ}
    (W₀ : Fin k → Finset U) (W_last : Finset U) :
    prodWeight q (Fin.snoc W₀ W_last) = prodWeight q W₀ * bernoulliWeight q W_last := by
  unfold prodWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Splitting a `biUnion` over `Fin (k + 1)` at the last coordinate via `Fin.snoc`. -/
theorem biUnion_snoc {U : Type*} [DecidableEq U] {k : ℕ}
    (W₀ : Fin k → Finset U) (W_last : Finset U) :
    Finset.univ.biUnion (Fin.snoc W₀ W_last) = (Finset.univ.biUnion W₀) ∪ W_last := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro h
      simp only [Fin.snoc_last] at h
      exact Or.inr h
    · intro j h
      simp only [Fin.snoc_castSucc] at h
      exact Or.inl ⟨j, h⟩
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨j.castSucc, by simpa only [Fin.snoc_castSucc] using hj⟩
    · exact ⟨Fin.last k, by simpa only [Fin.snoc_last] using h⟩

/-- Normalization `∑ W, prodWeight q W = 1`. -/
theorem sum_prodWeight {U : Type*} [Fintype U] (q : ℝ) (k : ℕ) :
    ∑ W : Fin k → Finset U, prodWeight q W = 1 := by
  classical
  induction k with
  | zero =>
    simp only [prodWeight, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_nsmul]
  | succ k ih =>
    rw [← Equiv.sum_comp (snocEquiv k)]
    rw [Fintype.sum_prod_type]
    have h : ∀ W₀ : Fin k → Finset U,
        (∑ W_last : Finset U, prodWeight q (snocEquiv k (W₀, W_last))) = prodWeight q W₀ := by
      intro W₀
      simp only [snocEquiv, Equiv.coe_fn_mk, prodWeight_snoc, ← Finset.mul_sum,
        sum_bernoulliWeight, mul_one]
    simp_rw [h]
    exact ih

/-- Law of the union of `k` independent `Ber(q)^U` subsets: `Ber(1 - (1 - q)^k)^U`. -/
theorem sum_prodWeight_biUnion {U : Type*} [Fintype U] [DecidableEq U]
    (q : ℝ) (k : ℕ) (f : Finset U → ℝ) :
    ∑ W : Fin k → Finset U, prodWeight q W * f (Finset.univ.biUnion W) =
    ∑ Y : Finset U, bernoulliWeight (1 - (1 - q) ^ k) Y * f Y := by
  induction k generalizing f with
  | zero =>
    have h0 : (∑ W : Fin 0 → Finset U, prodWeight q W * f (Finset.univ.biUnion W)) = f ∅ := by
      rw [Fintype.sum_unique]
      simp only [prodWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Finset.biUnion_empty]
    rw [h0]
    have hq0 : (1 : ℝ) - (1 - q) ^ 0 = 0 := by ring
    rw [hq0]
    have hterm : ∀ Y : Finset U,
        bernoulliWeight 0 Y * f Y = if Y = ∅ then f ∅ else 0 := by
      intro Y
      unfold bernoulliWeight
      by_cases hY : Y = ∅
      · subst hY
        simp only [Finset.card_empty, pow_zero, sub_zero, one_pow, mul_one, one_mul, ↓reduceIte]
      · have hpos : Y.card ≠ 0 :=
          Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hY)
        simp only [zero_pow hpos, zero_mul, hY, ↓reduceIte]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    rw [← Equiv.sum_comp (snocEquiv k), Fintype.sum_prod_type]
    have h1 : ∀ W₀ : Fin k → Finset U,
        (∑ W_last : Finset U,
          prodWeight q (snocEquiv k (W₀, W_last)) *
            f (Finset.univ.biUnion (snocEquiv k (W₀, W_last)))) =
        prodWeight q W₀ *
          (∑ W_last : Finset U,
            bernoulliWeight q W_last * f ((Finset.univ.biUnion W₀) ∪ W_last)) := by
      intro W₀
      simp only [snocEquiv, Equiv.coe_fn_mk, prodWeight_snoc, biUnion_snoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W_last _ => by ring
    simp_rw [h1]
    rw [ih (fun Y₀ => ∑ W_last : Finset U, bernoulliWeight q W_last * f (Y₀ ∪ W_last))]
    have h2 :
        (∑ Y₀ : Finset U, bernoulliWeight (1 - (1 - q) ^ k) Y₀ *
          ∑ W_last : Finset U, bernoulliWeight q W_last * f (Y₀ ∪ W_last)) =
        ∑ Y₀ : Finset U, ∑ W_last : Finset U,
          bernoulliWeight (1 - (1 - q) ^ k) Y₀ * bernoulliWeight q W_last * f (Y₀ ∪ W_last) := by
      refine Finset.sum_congr rfl fun Y₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W_last _ => by ring
    rw [h2, sum_bernoulliWeight_union]
    have hp : 1 - (1 - (1 - (1 - q) ^ k)) * (1 - q) = 1 - (1 - q) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hp]
    rfl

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

/-- Splitting a sum over `Finset U` into disjoint subsets of `K` and `univ \ K`. -/
theorem bernoulliProb_split {U : Type*} [Fintype U] [DecidableEq U]
    (K : Finset U) (f : Finset U → ℝ) :
    ∑ Y : Finset U, f Y =
      ∑ Y₁ ∈ K.powerset, ∑ Y₂ ∈ ((Finset.univ : Finset U) \ K).powerset, f (Y₁ ∪ Y₂) := by
  let Kc := (Finset.univ : Finset U) \ K
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (q : Finset U × Finset U) _ => q.1 ∪ q.2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1K, h1Kc⟩ := Finset.mem_product.mp hq₁
    obtain ⟨h2K, h2Kc⟩ := Finset.mem_product.mp hq₂
    have h1K' : q₁.1 ⊆ K := Finset.mem_powerset.mp h1K
    have h1Kc' : q₁.2 ⊆ Kc := Finset.mem_powerset.mp h1Kc
    have h2K' : q₂.1 ⊆ K := Finset.mem_powerset.mp h2K
    have h2Kc' : q₂.2 ⊆ Kc := Finset.mem_powerset.mp h2Kc
    have hdisj : Disjoint K Kc := Finset.disjoint_sdiff
    have hfst : q₁.1 = q₂.1 := by
      ext x
      have hx1 : x ∈ q₁.1 ↔ x ∈ (q₁.1 ∪ q₁.2) ∩ K := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx; exact ⟨Or.inl hx, h1K' hx⟩
        · rintro ⟨hx | hx, hxK⟩
          · exact hx
          · exact absurd hxK (Finset.disjoint_right.mp hdisj (h1Kc' hx))
      have hx2 : x ∈ q₂.1 ↔ x ∈ (q₂.1 ∪ q₂.2) ∩ K := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx; exact ⟨Or.inl hx, h2K' hx⟩
        · rintro ⟨hx | hx, hxK⟩
          · exact hx
          · exact absurd hxK (Finset.disjoint_right.mp hdisj (h2Kc' hx))
      rw [hx1, hx2, heq]
    have hsnd : q₁.2 = q₂.2 := by
      ext x
      have hx1 : x ∈ q₁.2 ↔ x ∈ (q₁.1 ∪ q₁.2) ∩ Kc := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx; exact ⟨Or.inr hx, h1Kc' hx⟩
        · rintro ⟨hx | hx, hxKc⟩
          · exact absurd hxKc (Finset.disjoint_left.mp hdisj (h1K' hx))
          · exact hx
      have hx2 : x ∈ q₂.2 ↔ x ∈ (q₂.1 ∪ q₂.2) ∩ Kc := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx; exact ⟨Or.inr hx, h2Kc' hx⟩
        · rintro ⟨hx | hx, hxKc⟩
          · exact absurd hxKc (Finset.disjoint_left.mp hdisj (h2K' hx))
          · exact hx
      rw [hx1, hx2, heq]
    exact Prod.ext hfst hsnd
  · intro Y _
    refine ⟨(Y ∩ K, Y ∩ Kc), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Kc, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hxK : x ∈ K
    · simp only [hxK, and_true, not_true_eq_false, and_false, or_false]
    · simp only [hxK, and_false, not_false_eq_true, and_true, false_or]

/-- Factorization of `bernoulliWeight` across a partition `(K, univ \ K)`. -/
theorem bernoulliWeight_union_split {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ) (K Y₁ Y₂ : Finset U) (h1 : Y₁ ⊆ K) (h2 : Y₂ ⊆ (Finset.univ : Finset U) \ K) :
    bernoulliWeight p (Y₁ ∪ Y₂) =
      (p ^ Y₁.card * (1 - p) ^ (K.card - Y₁.card)) *
        (p ^ Y₂.card * (1 - p) ^ (((Finset.univ : Finset U) \ K).card - Y₂.card)) := by
  let Kc := (Finset.univ : Finset U) \ K
  have hdisjK : Disjoint K Kc := Finset.disjoint_sdiff
  have hdisjY : Disjoint Y₁ Y₂ := Disjoint.mono h1 h2 hdisjK
  have hcardY : (Y₁ ∪ Y₂).card = Y₁.card + Y₂.card := Finset.card_union_of_disjoint hdisjY
  have hcardU : K.card + Kc.card = Fintype.card U := by
    rw [← Finset.card_union_of_disjoint hdisjK]
    have hEq : K ∪ Kc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ K)
    rw [hEq, Finset.card_univ]
  have h1c : Y₁.card ≤ K.card := Finset.card_le_card h1
  have h2c : Y₂.card ≤ Kc.card := Finset.card_le_card h2
  have hsub : Fintype.card U - (Y₁ ∪ Y₂).card = (K.card - Y₁.card) + (Kc.card - Y₂.card) := by
    omega
  unfold bernoulliWeight
  rw [hsub, hcardY, pow_add, pow_add]
  ring

/-- Independence factorization for `K ⊆ Y ∧ ∀ A ∈ H, ¬ A ⊆ Y` when every `A ∈ H` is disjoint from
`K`. -/
theorem bernoulliProb_factor_disjoint {U : Type*} [Fintype U]
    (p : ℝ) (K : Finset U) (H : Finset (Finset U))
    (hdisj : ∀ A ∈ H, Disjoint A K) :
    bernoulliProb p (fun Y => K ⊆ Y ∧ ∀ A ∈ H, ¬ A ⊆ Y) =
      p ^ K.card * bernoulliProb p (fun Y => ∀ A ∈ H, ¬ A ⊆ Y) := by
  classical
  let Kc := (Finset.univ : Finset U) \ K
  have hE_indep : ∀ Y₁ ∈ K.powerset, ∀ Y₂ ∈ Kc.powerset,
      (∀ A ∈ H, ¬ A ⊆ Y₁ ∪ Y₂) ↔ (∀ A ∈ H, ¬ A ⊆ Y₂) := by
    intro Y₁ hY₁ Y₂ _
    have hY₁K : Y₁ ⊆ K := Finset.mem_powerset.mp hY₁
    refine forall₂_congr fun A hA => not_congr ?_
    constructor
    · intro hsub x hx
      rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2
      · exact absurd (hY₁K hx1) (Finset.disjoint_left.mp (hdisj A hA) hx)
      · exact hx2
    · intro hsub
      exact Finset.Subset.trans hsub Finset.subset_union_right
  have hK_iff : ∀ Y₁ ∈ K.powerset, ∀ Y₂ ∈ Kc.powerset,
      K ⊆ Y₁ ∪ Y₂ ↔ Y₁ = K := by
    intro Y₁ hY₁ Y₂ hY₂
    have hY₁K : Y₁ ⊆ K := Finset.mem_powerset.mp hY₁
    have hY₂Kc : Y₂ ⊆ Kc := Finset.mem_powerset.mp hY₂
    constructor
    · intro hsub
      refine Finset.Subset.antisymm hY₁K fun x hxK => ?_
      rcases Finset.mem_union.mp (hsub hxK) with hx1 | hx2
      · exact hx1
      · exact absurd hxK (Finset.disjoint_right.mp Finset.disjoint_sdiff (hY₂Kc hx2))
    · rintro rfl
      exact Finset.subset_union_left
  let S : ℝ := ∑ Y₂ ∈ Kc.powerset,
    if (∀ A ∈ H, ¬ A ⊆ Y₂) then
      p ^ Y₂.card * (1 - p) ^ (Kc.card - Y₂.card)
    else 0
  have hLHS : bernoulliProb p (fun Y => K ⊆ Y ∧ ∀ A ∈ H, ¬ A ⊆ Y) = p ^ K.card * S := by
    unfold bernoulliProb
    rw [bernoulliProb_split K]
    dsimp only
    trans (∑ Y₁ ∈ K.powerset, if Y₁ = K then p ^ K.card * S else 0)
    · refine Finset.sum_congr rfl fun Y₁ hY₁ => ?_
      by_cases hYK : Y₁ = K
      · subst Y₁
        simp only [↓reduceIte, S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y₂ hY₂ => ?_
        have hKsub : K ⊆ K ∪ Y₂ := Finset.subset_union_left
        have hw := bernoulliWeight_union_split p K K Y₂
          (Finset.Subset.refl K) (Finset.mem_powerset.mp hY₂)
        by_cases hE : ∀ A ∈ H, ¬ A ⊆ Y₂
        · have hE12 : ∀ A ∈ H, ¬ A ⊆ K ∪ Y₂ := (hE_indep K hY₁ Y₂ hY₂).mpr hE
          simp only [eq_true (And.intro hKsub hE12), eq_true hE, ↓reduceIte, hw, Nat.sub_self,
            pow_zero, mul_one, Kc]
        · have hE12 : ¬ (∀ A ∈ H, ¬ A ⊆ K ∪ Y₂) := fun h => hE ((hE_indep K hY₁ Y₂ hY₂).mp h)
          simp only [hE12, and_false, hE, ↓reduceIte, mul_zero]
      · simp only [hYK, ↓reduceIte]
        refine Finset.sum_eq_zero fun Y₂ hY₂ => ?_
        have hnotK : ¬ (K ⊆ Y₁ ∪ Y₂) := by rw [hK_iff Y₁ hY₁ Y₂ hY₂]; exact hYK
        simp only [hnotK, false_and, ↓reduceIte]
    · rw [Finset.sum_ite_eq' K.powerset K]
      simp only [Finset.mem_powerset, Finset.Subset.refl, ↓reduceIte]
  have hRHS : bernoulliProb p (fun Y => ∀ A ∈ H, ¬ A ⊆ Y) = S := by
    unfold bernoulliProb
    rw [bernoulliProb_split K]
    dsimp only
    trans ((∑ Y₁ ∈ K.powerset, p ^ Y₁.card * (1 - p) ^ (K.card - Y₁.card)) * S)
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun Y₁ hY₁ => ?_
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y₂ hY₂ => ?_
      have hw := bernoulliWeight_union_split p K Y₁ Y₂
        (Finset.mem_powerset.mp hY₁) (Finset.mem_powerset.mp hY₂)
      by_cases hE : ∀ A ∈ H, ¬ A ⊆ Y₂
      · have hE12 : ∀ A ∈ H, ¬ A ⊆ Y₁ ∪ Y₂ := (hE_indep Y₁ hY₁ Y₂ hY₂).mpr hE
        simp only [eq_true hE12, eq_true hE, ↓reduceIte, hw, Kc]
      · have hE12 : ¬ (∀ A ∈ H, ¬ A ⊆ Y₁ ∪ Y₂) := fun h => hE ((hE_indep Y₁ hY₁ Y₂ hY₂).mp h)
        simp only [hE12, hE, ↓reduceIte, mul_zero]
    · rw [sum_powerset_pow_mul_pow K p (1 - p), add_sub_cancel, one_pow, one_mul]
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
