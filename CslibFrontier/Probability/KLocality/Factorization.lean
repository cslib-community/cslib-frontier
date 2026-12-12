/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Local products and hidden bit bounds

Suppose the mass of an assignment is proportional to a product of local factors. Matching
the marginal on each factor's scope preserves the forbidden patterns. On the remaining
support, the negative log mass is a sum of local scores plus a constant. Its expectation
is therefore fixed, and Gibbs' inequality proves maximal entropy.

## Main results

* `Cslib.BitString.isKLocal_of_prod` allows zeros in the factors.
* `Cslib.BitString.localizationComplexity_le_of_sum_prod` hides the summed coordinates,
  charging each bit only once even when it occurs in many factors.

This is a sufficient condition. A boundary law may have an exposed support that cannot
be specified by forbidding local patterns [Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {I H V : Type*} [Finite I] [Fintype V] {k : ℕ} {Z : ℝ}

/-- Local factors suffice even if some table entries vanish. The normalized masses must
form a probability law. The proof also permits signs that cancel pointwise. -/
theorem isKLocal_of_prod {p : PMF (I → Bool)} (w : V → (I → Bool) → ℝ)
    (hw : ∀ v, ∃ s : Set I, s.encard ≤ k ∧ DependsOn (w v) s)
    (hp : ∀ x, (p x).toReal = (∏ v, w v x) / Z) : IsKLocal k p := by
  classical
  let := Fintype.ofFinite I
  intro q h
  have hn (x) (hx : x ∈ p.support) : (∏ v, w v x) ≠ 0 ∧ Z ≠ 0 := by
    have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff p x).mp hx) (p.apply_ne_top x)
    rw [hp] at hpos
    constructor
    · intro he
      rw [he, zero_div] at hpos
      exact lt_irrefl _ hpos
    · intro he
      rw [he, div_zero] at hpos
      exact lt_irrefl _ hpos
  have hsub : q.support ⊆ p.support := by
    intro x hx
    have hnz : ∏ v, w v x ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      obtain ⟨s, hs, hd⟩ := hw v
      obtain ⟨y, hy, he⟩ := h.exists_eqOn hs hx
      rw [← hd (x := y) (y := x) (fun i hi => he hi)]
      exact Finset.prod_ne_zero_iff.mp (hn y hy).1 v hv
    obtain ⟨y, hy⟩ := p.support_nonempty
    rw [PMF.mem_support_iff]
    intro hzero
    exact div_ne_zero hnz (hn y hy).2 ((hp x).symm.trans (by rw [hzero, ENNReal.toReal_zero]))
  let score (x : I → Bool) := Real.logb 2 Z - ∑ v, Real.logb 2 (w v x)
  have hs (x) (hx : x ∈ p.support) : surprisal p x = score x := by
    obtain ⟨hprod, hZ⟩ := hn x hx
    rw [surprisal, hp, Real.logb_div hprod hZ,
      Real.logb_prod _ _ (Finset.prod_ne_zero_iff.mp hprod), neg_sub]
  refine (entropy_le_sum_mul_surprisal hsub).trans_eq ?_
  rw [entropy_eq_sum_surprisal, sum_toReal_mul_congr_support q (g := score)
    (fun x hx => hs x (hsub hx)), sum_toReal_mul_congr_support p hs]
  simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
    Finset.mul_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (I → Bool)))
    (t := (Finset.univ : Finset V))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨s, hcard, hd⟩ := hw v
  exact (h.sum_eq hcard (f := fun x => Real.logb 2 (w v x))
    fun _ _ he => congrArg _ (hd he)).symm

/-- A nonnegative sum-product representation of the visible masses gives a localization.
The summation is over all assignments of `H` hidden bits. No unique extension is required. -/
theorem localizationComplexity_le_of_sum_prod [Fintype H] [DecidableEq H]
    {p : PMF (I → Bool)} (w : V → ((I ⊕ H) → Bool) → ℝ)
    (hw : ∀ v, ∃ s : Set (I ⊕ H), s.encard ≤ k ∧ DependsOn (w v) s)
    (hn : ∀ z, 0 ≤ (∏ v, w v z) / Z)
    (hp : ∀ x, (p x).toReal = (∑ a : H → Bool, ∏ v, w v (Sum.elim x a)) / Z) :
    localizationComplexity k p ≤ (Nat.card H : ℕ∞) := by
  classical
  let := Fintype.ofFinite I
  let f (z : (I ⊕ H) → Bool) := ENNReal.ofReal ((∏ v, w v z) / Z)
  have hrow (x : I → Bool) : ∑ a : H → Bool, f (Sum.elim x a) = p x := by
    unfold f
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hn (Sum.elim x a)),
      ← Finset.sum_div, ← hp, ENNReal.ofReal_toReal (p.apply_ne_top x)]
  have hsum : ∑ z, f z = 1 := by
    rw [← (Equiv.sumArrowEquivProdArrow I H Bool).symm.sum_comp, Fintype.sum_prod_type]
    change ∑ x, ∑ a, f (Sum.elim x a) = 1
    simp only [hrow]
    exact (tsum_fintype _).symm.trans p.tsum_coe
  let r := PMF.ofFintype f hsum
  have hm : r.map (fun z => z ∘ Sum.inl) = p := by
    ext x
    rw [PMF.map_apply, tsum_fintype, ← (Equiv.sumArrowEquivProdArrow I H Bool).symm.sum_comp,
      Fintype.sum_prod_type]
    let : DecidableEq (I → Bool) := Classical.typeDecidableEq _
    change (∑ y, ∑ a, if x = y then f (Sum.elim y a) else 0) = p x
    simp [Finset.sum_ite_irrel, hrow]
  have hr : IsKLocal k r := isKLocal_of_prod (Z := Z) w hw fun z =>
    ENNReal.toReal_ofReal (hn z)
  rw [← hm]
  exact hr.localizationComplexity_map_inl_le

end Cslib.BitString
