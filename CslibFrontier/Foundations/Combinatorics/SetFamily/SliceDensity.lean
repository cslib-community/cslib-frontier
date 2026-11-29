/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.UpperLower.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Density Monotonicity for Downward-Closed Set Families

Proves bipartite double counting and slice-density monotonicity for downward-closed finite set
families: for any lower set `𝒜` of finite subsets of a finite ground set `U` and `k₁ ≤ k₂ ≤ |U|`,
the density `|𝒜_{k}| / (|U| choose k)` of `k`-element sets in `𝒜` is antitone in `k`. As a
consequence, any downward-closed family with high density inside a `10r`-element subset `U`
contains a large fraction of the `r`-element subsets of `U`.

## Main results

* `Cslib.Combinatorics.SetFamily.downward_closed_slice_step`: bipartite double-counting bound
  `|𝒜_k| * k ≤ (|U| - k + 1) * |𝒜_{k-1}|` for a downward-closed family.
* `Cslib.Combinatorics.SetFamily.downward_closed_slice_density_anti`: antitone slice densities
  `|𝒜_{k₂}| / (|U| choose k₂) ≤ |𝒜_{k₁}| / (|U| choose k₁)` for `k₁ ≤ k₂ ≤ |U|`.
* `Cslib.Combinatorics.SetFamily.good_subset_slice_density_ge`: lower bound on the `r`-slice
  density of
  a dense downward-closed family restricted to a `10r`-element set.
-/

public section

namespace Cslib.Combinatorics.SetFamily

open Finset

section SliceDensity

/-- One-step bipartite double counting for a downward-closed family `𝒜 ⊆ 2^U`: for
`1 ≤ k ≤ |U|`, `|𝒜_k| * k ≤ (|U| - k + 1) * |𝒜_{k-1}|`. -/
theorem downward_closed_slice_step {α : Type*} [DecidableEq α] {U : Finset α}
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkU : k ≤ #U) :
    #(U.powersetCard k |>.filter (· ∈ 𝒜)) * k ≤
      (#U - k + 1) * #(U.powersetCard (k - 1) |>.filter (· ∈ 𝒜)) := by
  classical
  set A_k := (U.powersetCard k).filter (· ∈ 𝒜)
  set A_prev := (U.powersetCard (k - 1)).filter (· ∈ 𝒜)
  let E : Finset (Finset α × Finset α) := (A_k ×ˢ A_prev).filter fun p => p.2 ⊆ p.1
  have hlhs : #E = #A_k * k := by
    have hE_eq : #E = ∑ u ∈ A_k, #(A_prev.filter (· ⊆ u)) := by
      simp only [E, Finset.card_filter, Finset.sum_product]
    rw [hE_eq]
    have hdeg : ∀ u ∈ A_k, #(A_prev.filter (· ⊆ u)) = k := by
      intro u hu
      have huP := mem_powersetCard.mp (mem_filter.mp hu).1
      have huA : u ∈ 𝒜 := (mem_filter.mp hu).2
      have hbij : #(A_prev.filter (· ⊆ u)) = #u := by
        symm
        refine Finset.card_bij (fun a _ => u.erase a) ?_ ?_ ?_
        · intro a ha
          rw [mem_filter]
          refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset a u).trans huP.1, ?_⟩,
            hdown (erase_subset a u) huA⟩, erase_subset a u⟩
          rw [card_erase_of_mem ha, huP.2]
        · intro a₁ ha₁ a₂ ha₂ heq
          by_contra hne
          have hmem : a₁ ∈ u.erase a₂ := mem_erase.mpr ⟨hne, ha₁⟩
          rw [← heq] at hmem
          exact (mem_erase.mp hmem).1 rfl
        · intro v hv
          have hvP := mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hv).1).1
          have hvu : v ⊆ u := (mem_filter.mp hv).2
          have hs : #(u \ v) = 1 := by rw [card_sdiff_of_subset hvu, huP.2, hvP.2]; omega
          obtain ⟨a, ha⟩ := card_eq_one.mp hs
          have hau : a ∈ u := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
          refine ⟨a, hau, ?_⟩
          ext x
          by_cases hxa : x = a
          · subst hxa
            have hnotv : x ∉ v := (mem_sdiff.mp (ha ▸ mem_singleton_self x)).2
            simp [hnotv]
          · simp only [mem_erase, hxa, ne_eq, not_false_eq_true, true_and]
            constructor
            · intro hxu
              by_contra hxv
              have : x ∈ u \ v := mem_sdiff.mpr ⟨hxu, hxv⟩
              rw [ha, mem_singleton] at this
              exact hxa this
            · exact fun hxv => hvu hxv
      rw [hbij, huP.2]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hrhs : #E ≤ (#U - k + 1) * #A_prev := by
    have hE_eq : #E = ∑ v ∈ A_prev, #(A_k.filter (v ⊆ ·)) := by
      simp only [E, Finset.card_filter, Finset.sum_product_right]
    rw [hE_eq]
    have hdeg : ∀ v ∈ A_prev, #(A_k.filter (v ⊆ ·)) ≤ #U - k + 1 := by
      intro v hv
      have hvP := mem_powersetCard.mp (mem_filter.mp hv).1
      have hcard_sdiff : #(U \ v) = #U - k + 1 := by
        rw [card_sdiff_of_subset hvP.1, hvP.2]; omega
      have hcard_sing : #((U \ v).image (fun a => ({a} : Finset α))) = #U - k + 1 := by
        rw [card_image_of_injective _ singleton_injective, hcard_sdiff]
      rw [← hcard_sing]
      refine Finset.card_le_card_of_injOn (fun u => u \ v) ?_ ?_
      · intro u hu
        simp only [mem_coe, mem_filter] at hu
        have huP := mem_powersetCard.mp (mem_filter.mp hu.1).1
        have h1 : #(u \ v) = 1 := by rw [card_sdiff_of_subset hu.2, huP.2, hvP.2]; omega
        obtain ⟨a, ha⟩ := card_eq_one.mp h1
        have haU : a ∈ U \ v := by
          have ham := mem_sdiff.mp (ha ▸ mem_singleton_self a)
          exact mem_sdiff.mpr ⟨huP.1 ham.1, ham.2⟩
        exact mem_coe.mpr (mem_image.mpr ⟨a, haU, ha.symm⟩)
      · intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        simp only [mem_coe, mem_filter] at hu₁ hu₂
        rw [← sdiff_union_of_subset hu₁.2, ← sdiff_union_of_subset hu₂.2, heq]
    calc ∑ v ∈ A_prev, #(A_k.filter (v ⊆ ·))
        ≤ ∑ _v ∈ A_prev, (#U - k + 1) := Finset.sum_le_sum hdeg
      _ = (#U - k + 1) * #A_prev := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Slice-density monotonicity for downward-closed set families: for any lower set `𝒜 ⊆ 2^U` and
`k₁ ≤ k₂ ≤ |U|`, `|𝒜_{k₂}| / (|U| choose k₂) ≤ |𝒜_{k₁}| / (|U| choose k₁)`. -/
theorem downward_closed_slice_density_anti {α : Type*} [DecidableEq α] {U : Finset α}
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hkU : k₂ ≤ #U) :
    (#((U.powersetCard k₂).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k₂ : ℝ) ≤
      (#((U.powersetCard k₁).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k₁ : ℝ) := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk_le ih =>
    have hstep := downward_closed_slice_step hdown (k := k + 1) (by omega) hkU
    have hstep_r : (#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        ((#U - (k + 1) + 1 : ℕ) : ℝ) * (#((U.powersetCard k).filter (· ∈ 𝒜)) : ℝ) := by
      simpa using (show ((#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) * (k + 1) : ℕ) : ℝ) ≤
        (((#U - (k + 1) + 1) * #((U.powersetCard k).filter (· ∈ 𝒜)) : ℕ) : ℝ) from
          by exact_mod_cast hstep)
    have hchoose_id : ((#U).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((#U - (k + 1) + 1 : ℕ) : ℝ) * ((#U).choose k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq #U k
      have hsub : #U - (k + 1) + 1 = #U - k := by omega
      rw [hsub]
      exact_mod_cast (by linarith : (#U).choose (k + 1) * (k + 1) = (#U - k) * (#U).choose k)
    have hc1 : (0 : ℝ) < ((#U).choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hkU
    have hc0 : (0 : ℝ) < ((#U).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsub_pos : (0 : ℝ) < ((#U - (k + 1) + 1 : ℕ) : ℝ) := by
      have : 0 < #U - (k + 1) + 1 := by omega
      exact_mod_cast this
    have hdiv_step : (#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose (k + 1) : ℝ) ≤
        (#((U.powersetCard k).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k : ℝ) := by
      rw [div_le_div_iff₀ hc1 hc0]
      have hmul := mul_le_mul_of_nonneg_right hstep_r hc0.le
      nlinarith
    exact hdiv_step.trans (ih (by omega))

private theorem sum_choose_ten_mul_le (r : ℕ) :
    ∑ i ∈ range r, (10 * r).choose i ≤ 2 ^ (5 * r) := by
  have h1 := Finset.card_filter_card_le_mul_pow_le (univ : Finset (Fin (10 * r))) r 9 (by omega)
  simp only [card_univ, Fintype.card_fin] at h1
  rw [Finset.card_filter_powerset_card_le_eq_sum_choose, card_univ, Fintype.card_fin] at h1
  have h2 : ∑ i ∈ range r, (10 * r).choose i ≤ ∑ i ∈ range (r + 1), (10 * r).choose i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ r))
  have hpow : (10 ^ 10 : ℕ) ^ r ≤ (32 * 9 ^ 9) ^ r := Nat.pow_le_pow_left (by norm_num) r
  have h9pos : 0 < (9 ^ 9) ^ r := by positivity
  have hlhs : (∑ i ∈ range r, (10 * r).choose i) * (9 ^ 9) ^ r ≤
      (2 ^ (5 * r)) * (9 ^ 9) ^ r := by
    calc (∑ i ∈ range r, (10 * r).choose i) * (9 ^ 9) ^ r
        ≤ (∑ i ∈ range (r + 1), (10 * r).choose i) * 9 ^ (10 * r - r) := by
          have hsub : 10 * r - r = 9 * r := by omega
          rw [hsub, pow_mul]
          exact Nat.mul_le_mul_right _ h2
      _ ≤ (9 + 1) ^ (10 * r) := h1
      _ = (10 ^ 10) ^ r := by rw [show 9 + 1 = 10 by rfl, pow_mul]
      _ ≤ (32 * 9 ^ 9) ^ r := hpow
      _ = (2 ^ (5 * r)) * (9 ^ 9) ^ r := by
          rw [mul_pow, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
  exact Nat.le_of_mul_le_mul_right hlhs h9pos

private theorem two_rpow_neg_ge_one_sub {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ (2 : ℝ) ^ (-u) := by
  have h1 : 1 - u * Real.log 2 ≤ Real.exp (-(u * Real.log 2)) := by
    have := Real.add_one_le_exp (-(u * Real.log 2))
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have := Real.log_le_log (by norm_num) h2e
    simpa [Real.log_exp] using this
  have hexp : Real.exp (-(u * Real.log 2)) = (2 : ℝ) ^ (-u) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [← hexp]
  nlinarith

/-- Quantitative `r`-slice density bound on a `10r`-element ground set: if `𝒜` is downward-closed
and `U` of size `10 * r` (`r ≥ 1`) satisfies `|𝒜 ∩ 2^U| ≥ 2^(10r - u)` (`u ≥ 0`), then the
fraction of `r`-subsets of `U` belonging to `𝒜` is at least `1 - u - 2^(-5r)`. -/
theorem good_subset_slice_density_ge {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {U : Finset α} (hU : #U = 10 * r) {u : ℝ} (hu : 0 ≤ u)
    (hgood : (2 : ℝ) ^ ((10 * r : ℝ) - u) ≤ (#(U.powerset.filter (· ∈ 𝒜)) : ℝ)) :
    1 - u - (2 : ℝ) ^ (-(5 * (r : ℝ))) ≤
      (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) := by
  classical
  set τ : ℝ := (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ)
  have hpart : #(U.powerset.filter (· ∈ 𝒜)) =
      ∑ i ∈ range (10 * r + 1), #((U.powersetCard i).filter (· ∈ 𝒜)) := by
    have hdisj : (range (10 * r + 1) : Set ℕ).PairwiseDisjoint
        (fun i => (U.powersetCard i).filter (· ∈ 𝒜)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hSi hSj
      have hi := (mem_powersetCard.mp (mem_filter.mp hSi).1).2
      have hj := (mem_powersetCard.mp (mem_filter.mp hSj).1).2
      exact hij (hi.symm.trans hj)
    rw [← card_biUnion hdisj]
    congr 1
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hSU, hSA⟩
      refine ⟨#S, ?_, ⟨hSU, rfl⟩, hSA⟩
      have := card_le_card hSU
      omega
    · rintro ⟨i, _, ⟨hSU, _⟩, hSA⟩
      exact ⟨hSU, hSA⟩
  have hsplit : ∑ i ∈ range (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) =
      (∑ i ∈ range r, (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) +
      (∑ i ∈ Ico r (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) := by
    have := Finset.sum_range_add_sum_Ico (f := fun i => (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ))
      (show r ≤ 10 * r + 1 by omega)
    exact this.symm
  have hlow : ∑ i ∈ range r, (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤ (2 : ℝ) ^ (5 * r) := by
    have h1 : ∑ i ∈ range r, #((U.powersetCard i).filter (· ∈ 𝒜)) ≤
        ∑ i ∈ range r, (10 * r).choose i := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc #((U.powersetCard i).filter (· ∈ 𝒜))
          ≤ #(U.powersetCard i) := card_filter_le _ _
        _ = (10 * r).choose i := by rw [card_powersetCard, hU]
    exact_mod_cast h1.trans (sum_choose_ten_mul_le r)
  have hhigh : ∑ i ∈ Ico r (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤
      τ * (2 : ℝ) ^ (10 * r) := by
    have hterm : ∀ i ∈ Ico r (10 * r + 1),
        (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤ τ * ((10 * r).choose i : ℝ) := by
      intro i hi
      have hri : r ≤ i := (mem_Ico.mp hi).1
      have hiU : i ≤ #U := by rw [hU]; have := (mem_Ico.mp hi).2; omega
      have hanti := downward_closed_slice_density_anti hdown hri hiU
      rw [hU] at hanti
      have hpos : (0 : ℝ) < ((10 * r).choose i : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : i ≤ 10 * r)
      exact (div_le_iff₀ hpos).mp hanti
    calc ∑ i ∈ Ico r (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)
        ≤ ∑ i ∈ Ico r (10 * r + 1), τ * ((10 * r).choose i : ℝ) := Finset.sum_le_sum hterm
      _ = τ * ∑ i ∈ Ico r (10 * r + 1), ((10 * r).choose i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ τ * ∑ i ∈ range (10 * r + 1), ((10 * r).choose i : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro i hi
          exact mem_range.mpr (mem_Ico.mp hi).2
      _ = τ * (2 : ℝ) ^ (10 * r) := by
          congr 1
          exact_mod_cast Nat.sum_range_choose (10 * r)
  have hAU_le : (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) ≤
      (2 : ℝ) ^ (5 * r) + τ * (2 : ℝ) ^ (10 * r) := by
    have hpart_r : (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) =
        ∑ i ∈ range (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) := by
      exact_mod_cast hpart
    rw [hpart_r, hsplit]
    linarith
  have h2_10r_pos : (0 : ℝ) < (2 : ℝ) ^ (10 * r) := by positivity
  have hdiv : (2 : ℝ) ^ (-u) - (2 : ℝ) ^ (-(5 * (r : ℝ))) ≤ τ := by
    have hcomb := hgood.trans hAU_le
    have hpow1 : (2 : ℝ) ^ ((10 * r : ℝ) - u) =
        (2 : ℝ) ^ (10 * r) * (2 : ℝ) ^ (-u) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      norm_cast
    have hpow2 : (2 : ℝ) ^ (5 * r) = (2 : ℝ) ^ (10 * r) * (2 : ℝ) ^ (-(5 * (r : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) (10 * r), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast (2 : ℝ) (5 * r)]
      congr 1
      push_cast
      ring
    rw [hpow1, hpow2] at hcomb
    nlinarith
  linarith [two_rpow_neg_ge_one_sub hu]

end SliceDensity

end Cslib.Combinatorics.SetFamily
