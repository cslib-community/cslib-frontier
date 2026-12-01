/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice Density Monotonicity for Downward-Closed Set Families

Proves local LYM slice-density monotonicity for downward-closed finite set families restricted to
an arbitrary finite ground set `U`: for any lower set `𝒜` of finite subsets and `k₁ ≤ k₂ ≤ |U|`,
the density `|𝒜_k| / (|U| choose k)` of `k`-element subsets of `U` in `𝒜` is antitone in `k`.
The one-step counting bound `downward_closed_slice_step` specializes Mathlib's downward local LYM
inequality (`Finset.local_lubell_yamamoto_meshalkin_inequality_mul`) to subsets of `U`. As a
consequence, the total size of `𝒜 ∩ 2^U` is bounded above by the lower binomial tail up to `r` plus
`2^|U|` times the `r`-slice density (`downward_closed_card_le_sum_choose_add_slice_density`).

## Main results

* `Cslib.Combinatorics.SetFamily.downward_closed_slice_step`: local LYM bound
  `|𝒜_k| * k ≤ (|U| - k + 1) * |𝒜_{k-1}|` for any downward-closed family `𝒜` and any `k : ℕ`.
* `Cslib.Combinatorics.SetFamily.downward_closed_slice_density_anti`: antitone slice densities
  `|𝒜_{k₂}| / (|U| choose k₂) ≤ |𝒜_{k₁}| / (|U| choose k₁)` for `k₁ ≤ k₂ ≤ |U|`.
* `Cslib.Combinatorics.SetFamily.downward_closed_card_le_sum_choose_add_slice_density`: total-size
  bound `|𝒜 ∩ 2^U| ≤ ∑_{i < r} C(|U|, i) + (|𝒜_r| / C(|U|, r)) * 2^|U|` for any `r ≤ |U|`.
-/

public section

namespace Cslib.Combinatorics.SetFamily

open Finset
open scoped FinsetFamily

section SliceDensity

/-- One-step local LYM bound for a downward-closed family `𝒜` restricted to subsets of `U`: for
every `k : ℕ`, `|𝒜_k| * k ≤ (|U| - k + 1) * |𝒜_{k - 1}|`. -/
theorem downward_closed_slice_step {α : Type*} [DecidableEq α] {U : Finset α}
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α))) (k : ℕ) :
    #(U.powersetCard k |>.filter (· ∈ 𝒜)) * k ≤
      (#U - k + 1) * #(U.powersetCard (k - 1) |>.filter (· ∈ 𝒜)) := by
  classical
  let emb : ↥U ↪ α := Function.Embedding.subtype (· ∈ U)
  let B : ℕ → Finset (Finset ↥U) := fun j =>
    (Finset.univ.powersetCard j).filter fun s => s.map emb ∈ 𝒜
  have hcard : ∀ j, #(B j) = #((U.powersetCard j).filter (· ∈ 𝒜)) := fun j => by
    refine Finset.card_bij (fun s _ => s.map emb) (fun s hs => ?_)
      (fun _ _ _ _ h => Finset.map_injective emb h) (fun S hS => ?_)
    · obtain ⟨hsP, hsA⟩ := mem_filter.mp hs
      refine mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨?_, by rw [card_map, (mem_powersetCard.mp hsP).2]⟩, hsA⟩
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.property
    · obtain ⟨hSP, hSA⟩ := mem_filter.mp hS
      obtain ⟨hSU, hScard⟩ := mem_powersetCard.mp hSP
      have hmap : (S.subtype (· ∈ U)).map emb = S := by
        ext x
        simp only [mem_map, mem_subtype, emb, Function.Embedding.subtype_apply, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hSU hx, hx⟩⟩
      refine ⟨S.subtype (· ∈ U),
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, hmap⟩
      · rw [← card_map emb, hmap, hScard]
      · rwa [hmap]
  have hsized : (B k : Set (Finset ↥U)).Sized k := fun s hs =>
    (mem_powersetCard.mp (mem_filter.mp hs).1).2
  have hsh : ∂ (B k) ⊆ B (k - 1) := by
    intro t ht
    obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.mp ht
    obtain ⟨hsP, hsA⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_erase_of_mem ha, (mem_powersetCard.mp hsP).2]
    · exact hdown (map_subset_map.mpr (erase_subset a s)) hsA
  have hlym := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hsized
  rw [Fintype.card_coe, hcard k] at hlym
  calc #((U.powersetCard k).filter (· ∈ 𝒜)) * k
      ≤ #(∂ (B k)) * (#U - k + 1) := hlym
    _ ≤ #(B (k - 1)) * (#U - k + 1) := Nat.mul_le_mul_right _ (card_le_card hsh)
    _ = (#U - k + 1) * #((U.powersetCard (k - 1)).filter (· ∈ 𝒜)) := by
      rw [hcard (k - 1), mul_comm]

/-- Slice-density monotonicity for downward-closed set families: for any lower set `𝒜` and
`k₁ ≤ k₂ ≤ |U|`, `|𝒜_{k₂}| / (|U| choose k₂) ≤ |𝒜_{k₁}| / (|U| choose k₁)`. -/
theorem downward_closed_slice_density_anti {α : Type*} [DecidableEq α] {U : Finset α}
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hkU : k₂ ≤ #U) :
    (#((U.powersetCard k₂).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k₂ : ℝ) ≤
      (#((U.powersetCard k₁).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k₁ : ℝ) := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk_le ih =>
    have hstep : (#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        ((#U - (k + 1) + 1 : ℕ) : ℝ) * (#((U.powersetCard k).filter (· ∈ 𝒜)) : ℝ) := by
      exact_mod_cast downward_closed_slice_step hdown (k + 1)
    have hchoose_id : ((#U).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((#U - (k + 1) + 1 : ℕ) : ℝ) * ((#U).choose k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq #U k
      have hsub : #U - (k + 1) + 1 = #U - k := by omega
      rw [hsub]
      exact_mod_cast (by linarith : (#U).choose (k + 1) * (k + 1) = (#U - k) * (#U).choose k)
    have hc1 : (0 : ℝ) < ((#U).choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hkU
    have hc0 : (0 : ℝ) < ((#U).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiv_step : (#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose (k + 1) : ℝ) ≤
        (#((U.powersetCard k).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k : ℝ) := by
      rw [div_le_div_iff₀ hc1 hc0]
      nlinarith [mul_le_mul_of_nonneg_right hstep hc0.le]
    exact hdiv_step.trans (ih (by omega))

/-- Upper bound on the size of a downward-closed family `𝒜` restricted to `2^U` in terms of its
`r`-slice density and the lower binomial tail: for every `r ≤ |U|`,
`|𝒜 ∩ 2^U| ≤ ∑_{i < r} C(|U|, i) + (|𝒜_r| / C(|U|, r)) * 2^|U|`. -/
theorem downward_closed_card_le_sum_choose_add_slice_density {α : Type*} [DecidableEq α]
    {U : Finset α} {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {r : ℕ} (hrU : r ≤ #U) :
    (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) ≤
      (∑ i ∈ range r, ((#U).choose i : ℝ)) +
        ((#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose r : ℝ)) * (2 : ℝ) ^ #U := by
  classical
  set τ : ℝ := (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose r : ℝ)
  have hpart : #(U.powerset.filter (· ∈ 𝒜)) =
      ∑ i ∈ range (#U + 1), #((U.powersetCard i).filter (· ∈ 𝒜)) := by
    calc #(U.powerset.filter (· ∈ 𝒜))
        = ∑ i ∈ range (#U + 1), #{S ∈ U.powerset.filter (· ∈ 𝒜) | #S = i} :=
          card_eq_sum_card_fiberwise fun S hS =>
            mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le
              (card_le_card (mem_powerset.1 (mem_filter.1 (mem_coe.1 hS)).1))))
      _ = _ := sum_congr rfl fun i _ => by
          congr 1; ext S; simp only [mem_filter, mem_powerset, mem_powersetCard]; tauto
  have hsplit : ∑ i ∈ range (#U + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) =
      (∑ i ∈ range r, (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) +
      (∑ i ∈ Ico r (#U + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) :=
    (Finset.sum_range_add_sum_Ico
      (f := fun i => (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) (by omega)).symm
  have hlow : ∑ i ∈ range r, (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤
      ∑ i ∈ range r, ((#U).choose i : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact_mod_cast (card_filter_le _ _).trans_eq (card_powersetCard i U)
  have hhigh : ∑ i ∈ Ico r (#U + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤
      τ * (2 : ℝ) ^ #U := by
    have hterm : ∀ i ∈ Ico r (#U + 1),
        (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤ τ * ((#U).choose i : ℝ) := fun i hi => by
      have hiU : i ≤ #U := by have := (mem_Ico.mp hi).2; omega
      have hpos : (0 : ℝ) < ((#U).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hiU
      exact (div_le_iff₀ hpos).mp (downward_closed_slice_density_anti hdown (mem_Ico.mp hi).1 hiU)
    calc ∑ i ∈ Ico r (#U + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)
        ≤ ∑ i ∈ Ico r (#U + 1), τ * ((#U).choose i : ℝ) := Finset.sum_le_sum hterm
      _ = τ * ∑ i ∈ Ico r (#U + 1), ((#U).choose i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ τ * ∑ i ∈ range (#U + 1), ((#U).choose i : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
              fun _ _ _ => Nat.cast_nonneg _)
            (by positivity)
      _ = τ * (2 : ℝ) ^ #U := by congr 1; exact_mod_cast Nat.sum_range_choose #U
  have hpart_r : (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) =
      ∑ i ∈ range (#U + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) := by exact_mod_cast hpart
  rw [hpart_r, hsplit]
  exact add_le_add hlow hhigh

end SliceDensity

end Cslib.Combinatorics.SetFamily
