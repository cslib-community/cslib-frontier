/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.BipartiteExpanderRankCeiling.Spectral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander-mixing density estimates for bipartite block families

Probabilistic union-covering and spectral density estimates for bi-regular bipartite families:
existence of dense block unions (`exists_union_blocks_dense`), Chebyshev bounds on bad blocks
(`badBlocks_density_le`), and remainder-coordinate density bounds (`rem_density_le`).

## Main results

* `Cslib.PCP.exists_union_blocks_dense`: greedy/random covering by `t` blocks reaches density `α₀`.
* `Cslib.PCP.BipartiteFamily.badBlocks_density_le`: spectral Chebyshev bound on under-covered
  blocks.
* `Cslib.PCP.BipartiteFamily.rem_density_le`: remainder density is `O(λ²) · β`.
-/

public section

namespace Cslib.PCP

open Finset BigOperators

/-! ### Auxiliary exponential concavity and random-union covering -/

private theorem exp_neg_two_mul_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    Real.exp (-(2 * α)) ≤ 1 - α := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show 0 ≤ 1 - 2 * α by linarith) (show 0 ≤ 2 * α by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexpm : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp1
  have hmid : (1 - 2 * α) * 1 + 2 * α * Real.exp (-1) ≤ 1 - α := by
    nlinarith [hexpm, h0]
  linarith [hconv, hmid]

private theorem union_miss_prob_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    {α₀ : ℝ} (t : ℕ)
    (ht : 2 * α₀ * (Fintype.card V : ℝ) ≤ (t : ℝ) * (B.leftDeg : ℝ)) :
    ((Fintype.card U - B.rightDeg : ℕ) : ℝ) ^ t / (Fintype.card U : ℝ) ^ t ≤
      Real.exp (-(2 * α₀)) := by
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdc : (B.rightDeg : ℝ) / Fintype.card U = (B.leftDeg : ℝ) / Fintype.card V := by
    have : (Fintype.card U : ℝ) * B.leftDeg = (Fintype.card V : ℝ) * B.rightDeg := by
      exact_mod_cast B.double_count
    field_simp [hUpos.ne', hVpos.ne']; linarith
  have hbase : ((Fintype.card U - B.rightDeg : ℕ) : ℝ) / (Fintype.card U : ℝ) =
      1 - (B.leftDeg : ℝ) / Fintype.card V := by
    rw [Nat.cast_sub B.rightDeg_le_card, sub_div, div_self hUpos.ne', hdc]
  have hnonneg : 0 ≤ 1 - (B.leftDeg : ℝ) / Fintype.card V := by
    have : (B.leftDeg : ℝ) ≤ Fintype.card V := by exact_mod_cast B.leftDeg_le_card
    rw [sub_nonneg, div_le_one hVpos]; exact this
  rw [← div_pow, hbase]
  have hstep : 1 - (B.leftDeg : ℝ) / Fintype.card V ≤
      Real.exp (-((B.leftDeg : ℝ) / Fintype.card V)) := by
    linarith [Real.add_one_le_exp (-((B.leftDeg : ℝ) / Fintype.card V))]
  calc (1 - (B.leftDeg : ℝ) / Fintype.card V) ^ t
      ≤ (Real.exp (-((B.leftDeg : ℝ) / Fintype.card V))) ^ t :=
        pow_le_pow_left₀ hnonneg hstep t
    _ = Real.exp ((t : ℝ) * (-((B.leftDeg : ℝ) / Fintype.card V))) := by
        rw [mul_comm (t : ℝ), Real.exp_mul, Real.rpow_natCast]
    _ ≤ Real.exp (-(2 * α₀)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hVpos]
        linarith

private theorem card_union_hit_eq {U V : Type*} [Fintype U] [DecidableEq V]
    (B : BipartiteFamily U V) (t : ℕ) (v : V) :
    letI := Classical.decEq U
    (univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card =
      Fintype.card U ^ t - (Fintype.card U - B.rightDeg) ^ t := by
  classical
  let bad := univ.filter fun u : Fin t → U => ∀ i : Fin t, v ∉ B.blocks (u i)
  have hcomp : univ.filter (fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)) = univ \ bad := by
    ext u; simp only [bad, mem_filter, mem_univ, true_and, mem_sdiff, not_forall, not_not]
  have hmiss : (univ.filter fun x : U => v ∉ B.blocks x).card =
      Fintype.card U - B.rightDeg := by
    rw [← B.card_inc v]
    have := Finset.card_filter_add_card_filter_not (fun x : U => v ∈ B.blocks x)
      (s := (univ : Finset U))
    rw [Finset.card_univ] at this; omega
  have hbad_eq : bad = Fintype.piFinset (fun _ : Fin t =>
      univ.filter fun x : U => v ∉ B.blocks x) := by
    ext u; simp only [bad, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  have hbad_card : bad.card = (Fintype.card U - B.rightDeg) ^ t := by
    rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hmiss]
  rw [hcomp, card_sdiff_of_subset (subset_univ bad), card_univ, Fintype.card_fun,
    Fintype.card_fin, hbad_card]

theorem exists_union_blocks_dense {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    {α₀ : ℝ} (hα0 : 0 ≤ α₀) (hα1 : α₀ ≤ 1 / 2) (t : ℕ)
    (ht : 2 * α₀ * (Fintype.card V : ℝ) ≤ (t : ℝ) * (B.leftDeg : ℝ)) :
    ∃ u : Fin t → U,
      α₀ * (Fintype.card V : ℝ) ≤
        (((Finset.univ : Finset (Fin t)).biUnion fun i => B.blocks (u i)).card : ℝ) := by
  classical
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hswap : ∑ u : Fin t → U, ((univ.biUnion fun i => B.blocks (u i)).card : ℝ) =
      ∑ v : V, ((univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card : ℝ) := by
    trans (∑ u : Fin t → U, ∑ v : V,
        if ∃ i : Fin t, v ∈ B.blocks (u i) then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole]
      congr 2; ext v; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
  have hterm : ∀ v : V, (Fintype.card U : ℝ) ^ t * α₀ ≤
      ((univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card : ℝ) := fun v => by
    have hcnt := card_union_hit_eq B t v
    rw [show (univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card =
        Fintype.card U ^ t - (Fintype.card U - B.rightDeg) ^ t by convert hcnt,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) t), Nat.cast_pow, Nat.cast_pow]
    have h1 := (union_miss_prob_le B t ht).trans (exp_neg_two_mul_le hα0 hα1)
    rw [div_le_iff₀ (pow_pos hUpos t)] at h1
    linarith
  have hsum_lb : (Fintype.card U : ℝ) ^ t * (α₀ * Fintype.card V) ≤
      ∑ u : Fin t → U, ((univ.biUnion fun i => B.blocks (u i)).card : ℝ) := by
    rw [hswap]
    calc (Fintype.card U : ℝ) ^ t * (α₀ * Fintype.card V)
        = ∑ _ : V, (Fintype.card U : ℝ) ^ t * α₀ := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => hterm v
  by_contra hall
  push Not at hall
  have hlt : ∑ u : Fin t → U, ((univ.biUnion fun i => B.blocks (u i)).card : ℝ) <
      ∑ _ : Fin t → U, (α₀ * Fintype.card V) :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun u _ => hall u
  rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at hlt
  linarith

/-! ### Main rank ceiling theorem -/

namespace BipartiteFamily

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V] [Nonempty U] [Nonempty V]

/-- Chebyshev bound on the density `β` of bad blocks `{u ∈ U : |S_u ∩ A₀| / Δ ≤ δ_loc}`. -/
theorem badBlocks_density_le (B : BipartiteFamily U V) (A₀ : Finset V)
    {lam δ_loc α₀ : ℝ} (hlam : B.secondSingularValue ≤ lam) (hα₀_pos : 0 < α₀)
    (hδ_le : 2 * δ_loc ≤ α₀) (hA₀ : α₀ * (Fintype.card V : ℝ) ≤ (A₀.card : ℝ)) :
    let bad := univ.filter fun u : U =>
      ((B.blocks u ∩ A₀).card : ℝ) ≤ δ_loc * (B.leftDeg : ℝ)
    (bad.card : ℝ) / (Fintype.card U : ℝ) ≤ 4 * lam ^ 2 / α₀ := by
  intro bad
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hLpos : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
  set αtilde : ℝ := (A₀.card : ℝ) / Fintype.card V
  have hαtilde_ge : α₀ ≤ αtilde := (le_div_iff₀ hVpos).mpr hA₀
  have hαtilde_pos : 0 < αtilde := hα₀_pos.trans_le hαtilde_ge
  let ψ : V → ℝ := fun v => (if v ∈ A₀ then (1 : ℝ) else 0) - αtilde
  have horth : normInner ψ (fun _ => 1) = 0 := normInner_indicator_centered A₀
  have hnorm_ψ : normL2Sq ψ = αtilde * (1 - αtilde) := normL2Sq_indicator_centered A₀
  have hBψ_eq : ∀ u : U, B.avgOp ψ u =
      ((B.blocks u ∩ A₀).card : ℝ) / B.leftDeg - αtilde := fun u => by
    change B.avgOp (fun v => (if v ∈ A₀ then (1 : ℝ) else 0) - αtilde) u = _
    rw [B.avgOp_sub, B.avgOp_const]
    unfold avgOp
    congr 2
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hvar : normL2Sq (B.avgOp ψ) ≤ lam ^ 2 * αtilde := by
    have := B.normL2Sq_avgOp_le_mul hlam ψ horth
    rw [hnorm_ψ] at this
    have hle : αtilde * (1 - αtilde) ≤ αtilde := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg lam))
  have hbad_sum : (bad.card : ℝ) * (αtilde / 2) ^ 2 ≤ ∑ u : U, B.avgOp ψ u ^ 2 := by
    calc (bad.card : ℝ) * (αtilde / 2) ^ 2
        = ∑ _ ∈ bad, (αtilde / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ bad, B.avgOp ψ u ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hmem : ((B.blocks u ∩ A₀).card : ℝ) ≤ δ_loc * B.leftDeg := (mem_filter.mp hu).2
          have hαu : ((B.blocks u ∩ A₀).card : ℝ) / B.leftDeg ≤ δ_loc :=
            (div_le_iff₀ hLpos).mpr hmem
          have hdiff : αtilde / 2 ≤ αtilde - ((B.blocks u ∩ A₀).card : ℝ) / B.leftDeg := by
            linarith
          rw [hBψ_eq u]
          nlinarith
      _ ≤ ∑ u : U, B.avgOp ψ u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun _ _ _ => sq_nonneg _
  have hbeta_sq : ((bad.card : ℝ) / Fintype.card U) * (αtilde ^ 2 / 4) ≤ lam ^ 2 * αtilde := by
    have h := (div_le_div_of_nonneg_right hbad_sum hUpos.le).trans hvar
    linarith [show (bad.card : ℝ) * (αtilde / 2) ^ 2 / Fintype.card U =
      (bad.card : ℝ) / Fintype.card U * (αtilde ^ 2 / 4) by ring]
  have hstep : (bad.card : ℝ) / Fintype.card U ≤ 4 * lam ^ 2 / αtilde := by
    rw [le_div_iff₀ hαtilde_pos]; nlinarith
  exact hstep.trans (div_le_div_of_nonneg_left (by positivity) hα₀_pos hαtilde_ge)

private theorem rem_inner_decomp (B : BipartiteFamily U V) [DecidableEq U]
    (bad : Finset U) (R : Finset V)
    (hcov : ∀ v ∈ R, ∀ u : U, v ∈ B.blocks u → u ∈ bad) :
    let β : ℝ := (bad.card : ℝ) / (Fintype.card U : ℝ)
    let γ : ℝ := (R.card : ℝ) / (Fintype.card V : ℝ)
    γ = β * γ + normInner (fun u => (if u ∈ bad then (1 : ℝ) else 0) - β)
      (B.avgOp fun v => (if v ∈ R then (1 : ℝ) else 0) - γ) := by
  intro β γ
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hRpos : (0 : ℝ) < B.rightDeg := Nat.cast_pos.mpr B.rightDeg_pos
  let indU : U → ℝ := fun u => if u ∈ bad then 1 else 0
  let indV : V → ℝ := fun v => if v ∈ R then 1 else 0
  have hγ_eq : γ = normInner indU (B.avgOp indV) := by
    rw [B.normInner_avgOp_eq_avgAdj]
    unfold normInner avgAdj
    have hterm : ∀ v : V,
        ((∑ u ∈ univ.filter (fun u : U => v ∈ B.blocks u), indU u) / B.rightDeg) * indV v =
          if v ∈ R then 1 else 0 := fun v => by
      by_cases hv : v ∈ R
      · have heq : ∑ u ∈ univ.filter (fun u : U => v ∈ B.blocks u), indU u = B.rightDeg := by
          trans ∑ _ ∈ univ.filter (fun u : U => v ∈ B.blocks u), (1 : ℝ)
          · refine Finset.sum_congr rfl fun u hu => by
              have hub : u ∈ bad := hcov v hv u (mem_filter.mp hu).2
              simp only [indU, hub, ↓reduceIte]
          · rw [Finset.sum_const, B.card_inc v, nsmul_eq_mul, mul_one]
        simp only [indV, hv, ↓reduceIte, heq, div_self hRpos.ne', mul_one]
      · simp only [indV, hv, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  let φp : U → ℝ := fun u => indU u - β
  let ψp : V → ℝ := fun v => indV v - γ
  have hφ_orth : normInner φp (fun _ => 1) = 0 := normInner_indicator_centered bad
  have hψ_orth : normInner ψp (fun _ => 1) = 0 := normInner_indicator_centered R
  have hU : indU = fun u => β + φp u := funext fun u => by simp only [φp]; ring
  have hV : B.avgOp indV = fun u => γ + B.avgOp ψp u := funext fun u => by
    change B.avgOp (fun v => indV v) u = γ + B.avgOp (fun v => indV v - γ) u
    rw [B.avgOp_sub, B.avgOp_const]; ring
  have hcalc : normInner indU (B.avgOp indV) = β * γ + normInner φp (B.avgOp ψp) := by
    rw [hU, hV, normInner_add_left, normInner_add_right, normInner_add_right]
    have h1 : normInner (fun _ : U => β) (fun _ => γ) = β * γ := by
      unfold normInner; rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _
        hUpos.ne']
    have h2 : normInner (fun _ : U => β) (B.avgOp ψp) = 0 := by
      calc normInner (fun _ : U => β) (B.avgOp ψp)
          = β * normInner (fun _ : U => 1) (B.avgOp ψp) := by
            rw [← normInner_smul_left]; congr 1; ext u; ring
        _ = β * normInner (B.avgAdj (fun _ : U => 1)) ψp := by rw [B.normInner_avgOp_eq_avgAdj]
        _ = β * normInner ψp (fun _ => 1) := by
            rw [normInner_comm]; congr 2; ext v; exact B.avgAdj_const 1 v
        _ = 0 := by rw [hψ_orth, mul_zero]
    have h3 : normInner φp (fun _ : U => γ) = 0 := by
      rw [normInner_comm, show (fun _ : U => γ) = fun u => γ * (1 : ℝ) by ext; ring,
        normInner_smul_left, normInner_comm, hφ_orth, mul_zero]
    rw [h1, h2, h3, add_zero, zero_add]
  exact hγ_eq.trans hcalc

/-- Bipartite mixing bound on a right subset `R` all of whose incidences hit `bad ⊆ U`. -/
theorem rem_density_le (B : BipartiteFamily U V) (bad : Finset U) (R : Finset V)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : B.secondSingularValue ≤ lam)
    (hcov : ∀ v ∈ R, ∀ u : U, v ∈ B.blocks u → u ∈ bad)
    (hbeta_le : (bad.card : ℝ) / (Fintype.card U : ℝ) ≤ 4 / 9) :
    (R.card : ℝ) / (Fintype.card V : ℝ) ≤
      (81 / 25 : ℝ) * lam ^ 2 * ((bad.card : ℝ) / (Fintype.card U : ℝ)) := by
  classical
  set β : ℝ := (bad.card : ℝ) / (Fintype.card U : ℝ)
  set γ : ℝ := (R.card : ℝ) / Fintype.card V
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hγ0 : 0 ≤ γ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let φp : U → ℝ := fun u => (if u ∈ bad then (1 : ℝ) else 0) - β
  let ψp : V → ℝ := fun v => (if v ∈ R then (1 : ℝ) else 0) - γ
  have hψ_orth : normInner ψp (fun _ => 1) = 0 := normInner_indicator_centered R
  have hdecomp := B.rem_inner_decomp bad R hcov
  have hφ_norm : normL2Sq φp ≤ β := by
    rw [show normL2Sq φp = β * (1 - β) from normL2Sq_indicator_centered bad]; nlinarith [hβ0]
  have hψ_norm : normL2Sq ψp ≤ γ := by
    rw [show normL2Sq ψp = γ * (1 - γ) from normL2Sq_indicator_centered R]; nlinarith [hγ0]
  have hcs : normInner φp (B.avgOp ψp) ≤ lam * Real.sqrt (β * γ) := by
    have h1 := normInner_le_mul_normL2 φp (B.avgOp ψp)
    have h2 : normL2 (B.avgOp ψp) ≤ lam * normL2 ψp :=
      (B.normL2_avgOp_le_secondSingularValue ψp hψ_orth).trans
        (mul_le_mul_of_nonneg_right hlam (normL2_nonneg _))
    calc normInner φp (B.avgOp ψp)
        ≤ normL2 φp * (lam * normL2 ψp) := h1.trans (mul_le_mul_of_nonneg_left h2 (normL2_nonneg _))
      _ = lam * (normL2 φp * normL2 ψp) := by ring
      _ ≤ lam * (Real.sqrt β * Real.sqrt γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hφ_norm) (Real.sqrt_le_sqrt hψ_norm)
              (normL2_nonneg _) (Real.sqrt_nonneg _)) hlam0
      _ = lam * Real.sqrt (β * γ) := by rw [← Real.sqrt_mul hβ0]
  have hineq : (1 - β) * γ ≤ lam * Real.sqrt (β * γ) := by linarith [hdecomp, hcs]
  have h59 : (5 / 9 : ℝ) * γ ≤ lam * Real.sqrt (β * γ) := by nlinarith [hγ0, hbeta_le]
  have hsq : ((5 / 9 : ℝ) * γ) ^ 2 ≤ (lam * Real.sqrt (β * γ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hγ0) h59 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hβ0 hγ0)] at hsq
  by_cases hγz : γ = 0
  · rw [hγz]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg lam)) hβ0
  · have hlin : (25 / 81 : ℝ) * γ ≤ lam ^ 2 * β :=
      le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne hγ0 (Ne.symm hγz))
    linarith

end BipartiteFamily

end Cslib.PCP
