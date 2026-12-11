/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.ErdosKoRado
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Katona's (1964) Intersecting Shadow and `t`-Intersecting Set-Family Theorems

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proofs of Katona's (1964) Theorem 2
(exact binomial-ratio `t`-intersecting shadow bound for all `k - t ≤ ℓ ≤ k` and its unweighted
shadow corollary) and Katona's (1964) Theorem 1 (exact maximum size of a `t`-intersecting family
in `𝒫(Fin n)` for both parities of `n + t`, with matching extremal families).

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.katonaBound`: Katona's exact maximum size of a
  `t`-intersecting family in `𝒫(Fin n)`.
* `Cslib.Combinatorics.ExtremalSetFamily.katonaExtremalFamily`: matching extremal `t`-intersecting
  family on `Fin n` for both parities of `n + t`.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.katona_shadow_binomial_ratio_le`: sharp binomial-ratio
  `t`-intersecting shadow theorem `𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card *
  (2 * k - t).choose k`.
* `Cslib.Combinatorics.ExtremalSetFamily.katona_shadow_card_le`: unweighted shadow corollary
  `𝒢.card ≤ (layerShadow ℓ 𝒢).card`.
* `Cslib.Combinatorics.ExtremalSetFamily.katona_t_intersecting_theorem`: exact `t`-intersecting
  theorem for all `1 ≤ t ≤ n` and both parities of `n + t`.

## Implementation notes

The shadow theorem (`katona_shadow_binomial_ratio_le`) inducts on `n + k`: small ground sets
`n ≤ 2 * k - t` are handled by direct double counting (`katona_shadow_small_n`), and larger `n`
compresses `𝒢` via `exists_shifted_family`, splits at `Fin.last m`, and combines the two sections
using binomial ratio monotonicity (`choose_katona_ratio_mono`). Katona's Theorem 1 then pushes all
layers below `(n + t - 1) / 2` upward via complemented shadows (`katona_push_bottom_layers`) and
applies Erdős–Ko–Rado to the middle layer when `n + t` is odd.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open LeftShifting
open Splitting
open scoped BigOperators

/-- Katona's exact maximum cardinality of a `t`-intersecting family in `𝒫(Fin n)` (`1 ≤ t ≤ n`). -/
@[expose] def katonaBound (n t : ℕ) : ℕ :=
  if (n + t) % 2 = 0 then
    ∑ i ∈ Finset.Icc ((n + t) / 2) n, n.choose i
  else
    2 * ∑ i ∈ Finset.Icc ((n + t - 1) / 2) (n - 1), (n - 1).choose i

/-- Matching extremal `t`-intersecting family on `Fin n` for both parities of `n + t`. -/
@[expose] def katonaExtremalFamily (n t : ℕ) : Finset (Finset (Fin n)) :=
  if (n + t) % 2 = 0 then
    univ.filter (fun A : Finset (Fin n) => (n + t) / 2 ≤ A.card)
  else
    univ.filter (fun A : Finset (Fin n) =>
      (n + t - 1) / 2 ≤ (A.filter (fun x : Fin n => 1 ≤ x.val)).card)

section BinomialHelpers

private lemma choose_two_step_mul {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    N * (N - 1) * (N - 2).choose (r - 1) = r * (N - r) * N.choose r := by
  set j := r - 1
  set q := N - r - 1
  have hr_eq : r = j + 1 := by omega
  have hN_eq : N = j + q + 2 := by omega
  have hN1 : N - 1 = j + q + 1 := by omega
  have hN2 : N - 2 = j + q := by omega
  have hNr : N - r = q + 1 := by omega
  rw [hN1, hN2, hNr, hr_eq, hN_eq]
  have hA : (j + q + 2) * (j + q + 1).choose j = (j + q + 2).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (j + q + 1) j
  have hB : (j + q + 1) * (j + q).choose j = (j + q + 1).choose j * (q + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (j + q) q
    have hs1 : (j + q).choose q = (j + q).choose j := Nat.choose_symm_add.symm
    have hs2 : (j + q + 1).choose (q + 1) = (j + q + 1).choose j := by
      have hcomm : j + q + 1 = j + (q + 1) := by omega
      rw [hcomm]
      exact Nat.choose_symm_add.symm
    rw [hs1, hs2] at h1
    exact h1
  calc (j + q + 2) * (j + q + 1) * (j + q).choose j
      = (j + q + 2) * ((j + q + 1) * (j + q).choose j) := by ring
    _ = (j + q + 2) * ((j + q + 1).choose j * (q + 1)) := by rw [hB]
    _ = ((j + q + 2) * (j + q + 1).choose j) * (q + 1) := by ring
    _ = ((j + q + 2).choose (j + 1) * (j + 1)) * (q + 1) := by rw [hA]
    _ = (j + 1) * (q + 1) * (j + q + 2).choose (j + 1) := by ring

private lemma choose_katona_ratio_mono {k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t + 1 ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k) :
    (2 * k - t).choose ℓ * (2 * (k - 1) - t).choose (k - 1) ≤
      (2 * k - t).choose k * (2 * (k - 1) - t).choose (ℓ - 1) := by
  set N := 2 * k - t
  have hN2 : 2 * (k - 1) - t = N - 2 := by omega
  rw [hN2]
  have hℓ_id := choose_two_step_mul (N := N) (r := ℓ) (by omega) (by omega)
  have hk_id := choose_two_step_mul (N := N) (r := k) (by omega) (by omega)
  have hquad : k * (N - k) ≤ ℓ * (N - ℓ) := by
    set a := k - t
    set b := ℓ - (k - t)
    set c := k - ℓ
    have hk_eq : k = a + b + c := by omega
    have hℓ_eq : ℓ = a + b := by omega
    have hNk : N - k = a := by omega
    have hNℓ : N - ℓ = a + c := by omega
    rw [hNk, hNℓ, hk_eq, hℓ_eq]
    nlinarith
  have hmul : N * (N - 1) * (N.choose ℓ * (N - 2).choose (k - 1)) ≤
      N * (N - 1) * (N.choose k * (N - 2).choose (ℓ - 1)) := by
    calc N * (N - 1) * (N.choose ℓ * (N - 2).choose (k - 1))
        = N.choose ℓ * (N * (N - 1) * (N - 2).choose (k - 1)) := by ring
      _ = N.choose ℓ * (k * (N - k) * N.choose k) := by rw [hk_id]
      _ = k * (N - k) * (N.choose ℓ * N.choose k) := by ring
      _ ≤ ℓ * (N - ℓ) * (N.choose ℓ * N.choose k) := Nat.mul_le_mul_right _ hquad
      _ = N.choose k * (ℓ * (N - ℓ) * N.choose ℓ) := by ring
      _ = N.choose k * (N * (N - 1) * (N - 2).choose (ℓ - 1)) := by rw [← hℓ_id]
      _ = N * (N - 1) * (N.choose k * (N - 2).choose (ℓ - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))

private lemma choose_le_choose_succ_of_two_mul_le {N r : ℕ} (hr : 2 * r + 1 ≤ N) :
    N.choose r ≤ N.choose (r + 1) := by
  set d := N - (r + 1)
  have hN : N = r + d + 1 := by omega
  have hrd : r ≤ d := by omega
  rw [hN]
  have h1 := Nat.add_one_mul_choose_eq (r + d) r
  have h2 := Nat.add_one_mul_choose_eq (r + d) d
  have hs1 : (r + d).choose d = (r + d).choose r := Nat.choose_symm_add.symm
  have hs2 : (r + d + 1).choose (d + 1) = (r + d + 1).choose r := by
    have hcomm : r + d + 1 = r + (d + 1) := by omega
    rw [hcomm]
    exact Nat.choose_symm_add.symm
  rw [hs1, hs2] at h2
  have heq : (r + d + 1).choose (r + 1) * (r + 1) = (r + d + 1).choose r * (d + 1) :=
    h1.symm.trans h2
  have hle : (r + d + 1).choose r * (r + 1) ≤ (r + d + 1).choose (r + 1) * (r + 1) := by
    rw [heq]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos r)

private lemma choose_le_choose_of_symm_Icc {N a b : ℕ} (hab : a ≤ b) (hb : a + b ≤ N) :
    N.choose a ≤ N.choose b := by
  have hhalf : ∀ c : ℕ, a ≤ c → 2 * c ≤ N → N.choose a ≤ N.choose c := by
    intro c hac hc
    obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans
        (choose_le_choose_succ_of_two_mul_le (by omega))
  by_cases h2b : 2 * b ≤ N
  · exact hhalf b hab h2b
  · rw [← Nat.choose_symm (by omega : b ≤ N)]
    exact hhalf (N - b) (by omega) (by omega)

end BinomialHelpers

section ShadowHelpers

/-- Double-counting proof of Katona's shadow binomial-ratio bound in the small-universe regime
`k ≤ n ≤ 2 * k - t`. -/
private lemma katona_shadow_small_n {n k t ℓ : ℕ} (htk : t ≤ k)
    (hℓ2 : ℓ ≤ k) (hn_small : n ≤ 2 * k - t)
    {𝒢 : Finset (Finset (Fin n))} (hu : 𝒢 ⊆ univ.powersetCard k) :
    𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k := by
  set Sh := layerShadow ℓ 𝒢
  set P := (𝒢 ×ˢ Sh).filter fun p => p.snd ⊆ p.fst
  -- Phase 1: Count incidences `P` from `𝒢`: each `k`-set covers `k.choose ℓ` shadow sets.
  have hL : P.card = 𝒢.card * k.choose ℓ := by
    have hsplit : P.card = ∑ A ∈ 𝒢, (Sh.filter fun E => E ⊆ A).card := by
      have hbij : P.card = ∑ A ∈ 𝒢, (P.filter fun p => p.fst = A).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).left).left
      rw [hbij]
      refine Finset.sum_congr rfl fun A hA => ?_
      refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, hpA⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hpP
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).right, hpA ▸ hsub⟩
      · intro p₁ h₁ p₂ h₂ heq
        exact Prod.ext ((Finset.mem_filter.mp h₁).right.trans
          (Finset.mem_filter.mp h₂).right.symm) heq
      · intro E hE
        obtain ⟨hESh, hEA⟩ := Finset.mem_filter.mp hE
        exact ⟨(A, E), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hESh⟩, hEA⟩, rfl⟩, rfl⟩
    rw [hsplit]
    have hA_val : ∀ A ∈ 𝒢, (Sh.filter fun E => E ⊆ A).card = k.choose ℓ := fun A hA => by
      have heq : Sh.filter (fun E => E ⊆ A) = A.powersetCard ℓ := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Sh, layerShadow, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨_, _, _, hEℓ⟩, hEA⟩
          exact ⟨hEA, hEℓ⟩
        · rintro ⟨hEA, hEℓ⟩
          exact ⟨⟨A, hA, hEA, hEℓ⟩, hEA⟩
      rw [heq, Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hu hA)).right]
    rw [Finset.sum_congr rfl hA_val, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  -- Phase 2: Count incidences `P` from `Sh`: each `ℓ`-set lies in at most `(n - ℓ).choose (k - ℓ)`.
  have hR : P.card ≤ Sh.card * (n - ℓ).choose (k - ℓ) := by
    have hsplit : P.card = ∑ E ∈ Sh, (𝒢.filter fun A => E ⊆ A).card := by
      have hbij : P.card = ∑ E ∈ Sh, (P.filter fun p => p.snd = E).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).left).right
      rw [hbij]
      refine Finset.sum_congr rfl fun E hE => ?_
      refine Finset.card_bij (fun p _ => p.fst) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, hpE⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hpP
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).left, hpE ▸ hsub⟩
      · intro p₁ h₁ p₂ h₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp h₁).right.trans
          (Finset.mem_filter.mp h₂).right.symm)
      · intro A hA
        obtain ⟨hA𝒢, hEA⟩ := Finset.mem_filter.mp hA
        exact ⟨(A, E), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA𝒢, hE⟩, hEA⟩, rfl⟩, rfl⟩
    rw [hsplit]
    calc ∑ E ∈ Sh, (𝒢.filter fun A => E ⊆ A).card
        ≤ ∑ _E ∈ Sh, (n - ℓ).choose (k - ℓ) := Finset.sum_le_sum fun E hE => by
          obtain ⟨_, _, hEA₀⟩ := Finset.mem_biUnion.mp hE
          have hEℓ : E.card = ℓ := (Finset.mem_powersetCard.mp hEA₀).right
          have hle : (𝒢.filter fun A => E ⊆ A).card ≤
              ((univ \ E).powersetCard (k - ℓ)).card := by
            refine Finset.card_le_card_of_injOn (fun A => A \ E) ?_ ?_
            · intro A hA
              obtain ⟨hA𝒢, hEA⟩ := Finset.mem_filter.mp hA
              have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA𝒢)).right
              refine Finset.mem_powersetCard.mpr
                ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) (Finset.Subset.refl E), ?_⟩
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEA, hAk, hEℓ]
            · intro A₁ h₁ A₂ h₂ heq
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp h₁).right
              have h2 := (Finset.mem_filter.mp h₂).right
              rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          rwa [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, hEℓ] at hle
      _ = Sh.card * (n - ℓ).choose (k - ℓ) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  -- Phase 3: Combine via `choose_mul` and cancel `(2 * k - t - ℓ).choose (k - ℓ) > 0`.
  have hcle : (n - ℓ).choose (k - ℓ) ≤ (2 * k - t - ℓ).choose (k - ℓ) :=
    Nat.choose_le_choose _ (by omega)
  have hiden : (2 * k - t).choose k * k.choose ℓ =
      (2 * k - t).choose ℓ * (2 * k - t - ℓ).choose (k - ℓ) :=
    Nat.choose_mul hℓ2
  have hcpos : 0 < (2 * k - t - ℓ).choose (k - ℓ) := Nat.choose_pos (by omega)
  have hmul : (𝒢.card * (2 * k - t).choose ℓ) * (2 * k - t - ℓ).choose (k - ℓ) ≤
      (Sh.card * (2 * k - t).choose k) * (2 * k - t - ℓ).choose (k - ℓ) := by
    calc (𝒢.card * (2 * k - t).choose ℓ) * (2 * k - t - ℓ).choose (k - ℓ)
        = 𝒢.card * ((2 * k - t).choose ℓ * (2 * k - t - ℓ).choose (k - ℓ)) := by ring
      _ = 𝒢.card * ((2 * k - t).choose k * k.choose ℓ) := by rw [← hiden]
      _ = (2 * k - t).choose k * P.card := by
            rw [hL]
            ring
      _ ≤ (2 * k - t).choose k * (Sh.card * (n - ℓ).choose (k - ℓ)) :=
          Nat.mul_le_mul_left _ hR
      _ ≤ (2 * k - t).choose k * (Sh.card * (2 * k - t - ℓ).choose (k - ℓ)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcle)
      _ = (Sh.card * (2 * k - t).choose k) * (2 * k - t - ℓ).choose (k - ℓ) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hcpos

end ShadowHelpers

/-- **Katona's (1964, Theorem 2) Intersecting Shadow Theorem:** every `t`-intersecting `k`-uniform
family `𝒢` on `Fin n` with `1 ≤ t ≤ k` and `k - t ≤ ℓ ≤ k` satisfies the sharp binomial-ratio
shadow bound `𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k`
(sharp on `univ.powersetCard k` for `n = 2 * k - t`). -/
theorem katona_shadow_binomial_ratio_le {n k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hunif : 𝒢 ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting t 𝒢) :
    𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k := by
  suffices ∀ s : ℕ, ∀ n k ℓ : ℕ, n + k ≤ s → t ≤ k → k - t ≤ ℓ → ℓ ≤ k →
      ∀ {𝒢 : Finset (Finset (Fin n))}, 𝒢 ⊆ univ.powersetCard k → IsTIntersecting t 𝒢 →
      𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k from
    this (n + k) n k ℓ le_rfl htk hℓ1 hℓ2 hunif hinter
  intro s
  induction s with
  | zero =>
    intro n k ℓ hs htk' _ _
    omega
  | succ s ih =>
    intro n k ℓ hs htk' hℓ1' hℓ2' 𝒢 hu hi
    -- Base `k = t`: `𝒢` has at most `1` element; if `A ∈ 𝒢`, `A.powersetCard ℓ ⊆ layerShadow ℓ 𝒢`.
    by_cases hkt : k = t
    · subst hkt
      have h2k : 2 * k - k = k := by omega
      rw [h2k, Nat.choose_self, mul_one]
      have hsub1 : 𝒢.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB => by
        have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
        have hBk : B.card = k := (Finset.mem_powersetCard.mp (hu hB)).right
        have hcap : k ≤ (A ∩ B).card := hi A hA B hB
        have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A) (s₂ := B))
          (by omega)
        have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := A) (s₂ := B))
          (by omega)
        exact h1.symm.trans h2
      by_cases hemp : 𝒢 = ∅
      · rw [hemp, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
      · obtain ⟨A, hA⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
        have hpow_sub : A.powersetCard ℓ ⊆ layerShadow ℓ 𝒢 := fun E hE =>
          Finset.mem_biUnion.mpr ⟨A, hA, hE⟩
        -- Every `ℓ`-subset of the unique set `A ∈ 𝒢` lies in the `ℓ`-shadow.
        have hsh_ge : k.choose ℓ ≤ (layerShadow ℓ 𝒢).card := by
          simpa [Finset.card_powersetCard, hAk] using Finset.card_le_card hpow_sub
        calc 𝒢.card * k.choose ℓ ≤ 1 * k.choose ℓ := Nat.mul_le_mul_right _ hsub1
          _ = k.choose ℓ := one_mul _
          _ ≤ (layerShadow ℓ 𝒢).card := hsh_ge
    · -- Case `n ≤ 2 * k - t`: direct double counting.
      by_cases hn_small : n ≤ 2 * k - t
      · by_cases hnk : n < k
        · have hemp : 𝒢 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA => by
            have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
            have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
            omega
          rw [hemp, Finset.card_empty, zero_mul]
          exact Nat.zero_le _
        · exact katona_shadow_small_n htk' hℓ2' hn_small hu
      · -- Inductive step: `1 ≤ t < k`, `1 ≤ ℓ`, and `n = m + 1 ≥ 2 * k - t + 1`.
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨𝒢', hc', hu', hi', hsh_le, hsh⟩ := exists_shifted_family hu hi ℓ
        rw [← hc']
        refine le_trans ?_ (Nat.mul_le_mul_right _ hsh_le)
        let 𝒢0 := splitZero 𝒢'
        let 𝒢1 := splitOne 𝒢'
        have hIH0 : 𝒢0.card * (2 * k - t).choose ℓ ≤
            (layerShadow ℓ 𝒢0).card * (2 * k - t).choose k :=
          ih m k ℓ (by omega) htk' hℓ1' hℓ2' (splitZero_subset_powersetCard hu')
            (splitZero_isTIntersecting hi')
        have hIH1_raw : 𝒢1.card * (2 * (k - 1) - t).choose (ℓ - 1) ≤
            (layerShadow (ℓ - 1) 𝒢1).card * (2 * (k - 1) - t).choose (k - 1) :=
          ih m (k - 1) (ℓ - 1) (by omega) (by omega) (by omega) (by omega)
            (splitOne_subset_powersetCard (by omega) hu')
            (splitOne_isTIntersecting_of_shifted ht htk' (by omega) hu' hi' hsh)
        have hIH1 : 𝒢1.card * (2 * k - t).choose ℓ ≤
            (layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k := by
          have hmono := choose_katona_ratio_mono ht (by omega) hℓ1' hℓ2'
          have hpos : 0 < (2 * (k - 1) - t).choose (ℓ - 1) := Nat.choose_pos (by omega)
          have hmul : (𝒢1.card * (2 * k - t).choose ℓ) * (2 * (k - 1) - t).choose (ℓ - 1) ≤
              ((layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k) *
                (2 * (k - 1) - t).choose (ℓ - 1) := by
            calc (𝒢1.card * (2 * k - t).choose ℓ) * (2 * (k - 1) - t).choose (ℓ - 1)
                = (𝒢1.card * (2 * (k - 1) - t).choose (ℓ - 1)) * (2 * k - t).choose ℓ := by ring
              _ ≤ ((layerShadow (ℓ - 1) 𝒢1).card * (2 * (k - 1) - t).choose (k - 1)) *
                    (2 * k - t).choose ℓ := Nat.mul_le_mul_right _ hIH1_raw
              _ = (layerShadow (ℓ - 1) 𝒢1).card *
                    ((2 * k - t).choose ℓ * (2 * (k - 1) - t).choose (k - 1)) := by ring
              _ ≤ (layerShadow (ℓ - 1) 𝒢1).card *
                    ((2 * k - t).choose k * (2 * (k - 1) - t).choose (ℓ - 1)) :=
                  Nat.mul_le_mul_left _ hmono
              _ = ((layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k) *
                    (2 * (k - 1) - t).choose (ℓ - 1) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hpos
        -- Partition `layerShadow ℓ 𝒢'` into sets avoiding and containing `Fin.last m`.
        let Sh0 := (layerShadow ℓ 𝒢0).image fun E => E.map (Fin.castSuccEmb (n := m))
        let Sh1 := (layerShadow (ℓ - 1) 𝒢1).image fun E =>
          insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))
        have hdisj : Disjoint Sh0 Sh1 := by
          refine Finset.disjoint_left.mpr fun S h0 h1 => ?_
          obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨F, _, hEq⟩ := Finset.mem_image.mp h1
          have hlast : Fin.last m ∈ E.map (Fin.castSuccEmb (n := m)) :=
            hEq ▸ Finset.mem_insert_self _ _
          simp [Fin.castSucc_ne_last] at hlast
        have hsub : Sh0 ∪ Sh1 ⊆ layerShadow ℓ 𝒢' := by
          refine Finset.union_subset ?_ ?_
          · intro S hS
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hS
            obtain ⟨A₀, hA₀, hEA₀⟩ := Finset.mem_biUnion.mp hE
            obtain ⟨hsubE, hcardE⟩ := Finset.mem_powersetCard.mp hEA₀
            refine Finset.mem_biUnion.mpr ⟨A₀.map (Fin.castSuccEmb (n := m)),
              mem_splitZero_iff.mp hA₀, Finset.mem_powersetCard.mpr
                ⟨Finset.map_subset_map.mpr hsubE, by rw [Finset.card_map, hcardE]⟩⟩
          · intro S hS
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hS
            obtain ⟨A₁, hA₁, hEA₁⟩ := Finset.mem_biUnion.mp hE
            obtain ⟨hsubE, hcardE⟩ := Finset.mem_powersetCard.mp hEA₁
            have hnot_last : Fin.last m ∉ E.map (Fin.castSuccEmb (n := m)) := by
              simp [Fin.castSucc_ne_last]
            have hcard_ins : (insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))).card = ℓ := by
              rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, hcardE]
              omega
            refine Finset.mem_biUnion.mpr
              ⟨insert (Fin.last m) (A₁.map (Fin.castSuccEmb (n := m))),
              mem_splitOne_iff.mp hA₁, Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hsubE), hcard_ins⟩⟩
        have hc0 : Sh0.card = (layerShadow ℓ 𝒢0).card :=
          Finset.card_image_of_injective _ (Finset.map_injective _)
        have hc1 : Sh1.card = (layerShadow (ℓ - 1) 𝒢1).card := by
          refine Finset.card_image_of_injective _ fun E₁ E₂ heq => ?_
          ext i
          have h := Finset.ext_iff.mp heq i.castSucc
          simpa [Fin.castSucc_ne_last] using h
        calc 𝒢'.card * (2 * k - t).choose ℓ
            = (𝒢0.card + 𝒢1.card) * (2 * k - t).choose ℓ := by
                rw [card_splitZero_add_splitOne]
          _ = 𝒢0.card * (2 * k - t).choose ℓ + 𝒢1.card * (2 * k - t).choose ℓ :=
                Nat.add_mul _ _ _
          _ ≤ (layerShadow ℓ 𝒢0).card * (2 * k - t).choose k +
                (layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k :=
                Nat.add_le_add hIH0 hIH1
          _ = ((layerShadow ℓ 𝒢0).card + (layerShadow (ℓ - 1) 𝒢1).card) *
                (2 * k - t).choose k := (Nat.add_mul _ _ _).symm
          _ = (Sh0 ∪ Sh1).card * (2 * k - t).choose k := by
                rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
          _ ≤ (layerShadow ℓ 𝒢').card * (2 * k - t).choose k :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hsub)

/-- **Unweighted Shadow Corollary of Katona's (1964, Theorem 2) Intersecting Shadow Theorem:**
every `t`-intersecting `k`-uniform family `𝒢` on `Fin n` with `1 ≤ t ≤ k` and `k - t ≤ ℓ ≤ k`
satisfies `𝒢.card ≤ (layerShadow ℓ 𝒢).card` (derived from `katona_shadow_binomial_ratio_le` via
unimodality `(2 * k - t).choose k ≤ (2 * k - t).choose ℓ`; at `t = 1, ℓ = k - 1` this gives the
classical intersecting shadow bound `𝒢.card ≤ (layerShadow (k - 1) 𝒢).card`). -/
theorem katona_shadow_card_le {n k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hunif : 𝒢 ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting t 𝒢) :
    𝒢.card ≤ (layerShadow ℓ 𝒢).card := by
  have hratio := katona_shadow_binomial_ratio_le ht htk hℓ1 hℓ2 hunif hinter
  have hcle : (2 * k - t).choose k ≤ (2 * k - t).choose ℓ := by
    have hsymm : (2 * k - t).choose k = (2 * k - t).choose (k - t) := by
      have heq : 2 * k - t - k = k - t := by omega
      rw [← heq, Nat.choose_symm (by omega)]
    rw [hsymm]
    exact choose_le_choose_of_symm_Icc hℓ1 (by omega)
  have hcpos : 0 < (2 * k - t).choose k := Nat.choose_pos (by omega)
  have hmul : 𝒢.card * (2 * k - t).choose k ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k :=
    (Nat.mul_le_mul_left _ hcle).trans hratio
  exact Nat.le_of_mul_le_mul_right hmul hcpos

section KatonaTheoremHelpers

/-- Iteratively pushes all sets of size `< (n + t - 1) / 2` upward via complemented shadows without
shrinking `ℱ` or breaking the `t`-intersecting property. -/
private lemma katona_push_bottom_layers {n t : ℕ} (ht : 1 ≤ t) :
    ∀ d : ℕ, ∀ ℱ : Finset (Finset (Fin n)), IsTIntersecting t ℱ →
      (∀ A ∈ ℱ, n + t - 1 - 2 * A.card ≤ d) →
      ∃ ℱ' : Finset (Finset (Fin n)),
        ℱ.card ≤ ℱ'.card ∧ IsTIntersecting t ℱ' ∧
        ∀ A ∈ ℱ', n + t - 1 ≤ 2 * A.card := by
  intro d
  induction d with
  | zero =>
    intro ℱ hi hd
    refine ⟨ℱ, le_rfl, hi, fun A hA => ?_⟩
    have h := hd A hA
    omega
  | succ d ih =>
    intro ℱ hi hd
    by_cases hdone : ∀ A ∈ ℱ, n + t - 1 ≤ 2 * A.card
    · exact ⟨ℱ, le_rfl, hi, hdone⟩
    · -- Pick a smallest-cardinality layer `k` with `2 * k < n + t - 1` and push it up.
      push Not at hdone
      obtain ⟨A₀, hA₀, hA₀lt⟩ := hdone
      obtain ⟨A_min, hA_min, hmin⟩ := ℱ.exists_min_image Finset.card ⟨A₀, hA₀⟩
      set k := A_min.card
      have hk_small : 2 * k < n + t - 1 := by
        have hle := hmin A₀ hA₀
        omega
      have htk : t ≤ k := by simpa only [Finset.inter_self] using hi A_min hA_min A_min hA_min
      let ℱ_k := ℱ.filter fun A => A.card = k
      let Sh := layerShadow (k - t + 1) ℱ_k
      let 𝒞_k := Sh.image fun E => univ \ E
      have hℱ_k_unif : ℱ_k ⊆ univ.powersetCard k := fun A hA =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
      have hℱ_k_inter : IsTIntersecting t ℱ_k := fun A hA B hB =>
        hi A (Finset.mem_filter.mp hA).left B (Finset.mem_filter.mp hB).left
      -- Katona's shadow inequality guarantees `|ℱ_k| ≤ |𝒞_k|`.
      have h𝒞_card : ℱ_k.card ≤ 𝒞_k.card := by
        have hinj : Function.Injective (fun E : Finset (Fin n) => univ \ E) := fun E₁ E₂ h => by
          ext x
          have hx := Finset.ext_iff.mp h x
          simpa [not_iff_not] using hx
        rw [Finset.card_image_of_injective _ hinj]
        exact katona_shadow_card_le ht htk (by omega) (by omega) hℱ_k_unif hℱ_k_inter
      -- Complementing `(k - t + 1)`-shadow sets makes `𝒞_k` disjoint from `ℱ \ ℱ_k`.
      have hdisj : Disjoint (ℱ \ ℱ_k) 𝒞_k := by
        refine Finset.disjoint_right.mpr fun B hB hBℱ => ?_
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨A, hA, hEA⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨hEAsub, hEcard⟩ := Finset.mem_powersetCard.mp hEA
        have hAℱ : A ∈ ℱ := (Finset.mem_filter.mp hA).left
        have hAk : A.card = k := (Finset.mem_filter.mp hA).right
        have hBℱ' : univ \ E ∈ ℱ := (Finset.mem_sdiff.mp hBℱ).left
        have hcap := hi A hAℱ (univ \ E) hBℱ'
        have hcap_eq : A ∩ (univ \ E) = A \ E := by
          ext x
          simp
        rw [hcap_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hEAsub, hAk, hEcard] at hcap
        omega
      let ℱ₁ := (ℱ \ ℱ_k) ∪ 𝒞_k
      have hℱ₁_card : ℱ.card ≤ ℱ₁.card := by
        have hsub : ℱ_k ⊆ ℱ := Finset.filter_subset _ _
        dsimp only [ℱ₁]
        finset_card
      have h𝒞_size : ∀ C ∈ 𝒞_k, C.card = n - (k - t + 1) := fun C hC => by
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨_, _, hEA⟩ := Finset.mem_biUnion.mp hE
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hEA).right]
      -- Verify `ℱ₁` stays `t`-intersecting and decreases the max deficit `n + t - 1 - 2|A|`.
      have hℱ₁_inter : IsTIntersecting t ℱ₁ := by
        intro A hA B hB
        rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
          rcases Finset.mem_union.mp hB with hB1 | hB2
        · exact hi A (Finset.mem_sdiff.mp hA1).left B (Finset.mem_sdiff.mp hB1).left
        · have hAℱ : A ∈ ℱ := (Finset.mem_sdiff.mp hA1).left
          have hA_ne : A.card ≠ k := fun h =>
            (Finset.mem_sdiff.mp hA1).right (Finset.mem_filter.mpr ⟨hAℱ, h⟩)
          have hA_ge : k + 1 ≤ A.card :=
            Nat.succ_le_of_lt (lt_of_le_of_ne (hmin A hAℱ) hA_ne.symm)
          have hBc := h𝒞_size B hB2
          have hu := Finset.card_union_add_card_inter A B
          have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
          omega
        · have hBℱ : B ∈ ℱ := (Finset.mem_sdiff.mp hB1).left
          have hB_ne : B.card ≠ k := fun h =>
            (Finset.mem_sdiff.mp hB1).right (Finset.mem_filter.mpr ⟨hBℱ, h⟩)
          have hB_ge : k + 1 ≤ B.card :=
            Nat.succ_le_of_lt (lt_of_le_of_ne (hmin B hBℱ) hB_ne.symm)
          have hAc := h𝒞_size A hA2
          have hu := Finset.card_union_add_card_inter A B
          have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
          omega
        · have hAc := h𝒞_size A hA2
          have hBc := h𝒞_size B hB2
          have hu := Finset.card_union_add_card_inter A B
          have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
          omega
      have hℱ₁_d : ∀ A ∈ ℱ₁, n + t - 1 - 2 * A.card ≤ d := by
        intro A hA
        rcases Finset.mem_union.mp hA with hA1 | hA2
        · have hAℱ : A ∈ ℱ := (Finset.mem_sdiff.mp hA1).left
          have hA_ne : A.card ≠ k := fun h =>
            (Finset.mem_sdiff.mp hA1).right (Finset.mem_filter.mpr ⟨hAℱ, h⟩)
          have hA_ge : k + 1 ≤ A.card :=
            Nat.succ_le_of_lt (lt_of_le_of_ne (hmin A hAℱ) hA_ne.symm)
          have hmin_d := hd A_min hA_min
          omega
        · have hCc := h𝒞_size A hA2
          rw [hCc]
          omega
      obtain ⟨ℱ', hle', hi', hge'⟩ := ih ℱ₁ hℱ₁_inter hℱ₁_d
      exact ⟨ℱ', hℱ₁_card.trans hle', hi', hge'⟩

/-- Cardinality of `{A : Finset (Fin m) | s ≤ A.card}` equals `∑ i ∈ Icc s m, m.choose i`. -/
private lemma card_filter_card_ge (m s : ℕ) :
    (univ.filter fun A : Finset (Fin m) => s ≤ A.card).card =
      ∑ i ∈ Finset.Icc s m, m.choose i := by
  have hbi : univ.filter (fun A : Finset (Fin m) => s ≤ A.card) =
      (Finset.Icc s m).biUnion fun i => univ.powersetCard i := by
    ext A
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => ⟨A.card, ⟨h, by simpa using Finset.card_le_univ A⟩, rfl⟩,
      fun ⟨_, ⟨h1, _⟩, h2⟩ => h2 ▸ h1⟩
  have hdisj : (Finset.Icc s m : Set ℕ).PairwiseDisjoint
      (fun i => (univ : Finset (Fin m)).powersetCard i) :=
    fun i _ j _ hij => Finset.disjoint_left.mpr fun A h1 h2 =>
      hij ((Finset.mem_powersetCard.mp h1).right.symm.trans (Finset.mem_powersetCard.mp h2).right)
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Pascal telescope for the odd-parity Katona upper bound:
`(n - 1).choose r + ∑ i ∈ Icc (r + 1) n, n.choose i = 2 * ∑ j ∈ Icc r (n - 1), (n - 1).choose j`. -/
private lemma katona_pascal_sum {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) :
    (n - 1).choose r + ∑ i ∈ Finset.Icc (r + 1) n, n.choose i =
      2 * ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
  have hterm : ∀ i ∈ Finset.Icc (r + 1) n,
      n.choose i = (n - 1).choose (i - 1) + (n - 1).choose i := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact choose_pascal_pred (by omega) (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hshift : ∑ i ∈ Finset.Icc (r + 1) n, (n - 1).choose (i - 1) =
      ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ h₁ i₂ h₂ heq
      have h1 := (Finset.mem_Icc.mp h₁).left
      have h2 := (Finset.mem_Icc.mp h₂).left
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have htail : (n - 1).choose r + ∑ i ∈ Finset.Icc (r + 1) n, (n - 1).choose i =
      ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
    have htop : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hsplit_top : Finset.Icc (r + 1) n = insert n (Finset.Icc (r + 1) (n - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_n : n ∉ Finset.Icc (r + 1) (n - 1) :=
      fun h => absurd (Finset.mem_Icc.mp h).right (by omega)
    rw [hsplit_top, Finset.sum_insert hnot_n, htop, zero_add]
    have hsplit_bot : Finset.Icc r (n - 1) = insert r (Finset.Icc (r + 1) (n - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_r : r ∉ Finset.Icc (r + 1) (n - 1) := by simp
    rw [hsplit_bot, Finset.sum_insert hnot_r]
  rw [hshift]
  linarith

/-- Exact cardinality of `katonaExtremalFamily n t` equals `katonaBound n t` for both parities. -/
private lemma card_katonaExtremalFamily {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (katonaExtremalFamily n t).card = katonaBound n t := by
  dsimp only [katonaExtremalFamily, katonaBound]
  split_ifs with heven
  · exact card_filter_card_ge n ((n + t) / 2)
  · set r := (n + t - 1) / 2
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun y => ⟨y.val + 1, Nat.add_lt_of_lt_sub y.isLt⟩,
       fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
    have hemb_val : ∀ y : Fin (n - 1), (emb y).val = y.val + 1 := fun _ => rfl
    let tail (A : Finset (Fin n)) : Finset (Fin (n - 1)) := univ.filter fun y => emb y ∈ A
    let S_tail := univ.filter fun T : Finset (Fin (n - 1)) => r ≤ T.card
    have hbij : (univ.filter fun A : Finset (Fin n) =>
        r ≤ (A.filter fun x : Fin n => 1 ≤ x.val).card).card =
        ((univ : Finset Bool) ×ˢ S_tail).card := by
      refine Finset.card_bij (fun A _ =>
          (decide ((⟨0, by omega⟩ : Fin n) ∈ A), tail A)) ?_ ?_ ?_
      · intro A hA
        have hcard_eq : (tail A).card =
            (A.filter fun x : Fin n => 1 ≤ x.val).card := by
          refine Finset.card_bij (fun y _ => emb y) ?_ ?_ ?_
          · intro y hy
            have hy1 : 1 ≤ (emb y).val := by
              rw [hemb_val]
              omega
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).right, hy1⟩
          · intro a _ b _ h
            exact emb.injective h
          · intro x hx
            obtain ⟨hxA, hx1⟩ := Finset.mem_filter.mp hx
            have hlt : x.val - 1 < n - 1 := Nat.sub_lt_sub_right hx1 x.isLt
            have heq : emb ⟨x.val - 1, hlt⟩ = x := Fin.ext (Nat.sub_add_cancel hx1)
            exact ⟨⟨x.val - 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩, heq⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hcard_eq ▸ (Finset.mem_filter.mp hA).right⟩⟩
      · intro A₁ _ A₂ _ heq
        have hb : decide ((⟨0, by omega⟩ : Fin n) ∈ A₁) = decide ((⟨0, by omega⟩ : Fin n) ∈ A₂) :=
          congrArg Prod.fst heq
        have hp : tail A₁ = tail A₂ := congrArg Prod.snd heq
        ext x
        by_cases hx0 : x.val = 0
        · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
          rw [hx_eq]
          simpa using hb
        · have hx1 : 1 ≤ x.val := Nat.pos_of_ne_zero hx0
          have hlt : x.val - 1 < n - 1 := Nat.sub_lt_sub_right hx1 x.isLt
          have h := Finset.ext_iff.mp hp ⟨x.val - 1, hlt⟩
          have heqx : emb ⟨x.val - 1, hlt⟩ = x := Fin.ext (Nat.sub_add_cancel hx1)
          simpa [tail, heqx] using h
      · intro ⟨b, T⟩ hbt
        have hT : r ≤ T.card := (Finset.mem_filter.mp (Finset.mem_product.mp hbt).right).right
        let A := if b then insert (⟨0, by omega⟩ : Fin n) (T.map emb) else T.map emb
        have hpre : tail A = T := by
          ext y
          dsimp only [tail, A]
          cases b
          · simp
          · rw [ite_eq_left rfl, Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
            simp only [Finset.mem_univ, true_and, Fin.ext_iff, hemb_val]
            constructor
            · rintro (h0 | ⟨u, hu, huEq⟩)
              · omega
              · have huy : u = y := Fin.ext (by omega)
                exact huy ▸ hu
            · intro hy
              exact Or.inr ⟨y, hy, rfl⟩
        have hfilt_card : (A.filter fun x : Fin n => 1 ≤ x.val).card = T.card := by
          have heq : A.filter (fun x : Fin n => 1 ≤ x.val) = T.map emb := by
            ext x
            dsimp only [A]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_map,
                and_iff_left_iff_imp]
              rintro ⟨y, _, rfl⟩
              rw [hemb_val]
              omega
            · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
              constructor
              · rintro ⟨rfl | h, h1⟩
                · simp at h1
                · exact h
              · rintro ⟨y, hy, rfl⟩
                have hy1 : 1 ≤ (emb y).val := by
                  rw [hemb_val]
                  omega
                exact ⟨Or.inr ⟨y, hy, rfl⟩, hy1⟩
          rw [heq, Finset.card_map]
        have h0_mem : decide ((⟨0, by omega⟩ : Fin n) ∈ A) = b := by
          dsimp only [A]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
            intro h
            obtain ⟨y, _, hyEq⟩ := Finset.mem_map.mp h
            have hv := congrArg Fin.val hyEq
            rw [hemb_val] at hv
            dsimp at hv
            omega
          · simp
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfilt_card ▸ hT⟩,
          Prod.ext h0_mem hpre⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      card_filter_card_ge (n - 1) r]

end KatonaTheoremHelpers

/-- **Katona's (1964) Exact `t`-Intersecting Theorem (`1 ≤ t ≤ n`, both parities):** every
`t`-intersecting family `ℱ ⊆ 𝒫(Fin n)` has size at most `katonaBound n t`, attained by
`katonaExtremalFamily n t`. -/
theorem katona_t_intersecting_theorem {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (∀ ℱ : Finset (Finset (Fin n)), IsTIntersecting t ℱ → ℱ.card ≤ katonaBound n t) ∧
    IsTIntersecting t (katonaExtremalFamily n t) ∧
    (katonaExtremalFamily n t).card = katonaBound n t := by
  refine ⟨?_, ?_, ?_⟩
  · -- Phase 1: Upper bound.
    intro ℱ hi
    obtain ⟨ℱ', hle', hi', hge'⟩ :=
      katona_push_bottom_layers ht (n + t - 1) ℱ hi (fun A _ => Nat.sub_le _ _)
    refine hle'.trans ?_
    dsimp only [katonaBound]
    split_ifs with heven
    · -- Even `n + t = 2 * s`.
      have hsub : ℱ' ⊆ univ.filter fun A : Finset (Fin n) => (n + t) / 2 ≤ A.card := by
        intro A hA
        have h := hge' A hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (card_filter_card_ge n ((n + t) / 2)))
    · -- Odd `n + t = 2 * r + 1`: bound layer `r` via EKR on complements and layers `≥ r + 1`.
      set r := (n + t - 1) / 2
      have hpart :=
        (Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun A => A.card = r)).symm
      let ℱ_r := ℱ'.filter fun A => A.card = r
      let 𝒞_r := ℱ_r.image fun A => univ \ A
      have hinj_c : Function.Injective (fun A : Finset (Fin n) => univ \ A) := fun A B h => by
        ext x
        have hx := Finset.ext_iff.mp h x
        simpa [not_iff_not] using hx
      have h𝒞_r_unif : 𝒞_r ⊆ univ.powersetCard (n - r) := fun C hC => by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_filter.mp hA).right]
      have h𝒞_r_inter : IsTIntersecting 1 𝒞_r := fun C₁ h1 C₂ h2 => by
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h2
        have hc1 : A₁.card = r := (Finset.mem_filter.mp hA₁).right
        have hc2 : A₂.card = r := (Finset.mem_filter.mp hA₂).right
        have hcap := hi' A₁ (Finset.mem_filter.mp hA₁).left A₂ (Finset.mem_filter.mp hA₂).left
        finset_card [hcap, hc1, hc2]
      have hℱ_r_le : ℱ_r.card ≤ (n - 1).choose r := by
        have hekr := erdos_ko_rado_card_le (n := n) (k := n - r) (by omega) (by omega)
          h𝒞_r_unif h𝒞_r_inter
        rw [Finset.card_image_of_injective _ hinj_c] at hekr
        have hsym : (n - 1).choose (n - r - 1) = (n - 1).choose r := by
          have h1 : n - 1 - (n - r - 1) = r := by omega
          conv_rhs => rw [← h1]
          exact (Nat.choose_symm (by omega)).symm
        rwa [hsym] at hekr
      have hhi_sub : ℱ'.filter (fun A => ¬ A.card = r) ⊆
          univ.filter fun A : Finset (Fin n) => r + 1 ≤ A.card := fun A hA => by
        obtain ⟨hAℱ, hne⟩ := Finset.mem_filter.mp hA
        have h := hge' A hAℱ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hhi_le : (ℱ'.filter fun A => ¬ A.card = r).card ≤
          ∑ i ∈ Finset.Icc (r + 1) n, n.choose i :=
        (Finset.card_le_card hhi_sub).trans (le_of_eq (card_filter_card_ge n (r + 1)))
      have hpascal := katona_pascal_sum (n := n) (r := r) (by omega) (by omega)
      dsimp only [ℱ_r] at hℱ_r_le
      omega
  · -- Phase 2: `IsTIntersecting t (katonaExtremalFamily n t)`.
    dsimp only [katonaExtremalFamily]
    split_ifs with heven
    · intro A hA B hB
      have hAc : (n + t) / 2 ≤ A.card := (Finset.mem_filter.mp hA).right
      have hBc : (n + t) / 2 ≤ B.card := (Finset.mem_filter.mp hB).right
      have hu := Finset.card_union_add_card_inter A B
      have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
      omega
    · intro A hA B hB
      let A' := A.filter fun x : Fin n => 1 ≤ x.val
      let B' := B.filter fun x : Fin n => 1 ≤ x.val
      have hAc : (n + t - 1) / 2 ≤ A'.card := (Finset.mem_filter.mp hA).right
      have hBc : (n + t - 1) / 2 ≤ B'.card := (Finset.mem_filter.mp hB).right
      have hu := Finset.card_union_add_card_inter A' B'
      have hsub : A' ∪ B' ⊆ univ.erase ⟨0, by omega⟩ := fun x hx => by
        have h1 : 1 ≤ x.val := by
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_filter.mp h).right
          · exact (Finset.mem_filter.mp h).right
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ x⟩
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      have hle : (A' ∪ B').card ≤ n - 1 := by
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      have hcap_le : (A' ∩ B').card ≤ (A ∩ B).card :=
        Finset.card_le_card (Finset.inter_subset_inter (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      omega
  · -- Phase 3: `(katonaExtremalFamily n t).card = katonaBound n t`.
    exact card_katonaExtremalFamily ht htn

end Cslib.Combinatorics.ExtremalSetFamily
