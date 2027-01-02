/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Opacity
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Unforge
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `AI-ROM`, Pure-ROM (`S = 0`), and Asymptotic `Negligible` Bounds for Salted VES

Lifts the `BF-ROM` unforgeability and opacity bounds through `AIROM.airom_to_bfrom_search_of_le`,
`AIROM.airom_to_bfrom_search_two_of_le`, and `AIROM.negligible_of_airom_poly`, and gives
junk-free `S = 0` pure-ROM corollaries.

**Scope disclosure (intermediate reduction steps, `#25914`):** The `T >= 1` unforgeability
theorems and all opacity theorems assume bounds directly on the proof-built `@[expose]` target
games (`vesUnforgeCDHGame` / `vesOpacityExtractGame`, the latter being the challenge-reprogrammed
VES-extraction game with no pairing `pair` or target group `G_t`) without an adversary efficiency
class or reduction efficiency certificate; standalone computational co-CDH and VES-extraction/BDH
security remain open. The `T = 0` unforgeability theorems (`airom_vesUnforge_zero_le`,
`airom_vesUnforge_zero_two_le`, `airom_vesUnforge_zero_pure_le`) are unconditional.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section ConcreteUnforge

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [DecidableEq G₀] in
/-- Unconditional `T = 0` `(S, 0)`-`AI-ROM` unforgeability bound (exponential form). -/
public theorem airom_vesUnforge_zero_le {S P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [vesUnforgeGame, Nat.zero_add, Nat.cast_one, mul_one] using
    airom_to_bfrom_search_of_le (vesUnforgeExp pair g₀ g₁)
      (fun _ hB => isQueryBounded_vesUnforgeExp pair g₀ g₁ hB) A hA hP hslack fun O σ =>
      bfrom_vesUnforge_zero_le pair g₀ g₁ hpair O (A.online σ) (hA.online_bounded σ)

omit [DecidableEq G₀] in
/-- Unconditional `T = 0` `(S, 0)`-`AI-ROM` unforgeability bound (`2x` form via
`airom_to_bfrom_search_two_of_le`). -/
public theorem airom_vesUnforge_zero_two_le {S P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack) (hregime : (S : ℝ) + slack ≤ (P : ℝ)) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (vesUnforgeExp pair g₀ g₁)
    (fun _ hB => isQueryBounded_vesUnforgeExp pair g₀ g₁ hB) A hA hslack
    (by simpa only [Nat.zero_add, Nat.cast_one, mul_one] using hregime) fun O σ =>
    bfrom_vesUnforge_zero_le pair g₀ g₁ hpair O (A.online σ) (hA.online_bounded σ)

omit [DecidableEq G₀] in
/-- Junk-free unconditional `S = 0, T = 0` pure-ROM unforgeability bound (`1 / |G0|`). -/
public theorem airom_vesUnforge_zero_pure_le
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤ 1 / (Fintype.card G₀ : ℝ) := by
  rw [vesUnforgeGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    Game.coe_succProbability]
  have h := bfrom_vesUnforge_zero_le (P := 0) pair g₀ g₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

/-- Conditional `#25914` `(S, T)`-`AI-ROM` unforgeability bound (exponential form). -/
public theorem airom_vesUnforge_le_of_cdh_le {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (σ : BitString S),
      (Game.succProbability (vesUnforgeCDHGame (F := F) g₀ g₁ T O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (vesUnforgeExp pair g₀ g₁)
    (fun _ hB => isQueryBounded_vesUnforgeExp pair g₀ g₁ hB) A hA hP hslack fun O σ =>
    (bfrom_vesUnforge_le pair g₀ g₁ hpair O (A.online σ) (hA.online_bounded σ)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCdh O σ) (Nat.cast_nonneg T)))

/-- Conditional `#25914` `(S, T)`-`AI-ROM` unforgeability bound (`2x` form via
`airom_to_bfrom_search_two_of_le`). -/
public theorem airom_vesUnforge_le_two_of_cdh_le {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded T)
    {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (σ : BitString S),
      (Game.succProbability (vesUnforgeCDHGame (F := F) g₀ g₁ T O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (vesUnforgeExp pair g₀ g₁)
    (fun _ hB => isQueryBounded_vesUnforgeExp pair g₀ g₁ hB) A hA hslack hregime fun O σ =>
    (bfrom_vesUnforge_le pair g₀ g₁ hpair O (A.online σ) (hA.online_bounded σ)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCdh O σ) (Nat.cast_nonneg T)))

/-- Junk-free conditional `#25914` `S = 0` pure-ROM unforgeability bound. -/
public theorem airom_vesUnforge_pure_le_of_cdh_le {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M 0) (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (vesUnforgeCDHGame (F := F) g₀ g₁ T
      ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh := by
  rw [vesUnforgeGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    Game.coe_succProbability]
  have h := bfrom_vesUnforge_le (P := 0) pair g₀ g₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCdh (Nat.cast_nonneg T)))

end ConcreteUnforge

section ConcreteOpacity

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [Nonempty M] [DecidableEq M]

/-- Conditional `#25914` `(S, T)`-`AI-ROM` opacity bound (exponential form). -/
public theorem airom_vesOpacity_le_of_extract_le {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesOpacityAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_ext : ℝ} (hslack : 0 < slack)
    (hExt : ∀ (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (σ : BitString S),
      (Game.succProbability
        (vesOpacityExtractGame (F := F) g₀ g₁ O (A.online σ)) : ℝ) ≤ eps_ext) :
    (Game.succProbability (vesOpacityGame pair g₀ g₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + eps_ext) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (vesOpacityExp pair g₀ g₁)
    (fun _ hB => isQueryBounded_vesOpacityExp pair g₀ g₁ hB) A hA hP hslack fun O σ =>
    (bfrom_vesOpacity_le pair g₀ g₁ hpair O (A.online σ)).trans (add_le_add le_rfl (hExt O σ))

/-- Conditional `#25914` `(S, T)`-`AI-ROM` opacity bound (`2x` form via
`airom_to_bfrom_search_two_of_le`). -/
public theorem airom_vesOpacity_le_two_of_extract_le {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesOpacityAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded T)
    {slack eps_ext : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hExt : ∀ (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (σ : BitString S),
      (Game.succProbability
        (vesOpacityExtractGame (F := F) g₀ g₁ O (A.online σ)) : ℝ) ≤ eps_ext) :
    (Game.succProbability (vesOpacityGame pair g₀ g₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + eps_ext) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (vesOpacityExp pair g₀ g₁)
    (fun _ hB => isQueryBounded_vesOpacityExp pair g₀ g₁ hB) A hA hslack hregime fun O σ =>
    (bfrom_vesOpacity_le pair g₀ g₁ hpair O (A.online σ)).trans (add_le_add le_rfl (hExt O σ))

/-- Junk-free conditional `#25914` `S = 0` pure-ROM opacity bound. -/
public theorem airom_vesOpacity_pure_le_of_extract_le
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesOpacityAdversary G₀ G₁ Salt M 0) {eps_ext : ℝ}
    (hExt : (Game.succProbability (vesOpacityExtractGame (F := F) g₀ g₁
      ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_ext) :
    (Game.succProbability (vesOpacityGame pair g₀ g₁ A) : ℝ) ≤ eps_ext := by
  rw [vesOpacityGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    Game.coe_succProbability]
  have h := bfrom_vesOpacity_le (P := 0) pair g₀ g₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans hExt

end ConcreteOpacity

section Asymptotic

private theorem exp_airom_poly_step {S T d n : ℕ} {prob err : ℝ}
    (hprob1 : prob ≤ 1) (herr0 : 0 ≤ err)
    (hbase : let P : ℕ := (n + 1) ^ (d + 1) * (S + n + 1) * (T + 1)
      prob ≤ Real.exp (Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
        err + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    let P : ℕ := (n + 1) ^ (d + 1) * (S + n + 1) * (T + 1)
    prob ≤ err +
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) := by
  intro P
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega))
      (Nat.succ_pos T)
  set x : ℝ := Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hreg : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
    dsimp [P]
    push_cast
    have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (d + 1) := one_le_pow₀ (by linarith)
    nlinarith [show (0 : ℝ) ≤ ((S : ℝ) + (n : ℝ) + 1) * ((T : ℝ) + 1) by positivity]
  have hx1 : x ≤ 1 := by
    have hl1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [x]
    rw [div_le_one hPpos]
    calc Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ)
        = Real.log 2 * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 1 * (P : ℝ) := mul_le_mul hl1 hreg (by positivity) (by norm_num)
      _ = (P : ℝ) := one_mul _
  have h2x : 2 * x =
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) := by
    dsimp [x]
    ring
  by_cases hle1 : err ≤ 1
  · have hexp : Real.exp x ≤ 1 + 2 * x := by
      have h := Real.exp_bound (abs_of_nonneg hx0 ▸ hx1) (n := 2) (by norm_num)
      rw [abs_of_nonneg hx0] at h
      have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
        simp [Finset.sum_range_succ]
      have hrem : x ^ 2 * ((2 : ℕ) + 1 : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) ≤ x := by
        nlinarith
      linarith [(abs_le.mp (by simpa [hsum] using h)).2]
    have hmul : Real.exp x * err ≤ err + 2 * x := by nlinarith
    linarith [hbase]
  · linarith [show (0 : ℝ) ≤ 2 * x by positivity, h2x,
      show (0 : ℝ) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) by positivity]

private theorem airom_vesUnforge_eq_zero_le {F G₀ G₁ Gₜ Salt M : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M S) (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : ∀ (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (σ : BitString S),
      (Game.succProbability (vesUnforgeCDHGame (F := F) g₀ g₁ T O (A.online σ)) : ℝ) ≤ eps_cdh)
    (hS : S = 0) :
    (Game.succProbability (vesUnforgeGame pair g₀ g₁ A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh := by
  subst hS
  refine airom_vesUnforge_pure_le_of_cdh_le pair g₀ g₁ hpair A hA ?_
  have h := hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ Fin.elim0
  simpa only [vesUnforgeCDHGame, BitFixingOracle.toPMF_empty_eq_uniformOracle] using h

private theorem airom_vesOpacity_eq_zero_le {F G₀ G₁ Gₜ Salt M : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [Nonempty M] [DecidableEq M] {S P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : VesOpacityAdversary G₀ G₁ Salt M S) {eps_ext : ℝ}
    (hExt : ∀ (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (σ : BitString S),
      (Game.succProbability
        (vesOpacityExtractGame (F := F) g₀ g₁ O (A.online σ)) : ℝ) ≤ eps_ext)
    (hS : S = 0) :
    (Game.succProbability (vesOpacityGame pair g₀ g₁ A) : ℝ) ≤ eps_ext := by
  subst hS
  refine airom_vesOpacity_pure_le_of_extract_le pair g₀ g₁ hpair A ?_
  have h := hExt ⟨∅, Nat.zero_le P, fun _ => 0⟩ Fin.elim0
  simpa only [vesOpacityExtractGame, BitFixingOracle.toPMF_empty_eq_uniformOracle] using h

/-- Conditional `#25914` sharp asymptotic `Filter.Eventually` `Negligible` reduction step for salted
VES unforgeability reusing `AIROM.negligible_of_airom_poly`. -/
public theorem negligible_airom_vesUnforge_of_cdh_le
    {F G₀ G₁ Gₜ Salt M : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)] [∀ n, Fintype (G₀ n)]
    [∀ n, DecidableEq (G₀ n)]
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)]
    [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {S T : ℕ → ℕ} {eps_cdh : ℕ → ℕ → ℝ≥0}
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n)
    (g₀ : ∀ n, G₀ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, VesUnforgeAdversary (G₀ n) (G₁ n) (Salt n) (M n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hT : PolynomiallyBounded T)
    (hSD : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hEps : ∀ d, Negligible (eps_cdh d))
    (hCdh : ∀ d, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
      ∀ (O : BitFixingOracle (Salt n × (G₁ n × M n)) (G₀ n) P) (σ : BitString (S n)),
        (Game.succProbability
          (vesUnforgeCDHGame (F := F n) (g₀ n) (g₁ n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_cdh d n : ℝ)) :
    Negligible fun n => Game.succProbability (vesUnforgeGame (pair n) (g₀ n) (g₁ n) (A n)) := by
  let ε : ℕ → ℕ → ℝ≥0 := fun d n =>
    ((2 : ℝ≥0) ^ n)⁻¹ + (T n : ℝ≥0) * eps_cdh d n
  refine negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := ε) (c := 1)
    (by fun_prop) (fun n => Nat.succ_pos (T n)) hSD
    (fun d => by
      have hd := hEps d
      have h1 : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by negligible
      exact h1.add (hd.polynomiallyBounded_mul hT))
    (fun d => by
      filter_upwards [hG, hCdh d] with n hGn hCn hS0
      have hG_inv : 1 / (Fintype.card (G₀ n) : ℝ) ≤ (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) := by
        rw [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, ← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hGn)
      have h0 := airom_vesUnforge_eq_zero_le (pair n) (g₀ n) (g₁ n) (hpair n)
        (A n) (hA n) hCn hS0
      simp only [ε, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
      linarith)
    (fun d => by
      filter_upwards [hG, hCdh d] with n hGn hCn _hS1
      set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega))
        (Nat.succ_pos (T n))
      have hG_inv : 1 / (Fintype.card (G₀ n) : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hGn)
      have hbase := airom_vesUnforge_le_of_cdh_le (pair n) (g₀ n) (g₁ n) (hpair n)
        (A n) (hA n) hP1 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hCn
      have herr : (P : ℝ) / (Fintype.card (Salt n) : ℝ) + 1 / (Fintype.card (G₀ n) : ℝ) +
          (T n : ℝ) * (eps_cdh d n : ℝ) ≤ (P : ℝ) / (Fintype.card (Salt n) : ℝ) + (ε d n : ℝ) := by
        dsimp [ε]
        push_cast
        linarith
      have hstep := exp_airom_poly_step (S := S n) (T := T n) (d := d) (n := n)
        (NNReal.coe_le_coe.mpr (Game.succProbability_le_one _))
        (by positivity : 0 ≤ (P : ℝ) / (Fintype.card (Salt n) : ℝ) + (ε d n : ℝ))
        (hbase.trans (add_le_add (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le) le_rfl))
      simpa only [NNReal.coe_one, one_mul, NNReal.coe_natCast] using hstep)

/-- Conditional `#25914` sharp asymptotic `Filter.Eventually` `Negligible` reduction step for salted
VES opacity reusing `AIROM.negligible_of_airom_poly`. -/
public theorem negligible_airom_vesOpacity_of_extract_le
    {F G₀ G₁ Gₜ Salt M : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)] [∀ n, Fintype (G₀ n)]
    [∀ n, DecidableEq (G₀ n)]
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)]
    [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, DecidableEq (M n)]
    {S T : ℕ → ℕ} {eps_ext : ℕ → ℕ → ℝ≥0}
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n)
    (g₀ : ∀ n, G₀ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, VesOpacityAdversary (G₀ n) (G₁ n) (Salt n) (M n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hT : PolynomiallyBounded T)
    (hSD : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hEps : ∀ d, Negligible (eps_ext d))
    (hExt : ∀ d, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
      ∀ (O : BitFixingOracle (Salt n × (G₁ n × M n)) (G₀ n) P) (σ : BitString (S n)),
        (Game.succProbability
          (vesOpacityExtractGame (F := F n) (g₀ n) (g₁ n) O ((A n).online σ)) : ℝ) ≤
          (eps_ext d n : ℝ)) :
    Negligible fun n => Game.succProbability (vesOpacityGame (pair n) (g₀ n) (g₁ n) (A n)) := by
  refine negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := eps_ext) (c := 1)
    (by fun_prop) (fun n => Nat.succ_pos (T n)) hSD hEps
    (fun d => by
      filter_upwards [hExt d] with n hEn hS0
      simpa only [NNReal.coe_one, one_mul] using
        airom_vesOpacity_eq_zero_le (pair n) (g₀ n) (g₁ n) (hpair n) (A n) hEn hS0)
    (fun d => by
      filter_upwards [hExt d] with n hEn _hS1
      set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega))
        (Nat.succ_pos (T n))
      have hbase := airom_vesOpacity_le_of_extract_le (pair n) (g₀ n) (g₁ n) (hpair n)
        (A n) (hA n) hP1 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hEn
      have hstep := exp_airom_poly_step (S := S n) (T := T n) (d := d) (n := n)
        (NNReal.coe_le_coe.mpr (Game.succProbability_le_one _))
        (by positivity : 0 ≤ (P : ℝ) / (Fintype.card (Salt n) : ℝ) + (eps_ext d n : ℝ)) hbase
      simpa only [NNReal.coe_one, one_mul, NNReal.coe_natCast] using hstep)

end Asymptotic

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig
