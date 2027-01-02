/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Conditional `AI-ROM`, Pure-ROM, and Asymptotic Bounds for Salted PoP-BLS Multi-Signatures

Lifts the conditional `(P, T)`-`BF-ROM` reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Reduction` through
`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` to concrete `(S, T)`-`AI-ROM` bounds, junk-free
`S = 0` pure-ROM corollaries (via `airomGame_zero_advice_eq_bfromGame`), and sharp
`Filter.Eventually` `Negligible` lifts requiring NO `2 ^ n <= |Salt n|` assumption (splitting
`S n = 0` via the pure-ROM corollary and `1 <= S n` via `P n <= (n + 2) * S n * T_exp n`).

**Scope disclosure (conditional reduction steps, #25914):** These theorems fall short of
standalone computational co-CDH security. Each theorem assumes a bound (`hCdh` / `hCdhBound`)
directly on the trapdoor-free Bellare-Rogaway co-CDH target game
(`saltedBLSPoPCDHGame` / `saltedBLSPoPKoaCDHGame`), without an adversary efficiency class or
reduction efficiency certificate. Standalone computational co-CDH security of salted PoP-BLS
multi-signatures remains open. For `T >= 1`, `hCdh` requires `P < |G0|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoP_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoP_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoP_zero_le_of_cdh_le`: concrete `(S, T)`-`AI-ROM`
  and `S = 0` pure-ROM adaptive `EUF-CMA` reduction steps.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoPKoa_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoPKoa_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoPKoa_zero_le_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` and `S = 0` pure-ROM key-only `EUF-KOA` reduction steps.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.negligible_airom_saltedBLSPoP_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.negligible_airom_saltedBLSPoPKoa_of_cdh_le`: sharp
  `Filter.Eventually` `Negligible` lifts without a `2 ^ n <= |Salt n|` assumption.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private theorem blsExpLogTwoLeTwo {S m P : ℕ} {slack : ℝ} (hslack : 0 < slack) (hm : 0 < m)
    (hregime : ((S : ℝ) + slack) * (m : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (m : ℝ) / (P : ℝ)) ≤ 2 := by
  have hpos : (0 : ℝ) < ((S : ℝ) + slack) * (m : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast hm)
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le hpos hregime
  have hP_nat : 0 < P := by exact_mod_cast hP_pos
  have hratio : ((S : ℝ) + slack) * (m : ℝ) / (P : ℝ) ≤ 1 := (div_le_one hP_pos).mpr hregime
  have hmul : Real.log 2 * ((S : ℝ) + slack) * (m : ℝ) / (P : ℝ) ≤ Real.log 2 := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_of_le_one_right (Real.log_pos one_lt_two).le hratio
  exact ⟨hP_nat, (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log zero_lt_two)⟩

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Reduction Steps -/

section ConcreteAIROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Conditional `(S, T)`-`AI-ROM` adaptive `EUF-CMA` reduction step for salted PoP-BLS (not a
standalone computational co-CDH security theorem; #25914). For `T >= 1`, `hCdh` requires `P < |G0|`.
-/
public theorem airom_saltedBLSPoP_le_of_cdh_le {S k q T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedBLSPoPAdversary M G₁ Salt G₀ State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedBLSPoPGame pair g₁ k q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) + k + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedBLSPoPExp pair g₁ k q)
    (fun _ hB => isQueryBounded_saltedBLSPoPExp pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedBLSPoP_le_of_cdh_le g₀ hg₀ pair g₁ hg₁ hpair O (hA.online_bounded σ)
        (hCdh O σ)

/-- Conditional factor-2 `(S, T)`-`AI-ROM` adaptive `EUF-CMA` reduction step for salted PoP-BLS
under `(S + slack) * ((q + 1) * (T + 1) + k + 1) <= P` (#25914). -/
public theorem airom_saltedBLSPoP_le_two_of_cdh_le {S k q T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedBLSPoPAdversary M G₁ Salt G₀ State S)
    (hA : A.IsQueryBounded T) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) + k + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedBLSPoPGame pair g₁ k q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := blsExpLogTwoLeTwo hslack (Nat.succ_pos _) hregime
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedBLSPoP_le_of_cdh_le g₀ hg₀ pair g₁ hg₁ hpair A hA hP hslack hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Junk-free pure-ROM (`S = 0`) adaptive `EUF-CMA` reduction step for salted PoP-BLS (no `P`,
no `slack`, and no `|Salt|` loss; #25914). -/
public theorem airom_saltedBLSPoP_zero_le_of_cdh_le {k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedBLSPoPAdversary M G₁ Salt G₀ State 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T
      ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedBLSPoPGame pair g₁ k q A) : ℝ) ≤
      (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_cdh := by
  rw [saltedBLSPoPGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedBLSPoP_le_of_cdh_le (P := 0) (k := k) g₀ hg₀ pair g₁ hg₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (hA.online_bounded Fin.elim0) hCdh
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

/-- Conditional `(S, T)`-`AI-ROM` key-only (`EUF-KOA`) reduction step for salted PoP-BLS (#25914).
-/
public theorem airom_saltedBLSPoPKoa_le_of_cdh_le {S k T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedBLSPoPKoaAdversary M G₁ Salt G₀ S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedBLSPoPKoaGame pair g₁ k A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + k + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((2 * T + 1 + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            ((T + 1 : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedBLSPoPKoaExp pair g₁ k)
    (fun _ hB => isQueryBounded_saltedBLSPoPKoaExp pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedBLSPoPKoa_le_of_cdh_le g₀ hg₀ pair g₁ hg₁ hpair O (hA.online_bounded σ)
        (hCdh O σ)

/-- Conditional factor-2 `(S, T)`-`AI-ROM` key-only (`EUF-KOA`) reduction step for salted PoP-BLS
under `(S + slack) * (T + k + 2) <= P` (#25914). -/
public theorem airom_saltedBLSPoPKoa_le_two_of_cdh_le {S k T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedBLSPoPKoaAdversary M G₁ Salt G₀ S)
    (hA : A.IsQueryBounded T) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + k + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedBLSPoPKoaGame pair g₁ k A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((2 * T + 1 + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            ((T + 1 : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := blsExpLogTwoLeTwo hslack (Nat.succ_pos _) hregime
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedBLSPoPKoa_le_of_cdh_le g₀ hg₀ pair g₁ hg₁ hpair A hA hP hslack hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Junk-free pure-ROM (`S = 0`) key-only (`EUF-KOA`) reduction step for salted PoP-BLS (no `P`,
no `slack`, and no `|Salt|` loss; #25914). -/
public theorem airom_saltedBLSPoPKoa_zero_le_of_cdh_le {k T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedBLSPoPKoaAdversary M G₁ Salt G₀ 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ T
      ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedBLSPoPKoaGame pair g₁ k A) : ℝ) ≤
      ((2 * T + 1 + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        ((T + 1 : ℕ) : ℝ) * eps_cdh := by
  rw [saltedBLSPoPKoaGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedBLSPoPKoa_le_of_cdh_le (P := 0) (k := k) g₀ hg₀ pair g₁ hg₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (hA.online_bounded Fin.elim0) hCdh
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts (No `2^n <= |Salt n|`) -/

section Asymptotic

private theorem negligible_of_airom_pop_bound {Salt X : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (X n)]
    {S polyT polyE : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpolyT : PolynomiallyBounded polyT) (hpolyE : PolynomiallyBounded polyE)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hCdh : Negligible eps_cdh)
    (hzero : ∀ᶠ n in Filter.atTop, S n = 0 →
      (Game.succProbability (g n) : ℝ) ≤
        (polyE n : ℝ) / (Fintype.card (X n) : ℝ) + (polyT n : ℝ) * (eps_cdh n : ℝ))
    (hpos : ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * polyT n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          (polyE n : ℝ) / (Fintype.card (X n) : ℝ) + (polyT n : ℝ) * (eps_cdh n : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let polyS : ℕ → ℕ := fun n => (n + 2) * polyT n
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.id.add (.const 2)).mul hpolyT
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyE n : ℝ) / (2 : ℝ) ^ n + (polyT n : ℝ) * (eps_cdh n : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hX, hzero, hpos] with n hXn hz hp
    have hX' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
    have ht2 : (polyE n : ℝ) / (Fintype.card (X n) : ℝ) ≤ (polyE n : ℝ) / (2 : ℝ) ^ n := by gcongr
    by_cases hS : S n = 0
    · have := hz hS
      have hnn1 : 0 ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by positivity
      have hnn2 : 0 ≤ (polyE n : ℝ) / (2 : ℝ) ^ n := by positivity
      have hnn3 : 0 ≤ (polyT n : ℝ) * (eps_cdh n : ℝ) := by positivity
      have hnn4 : 0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
      linarith
    · have hb := hp (Nat.one_le_iff_ne_zero.mpr hS)
      have hP_le : (((S n + (n + 1)) * polyT n : ℕ) : ℝ) ≤ (polyS n : ℝ) * (S n : ℝ) := by
        have hS1 : 1 ≤ S n := Nat.one_le_iff_ne_zero.mpr hS
        have h1 : S n + (n + 1) ≤ (n + 2) * S n := by nlinarith
        have hnat : (S n + (n + 1)) * polyT n ≤ polyS n * S n :=
          calc (S n + (n + 1)) * polyT n
              ≤ ((n + 2) * S n) * polyT n := Nat.mul_le_mul_right _ h1
            _ = polyS n * S n := by dsimp only [polyS]; ring
        exact_mod_cast hnat
      have ht1 : (((S n + (n + 1)) * polyT n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
          (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hP_le (by positivity)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      linarith
  negligible eventually hle

private theorem cdhGame_empty_congr {F G₀ G₁ Salt M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P q T : ℕ}
    (g₀ : G₀) (g₁ : G₁) (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    saltedBLSPoPCDHGame (F := F) g₀ g₁ q T ⟨∅, le_rfl, fun _ => 0⟩ B =
      saltedBLSPoPCDHGame (F := F) g₀ g₁ q T ⟨∅, Nat.zero_le P, fun _ => 0⟩ B := by
  by_cases hT : 0 < T
  · unfold saltedBLSPoPCDHGame
    simp only [hT, ↓reduceIte, BitFixingOracle.toPMF_empty_eq_uniformOracle]
  · simp [saltedBLSPoPCDHGame, hT]

variable {F G₀ G₁ Gₜ Salt M State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
  [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- Sharp asymptotic `Filter.Eventually` `Negligible` reduction step for adaptive `EUF-CMA`
salted PoP-BLS multi-signatures (#25914). Requires NO `2 ^ n <= |Salt n|` assumption. -/
public theorem negligible_airom_saltedBLSPoP_of_cdh_le {S k q T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
    (hk : PolynomiallyBounded k) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hCdh : Negligible eps_cdh)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun c : F n => c • g₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hg₁ : ∀ n, Function.Bijective fun c : F n => c • g₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, SaltedBLSPoPAdversary (M n) (G₁ n) (Salt n) (G₀ n) (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × (M n ⊕ G₁ n)) (G₀ n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1) + k n + 1)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedBLSPoPCDHGame (F := F n) (g₀ n) (g₁ n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.succProbability
      (saltedBLSPoPGame (pair n) (g₁ n) (k n) (q n) (A n))) := by
  let polyT : ℕ → ℕ := fun n => (q n + 1) * (T n + 1) + k n + 1
  let polyE : ℕ → ℕ := fun n => (q n + 1) * (2 * T n + 1) + k n
  have hpolyT : PolynomiallyBounded polyT :=
    (((hq.add (.const 1)).mul (hT.add (.const 1))).add hk).add (.const 1)
  have hpolyE : PolynomiallyBounded polyE :=
    ((hq.add (.const 1)).mul (((PolynomiallyBounded.const 2).mul hT).add (.const 1))).add hk
  refine negligible_of_airom_pop_bound hpolyT hpolyE hSaltS hG₀ hCdh ?_ ?_
  · filter_upwards [hCdhBound] with n hCdhn hS0
    have hstep : ∀ {s : ℕ} (hs : s = 0)
        (An : SaltedBLSPoPAdversary (M n) (G₁ n) (Salt n) (G₀ n) (State n) s),
        An.IsQueryBounded (T n) →
        (∀ (O : BitFixingOracle (Salt n × (M n ⊕ G₁ n)) (G₀ n)
            ((s + (n + 1)) * ((q n + 1) * (T n + 1) + k n + 1)))
          (σ : BitString s),
          (Game.succProbability (saltedBLSPoPCDHGame (F := F n) (g₀ n) (g₁ n) (q n) (T n) O
            (An.online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) →
        (Game.succProbability (saltedBLSPoPGame (pair n) (g₁ n) (k n) (q n) An) : ℝ) ≤
          (polyE n : ℝ) / (Fintype.card (G₀ n) : ℝ) + (polyT n : ℝ) * (eps_cdh n : ℝ) := by
      rintro _ rfl An hAn hCn
      have hc := hCn ⟨∅, Nat.zero_le _, fun _ => 0⟩ Fin.elim0
      rw [← cdhGame_empty_congr] at hc
      have hb := airom_saltedBLSPoP_zero_le_of_cdh_le (k := k n) (g₀ n) (hg₀ n) (pair n) (g₁ n)
        (hg₁ n) (hpair n) An hAn hc
      have ht : (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤ (polyT n : ℝ) := by
        exact_mod_cast (by dsimp only [polyT]; omega : (q n + 1) * (T n + 1) ≤ polyT n)
      have hmul := mul_le_mul_of_nonneg_right ht (NNReal.coe_nonneg (eps_cdh n))
      linarith
    exact hstep hS0 (A n) (hA n) hCdhn
  · filter_upwards [hCdhBound] with n hCdhn _
    have hb := airom_saltedBLSPoP_le_two_of_cdh_le (g₀ n) (hg₀ n) (pair n) (g₁ n) (hg₁ n)
      (hpair n) (A n) (hA n) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      (by push_cast; rfl : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (polyT n : ℝ) ≤
        (((S n + (n + 1)) * polyT n : ℕ) : ℝ)) hCdhn
    have ht : (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤ (polyT n : ℝ) := by
      exact_mod_cast (by dsimp only [polyT]; omega : (q n + 1) * (T n + 1) ≤ polyT n)
    have hmul := mul_le_mul_of_nonneg_right ht (NNReal.coe_nonneg (eps_cdh n))
    linarith

/-- Sharp asymptotic `Filter.Eventually` `Negligible` reduction step for key-only (`EUF-KOA`)
salted PoP-BLS multi-signatures (#25914). Requires NO `2 ^ n <= |Salt n|` assumption. -/
public theorem negligible_airom_saltedBLSPoPKoa_of_cdh_le {S k T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
    (hk : PolynomiallyBounded k) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hCdh : Negligible eps_cdh)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun c : F n => c • g₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hg₁ : ∀ n, Function.Bijective fun c : F n => c • g₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, SaltedBLSPoPKoaAdversary (M n) (G₁ n) (Salt n) (G₀ n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × (M n ⊕ G₁ n)) (G₀ n)
          ((S n + (n + 1)) * (T n + k n + 2)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F n) (g₀ n) (g₁ n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.succProbability
      (saltedBLSPoPKoaGame (pair n) (g₁ n) (k n) (A n))) := by
  let polyT : ℕ → ℕ := fun n => T n + k n + 2
  let polyE : ℕ → ℕ := fun n => 2 * T n + 1 + k n
  have hpolyT : PolynomiallyBounded polyT := (hT.add hk).add (.const 2)
  have hpolyE : PolynomiallyBounded polyE :=
    (((PolynomiallyBounded.const 2).mul hT).add (.const 1)).add hk
  refine negligible_of_airom_pop_bound hpolyT hpolyE hSaltS hG₀ hCdh ?_ ?_
  · filter_upwards [hCdhBound] with n hCdhn hS0
    have hstep : ∀ {s : ℕ} (hs : s = 0)
        (An : SaltedBLSPoPKoaAdversary (M n) (G₁ n) (Salt n) (G₀ n) s),
        An.IsQueryBounded (T n) →
        (∀ (O : BitFixingOracle (Salt n × (M n ⊕ G₁ n)) (G₀ n)
            ((s + (n + 1)) * (T n + k n + 2)))
          (σ : BitString s),
          (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F n) (g₀ n) (g₁ n) (T n) O
            (An.online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) →
        (Game.succProbability (saltedBLSPoPKoaGame (pair n) (g₁ n) (k n) An) : ℝ) ≤
          (polyE n : ℝ) / (Fintype.card (G₀ n) : ℝ) + (polyT n : ℝ) * (eps_cdh n : ℝ) := by
      rintro _ rfl An hAn hCn
      have hc := hCn ⟨∅, Nat.zero_le _, fun _ => 0⟩ Fin.elim0
      rw [saltedBLSPoPKoaCDHGame, ← cdhGame_empty_congr] at hc
      have hb := airom_saltedBLSPoPKoa_zero_le_of_cdh_le (k := k n) (g₀ n) (hg₀ n) (pair n) (g₁ n)
        (hg₁ n) (hpair n) An hAn hc
      have ht : ((T n + 1 : ℕ) : ℝ) ≤ (polyT n : ℝ) := by
        exact_mod_cast (by dsimp only [polyT]; omega : T n + 1 ≤ polyT n)
      have hmul := mul_le_mul_of_nonneg_right ht (NNReal.coe_nonneg (eps_cdh n))
      linarith
    exact hstep hS0 (A n) (hA n) hCdhn
  · filter_upwards [hCdhBound] with n hCdhn _
    have hb := airom_saltedBLSPoPKoa_le_two_of_cdh_le (g₀ n) (hg₀ n) (pair n) (g₁ n) (hg₁ n)
      (hpair n) (A n) (hA n) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      (by push_cast; rfl : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (polyT n : ℝ) ≤
        (((S n + (n + 1)) * polyT n : ℕ) : ℝ)) hCdhn
    have ht : ((T n + 1 : ℕ) : ℝ) ≤ (polyT n : ℝ) := by
      exact_mod_cast (by dsimp only [polyT]; omega : T n + 1 ≤ polyT n)
    have hmul := mul_le_mul_of_nonneg_right ht (NNReal.coe_nonneg (eps_cdh n))
    linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun c : ZMod p => c • (1 : ZMod p) := by
  simp [smul_eq_mul]

private def fieldPair (K : Type) [Field K] : K →ₗ[K] K →ₗ[K] K :=
  LinearMap.mk₂ K (· * ·) add_mul (fun c x y => by simp [smul_eq_mul, mul_assoc])
    mul_add (fun c x y => by simp only [smul_eq_mul]; ring)

private theorem injective_mul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Injective fun σ : ZMod p => fieldPair (ZMod p) σ 1 := by
  intro x y h
  simpa [fieldPair] using h

/-- Closed `T = 1` concrete `BF-ROM` witness on `ZMod 257` (`P = 4`, `k = 1`, `q = 1`, `T = 1`,
`Salt = BitString 8`, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BitString 8 × (Unit ⊕ ZMod 257)) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedBLSPoPOnline Unit (ZMod 257) (BitString 8) (ZMod 257) Unit :=
      fun c => ProbOracleComp.query (c.salt, Sum.inl ()) >>= fun _ =>
        pure (.forge () [c.pk] ⟨fun _ => false, (1 : ZMod 257)⟩ (fun _ => 0))
    (Game.succProbability (bfromGame O
      (saltedBLSPoPExp (fieldPair (ZMod 257)) (1 : ZMod 257) 1 1) B) : ℝ) <
      1 / 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B
  have h := bfrom_saltedBLSPoP_le_of_cdh_le (P := 4) (k := 1) (q := 1) (T := 1)
    (1 : ZMod 257) (bijective_smul_one_zmod 257) (fieldPair (ZMod 257))
    (1 : ZMod 257) (bijective_smul_one_zmod 257) (injective_mul_one_zmod 257) O
    (B := B) (fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    (succProbability_saltedBLSPoPCDHGame_const Nat.one_pos (1 : ZMod 257) (1 : ZMod 257) O ()
      (fun _ => false) one_ne_zero).le
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt, ZMod.card 257] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` witness on `ZMod 257` (`S = 2`, `k = 1`, `q = 1`, `T = 1`,
`P = 36 < 257`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedBLSPoPAdversary Unit (ZMod 257) (BitString 16) (ZMod 257) Unit 2 :=
      { preprocess := fun _ _ => false
        online := fun _ c => ProbOracleComp.query (c.salt, Sum.inl ()) >>= fun _ =>
          pure (.forge () [c.pk] ⟨fun _ => false, (1 : ZMod 257)⟩ (fun _ => 0)) }
    (Game.succProbability
      (saltedBLSPoPGame (fieldPair (ZMod 257)) (1 : ZMod 257) 1 1 A) : ℝ) <
      1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_saltedBLSPoP_le_two_of_cdh_le (S := 2) (k := 1) (q := 1) (T := 1) (P := 36)
    (slack := 4) (eps_cdh := 1 / (4 * 257)) (1 : ZMod 257) (bijective_smul_one_zmod 257)
    (fieldPair (ZMod 257)) (1 : ZMod 257) (bijective_smul_one_zmod 257)
    (injective_mul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_saltedBLSPoPCDHGame_const Nat.one_pos (1 : ZMod 257) (1 : ZMod 257) O
        () (fun _ => false) one_ne_zero).le.trans_eq ?_
      rw [ZMod.card 257]
      norm_num
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, ZMod.card 257, h2pow] at h
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on `ZMod 257` (`k = 1`, `q = 1`, `T = 1`, proving
`<= 8 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedBLSPoPAdversary Unit (ZMod 257) (BitString 8) (ZMod 257) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => ProbOracleComp.query (c.salt, Sum.inl ()) >>= fun _ =>
          pure (.forge () [c.pk] ⟨fun _ => false, (1 : ZMod 257)⟩ (fun _ => 0)) }
    (Game.succProbability
      (saltedBLSPoPGame (fieldPair (ZMod 257)) (1 : ZMod 257) 1 1 A) : ℝ) ≤
      8 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_saltedBLSPoP_zero_le_of_cdh_le (k := 1) (q := 1) (T := 1)
    (eps_cdh := 1 / (4 * 257)) (1 : ZMod 257) (bijective_smul_one_zmod 257)
    (fieldPair (ZMod 257)) (1 : ZMod 257) (bijective_smul_one_zmod 257)
    (injective_mul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    ((succProbability_saltedBLSPoPCDHGame_const Nat.one_pos (1 : ZMod 257) (1 : ZMod 257)
      ⟨∅, le_rfl, fun _ => 0⟩ () (fun _ => false) one_ne_zero).le.trans_eq (by
        rw [ZMod.card 257]
        norm_num))
  rw [ZMod.card 257] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` witness exercising `S n = 0` with `Salt n = Unit`
(demonstrating that no `2 ^ n <= |Salt n|` hypothesis is required). -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let A (n : ℕ) : SaltedBLSPoPAdversary Unit (ZMod (p n)) Unit (ZMod (p n)) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => ProbOracleComp.query (c.salt, Sum.inl ()) >>= fun _ =>
          pure (.forge () [c.pk] ⟨(), (1 : ZMod (p n))⟩ (fun _ => 0)) }
    Negligible (fun n => Game.succProbability
      (saltedBLSPoPGame (fieldPair (ZMod (p n))) (1 : ZMod (p n)) 1 n (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hSaltS : Negligible (fun n : ℕ => ((0 : ℕ) : ℝ≥0) / (Fintype.card Unit : ℝ≥0)) := by
    have hle : ∀ n : ℕ, ((0 : ℕ) : ℝ≥0) / (Fintype.card Unit : ℝ≥0) ≤ 0 := fun _ => by simp
    negligible using hle
  have hCdh : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_saltedBLSPoP_of_cdh_le (S := fun _ => 0) (k := fun _ => 1)
    (q := id) (T := fun _ => 1) (eps_cdh := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n)
    (PolynomiallyBounded.const 1) PolynomiallyBounded.id (PolynomiallyBounded.const 1)
    hSaltS (.of_forall fun n => (ZMod.card (p n)).symm ▸ hpGe n) hCdh
    (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n))
    (fun n => fieldPair (ZMod (p n))) (fun _ => (1 : ZMod _))
    (fun n => bijective_smul_one_zmod (p n)) (fun n => injective_mul_one_zmod (p n)) A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    (.of_forall fun n O σ => by
      refine (succProbability_saltedBLSPoPCDHGame_const Nat.one_pos (1 : ZMod (p n))
        (1 : ZMod (p n)) O () () one_ne_zero).le.trans ?_
      rw [ZMod.card (p n)]
      have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
      have hmul : (p n : ℝ) ≤ (((n + 1) * (1 + 1) : ℕ) : ℝ) * (p n : ℝ) := by
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ (n + 1) * 2))
      push_cast
      gcongr
      exact hge.trans (by simpa using hmul))

end Cslib.Crypto.AIROM.SaltedBLSPoP
