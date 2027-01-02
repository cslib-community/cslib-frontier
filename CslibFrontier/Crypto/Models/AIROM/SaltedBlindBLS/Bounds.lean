/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.ZeroQuery
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Blind BLS

Lifts the `(P, T)`-`BF-ROM` reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Reduction` through bit-fixing presampling
(`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete `(S, T)`-`AI-ROM` bounds, junk-free
`S = 0` pure-ROM corollaries (via `airomGame_zero_advice_eq_bfromGame`), and sharp
`Filter.Eventually` `Negligible` lifts without unnecessary `2 ^ n <= |Salt n|` or
`2 ^ n <= |G0 n|` hypotheses.

**Scope disclosure (intermediate reduction steps):** Except for the unconditional `T = 0` bounds
(`airom_blindBls_zero_ro_le` and `airom_blindBls_zero_ro_le_two`), these theorems are conditional
reduction steps rather than standalone computational One-More CDH / CDH security theorems: each
assumes a bound directly on `blindBlsOmCdhGame` (general `q`) or `blindBlsCdhGame` (`q = 0`) for
every `P`-bit-fixing oracle `O` and advice string `sigma`, without an adversary efficiency class or
reduction efficiency certificate.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_le_of_omCdh_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_le_two_of_omCdh_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.rom_blindBls_le_of_omCdh_le`: concrete `(S, T)`-`AI-ROM` and
  junk-free `S = 0` pure-ROM bounds conditioned on `blindBlsOmCdhGame`.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_sign_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_sign_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.rom_blindBls_zero_sign_le_of_cdh_le`: concrete `q = 0` bounds
  conditioned on `blindBlsCdhGame`.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_ro_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_ro_le_two`: unconditional `T = 0`
  `AI-ROM` bounds for all `q`.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.negligible_airom_blindBls_of_omCdh_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.negligible_airom_blindBls_zero_sign_of_cdh_le`: sharp
  `Filter.Eventually` `Negligible` lifts requiring only `Negligible ((S n + 1) / |Salt n|)` (plus
  `Negligible (1 / |G0 n|)` for the `q = 0` CDH lift).
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Conditional reduction step (not a standalone computational security theorem): lifts
`bfrom_blindBls_le` through bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming
`hOm` on `blindBlsOmCdhGame`. -/
public theorem airom_blindBls_le_of_omCdh_le {S q T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hOm : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + eps) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (blindBlsExp pair g₀ g₁ q)
    (fun _ hB => isQueryBounded_blindBlsExp pair g₀ g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindBls_le_of_omCdh_le pair g₀ g₁ hpair O (A.online σ)
        (hA.online_bounded σ) (hOm O σ)

/-- Conditional reduction step: specializes `airom_blindBls_le_of_omCdh_le` to the regime
`(S + slack) * ((q + 1) * (T + 1)) <= P`, where the presampling factor is at most `2`. -/
public theorem airom_blindBls_le_two_of_omCdh_le {S q T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) (hA : A.IsQueryBounded T)
    {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hOm : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + eps) + (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T))
    hregime
  have hε : 0 ≤ eps := le_trans (NNReal.coe_nonneg _)
    (hOm ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_blindBls_le_of_omCdh_le pair g₀ g₁ hpair A hA hP hslack hOm).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Junk-Free Pure-ROM (`S = 0`) One-More CDH Corollary.** Without preprocessing advice, no
presampling budget `P` or `slack` appears. -/
public theorem rom_blindBls_le_of_omCdh_le {q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State 0) (hA : A.IsQueryBounded T)
    {eps : ℝ}
    (hOm : (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ q A) : ℝ) ≤ eps := by
  rw [blindBlsGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_blindBls_le_of_omCdh_le (P := 0) pair g₀ g₁ hpair ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0) hOm

/-- Conditional reduction step for `q = 0`: lifts `bfrom_blindBls_zero_sign_le` through bit-fixing
presampling, assuming `hCdh` on the single-target CDH game `blindBlsCdhGame`. -/
public theorem airom_blindBls_zero_sign_le_of_cdh_le {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (blindBlsCdhGame F g₀ g₁ T O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ 0 A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (blindBlsExp pair g₀ g₁ 0)
    (fun _ hB => (isQueryBounded_blindBlsExp pair g₀ g₁ hB).mono (by simp))
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindBls_zero_sign_le_of_cdh_le pair g₀ hg₀ g₁ hpair O (A.online σ)
        (hA.online_bounded σ) (hCdh O σ)

/-- Conditional reduction step for `q = 0`: specializes `airom_blindBls_zero_sign_le_of_cdh_le` to
`(S + slack) * (T + 1) <= P`. -/
public theorem airom_blindBls_zero_sign_le_two_of_cdh_le {S T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) (hA : A.IsQueryBounded T)
    {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (blindBlsCdhGame F g₀ g₁ T O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ 0 A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos T) hregime
  have hε : 0 ≤ eps := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_blindBls_zero_sign_le_of_cdh_le pair g₀ hg₀ g₁ hpair A hA hP hslack hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Junk-Free Pure-ROM (`S = 0`) Single-Target CDH Corollary (`q = 0`).** -/
public theorem rom_blindBls_zero_sign_le_of_cdh_le {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State 0) (hA : A.IsQueryBounded T)
    {eps : ℝ}
    (hCdh : (Game.succProbability (blindBlsCdhGame F g₀ g₁ T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ 0 A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps := by
  rw [blindBlsGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_blindBls_zero_sign_le_of_cdh_le (P := 0) pair g₀ hg₀ g₁ hpair ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0) hCdh

omit [DecidableEq G₀] in
/-- **Unconditional Zero-RO-Query (`T = 0`) `AI-ROM` Bound for All `q`.** Holds without any
One-More CDH or CDH assumption. -/
public theorem airom_blindBls_zero_ro_le {S q P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (blindBlsExp pair g₀ g₁ q)
    (fun _ hB => (isQueryBounded_blindBlsExp pair g₀ g₁ hB).mono (by simp))
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindBls_zero_le pair g₀ g₁ hpair O (hA.online_bounded σ)

omit [DecidableEq G₀] in
/-- Factor-`2` regime form of `airom_blindBls_zero_ro_le`. -/
public theorem airom_blindBls_zero_ro_le_two {S q P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : BlindBlsAdversary G₀ G₁ Salt M State S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (blindBlsGame pair g₀ g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos q) hregime
  exact (airom_blindBls_zero_ro_le pair g₀ g₁ hpair A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

private theorem salt_budget_div_le {S n k saltCard : ℕ} :
    (((S + n + 1) * k : ℕ) : ℝ) / (saltCard : ℝ) ≤
      (((n + 1) * k : ℕ) : ℝ) * (((S + 1 : ℕ) : ℝ) / (saltCard : ℝ)) := by
  have hmul : S + n + 1 ≤ (n + 1) * (S + 1) := by nlinarith
  have hmul' : (((S + n + 1) * k : ℕ) : ℝ) ≤ (((n + 1) * k : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) := by
    calc (((S + n + 1) * k : ℕ) : ℝ)
        ≤ ((((n + 1) * (S + 1)) * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right k hmul
      _ = (((n + 1) * k : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) := by
          push_cast
          ring
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hmul' (Nat.cast_nonneg _)

section Asymptotic

variable {F G₀ G₁ Gₜ Salt M State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
  [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- Sharp asymptotic `Negligible` reduction step for general `q` (One-More CDH): requires only
`PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible ((S n + 1) / |Salt n|)` (NO
`2 ^ n <= |Salt n|` assumption!), `Negligible eps`, and eventual `hA` / `hOm` at
`P n = (S n + n + 1) * ((q n + 1) * (T n + 1))`. -/
public theorem negligible_airom_blindBls_of_omCdh_le {S q T : ℕ → ℕ} {eps : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (heps : Negligible eps)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₀ : ∀ n, G₀ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, BlindBlsAdversary (G₀ n) (G₁ n) (Salt n) (M n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOm : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (G₀ n) ((S n + n + 1) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (blindBlsOmCdhGame (F n) (g₀ n) (g₁ n) (q n) O ((A n).online σ)) ≤
          eps n) :
    Negligible fun n => Game.succProbability (blindBlsGame (pair n) (g₀ n) (g₁ n) (q n) (A n)) := by
  let polyQ : ℕ → ℕ := fun n => (n + 1) * ((q n + 1) * (T n + 1))
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (blindBlsGame (pair n) (g₀ n) (g₁ n) (q n) (A n)) : ℝ) ≤
        2 * ((polyQ n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (eps n : ℝ)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hA, hOm] with n hAn hOmn
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
        (((S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hb := airom_blindBls_le_two_of_omCdh_le (pair n) (g₀ n) (g₁ n) (hpair n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
      fun O σ => NNReal.coe_le_coe.mpr (hOmn O σ)
    have hdiv := salt_budget_div_le (S := S n) (n := n) (k := (q n + 1) * (T n + 1))
      (saltCard := Fintype.card (Salt n))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

/-- Sharp asymptotic `Negligible` reduction step for `q = 0` (single-target CDH): requires only
`PolynomiallyBounded T`, `Negligible ((S n + 1) / |Salt n|)` (NO `2 ^ n <= |Salt n|` assumption!),
`Negligible (1 / |G0 n|)` (NO `2 ^ n <= |G0 n|` assumption!), `Negligible eps`, and eventual
`hA` / `hCdh` at `P n = (S n + n + 1) * (T n + 1)`. -/
public theorem negligible_airom_blindBls_zero_sign_of_cdh_le {S T : ℕ → ℕ} {eps : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hG₀ : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (G₀ n) : ℝ≥0))
    (heps : Negligible eps)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n)
    (g₁ : ∀ n, G₁ n) (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, BlindBlsAdversary (G₀ n) (G₁ n) (Salt n) (M n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (G₀ n) ((S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (blindBlsCdhGame (F n) (g₀ n) (g₁ n) (T n) O ((A n).online σ)) ≤
          eps n) :
    Negligible fun n => Game.succProbability (blindBlsGame (pair n) (g₀ n) (g₁ n) 0 (A n)) := by
  let polyQ : ℕ → ℕ := fun n => (n + 1) * (T n + 1)
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (blindBlsGame (pair n) (g₀ n) (g₁ n) 0 (A n)) : ℝ) ≤
        2 * ((polyQ n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          1 / (Fintype.card (G₀ n) : ℝ) + (T n : ℝ) * (eps n : ℝ)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hA, hCdh] with n hAn hCdhn
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
        (((S n + n + 1) * (T n + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hb := airom_blindBls_zero_sign_le_two_of_cdh_le (pair n) (g₀ n) (hg₀ n) (g₁ n) (hpair n)
      (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
      fun O σ => NNReal.coe_le_coe.mpr (hCdhn O σ)
    have hdiv := salt_budget_div_le (S := S n) (n := n) (k := T n + 1)
      (saltCard := Fintype.card (Salt n))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  simp [smul_eq_mul]

private theorem injective_mul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Injective fun σ : ZMod p => LinearMap.mul (ZMod p) (ZMod p) σ 1 := by
  intro x y h
  simpa using h

/-- Closed `T = 1`, `q = 1` concrete `BF-ROM` witness on `ZMod 257` (`P = 4`, `Salt = BitString 8`,
proving `< 1 / 32`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BitString 8 × Unit) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : BlindBlsOnline (ZMod 257) (ZMod 257) (BitString 8) Unit Unit :=
      fun _ => pure (.forge [((), 0)])
    (Game.succProbability (bfromGame O
      (blindBlsExp (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) (1 : ZMod 257) 1) B) : ℝ) <
      1 / 32 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B
  have h := bfrom_blindBls_le (P := 4) (q := 1) (T := 1) (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (injective_mul_one_zmod 257) O B fun _ => .pure _ 1
  rw [succProbability_blindBlsOmCdhGame_const, ZMod.card 257] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt] at h
  linarith

/-- Closed `T = 1`, `q = 1` concrete `AI-ROM` witness on `ZMod 257` (`S = 4`, `P = 32`,
`slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : BlindBlsAdversary (ZMod 257) (ZMod 257) (BitString 16) Unit Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [((), 0)]) }
    (Game.succProbability (blindBlsGame
      (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) (1 : ZMod 257) 1 A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_blindBls_le_two_of_omCdh_le (S := 4) (q := 1) (T := 1) (P := 32)
    (slack := 4) (eps := 1 / 257) (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (injective_mul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
    fun O σ => (succProbability_blindBlsOmCdhGame_const (ZMod 257) _ _ O () 0).le.trans_eq (by
      rw [ZMod.card 257]
      norm_num)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  linarith

/-- Closed `T = 1`, `q = 0` pure-ROM (`S = 0`) single-target CDH witness on `ZMod 257`
(proving `<= 2 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : BlindBlsAdversary (ZMod 257) (ZMod 257) (BitString 8) Unit Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.forge [((), 0)]) }
    (Game.succProbability (blindBlsGame
      (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) (1 : ZMod 257) 0 A) : ℝ) ≤ 2 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := rom_blindBls_zero_sign_le_of_cdh_le (T := 1) (eps := 1 / 257)
    (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) (bijective_smul_one_zmod 257)
    (1 : ZMod 257) (injective_mul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    ((succProbability_blindBlsCdhGame_const (ZMod 257) Nat.one_pos _ _ _ () 0).le.trans_eq (by
      rw [ZMod.card 257]
      norm_num))
  rw [ZMod.card 257] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` witness for `negligible_airom_blindBls_of_omCdh_le` on
prime-order `ZMod (p n)` with `2 ^ n <= p n`, `Salt n = BitString n`, `S n = n`, `q n = n`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
    let A (n : ℕ) : BlindBlsAdversary (ZMod (p n)) (ZMod (p n)) (BitString n) Unit Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [((), 0)]) }
    Negligible (fun n => Game.succProbability
      (blindBlsGame (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
        (1 : ZMod (p n)) (1 : ZMod (p n)) n (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n := (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hSalt : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have heps : Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_blindBls_of_omCdh_le (T := fun _ => 1) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSalt heps (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n)))
    (fun _ => (1 : ZMod _)) (fun _ => (1 : ZMod _)) (fun n => injective_mul_one_zmod (p n)) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => NNReal.coe_le_coe.mp ?_)
  refine (succProbability_blindBlsOmCdhGame_const (ZMod (p n)) _ _ O () 0).le.trans ?_
  rw [ZMod.card (p n)]
  have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
  push_cast
  gcongr

/-- Closed `T = 1`, `q = 0` asymptotic `Negligible` witness for
`negligible_airom_blindBls_zero_sign_of_cdh_le` on prime-order `ZMod (p n)`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
    let A (n : ℕ) : BlindBlsAdversary (ZMod (p n)) (ZMod (p n)) (BitString n) Unit Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [((), 0)]) }
    Negligible (fun n => Game.succProbability
      (blindBlsGame (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
        (1 : ZMod (p n)) (1 : ZMod (p n)) 0 (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n := (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hSalt : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hG₀ : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      rw [ZMod.card (p n)]
      exact div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hpGe n)
    negligible using hle
  have heps : Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_blindBls_zero_sign_of_cdh_le (T := fun _ => 1)
    (PolynomiallyBounded.const 1) hSalt hG₀ heps
    (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n)))
    (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n))
    (fun _ => (1 : ZMod _)) (fun n => injective_mul_one_zmod (p n)) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => NNReal.coe_le_coe.mp ?_)
  refine (succProbability_blindBlsCdhGame_const (ZMod (p n)) Nat.one_pos _ _ O () 0).le.trans ?_
  rw [ZMod.card (p n)]
  have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
  push_cast
  gcongr

end Cslib.Crypto.AIROM.SaltedBlindBLS
