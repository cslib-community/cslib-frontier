/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Reduction
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Unforgeability Bounds for Salted Anonymous Credentials

Lifts the concrete `(P, T)`-`BF-ROM` reduction (`bfrom_anonCredForge_le_of_coCdh_le`) and the
unconditional zero-RO-query `(P, 0)`-`BF-ROM` bound (`bfrom_anonCredForge_zero_le`) through the
bit-fixing presampling engine (`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`,
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`) to:

* Concrete `(S, T)`-`AI-ROM` conditional reduction steps (`airom_anonCredForge_le_of_coCdh_le`,
  `airom_anonCredForge_le_two_of_coCdh_le`),
* Unconditional zero-RO-query `(S, 0)`-`AI-ROM` bounds (`airom_anonCredForge_zero_ro_le`,
  `airom_anonCredForge_zero_ro_le_two`),
* Junk-free `S = 0` pure-ROM specializations (`rom_anonCredForge_le_of_coCdh_le`,
  `rom_anonCredForge_zero_ro_le`) with no `P`, `slack`, or `|Salt|` terms, and
* A sharp `Filter.Eventually` asymptotic `Negligible` reduction step
  (`negligible_airom_anonCredForge_of_coCdh_le`) requiring only `PolynomiallyBounded q`,
  `PolynomiallyBounded T`, `Negligible ((S n + 1) / |Salt n|)`, `Negligible (1 / |F n|)`, and
  `Negligible eps` (no redundant `2^n <= |Salt n|` hypothesis).

The `T >= 1` theorems are conditional reduction steps (not standalone computational security
theorems): each assumes an upper bound `eps` directly on the proof-built Coron+Forking target
game `anonCredCoCdhGame`, without an adversary efficiency class or concrete pairing-group co-CDH
hardness assumption (tracked in `#25914`). For unrestricted `T >= 1` adversaries, the bit-fixing
budget should also satisfy the nontrivial regime `P < |F|` (so the target game is not already
trivialized by `P` fixed points relative to the field size `|F|`).

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_le_of_coCdh_le`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_le_two_of_coCdh_le`: concrete `(S, T)`-
  `AI-ROM` unforgeability reduction steps.
* `Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_zero_ro_le`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_zero_ro_le_two`: unconditional `T = 0`
  `AI-ROM` unforgeability bounds.
* `Cslib.Crypto.AIROM.SaltedAnonCred.rom_anonCredForge_le_of_coCdh_le`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.rom_anonCredForge_zero_ro_le`: junk-free `S = 0` pure-ROM
  specializations.
* `Cslib.Crypto.AIROM.SaltedAnonCred.negligible_airom_anonCredForge_of_coCdh_le`: sharp
  asymptotic `Negligible` reduction step.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.Probability
open scoped NNReal

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM Bounds -/

section ConcreteAIROM

variable {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]

/-- Conditional `(S, T)`-`AI-ROM` reduction step (not a standalone computational security theorem;
tracked in `#25914`): lifts `bfrom_anonCredForge_le_of_coCdh_le` through bit-fixing presampling
for every `1 <= P` and `0 < slack`, assuming `hCoCdh` on the proof-built target game
`anonCredCoCdhGame` (intended for the nontrivial regime `P < |F|` for unrestricted `T >= 1`
adversaries). -/
public theorem airom_anonCredForge_le_of_coCdh_le {S q T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hCoCdh : ∀ (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
      (σ : BitString S),
      (Game.succProbability (anonCredCoCdhGame pair g₀ (gen_ne_zero_of_bijective hg₀) g₁ q T O
        (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (anonCredForgeGame pair g₁ q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * (3 * (2 * q + 1) : ℝ) * eps)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (anonCredForgeExp pair g₁ q)
    (fun _ hB => isQueryBounded_anonCredForgeExp pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_anonCredForge_le_of_coCdh_le pair g₀ hg₀ g₁ hpair O (hA.online_bounded σ)
        (hCoCdh O σ)

/-- Conditional `(S, T)`-`AI-ROM` reduction step (not a standalone computational security theorem;
tracked in `#25914`): factor-2 regime specialization of `airom_anonCredForge_le_of_coCdh_le` under
`(S + slack) * ((q + 1) * T + q + 2) <= P`, assuming `hCoCdh` on the proof-built target game
`anonCredCoCdhGame` (intended for the nontrivial regime `P < |F|` for unrestricted `T >= 1`
adversaries). -/
public theorem airom_anonCredForge_le_two_of_coCdh_le {S q T P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State S)
    (hA : A.IsQueryBounded T) {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * T + q + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCoCdh : ∀ (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
      (σ : BitString S),
      (Game.succProbability (anonCredCoCdhGame pair g₀ (gen_ne_zero_of_bijective hg₀) g₁ q T O
        (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (anonCredForgeGame pair g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * (3 * (2 * q + 1) : ℝ) * eps)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (anonCredForgeExp pair g₁ q)
    (fun _ hB => isQueryBounded_anonCredForgeExp pair g₁ hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_anonCredForge_le_of_coCdh_le pair g₀ hg₀ g₁ hpair O (hA.online_bounded σ)
        (hCoCdh O σ)

/-- **Unconditional Zero-RO-Query `(S, 0)`-`AI-ROM` Bound.** For every `1 <= P` and `0 < slack`,
every `T = 0` adaptive `q`-issuance forger satisfies the unconditional presampling bound without
any computational hardness assumption. -/
public theorem airom_anonCredForge_zero_ro_le {S q P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (anonCredForgeGame pair g₁ q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (T := 0) (T_exp := q + 2) (anonCredForgeExp pair g₁ q)
    (fun _ hB => by simpa using isQueryBounded_anonCredForgeExp pair g₁ hB) A hA hP hslack
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_anonCredForge_zero_le pair g₁ O (hA.online_bounded σ)

/-- Factor-2 regime specialization of `airom_anonCredForge_zero_ro_le` under
`(S + slack) * (q + 2) <= P`. -/
public theorem airom_anonCredForge_zero_ro_le_two {S q P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((q + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (anonCredForgeGame pair g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (T := 0) (T_exp := q + 2) (anonCredForgeExp pair g₁ q)
    (fun _ hB => by simpa using isQueryBounded_anonCredForgeExp pair g₁ hB) A hA hslack hregime
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_anonCredForge_zero_le pair g₁ O (hA.online_bounded σ)

private theorem rom_anonCredForge_eq_bfrom_zero {q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State 0) :
    anonCredForgeGame pair g₁ q A =
      bfromGame
        (⟨∅, le_rfl, fun _ => Classical.arbitrary (AnonCredOut G₀ F)⟩ :
          BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) 0)
        (anonCredForgeExp pair g₁ q) (A.online fun _ => false) :=
  airomGame_zero_advice_eq_bfromGame (P := 0) (anonCredForgeExp pair g₁ q) A
    (fun _ => Classical.arbitrary (AnonCredOut G₀ F)) (fun _ => false)

/-- Conditional pure-ROM (`S = 0`) reduction step (not a standalone computational security theorem;
tracked in `#25914`): junk-free specialization with zero preprocessing advice where `P`, `slack`,
and `|Salt|` disappear completely, assuming `hCoCdh` on the proof-built target game
`anonCredCoCdhGame` (here `P = 0`, while the adversary remains unrestricted without an efficiency
class). -/
public theorem rom_anonCredForge_le_of_coCdh_le {q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State 0)
    (hA : A.IsQueryBounded T) {eps : ℝ}
    (hCoCdh : ∀ (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) 0)
      (σ : BitString 0),
      (Game.succProbability (anonCredCoCdhGame pair g₀ (gen_ne_zero_of_bijective hg₀) g₁ q T O
        (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (anonCredForgeGame pair g₁ q A) : ℝ) ≤
      (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * (3 * (2 * q + 1) : ℝ) * eps) := by
  rw [rom_anonCredForge_eq_bfrom_zero]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_anonCredForge_le_of_coCdh_le pair g₀ hg₀ g₁ hpair _ (hA.online_bounded _)
      (hCoCdh _ _)

/-- **Junk-Free Pure-ROM (`S = 0`) Unconditional Zero-RO-Query Corollary.** -/
public theorem rom_anonCredForge_zero_ro_le {q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State 0)
    (hA : A.IsQueryBounded 0) :
    (Game.succProbability (anonCredForgeGame pair g₁ q A) : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by
  rw [rom_anonCredForge_eq_bfrom_zero]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_anonCredForge_zero_le (P := 0) (q := q) pair g₁ _ (hA.online_bounded _)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Negligible` Reduction Step -/

section Asymptotic

variable {F G₀ G₁ Gₜ Salt Attr Ctx State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
  [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)] [∀ n, Nontrivial (G₀ n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)]
  [∀ n, Fintype (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Attr n)] [∀ n, DecidableEq (Attr n)]
  [∀ n, Fintype (Ctx n)] [∀ n, DecidableEq (Ctx n)]

/-- Sharp asymptotic `Negligible` reduction step (not a standalone computational security theorem;
tracked in `#25914`): deduces negligible forgery probability from polynomially bounded `q` and `T`,
negligible `(S n + 1) / |Salt n|`, negligible `1 / |F n|`, and an eventual negligible bound `eps`
on `anonCredCoCdhGame` at budget `P n = (S n + n + 1) * ((q n + 1) * T n + q n + 2)` (intended
for the nontrivial regime `P n < |F n|` for unrestricted `T n >= 1` adversaries). -/
public theorem negligible_airom_anonCredForge_of_coCdh_le {S q T : ℕ → ℕ} {eps : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (heps : Negligible eps)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₀ : ∀ n, G₀ n)
    (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, AnonCredForgeAdversary (G₁ n) (Salt n) (Attr n) (Ctx n) (G₀ n) (Gₜ n) (F n)
      (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCoCdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × AnonCredQuery (Attr n) (G₀ n) (Gₜ n) (Ctx n))
          (AnonCredOut (G₀ n) (F n)) ((S n + n + 1) * ((q n + 1) * T n + q n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (anonCredCoCdhGame (pair n) (g₀ n)
          (gen_ne_zero_of_bijective (hg₀ n)) (g₁ n) (q n) (T n) O ((A n).online σ)) ≤ eps n) :
    Negligible fun n => Game.succProbability (anonCredForgeGame (pair n) (g₁ n) (q n) (A n)) := by
  let polyQ : ℕ → ℕ := fun n => (n + 1) * ((q n + 1) * T n + q n + 2)
  let polyF : ℕ → ℕ := fun n => (q n + 1) * T n + 1
  let polySq : ℕ → ℕ := fun n => ((q n + 1) * T n + 1) * (3 * (2 * q n + 1))
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hpolyF : PolynomiallyBounded polyF := by fun_prop
  have hpolySq : PolynomiallyBounded polySq := by fun_prop
  have hsqrtNeg : Negligible fun n => NNReal.sqrt ((polySq n : ℝ≥0) * eps n) :=
    (heps.polynomiallyBounded_mul hpolySq).sqrt
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (anonCredForgeGame (pair n) (g₁ n) (q n) (A n)) : ℝ) ≤
        2 * ((polyQ n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) +
            (polyF n : ℝ) * (1 / (Fintype.card (F n) : ℝ)) +
            (NNReal.sqrt ((polySq n : ℝ≥0) * eps n) : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hA, hCoCdh] with n hAn hCn
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * T n + q n + 2 : ℕ) : ℝ) ≤
        (((S n + n + 1) * ((q n + 1) * T n + q n + 2) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hb := airom_anonCredForge_le_two_of_coCdh_le (pair n) (g₀ n) (hg₀ n) (g₁ n) (hpair n)
      (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
      fun O σ => NNReal.coe_le_coe.mpr (hCn O σ)
    have hmul : S n + n + 1 ≤ (n + 1) * (S n + 1) := by nlinarith
    have hdivS : (((S n + n + 1) * ((q n + 1) * T n + q n + 2) : ℕ) : ℝ) /
        (Fintype.card (Salt n) : ℝ) ≤
        (polyQ n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      have hmul' : (((S n + n + 1) * ((q n + 1) * T n + q n + 2) : ℕ) : ℝ) ≤
          (polyQ n : ℝ) * ((S n + 1 : ℕ) : ℝ) := by
        calc (((S n + n + 1) * ((q n + 1) * T n + q n + 2) : ℕ) : ℝ)
            ≤ ((((n + 1) * (S n + 1)) * ((q n + 1) * T n + q n + 2) : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right _ hmul
          _ = (polyQ n : ℝ) * ((S n + 1 : ℕ) : ℝ) := by
            simp only [polyQ]
            push_cast
            ring
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hmul' (Nat.cast_nonneg _)
    have hdivF : (((q n + 1) * T n + 1 : ℕ) : ℝ) / (Fintype.card (F n) : ℝ) =
        (polyF n : ℝ) * (1 / (Fintype.card (F n) : ℝ)) := by
      simp only [polyF]
      ring
    have hsq : Real.sqrt ((((q n + 1) * T n + 1 : ℕ) : ℝ) * (3 * (2 * q n + 1) : ℝ) *
          (eps n : ℝ)) =
        (NNReal.sqrt ((polySq n : ℝ≥0) * eps n) : ℝ) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (NNReal.coe_nonneg _),
        ← NNReal.coe_pow, NNReal.sq_sqrt]
      simp only [polySq, NNReal.coe_mul, NNReal.coe_natCast]
      push_cast
      ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, hdivF, hsq] at hb
    linarith
  negligible eventually hle

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

/-- Closed `T = 1` concrete non-vacuity witness on `ZMod 257`, `Salt = BitString 16`, `q = 1`,
`S = 4`, `P = 40`, `slack = 4`: simultaneously exercises `bfrom_anonCredForge_le_of_coCdh_le`,
`airom_anonCredForge_le_two_of_coCdh_le` (`<= 1 / 8 < 1`), and `rom_anonCredForge_le_of_coCdh_le`
(`<= 3 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let pair := LinearMap.mul (ZMod 257) (ZMod 257)
    let pf0 : ShowProof (ZMod 257) (ZMod 257) (ZMod 257) := ⟨0, 0, 0, 0, 0, 0, 0⟩
    let A4 : AnonCredForgeAdversary (ZMod 257) (BitString 16) Unit Unit (ZMod 257) (ZMod 257)
        (ZMod 257) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () () pf0) }
    let A0 : AnonCredForgeAdversary (ZMod 257) (BitString 16) Unit Unit (ZMod 257) (ZMod 257)
        (ZMod 257) Unit 0 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () () pf0) }
    (Game.succProbability (anonCredForgeGame pair (1 : ZMod 257) 1 A4) : ℝ) ≤ 1 / 8 ∧
      (Game.succProbability (anonCredForgeGame pair (1 : ZMod 257) 1 A0) : ℝ) ≤ 3 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro pair pf0 A4 A0
  have hg₀ : Function.Bijective fun k : ZMod 257 => k • (1 : ZMod 257) := by simp
  have hpair : Function.Injective fun σ : ZMod 257 => pair σ (1 : ZMod 257) := by
    simp [pair, Function.Injective]
  have hA4 : A4.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1
  have hA0 : A0.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hF : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  constructor
  · have h := airom_anonCredForge_le_two_of_coCdh_le (q := 1) (T := 1) (P := 40) (slack := 4)
      (eps := 0) pair (1 : ZMod 257) hg₀ (1 : ZMod 257) hpair A4 hA4 (by norm_num) (by norm_num)
      fun O σ => by
        simp [show A4.online σ = fun _ => pure (.forge () () pf0) from rfl,
          succProbability_anonCredCoCdhGame_const_eq_zero]
    rw [hSalt, hF, h2pow] at h
    exact h.trans (by norm_num)
  · have h := rom_anonCredForge_le_of_coCdh_le (q := 1) (T := 1) (eps := 0) pair (1 : ZMod 257)
      hg₀ (1 : ZMod 257) hpair A0 hA0 fun O σ => by
        simp [show A0.online σ = fun _ => pure (.forge () () pf0) from rfl,
          succProbability_anonCredCoCdhGame_const_eq_zero]
    rw [hF] at h
    exact h.trans (by norm_num)

/-- Closed `T = 1` asymptotic non-vacuity witness for `negligible_airom_anonCredForge_of_coCdh_le`
on any prime family `p n >= 2 ^ n` with `Salt n = BitString n`, `S n = n`, `q n = n`, `T n = 1`,
and `eps n = 0`. -/
private example (p : ℕ → ℕ) [∀ n, Fact (Nat.Prime (p n))] (hp : ∀ n, 2 ^ n ≤ p n) :
    let pair (n : ℕ) := LinearMap.mul (ZMod (p n)) (ZMod (p n))
    let pf0 (n : ℕ) : ShowProof (ZMod (p n)) (ZMod (p n)) (ZMod (p n)) := ⟨0, 0, 0, 0, 0, 0, 0⟩
    let A (n : ℕ) : AnonCredForgeAdversary (ZMod (p n)) (BitString n) Unit Unit (ZMod (p n))
        (ZMod (p n)) (ZMod (p n)) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () () (pf0 n)) }
    Negligible fun n =>
      Game.succProbability (anonCredForgeGame (pair n) (1 : ZMod (p n)) n (A n)) := by
  intro pair pf0 A
  have hSalt : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      rw [ZMod.card]
      exact div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hp n)
    negligible using hle
  refine negligible_airom_anonCredForge_of_coCdh_le (S := id) (q := id) (T := fun _ => 1)
    (eps := fun _ => 0) (by fun_prop) (by fun_prop) hSalt hF (by negligible) pair
    (fun _ => 1) (fun _ => by simp)
    (fun _ => 1) (fun _ => by simp [pair, Function.Injective]) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => by
      rw [show (A n).online σ = fun _ => pure (.forge () () (pf0 n)) from rfl,
        succProbability_anonCredCoCdhGame_const_eq_zero])

end Cslib.Crypto.AIROM.SaltedAnonCred
