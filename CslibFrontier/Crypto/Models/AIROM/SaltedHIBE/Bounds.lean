/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Adaptive
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.AdaptiveReduction
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.Positivity

/-!
# Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Bounds for Salted HIBE

Lifts the `(P, T)`-`BF-ROM` selective-ID (`Reduction`) and adaptive-ID (`AdaptiveReduction`)
reductions for salted Gentry-Silverberg HIBE through bit-fixing presampling
(`airom_to_bfrom_distinguish_of_le`, `airom_to_bfrom_distinguish_exp_of_le`, and
`airom_sqrt_of_exp_le`) to:

* Concrete `(S, T)`-`AI-ROM` selective-ID and adaptive-ID `IND$-CPA` and left-vs-right `IND-CPA`
  conditional reduction steps.
* Balanced square-root `AI-ROM` forms optimizing `P >= 1`.
* Junk-free `S = 0` pure-ROM specializations with no presampling budget `P` or failure `slack`.

**Scope disclosure (intermediate reduction steps, #25914):** Every positive computational theorem
in this module is conditioned directly on `saltedHibeBDHGame` or `saltedHibeAdaptBDHGame` without
an adversary efficiency class or reduction efficiency certificate; standalone computational BDH
security of salted HIBE remains open.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.ProbOracleComp

private theorem airom_zero_advice_adv_le {D R Salt γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype Salt]
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R 0 γ α) (v₀ : D → R) {bound : ℝ}
    (h : (Game.advantage
        (bfromGame (⟨∅, le_rfl, v₀⟩ : BitFixingOracle D R 0) exp₀ (A.online Fin.elim0))
        (bfromGame (⟨∅, le_rfl, v₀⟩ : BitFixingOracle D R 0) exp₁ (A.online Fin.elim0)) : ℝ) ≤
      ((0 : ℕ) : ℝ) / (Fintype.card Salt : ℝ) + bound) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤ bound := by
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) exp₀ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) exp₁ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

private theorem airom_hibe_sqrt_lift {D R Salt γ α : Type} {S T T_exp : ℕ}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype Salt] [Nonempty Salt]
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (h0 : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp₀ B).IsQueryBounded T_exp)
    (h1 : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T) {slack rest : ℝ} (hslack : 0 < slack)
    (hbf : ∀ (P : ℕ), 1 ≤ P → ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.advantage (bfromGame O exp₀ (A.online σ)) (bfromGame O exp₁ (A.online σ)) : ℝ) ≤
        (P : ℝ) / (Fintype.card Salt : ℝ) + rest) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤
    (1 + 2 * Real.log 2) *
      Real.sqrt (((S : ℝ) + slack) * (T_exp : ℝ) / (Fintype.card Salt : ℝ)) +
      1 / (Fintype.card Salt : ℝ) + rest + (2 : ℝ) ^ (-slack) := by
  refine airom_sqrt_of_exp_le (SK := (Fintype.card Salt : ℝ))
    (num := ((S : ℝ) + slack) * (T_exp : ℝ))
    (rest := rest) (slack := slack) (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
    fun P hP => ?_
  have h := airom_to_bfrom_distinguish_exp_of_le exp₀ exp₁ h0 h1 A hA hP hslack (hbf P hP)
  have harg : Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) =
      Real.log 2 * (((S : ℝ) + slack) * (T_exp : ℝ)) / (P : ℝ) := by ring
  rwa [harg] at h

section ConcreteAIROM

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Id] [DecidableEq Id]

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **`AI-ROM` selective-ID salted HIBE `IND$-CPA`.** -/
public theorem airom_saltedHibeRealRand_le_of_bdh_le {S q T P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_bdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
      (σ : BitString S),
      (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T O (A.online σ)) : ℝ) ≤
        eps_bdh) :
    (Game.advantage (saltedHibeRealGame pair g₁ idStar q A)
      (saltedHibeRandGame pair g₁ idStar q A) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 2) * T : ℕ) : ℝ) * eps_bdh +
      2 * Real.log 2 * ((S : ℝ) + slack) * (hibeExpQueryBound L q T : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedHibeRealExp pair g₁ id idStar q)
    (saltedHibeRandExp pair g₁ idStar q)
    (fun _ hB => isQueryBounded_saltedHibeRealExp pair g₁ id idStar hB)
    (fun _ hB => isQueryBounded_saltedHibeRandExp pair g₁ idStar hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedHibeRealRand_le_of_bdh_le pair g₁ g₂ hg₂ idStar O (A.online σ)
        (hA.online_bounded σ) (hBdh O σ)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **`AI-ROM` selective-ID salted HIBE left-vs-right
`IND-CPA`.** -/
public theorem airom_saltedHibeLR_le_of_bdh_le {S q T P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_bdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
      (σ : BitString S),
      (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T O (A.online σ)) : ℝ) ≤
        eps_bdh) :
    (Game.advantage (saltedHibeLRGame pair g₁ false idStar q A)
      (saltedHibeLRGame pair g₁ true idStar q A) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (((q + 2) * T : ℕ) : ℝ) * eps_bdh +
      2 * Real.log 2 * ((S : ℝ) + slack) * (hibeExpQueryBound L q T : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedHibeLRExp pair g₁ false idStar q)
    (saltedHibeLRExp pair g₁ true idStar q)
    (fun _ hB => isQueryBounded_saltedHibeLRExp pair g₁ false idStar hB)
    (fun _ hB => isQueryBounded_saltedHibeLRExp pair g₁ true idStar hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedHibeLR_le_of_bdh_le pair g₁ g₂ hg₂ idStar O (A.online σ) (hA.online_bounded σ)
        (hBdh O σ)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **balanced square-root `AI-ROM` selective-ID `IND$-CPA`
bound** optimizing `P >= 1` via `airom_sqrt_of_exp_le` whenever `eps_bdh` bounds
`saltedHibeBDHGame` uniformly over `P >= 1`. -/
public theorem airom_saltedHibeRealRand_sqrt_le_of_bdh_le {S q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) {slack eps_bdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (P : ℕ), 1 ≤ P →
      ∀ (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
        (σ : BitString S),
        (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T O (A.online σ)) : ℝ) ≤
          eps_bdh) :
    (Game.advantage (saltedHibeRealGame pair g₁ idStar q A)
      (saltedHibeRandGame pair g₁ idStar q A) : ℝ) ≤
    (1 + 2 * Real.log 2) *
      Real.sqrt (((S : ℝ) + slack) * (hibeExpQueryBound L q T : ℝ) / (Fintype.card Salt : ℝ)) +
      1 / (Fintype.card Salt : ℝ) + (((q + 2) * T : ℕ) : ℝ) * eps_bdh + (2 : ℝ) ^ (-slack) :=
  airom_hibe_sqrt_lift (saltedHibeRealExp pair g₁ id idStar q)
    (saltedHibeRandExp pair g₁ idStar q)
    (fun _ hB => isQueryBounded_saltedHibeRealExp pair g₁ id idStar hB)
    (fun _ hB => isQueryBounded_saltedHibeRandExp pair g₁ idStar hB) A hA hslack fun P hP O σ =>
      bfrom_saltedHibeRealRand_le_of_bdh_le pair g₁ g₂ hg₂ idStar O (A.online σ)
        (hA.online_bounded σ) (hBdh P hP O σ)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **pure-ROM (`S = 0`) selective-ID `IND$-CPA`
specialization** with no `P` or `slack`. -/
public theorem airom_saltedHibeRealRand_zero_le_of_bdh_le {q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen 0)
    (hA : A.IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_bdh) :
    (Game.advantage (saltedHibeRealGame pair g₁ idStar q A)
      (saltedHibeRandGame pair g₁ idStar q A) : ℝ) ≤
    (((q + 2) * T : ℕ) : ℝ) * eps_bdh :=
  airom_zero_advice_adv_le _ _ A (fun _ => (0, fun _ => false))
    (bfrom_saltedHibeRealRand_le_of_bdh_le pair g₁ g₂ hg₂ idStar
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
      hBdh)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **pure-ROM (`S = 0`) selective-ID left-vs-right
`IND-CPA` specialization** without `P`/`slack`. -/
public theorem airom_saltedHibeLR_zero_le_of_bdh_le {q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (A : SaltedHibeAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen 0)
    (hA : A.IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_bdh) :
    (Game.advantage (saltedHibeLRGame pair g₁ false idStar q A)
      (saltedHibeLRGame pair g₁ true idStar q A) : ℝ) ≤
    2 * (((q + 2) * T : ℕ) : ℝ) * eps_bdh :=
  airom_zero_advice_adv_le _ _ A (fun _ => (0, fun _ => false))
    (bfrom_saltedHibeLR_le_of_bdh_le pair g₁ g₂ hg₂ idStar
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
      hBdh)

variable [Nonempty Id]

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeAdaptBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **`AI-ROM` adaptive-ID salted HIBE `IND$-CPA`.** -/
public theorem airom_saltedHibeAdaptRealRand_le_of_bdh_le {S q T P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_bdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
      (σ : BitString S),
      (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T O (A.online σ)) : ℝ) ≤
        eps_bdh) :
    (Game.advantage (saltedHibeAdaptRealGame pair g₁ q A)
      (saltedHibeAdaptRandGame pair g₁ q A) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh +
      2 * Real.log 2 * ((S : ℝ) + slack) * (hibeExpQueryBound L q T : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedHibeAdaptRealExp pair g₁ id q)
    (saltedHibeAdaptRandExp pair g₁ q)
    (fun _ hB => isQueryBounded_saltedHibeAdaptRealExp pair g₁ id hB)
    (fun _ hB => isQueryBounded_saltedHibeAdaptRandExp pair g₁ hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedHibeAdaptRealRand_le_of_bdh_le pair g₁ g₂ hg₂ O (A.online σ)
        (hA.online_bounded σ) (hBdh O σ)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeAdaptBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **`AI-ROM` adaptive-ID salted HIBE left-vs-right
`IND-CPA`.** -/
public theorem airom_saltedHibeAdaptLR_le_of_bdh_le {S q T P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_bdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
      (σ : BitString S),
      (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T O (A.online σ)) : ℝ) ≤
        eps_bdh) :
    (Game.advantage (saltedHibeAdaptLRGame pair g₁ false q A)
      (saltedHibeAdaptLRGame pair g₁ true q A) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) +
      2 * ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh +
      2 * Real.log 2 * ((S : ℝ) + slack) * (hibeExpQueryBound L q T : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedHibeAdaptLRExp pair g₁ false q)
    (saltedHibeAdaptLRExp pair g₁ true q)
    (fun _ hB => isQueryBounded_saltedHibeAdaptLRExp pair g₁ false hB)
    (fun _ hB => isQueryBounded_saltedHibeAdaptLRExp pair g₁ true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedHibeAdaptLR_le_of_bdh_le pair g₁ g₂ hg₂ O (A.online σ) (hA.online_bounded σ)
        (hBdh O σ)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeAdaptBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **balanced square-root `AI-ROM` adaptive-ID `IND$-CPA`
bound** optimizing `P >= 1` via `airom_sqrt_of_exp_le`. -/
public theorem airom_saltedHibeAdaptRealRand_sqrt_le_of_bdh_le {S q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) {slack eps_bdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (P : ℕ), 1 ≤ P →
      ∀ (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
        (σ : BitString S),
        (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T O (A.online σ)) : ℝ) ≤
          eps_bdh) :
    (Game.advantage (saltedHibeAdaptRealGame pair g₁ q A)
      (saltedHibeAdaptRandGame pair g₁ q A) : ℝ) ≤
    (1 + 2 * Real.log 2) *
      Real.sqrt (((S : ℝ) + slack) * (hibeExpQueryBound L q T : ℝ) / (Fintype.card Salt : ℝ)) +
      1 / (Fintype.card Salt : ℝ) +
      ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh + (2 : ℝ) ^ (-slack) :=
  airom_hibe_sqrt_lift (saltedHibeAdaptRealExp pair g₁ id q)
    (saltedHibeAdaptRandExp pair g₁ q)
    (fun _ hB => isQueryBounded_saltedHibeAdaptRealExp pair g₁ id hB)
    (fun _ hB => isQueryBounded_saltedHibeAdaptRandExp pair g₁ hB) A hA hslack fun P hP O σ =>
      bfrom_saltedHibeAdaptRealRand_le_of_bdh_le pair g₁ g₂ hg₂ O (A.online σ)
        (hA.online_bounded σ) (hBdh P hP O σ)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeAdaptBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **pure-ROM (`S = 0`) adaptive-ID `IND$-CPA`
specialization** with no `P` or `slack`. -/
public theorem airom_saltedHibeAdaptRealRand_zero_le_of_bdh_le {q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen 0)
    (hA : A.IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_bdh) :
    (Game.advantage (saltedHibeAdaptRealGame pair g₁ q A)
      (saltedHibeAdaptRandGame pair g₁ q A) : ℝ) ≤
    ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh :=
  airom_zero_advice_adv_le _ _ A (fun _ => (0, fun _ => false))
    (bfrom_saltedHibeAdaptRealRand_le_of_bdh_le pair g₁ g₂ hg₂
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
      hBdh)

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeAdaptBDHGame` without an adversary efficiency class or
reduction efficiency certificate: **pure-ROM (`S = 0`) adaptive-ID left-vs-right
`IND-CPA` specialization** without `P`/`slack`. -/
public theorem airom_saltedHibeAdaptLR_zero_le_of_bdh_le {q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen 0)
    (hA : A.IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_bdh) :
    (Game.advantage (saltedHibeAdaptLRGame pair g₁ false q A)
      (saltedHibeAdaptLRGame pair g₁ true q A) : ℝ) ≤
    2 * ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh :=
  airom_zero_advice_adv_le _ _ A (fun _ => (0, fun _ => false))
    (bfrom_saltedHibeAdaptLR_le_of_bdh_le pair g₁ g₂ hg₂
      ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
      hBdh)

end ConcreteAIROM

end Cslib.Crypto.AIROM.SaltedHIBE
