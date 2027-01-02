/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Reduction
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.Negligible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted BDOP04 PEKS

Lifts the concrete `(P, T)`-`BF-ROM` BDOP04 PEKS reductions of
`CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Reduction` to `(S, T)`-`AI-ROM` adversaries via
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_exp_of_le`:

* Unconditional `T = 0` `AI-ROM` bounds (`airom_saltedPEKSRealIdeal_zero_queries_le`,
  `airom_saltedPEKSLR_zero_queries_le`) requiring no bijectivity assumption on `k |-> k * g`.
* Concrete `(S, T)`-`AI-ROM` `IND$-CKA` and left-vs-right `IND-CKA` reduction steps
  (`airom_saltedPEKSRealIdeal_le_of_bdh_le`, `airom_saltedPEKSLR_le_of_bdh_le`) for every
  `1 <= P` and `0 < slack`.
* Junk-free `S = 0` pure-ROM corollaries (`airom_saltedPEKSRealIdeal_zero_advice_le_of_bdh_le`,
  `airom_saltedPEKSLR_zero_advice_le_of_bdh_le`) with zero presampling or slack overhead.
* Single balanced presampling budget `saltedPEKSBalancedBudget` and sharp `Filter.Eventually`
  `Negligible` lifts (`negligible_airom_saltedPEKSRealIdeal_of_bdh_le`,
  `negligible_airom_saltedPEKSLR_of_bdh_le`) requiring only `PolynomiallyBounded q`,
  `PolynomiallyBounded T`, `Negligible (fun n => (S n + 1) / |Salt n|)`, and a negligible BDH
  bound at the single balanced budget `saltedPEKSBalancedBudget`.
* Closed `T = 1` concrete, pure-ROM, asymptotic `Negligible`, and positive-success game witnesses
  covering `saltedPEKSBDHGame` and `saltedPEKSHitGame`.

**Scope disclosure (tracking issue #25914):** The `AI-ROM` and `Negligible` theorems below are
intermediate reduction steps rather than standalone computational security theorems. Their `hBdh`
hypotheses directly bound the proof-built target game `saltedPEKSBDHGame` for computationally
unbounded `AIROMAdversary` without an adversary efficiency class or reduction efficiency
certificate.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Reduction Steps -/

section ConcreteAIROM

variable {F G₁ Gₜ Salt W Tag State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

/-- **Unconditional Zero-RO-Query (`T = 0`) `AI-ROM` `IND$-CKA` Bound.** Requires no bijectivity
assumption on `k |-> k * g`. -/
public theorem airom_saltedPEKSRealIdeal_zero_queries_le {S q P : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag W State S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPEKSRealGame pair g q A)
      (saltedPEKSIdealGame (F := F) (Gₜ := Gₜ) g q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((q + 2 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [saltedPEKSRealGame, saltedPEKSIdealGame, zero_add, mul_one] using
    airom_to_bfrom_distinguish_exp_of_le (saltedPEKSRealExp pair g q)
      (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q)
      (fun _ hB => isQueryBounded_saltedPEKSRealExp pair g hB)
      (fun _ hB => isQueryBounded_saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g hB)
      A hA hP hslack fun O σ =>
        bfrom_saltedPEKSRealIdeal_zero_queries_le O pair g (hA.online_bounded σ)

/-- **Unconditional Zero-RO-Query (`T = 0`) `AI-ROM` Left-vs-Right `IND-CKA` Bound.** Charges
`P / |Salt|` once and requires no bijectivity assumption on `k |-> k * g`. -/
public theorem airom_saltedPEKSLR_zero_queries_le {S q P : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag (W × W) State S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPEKSLRGame pair g false q A)
      (saltedPEKSLRGame pair g true q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((q + 2 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [saltedPEKSLRGame, zero_add, mul_one] using
    airom_to_bfrom_distinguish_exp_of_le (saltedPEKSLRExp pair g false q)
      (saltedPEKSLRExp pair g true q)
      (fun _ hB => isQueryBounded_saltedPEKSLRExp pair g false hB)
      (fun _ hB => isQueryBounded_saltedPEKSLRExp pair g true hB)
      A hA hP hslack fun O σ =>
        bfrom_saltedPEKSLR_zero_queries_le O pair g (hA.online_bounded σ)

/-- **Concrete `(S, T)`-`AI-ROM` Salted BDOP04 PEKS `IND$-CKA` Reduction Step.**
Valid for all `1 <= P` and `0 < slack`.

**Scope disclosure (tracking issue #25914):** Intermediate reduction step, not a standalone
computational security theorem; `hBdh` directly bounds `saltedPEKSBDHGame` for computationally
unbounded `AIROMAdversary` without an efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedPEKSRealIdeal_le_of_bdh_le {S q T P : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag W State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
      (σ : BitString S),
      (Game.succProbability
        (saltedPEKSBDHGame pair g (fun wStar w => decide (w = wStar)) q T O (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedPEKSRealGame pair g q A)
      (saltedPEKSIdealGame (F := F) (Gₜ := Gₜ) g q A) : ℝ) ≤
      ((P : ℝ) / (Fintype.card Salt : ℝ) +
          ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * (T + 1) : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedPEKSRealExp pair g q)
    (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q)
    (fun _ hB => isQueryBounded_saltedPEKSRealExp pair g hB)
    (fun _ hB => isQueryBounded_saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g hB)
    A hA hP hslack fun O σ => by
      have h1 := bfrom_saltedPEKSRealIdeal_le (q := q) O pair hg (A.online σ) (hA.online_bounded σ)
      have h2 := mul_le_mul_of_nonneg_left (hBdh O σ)
        (Nat.cast_nonneg (((q + 2) * T + 1) * ((q + 2) * T)))
      linarith

/-- **Concrete `(S, T)`-`AI-ROM` Salted BDOP04 PEKS Left-vs-Right `IND-CKA` Reduction Step.**
Charges `P / |Salt|` once across left and right experiments for every `1 <= P` and `0 < slack`.

**Scope disclosure (tracking issue #25914):** Intermediate reduction step, not a standalone
computational security theorem; `hBdh` directly bounds `saltedPEKSBDHGame` for computationally
unbounded `AIROMAdversary` without an efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedPEKSLR_le_of_bdh_le {S q T P : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag (W × W) State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
      (σ : BitString S),
      (Game.succProbability (saltedPEKSBDHGame pair g
        (fun p w => decide (w = p.1 ∨ w = p.2)) q T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedPEKSLRGame pair g false q A)
      (saltedPEKSLRGame pair g true q A) : ℝ) ≤
      ((P : ℝ) / (Fintype.card Salt : ℝ) +
          2 * ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * (T + 1) : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedPEKSLRExp pair g false q)
    (saltedPEKSLRExp pair g true q)
    (fun _ hB => isQueryBounded_saltedPEKSLRExp pair g false hB)
    (fun _ hB => isQueryBounded_saltedPEKSLRExp pair g true hB)
    A hA hP hslack fun O σ => by
      have h1 := bfrom_saltedPEKSLR_le (q := q) O pair hg (A.online σ) (hA.online_bounded σ)
      have h2 := mul_le_mul_of_nonneg_left (hBdh O σ)
        (by positivity : (0 : ℝ) ≤ 2 * ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ))
      linarith

/-- **Junk-Free Pure-ROM (`S = 0`) `IND$-CKA` Reduction Step.** Zero presampling or slack terms.

**Scope disclosure (tracking issue #25914):** Intermediate reduction step without an adversary
efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedPEKSRealIdeal_zero_advice_le_of_bdh_le {q T : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag W State 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hBdh : ∀ (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) 0)
      (σ : BitString 0),
      (Game.succProbability
        (saltedPEKSBDHGame pair g (fun wStar w => decide (w = wStar)) q T O (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedPEKSRealGame pair g q A)
      (saltedPEKSIdealGame (F := F) (Gₜ := Gₜ) g q A) : ℝ) ≤
      ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) * ε := by
  let v₀ : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag :=
    fun _ => (0, Classical.arbitrary Tag)
  let O₀ : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) 0 :=
    ⟨∅, Nat.zero_le 0, v₀⟩
  let σ₀ : BitString 0 := fun _ => false
  rw [saltedPEKSRealGame, saltedPEKSIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ σ₀,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ σ₀]
  have h1 := bfrom_saltedPEKSRealIdeal_le (q := q) O₀ pair hg (A.online σ₀) (hA.online_bounded σ₀)
  have h2 := mul_le_mul_of_nonneg_left (hBdh O₀ σ₀)
    (Nat.cast_nonneg (((q + 2) * T + 1) * ((q + 2) * T)))
  simpa using h1.trans (add_le_add le_rfl h2)

/-- **Junk-Free Pure-ROM (`S = 0`) Left-vs-Right `IND-CKA` Reduction Step.** Zero presampling or
slack terms.

**Scope disclosure (tracking issue #25914):** Intermediate reduction step without an adversary
efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedPEKSLR_zero_advice_le_of_bdh_le {q T : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag (W × W) State 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hBdh : ∀ (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) 0)
      (σ : BitString 0),
      (Game.succProbability (saltedPEKSBDHGame pair g
        (fun p w => decide (w = p.1 ∨ w = p.2)) q T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedPEKSLRGame pair g false q A)
      (saltedPEKSLRGame pair g true q A) : ℝ) ≤
      2 * ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) * ε := by
  let v₀ : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag :=
    fun _ => (0, Classical.arbitrary Tag)
  let O₀ : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) 0 :=
    ⟨∅, Nat.zero_le 0, v₀⟩
  let σ₀ : BitString 0 := fun _ => false
  rw [saltedPEKSLRGame, saltedPEKSLRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ σ₀,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ σ₀]
  have h1 := bfrom_saltedPEKSLR_le (q := q) O₀ pair hg (A.online σ₀) (hA.online_bounded σ₀)
  have h2 := mul_le_mul_of_nonneg_left (hBdh O₀ σ₀)
    (by positivity : (0 : ℝ) ≤ 2 * ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ))
  simpa using h1.trans (add_le_add le_rfl h2)

end ConcreteAIROM

/-! ### Balanced Presampling Budget and Asymptotic `Negligible` Lifts -/

/-- Single balanced presampling budget
`P* = max 1 (ceil (sqrt ((S + n + 1) * ((q + 2) * (T + 1)) * saltCard)))` balancing `P / saltCard`
against `2 * (1 - exp(-log 2 * (S + n + 1) * ((q + 2) * (T + 1)) / P))`. -/
@[expose] public noncomputable def saltedPEKSBalancedBudget (S q T saltCard n : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.sqrt (((S + (n + 1)) * ((q + 2) * (T + 1)) * saltCard : ℕ) : ℝ)))

private theorem balanced_exp_bound_le {S q T saltCard n : ℕ} {adv rest : ℝ}
    (hsalt : 0 < saltCard)
    (hbd : let P := saltedPEKSBalancedBudget S q T saltCard n
      adv ≤ ((P : ℝ) / (saltCard : ℝ) + rest) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          (((q + 2) * (T + 1) : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt ((((n + 1) * ((q + 2) * (T + 1)) : ℕ) : ℝ) *
        (((S + 1 : ℕ) : ℝ) / (saltCard : ℝ))) +
      (((S + 1 : ℕ) : ℝ) / (saltCard : ℝ)) + rest + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P := saltedPEKSBalancedBudget S q T saltCard n
  set num : ℝ := ((S + (n + 1) : ℕ) : ℝ) * (((q + 2) * (T + 1) : ℕ) : ℝ)
  have hsalt_pos : (0 : ℝ) < (saltCard : ℝ) := Nat.cast_pos.mpr hsalt
  have hnum_pos : 0 < num := by dsimp only [num]; positivity
  have hcast : ((((S + (n + 1)) * ((q + 2) * (T + 1)) * saltCard : ℕ) : ℝ)) =
      num * (saltCard : ℝ) := by dsimp only [num]; push_cast; ring
  have hP_ge : Real.sqrt (num * (saltCard : ℝ)) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by rw [← hcast]; exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * (saltCard : ℝ)) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * (saltCard : ℝ))) : ℝ) by
      simp [P, saltedPEKSBalancedBudget, hcast]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * (saltCard : ℝ))])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have ht1 : (P : ℝ) / (saltCard : ℝ) ≤ Real.sqrt (num / (saltCard : ℝ)) + 1 / (saltCard : ℝ) := by
    refine (div_le_div_of_nonneg_right hP_le hsalt_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    field_simp [(Real.sqrt_pos.mpr hsalt_pos).ne', hsalt_pos.ne']
    rw [mul_add, mul_left_comm, Real.mul_self_sqrt hsalt_pos.le, mul_one]
  have hlin : 1 - Real.exp (-(Real.log 2 * num / (P : ℝ))) ≤ Real.log 2 * num / (P : ℝ) := by
    linarith [Real.add_one_le_exp (-(Real.log 2 * num / (P : ℝ)))]
  have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / (saltCard : ℝ)) :=
    (div_le_div_of_nonneg_left hnum_pos.le (Real.sqrt_pos.mpr (mul_pos hnum_pos hsalt_pos))
      hP_ge).trans_eq <| by
      rw [Real.sqrt_mul hnum_pos.le, Real.sqrt_div hnum_pos.le]
      field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hsalt_pos).ne']
      rw [Real.sq_sqrt hnum_pos.le]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2 : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnum_le : num / (saltCard : ℝ) ≤
      ((((n + 1) * ((q + 2) * (T + 1)) : ℕ) : ℝ)) * (((S + 1 : ℕ) : ℝ) / (saltCard : ℝ)) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hsalt_pos.le
    dsimp only [num]
    exact_mod_cast (Nat.mul_le_mul_right ((q + 2) * (T + 1))
      (by nlinarith : S + (n + 1) ≤ (n + 1) * (S + 1))).trans_eq (by ring)
  have h1s : 1 / (saltCard : ℝ) ≤ ((S + 1 : ℕ) : ℝ) / (saltCard : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le S)) hsalt_pos.le
  have hbd' := hbd
  dsimp only at hbd'
  rw [show Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 2) * (T + 1) : ℕ) : ℝ) / (P : ℝ) =
      Real.log 2 * num / (P : ℝ) by dsimp only [num]; push_cast; ring,
    Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd'
  have ht2 : 2 * (Real.log 2 * num / (P : ℝ)) ≤
      2 * Real.log 2 * Real.sqrt (num / (saltCard : ℝ)) := by
    rw [show 2 * (Real.log 2 * num / (P : ℝ)) = 2 * Real.log 2 * (num / (P : ℝ)) by ring]
    gcongr
  have hsqrt_le : (1 + 2 * Real.log 2) * Real.sqrt (num / (saltCard : ℝ)) ≤
      3 * Real.sqrt ((((n + 1) * ((q + 2) * (T + 1)) : ℕ) : ℝ) *
        (((S + 1 : ℕ) : ℝ) / (saltCard : ℝ))) :=
    mul_le_mul hlog2 (Real.sqrt_le_sqrt hnum_le) (Real.sqrt_nonneg _) (by norm_num)
  linarith

private theorem negligible_of_balanced_airom {S q T saltCard : ℕ → ℕ}
    {adv eps_bdh : ℕ → ℝ≥0} {c : ℕ}
    (hsalt : ∀ n, 0 < saltCard n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (saltCard n : ℝ≥0))
    (hEps : Negligible eps_bdh)
    (hev : ∀ᶠ n in Filter.atTop,
      let P := saltedPEKSBalancedBudget (S n) (q n) (T n) (saltCard n) n
      (adv n : ℝ) ≤ ((P : ℝ) / (saltCard n : ℝ) +
          ((c * (((q n + 2) * T n + 1) * ((q n + 2) * T n)) : ℕ) : ℝ) * (eps_bdh n : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          (((q n + 2) * (T n + 1) : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  let poly1 : ℕ → ℕ := fun n => (n + 1) * ((q n + 2) * (T n + 1))
  let poly2 : ℕ → ℕ := fun n => c * (((q n + 2) * T n + 1) * ((q n + 2) * T n))
  have hpoly1 : PolynomiallyBounded poly1 := by fun_prop
  have hpoly2 : PolynomiallyBounded poly2 := by fun_prop
  let ub : ℕ → ℝ≥0 := fun n =>
    3 * NNReal.sqrt ((poly1 n : ℝ≥0) * (((S n + 1 : ℕ) : ℝ≥0) / (saltCard n : ℝ≥0))) +
      (((S n + 1 : ℕ) : ℝ≥0) / (saltCard n : ℝ≥0)) +
      (poly2 n : ℝ≥0) * eps_bdh n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hub : Negligible ub := by
    have h1 : Negligible fun n =>
        NNReal.sqrt ((poly1 n : ℝ≥0) * (((S n + 1 : ℕ) : ℝ≥0) / (saltCard n : ℝ≥0))) :=
      (hSalt.polynomiallyBounded_mul hpoly1).sqrt
    have h1' : Negligible fun n =>
        3 * NNReal.sqrt ((poly1 n : ℝ≥0) * (((S n + 1 : ℕ) : ℝ≥0) / (saltCard n : ℝ≥0))) := by
      simpa only [Nat.cast_ofNat] using h1.polynomiallyBounded_mul (PolynomiallyBounded.const 3)
    have h3 : Negligible fun n => (poly2 n : ℝ≥0) * eps_bdh n :=
      hEps.polynomiallyBounded_mul hpoly2
    have h4 : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by negligible
    exact ((h1'.add hSalt).add h3).add h4
  refine negligible_of_eventually_le hub ?_
  filter_upwards [hev] with n hn
  have hstep := balanced_exp_bound_le (hsalt n) hn
  have hsq (x : ℝ≥0) : (NNReal.sqrt x : ℝ) = Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]
  apply NNReal.coe_le_coe.mp
  simpa only [ub, poly1, poly2, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, hsq] using hstep

section Asymptotic

variable {F G₁ Gₜ Salt W Tag State : ℕ → Type} {S q T : ℕ → ℕ}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)]
  [∀ n, Fintype (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
  [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]

/-- **Asymptotic `AI-ROM` Salted BDOP04 PEKS `IND$-CKA` Reduction Lift** at the single balanced
budget `saltedPEKSBalancedBudget (S n) (q n) (T n) (Fintype.card (Salt n)) n`.

**Scope disclosure (tracking issue #25914):** Intermediate reduction lift rather than a standalone
computational security theorem; `hBdh` directly bounds `saltedPEKSBDHGame` for computationally
unbounded `AIROMAdversary` without an efficiency class or reduction efficiency certificate. -/
public theorem negligible_airom_saltedPEKSRealIdeal_of_bdh_le
    (pair : ∀ n, G₁ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n)
    {g : ∀ n, G₁ n} (hg : ∀ n, Function.Bijective fun k : F n => k • g n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {eps_bdh : ℕ → ℝ≥0} (hEps : Negligible eps_bdh)
    (A : ∀ n, SaltedPEKSAdversary (Salt n) (G₁ n) (Gₜ n) (W n) (Tag n) (W n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPEKSDomain (Salt n) (W n) (Gₜ n))
          (SaltedPEKSOut (G₁ n) (Tag n))
          (saltedPEKSBalancedBudget (S n) (q n) (T n) (Fintype.card (Salt n)) n))
        (σ : BitString (S n)),
        (Game.succProbability (saltedPEKSBDHGame (pair n) (g n)
          (fun wStar w => decide (w = wStar)) (q n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_bdh n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedPEKSRealGame (pair n) (g n) (q n) (A n))
        (saltedPEKSIdealGame (F := F n) (Gₜ := Gₜ n) (g n) (q n) (A n)) := by
  refine negligible_of_balanced_airom (c := 1) (fun n => Fintype.card_pos) hq hT hSalt hEps ?_
  filter_upwards [hA, hBdh] with n hAn hBdhn
  have hP : 1 ≤ saltedPEKSBalancedBudget (S n) (q n) (T n) (Fintype.card (Salt n)) n :=
    le_max_left 1 _
  simpa only [one_mul] using
    airom_saltedPEKSRealIdeal_le_of_bdh_le (pair n) (hg n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn

/-- **Asymptotic `AI-ROM` Salted BDOP04 PEKS Left-vs-Right `IND-CKA` Reduction Lift** at the single
balanced budget `saltedPEKSBalancedBudget (S n) (q n) (T n) (Fintype.card (Salt n)) n`.

**Scope disclosure (tracking issue #25914):** Intermediate reduction lift rather than a standalone
computational security theorem; `hBdh` directly bounds `saltedPEKSBDHGame` for computationally
unbounded `AIROMAdversary` without an efficiency class or reduction efficiency certificate. -/
public theorem negligible_airom_saltedPEKSLR_of_bdh_le
    (pair : ∀ n, G₁ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n)
    {g : ∀ n, G₁ n} (hg : ∀ n, Function.Bijective fun k : F n => k • g n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {eps_bdh : ℕ → ℝ≥0} (hEps : Negligible eps_bdh)
    (A : ∀ n, SaltedPEKSAdversary (Salt n) (G₁ n) (Gₜ n) (W n) (Tag n)
      (W n × W n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPEKSDomain (Salt n) (W n) (Gₜ n))
          (SaltedPEKSOut (G₁ n) (Tag n))
          (saltedPEKSBalancedBudget (S n) (q n) (T n) (Fintype.card (Salt n)) n))
        (σ : BitString (S n)),
        (Game.succProbability (saltedPEKSBDHGame (pair n) (g n)
          (fun p w => decide (w = p.1 ∨ w = p.2)) (q n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_bdh n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedPEKSLRGame (pair n) (g n) false (q n) (A n))
        (saltedPEKSLRGame (pair n) (g n) true (q n) (A n)) := by
  refine negligible_of_balanced_airom (c := 2) (fun n => Fintype.card_pos) hq hT hSalt hEps ?_
  filter_upwards [hA, hBdh] with n hAn hBdhn
  have hP : 1 ≤ saltedPEKSBalancedBudget (S n) (q n) (T n) (Fintype.card (Salt n)) n :=
    le_max_left 1 _
  have h := airom_saltedPEKSLR_le_of_bdh_le (pair n) (hg n) (A n) hAn hP
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity and Game Witnesses -/

section Witnesses

private lemma zmod_smul_one_bijective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Bijective (fun k : ZMod p => k • (1 : ZMod p)) := by
  simp

private lemma zmod_mul_one_injective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Injective (fun x : ZMod p => LinearMap.mul (ZMod p) (ZMod p) x (1 : ZMod p)) := by
  intro x y h
  simpa using h

private def singleQueryAdv {Salt F Req : Type} [Zero F] (S : ℕ) :
    SaltedPEKSAdversary Salt F F Bool Bool Req Unit S where
  preprocess _ := fun _ => false
  online _ c := ProbOracleComp.query (c.1, Sum.inr (0 : F)) >>= fun _ => pure (.guess false)

private lemma isQueryBounded_singleQueryAdv {Salt F Req : Type} [Zero F] (S : ℕ) :
    (singleQueryAdv (Salt := Salt) (F := F) (Req := Req) S).IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [singleQueryAdv]
    exact ((IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt Bool F =>
      SaltedPEKSOut F Bool) (c.1, Sum.inr (0 : F))).bind fun _ => .pure _ 0).mono (by omega)

/-- Closed positive-success witness for `saltedPEKSBDHGame` on `ZMod 257`: `= 1 / 514 > 0`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedPEKSDomain (BitString 32) Bool (ZMod 257))
        (SaltedPEKSOut (ZMod 257) Bool) 1 := ⟨∅, Nat.zero_le 1, fun _ => (0, false)⟩
    let A := singleQueryAdv (Salt := BitString 32) (F := ZMod 257) (Req := Bool) 1
    (Game.succProbability (saltedPEKSBDHGame (LinearMap.mul (ZMod 257) (ZMod 257))
      (1 : ZMod 257) (fun wStar w => decide (w = wStar)) 0 1 O
      (A.online fun _ => false)) : ℝ) = 1 / 514 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O A
  have h := succProbability_saltedPEKSBDHGame_singleQuery (F := ZMod 257) (G₁ := ZMod 257)
    (Gₜ := ZMod 257) (Salt := BitString 32) (W := Bool) (Tag := Bool) (Req := Bool) (State := Unit)
    (P := 1) (q := 0) (T := 1) (by omega) (zmod_mul_one_injective 257)
    (fun wStar w => decide (w = wStar)) O
  dsimp only [A, singleQueryAdv]
  simpa only [ZMod.card, Nat.cast_ofNat] using h.trans (by norm_num)

/-- Closed `T = 1` concrete `BF-ROM`, pure-ROM (`S = 0`), and `AI-ROM` (`S = 1`) non-vacuity
witnesses (`< 1`) for `IND$-CKA` and left-vs-right `IND-CKA` on `ZMod 257`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let pair := LinearMap.mul (ZMod 257) (ZMod 257)
    let A0 := singleQueryAdv (Salt := BitString 32) (F := ZMod 257) (Req := Bool) 0
    let A0LR := singleQueryAdv (Salt := BitString 32) (F := ZMod 257) (Req := Bool × Bool) 0
    let A1 := singleQueryAdv (Salt := BitString 32) (F := ZMod 257) (Req := Bool) 1
    let A1LR := singleQueryAdv (Salt := BitString 32) (F := ZMod 257) (Req := Bool × Bool) 1
    (Game.advantage (saltedPEKSRealGame pair (1 : ZMod 257) 0 A0)
      (saltedPEKSIdealGame (F := ZMod 257) (Gₜ := ZMod 257) (1 : ZMod 257) 0 A0) : ℝ) < 1 ∧
    (Game.advantage (saltedPEKSLRGame pair (1 : ZMod 257) false 0 A0LR)
      (saltedPEKSLRGame pair (1 : ZMod 257) true 0 A0LR) : ℝ) < 1 ∧
    (Game.advantage (saltedPEKSRealGame pair (1 : ZMod 257) 0 A1)
      (saltedPEKSIdealGame (F := ZMod 257) (Gₜ := ZMod 257) (1 : ZMod 257) 0 A1) : ℝ) < 1 ∧
    (Game.advantage (saltedPEKSLRGame pair (1 : ZMod 257) false 0 A1LR)
      (saltedPEKSLRGame pair (1 : ZMod 257) true 0 A1LR) : ℝ) < 1 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro pair A0 A0LR A1 A1LR
  have hbdh {S P : ℕ} {Req : Type} (forbid : Req → Bool → Bool)
      (O : BitFixingOracle (SaltedPEKSDomain (BitString 32) Bool (ZMod 257))
        (SaltedPEKSOut (ZMod 257) Bool) P) (σ : BitString S) :
      (Game.succProbability (saltedPEKSBDHGame pair (1 : ZMod 257) forbid 0 1 O
        ((singleQueryAdv (Salt := BitString 32) (F := ZMod 257) (Req := Req) S).online σ)) : ℝ) ≤
        1 / 514 := by
    have h := succProbability_saltedPEKSBDHGame_singleQuery (F := ZMod 257) (G₁ := ZMod 257)
      (Gₜ := ZMod 257) (Salt := BitString 32) (W := Bool) (Tag := Bool) (Req := Req) (State := Unit)
      (P := P) (q := 0) (T := 1) (by omega) (zmod_mul_one_injective 257) forbid O
    dsimp only [singleQueryAdv]
    exact le_of_eq (by simpa only [ZMod.card, Nat.cast_ofNat] using h.trans (by norm_num))
  have h0 := airom_saltedPEKSRealIdeal_zero_advice_le_of_bdh_le pair (zmod_smul_one_bijective 257)
    A0 (isQueryBounded_singleQueryAdv 0) (fun O σ => hbdh _ O σ)
  have h0LR := airom_saltedPEKSLR_zero_advice_le_of_bdh_le pair (zmod_smul_one_bijective 257)
    A0LR (isQueryBounded_singleQueryAdv 0) (fun O σ => hbdh _ O σ)
  have h1 := airom_saltedPEKSRealIdeal_le_of_bdh_le pair (zmod_smul_one_bijective 257)
    A1 (isQueryBounded_singleQueryAdv 1) (P := 2 ^ 16) (by omega) (slack := 4)
    (by norm_num) (fun O σ => hbdh _ O σ)
  have h1LR := airom_saltedPEKSLR_le_of_bdh_le pair (zmod_smul_one_bijective 257)
    A1LR (isQueryBounded_singleQueryAdv 1) (P := 2 ^ 16) (by omega) (slack := 4)
    (by norm_num) (fun O σ => hbdh _ O σ)
  have hexp : 1 - Real.exp (-(Real.log 2 * ((1 : ℝ) + 4) * (((0 + 2) * (1 + 1) : ℕ) : ℝ) /
      ((2 ^ 16 : ℕ) : ℝ))) ≤ 20 / (2 ^ 16 : ℝ) := by
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle := Real.add_one_le_exp (-(Real.log 2 * ((1 : ℝ) + 4) *
      (((0 + 2) * (1 + 1) : ℕ) : ℝ) / ((2 ^ 16 : ℕ) : ℝ)))
    have hmul : Real.log 2 * ((1 : ℝ) + 4) * (((0 + 2) * (1 + 1) : ℕ) : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤
        20 / (2 ^ 16 : ℝ) := by
      push_cast; nlinarith
    linarith
  have hsalt : (Fintype.card (BitString 32) : ℝ) = (2 ^ 32 : ℝ) := by
    simp [BitString]
    norm_num
  have hrpow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]; norm_num
  rw [hsalt, hrpow] at h1 h1LR
  push_cast at h0 h0LR h1 h1LR hexp ⊢
  norm_num at h0 h0LR h1 h1LR hexp
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closed positive-success witness for `saltedPEKSHitGame` on `ZMod 2` (`= 1 / 2 > 0`). -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let A : SaltedPEKSAdversary Unit (ZMod 2) (ZMod 2) Bool Bool Bool Unit 0 :=
      { preprocess := fun _ => fun _ => false
        online := fun _ c =>
          match c with
          | (_, _, none) => pure (.challenge false ())
          | (a, _, some _) =>
            ProbOracleComp.query (a, Sum.inr (0 : ZMod 2)) >>= fun _ => pure (.guess false) }
    (Game.succProbability (saltedPEKSHitGame (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2)
      (fun wStar w => decide (w = wStar)) id 0 A) : ℝ) = 1 / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro A
  have hrun (H : SaltedPEKSDomain Unit Bool (ZMod 2) → SaltedPEKSOut (ZMod 2) Bool) :
      ProbComp.eval ((saltedPEKSHitExp (LinearMap.mul (ZMod 2) (ZMod 2)) (1 : ZMod 2)
        (fun wStar w => decide (w = wStar)) id 0 (A.online fun _ => false)).run fun d =>
          pure (H d)) true =
      PMF.pure (decide ((H ((), Sum.inl false)).1 = (0 : ZMod 2))) true := by
    have hunits (x : (ZMod 2)ˣ) : (x : ZMod 2) = 1 := by
      fin_cases x; rfl
    have hunit (u : Unit) : u = () := rfl
    rw [saltedPEKSHitExp]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    simp_rw [hunit, hunits, PMF.bind_const]
    have htr (tag : Bool) :
        ((simulateState logHandler (saltedPEKSPostLoop (fun wStar w => decide (w = wStar)) ()
          (1 : ZMod 2) (1 : ZMod 2) (A.online fun _ => false) false 0
          (some ((), .inr ⟨1, tag⟩)))).run []).run (fun d => pure (H d)) =
        pure (false, [(((), Sum.inr (0 : ZMod 2)), H ((), Sum.inr 0))]) := by
      simp only [saltedPEKSPostLoop, A, simulateState_bind, simulateState_query, simulateState_pure,
        StateT.run_bind, StateT.run_pure, run_bind, run_pure]
      dsimp only [StateT.run, logHandler]
      simp only [run_bind, run_query, run_pure, pure_bind, List.nil_append]
      exact run_pure _ _
    simp only [saltedPEKSTrackLoop, peksIdealChalTag, A, simulateState_bind, simulateState_sample,
      simulateState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure, run_bind, run_sample,
      run_pure, pure_bind, List.all_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, one_smul, id_eq, LinearMap.mul_apply',
      mul_one]
    dsimp only [A] at htr
    simp_rw [htr]
    simp only [ProbComp.eval_pure, PMF.pure_bind, run_query, List.any_cons, List.any_nil,
      Bool.or_false, Prod.mk.injEq, true_and, Sum.inr.injEq, PMF.bind_const]
    exact congrArg (fun b => PMF.pure b true) (decide_eq_decide.mpr eq_comm)
  rw [Game.coe_succProbability, saltedPEKSHitGame, airomGame, PMF.bind_apply]
  simp_rw [show ∀ H, A.preprocess H = fun _ => false from fun _ => Subsingleton.elim _ _, hrun]
  rw [← PMF.bind_apply]
  have hcoord : (uniformOracle (SaltedPEKSDomain Unit Bool (ZMod 2))
      (SaltedPEKSOut (ZMod 2) Bool)).bind
      (fun H => PMF.pure (decide ((H ((), Sum.inl false)).1 = (0 : ZMod 2)))) =
      (PMF.uniformOfFintype (ZMod 2)).bind fun v => PMF.pure (decide (v = 0)) := by
    rw [uniformOracle, Probability.PMF.bind_uniformOfFintype_pi_eval ((), Sum.inl false)
      (fun p : SaltedPEKSOut (ZMod 2) Bool => PMF.pure (decide (p.1 = 0))),
      ← Probability.PMF.uniformOfFintype_prod_map_fst (α := ZMod 2) (β := Bool), PMF.bind_map]
    rfl
  rw [hcoord, PMF.bind_apply, tsum_eq_single (0 : ZMod 2)]
  · simp [PMF.uniformOfFintype_apply, ZMod.card]
  · intro x hx
    simp [hx]

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for both `IND$-CKA` and
left-vs-right `IND-CKA` over prime fields `ZMod (p n)` with `2 ^ n <= p n`. -/
private example :
    let p : ℕ → ℕ := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose
    haveI : ∀ n, Fact (Nat.Prime (p n)) :=
      fun n => ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
    let pair := fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))
    let A := fun n => singleQueryAdv (Salt := BitString n) (F := ZMod (p n)) (Req := Bool) n
    let ALR := fun n =>
      singleQueryAdv (Salt := BitString n) (F := ZMod (p n)) (Req := Bool × Bool) n
    (Negligible fun n =>
      Game.advantage (saltedPEKSRealGame (pair n) (1 : ZMod (p n)) 0 (A n))
        (saltedPEKSIdealGame (F := ZMod (p n)) (Gₜ := ZMod (p n)) (1 : ZMod (p n)) 0 (A n))) ∧
    (Negligible fun n =>
      Game.advantage (saltedPEKSLRGame (pair n) (1 : ZMod (p n)) false 0 (ALR n))
        (saltedPEKSLRGame (pair n) (1 : ZMod (p n)) true 0 (ALR n))) := by
  intro p pair A ALR
  have hp_ge : ∀ n, 2 ^ n ≤ p n := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose_spec.1
  have : ∀ n, Fact (Nat.Prime (p n)) :=
    fun n => ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
  have hSalt : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hcard (n : ℕ) : (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n := by
      simp [BitString]
    simp_rw [hcard, div_eq_mul_inv]
    have hinv : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by negligible
    simpa only [mul_comm] using
      hinv.polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded (· + 1))
  have hEps : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by negligible
  have hbdh {Req : Type} (forbid : ∀ n, Req → Bool → Bool) :
      ∀ᶠ n in Filter.atTop,
        ∀ (O : BitFixingOracle (SaltedPEKSDomain (BitString n) Bool (ZMod (p n)))
            (SaltedPEKSOut (ZMod (p n)) Bool)
            (saltedPEKSBalancedBudget n 0 1 (Fintype.card (BitString n)) n))
          (σ : BitString n),
          (Game.succProbability (saltedPEKSBDHGame (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
            (1 : ZMod (p n)) (forbid n) 0 1 O
            ((singleQueryAdv (Salt := BitString n) (F := ZMod (p n)) (Req := Req) n).online σ))
            : ℝ) ≤
            (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) := Filter.Eventually.of_forall fun n O _ => by
    have h := succProbability_saltedPEKSBDHGame_singleQuery (F := ZMod (p n)) (G₁ := ZMod (p n))
      (Gₜ := ZMod (p n)) (Salt := BitString n) (W := Bool) (Tag := Bool) (Req := Req)
      (State := Unit) (P := saltedPEKSBalancedBudget n 0 1 (Fintype.card (BitString n)) n)
      (q := 0) (T := 1) (by omega) (zmod_mul_one_injective (p n)) (forbid n) O
    dsimp only [singleQueryAdv]
    rw [h, ZMod.card, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, ← one_div]
    have hle : (2 : ℝ) ^ n ≤ (((0 + 2) * 1 : ℕ) : ℝ) * (p n : ℝ) := by
      have h1 : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hp_ge n
      norm_num; linarith
    exact one_div_le_one_div_of_le (by positivity) hle
  exact ⟨negligible_airom_saltedPEKSRealIdeal_of_bdh_le
      (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun n => zmod_smul_one_bijective (p n))
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1) hSalt hEps
      (fun n => singleQueryAdv n)
      (Filter.Eventually.of_forall fun n => isQueryBounded_singleQueryAdv n) (hbdh _),
    negligible_airom_saltedPEKSLR_of_bdh_le
      (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun n => zmod_smul_one_bijective (p n))
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1) hSalt hEps
      (fun n => singleQueryAdv n)
      (Filter.Eventually.of_forall fun n => isQueryBounded_singleQueryAdv n) (hbdh _)⟩

end Witnesses

end Cslib.Crypto.AIROM.SaltedPEKS
