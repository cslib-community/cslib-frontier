/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.PolyLift
public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Soundness
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Soundness Bounds for Salted OR-Proofs

Lifts the unconditional `(P, T)`-`BF-ROM` adaptive and fixed-statement soundness bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Soundness` through bit-fixing presampling
(`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` and
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`) to concrete `(S, T)`-`AI-ROM` bounds,
junk-free `S = 0` pure-ROM corollaries (via `airomGame_zero_advice_eq_bfromGame`), and sharp
`Filter.Eventually` `Negligible` soundness lifts via `AIROM.PolyLift.negligible_of_airom_poly`
(with no redundant `2 ^ n <= |Salt n|` assumption).

## Main results

* `Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrAdaptiveSoundness_le`,
  `Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrAdaptiveSoundness_le_two`,
  `Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrAdaptiveSoundness_zero_le`: concrete `(S, T)`-
  `AI-ROM` and `S = 0` pure-ROM adaptive soundness bounds.
* `Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrSoundness_le`,
  `Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrSoundness_le_two`,
  `Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrSoundness_zero_le`: concrete `(S, T)`-`AI-ROM`
  and `S = 0` pure-ROM fixed-statement soundness bounds.
* `Cslib.Crypto.AIROM.SaltedORProof.negligible_airom_saltedOrAdaptiveSoundness`,
  `Cslib.Crypto.AIROM.SaltedORProof.negligible_airom_saltedOrSoundness`: sharp `Filter.Eventually`
  `Negligible` soundness lifts requiring only `PolynomiallyBounded T`,
  `Negligible (S n / |Salt n|)`, and `Negligible (1 / |F n|)`.
-/

namespace Cslib.Crypto.AIROM.SaltedORProof

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Soundness Bounds -/

section ConcreteAIROM

variable {F G Salt : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- **Concrete `(S, T)`-`AI-ROM` Adaptive Soundness Bound (general `(P, slack)` form).** -/
public theorem airom_saltedOrAdaptiveSoundness_le {S T P : ℕ} (g : G)
    (A : ORAdaptiveAdversary Salt G F S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedOrAdaptiveSoundnessExp g)
    (fun _ hB => isQueryBounded_saltedOrAdaptiveSoundnessExp g hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedOrAdaptiveSoundness_le O g (A.online σ) (hA.online_bounded σ)

/-- **Concrete `(S, T)`-`AI-ROM` Adaptive Soundness Bound (`(S + slack) * (T + 1) <= P` regime).**
Routed directly through `AIROM.airom_to_bfrom_search_two_of_le`. -/
public theorem airom_saltedOrAdaptiveSoundness_le_two {S T P : ℕ} (g : G)
    (A : ORAdaptiveAdversary Salt G F S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedOrAdaptiveSoundnessExp g)
    (fun _ hB => isQueryBounded_saltedOrAdaptiveSoundnessExp g hB) A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedOrAdaptiveSoundness_le O g (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) Adaptive Soundness Bound.** Junk-free corollary with no presampling budget
`P` or failure `slack`. -/
public theorem airom_saltedOrAdaptiveSoundness_zero_le {T : ℕ} (g : G)
    (A : ORAdaptiveAdversary Salt G F 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [saltedOrAdaptiveSoundnessGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedOrAdaptiveSoundness_le (P := 0) ⟨∅, le_rfl, fun _ => 0⟩ g
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simpa using h

/-- **Concrete `(S, T)`-`AI-ROM` Fixed-Statement Soundness Bound (general `(P, slack)` form).** -/
public theorem airom_saltedOrSoundness_le {S T P : ℕ} {g pk₀ pk₁ : G}
    (hpk₀ : ¬ InSpan (F := F) g pk₀) (hpk₁ : ¬ InSpan (F := F) g pk₁)
    (A : ORAdversary Salt G F S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedOrSoundnessGame g pk₀ pk₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedOrSoundnessExp g pk₀ pk₁)
    (fun _ hB => isQueryBounded_saltedOrSoundnessExp g pk₀ pk₁ hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedOrSoundness_le O hpk₀ hpk₁ (A.online σ) (hA.online_bounded σ)

/-- **Concrete `(S, T)`-`AI-ROM` Fixed-Statement Soundness Bound (`(S + slack) * (T + 1) <= P`
regime).** Routed directly through `AIROM.airom_to_bfrom_search_two_of_le`. -/
public theorem airom_saltedOrSoundness_le_two {S T P : ℕ} {g pk₀ pk₁ : G}
    (hpk₀ : ¬ InSpan (F := F) g pk₀) (hpk₁ : ¬ InSpan (F := F) g pk₁)
    (A : ORAdversary Salt G F S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedOrSoundnessGame g pk₀ pk₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedOrSoundnessExp g pk₀ pk₁)
    (fun _ hB => isQueryBounded_saltedOrSoundnessExp g pk₀ pk₁ hB) A hA hslack hregime
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedOrSoundness_le O hpk₀ hpk₁ (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) Fixed-Statement Soundness Bound.** Junk-free corollary with no presampling
budget `P` or failure `slack`. -/
public theorem airom_saltedOrSoundness_zero_le {T : ℕ} {g pk₀ pk₁ : G}
    (hpk₀ : ¬ InSpan (F := F) g pk₀) (hpk₁ : ¬ InSpan (F := F) g pk₁)
    (A : ORAdversary Salt G F 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedOrSoundnessGame g pk₀ pk₁ A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [saltedOrSoundnessGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedOrSoundness_le (P := 0) ⟨∅, le_rfl, fun _ => 0⟩ hpk₀ hpk₁
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simpa using h

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts via `AIROM.PolyLift` -/

section Asymptotic

private theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1mx : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h1mx hexp_neg
  have hpoly : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀' h1mx]
    nlinarith
  exact hinv.trans hpoly

private theorem linearize_search_presampling {S T P : ℕ} {slack bound gval : ℝ}
    (hslack : 0 < slack) (hbound : 0 ≤ bound)
    (hx_half : Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) ≤ 1 / 2)
    (hg : gval ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
        min 1 bound + (2 : ℝ) ^ (-slack)) :
    gval ≤ bound + 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) := by
  set x : ℝ := Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hmin0 : 0 ≤ min (1 : ℝ) bound := le_min zero_le_one hbound
  have hexp : Real.exp x ≤ 1 + 2 * x := exp_le_one_add_two_mul hx0 hx_half
  have hmul : Real.exp x * min 1 bound ≤ bound + 2 * x := by
    have h1 : Real.exp x * min 1 bound ≤ (1 + 2 * x) * min 1 bound :=
      mul_le_mul_of_nonneg_right hexp hmin0
    have h2 : (1 + 2 * x) * min 1 bound = min 1 bound + 2 * x * min 1 bound := by ring
    have h3 : min (1 : ℝ) bound ≤ bound := min_le_right _ _
    have h4 : 2 * x * min 1 bound ≤ 2 * x := by
      simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) bound) (by linarith)
    linarith
  have h2x : 2 * x = 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) := by
    dsimp only [x]
    ring
  linarith

private theorem poly_ratio_le_half {S T n d : ℕ} (hn : 1 ≤ n) :
    let P : ℕ := (n + 1) ^ (d + 1) * (S + n + 1) * (T + 1)
    Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) ≤ 1 / 2 := by
  intro P
  have hden_ge : (2 : ℝ) ≤ ((n + 1 : ℝ) ^ (d + 1)) := by
    have h1 : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    exact h1.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero d))
  have hcancel :
      Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) =
        Real.log 2 / ((n + 1 : ℝ) ^ (d + 1)) := by
    dsimp only [P]
    push_cast
    have hSn : (S : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
    have hT1 : (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hSn, hT1]
    ring
  rw [hcancel]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  exact (div_le_div_of_nonneg_right hlog (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one zero_lt_two hden_ge)

private theorem airom_saltedOrAdaptiveSoundness_of_zero {F G Salt : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {S T : ℕ} (g : G) (A : ORAdaptiveAdversary Salt G F S) (hA : A.IsQueryBounded T) (hS : S = 0) :
    (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  subst hS
  exact airom_saltedOrAdaptiveSoundness_zero_le g A hA

variable {F G Salt : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]

/-- **Sharp Asymptotic `AI-ROM` Adaptive Soundness.** Routed through `AIROM.PolyLift` with no
redundant `2 ^ n <= |Salt n|` hypothesis: requires only `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)`, `Negligible (1 / |F n|)`, and eventually `IsQueryBounded (T n)`. -/
public theorem negligible_airom_saltedOrAdaptiveSoundness {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hF : Negligible (fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)))
    (g : ∀ n, G n) (A : ∀ n, ORAdaptiveAdversary (Salt n) (G n) (F n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedOrAdaptiveSoundnessGame (g n) (A n))) := by
  have hT1 : PolynomiallyBounded (fun n => T n + 1) := hT.add (.const 1)
  have hε : Negligible (fun n => ((T n + 1 : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) := by
    have heq : (fun n => ((T n + 1 : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) =
        fun n => ((T n + 1 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) := by
      ext n
      rw [mul_one_div]
    rw [heq]
    exact hF.polynomiallyBounded_mul hT1
  refine negligible_of_airom_poly (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0))
    (ε := fun _ n => ((T n + 1 : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (c := 1) hT1 (fun _ => Nat.succ_pos _) hSalt (fun _ => hε) (fun _ => ?_) (fun d => ?_)
  · filter_upwards [hA] with n hAn hS0
    have h0 := airom_saltedOrAdaptiveSoundness_of_zero (g n) (A n) hAn hS0
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_div, NNReal.coe_natCast] using h0
  · filter_upwards [hA, Filter.eventually_ge_atTop 1] with n hAn hn1 _
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
    have hP : 1 ≤ P := Nat.succ_le_of_lt (by positivity)
    have hbf : (Game.succProbability (saltedOrAdaptiveSoundnessGame (g n) (A n)) : ℝ) ≤
        Real.exp (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) / (P : ℝ)) *
          min 1 ((P : ℝ) / (Fintype.card (Salt n) : ℝ) +
            ((T n + 1 : ℕ) : ℝ) / (Fintype.card (F n) : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) :=
      airom_to_bfrom_search_of_le (saltedOrAdaptiveSoundnessExp (g n))
        (fun _ hB => isQueryBounded_saltedOrAdaptiveSoundnessExp (g n) hB) (A n) hAn hP
        (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) fun O σ => by
          refine le_min (Probability.PMF.toReal_apply_le_one _ _) ?_
          simpa only [Game.coe_succProbability] using
            bfrom_saltedOrAdaptiveSoundness_le O (g n) ((A n).online σ) (hAn.online_bounded σ)
    have hlin := linearize_search_presampling (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      (by positivity) (poly_ratio_le_half hn1) hbf
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_div, NNReal.coe_natCast] using hlin

/-- **Sharp Asymptotic `AI-ROM` Fixed-Statement Soundness.** Routed through `AIROM.PolyLift` with
no redundant `2 ^ n <= |Salt n|` hypothesis. -/
public theorem negligible_airom_saltedOrSoundness {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hF : Negligible (fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)))
    (g pk₀ pk₁ : ∀ n, G n)
    (hpk₀ : ∀ᶠ n in Filter.atTop, ¬ InSpan (F := F n) (g n) (pk₀ n))
    (hpk₁ : ∀ᶠ n in Filter.atTop, ¬ InSpan (F := F n) (g n) (pk₁ n))
    (A : ∀ n, ORAdversary (Salt n) (G n) (F n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.succProbability (saltedOrSoundnessGame (g n) (pk₀ n) (pk₁ n) (A n))) := by
  let A' : ∀ n, ORAdaptiveAdversary (Salt n) (G n) (F n) (S n) := fun n =>
    { preprocess := (A n).preprocess
      online := fun σ a => (A n).online σ a >>= fun π => pure (pk₀ n, pk₁ n, π) }
  have hA' : ∀ᶠ n in Filter.atTop, (A' n).IsQueryBounded (T n) :=
    hA.mono fun n hAn => AIROMAdversary.isQueryBounded_of_forall fun σ a =>
      ((hAn.online_bounded σ a).bind fun π => .pure (pk₀ n, pk₁ n, π) 0).mono (by omega)
  have hneg := negligible_airom_saltedOrAdaptiveSoundness hT hSalt hF g A' hA'
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg k, hpk₀, hpk₁] with n hle h0 h1
  have heq : saltedOrSoundnessGame (g n) (pk₀ n) (pk₁ n) (A n) =
      saltedOrAdaptiveSoundnessGame (g n) (A' n) := by
    unfold saltedOrSoundnessGame saltedOrAdaptiveSoundnessGame airomGame
      saltedOrSoundnessExp saltedOrAdaptiveSoundnessExp
    refine congrArg ((uniformOracle _ _).bind ·) (funext fun H => ?_)
    dsimp only [A']
    simp [h0, h1]
  rw [heq]
  exact hle

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem not_inSpan_snd_zmod (p : ℕ) [Fact p.Prime] :
    ¬ InSpan (F := ZMod p) ((1 : ZMod p), (0 : ZMod p)) ((0 : ZMod p), (1 : ZMod p)) := by
  rintro ⟨sk, hsk⟩
  have h2 := congrArg Prod.snd hsk
  simp at h2

/-- Closed `T = 1` concrete `BF-ROM` witness on `ZMod 257 x ZMod 257` (`Salt = BitString 8`,
`P = 4`, `T = 1`, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let g : ZMod 257 × ZMod 257 := (1, 0)
    let O : BitFixingOracle (BitString 8 × ORHashInput (ZMod 257 × ZMod 257)) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : ORAdaptiveOnline (BitString 8) (ZMod 257 × ZMod 257) (ZMod 257) := fun a => do
      let q : ORHashInput (ZMod 257 × ZMod 257) := ⟨(0, 1), (0, 1), 0, 0⟩
      let c ← ProbOracleComp.query (a, q)
      return ((0, 1), (0, 1), ⟨0, 0, c, 0, 0, 0⟩)
    (Game.succProbability (bfromGame O (saltedOrAdaptiveSoundnessExp g) B) : ℝ) < 1 / 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro g O B
  have hB : ∀ a, (B a).IsQueryBounded 1 := fun a =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := bfrom_saltedOrAdaptiveSoundness_le O g B hB
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  rw [hSalt, hZ] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` witness on `ZMod 257 x ZMod 257` (`Salt = BitString 12`,
`S = 4`, `T = 1`, `P = 16`, `slack = 4`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let g : ZMod 257 × ZMod 257 := (1, 0)
    let A : ORAdaptiveAdversary (BitString 12) (ZMod 257 × ZMod 257) (ZMod 257) 4 :=
      { preprocess := fun _ _ => false
        online := fun _ a => do
          let q : ORHashInput (ZMod 257 × ZMod 257) := ⟨(0, 1), (0, 1), 0, 0⟩
          let c ← ProbOracleComp.query (a, q)
          return ((0, 1), (0, 1), ⟨0, 0, c, 0, 0, 0⟩) }
    (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro g A
  have h := airom_saltedOrAdaptiveSoundness_le_two (S := 4) (T := 1) (P := 16) (slack := 4) g A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0) (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hZ, h2pow] at h
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on `ZMod 257 x ZMod 257` (proving `<= 2 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let g : ZMod 257 × ZMod 257 := (1, 0)
    let A : ORAdversary Unit (ZMod 257 × ZMod 257) (ZMod 257) 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ a => do
          let q : ORHashInput (ZMod 257 × ZMod 257) := ⟨(0, 1), (0, 1), 0, 0⟩
          let c ← ProbOracleComp.query (a, q)
          return ⟨0, 0, c, 0, 0, 0⟩ }
    (Game.succProbability (saltedOrSoundnessGame g ((0 : ZMod 257), (1 : ZMod 257))
      ((0 : ZMod 257), (1 : ZMod 257)) A) : ℝ) ≤ 2 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro g A
  have h := airom_saltedOrSoundness_zero_le (T := 1) (not_inSpan_snd_zmod 257)
    (not_inSpan_snd_zmod 257) A (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
  rw [ZMod.card 257] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedOrSoundness` over a prime-order family `ZMod (p n)` with `2 ^ n <= p n`,
`Salt n = BitString n`, `S n = n`, and `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
    let A (n : ℕ) : ORAdversary (BitString n) (ZMod (p n) × ZMod (p n)) (ZMod (p n)) n :=
      { preprocess := fun _ _ => false
        online := fun _ a => do
          let q : ORHashInput (ZMod (p n) × ZMod (p n)) := ⟨(0, 1), (0, 1), 0, 0⟩
          let c ← ProbOracleComp.query (a, q)
          return ⟨0, 0, c, 0, 0, 0⟩ }
    Negligible (fun n => Game.succProbability (saltedOrSoundnessGame
      ((1 : ZMod (p n)), (0 : ZMod (p n))) ((0 : ZMod (p n)), (1 : ZMod (p n)))
      ((0 : ZMod (p n)), (1 : ZMod (p n))) (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hSalt : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hF : Negligible (fun n => (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      rw [ZMod.card (p n)]
      have hge : (2 : ℝ≥0) ^ n ≤ (p n : ℝ≥0) := by exact_mod_cast hpGe n
      gcongr
    negligible using hle
  exact negligible_airom_saltedOrSoundness (PolynomiallyBounded.const 1) hSalt hF
    (fun _ => (1, 0)) (fun _ => (0, 1)) (fun _ => (0, 1))
    (.of_forall fun n => not_inSpan_snd_zmod (p n))
    (.of_forall fun n => not_inSpan_snd_zmod (p n)) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)

end Cslib.Crypto.AIROM.SaltedORProof
