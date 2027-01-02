/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Soundness
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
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
`Filter.Eventually` `Negligible` soundness lifts (with no redundant `2 ^ n <= |Salt n|` assumption).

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

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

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

/-- **Sharp Asymptotic `AI-ROM` Adaptive Soundness.** Routed through
`airom_saltedOrAdaptiveSoundness_le_two` with no redundant `2 ^ n <= |Salt n|` hypothesis: requires
only `PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`, `Negligible (1 / |F n|)`, and
eventually `IsQueryBounded (T n)`. -/
public theorem negligible_airom_saltedOrAdaptiveSoundness {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hF : Negligible (fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)))
    (g : ∀ n, G n) (A : ∀ n, ORAdaptiveAdversary (Salt n) (G n) (F n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedOrAdaptiveSoundnessGame (g n) (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 1)
  let polyF : ℕ → ℕ := fun n => 2 * (T n + 1)
  have hpolyS : PolynomiallyBounded polyS := by fun_prop
  have hpolyF : PolynomiallyBounded polyF := by fun_prop
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
        (polyF n : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSalt.polynomiallyBounded_mul hpolyS).add (hF.polynomiallyBounded_mul hpolyF)).add
      (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hA] with n hAn
  have hF_term : 2 * (((T n + 1 : ℕ) : ℝ) / (Fintype.card (F n) : ℝ)) =
      (polyF n : ℝ) * ((1 : ℝ) / (Fintype.card (F n) : ℝ)) := by
    dsimp only [polyF]
    push_cast
    ring
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]
  by_cases hS0 : S n = 0
  · have h0 := airom_saltedOrAdaptiveSoundness_of_zero (g n) (A n) hAn hS0
    have hpos : (0 : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) / (Fintype.card (F n) : ℝ) := by positivity
    have hrem1 : (0 : ℝ) ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      positivity
    have hrem2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    linarith
  · have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS0
    have h2 := airom_saltedOrAdaptiveSoundness_le_two (P := (S n + (n + 1)) * (T n + 1))
      (g n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (by push_cast; linarith)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h2
    have hP_le : 2 * (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) ≤ (polyS n : ℝ) * (S n : ℝ) := by
      dsimp only [polyS]
      push_cast
      have hsum : (S n : ℝ) + ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (T n : ℝ) + 1 by positivity]
    have hPsplit :
        2 * ((((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
          (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      rw [← mul_div_assoc, mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    linarith

/-- **Sharp Asymptotic `AI-ROM` Fixed-Statement Soundness.** Requires only
`PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`, `Negligible (1 / |F n|)`, and no redundant
`2 ^ n <= |Salt n|` hypothesis. -/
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
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hpk₀, hpk₁] with n h0 h1
  have heq : saltedOrSoundnessGame (g n) (pk₀ n) (pk₁ n) (A n) =
      saltedOrAdaptiveSoundnessGame (g n) (A' n) := by
    unfold saltedOrSoundnessGame saltedOrAdaptiveSoundnessGame airomGame
      saltedOrSoundnessExp saltedOrAdaptiveSoundnessExp
    refine congrArg ((uniformOracle _ _).bind ·) (funext fun H => ?_)
    dsimp only [A']
    simp [h0, h1]
  rw [heq]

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
