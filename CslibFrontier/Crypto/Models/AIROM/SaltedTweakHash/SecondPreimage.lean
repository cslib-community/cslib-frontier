/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimageBFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Tweakable Multi-Target Second-Preimage Resistance in the `AI-ROM`

This module lifts the `m`-free `BF-ROM` multi-target second-preimage bounds from
`SaltedTweakHash.SecondPreimageBFROM` to the `(S, T)`-`AI-ROM` via bit-fixing presampling,
provides junk-free pure-ROM `S = 0` corollaries without `P` or `slack`, and proves asymptotic
`Negligible` lifts for polynomially bounded `T`, negligible `S n / (|Salt n| * |X n|)` and
`S n / (|Salt n| * |R n|)`, and negligible `|R n|⁻¹` (plus polynomially bounded `m` when challenge
digests are supplied upfront).
-/

namespace Cslib.Crypto.AIROM.SaltedTweakHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### `AI-ROM` Multi-Target Second-Preimage Bounds -/

section AIROM

variable {Salt Tweak X R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Tweak] [DecidableEq Tweak]
  [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]

/-- **AI-ROM Salted Tweakable Multi-Target Second-Preimage Bound (without digests).**
Valid for all `m, S, T : ℕ`, `1 ≤ P`, and `0 < slack`. Completely free of any `m` factor. -/
public theorem airom_saltedTweakMtSecPreimage_le {m S T P : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R S (Salt × (Fin m → X)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTweakMtSecPreimageGame tw A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedTweakMtSecPreimageGame
  exact airom_to_bfrom_search_of_le (saltedTweakMtSecPreimageExperiment tw)
    (fun _ hB => isQueryBounded_saltedTweakMtSecPreimageExperiment tw hB) A hA hP hslack
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTweakMtSecPreimage_le O htw (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Tweakable Multi-Target Second-Preimage Bound (standard regime
`(S + slack) * (T + 2) ≤ P`).** -/
public theorem airom_saltedTweakMtSecPreimage_le_two {m S T P : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R S (Salt × (Fin m → X)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTweakMtSecPreimageGame tw A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Tweak × X) R P T
        (saltedTweakMtSecPreimageExperiment tw) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card X : ℝ≥0)) +
      (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card R : ℝ≥0)) +
      ((T + 1 : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)
    have hle : bfromMaxSucc (Salt × Tweak × X) R P T
        (saltedTweakMtSecPreimageExperiment tw) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedTweakMtSecPreimage_le O htw B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedTweakMtSecPreimageGame
  exact (airom_to_bfrom_search_two (saltedTweakMtSecPreimageExperiment tw)
    (fun _ hB => isQueryBounded_saltedTweakMtSecPreimageExperiment tw hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-- **Pure-ROM (`S = 0`) Salted Tweakable Multi-Target Second-Preimage Bound (without digests).**
Junk-free corollary with no `P` and no `slack`: `(T + 1) / |R|`. -/
public theorem airom_saltedTweakMtSecPreimage_zero_advice {m T : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R 0 (Salt × (Fin m → X)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedTweakMtSecPreimageGame tw A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  unfold saltedTweakMtSecPreimageGame
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A
    (fun _ => Classical.choice ‹Nonempty R›) Fin.elim0]
  simpa using bfrom_saltedTweakMtSecPreimage_le
    ⟨∅, Nat.zero_le 0, _⟩ htw _ (hA.online_bounded _)

/-- **AI-ROM Salted Tweakable Multi-Target Second-Preimage Bound (with digests supplied).**
Valid for all `m, S, T : ℕ`, `1 ≤ P`, and `0 < slack`. -/
public theorem airom_saltedTweakMtSecPreimageWithDigests_le {m S T P : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R S
      (Salt × (Fin m → X) × (Fin m → R)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTweakMtSecPreimageWithDigestsGame tw A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + m + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedTweakMtSecPreimageWithDigestsGame
  exact airom_to_bfrom_search_of_le (saltedTweakMtSecPreimageWithDigestsExperiment tw)
    (fun _ hB => isQueryBounded_saltedTweakMtSecPreimageWithDigestsExperiment tw hB) A hA hP hslack
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTweakMtSecPreimageWithDigests_le O htw (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Tweakable Multi-Target Second-Preimage Bound (with digests, standard regime
`(S + slack) * (T + m + 1) ≤ P`).** -/
public theorem airom_saltedTweakMtSecPreimageWithDigests_le_two {m S T P : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R S
      (Salt × (Fin m → X) × (Fin m → R)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + m + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTweakMtSecPreimageWithDigestsGame tw A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
            (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Tweak × X) R P T
        (saltedTweakMtSecPreimageWithDigestsExperiment tw) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card X : ℝ≥0)) +
      (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card R : ℝ≥0)) +
      ((T + 1 : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)
    have hle : bfromMaxSucc (Salt × Tweak × X) R P T
        (saltedTweakMtSecPreimageWithDigestsExperiment tw) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedTweakMtSecPreimageWithDigests_le O htw B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedTweakMtSecPreimageWithDigestsGame
  exact (airom_to_bfrom_search_two (saltedTweakMtSecPreimageWithDigestsExperiment tw)
    (fun _ hB => isQueryBounded_saltedTweakMtSecPreimageWithDigestsExperiment tw hB)
    A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-- **Pure-ROM (`S = 0`) Salted Tweakable Multi-Target Second-Preimage Bound (with digests).**
Junk-free corollary with no `P` and no `slack`: `(T + 1) / |R|`. -/
public theorem airom_saltedTweakMtSecPreimageWithDigests_zero_advice {m T : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R 0
      (Salt × (Fin m → X) × (Fin m → R)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedTweakMtSecPreimageWithDigestsGame tw A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  unfold saltedTweakMtSecPreimageWithDigestsGame
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A
    (fun _ => Classical.choice ‹Nonempty R›) Fin.elim0]
  simpa using bfrom_saltedTweakMtSecPreimageWithDigests_le
    ⟨∅, Nat.zero_le 0, _⟩ htw _ (hA.online_bounded _)

end AIROM

/-! ### Asymptotic Multi-Target Second-Preimage Resistance -/

private theorem negligible_of_secPreimage_regime
    {Salt X R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (X n)] [∀ n, Fintype (R n)]
    {S T Texp : ℕ → ℕ} {g : ℕ → Game}
    (hT : PolynomiallyBounded T) (hTexp : PolynomiallyBounded Texp)
    (hSX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hSR : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (hR : Negligible (fun n => (Fintype.card (R n) : ℝ≥0)⁻¹))
    (hzero : ∀ n, S n = 0 →
      (Game.succProbability (g n) : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ))
    (hbound : ∀ n,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * Texp n : ℕ) : ℝ) /
              ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ)) +
            (((S n + (n + 1)) * Texp n : ℕ) : ℝ) /
              ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ)) +
            ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let polyS : ℕ → ℕ := fun n => 2 * (n + 2) * Texp n
  let polyR : ℕ → ℕ := fun n => 2 * (T n + 1)
  have hpolyS : PolynomiallyBounded polyS :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul hTexp
  have hpolyR : PolynomiallyBounded polyR := (PolynomiallyBounded.const 2).mul (hT.add (.const 1))
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))) +
        (polyS n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))) +
        (polyR n : ℝ≥0) * (Fintype.card (R n) : ℝ≥0)⁻¹ + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    (((hSX.polynomiallyBounded_mul hpolyS).add (hSR.polynomiallyBounded_mul hpolyS)).add
      (hR.polynomiallyBounded_mul hpolyR)).add (by negligible)
  refine negligible_of_eventually_le hneg (Filter.Eventually.of_forall fun n => ?_)
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  have hpolyR_eq : 2 * (((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ)) =
      (polyR n : ℝ) * (Fintype.card (R n) : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    dsimp only [polyR]
    push_cast
    ring
  by_cases hS0 : S n = 0
  · have hb := hzero n hS0
    have hnonneg :
        0 ≤ ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ∧
        0 ≤ (polyS n : ℝ) * ((S n : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ))) ∧
        0 ≤ (polyS n : ℝ) * ((S n : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ))) ∧
        0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ :=
      ⟨by positivity, by positivity, by positivity, by positivity⟩
    linarith
  · have hb := hbound n
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hS1 : 1 ≤ S n := Nat.pos_of_ne_zero hS0
    have hscale : 2 * (((S n + (n + 1)) * Texp n : ℕ) : ℝ) ≤ (polyS n : ℝ) * (S n : ℝ) := by
      have hsum : S n + (n + 1) ≤ (n + 2) * S n := by nlinarith
      exact_mod_cast (calc 2 * ((S n + (n + 1)) * Texp n)
          ≤ 2 * (((n + 2) * S n) * Texp n) := by gcongr
        _ = polyS n * S n := by dsimp only [polyS]; ring)
    have hterm (d : ℝ) (hd : 0 ≤ d) :
        2 * ((((S n + (n + 1)) * Texp n : ℕ) : ℝ) / d) ≤ (polyS n : ℝ) * ((S n : ℝ) / d) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hscale hd
    linarith [hterm ((Fintype.card (Salt n) : ℝ) * (Fintype.card (X n) : ℝ)) (by positivity),
      hterm ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ)) (by positivity)]

/-- **Asymptotic `AI-ROM` Salted Tweakable Multi-Target Second-Preimage Resistance.**
Assumes injective tweaks, polynomially bounded `T`, negligible `S n / (|Salt n| * |X n|)` and
`S n / (|Salt n| * |R n|)`, and negligible `|R n|⁻¹`. The target count `m` is unrestricted, and
`|X n|` is constrained only through `S n / (|Salt n| * |X n|)`. -/
public theorem negligible_airom_saltedTweakMtSecPreimage {Salt Tweak X R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {m S T : ℕ → ℕ} {tw : ∀ n, Fin (m n) → Tweak n}
    (htw : ∀ n, Function.Injective (tw n))
    (hT : PolynomiallyBounded T)
    (hSX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hSR : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (hR : Negligible (fun n => (Fintype.card (R n) : ℝ≥0)⁻¹))
    (A : ∀ n, AIROMAdversary (Salt n × Tweak n × X n) (R n) (S n)
      (Salt n × (Fin (m n) → X n)) (Option (Fin (m n) × X n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedTweakMtSecPreimageGame (tw n) (A n))) :=
  negligible_of_secPreimage_regime (Texp := fun n => T n + 2) hT
    (hT.add (.const 2)) hSX hSR hR
    (fun n hs => by
      have hzero : ∀ s (B : AIROMAdversary (Salt n × Tweak n × X n) (R n) s
          (Salt n × (Fin (m n) → X n)) (Option (Fin (m n) × X n))),
          B.IsQueryBounded (T n) → s = 0 →
          (Game.succProbability (saltedTweakMtSecPreimageGame (tw n) B) : ℝ) ≤
            ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) := by
        rintro _ B hB rfl
        exact airom_saltedTweakMtSecPreimage_zero_advice (htw n) B hB
      exact hzero (S n) (A n) (hA n) hs)
    fun n =>
      airom_saltedTweakMtSecPreimage_le_two (htw n) (A n) (hA n)
        (P := (S n + (n + 1)) * (T n + 2)) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
        (le_of_eq (by
          push_cast
          ring))

/-- **Asymptotic `AI-ROM` Salted Tweakable Multi-Target Second-Preimage Resistance (with digests
supplied upfront).** Same hypotheses as `negligible_airom_saltedTweakMtSecPreimage`, plus
polynomially bounded `m`, since supplying the digests costs `m` experiment queries. -/
public theorem negligible_airom_saltedTweakMtSecPreimageWithDigests {Salt Tweak X R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {m S T : ℕ → ℕ} {tw : ∀ n, Fin (m n) → Tweak n}
    (htw : ∀ n, Function.Injective (tw n))
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hSR : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (hR : Negligible (fun n => (Fintype.card (R n) : ℝ≥0)⁻¹))
    (A : ∀ n, AIROMAdversary (Salt n × Tweak n × X n) (R n) (S n)
      (Salt n × (Fin (m n) → X n) × (Fin (m n) → R n)) (Option (Fin (m n) × X n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.succProbability (saltedTweakMtSecPreimageWithDigestsGame (tw n) (A n))) :=
  negligible_of_secPreimage_regime (Texp := fun n => T n + m n + 1) hT
    ((hT.add hm).add (.const 1)) hSX hSR hR
    (fun n hs => by
      have hzero : ∀ s (B : AIROMAdversary (Salt n × Tweak n × X n) (R n) s
          (Salt n × (Fin (m n) → X n) × (Fin (m n) → R n)) (Option (Fin (m n) × X n))),
          B.IsQueryBounded (T n) → s = 0 →
          (Game.succProbability (saltedTweakMtSecPreimageWithDigestsGame (tw n) B) : ℝ) ≤
            ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) := by
        rintro _ B hB rfl
        exact airom_saltedTweakMtSecPreimageWithDigests_zero_advice (htw n) B hB
      exact hzero (S n) (A n) (hA n) hs)
    fun n =>
      airom_saltedTweakMtSecPreimageWithDigests_le_two (htw n) (A n) (hA n)
        (P := (S n + (n + 1)) * (T n + m n + 1)) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
        (le_of_eq (by
          push_cast
          ring))

end Cslib.Crypto.AIROM.SaltedTweakHash
