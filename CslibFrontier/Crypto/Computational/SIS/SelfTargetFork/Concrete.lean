/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Zero-Query Guessing Boundary for `SelfTargetMSIS`

Packages the `SelfTargetMSIS` random-oracle game of
`CslibFrontier/Crypto/Computational/SIS/SelfTargetFork.lean` (`[BaiEtAl2021Dilithium]`, §6.1) as
`selfTargetGame`, exposes the deterministic `0`-query adversary `zeroQueryGuessAdversary`, and
proves the unconditional `|C|⁻¹` lower bound refuting any concrete `Game.SuccWithin` bound strictly
below `|C|⁻¹` that admits `zeroQueryGuessAdversary`.

## Main definitions

* `Cslib.Crypto.ModuleSIS.SelfTarget.selfTargetGame`: the `SelfTargetMSIS` ROM experiment
  packaged as a `Game`.
* `Cslib.Crypto.ModuleSIS.SelfTarget.zeroQueryGuessAdversary`: deterministic `0`-query adversary
  returning `([], 0)`.

## Main results

* `Cslib.Crypto.ModuleSIS.SelfTarget.isQueryBounded_zeroQueryGuessAdversary`:
  `zeroQueryGuessAdversary` makes `0` oracle queries on every matrix and coin state.
* `Cslib.Crypto.ModuleSIS.SelfTarget.inv_card_le_succProbability_selfTargetGame_zeroQueryGuess`:
  unconditional `|C|⁻¹ ≤ succProbability` lower bound whenever `expand c₀ = some 0`.
* `Cslib.Crypto.ModuleSIS.SelfTarget.not_selfTarget_succWithin_of_zeroQueryGuess`: concrete
  `Game.SuccWithin` refutation for arbitrary `(Within, ε)` admitting `zeroQueryGuessAdversary`
  with `ε κ r < |C|⁻¹`.

## References

* [S. Bai et al., *CRYSTALS-Dilithium Algorithm Specifications and Supporting
  Documentation*][BaiEtAl2021Dilithium] (§6.1, Classical Hardness of SelfTargetMSIS)
-/

public section

namespace Cslib.Crypto.ModuleSIS.SelfTarget

open Probability OracleComp Protocols
open scoped ENNReal NNReal

section ConcreteZeroQuery

/-- The `SelfTargetMSIS` ROM experiment packaged as a `Game`: draw a public matrix `A ← matrices`,
run `game expand radius coins adv A` against a lazy random oracle, and verify `accepts`. -/
@[expose] noncomputable def selfTargetGame {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C] (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (adv : Adversary d k n q C Coins) (_ : ℕ) : Game :=
  matrices.bind (game expand radius coins adv)

/-- Deterministic `0`-query self-target adversary guessing the empty message and zero witness `0`.
-/
@[expose] def zeroQueryGuessAdversary {d k n q : ℕ} {C Coins : Type} :
    Adversary d k n q C Coins :=
  fun _ _ => pure ([], 0)

/-- `zeroQueryGuessAdversary` makes `0` random-oracle queries for every matrix and coin outcome. -/
theorem isQueryBounded_zeroQueryGuessAdversary {d k n q : ℕ} {C Coins : Type}
    (A : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)) (s : Coins) :
    (zeroQueryGuessAdversary (d := d) (k := k) (n := n) (q := q) (C := C) (Coins := Coins)
      A s).IsQueryBounded 0 :=
  .pure _ 0

/-- **`0`-query guessing lower bound**: whenever `expand c₀ = some 0`, `zeroQueryGuessAdversary`
succeeds in `selfTargetGame` with probability at least `|C|⁻¹` at every security parameter `κ`. -/
theorem inv_card_le_succProbability_selfTargetGame_zeroQueryGuess {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C]
    (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (c₀ : C) (hc₀ : expand c₀ = some 0) (κ : ℕ) :
    (Fintype.card C : ℝ≥0)⁻¹ ≤
      Game.succProbability (selfTargetGame expand radius matrices coins
        zeroQueryGuessAdversary κ) := by
  classical
  have htot : ((Fintype.card C : ℝ≥0∞)⁻¹) ≤
      (selfTargetGame expand radius matrices coins zeroQueryGuessAdversary κ) true := by
    rw [selfTargetGame]
    refine Probability.PMF.le_bind_apply_on_support matrices fun A _ => ?_
    rw [game]
    refine Probability.PMF.le_bind_apply_on_support coins fun _ _ => ?_
    let pt : Point d n q := ([], product A 0)
    have hfresh : ROMSignature.oracle C pt [] =
        (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, [(pt, c)]) :=
      ROMSignature.run_oracle_of_lookup_eq_none rfl
    have hacc : accepts expand radius (0 : Fin (k + 1) → Fin n → ℤ) c₀ = true := by
      simp [accepts, hc₀, Pi.zero_def]
    simp only [zeroQueryGuessAdversary, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, OracleComp.interpret_pure, StateT.run_pure,
      PMF.pure_bind, hfresh, PMF.bind_bind, PMF.bind_apply, PMF.pure_apply, pt]
    refine le_trans ?_ (le_tsum _ c₀)
    simp [hacc, PMF.uniformOfFintype_apply]
  have hne : (Fintype.card C : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Game.succProbability]
  have htot' : (((Fintype.card C : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (selfTargetGame expand radius matrices coins zeroQueryGuessAdversary κ) true := by
    simpa only [ENNReal.coe_inv hne, ENNReal.coe_natCast] using htot
  simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) htot'

/-- **Concrete `0`-query guessing refutation**: for any `(Within, ε)` admitting
`zeroQueryGuessAdversary` at `(κ, r)` with `ε κ r < |C|⁻¹`, `Game.SuccWithin` fails whenever
`expand c₀ = some 0`. -/
theorem not_selfTarget_succWithin_of_zeroQueryGuess {d k n q : ℕ} {C Coins : Type}
    {Resource : Type*} [Fintype C] [Nonempty C]
    (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins)
    {Within : ℕ → Resource → Adversary d k n q C Coins → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (c₀ : C) (hc₀ : expand c₀ = some 0)
    (hadmit : Within κ r zeroQueryGuessAdversary)
    (hε : ε κ r < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (selfTargetGame expand radius matrices coins) Within ε := by
  intro h
  have hle := (inv_card_le_succProbability_selfTargetGame_zeroQueryGuess expand radius matrices
    coins c₀ hc₀ κ).trans (h κ r zeroQueryGuessAdversary hadmit)
  exact not_lt_of_ge hle hε

end ConcreteZeroQuery

end Cslib.Crypto.ModuleSIS.SelfTarget
