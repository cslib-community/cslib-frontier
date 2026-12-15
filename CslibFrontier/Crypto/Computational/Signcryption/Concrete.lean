/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.Signcryption.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security and sharpness witnesses for word-level Zheng signcryption

This module complements `CslibFrontier.Crypto.Computational.Signcryption.Security` with:

* **Normalized `ℝ≥0` concrete bounds (`signcryptConcreteError`, `setupInvOrderAvg`):** finite-`n`
  word-level CDH (`advantage_signcryptROMGame_cdhWord_le_nnreal`), typed CDH
  (`advantage_signcryptROMGame_le_nnreal`), and DDH (`advantage_signcryptROMGame_ddh_le_nnreal`)
  advantage bounds for `signcryptROMGame`.
* **Unconditional `0`-query and empty-message boundaries (`advantage_signcryptROMGame_zeroQuery_le`,
  `advantage_signcryptROMGame_msgLen_zero`):** `0`-query adversaries achieve at most
  `10 / 2 ^ n + 10 * setupInvOrderAvg F setup n` regardless of computational power, and
  `msgLen n = 0`
  collapses distinguishing advantage identically to `0`.
* **Explicit oracle-machine time-and-query compilation
  (`advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn`,
  `advantage_signcryptROMGame_le_of_computesOracleInTimeOn`):** derives `(Q₁, Q₂)` directly from
  `ComputesOracleInTimeAndQueriesOn` / `ComputesOracleInTimeOn` stage bounds without asymptotic
  `IsPPT`.
* **Finite-control `ControlProfile` transfers (`WithinWordCDHControl`, `WithinDDHControl`):**
  existential per-adversary finite-control certificates extracted internally from `A.IsPPT` via
  `exists_withinControlProfile_of_isPPTOn` (no caller-supplied reduction resource bundles), concrete
  transfers from `Game.SuccWithin` (`WithinWordCDHControl`) and `Game.IndistinguishableWithin`
  (`WithinDDHControl`), and asymptotic recovery of `SigncryptROMOneTimeINDCPA`.
* **Matching `1`-query and insider sharpness witnesses:**
  - `signcryptZeroKeyAdversary`: universal `1`-query `IsPPT` zero-receiver-key attack
    achieving exact advantage `(ProbComp.eval (F.sampleExp n d) 0).toNNReal ≥ (F.order d)⁻¹ - 1 /
    2 ^ n` for fixed `d` across both `SDSS1` and `SDSS2`, refuting `SigncryptROMOneTimeINDCPA` on
    every constant group setup (`not_signcryptROMOneTimeINDCPA_constSetup`).
  - `signcryptSmallOrderAdversary`: `1`-query `IsPPT` bounded-order exhaustive search achieving at
    least `1 - 4 / F.order d - 2 / 2 ^ n` whenever `F.order d ≤ M`, separating `q = 0` from
    `q = 1` and refuting tighter `Game.IndistinguishableWithin` error surfaces.
  - `signcryptInsiderROMGame`, `signcryptInsiderAdversary`: `1`-query `IsPPT` sender-key-exposure
    attack achieving at least `1 - 2 * setupInvOrderAvg F setup n` for both `SDSS1` and `SDSS2` on
    arbitrary group families even when `CDH`/`DDH` holds.

## Main definitions

* `Cslib.Crypto.Signcryption.setupInvOrderAvg`,
  `Cslib.Crypto.Signcryption.signcryptConcreteError`: expected inverse group order and normalized
  `ℝ≥0` concrete security surface.
* `Cslib.Crypto.Signcryption.signcryptToDDHDistinguisher`: DDH distinguisher obtained by composing
  `PrimeOrderGroupFamily.cdhToDDHDistinguisher` with `signcryptToCDHAdversary`.
* `Cslib.Crypto.Signcryption.signcryptZeroKeyAdversary`: `1`-query zero-key outsider adversary.
* `Cslib.Crypto.Signcryption.signcryptSmallOrderAdversary`: `1`-query small-order outsider attack.
* `Cslib.Crypto.Signcryption.WordSigncryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.WordSigncryptInsiderAdversary.IsPPT`,
  `Cslib.Crypto.Signcryption.signcryptInsiderROMGame`,
  `Cslib.Crypto.Signcryption.SigncryptInsiderROMOneTimeINDCPA`,
  `Cslib.Crypto.Signcryption.signcryptInsiderAdversary`: insider confidentiality experiment and
  `1`-query attack exposing sender key `xA`.

## Main results

* `Cslib.Crypto.Signcryption.setupInvOrderAvg_pure`,
  `Cslib.Crypto.Signcryption.setupInvOrderAvg_le_inv_of_order_ge`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_cdhWord_le_nnreal`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_nnreal`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_ddh_le_nnreal`: `ℝ≥0` concrete bounds.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_zeroQuery_le`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_msgLen_zero`: `0`-query and `msgLen = 0`
  unconditional boundaries.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_of_computesOracleInTimeOn`: explicit
  `(t, q)` compilation bounds.
* `Cslib.Crypto.Signcryption.exists_withinWordCDHControl_signcryptToWordCDHAdversary`,
  `Cslib.Crypto.Signcryption.exists_withinDDHControl_signcryptToDDHDistinguisher`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_of_wordCDHControlWithin`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_of_ddhControlWithin`,
  `Cslib.Crypto.Signcryption.signcryptROMOneTimeINDCPA_of_wordCDHControlWithin`,
  `Cslib.Crypto.Signcryption.signcryptROMOneTimeINDCPA_of_ddhControlWithin`: finite-control
  reductions and asymptotic recovery.
* `Cslib.Crypto.Signcryption.isPPT_signcryptZeroKeyAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptZeroKeyAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_zeroKey_eq`,
  `Cslib.Crypto.Signcryption.inv_order_sub_le_advantage_signcryptROMGame_zeroKey`,
  `Cslib.Crypto.Signcryption.not_signcryptROMOneTimeINDCPA_constSetup`: universal fixed-group
  zero-key refutations.
* `Cslib.Crypto.Signcryption.isPPT_signcryptSmallOrderAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptSmallOrderAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_smallOrder_ge`,
  `Cslib.Crypto.Signcryption.not_signcryptIndistinguishableWithin_of_smallOrder`: small-order
  `1`-query break and `Game.IndistinguishableWithin` refutation.
* `Cslib.Crypto.Signcryption.isPPT_signcryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptInsiderROMGame_ge`,
  `Cslib.Crypto.Signcryption.not_signcryptInsiderROMOneTimeINDCPA`: insider sender-key break.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Normalized `ℝ≥0` concrete error surface and pointwise reductions -/

section ConcreteBounds

/-- Expected inverse group order `∑' d, setup n d * (F.order d)⁻¹` cast to `ℝ≥0`. -/
@[expose] noncomputable def setupInvOrderAvg (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (n : ℕ) : ℝ≥0 :=
  (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal

private theorem setupInvOrderAvg_sum_ne_top (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (n : ℕ) :
    ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (tsum_le_tsum fun d => mul_le_of_le_one_right zero_le
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)))

/-- For a deterministic group schedule `fun k => PMF.pure (d k)`, `setupInvOrderAvg` simplifies to
`(F.order (d n) : ℝ≥0)⁻¹`. -/
@[simp] theorem setupInvOrderAvg_pure (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) :
    setupInvOrderAvg F (fun k => PMF.pure (d k)) n = (F.order (d n) : ℝ≥0)⁻¹ := by
  simp [setupInvOrderAvg, PMF.pure_apply]

/-- When every group in `(setup n).support` has order at least `m > 0`, `setupInvOrderAvg` is at
most `(m : ℝ≥0)⁻¹`. -/
theorem setupInvOrderAvg_le_inv_of_order_ge {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {n m : ℕ} (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    setupInvOrderAvg F setup n ≤ (m : ℝ≥0)⁻¹ := by
  have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [← ENNReal.coe_le_coe, setupInvOrderAvg, ENNReal.coe_toNNReal
    (setupInvOrderAvg_sum_ne_top F setup n), ENNReal.coe_inv hm_ne, ENNReal.coe_natCast]
  calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
      ≤ ∑' d, setup n d * (m : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun d => ?_
        by_cases hd : d ∈ (setup n).support
        · exact mul_le_mul_of_nonneg_left
            (ENNReal.inv_le_inv.mpr (by exact_mod_cast hm d hd)) zero_le
        · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hd)]
    _ = (m : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Normalized `ℝ≥0` concrete security error for one-time outsider ROM Zheng signcryption under
stage query budgets `(q₁, q₂)`, parameter `n`, expected inverse group order `invOrderAvg`, and
CDH success bound `εCDH`. -/
@[expose] noncomputable def signcryptConcreteError (q₁ q₂ n : ℕ) (invOrderAvg εCDH : ℝ≥0) :
    ℝ≥0 :=
  ((2 * (q₁ + q₂) : ℕ) : ℝ≥0) * εCDH +
    ((4 * (q₁ + q₂) + 10 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + 10 * invOrderAvg

private theorem coe_signcryptConcreteError (q₁ q₂ n : ℕ) (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (εCDH : ℝ≥0) :
    (signcryptConcreteError q₁ q₂ n (setupInvOrderAvg F setup n) εCDH : ℝ≥0∞) =
      (2 * (q₁ + q₂ : ℕ) : ℝ≥0∞) * (εCDH : ℝ≥0∞) +
        ((4 * (q₁ + q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have h2Ne : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [signcryptConcreteError, setupInvOrderAvg, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_div h2Ne, ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_pow,
    ENNReal.coe_toNNReal (setupInvOrderAvg_sum_ne_top F setup n)]
  push_cast
  rfl

/-- Concrete `ℝ≥0` word-CDH bound for `signcryptROMGame` in terms of `signcryptConcreteError`. -/
theorem advantage_signcryptROMGame_cdhWord_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n (setupInvOrderAvg F.toPrimeOrderGroupFamily setup n)
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) := by
  have hword := advantage_signcryptROMGame_cdhWord_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂
  rw [← Game.coe_succProbability_ennreal] at hword
  rw [← coe_signcryptConcreteError Q₁ Q₂ n F.toPrimeOrderGroupFamily setup] at hword
  exact ENNReal.coe_le_coe.mp hword

/-- Concrete `ℝ≥0` typed-CDH bound for `signcryptROMGame` in terms of `signcryptConcreteError`. -/
theorem advantage_signcryptROMGame_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n (setupInvOrderAvg F.toPrimeOrderGroupFamily setup n)
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhGame setup
          (signcryptToCDHAdversary F v msgLen A) n)) := by
  have hword := advantage_signcryptROMGame_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂
  rw [← coe_signcryptConcreteError Q₁ Q₂ n F.toPrimeOrderGroupFamily setup] at hword
  exact ENNReal.coe_le_coe.mp hword

/-- DDH distinguisher wrapping `signcryptToCDHAdversary` via
`PrimeOrderGroupFamily.cdhToDDHDistinguisher`. -/
@[expose] noncomputable def signcryptToDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  F.toPrimeOrderGroupFamily.cdhToDDHDistinguisher (signcryptToCDHAdversary F v msgLen A)

/-- Concrete `ℝ≥0` DDH-backed advantage bound for `signcryptROMGame`, combining
`advantage_signcryptROMGame_le_nnreal` with the setup-averaged CDH-to-DDH reduction. -/
theorem advantage_signcryptROMGame_ddh_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    let invAvg := setupInvOrderAvg F.toPrimeOrderGroupFamily setup n
    let D := signcryptToDDHDistinguisher F v msgLen A
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n invAvg
        (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup D n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup D n) + invAvg) := by
  intro invAvg D
  have hrand : Game.succProbability (F.toPrimeOrderGroupFamily.ddhRandomGame setup D n) ≤
      invAvg := by
    rw [← one_mul invAvg]
    change Game.succProbability ((setup n).bind _) ≤ 1 * invAvg
    refine F.toPrimeOrderGroupFamily.succProbability_bind_le_mul_expected_inv_order
      (setup n) 1 _ fun d _ => ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    exact probability_ddhRandomExperiment_cdhToDDH_le _ _
      (F.toPrimeOrderGroupFamily.smul_generator_injective d) _
  have hcdh : Game.succProbability
      (F.toPrimeOrderGroupFamily.cdhGame setup (signcryptToCDHAdversary F v msgLen A) n) ≤
      Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup D n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup D n) + invAvg := by
    rw [← Game.advantage_pure_false,
      ← F.toPrimeOrderGroupFamily.ddhRealGame_cdhToDDHDistinguisher setup
        (signcryptToCDHAdversary F v msgLen A) n]
    exact (Game.advantage_triangle _ (F.toPrimeOrderGroupFamily.ddhRandomGame setup D n) _).trans
      (add_le_add_right (by simpa only [Game.advantage_pure_false] using hrand) _)
  exact (advantage_signcryptROMGame_le_nnreal F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcdh zero_le) le_rfl) le_rfl)

end ConcreteBounds

/-! ### 2. Unconditional `0`-query and empty-message boundaries -/

section ZeroQueryAndEmptyMsg

/-- **Unconditional `0`-query bound:** any adversary making `0` oracle queries in both `choose` and
`guess` achieves advantage at most `10 / 2 ^ n + 10 * setupInvOrderAvg F setup n` regardless of
computational runtime or CDH hardness. -/
theorem advantage_signcryptROMGame_zeroQuery_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded 0)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded 0) :
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      (10 : ℝ≥0) / (2 : ℝ≥0) ^ n + 10 * setupInvOrderAvg F.toPrimeOrderGroupFamily setup n := by
  have hle := advantage_signcryptROMGame_cdhWord_le_nnreal F v setup msgLen A n 0 0 hQ₁ hQ₂
  simpa [signcryptConcreteError] using hle

/-- **Degenerate `msgLen n = 0` boundary:** when the challenge length is `0`, `m₀ = [] = m₁` on
every accepted pair, so every adversary has exact distinguishing advantage `0`. -/
theorem advantage_signcryptROMGame_msgLen_zero (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} (A : WordSigncryptAdversary F) {n : ℕ}
    (hm0 : msgLen n = 0) :
    Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n) = 0 := by
  have heq : signcryptROMGame F v setup msgLen A false n =
      signcryptROMGame F v setup msgLen A true n := by
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun kpA _ =>
      PMF.bind_congr_on_support _ _ _ fun kpB _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨choice, _⟩ _ => ?_
    by_cases hlen : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hlen, ↓reduceIte]
      rcases hlen with ⟨h0, h1⟩
      rw [hm0] at h0 h1
      simp [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp h1]
    · simp only [hlen, ↓reduceIte]
  rw [heq, Game.advantage_self]

end ZeroQueryAndEmptyMsg

/-! ### 3. Explicit `(t, q)` compilation from `ComputesOracleInTimeAndQueriesOn` -/

section TimeAndQueryCompilation

/-- **Explicit `(t, q)` compilation onto `advantage_signcryptROMGame_cdhWord_le_nnreal`:** derives
valid stage query bounds `(Q₁, Q₂)` directly from a `ComputesOracleInTimeAndQueriesOn` certificate
on `A.choose` and query bound `q₂` on `A.guess`, avoiding manual support quantification over
`choice` and `oracle`. -/
theorem advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    {n descLen elemLen ordLen : ℕ}
    (hbD : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descLen)
    (hbE : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemLen)
    (hbO : ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ ordLen)
    {t₁ q₁ q₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn
      (encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) encSigncryptChoice
      (fun x => t₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => q₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => A.choose x.1 x.2))
    (hGuess : ∀ p : SigncryptGuessInput F.toPrimeOrderGroupFamily,
      (A.guess p).IsQueryBounded (q₂ (encSigncryptGuessInput F.toPrimeOrderGroupFamily p).length)) :
    let L₁ := signcryptChooseInputLen n descLen elemLen
    let Q₁ := stepEnvelope q₁ L₁
    let stLen := stepEnvelope t₁ L₁
    let Q₂ := stepEnvelope q₂ (signcryptGuessInputLen n descLen elemLen ordLen (msgLen n) stLen)
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n (setupInvOrderAvg F.toPrimeOrderGroupFamily setup n)
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) := by
  intro L₁ Q₁ stLen Q₂
  refine advantage_signcryptROMGame_cdhWord_le_nnreal F v setup msgLen A n Q₁ Q₂ ?_ ?_
  · intro d hd yA yB
    exact (hChoose.2 (n, ⟨d, F.encode d yA, F.encode d yB⟩)).mono
      (le_stepEnvelope q₁ (length_encChooseInput_le (hbD d hd) (hbE d hd yA) (hbE d hd yB)))
  · intro d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup
    have hout := hChoose.1.length_le (n, ⟨d, F.encode d yA, F.encode d yB⟩)
      oracle (fun _ => none) cache₁ hsup
    have hlen1 := length_encChooseInput_le (n := n) (hbD d hd) (hbE d hd yA) (hbE d hd yB)
    have hst1 : (encSigncryptChoice choice).length ≤ stLen :=
      hout.trans (le_stepEnvelope t₁ hlen1)
    have hst : choice.state.length ≤ stLen := by
      have hst2 : (encBits choice.leftMessage).length * 2 + 1 +
          ((encBits choice.rightMessage).length * 2 + 1 +
            (encBits choice.state).length) ≤ stLen := by
        simpa [encSigncryptChoice_apply, Cslib.Encoding.length_encProd, Nat.mul_comm] using hst1
      change _ + (_ + choice.state.length) ≤ stLen at hst2
      omega
    have hlen2 := length_encGuessInput_le (n := n) (hbD d hd) (hbE d hd yA) (hbE d hd yB)
      (hbO d hd) hr hs hct.le hst
    exact (hGuess _).mono (le_stepEnvelope q₂ hlen2)

/-- **Pure halting-time compilation onto `advantage_signcryptROMGame_cdhWord_le_nnreal`:** derives
query caps directly from `ComputesOracleInTimeOn` clocks `(t₁, t₂)`. -/
theorem advantage_signcryptROMGame_le_of_computesOracleInTimeOn
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    {n descLen elemLen ordLen : ℕ}
    (hbD : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descLen)
    (hbE : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemLen)
    (hbO : ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ ordLen)
    {t₁ t₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeOn
      (encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) encSigncryptChoice
      (fun x => t₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => A.choose x.1 x.2))
    (hGuess : ComputesOracleInTimeOn (encSigncryptGuessInput F.toPrimeOrderGroupFamily) encBool
      (fun p => t₂ (encSigncryptGuessInput F.toPrimeOrderGroupFamily p).length)
      A.guess) :
    let L₁ := signcryptChooseInputLen n descLen elemLen
    let Q₁ := stepEnvelope t₁ L₁
    let Q₂ := stepEnvelope t₂ (signcryptGuessInputLen n descLen elemLen ordLen (msgLen n) Q₁)
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n (setupInvOrderAvg F.toPrimeOrderGroupFamily setup n)
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) :=
  advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn F v setup msgLen A
    hbD hbE hbO ⟨hChoose, hChoose.isQueryBounded⟩ fun p => hGuess.isQueryBounded p

end TimeAndQueryCompilation

/-! ### 4. Finite-control `ControlProfile` bounds and asymptotic recovery -/

section ControlProfileBounds

/-- Existential finite-control `WithinWordCDHControl` certificate for `signcryptToWordCDHAdversary`
extracted internally from `A.IsPPT` via `exists_withinControlProfile_of_isPPTOn`. -/
theorem exists_withinWordCDHControl_signcryptToWordCDHAdversary
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinWordCDHControl n B
        (signcryptToWordCDHAdversary F v msgLen A) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_signcryptToWordCDHAdversary F v hmsgLen hA)

/-- Existential finite-control `WithinDDHControl` certificate for `signcryptToDDHDistinguisher`
extracted internally from `A.IsPPT` via `exists_withinControlProfile_of_isPPTOn`. -/
theorem exists_withinDDHControl_signcryptToDDHDistinguisher
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinDDHControl n B
        (signcryptToDDHDistinguisher F v msgLen A) :=
  exists_withinControlProfile_of_isPPTOn
    (F.toPrimeOrderGroupFamily.isPPT_cdhToDDHDistinguisher
      (isPPT_signcryptToCDHAdversary F v hmsgLen hA))

/-- **Concrete finite-control CDH security transfer (no type-(iv) resource bundle):** given any
`Game.SuccWithin` bound under `WithinWordCDHControl`, any uniform strict oracle-PPT adversary `A`
admits a polynomially bounded `ControlProfile` `B` and polynomial query schedules `(Q₁, Q₂)`
bounding its `signcryptROMGame` advantage at every `n` via `signcryptConcreteError`. -/
theorem advantage_signcryptROMGame_le_of_wordCDHControlWithin
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {Bdesc : ℕ → ℕ} (hBPoly : PolynomiallyBounded Bdesc)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ (B : ControlProfile) (Q₁ Q₂ : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧ PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      ∀ n, Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
          (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
        signcryptConcreteError (Q₁ n) (Q₂ n) n
          (setupInvOrderAvg F.toPrimeOrderGroupFamily setup n) (εCDH n B) := by
  obtain ⟨B, hBprof, hw⟩ := exists_withinWordCDHControl_signcryptToWordCDHAdversary F v hmsgLen hA
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ :=
    exists_signcryptQueryBounds_of_isPPT F.toPrimeOrderGroupFamily setup hmsgLen hBPoly hB hA
  refine ⟨B, Q₁, Q₂, hBprof, hQ₁Poly, hQ₂Poly, fun n => ?_⟩
  have hconc := advantage_signcryptROMGame_cdhWord_le_nnreal F v setup msgLen A n (Q₁ n) (Q₂ n)
    (hq₁ n) (hq₂ n)
  have hcdh := hCDH n B (signcryptToWordCDHAdversary F v msgLen A) (hw n)
  exact hconc.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hcdh zero_le) le_rfl) le_rfl)

/-- **Concrete finite-control DDH security transfer (no type-(iv) resource bundle):** given any
`Game.IndistinguishableWithin` bound under `WithinDDHControl`, any uniform strict oracle-PPT
adversary `A` admits a polynomially bounded `ControlProfile` `B` and polynomial query schedules
`(Q₁, Q₂)` bounding its `signcryptROMGame` advantage via `signcryptConcreteError`. -/
theorem advantage_signcryptROMGame_le_of_ddhControlWithin
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {Bdesc : ℕ → ℕ} (hBPoly : PolynomiallyBounded Bdesc)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ (B : ControlProfile) (Q₁ Q₂ : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧ PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      ∀ n,
        let invAvg := setupInvOrderAvg F.toPrimeOrderGroupFamily setup n
        Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
            (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
          signcryptConcreteError (Q₁ n) (Q₂ n) n invAvg (εDDH n B + invAvg) := by
  obtain ⟨B, hBprof, hw⟩ := exists_withinDDHControl_signcryptToDDHDistinguisher F v hmsgLen hA
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ :=
    exists_signcryptQueryBounds_of_isPPT F.toPrimeOrderGroupFamily setup hmsgLen hBPoly hB hA
  refine ⟨B, Q₁, Q₂, hBprof, hQ₁Poly, hQ₂Poly, fun n => ?_⟩
  have hconc := advantage_signcryptROMGame_ddh_le_nnreal F v setup msgLen A n (Q₁ n) (Q₂ n)
    (hq₁ n) (hq₂ n)
  have hddh := hDDH n B (signcryptToDDHDistinguisher F v msgLen A) (hw n)
  exact hconc.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hddh le_rfl) zero_le) le_rfl) le_rfl)

/-- **Concrete-to-asymptotic recovery (word-CDH):** `Game.SuccWithin` under `WithinWordCDHControl`
with error negligible along every polynomially bounded `ControlProfile` implies
`SigncryptROMOneTimeINDCPA`. -/
theorem signcryptROMOneTimeINDCPA_of_wordCDHControlWithin
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {Bdesc : ℕ → ℕ} (hBPoly : PolynomiallyBounded Bdesc)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n) :
    SigncryptROMOneTimeINDCPA F.toPrimeOrderGroupFamily v setup msgLen :=
  DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA
    (PrimeOrderGroupFamily.cdh_of_wordControlWithin hCDH hneg) hmsgLen hBPoly hB

/-- **Concrete-to-asymptotic recovery (DDH):** `Game.IndistinguishableWithin` under
`WithinDDHControl` with error negligible along every polynomially bounded `ControlProfile` implies
`SigncryptROMOneTimeINDCPA`. -/
theorem signcryptROMOneTimeINDCPA_of_ddhControlWithin
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDDH n B)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {Bdesc : ℕ → ℕ} (hBPoly : PolynomiallyBounded Bdesc)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n) :
    SigncryptROMOneTimeINDCPA F.toPrimeOrderGroupFamily v setup msgLen :=
  DecodablePrimeOrderGroupFamily.DDH.signcryptROMOneTimeINDCPA
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg) hmsgLen hBPoly hB

end ControlProfileBounds

/-! ### 5. Shared unmasking infrastructure and concrete boundary refutations -/

section SharpnessWitnesses

private def zeroBits (m : ℕ) : List Bool :=
  List.replicate m false

private def oneHeadBits (m : ℕ) : List Bool :=
  true :: List.replicate (m - 1) false

@[fun_prop] private theorem computableInPolyTime_zeroBits {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime (fun n => zeroBits (msgLen n)) encUnary encBits := by
  unfold zeroBits
  realize_ppt

@[fun_prop] private theorem computableInPolyTime_oneHeadBits {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime (fun n => oneHeadBits (msgLen n)) encUnary encBits := by
  unfold oneHeadBits
  realize_ppt

private theorem length_zeroBits (m : ℕ) : (zeroBits m).length = m := by
  simp [zeroBits]

private theorem length_oneHeadBits {m : ℕ} (hm : 1 ≤ m) : (oneHeadBits m).length = m := by
  simp only [oneHeadBits, List.length_cons, List.length_replicate]
  omega

private theorem decide_xor_xor_oneHeadBits {m : ℕ} (hm : 1 ≤ m) (bit : Bool)
    {pad : List Bool} (hpad : pad.length = m) :
    let mBit := if bit then oneHeadBits m else zeroBits m
    decide (BitString.listXor m [BitString.listXor m [mBit, pad], pad] = oneHeadBits m) = bit := by
  intro mBit
  have hmBit : mBit.length = m := by
    cases bit <;> simp [mBit, length_zeroBits, length_oneHeadBits hm]
  rw [BitString.listXor_pair_comm m _ pad, BitString.listXor_pair_comm m mBit pad,
    BitString.listXor_pair_self_left_of_length pad hmBit]
  cases bit
  · refine decide_eq_false fun h => ?_
    have h0 := congrArg List.head? h
    rcases m, hm with _ | _ | k <;> simp [mBit, zeroBits, oneHeadBits, List.replicate_succ] at h0
  · simp [mBit]

private def signcryptDenZMod (v : Variant) {q : ℕ} (xA r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => r + xA
  | .sdss2 => 1 + xA * r

open Classical in
private theorem prob_signcryptDen_eq_zero_le (v : Variant) {q : ℕ} [Fact q.Prime] (xA : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      PMF.pure (decide (signcryptDenZMod v xA r = 0))) true ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply]
  cases v
  · have huniq : ∀ r : ZMod q, signcryptDenZMod .sdss1 xA r = 0 ↔ r = -xA := fun r => by
      simpa [signcryptDenZMod] using eq_neg_iff_add_eq_zero.symm
    rw [tsum_eq_single (-xA)]
    · have heq : signcryptDenZMod .sdss1 xA (-xA) = 0 := (huniq (-xA)).mpr rfl
      simp [heq, ZMod.card, PMF.uniformOfFintype_apply]
    · intro r hr
      have hne : signcryptDenZMod .sdss1 xA r ≠ 0 := (huniq r).not.mpr hr
      simp [PMF.pure_apply, hne]
  · by_cases hx : xA = 0
    · subst hx
      simp [signcryptDenZMod, PMF.pure_apply]
    · have huniq : ∀ r : ZMod q, signcryptDenZMod .sdss2 xA r = 0 ↔ r = -xA⁻¹ := fun r => by
        dsimp [signcryptDenZMod]
        constructor
        · intro h
          have hm : xA * r = -1 := add_eq_zero_iff_eq_neg'.mp h
          calc r = xA⁻¹ * (xA * r) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
            _ = -xA⁻¹ := by rw [hm, mul_neg, mul_one]
        · rintro rfl
          simp [mul_neg, mul_inv_cancel₀ hx]
      rw [tsum_eq_single (-xA⁻¹)]
      · have heq : signcryptDenZMod .sdss2 xA (-xA⁻¹) = 0 := (huniq (-xA⁻¹)).mpr rfl
        simp [heq, ZMod.card, PMF.uniformOfFintype_apply]
      · intro r hr
        have hne : signcryptDenZMod .sdss2 xA r ≠ 0 := (huniq r).not.mpr hr
        simp [PMF.pure_apply, hne]

private noncomputable def oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F) :
    FunctionOracleComp SigncryptOp Bool := do
  let m := msgLen input.secParam
  let mask ← List.take m <$> ProbOracleComp.query (.kdf, (guardKey input).2)
  let m' := BitString.listXor m [input.ciphertext.ct, mask]
  return (guardKey input).1 && decide (m' = oneHeadBits m)

private theorem isQueryBounded_oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F) :
    (oneKdfGuess F msgLen guardKey input).IsQueryBounded 1 := by
  dsimp only [oneKdfGuess]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact .liftBind _ _ 0 fun _ => .pure _ 0

private theorem runWith_oneKdfGuess_of_match (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (guardKey : SigncryptGuessInput F → Bool × List Bool)
    (n : ℕ) (pks : SigncryptPublicKeys F) (rVal sVal : ℕ) (bit : Bool) (hm : 1 ≤ msgLen n)
    {pad : List Bool} (hpad : pad.length = msgLen n)
    (cache : RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool)
    (shared : List Bool)
    (hmatch : let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
      guardKey ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩ =
        (true, shared))
    (hcache : cache (.kdf, shared) = some pad) :
    let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (oneKdfGuess F msgLen guardKey
        ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩)
      cache).map Prod.fst = PMF.pure bit := by
  intro mBit
  have hgk : guardKey ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩ =
      (true, shared) := hmatch
  simp only [oneKdfGuess, hgk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, RandomOracle.answer, hcache,
    Bool.true_and, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq,
    List.take_of_length_le hpad.le, PMF.map]
  exact congrArg PMF.pure (decide_xor_xor_oneHeadBits hm bit hpad)

private theorem runWith_oneKdfGuess_of_false (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F)
    (cache : RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool)
    (hfalse : (guardKey input).1 = false) :
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (oneKdfGuess F msgLen guardKey input) cache).map Prod.fst = PMF.pure false := by
  simp only [oneKdfGuess, hfalse, Bool.false_and, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

private theorem le_advantage_of_prob_bounds {gF gT : Game} {δ : ℝ≥0}
    (hF : gF true ≤ (δ : ℝ≥0∞)) (hT : 1 ≤ gT true + (δ : ℝ≥0∞)) :
    1 - 2 * δ ≤ Game.advantage gF gT := by
  have hF_nn : Game.succProbability gF ≤ δ := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top (by simp) (PMF.coe_le_one gF true))]
    exact hF
  have hT_nn : (1 : ℝ≥0) ≤ Game.succProbability gT + δ := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_one, Game.succProbability,
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top (by simp) (PMF.coe_le_one gT true))]
    exact hT
  have hsub : (1 : ℝ) - 2 * (δ : ℝ) ≤ Game.succProbability gT - Game.succProbability gF := by
    have hF' : (Game.succProbability gF : ℝ) ≤ δ := NNReal.coe_le_coe.mpr hF_nn
    have hT' : (1 : ℝ) ≤ (Game.succProbability gT : ℝ) + δ := NNReal.coe_le_coe.mpr hT_nn
    linarith
  by_cases h12 : (1 : ℝ≥0) ≤ 2 * δ
  · rw [tsub_eq_zero_of_le h12]
    exact zero_le
  · rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_sub (not_le.mp h12).le]
    push_cast
    exact (hsub.trans (le_abs_self _)).trans (abs_sub_comm _ _).le

private theorem bind_apply_true_le_of_good {α : Type} (P : PMF α) (f : α → Game) (Bad : α → Prop)
    [DecidablePred Bad] (hgood : ∀ a ∈ P.support, ¬ Bad a → (f a) true = 0) :
    (P.bind f) true ≤ (P.bind fun a => PMF.pure (decide (Bad a))) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ P.support
  · by_cases hb : Bad a
    · simp only [hb, decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
      exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
    · simp only [hgood a ha hb, mul_zero, zero_le]
  · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp ha)]

private theorem one_le_bind_apply_true_add_of_good {α : Type} (P : PMF α) (f : α → Game)
    (Bad : α → Prop) [DecidablePred Bad]
    (hgood : ∀ a ∈ P.support, ¬ Bad a → (f a) true = 1) :
    1 ≤ (P.bind f) true + (P.bind fun a => PMF.pure (decide (Bad a))) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  have hle : ∀ a, P a * 1 ≤ P a * (f a) true + P a * (PMF.pure (decide (Bad a))) true := by
    intro a
    by_cases ha : a ∈ P.support
    · by_cases hb : Bad a
      · simp only [hb, decide_true, PMF.pure_apply, ↓reduceIte, mul_one, le_add_self]
      · simp only [hgood a ha hb, mul_one, le_self_add]
    · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp ha)]
  simpa only [mul_one, PMF.tsum_coe] using tsum_le_tsum hle

private theorem isOraclePPTOn_oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {α : Type} {enc : α ↪ List Bool} {toGuess : α → SigncryptGuessInput F}
    {ok : α → Bool} {key : α → List Bool}
    (htoGuess : ComputableInPolyTime toGuess enc (encSigncryptGuessInput F))
    (hok : ComputableInPolyTime ok enc encBool)
    (hkey : ComputableInPolyTime key enc encBits) :
    IsOraclePPTOn (Operation := SigncryptOp) enc encBool
      (fun a => oneKdfGuess F msgLen (fun _ => (ok a, key a)) (toGuess a)) := by
  have hlim : ComputableInPolyTime (fun a => msgLen (toGuess a).secParam) enc encUnary := by
    have hsec : ComputableInPolyTime (fun a => (toGuess a).secParam) enc encUnary := by
      fun_prop
    exact hmsgLen.comp hsec
  have hq : IsOraclePPTOn (Operation := SigncryptOp) enc encBits
      (fun a => List.take (msgLen (toGuess a).secParam) <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, key a)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf hkey hlim
  have hpost : ComputableInPolyTime (fun p : α × List Bool =>
      ok p.1 && decide (BitString.listXor (msgLen (toGuess p.1).secParam)
        [(toGuess p.1).ciphertext.ct, p.2] =
          oneHeadBits (msgLen (toGuess p.1).secParam)))
      (encProd enc encBits) encBool := by
    realize_ppt
  exact (hq.map_with (f := fun a pad =>
    ok a && decide (BitString.listXor (msgLen (toGuess a).secParam)
      [(toGuess a).ciphertext.ct, pad] =
        oneHeadBits (msgLen (toGuess a).secParam))) hpost).congr fun a _ _ _ => by
    simp [oneKdfGuess, bind_pure_comp]

/-! #### 5a. Universal fixed-group zero-key `1`-query attack -/

/-- Universal `1`-query outsider adversary against a fixed group `d`: selects `(0^m, 1 ‖ 0^(m-1))`,
queries `.kdf` at `F.encode d 0`, and recovers `mBit` whenever `yB = F.encode d 0`. -/
noncomputable def signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) (d : F.Desc)
    (msgLen : ℕ → ℕ) : WordSigncryptAdversary F where
  choose n _ := pure ⟨zeroBits (msgLen n), oneHeadBits (msgLen n), []⟩
  guess := oneKdfGuess F msgLen fun input =>
    (input.publicKeys.receiverPublicKey == F.encode d 0, F.encode d 0)

/-- `signcryptZeroKeyAdversary F d msgLen` is uniform strict oracle PPT whenever `msgLen` is
computable in unary polynomial time. -/
theorem isPPT_signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) (d : F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptZeroKeyAdversary F d msgLen).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F =>
        (⟨zeroBits (msgLen x.1), oneHeadBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hok : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        inp.publicKeys.receiverPublicKey == F.encode d 0) (encSigncryptGuessInput F) encBool := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen ComputableInPolyTime.id' hok
      (ComputableInPolyTime.const _)).congr fun inp _ _ _ => rfl

/-- `signcryptZeroKeyAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) (d : F.Desc)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F) :
    ((signcryptZeroKeyAdversary F d msgLen).choose n pks).IsQueryBounded 0 ∧
      ((signcryptZeroKeyAdversary F d msgLen).guess inp).IsQueryBounded 1 := by
  dsimp only [signcryptZeroKeyAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

private theorem eval_signcryptZeroKey_constSetup (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) (bit : Bool) :
    signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F d msgLen) bit n =
      (ProbComp.eval (F.sampleExp n d)).bind fun xB =>
        if xB = 0 then PMF.pure bit else PMF.pure false := by
  have hlen0 : (zeroBits (msgLen n)).length = msgLen n := length_zeroBits (msgLen n)
  have hlen1 : (oneHeadBits (msgLen n)).length = msgLen n := length_oneHeadBits hm
  simp only [signcryptROMGame, PMF.pure_bind, ProbComp.eval_bind, signcryptKeyGenProb,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, signcryptZeroKeyAdversary,
    ProbOracleComp.runWith_pure, hlen0, hlen1, and_self, ↓reduceIte, pmf_norm, F.smul_encode]
  rw [← PMF.bind_const (ProbComp.eval (F.sampleExp n d))
    ((ProbComp.eval (F.sampleExp n d)).bind fun xB =>
      if xB = 0 then PMF.pure bit else PMF.pure false)]
  refine PMF.bind_congr_on_support _ _ _ fun xA _ =>
    PMF.bind_congr_on_support _ _ _ fun xB hxB => ?_
  by_cases hx0 : xB = 0
  · subst hx0
    simp only [↓reduceIte, Nat.cast_zero, zero_smul, signcryptOracleProb, signcryptOracleWithNonce,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, pmf_norm, Prod.map_apply, id_eq,
      F.smul_encode, smul_zero, RandomOracle.answer, romDist]
    rw [← PMF.bind_const (ProbComp.eval (F.sampleExp n d)) (PMF.pure bit)]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    simp only [pmf_norm, BitString.eval_sampleList]
    rw [← PMF.bind_const (BitString.uniformList (msgLen n)) (PMF.pure bit)]
    refine PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
    have hpadLen := BitString.length_of_mem_support_uniformList hpad
    have hne : ∀ hq, (SigncryptOp.kdf, F.encode d 0) ≠ (SigncryptOp.hash, hq) :=
      fun _ h => by cases h
    simp only [Function.update_of_ne (hne _).symm, pmf_norm, Prod.map_apply, id_eq]
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) (PMF.pure bit)]
    refine PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
    simp only [List.take_of_length_le hpadLen.le,
      List.take_of_length_le (length_encNat_mono (ZMod.val_lt r₀).le),
      ofBits_encNat, Nat.mod_eq_of_lt (ZMod.val_lt r₀), signcryptWithCoinsDet]
    have hrun := runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d)
      (fun input => (input.publicKeys.receiverPublicKey == F.encode d 0, F.encode d 0)) n
      ⟨d, F.encode d ((xA : ZMod (F.order d)) • F.generator d), F.encode d 0⟩
      r₀.val (signcryptScalar F v d k r₀.val xA) bit hm hpadLen
      (Function.update (Function.update (fun _ => none) (.kdf, F.encode d 0) (some pad))
        (.hash, encSigncryptHashQuery ⟨F.encode d 0,
          if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)⟩)
        (some (encNat r₀.val)))
      (F.encode d 0) (by simp) (by rw [Function.update_of_ne (hne _), Function.update_self])
    simpa only [PMF.map, Function.comp_def, PMF.bind_pure_comp] using hrun
  · simp only [hx0, ↓reduceIte]
    have hne0 : F.encode d ((xB : ZMod (F.order d)) • F.generator d) ≠ F.encode d 0 := fun h => by
      have henc : (xB : ZMod (F.order d)) • F.generator d =
          (0 : ZMod (F.order d)) • F.generator d := by
        simpa only [zero_smul] using F.encode_injective d h
      have hsm := F.smul_generator_injective d henc
      have hv := congrArg ZMod.val hsm
      rw [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hxB), ZMod.val_zero] at hv
      exact hx0 hv
    rw [← PMF.bind_const (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (signcryptOracleProb F v msgLen n d
        (F.encode d ((xB : ZMod (F.order d)) • F.generator d)) xA
        (if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n))) (fun _ => none))
      (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨cStar, cache₂⟩ _ => ?_
    simpa [PMF.map, Function.comp_def, PMF.bind_pure_comp] using
      runWith_oneKdfGuess_of_false F msgLen (romDist F msgLen n d) _ _ cache₂
        (by simp [beq_eq_false_iff_ne.mpr hne0])

/-- Exact distinguishing advantage of `signcryptZeroKeyAdversary F d msgLen` on
`setup n = PMF.pure d` whenever `1 ≤ msgLen n`: `(ProbComp.eval (F.sampleExp n d) 0).toNNReal`. -/
theorem advantage_signcryptROMGame_zeroKey_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F d msgLen) false n)
      (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F d msgLen) true n) =
      (ProbComp.eval (F.sampleExp n d) 0).toNNReal := by
  rw [eval_signcryptZeroKey_constSetup F v d hm false,
    eval_signcryptZeroKey_constSetup F v d hm true]
  have hF : ((ProbComp.eval (F.sampleExp n d)).bind fun xB =>
      if xB = 0 then PMF.pure false else PMF.pure false) = PMF.pure false := by
    simp [PMF.bind_const]
  have hT : ((ProbComp.eval (F.sampleExp n d)).bind fun xB =>
      if xB = 0 then PMF.pure true else PMF.pure false) true =
      ProbComp.eval (F.sampleExp n d) 0 := by
    rw [PMF.bind_apply, tsum_eq_single 0]
    · simp
    · intro x hx
      simp [hx]
  rw [hF, Game.advantage_comm, Game.advantage_pure_false, Game.succProbability, hT]

/-- Explicit `(F.order d)⁻¹ - 1 / 2 ^ n` advantage lower bound for `signcryptZeroKeyAdversary`
for every `F`, `v`, `d`, and `msgLen n ≥ 1`. -/
theorem inv_order_sub_le_advantage_signcryptROMGame_zeroKey (F : PrimeOrderGroupFamily)
    (v : Variant) (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    (F.order d : ℝ≥0)⁻¹ - 1 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptZeroKeyAdversary F d msgLen) false n)
        (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptZeroKeyAdversary F d msgLen) true n) := by
  rw [advantage_signcryptROMGame_zeroKey_eq F v d hm]
  have happ := F.advantage_bind_sampleExp_le n d (fun t : ZMod (F.order d) =>
    PMF.pure (decide (t = 0)))
  have h0 : ((ProbComp.eval (F.sampleExp n d)).bind fun x =>
      PMF.pure (decide ((x : ZMod (F.order d)) = 0))) true =
      ProbComp.eval (F.sampleExp n d) 0 := by
    rw [PMF.bind_apply, tsum_eq_single 0]
    · simp
    · intro x hx
      by_cases hsup : x ∈ (ProbComp.eval (F.sampleExp n d)).support
      · have hne : (x : ZMod (F.order d)) ≠ 0 := fun hz =>
          hx (by simpa [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hsup)]
            using congrArg ZMod.val hz)
        simp [hne]
      · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hsup)]
  have hunif : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
      PMF.pure (decide (x = 0))) true = ((F.order d : ℝ≥0)⁻¹ : ℝ≥0∞) := by
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simp [ZMod.card]
  have hcoe : (ProbComp.eval (F.sampleExp n d) 0).toReal - (F.order d : ℝ)⁻¹ ≥
      -(1 / (2 : ℝ) ^ n) := by
    have h1 := NNReal.coe_le_coe.mpr happ
    rw [Game.coe_advantage, Game.succProbability, Game.succProbability, h0, hunif,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_coe] at h1
    change |(ProbComp.eval (F.sampleExp n d) 0).toReal - (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)| ≤
      ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) at h1
    push_cast at h1
    linarith [(abs_le.mp h1).1]
  by_cases hle : (F.order d : ℝ≥0)⁻¹ ≤ 1 / (2 : ℝ≥0) ^ n
  · rw [tsub_eq_zero_of_le hle]
    exact zero_le
  · rw [← NNReal.coe_le_coe, NNReal.coe_sub (not_le.mp hle).le]
    push_cast
    linarith

/-- **Universal constant-setup refutation:** for every `F`, variant `v`, fixed group `d`, and
unary polynomial-time `msgLen` eventually `≥ 1`, `SigncryptROMOneTimeINDCPA` fails for
`setup n = PMF.pure d`. -/
theorem not_signcryptROMOneTimeINDCPA_constSetup (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hm : ∀ᶠ n in Filter.atTop, 1 ≤ msgLen n) :
    ¬ SigncryptROMOneTimeINDCPA F v (fun _ => PMF.pure d) msgLen := by
  intro hsec
  have hneg := hsec (signcryptZeroKeyAdversary F d msgLen)
    (isPPT_signcryptZeroKeyAdversary F d hmsgLen)
  have hq0 : (0 : ℝ≥0) < (1 / (2 * F.order d : ℝ≥0)) := by
    have hpos : 0 < F.order d := (F.prime_order d).pos
    positivity
  have hpow : ∀ᶠ n in Filter.atTop, (1 / (2 : ℝ≥0) ^ n) ≤ 1 / (2 * F.order d : ℝ≥0) := by
    refine Filter.eventually_atTop.mpr ⟨2 * F.order d, fun n hn => ?_⟩
    have hge : 2 * F.order d ≤ 2 ^ n :=
      (Nat.lt_pow_self Nat.one_lt_two).le.trans (Nat.pow_le_pow_right (by omega) hn)
    have hpos : (0 : ℝ≥0) < 2 * F.order d := by
      have := (F.prime_order d).pos
      positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hge)
  have hlt := (Filter.eventually_map.mp ((hneg 0) (Iio_mem_nhds hq0))).and (hm.and hpow)
  rcases hlt.exists with ⟨n, hbound, hmn, hnPow⟩
  simp only [pow_zero, one_mul] at hbound
  have hadv := inv_order_sub_le_advantage_signcryptROMGame_zeroKey F v d hmn
  have hfloor : (1 / (2 * F.order d : ℝ≥0)) ≤ (F.order d : ℝ≥0)⁻¹ - 1 / (2 : ℝ≥0) ^ n := by
    have hpos : (0 : ℝ) < F.order d := by exact_mod_cast (F.prime_order d).pos
    rw [← NNReal.coe_le_coe] at hnPow ⊢
    push_cast at hnPow ⊢
    have hhalf : (1 / (2 * (F.order d : ℝ))) ≤ (F.order d : ℝ)⁻¹ - 1 / (2 * (F.order d : ℝ)) := by
      field_simp; linarith
    exact hhalf.trans (tsub_le_tsub_left hnPow _ |>.trans (le_max_left _ _))
  exact absurd (hfloor.trans hadv) (not_le_of_gt hbound)

/-! #### 5b. Bounded-order `1`-query exhaustive attack (`q = 0` vs `q = 1` separation) -/

private def findExpWord (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if F.smul (d, k + 1, F.encode d (F.generator d)) == pk then k + 1
    else findExpWord F d pk k

@[fun_prop] private theorem computableInPolyTime_findExpWord (F : PrimeOrderGroupFamily) (M : ℕ) :
    ComputableInPolyTime (fun p : F.Desc × List Bool => findExpWord F p.1 p.2 M)
      (encProd F.encDesc encBits) encNat := by
  induction M with
  | zero => dsimp only [findExpWord]; fun_prop
  | succ k ih => dsimp only [findExpWord]; fun_prop

private theorem findExpWord_eq_of_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d)) :
    ∀ k : ℕ, α.val ≤ k →
      ((findExpWord F d (F.encode d (α • F.generator d)) k : ℕ) : ZMod (F.order d)) = α
  | 0, hle => by
    have hz : α = 0 := by rw [← ZMod.natCast_zmod_val α, Nat.le_zero.mp hle, Nat.cast_zero]
    simp [findExpWord, hz]
  | k + 1, hle => by
    dsimp only [findExpWord]
    by_cases hmatch : (F.smul (d, k + 1, F.encode d (F.generator d)) ==
        F.encode d (α • F.generator d)) = true
    · simp only [hmatch, ↓reduceIte]
      have heq : F.encode d (((k + 1 : ℕ) : ZMod (F.order d)) • F.generator d) =
          F.encode d (α • F.generator d) := by
        simpa [F.smul_encode] using beq_iff_eq.mp hmatch
      exact F.smul_generator_injective d (F.encode_injective d heq)
    · simp only [hmatch]
      have hne : α.val ≠ k + 1 := fun hval => hmatch (by
        simp [F.smul_encode, ← hval])
      exact findExpWord_eq_of_le F d α k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle hne))

private theorem recoverKeyWord_signcryptScalar (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (xA k : ℕ) (r : ZMod (F.order d)) {xB₀ : ZMod (F.order d)} {xB : ℕ}
    (hxB : (xB : ZMod (F.order d)) = xB₀)
    (hk : (k : ZMod (F.order d)) ≠ 0)
    (hden : signcryptDenZMod v (xA : ZMod (F.order d)) r ≠ 0) :
    recoverKeyWord F v d (F.encode d ((xA : ZMod (F.order d)) • F.generator d)) xB r.val
        (signcryptScalar F v d k r.val xA) =
      F.smul (d, k, F.encode d (xB₀ • F.generator d)) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hs : (signcryptScalar F v d k r.val xA : ZMod (F.order d)) =
      (k : ZMod (F.order d)) * (signcryptDenZMod v (xA : ZMod (F.order d)) r)⁻¹ := by
    rw [signcryptScalar_cast_eq F v d k r.val xA, ZMod.natCast_zmod_val]
    cases v <;> rfl
  have _ := hk
  cases v
  · dsimp only [recoverKeyWord]
    simp only [F.smul_encode, F.add_encode, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
      hs, hxB]
    have hfac : (k : ZMod (F.order d)) * (signcryptDenZMod .sdss1 (xA : ZMod (F.order d)) r)⁻¹ *
        xB₀ * ((xA : ZMod (F.order d)) + r) = (k : ZMod (F.order d)) * xB₀ := by
      have hd : r + (xA : ZMod (F.order d)) ≠ 0 := hden
      dsimp only [signcryptDenZMod]
      calc (k : ZMod (F.order d)) * (r + (xA : ZMod (F.order d)))⁻¹ * xB₀ *
          ((xA : ZMod (F.order d)) + r) =
            (k : ZMod (F.order d)) * xB₀ *
              ((r + (xA : ZMod (F.order d)))⁻¹ * (r + (xA : ZMod (F.order d)))) := by ring
        _ = (k : ZMod (F.order d)) * xB₀ := by rw [inv_mul_cancel₀ hd, mul_one]
    rw [← add_smul, smul_smul, hfac, smul_smul]
  · dsimp only [recoverKeyWord]
    simp only [F.smul_encode, F.add_encode, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
      hs, hxB]
    have hsum : F.generator d + (r * (xA : ZMod (F.order d))) • F.generator d =
        (1 + r * (xA : ZMod (F.order d))) • F.generator d := by
      rw [add_smul, one_smul]
    have hfac : (k : ZMod (F.order d)) * (signcryptDenZMod .sdss2 (xA : ZMod (F.order d)) r)⁻¹ *
        xB₀ * (1 + r * (xA : ZMod (F.order d))) = (k : ZMod (F.order d)) * xB₀ := by
      have hd : 1 + (xA : ZMod (F.order d)) * r ≠ 0 := hden
      dsimp only [signcryptDenZMod]
      calc (k : ZMod (F.order d)) * (1 + (xA : ZMod (F.order d)) * r)⁻¹ * xB₀ *
          (1 + r * (xA : ZMod (F.order d))) =
            (k : ZMod (F.order d)) * xB₀ *
              ((1 + (xA : ZMod (F.order d)) * r)⁻¹ * (1 + (xA : ZMod (F.order d)) * r)) := by ring
        _ = (k : ZMod (F.order d)) * xB₀ := by rw [inv_mul_cancel₀ hd, mul_one]
    rw [smul_smul r (xA : ZMod (F.order d)) _, hsum, smul_smul, hfac, smul_smul]

/-- Explicit `(0, 1)`-query exhaustive-search outsider adversary against any bounded-order group
`F.order d ≤ M`: searches `xB ≤ M`, recovers `K = (s * xB) • base` via `recoverKeyWord`, and
queries `.kdf` once to unmask `ct*`. -/
noncomputable def signcryptSmallOrderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (M : ℕ) : WordSigncryptAdversary F where
  choose n _ := pure ⟨zeroBits (msgLen n), oneHeadBits (msgLen n), []⟩
  guess := oneKdfGuess F msgLen fun input =>
    let d := input.publicKeys.groupParameters
    let xB := findExpWord F d input.publicKeys.receiverPublicKey M
    (true, recoverKeyWord F v d input.publicKeys.senderPublicKey xB
      input.ciphertext.r input.ciphertext.s)

/-- `signcryptSmallOrderAdversary` is uniform strict oracle PPT for every fixed `M` whenever
`msgLen` is computable in unary polynomial time. -/
theorem isPPT_signcryptSmallOrderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) (M : ℕ) :
    (signcryptSmallOrderAdversary F v msgLen M).IsPPT := by
  have _ := computableInPolyTime_findExpWord F M
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F =>
        (⟨zeroBits (msgLen x.1), oneHeadBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hkey : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        recoverKeyWord F v inp.publicKeys.groupParameters inp.publicKeys.senderPublicKey
          (findExpWord F inp.publicKeys.groupParameters inp.publicKeys.receiverPublicKey M)
          inp.ciphertext.r inp.ciphertext.s)
        (encSigncryptGuessInput F) encBits := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen ComputableInPolyTime.id'
      (ComputableInPolyTime.const true) hkey).congr fun inp _ _ _ => by
      simp [signcryptSmallOrderAdversary, oneKdfGuess]

/-- `signcryptSmallOrderAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptSmallOrderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (M n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F) :
    ((signcryptSmallOrderAdversary F v msgLen M).choose n pks).IsQueryBounded 0 ∧
      ((signcryptSmallOrderAdversary F v msgLen M).guess inp).IsQueryBounded 1 := by
  dsimp only [signcryptSmallOrderAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

private theorem smallOrder_good_run_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {M n : ℕ} (hM : F.order d ≤ M) (hm : 1 ≤ msgLen n)
    (bit : Bool) (xA xB k : ℕ) (hk : (k : ZMod (F.order d)) ≠ 0)
    (r₀ : ZMod (F.order d))
    (hden : signcryptDenZMod v (xA : ZMod (F.order d)) r₀ ≠ 0)
    (pad : List Bool) (hpad : pad.length = msgLen n) :
    let yAWord := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
    let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
    let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
    let shared := F.smul (d, k, yBWord)
    let cache₂ := Function.update
      (Function.update (fun _ => (none : Option (List Bool))) (.kdf, shared) (some pad))
      (.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
    (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      ((signcryptSmallOrderAdversary F v msgLen M).guess
        ⟨n, ⟨d, yAWord, yBWord⟩,
          ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val, signcryptScalar F v d k r₀.val xA⟩,
          []⟩) cache₂).map Prod.fst = PMF.pure bit := by
  intro yAWord yBWord mBit shared cache₂
  have hne : (SigncryptOp.kdf, shared) ≠
      (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) := fun h => by cases h
  have hkey := recoverKeyWord_signcryptScalar F v d xA k r₀
    (findExpWord_eq_of_le F d (xB : ZMod (F.order d)) M
      (Nat.le_trans (Nat.le_of_lt (ZMod.val_lt _)) hM)) hk hden
  exact runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d)
    (fun input => (true, recoverKeyWord F v input.publicKeys.groupParameters
      input.publicKeys.senderPublicKey
      (findExpWord F input.publicKeys.groupParameters input.publicKeys.receiverPublicKey M)
      input.ciphertext.r input.ciphertext.s))
    n ⟨d, yAWord, yBWord⟩ r₀.val (signcryptScalar F v d k r₀.val xA) bit hm hpad cache₂ shared
    (by dsimp only [yAWord, yBWord, shared] at hkey ⊢; exact Prod.ext rfl hkey)
    (by dsimp only [cache₂]; rw [Function.update_of_ne hne, Function.update_self])

/-- **Small-order `1`-query break (`q = 0` vs `q = 1` separation):** whenever `F.order d ≤ M` and
`1 ≤ msgLen n`, `signcryptSmallOrderAdversary F v msgLen M` achieves advantage at least
`1 - 4 / (F.order d : ℝ≥0) - 2 / 2 ^ n` with `0` queries in `choose` and `1` query in `guess`. -/
private noncomputable def signcryptConstChooseEval (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool)
    (xA xB k : ℕ) (pad : List Bool) (r₀ : ZMod (F.order d)) : Game :=
  let yAWord := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
  let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
  let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
  let shared := F.smul (d, k, yBWord)
  let cache₂ := Function.update
    (Function.update (fun _ => (none : Option (List Bool))) (.kdf, shared) (some pad))
    (.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
  (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
    (guessFn ⟨n, ⟨d, yAWord, yBWord⟩,
      ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val,
        signcryptScalar F v d k r₀.val xA⟩, []⟩ xA) cache₂).map Prod.fst

private theorem eval_constChoose_signcryptOracleD (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) {n : ℕ} (hm : 1 ≤ msgLen n) (bit : Bool)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool) :
    ((ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpA =>
      (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
        let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
        let dist := romDist F msgLen n d
        let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
        (ProbOracleComp.runWith (RandomOracle.answer dist)
          (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit)
          (fun _ => none)).bind fun ⟨cStar, cache₂⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (guessFn ⟨n, pks, cStar, []⟩ kpA.secretKey) cache₂).map Prod.fst) =
      ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
        (ProbComp.eval (F.sampleExp n d)).bind fun xB =>
          (ProbComp.eval (F.sampleExp n d)).bind fun k =>
            (BitString.uniformList (msgLen n)).bind fun pad =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
                signcryptConstChooseEval F v d msgLen n bit guessFn xA xB k pad r₀) := by
  have _ := hm
  simp only [signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, F.smul_encode,
    signcryptOracleProb, signcryptOracleWithNonce, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, RandomOracle.answer, romDist, BitString.eval_sampleList, pmf_norm,
    Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun xA _ =>
    PMF.bind_congr_on_support _ _ _ fun xB _ =>
    PMF.bind_congr_on_support _ _ _ fun k _ =>
    PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
  have hne : ∀ kq hq : List Bool, (SigncryptOp.kdf, kq) ≠ (SigncryptOp.hash, hq) :=
    fun _ _ h => by cases h
  simp only [Function.update_of_ne (hne _ _).symm, pmf_norm, Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
  simp only [signcryptConstChooseEval, F.smul_encode,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hpad).le,
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt r₀).le),
    ofBits_encNat, Nat.mod_eq_of_lt (ZMod.val_lt r₀), signcryptWithCoinsDet,
    PMF.map, Function.comp_def]

open Classical in
private theorem signcryptConstChoose_prob_bounds (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) {n : ℕ} (hm : 1 ≤ msgLen n)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool)
    (Bad : ℕ → ℕ → ZMod (F.order d) → Prop) [∀ xA k r₀, Decidable (Bad xA k r₀)]
    {δ : ℝ≥0∞}
    (hgood : ∀ bit xA xB k pad r₀, pad.length = msgLen n → ¬ Bad xA k r₀ →
      signcryptConstChooseEval F v d msgLen n bit guessFn xA xB k pad r₀ = PMF.pure bit)
    (hbad : ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
      (ProbComp.eval (F.sampleExp n d)).bind fun k =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide (Bad xA k r₀))) true ≤ δ) :
    let gameD := fun bit : Bool =>
      (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpA =>
        (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
          let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
          let dist := romDist F msgLen n d
          let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit)
            (fun _ => none)).bind fun ⟨cStar, cache₂⟩ =>
            (ProbOracleComp.runWith (RandomOracle.answer dist)
              (guessFn ⟨n, pks, cStar, []⟩ kpA.secretKey) cache₂).map Prod.fst
    (gameD false) true ≤ δ ∧ 1 ≤ (gameD true) true + δ := by
  intro gameD
  let draw : PMF (ℕ × ℕ × ℕ × List Bool × ZMod (F.order d)) := do
    let xA ← ProbComp.eval (F.sampleExp n d)
    let xB ← ProbComp.eval (F.sampleExp n d)
    let k ← ProbComp.eval (F.sampleExp n d)
    let pad ← BitString.uniformList (msgLen n)
    let r₀ ← PMF.uniformOfFintype (ZMod (F.order d))
    return (xA, xB, k, pad, r₀)
  let badT (t : ℕ × ℕ × ℕ × List Bool × ZMod (F.order d)) : Prop := Bad t.1 t.2.2.1 t.2.2.2.2
  have hflat (bit : Bool) : gameD bit = draw.bind fun ⟨xA, xB, k, pad, r₀⟩ =>
      signcryptConstChooseEval F v d msgLen n bit guessFn xA xB k pad r₀ := by
    simpa [gameD, draw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind] using
      eval_constChoose_signcryptOracleD F v d msgLen hm bit guessFn
  have hgoodT : ∀ bit, ∀ t ∈ draw.support, ¬ badT t →
      signcryptConstChooseEval F v d msgLen n bit guessFn t.1 t.2.1 t.2.2.1 t.2.2.2.1
        t.2.2.2.2 = PMF.pure bit := by
    rintro bit ⟨xA, xB, k, pad, r₀⟩ ht hnb
    simp only [draw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
    rcases ht with ⟨xA', -, xB', -, k', -, pad', hpad', r₀', -, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, heq3⟩
    rcases Prod.mk.inj heq3 with ⟨rfl, heq4⟩
    rcases Prod.mk.inj heq4 with ⟨rfl, rfl⟩
    exact hgood bit xA xB k pad r₀ (BitString.length_of_mem_support_uniformList hpad') hnb
  have hbad' : (draw.bind fun t => PMF.pure (decide (badT t))) true ≤ δ := by
    have hdraw : draw.bind (fun t => PMF.pure (decide (badT t))) =
        (ProbComp.eval (F.sampleExp n d)).bind fun xA =>
          (ProbComp.eval (F.sampleExp n d)).bind fun k =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
              PMF.pure (decide (Bad xA k r₀)) := by
      simp only [draw, badT, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun xA _ => ?_
      refine Eq.trans (PMF.bind_const (ProbComp.eval (F.sampleExp n d))
        ((ProbComp.eval (F.sampleExp n d)).bind fun k =>
          (BitString.uniformList (msgLen n)).bind fun _ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
              PMF.pure (decide (Bad xA k r₀)))) ?_
      refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
      exact PMF.bind_const (BitString.uniformList (msgLen n))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide (Bad xA k r₀)))
    rw [hdraw]
    exact hbad
  refine ⟨?_, ?_⟩
  · rw [hflat false]
    exact (bind_apply_true_le_of_good draw _ badT fun ⟨xA, xB, k, pad, r₀⟩ ht hnb => by
      simp [hgoodT false (xA, xB, k, pad, r₀) ht hnb]).trans hbad'
  · rw [hflat true]
    exact (one_le_bind_apply_true_add_of_good draw _ badT fun ⟨xA, xB, k, pad, r₀⟩ ht hnb => by
      simp [hgoodT true (xA, xB, k, pad, r₀) ht hnb]).trans (add_le_add le_rfl hbad')

open Classical in
private theorem prob_zero_or_den_le (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (n : ℕ) :
    ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
      (ProbComp.eval (F.sampleExp n d)).bind fun k =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide ((k : ZMod (F.order d)) = 0 ∨
            signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))) true ≤
      (((2 / (F.order d : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hdisj : ∀ P Q : Prop, ∀ [Decidable P] [Decidable Q],
      PMF.pure (decide (P ∨ Q)) true ≤ PMF.pure (decide P) true + PMF.pure (decide Q) true := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have hk0 : ((ProbComp.eval (F.sampleExp n d)).bind fun k =>
      PMF.pure (decide ((k : ZMod (F.order d)) = 0))) true ≤
      ((F.order d : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ n : ℝ≥0) := by
    have h1 := NNReal.coe_le_coe.mpr
      (F.advantage_bind_sampleExp_le n d fun t : ZMod (F.order d) => PMF.pure (decide (t = 0)))
    have hunif : Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun t =>
        PMF.pure (decide (t = 0))) = (F.order d : ℝ≥0)⁻¹ := by
      simp [Game.succProbability, ZMod.card]
    rw [Game.coe_advantage, hunif] at h1
    have hsucc : Game.succProbability ((ProbComp.eval (F.sampleExp n d)).bind fun k =>
        PMF.pure (decide ((k : ZMod (F.order d)) = 0))) ≤
        (F.order d : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ n := by
      rw [← NNReal.coe_le_coe]; push_cast at h1 ⊢; linarith [(abs_le.mp h1).2]
    rwa [← ENNReal.coe_le_coe, Game.succProbability,
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top (by simp) (PMF.coe_le_one _ true))] at hsucc
  have hden : ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
        PMF.pure (decide (signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    exact (tsum_le_tsum fun xA : ℕ => mul_le_mul_of_nonneg_left
      (prob_signcryptDen_eq_zero_le v _) zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hr (xA k : ℕ) : (∑' r₀ : ZMod (F.order d),
      (PMF.uniformOfFintype (ZMod (F.order d))) r₀ *
        (PMF.pure (decide ((k : ZMod (F.order d)) = 0 ∨
          signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))) true) ≤
      (PMF.pure (decide ((k : ZMod (F.order d)) = 0))) true +
        ∑' r₀ : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) r₀ *
          (PMF.pure (decide (signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))) true :=
    (tsum_le_tsum fun r₀ => mul_le_mul_of_nonneg_left
      (hdisj ((k : ZMod (F.order d)) = 0) (signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))
      zero_le).trans_eq (by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hsplit : ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
      (ProbComp.eval (F.sampleExp n d)).bind fun k =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide ((k : ZMod (F.order d)) = 0 ∨
            signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))) true ≤
      ((ProbComp.eval (F.sampleExp n d)).bind fun k =>
        PMF.pure (decide ((k : ZMod (F.order d)) = 0))) true +
      ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide (signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0))) true := by
    simp only [PMF.bind_apply]
    refine (tsum_le_tsum fun xA : ℕ => mul_le_mul_of_nonneg_left (tsum_le_tsum fun k : ℕ =>
      mul_le_mul_of_nonneg_left (hr xA k) zero_le) zero_le).trans_eq ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact (hsplit.trans (add_le_add hk0 hden)).trans_eq (by
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hq0, ENNReal.coe_natCast,
      ENNReal.coe_ofNat, div_eq_mul_inv]
    ring)

open Classical in
/-- **Small-order `1`-query break (`q = 0` vs `q = 1` separation):** whenever `F.order d ≤ M` and
`1 ≤ msgLen n`, `signcryptSmallOrderAdversary F v msgLen M` achieves advantage at least
`1 - 4 / (F.order d : ℝ≥0) - 2 / 2 ^ n` with `0` queries in `choose` and `1` query in `guess`. -/
theorem advantage_signcryptROMGame_smallOrder_ge (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {M n : ℕ} (hM : F.order d ≤ M) (hm : 1 ≤ msgLen n) :
    1 - 4 / (F.order d : ℝ≥0) - 2 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptSmallOrderAdversary F v msgLen M) false n)
        (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptSmallOrderAdversary F v msgLen M) true n) := by
  have hlen0 : (zeroBits (msgLen n)).length = msgLen n := length_zeroBits (msgLen n)
  have hlen1 : (oneHeadBits (msgLen n)).length = msgLen n := length_oneHeadBits hm
  let Bad (xA k : ℕ) (r₀ : ZMod (F.order d)) : Prop :=
    (k : ZMod (F.order d)) = 0 ∨ signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0
  have hbnd := signcryptConstChoose_prob_bounds F v d msgLen hm
    (fun inp _ => (signcryptSmallOrderAdversary F v msgLen M).guess inp) Bad
    (fun bit xA xB k pad r₀ hpad hnb => by
      rw [not_or] at hnb
      exact smallOrder_good_run_eq F v d hM hm bit xA xB k hnb.1 r₀ hnb.2 pad hpad)
    (prob_zero_or_den_le F v d n)
  have hgame (bit : Bool) : signcryptROMGame F v (fun _ => PMF.pure d) msgLen
      (signcryptSmallOrderAdversary F v msgLen M) bit n =
      ((ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpA =>
        (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
          let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
          let dist := romDist F msgLen n d
          let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit)
            (fun _ => none)).bind fun ⟨cStar, cache₂⟩ =>
            (ProbOracleComp.runWith (RandomOracle.answer dist)
              ((signcryptSmallOrderAdversary F v msgLen M).guess ⟨n, pks, cStar, []⟩)
              cache₂).map Prod.fst) := by
    simp [signcryptROMGame, signcryptSmallOrderAdversary, ProbOracleComp.runWith_pure, hlen0,
      hlen1, PMF.map, Function.comp_def]
  dsimp only at hbnd
  rw [← hgame false, ← hgame true] at hbnd
  have hadv := le_advantage_of_prob_bounds hbnd.1 hbnd.2
  refine le_trans ?_ hadv
  rw [tsub_tsub]
  exact le_of_eq (congrArg (1 - ·) (by ring))

/-- **Concrete `Game.IndistinguishableWithin` refutation from small order:** whenever
`msgLen` is unary polynomial-time, `F.order d ≤ M`, and `1 ≤ msgLen n`, no concrete error bound
strictly below `1 - 4 / (F.order d : ℝ≥0) - 2 / 2 ^ n` at `(0, 1)` queries can hold for
`Game.IndistinguishableWithin` over `WordSigncryptAdversary.IsPPT` adversaries bounded by
`ProbOracleComp.IsQueryBounded`. -/
theorem not_signcryptIndistinguishableWithin_of_smallOrder (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {M n : ℕ} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hM : F.order d ≤ M) (hm : 1 ≤ msgLen n)
    (hlt : ε n (0, 1) < 1 - 4 / (F.order d : ℝ≥0) - 2 / (2 : ℝ≥0) ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun A k => signcryptROMGame F v (fun _ => PMF.pure d) msgLen A false k)
        (fun A k => signcryptROMGame F v (fun _ => PMF.pure d) msgLen A true k)
        (fun k (q : ℕ × ℕ) (A : WordSigncryptAdversary F) =>
          A.IsPPT ∧
            ∀ pks inp, (A.choose k pks).IsQueryBounded q.1 ∧ (A.guess inp).IsQueryBounded q.2)
        ε :=
  Game.IndistinguishableWithin.not_of_lt n (0, 1) (signcryptSmallOrderAdversary F v msgLen M)
    ⟨isPPT_signcryptSmallOrderAdversary F v hmsgLen M,
      fun pks inp => isQueryBounded_signcryptSmallOrderAdversary F v msgLen M n pks inp⟩
    (hlt.trans_le (advantage_signcryptROMGame_smallOrder_ge F v d hM hm))

/-! #### 5c. Insider `xA`-exposure `1`-query attack (arbitrary group families) -/

/-- Two-stage word-level ROM adversary for insider one-time signcryption confidentiality (also
receiving the sender's secret scalar `kpA.secretKey`). -/
structure WordSigncryptInsiderAdversary (F : PrimeOrderGroupFamily) where
  /-- Choose two equal-length challenge messages `(m₀, m₁)` and state given `(n, pks, xA)`. -/
  choose : ℕ → SigncryptPublicKeys F → ℕ → FunctionOracleComp SigncryptOp SigncryptChoice
  /-- Distinguish `m₀` from `m₁` given `(n, pks, c*, st)` and sender key `xA`. -/
  guess : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool

/-- Both stages of `WordSigncryptInsiderAdversary` are uniform strict oracle PPT. -/
@[expose] def WordSigncryptInsiderAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : WordSigncryptInsiderAdversary F) : Prop :=
  IsOraclePPTOn (encProd encUnary (encProd (encSigncryptPublicKeys F) encNat)) encSigncryptChoice
    (fun x => A.choose x.1 x.2.1 x.2.2) ∧
  IsOraclePPTOn (encProd (encSigncryptGuessInput F) encNat) encBool
    (fun x => A.guess x.1 x.2)

/-- Insider one-time ROM IND-CPA experiment for Zheng signcryption exposing `kpA.secretKey` to the
adversary alongside honest sender/receiver public keys and a single challenge ciphertext. -/
@[expose] noncomputable def signcryptInsiderROMGame (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (A : WordSigncryptInsiderAdversary F)
    (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
    let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
    let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
    let dist := romDist F msgLen n d
    let (choice, cache₁) ← ProbOracleComp.runWith (RandomOracle.answer dist)
      (A.choose n pks kpA.secretKey) (fun _ => none)
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      let mBit := if bit then choice.rightMessage else choice.leftMessage
      let (cStar, cache₂) ← ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
      let (guessBit, _) ← ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩ kpA.secretKey) cache₂
      return guessBit
    else
      PMF.pure false

/-- Insider one-time ROM IND-CPA security for Zheng signcryption (false for both `SDSS1` and
`SDSS2`). -/
@[expose] def SigncryptInsiderROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : WordSigncryptInsiderAdversary F, A.IsPPT →
    Negligible fun n =>
      Game.advantage (signcryptInsiderROMGame F v setup msgLen A false n)
        (signcryptInsiderROMGame F v setup msgLen A true n)

private def insiderKeyWord (F : PrimeOrderGroupFamily) (v : Variant)
    (inp : SigncryptGuessInput F) (xA : ℕ) : List Bool :=
  let d := inp.publicKeys.groupParameters
  let q := F.order d
  let den := match v with
    | .sdss1 => (inp.ciphertext.r + xA) % q
    | .sdss2 => (1 + xA * inp.ciphertext.r) % q
  F.smul (d, (inp.ciphertext.s * den) % q, inp.publicKeys.receiverPublicKey)

@[fun_prop] private theorem computableInPolyTime_insiderKeyWord (F : PrimeOrderGroupFamily)
    (v : Variant) :
    ComputableInPolyTime (fun p : SigncryptGuessInput F × ℕ => insiderKeyWord F v p.1 p.2)
      (encProd (encSigncryptGuessInput F) encNat) encBits := by
  cases v <;> unfold insiderKeyWord <;> realize_ppt

/-- Explicit `(0, 1)`-query insider adversary recovering `k = s * den mod q` from `xA` and
querying `.kdf` at `k • yB` to decrypt the challenge ciphertext. -/
noncomputable def signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) : WordSigncryptInsiderAdversary F where
  choose n _ _ := pure ⟨zeroBits (msgLen n), oneHeadBits (msgLen n), []⟩
  guess inp xA := oneKdfGuess F msgLen (fun i => (true, insiderKeyWord F v i xA)) inp

/-- `signcryptInsiderAdversary` is uniform strict oracle PPT whenever `msgLen` is computable in
unary polynomial time. -/
theorem isPPT_signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptInsiderAdversary F v msgLen).IsPPT := by
  have _ := computableInPolyTime_insiderKeyWord F v
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F × ℕ =>
        (⟨zeroBits (msgLen x.1), oneHeadBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encProd (encSigncryptPublicKeys F) encNat)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have htoGuess : ComputableInPolyTime (fun p : SigncryptGuessInput F × ℕ => p.1)
        (encProd (encSigncryptGuessInput F) encNat) (encSigncryptGuessInput F) := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen htoGuess
      (ComputableInPolyTime.const true) (computableInPolyTime_insiderKeyWord F v)).congr
      fun p _ _ _ => by simp [signcryptInsiderAdversary, oneKdfGuess]

/-- `signcryptInsiderAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F)
    (xA : ℕ) :
    ((signcryptInsiderAdversary F v msgLen).choose n pks xA).IsQueryBounded 0 ∧
      ((signcryptInsiderAdversary F v msgLen).guess inp xA).IsQueryBounded 1 := by
  dsimp only [signcryptInsiderAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

open Classical in
/-- **Insider sender-key-exposure advantage lower bound:** for every `F`, variant `v`, setup
`setup`, and `n` with `1 ≤ msgLen n`, `signcryptInsiderAdversary` breaks `signcryptInsiderROMGame`
with advantage at least `1 - 2 * setupInvOrderAvg F setup n`. -/
theorem advantage_signcryptInsiderROMGame_ge (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    1 - 2 * setupInvOrderAvg F setup n ≤
      Game.advantage (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) false n)
        (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) true n) := by
  have hlen0 : (zeroBits (msgLen n)).length = msgLen n := length_zeroBits (msgLen n)
  have hlen1 : (oneHeadBits (msgLen n)).length = msgLen n := length_oneHeadBits hm
  have hd_bnd (d : F.Desc) :=
    have _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    signcryptConstChoose_prob_bounds F v d msgLen hm (signcryptInsiderAdversary F v msgLen).guess
      (fun xA _ r₀ => signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0)
      (fun bit xA xB k pad r₀ hpad hnb => by
        let mBit := if bit then oneHeadBits (msgLen n) else zeroBits (msgLen n)
        let shared := F.smul (d, k, F.encode d ((xB : ZMod (F.order d)) • F.generator d))
        let cache₂ := Function.update
          (Function.update (fun _ => (none : Option (List Bool))) (SigncryptOp.kdf, shared)
            (some pad))
          (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
        have hne : (SigncryptOp.kdf, shared) ≠
          (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) := fun h => by cases h
        have hkey : insiderKeyWord F v ⟨n, ⟨d, F.encode d ((xA : ZMod (F.order d)) • F.generator d),
              F.encode d ((xB : ZMod (F.order d)) • F.generator d)⟩,
            ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val,
              signcryptScalar F v d k r₀.val xA⟩, []⟩ xA = shared := by
          dsimp only [insiderKeyWord, shared]; rw [F.smul_encode, F.smul_encode]
          refine congrArg (F.encode d) (congrArg (· • _) ?_)
          rw [ZMod.natCast_mod, Nat.cast_mul, signcryptScalar_cast_eq, ZMod.natCast_zmod_val]
          cases v <;> dsimp only [signcryptDenZMod] at hnb <;>
            simp [ZMod.natCast_mod, mul_assoc, inv_mul_cancel₀ hnb]
        exact runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d)
          (fun input => (true, insiderKeyWord F v input xA)) n
          ⟨d, F.encode d ((xA : ZMod (F.order d)) • F.generator d),
            F.encode d ((xB : ZMod (F.order d)) • F.generator d)⟩
          r₀.val (signcryptScalar F v d k r₀.val xA) bit hm hpad cache₂ shared
          (Prod.ext rfl hkey)
          (by dsimp only [cache₂]; rw [Function.update_of_ne hne, Function.update_self]))
      (by
        simp only [PMF.bind_const, PMF.bind_apply]
        exact (tsum_le_tsum fun xA : ℕ => mul_le_mul_of_nonneg_left
          (prob_signcryptDen_eq_zero_le v _) zero_le).trans_eq
          (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]))
  dsimp only at hd_bnd
  have havg : (setupInvOrderAvg F setup n : ℝ≥0∞) =
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    rw [setupInvOrderAvg, ENNReal.coe_toNNReal (setupInvOrderAvg_sum_ne_top F setup n)]
  have hF : (signcryptInsiderROMGame F v setup msgLen
      (signcryptInsiderAdversary F v msgLen) false n) true ≤
      (setupInvOrderAvg F setup n : ℝ≥0∞) := by
    rw [havg]
    simp only [signcryptInsiderROMGame, signcryptInsiderAdversary, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hlen0, hlen1, and_self,
      ↓reduceIte, PMF.bind_apply]
    exact tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hd_bnd d).1 zero_le
  have hT : 1 ≤ (signcryptInsiderROMGame F v setup msgLen
      (signcryptInsiderAdversary F v msgLen) true n) true +
      (setupInvOrderAvg F setup n : ℝ≥0∞) := by
    rw [havg]
    simp only [signcryptInsiderROMGame, signcryptInsiderAdversary, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hlen0, hlen1, and_self,
      ↓reduceIte, PMF.bind_apply, ← tsum_add]
    exact (by simp [PMF.tsum_coe] : (1 : ℝ≥0∞) ≤ ∑' d, setup n d * 1).trans
      (tsum_le_tsum fun d => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hd_bnd d).2 zero_le)
  exact le_advantage_of_prob_bounds hF hT

/-- **Insider confidentiality failure (`SDSS1` and `SDSS2`):** exposing sender key `xA` violates
`SigncryptInsiderROMOneTimeINDCPA` on any family/setup where eventually `1 ≤ msgLen n` and
`setupInvOrderAvg F setup n ≤ 1 / 4` (including large-order CDH/DDH groups). -/
theorem not_signcryptInsiderROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hm : ∀ᶠ n in Filter.atTop, 1 ≤ msgLen n)
    (hord : ∀ᶠ n in Filter.atTop, setupInvOrderAvg F setup n ≤ 1 / 4) :
    ¬ SigncryptInsiderROMOneTimeINDCPA F v setup msgLen := by
  intro hsec
  have hneg := hsec (signcryptInsiderAdversary F v msgLen)
    (isPPT_signcryptInsiderAdversary F v hmsgLen)
  have hlt := (Filter.eventually_map.mp ((hneg 0)
    (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2)))).and (hm.and hord)
  rcases hlt.exists with ⟨n, hbound, hmn, hqn⟩
  simp only [pow_zero, one_mul] at hbound
  have hadv := advantage_signcryptInsiderROMGame_ge F v setup hmn
  have hfloor : (1 / 2 : ℝ≥0) ≤ 1 - 2 * setupInvOrderAvg F setup n := by
    have h2 : 2 * setupInvOrderAvg F setup n ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hqn zero_le).trans (by norm_num)
    exact le_tsub_of_add_le_right
      ((add_le_add_right h2 (1 / 2)).trans (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 ≤ 1))
  exact absurd (hfloor.trans hadv) (not_le_of_gt hbound)

end SharpnessWitnesses

end Cslib.Crypto.Signcryption
