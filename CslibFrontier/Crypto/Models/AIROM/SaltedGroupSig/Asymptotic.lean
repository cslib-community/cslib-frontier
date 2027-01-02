/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Reduction Steps for Salted Group Signatures

This module lifts the concrete `(S, T)`-`AI-ROM` signer-anonymity and adaptive traceability
reduction steps of `CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AIROM` to conditional
`Filter.Eventually` `Negligible` reduction steps (not standalone computational security theorems;
for `T >= 1` they assume adversary-indexed `BF-ROM` premises over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914):

* Full-key-exposure signer-anonymity (real-vs-ideal and left-vs-right, in both opener-seed-hitting
  and opener-header-inversion forms) via `PolyLift.negligible_of_airom_poly` with budget family
  `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`.
* Adaptive `q`-query traceability (arbitrary `mskGen`, and uniform `msk` with injective
  `spec.mpkOf`) using the single sharp search-game presampling budget
  `P(n) := (S n + n + 1) * ((q n + 1) * (T n + 2))` with no `d` or `(n + 1) ^ (d + 1)` inflation.

## Main results

* `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonRealIdeal`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonRealIdeal_of_invert`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonLR`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonLR_of_invert`: conditional asymptotic
  `AI-ROM` signer-anonymity reduction steps.
* `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigTrace`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigTrace_of_injective`: conditional sharp
  asymptotic `AI-ROM` traceability reduction steps.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : ℕ → Type}
  {kLen S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (OPK n)] [∀ n, DecidableEq (OPK n)]
  [∀ n, Fintype (Rnd n)] [∀ n, Nonempty (Rnd n)] [∀ n, DecidableEq (Rnd n)]
  [∀ n, Fintype (MPK n)] [∀ n, DecidableEq (MPK n)]
  [∀ n, Fintype (CTHead n)] [∀ n, DecidableEq (CTHead n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (Com n)] [∀ n, DecidableEq (Com n)]
  [∀ n, Fintype (ComRnd n)] [∀ n, Nonempty (ComRnd n)]

private theorem negligible_denom_comb {a b : ℕ → ℝ≥0}
    (hSa : Negligible fun n => (S n : ℝ≥0) / a n)
    (hSb : Negligible fun n => (S n : ℝ≥0) / b n) :
    let denom : ℕ → ℝ≥0 := fun n => ((a n)⁻¹ + (b n)⁻¹)⁻¹
    Negligible (fun n => (S n : ℝ≥0) / denom n) ∧
      ∀ (n : ℕ) (x : ℝ), x / (a n : ℝ) + x / (b n : ℝ) = x / (denom n : ℝ) := by
  intro denom
  refine ⟨?_, fun n x => ?_⟩
  · have heq : (fun n => (S n : ℝ≥0) / denom n) =
        fun n => (S n : ℝ≥0) / a n + (S n : ℝ≥0) / b n := by
      funext n
      simp only [denom, div_eq_mul_inv, inv_inv, mul_add]
    rw [heq]
    exact hSa.add hSb
  · simp only [denom, NNReal.coe_inv, NNReal.coe_add, div_eq_mul_inv, inv_inv]
    ring

/-- Conditional asymptotic `AI-ROM` real-vs-ideal signer-anonymity reduction step (not a standalone
computational anonymity theorem; assumes `hHit` directly on `saltedGroupSigAnonHitExperiment` for
the computationally unbounded `(A n).online σ` without an adversary efficiency class or certified
reduction witness, tracked in #25914; opener-seed-hitting form). -/
public theorem negligible_airom_saltedGroupSigAnonRealIdeal
    (spec : ∀ n, SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (mskGen : ∀ n, ProbComp (MSK n)) (oskGen : ∀ n, ProbComp (OSK n)) (side : Bool)
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Rnd n) : ℝ≥0)))
    (hSk : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ kLen n))
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedGroupSigAnonAdversary (Salt n) (MPK n) (MSK n) (OPK n) (Rnd n) (CTHead n)
      (M n) (Com n) (Resp n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
          (M n) (Com n) (kLen n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedGroupSigAnonHitExperiment (spec n) (mskGen n) (oskGen n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) side (A n))
        (saltedGroupSigAnonIdealGame (spec n) (mskGen n) (oskGen n) (A n)) := by
  obtain ⟨hSD, hcomb⟩ := negligible_denom_comb (S := S)
    (a := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Rnd n) : ℝ≥0))
    (b := fun n => (Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ kLen n) hSR hSk
  let ε' : ℕ → ℕ → ℝ≥0 := fun d n => (T n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n + ε d n
  have hε' : ∀ d, Negligible (ε' d) := fun d => by
    have hTk : Negligible fun n => (T n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n := by
      simpa only [mul_one_div] using hk.polynomiallyBounded_mul hT
    exact hTk.add (hε d)
  refine negligible_of_airom_poly (T_exp := fun n => 2 * T n + 2) (c := 1) (by fun_prop)
    (fun _ => by omega) hSD hε' (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hHit d] with n hAn hHitn hS0
    have hstep : ∀ {s : ℕ} (hs : s = 0)
        (An : SaltedGroupSigAnonAdversary (Salt n) (MPK n) (MSK n) (OPK n) (Rnd n) (CTHead n)
          (M n) (Com n) (Resp n) (State n) (kLen n) s),
        An.IsQueryBounded (T n) →
        (∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
            (M n) (Com n) (kLen n)) (BitString (kLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * (2 * T n + 2))) (σ : BitString s),
          Game.succProbability (bfromGame O
            (saltedGroupSigAnonHitExperiment (spec n) (mskGen n) (oskGen n)) (An.online σ)) ≤
            ε d n) →
        (Game.advantage (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) side An)
          (saltedGroupSigAnonIdealGame (spec n) (mskGen n) (oskGen n) An) : ℝ) ≤
          (1 : ℝ≥0) * (ε' d n : ℝ) := by
      intro s hs An hAn' hHitn'
      subst hs
      let v₀ : SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n) (M n) (Com n)
          (kLen n) → BitString (kLen n) := fun _ _ => false
      have hbf := airom_saltedGroupSigAnonRealIdeal_le_of_zero_advice (spec n) (mskGen n)
        (oskGen n) side An hAn'
      have hhh : (Game.succProbability (bfromGame (⟨∅, Nat.zero_le _, v₀⟩ : BitFixingOracle _ _ _)
          (saltedGroupSigAnonHitExperiment (spec n) (mskGen n) (oskGen n))
          (An.online fun _ => false)) : ℝ) ≤ (ε d n : ℝ) :=
        NNReal.coe_le_coe.mpr (hHitn' ⟨∅, Nat.zero_le _, v₀⟩ fun _ => false)
      rw [airomGame_zero_advice_eq_bfromGame (P := (n + 1) ^ (d + 1) * (0 + n + 1) * (2 * T n + 2))
        _ An v₀ (fun _ => false)] at hbf
      simp only [ε', NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_ofNat]
      linarith
    exact hstep hS0 (A n) hAn hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) :=
      Nat.succ_le_of_lt (by positivity)
    have hbd := airom_saltedGroupSigAnonRealIdeal_le (spec n) (mskGen n) (oskGen n) side (A n) hAn
      hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)
    have hc := hcomb n (((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) : ℕ) : ℝ)
    simp only [ε', NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] at hc ⊢
    linarith

/-- Conditional asymptotic `AI-ROM` real-vs-ideal signer-anonymity reduction step (not a standalone
computational anonymity theorem; assumes `hOW` directly on `saltedGroupSigAnonInvertExperiment` for
the computationally unbounded `(A n).online σ` without an adversary efficiency class or certified
reduction witness, tracked in #25914; opener header inversion form). -/
public theorem negligible_airom_saltedGroupSigAnonRealIdeal_of_invert
    (spec : ∀ n, SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (mskGen : ∀ n, ProbComp (MSK n)) (oskGen : ∀ n, ProbComp (OSK n)) (side : Bool)
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Rnd n) : ℝ≥0)))
    (hSk : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ kLen n))
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedGroupSigAnonAdversary (Salt n) (MPK n) (MSK n) (OPK n) (Rnd n) (CTHead n)
      (M n) (Com n) (Resp n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
          (M n) (Com n) (kLen n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedGroupSigAnonInvertExperiment (spec n) (mskGen n) (oskGen n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) side (A n))
        (saltedGroupSigAnonIdealGame (spec n) (mskGen n) (oskGen n) (A n)) :=
  negligible_airom_saltedGroupSigAnonRealIdeal spec mskGen oskGen side hT hSR hSk hk hε A hA
    fun d => (hOW d).mono fun n hO O σ => by
      rw [bfrom_saltedGroupSigAnonHit_eq_invert O (spec n) (mskGen n) (oskGen n) ((A n).online σ)]
      exact hO O σ

/-- Conditional asymptotic `AI-ROM` left-vs-right signer-anonymity reduction step (not a standalone
computational anonymity theorem; assumes `hHit` directly on `saltedGroupSigAnonHitExperiment` for
the computationally unbounded `(A n).online σ` without an adversary efficiency class or certified
reduction witness, tracked in #25914; opener-seed-hitting form). -/
public theorem negligible_airom_saltedGroupSigAnonLR
    (spec : ∀ n, SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (mskGen : ∀ n, ProbComp (MSK n)) (oskGen : ∀ n, ProbComp (OSK n))
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Rnd n) : ℝ≥0)))
    (hSk : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ kLen n))
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedGroupSigAnonAdversary (Salt n) (MPK n) (MSK n) (OPK n) (Rnd n) (CTHead n)
      (M n) (Com n) (Resp n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
          (M n) (Com n) (kLen n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedGroupSigAnonHitExperiment (spec n) (mskGen n) (oskGen n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) false (A n))
        (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) true (A n)) :=
  negligible_of_le
    ((negligible_airom_saltedGroupSigAnonRealIdeal spec mskGen oskGen false hT hSR hSk hk hε A hA
      hHit).add
      (negligible_airom_saltedGroupSigAnonRealIdeal spec mskGen oskGen true hT hSR hSk hk hε A hA
        hHit))
    fun n => (Game.advantage_triangle _
      (saltedGroupSigAnonIdealGame (spec n) (mskGen n) (oskGen n) (A n)) _).trans_eq (by
        rw [Game.advantage_comm (saltedGroupSigAnonIdealGame (spec n) (mskGen n) (oskGen n) (A n))]
        rfl)

/-- Conditional asymptotic `AI-ROM` left-vs-right signer-anonymity reduction step (not a standalone
computational anonymity theorem; assumes `hOW` directly on `saltedGroupSigAnonInvertExperiment` for
the computationally unbounded `(A n).online σ` without an adversary efficiency class or certified
reduction witness, tracked in #25914; opener header inversion form). -/
public theorem negligible_airom_saltedGroupSigAnonLR_of_invert
    (spec : ∀ n, SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (mskGen : ∀ n, ProbComp (MSK n)) (oskGen : ∀ n, ProbComp (OSK n))
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Rnd n) : ℝ≥0)))
    (hSk : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ kLen n))
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedGroupSigAnonAdversary (Salt n) (MPK n) (MSK n) (OPK n) (Rnd n) (CTHead n)
      (M n) (Com n) (Resp n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
          (M n) (Com n) (kLen n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedGroupSigAnonInvertExperiment (spec n) (mskGen n) (oskGen n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) false (A n))
        (saltedGroupSigAnonRealGame (spec n) (mskGen n) (oskGen n) true (A n)) :=
  negligible_airom_saltedGroupSigAnonLR spec mskGen oskGen hT hSR hSk hk hε A hA
    fun d => (hOW d).mono fun n hO O σ => by
      rw [bfrom_saltedGroupSigAnonHit_eq_invert O (spec n) (mskGen n) (oskGen n) ((A n).online σ)]
      exact hO O σ

private theorem negligible_of_trace_search_bound {denom : ℕ → ℝ≥0} {polyQ : ℕ → ℕ}
    {ε : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSD : Negligible fun n => (S n : ℝ≥0) / denom n)
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    (hε : Negligible ε)
    (hzero : ∀ᶠ n in Filter.atTop, S n = 0 →
      (Game.succProbability (g n) : ℝ) ≤ 1 / (2 : ℝ) ^ kLen n + (ε n : ℝ))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < S n →
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (denom n : ℝ) +
          1 / (2 : ℝ) ^ kLen n + (ε n : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible fun n => Game.succProbability (g n) := by
  let polyS : ℕ → ℕ := fun n => (n + 2) * polyQ n
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.id.add (.const 2)).mul hpolyQ
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyS n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) + 1 / (2 : ℝ) ^ kLen n + (ε n : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hzero, hpos] with n h0 hp
    have hk0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ kLen n := by positivity
    have hε0 : (0 : ℝ) ≤ (ε n : ℝ) := NNReal.coe_nonneg _
    have hSD0 : (0 : ℝ) ≤ (polyS n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by positivity
    have h20 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    rcases Nat.eq_zero_or_pos (S n) with hS | hS
    · linarith [h0 hS]
    · have hb := hp hS
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hnat : (S n + (n + 1)) * polyQ n ≤ polyS n * S n :=
        calc (S n + (n + 1)) * polyQ n ≤ ((n + 2) * S n) * polyQ n :=
              Nat.mul_le_mul_right _ (by nlinarith)
          _ = polyS n * S n := by ring
      have hnum : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (denom n : ℝ) ≤
          (polyS n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by
        rw [← mul_div_assoc]
        gcongr
        exact_mod_cast hnat
      linarith
  negligible eventually hle

private theorem trace_le_of_zero_advice {n s P : ℕ} (hs : s = 0)
    (spec : SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (mskGen : ProbComp (MSK n)) (oskGen : ProbComp (OSK n)) (qn : ℕ)
    (A : SaltedGroupSigTraceAdversary (Salt n) (MPK n) (OPK n) (OSK n) (Rnd n)
      (CTHead n) (M n) (Com n) (Resp n) (State n) (kLen n) s) {ε : ℝ}
    (hExt : ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n)
        (CTHead n) (M n) (Com n) (kLen n)) (BitString (kLen n)) P) (σ : BitString s),
      (Game.succProbability (bfromGame O
        (saltedGroupSigTraceExtractExperiment spec mskGen oskGen qn) (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedGroupSigTraceGame spec mskGen oskGen qn A) : ℝ) ≤
      1 / (2 : ℝ) ^ kLen n + ε := by
  subst hs
  have hb := airom_saltedGroupSigTrace_le_of_zero_advice (q := qn) spec mskGen oskGen A
  rw [airomGame_zero_advice_eq_bfromGame (P := P) _ A (fun _ _ => false) (fun _ => false)] at hb
  linarith [hExt ⟨∅, Nat.zero_le P, fun _ _ => false⟩ fun _ => false]

/-- Conditional sharp asymptotic `AI-ROM` adaptive traceability reduction step (not a standalone
computational traceability theorem; assumes `hExt` directly on
`saltedGroupSigTraceExtractExperiment` for the computationally unbounded `(A n).online σ` without
an adversary efficiency class or certified reduction witness, tracked in #25914; arbitrary
`mskGen`). Uses the single sharp search-game presampling budget
`P(n) := (S n + n + 1) * ((q n + 1) * (T n + 2))` with no `d` or `(n + 1) ^ (d + 1)` inflation, and
covers the zero-advice regime `S n = 0` without any extra salt-size hypothesis. -/
public theorem negligible_airom_saltedGroupSigTrace
    (spec : ∀ n, SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (mskGen : ∀ n, ProbComp (MSK n)) (oskGen : ∀ n, ProbComp (OSK n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedGroupSigTraceAdversary (Salt n) (MPK n) (OPK n) (OSK n) (Rnd n)
      (CTHead n) (M n) (Com n) (Resp n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hExt : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
          (M n) (Com n) (kLen n)) (BitString (kLen n))
          ((S n + (n + 1)) * ((q n + 1) * (T n + 2))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedGroupSigTraceExtractExperiment (spec n) (mskGen n) (oskGen n) (q n))
          ((A n).online σ)) ≤ ε n) :
    Negligible fun n =>
      Game.succProbability
        (saltedGroupSigTraceGame (spec n) (mskGen n) (oskGen n) (q n) (A n)) := by
  refine negligible_of_trace_search_bound (S := S) (kLen := kLen)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0))
    (polyQ := fun n => (q n + 1) * (T n + 2))
    ((hq.add (.const 1)).mul (hT.add (.const 2))) hSaltS hk hε ?_ ?_
  · filter_upwards [hExt] with n hExtn hS0
    exact trace_le_of_zero_advice hS0 (spec n) (mskGen n) (oskGen n) (q n) (A n)
      fun O σ => NNReal.coe_le_coe.mpr (hExtn O σ)
  · filter_upwards [hA, hExt] with n hAn hExtn _
    simpa only [NNReal.coe_natCast] using airom_saltedGroupSigTrace_le_two (spec n) (mskGen n)
      (oskGen n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
      (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 2) : ℕ) : ℝ) ≤
        (((S n + (n + 1)) * ((q n + 1) * (T n + 2)) : ℕ) : ℝ))
      fun O σ => NNReal.coe_le_coe.mpr (hExtn O σ)

/-- Conditional sharp asymptotic `AI-ROM` adaptive traceability reduction step (not a standalone
computational traceability theorem; assumes `hExt` directly on
`saltedGroupSigTraceExtractExperiment` for the computationally unbounded `(A n).online σ` without
an adversary efficiency class or certified reduction witness, tracked in #25914; uniform `msk`,
injective `spec.mpkOf`). Uses the single sharp search-game presampling budget
`P(n) := (S n + n + 1) * ((q n + 1) * (T n + 2))` with no `d` or `(n + 1) ^ (d + 1)` inflation, and
covers the zero-advice regime `S n = 0` without any extra salt-size hypothesis. -/
public theorem negligible_airom_saltedGroupSigTrace_of_injective
    [∀ n, Fintype (MSK n)] [∀ n, Nonempty (MSK n)]
    (spec : ∀ n, SaltedGroupSigSpec (MPK n) (MSK n) (OPK n) (OSK n) (Cert n) (Rnd n)
      (CTHead n) (M n) (ComRnd n) (Com n) (Resp n) (kLen n))
    (hinj : ∀ n, Function.Injective (spec n).mpkOf)
    (oskGen : ∀ n, ProbComp (OSK n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSMskS : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (MSK n) : ℝ≥0)))
    (hk : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ kLen n)
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedGroupSigTraceAdversary (Salt n) (MPK n) (OPK n) (OSK n) (Rnd n)
      (CTHead n) (M n) (Com n) (Resp n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hExt : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedGroupSigDomain (Salt n) (OPK n) (Rnd n) (MPK n) (CTHead n)
          (M n) (Com n) (kLen n)) (BitString (kLen n))
          ((S n + (n + 1)) * ((q n + 1) * (T n + 2))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedGroupSigTraceExtractExperiment (spec n) ($ᵗ MSK n) (oskGen n) (q n))
          ((A n).online σ)) ≤ ε n) :
    Negligible fun n =>
      Game.succProbability
        (saltedGroupSigTraceGame (spec n) ($ᵗ MSK n) (oskGen n) (q n) (A n)) := by
  refine negligible_of_trace_search_bound (S := S) (kLen := kLen)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (MSK n) : ℝ≥0))
    (polyQ := fun n => (q n + 1) * (T n + 2))
    ((hq.add (.const 1)).mul (hT.add (.const 2))) hSMskS hk hε ?_ ?_
  · filter_upwards [hExt] with n hExtn hS0
    exact trace_le_of_zero_advice hS0 (spec n) ($ᵗ MSK n) (oskGen n) (q n) (A n)
      fun O σ => NNReal.coe_le_coe.mpr (hExtn O σ)
  · filter_upwards [hA, hExt] with n hAn hExtn _
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
      airom_saltedGroupSigTrace_le_two_of_injective (spec n) (hinj n) (oskGen n) (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
        (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 2) : ℕ) : ℝ) ≤
          (((S n + (n + 1)) * ((q n + 1) * (T n + 2)) : ℕ) : ℝ))
        fun O σ => NNReal.coe_le_coe.mpr (hExtn O σ)

end Cslib.Crypto.AIROM
