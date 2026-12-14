/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.LWR
public import CslibFrontier.Crypto.Computational.LWR.Concrete
public import CslibFrontier.Crypto.Computational.LWR.PRF
public import CslibFrontier.Crypto.Computational.LWR.Reduction
public import CslibFrontier.Crypto.Computational.LWR.RoundingBorder
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.PPT

/-!
# Concrete Witnesses and Non-Vacuity Tests for LWR, Reduction, and LWR PRFs

External-module witnesses and failing-instance refutations for
`CslibFrontier.Crypto.Computational.LWR`:

1. **Concrete parameter & arithmetic witness (`q = 16, p = 4, B = 1`)** (`witness_lwr_q16_p4_B1`):
   verifies `4 ∣ 16`, exact uniformity (`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and
   explicit almost key-homomorphic error vectors attaining both nonzero outcomes `-1` and `+1` in
   `{-1, 0, 1} ⊆ ZMod 4`.
2. **Joint satisfiability and theorem instantiation** (`lwr_reduction_params_satisfiable`,
   `lwr_ggm_params_satisfiable`, `lwr_romPRF_params_satisfiable`): verifies every non-hardness
   hypothesis of `decisionModuleLWR_of_decisionModuleLWE`,
   `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`, and
   `lwrRomWordPRF_secure_of_decisionModuleLWRWith` on explicit polynomial-time schedules and
   instantiates each theorem end-to-end.
3. **Failing-instance non-vacuity refutations**:
   - `not_decisionModuleLWRWith_zeroDim` & `not_decisionModuleLWR_zeroDim`: at rank `d = 0`
     (`m = 1`, `n = 1`, `q = 2`, `p = 2`), every real sample has target `0`, so a strict-PPT
     distinguisher achieves constant advantage `1 / 2`.
   - `not_fixedMatrixBinaryLWR_zero`: at zero matrix `A = 0` (`m = 1`, `q = 2`, `wp = 1`), the PRG
     output is identically `[0]`, so a strict-PPT distinguisher achieves constant advantage `1 / 2`.
4. **Concrete bounds, finite-control transfers, and sharpness witnesses** (`LWR.Concrete`):
   verifies a concrete rounding-slack `< 1` regime (`q = 16, p = 4, B = 1`), finite-control
   `ModuleLWE → ModuleLWR` transfers and asymptotic recovery, LWR-GGM-PRF and LWR-ROM-PRF
   concrete bounds, and `1`-query / `firstCoordZero` / zero-matrix break and sharpness refutations
   (`1 / 18` at `q = 3, p = 2`, `1 - 1 / p`, and `1 - 1 / 2 ^ wp`).
-/

public section

namespace CslibFrontierTests.Crypto.LWR

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped Cslib.Probability.PMF Matrix NNReal

/-! ### Concrete Arithmetic & Rounding Witness -/

/-- **Concrete non-vacuity witness** at `q = 16, p = 4, B = 1`: `4 ∣ 16`, exact uniformity
(`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and concrete almost key-homomorphic pairs
attaining nonzero errors `-1` and `+1` in `{-1, 0, 1} ⊆ ZMod 4`. -/
theorem witness_lwr_q16_p4_B1 :
    letI := Classical.decPred (IsRoundingBorder 16 4 1)
    4 ∣ 16 ∧
    dist ((PMF.uniformOfFintype (ZMod 16)).map (ZMod.modulusSwitch 4))
      (PMF.uniformOfFintype (ZMod 4)) = 0 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card ≤ 2 * 1 * 4 ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![1, 0]
     let s₂ : Fin 2 → ZMod 16 := ![0, 1]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = -1 ∧ err ≠ 0) ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![2, 0]
     let s₂ : Fin 2 → ZMod 16 := ![0, 15]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = 1 ∧ err ≠ 0) := by
  classical
  have hdvd : 4 ∣ 16 := by decide
  have hcard : (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 := by
    rw [show (Finset.univ : Finset (ZMod 16)).filter (IsRoundingBorder 16 4 1) =
        (Finset.univ : Finset (ZMod 16)).filter fun x =>
          lwrIsBorderBool 16 4 1 x.val = true from by
      ext x
      simp [lwrIsBorderBool_eq_true_iff (by omega : 0 < 4) (by omega : 4 ≤ 16)]]
    decide
  have hsw (k : ℤ) : ZMod.modulusSwitch 4 (k : ZMod 16) = (lwrRoundInt 16 4 k : ZMod 4) := by
    rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    rfl
  let a : Fin 2 → ZMod 16 := ![1, 1]
  have hpair (s₁ s₂ : Fin 2 → ZMod 16) (k₁ k₂ k₃ : ℤ) (e : ZMod 4)
      (h1 : a ⬝ᵥ s₁ = k₁) (h2 : a ⬝ᵥ s₂ = k₂) (h3 : a ⬝ᵥ (s₁ + s₂) = k₃)
      (he : (lwrRoundInt 16 4 k₁ : ZMod 4) + (lwrRoundInt 16 4 k₂ : ZMod 4) -
        (lwrRoundInt 16 4 k₃ : ZMod 4) = e) (hne : e ≠ 0) :
      let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
      err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = e ∧ err ≠ 0 := by
    have herr : ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂)) = e := by
      rw [h1, h2, h3, hsw, hsw, hsw, he]
    exact ⟨lwr_almostKeyHomomorphic (by decide) s₁ s₂ a, herr, by rwa [herr]⟩
  exact ⟨hdvd, dist_modulusSwitch_uniform_eq_zero hdvd, hcard, by omega,
    hpair ![1, 0] ![0, 1] 1 1 2 (-1)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hpair ![2, 0] ![0, 15] 2 15 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Joint Non-Vacuity of Reduction and GGM Side Hypotheses -/

/-- All non-hardness side conditions of `decisionModuleLWR_of_decisionModuleLWE` are jointly
satisfiable at `m κ = κ + 1`, `d κ = κ + 1`, `n κ = 1`, `p κ = 4`, `B κ = 1`, `q κ = 2 ^ (κ + 4)`,
with uniform `{-1, 0, 1}` error, and directly imply `DecisionModuleLWR m d n q p` from
`DecisionModuleLWE m d n q noise`. -/
theorem lwr_reduction_params_satisfiable :
    let m : ℕ → ℕ := fun κ => κ + 1
    let d : ℕ → ℕ := fun κ => κ + 1
    let n : ℕ → ℕ := fun _ => 1
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let p : ℕ → ℕ := fun _ => 4
    let B : ℕ → ℕ := fun _ => 1
    let noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)) :=
      fun κ => (PMF.uniformOfFintype (Fin 3)).map fun i : Fin 3 =>
        fun _ => ((i.val : ℤ) - 1 : ZMod (q κ))
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    (∀ κ, p κ ≤ q κ) ∧
    (∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ) ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime p encUnary encNat ∧
    ComputableInPolyTime B encUnary encNat ∧
    Negligible (fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ) ∧
    Negligible (fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) ∧
    (DecisionModuleLWE m d n q noise → DecisionModuleLWR m d n q p) := by
  intro m d n q p B noise
  have hpow4 : ∀ κ, 16 ≤ 2 ^ (κ + 4) := fun κ => by
    calc (16 : ℕ) = 2 ^ 4 := by decide
      _ ≤ 2 ^ (κ + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpq : ∀ κ, p κ ≤ q κ := fun κ => by dsimp [p, q]; have := hpow4 κ; omega
  have hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ := by
    intro κ e he j
    simp only [noise, PMF.mem_support_map_iff] at he
    rcases he with ⟨i, _, rfl⟩
    have : NeZero (q κ) := ⟨by positivity⟩
    have hle := ZMod.abs_valMinAbs_intCast_le (q := q κ) ((i.val : ℤ) - 1)
    dsimp [B]
    fin_cases i <;> norm_num at hle ⊢ <;> exact le_trans hle (by decide)
  have idUnary : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hq : ComputableInPolyTime q encUnary encNat := by
    have hadd : ComputableInPolyTime (fun κ => κ + 4) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp (idUnary.prod (ComputableInPolyTime.const 4))
    simpa only [Function.comp_def, q] using ComputableInPolyTime.binary_two_pow.comp hadd
  have hdvd : ∀ κ, p κ ∣ q κ := fun κ => by
    dsimp [p, q]
    rw [show κ + 4 = 2 + (κ + 2) by omega, pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
    exact dvd_mul_right 4 _
  have hborder : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ := by
    dsimp only [m, n, B, p, q]
    have hbase : Negligible fun κ => ((4 * (κ + 1) : ℕ) : ℝ≥0) / 2 ^ κ :=
      PolynomiallyBounded.negligible_div_two_pow
        (PolynomiallyBounded.const 4 |>.mul ((PolynomiallyBounded.id).add (.const 1)))
    have hle : ∀ κ, (((κ + 1) * 1 : ℕ) : ℝ≥0) * ((1 * 4 : ℕ) : ℝ≥0) /
        ((2 ^ (κ + 4) : ℕ) : ℝ≥0) ≤ ((4 * (κ + 1) : ℕ) : ℝ≥0) / 2 ^ κ := by
      intro κ
      have hpowle : (2 : ℝ≥0) ^ κ ≤ 2 ^ (κ + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (((κ + 1) * 1 : ℕ) : ℝ≥0) * ((1 * 4 : ℕ) : ℝ≥0) / ((2 ^ (κ + 4) : ℕ) : ℝ≥0)
          = ((4 * (κ + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 4) := by push_cast; ring
        _ ≤ ((4 * (κ + 1) : ℕ) : ℝ≥0) / 2 ^ κ :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpowle
    exact negligible_of_le hbase hle
  have hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := by
    have h0 : (fun κ => ((m κ * n κ : ℕ) : ℝ≥0) *
        (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) = 0 := by
      funext κ
      simp [hdvd κ]
    rw [h0]
    exact negligible_zero
  exact ⟨hpq, hbound, hq, ComputableInPolyTime.const 4, ComputableInPolyTime.const 1,
    hborder, hunif, fun hlwe => decisionModuleLWR_of_decisionModuleLWE hlwe hpq hbound
      hq (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 1) hborder hunif⟩

/-- All non-hardness side conditions of `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`
hold for `m κ = κ`, `wp κ = 2`, `q κ = 16`, and the constant all-`1` matrix, yielding a
`PseudorandomFunction` under `FixedMatrixBinaryLWR m q wp A`. -/
theorem lwr_ggm_params_satisfiable :
    let m : ℕ → ℕ := id
    let wp : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun _ => 16
    let A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)) := fun _ _ _ => 1
    (∀ κ, m κ * wp κ = 2 * κ) ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime wp encUnary encUnary ∧
    ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat)) ∧
    ComputableInPolyTime (lwrPRG m q wp A) encBits encBits ∧
    (∀ seed : List Bool, (lwrPRG m q wp A seed).length = 2 * seed.length) ∧
    (FixedMatrixBinaryLWR m q wp A → PseudorandomFunction (GGM.eval (lwrPRG m q wp A))) := by
  intro m wp q A
  have hmwp : ∀ κ, m κ * wp κ = 2 * κ := fun κ => by dsimp [m, wp]; ring
  have hq : ComputableInPolyTime q encUnary encNat := ComputableInPolyTime.const 16
  have hwp : ComputableInPolyTime wp encUnary encUnary := ComputableInPolyTime.const 2
  have hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat)) := by
    have hval : (fun κ : ℕ => List.ofFn fun _ : Fin (m κ) => List.ofFn fun _ : Fin κ => 1) =
        fun κ : ℕ => List.replicate κ (List.replicate κ 1) := by
      funext κ
      simp [m, List.ofFn_const]
    have idUnary : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hinner : ComputableInPolyTime (fun κ => List.replicate κ 1) encUnary (encList encNat) :=
      ComputableInPolyTime.replicate idUnary (ComputableInPolyTime.const 1)
    have houter : ComputableInPolyTime (fun κ => List.replicate κ (List.replicate κ 1))
        encUnary (encList (encList encNat)) :=
      ComputableInPolyTime.replicate idUnary hinner
    exact houter.of_enc_eq fun κ => congrArg (encList (encList encNat)) (congrFun hval κ)
  exact ⟨hmwp, hq, hwp, hA, computableInPolyTime_lwrPRG A hq hwp hA, length_lwrPRG A hmwp,
    fun hprg => lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR A hq hwp hmwp hA hprg⟩

/-- The non-hardness input-length side condition `ComputableInPolyTime inLen encUnary encUnary`
of `lwrRomWordPRF_secure_of_decisionModuleLWRWith` holds at `inLen κ = κ + 1`, instantiating the
asymptotic ROM PRF security theorem end-to-end. -/
theorem lwr_romPRF_params_satisfiable :
    let d : ℕ → ℕ := fun κ => κ + 1
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let p : ℕ → ℕ := fun _ => 4
    let inLen : ℕ → ℕ := fun κ => κ + 1
    let secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)) :=
      fun κ => PMF.uniformOfFintype (Fin (d κ) → ZMod (q κ))
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    ComputableInPolyTime inLen encUnary encUnary ∧
    ((∀ {m : ℕ → ℕ}, PolynomiallyBounded m →
        DecisionModuleLWRWith m d (fun _ => 1) q p
          (fun κ => (secretLaw κ).map fun s j _ => s j)) →
      Game.Indistinguishable
        (lwrRomWordRealGame d q p inLen secretLaw)
        (lwrRomWordIdealGame d q p inLen)
        (IsOraclePPT encBool)) := by
  intro d q p inLen secretLaw
  have idUnary : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hinLen : ComputableInPolyTime inLen encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (idUnary.prod (ComputableInPolyTime.const 1))
  exact ⟨hinLen, fun hlwr => lwrRomWordPRF_secure_of_decisionModuleLWRWith hlwr hinLen⟩

/-! ### Failing-Instance Non-Vacuity Refutations -/

private def zeroTargetDistinguisher :
    ModuleLWR.Distinguisher (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2) :=
  fun _ _ b => pure (decide (b 0 0 = 0))

private theorem zeroTargetDistinguisher_isPPT : zeroTargetDistinguisher.IsPPT := by
  let m : ℕ → ℕ := fun _ => 1
  let d : ℕ → ℕ := fun _ => 0
  let n : ℕ → ℕ := fun _ => 1
  let q : ℕ → ℕ := fun _ => 2
  let p : ℕ → ℕ := fun _ => 2
  let dec := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
  let extract (x : ModuleLWR.Input m d n q p) : Bool :=
    !((Nat.bits ((dec.decode x.words.2).2.getD 0 1)).headD false)
  have hwords : ComputableInPolyTime ModuleLWR.Input.words
      (ModuleLWR.encInput m d n q p) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpair := (Decoder.computableInPolyTime dec).comp hwords.snd'
  have hget : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 1)
      (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const 0) 1
  have hb := ComputableInPolyTime.natBits.comp hget
  have hhd : ComputableInPolyTime (fun l : List Bool => !(l.headD false)) encBits encBool := by
    polytime
  have hhead : ComputableInPolyTime extract (ModuleLWR.encInput m d n q p) encBool := by
    simpa only [Function.comp_def, extract] using (hhd.comp hb).comp hpair.snd'
  have hextract : ∀ x : ModuleLWR.Input m d n q p,
      extract x = decide (x.target 0 0 = 0) := by
    intro x
    simp only [extract, ModuleLWR.Input.words, ModuleLWR.encodeSample, dec.decode_enc]
    have hhd0 : ((List.ofFn fun c : Fin (1 * 1) =>
        ((flattenPolyVec x.target c).val : ℕ)).getD 0 1) = (x.target 0 0).val := by
      simp [List.getD_eq_getElem?_getD, flattenPolyVec, Fin.divNat, Fin.modNat]
    rw [hhd0]
    have hv : (x.target 0 0).val < 2 := ZMod.val_lt _
    rcases show (x.target 0 0).val = 0 ∨ (x.target 0 0).val = 1 by omega with h0 | h1
    · have hx0 : x.target 0 0 = 0 := (ZMod.val_eq_zero _).mp h0
      simp [hx0]
    · have hx1 : x.target 0 0 ≠ 0 := fun hz => by simp [hz] at h1
      simp [h1, hx1, show Nat.bits 1 = [true] by decide]
  simpa only [ModuleLWR.Distinguisher.IsPPT, zeroTargetDistinguisher, hextract] using
    hhead.isPPTOn

/-- **Non-vacuity refutation of `DecisionModuleLWRWith`**: at rank `d = 0` (`m = 1, n = 1,
q = 2, p = 2`), every real sample has zero target, so `zeroTargetDistinguisher` achieves constant
advantage `1 / 2`. -/
theorem not_decisionModuleLWRWith_zeroDim
    (secret : (κ : ℕ) → PMF (Fin 0 → Fin 1 → ZMod 2)) :
    ¬ DecisionModuleLWRWith (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2)
        secret := by
  intro h
  have hneg := h zeroTargetDistinguisher zeroTargetDistinguisher_isPPT
  have hadv : ∀ κ, ModuleLWR.advantage (p := 2) (secret κ) (zeroTargetDistinguisher κ) =
      (1 / 2 : ℝ≥0) := by
    intro κ
    have hreal : ModuleLWR.realGame 2 (secret κ) (zeroTargetDistinguisher κ) = PMF.pure true := by
      simp only [ModuleLWR.realGame, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine (congrArg (PMF.bind (secret κ)) (funext fun s => ?_)).trans (PMF.bind_const _ _)
      refine (congrArg (PMF.bind _) (funext fun A => ?_)).trans (PMF.bind_const _ _)
      have hs0 : ModuleLWR.sample 2 A s = 0 := by
        ext i k
        simp [ModuleLWR.sample, ModuleLWR.roundPolyVec, moduleSISMap,
          negacyclicMul, rotMatrix, ZMod.modulusSwitch]
      simp [zeroTargetDistinguisher, hs0, ProbComp.eval_pure]
    have hrandG : ModuleLWR.randomGame 2 (zeroTargetDistinguisher κ) =
        (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 2)).bind fun b =>
          PMF.pure (decide (b 0 0 = 0)) := by
      simp only [ModuleLWR.randomGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        zeroTargetDistinguisher, ProbComp.eval_pure]
      exact PMF.bind_const _ _
    have hrand :
        (ModuleLWR.randomGame 2 (zeroTargetDistinguisher κ)) false = (1 / 2 : ENNReal) := by
      rw [hrandG]
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, pow_one,
        Nat.cast_ofNat, tsum_fintype, ← Finset.mul_sum]
      let e : (Fin 1 → Fin 1 → ZMod 2) ≃ Fin 2 :=
        ⟨fun b => ⟨(b 0 0).val, ZMod.val_lt _⟩, fun z _ _ => (z.val : ZMod 2),
          fun b => by ext i j; fin_cases i; fin_cases j; simp,
          fun z => by ext; simp [ZMod.val_natCast_of_lt z.isLt]⟩
      have hsum : (∑ i : Fin 1 → Fin 1 → ZMod 2,
          if false = decide (i 0 0 = 0) then (1 : ENNReal) else 0) = 1 := by
        rw [Fintype.sum_equiv e (fun i => if false = decide (i 0 0 = 0) then (1 : ENNReal) else 0)
          (fun z => if false = decide (z = 0) then (1 : ENNReal) else 0) fun b => by
            simp [e, Fin.ext_iff, ZMod.val_eq_zero],
          Fin.sum_univ_two]
        norm_num
      exact (congrArg (2⁻¹ * ·) (by convert hsum)).trans
        (show (2⁻¹ : ENNReal) * 1 = 1 / 2 by rw [mul_one, one_div])
    have hp2 : Game.failProbability (ModuleLWR.randomGame 2 (zeroTargetDistinguisher κ)) =
        (1 / 2 : ℝ≥0) := by
      rw [Game.failProbability, hrand]
      norm_num [ENNReal.toNNReal_ofNat]
    rw [ModuleLWR.advantage, hreal, Game.advantage_pure_true_left, hp2]
  have hfun : (fun n => Game.advantage
      (ModuleLWR.realGame ((fun _ => 2) n) (secret n) (zeroTargetDistinguisher n))
      (ModuleLWR.randomGame ((fun _ => 2) n) (zeroTargetDistinguisher n))) =
      fun _ => (1 / 2 : ℝ≥0) := funext fun κ => by
    simpa only [ModuleLWR.advantage] using hadv κ
  rw [hfun] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- **Non-vacuity refutation of `DecisionModuleLWR`**: uniform-secret rank `d = 0` fails
`DecisionModuleLWR`. -/
theorem not_decisionModuleLWR_zeroDim :
    ¬ DecisionModuleLWR (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2) :=
  not_decisionModuleLWRWith_zeroDim _

private def fixedMatrixZeroDistinguisher : Crypto.Distinguisher :=
  fun _ w =>
    pure (!((Nat.bits (((Decoder.list Decoder.nat).decode w).getD 0 1)).headD false))

private theorem fixedMatrixZeroDistinguisher_isPPT :
    IsPPT encBool fixedMatrixZeroDistinguisher := by
  have hdec := (Decoder.list Decoder.nat).computableInPolyTime
  have hget : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 1)
      (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const 0) 1
  have hb := ComputableInPolyTime.natBits.comp hget
  have hhd : ComputableInPolyTime (fun l : List Bool => !(l.headD false)) encBits encBool := by
    polytime
  have hfn : ComputableInPolyTime (fun p : ℕ × List Bool =>
      !((Nat.bits (((Decoder.list Decoder.nat).decode p.2).getD 0 1)).headD false))
      (encProd encUnary encBits) encBool :=
    ((hhd.comp hb).comp hdec).comp (ComputableInPolyTime.snd encUnary encBits)
  exact hfn.isPPTOn

/-- **Non-vacuity refutation of `FixedMatrixBinaryLWR`**: for the zero matrix `A = 0` (`m = 1`,
`q = 2`, `wp = 1`), the PRG distribution collapses to `[0]`, so `fixedMatrixZeroDistinguisher`
achieves constant advantage `1 / 2`. -/
theorem not_fixedMatrixBinaryLWR_zero :
    ¬ FixedMatrixBinaryLWR (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) := by
  intro h
  have hneg := h fixedMatrixZeroDistinguisher fixedMatrixZeroDistinguisher_isPPT
  have hadv : ∀ κ, Game.advantage
      (distinguishingGame ((lwrPRGOutputDist (fun _ => 1) (fun _ => 2) (fun _ => 1)
        (fun _ => 0) κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher κ))
      (distinguishingGame ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher κ)) = (1 / 2 : ℝ≥0) := by
    intro κ
    have hreal : distinguishingGame
        ((lwrPRGOutputDist (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) κ).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher κ) = PMF.pure true := by
      rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, lwrPRGOutputDist,
        PMF.bind_map]
      refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
      have hv0 : (fun i : Fin 1 => ZMod.modulusSwitch (2 ^ 1)
          ((0 : Matrix (Fin 1) (Fin κ) (ZMod 2)) i ⬝ᵥ fun j => if s j then 1 else 0)) = 0 := by
        ext i
        simp [ZMod.modulusSwitch, dotProduct]
      simp only [Function.comp_apply, hv0, Pi.zero_apply, ZMod.val_zero, List.ofFn_const,
        fixedMatrixZeroDistinguisher, Decoder.decode_enc, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, Nat.zero_lt_one, ↓reduceIte, Option.getD_some,
        ProbComp.eval_pure]
      exact congrArg PMF.pure (by decide)
    have hrand : (distinguishingGame
        ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher κ)) false = (1 / 2 : ENNReal) := by
      rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
      simp only [Function.comp_apply, fixedMatrixZeroDistinguisher, Decoder.decode_enc,
        ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
        ZMod.card, Nat.cast_ofNat, tsum_fintype, ← Finset.mul_sum]
      let e : (Fin 1 → ZMod (2 ^ 1)) ≃ Fin 2 :=
        ⟨fun v => ⟨(v 0).val, by simpa using ZMod.val_lt (v 0)⟩,
          fun z _ => (z.val : ZMod (2 ^ 1)),
          fun v => by ext i; fin_cases i; simp,
          fun z => by ext; simp [ZMod.val_natCast_of_lt z.isLt]⟩
      have hsum : (∑ x : Fin 1 → ZMod (2 ^ 1), if false =
          !((Nat.bits ((List.ofFn fun i => (x i).val).getD 0 1)).headD false)
          then (1 : ENNReal) else 0) = 1 := by
        rw [Fintype.sum_equiv e
          (fun x => if false =
            !((Nat.bits ((List.ofFn fun i => (x i).val).getD 0 1)).headD false)
            then (1 : ENNReal) else 0)
          (fun z => if false = !((Nat.bits ([z.val].getD 0 1)).headD false)
            then (1 : ENNReal) else 0)
          fun x => by simp [List.ofFn_succ, e], Fin.sum_univ_two]
        norm_num [show Nat.bits 0 = [] by decide, show Nat.bits 1 = [true] by decide]
      exact (congrArg (2⁻¹ * ·) (by convert hsum)).trans
        (show (2⁻¹ : ENNReal) * 1 = 1 / 2 by rw [mul_one, one_div])
    have hp2 : Game.failProbability (distinguishingGame
        ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher κ)) = (1 / 2 : ℝ≥0) := by
      rw [Game.failProbability, hrand]
      norm_num [ENNReal.toNNReal_ofNat]
    rw [hreal, Game.advantage_pure_true_left, hp2]
  have hfun : (fun n => Game.advantage
      (distinguishingGame ((lwrPRGOutputDist (fun _ => 1) (fun _ => 2) (fun _ => 1)
        (fun _ => 0) n).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher n))
      (distinguishingGame ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
        (fixedMatrixZeroDistinguisher n))) = fun _ => (1 / 2 : ℝ≥0) := funext hadv
  rw [hfun] at hneg
  exact not_negligible_const (by norm_num) hneg

/-! ### Concrete LWR Bounds, Finite-Control Transfers, and Sharpness -/

section LWRConcrete

example : (1 / 8 : ℝ≥0) + (1 / 8 : ℝ≥0) + ModuleLWR.roundingSlack 1 1 16 4 1 < 1 := by
  simp [ModuleLWR.roundingSlack]
  norm_num

example
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => κ + 1) (fun κ => κ + 1) (fun _ => 1)
        (fun κ => 2 ^ (κ + 4))) κ =>
        ModuleLWE.realGame (PMF.uniformOfFintype _)
          (PMF.pi fun _ => (PMF.uniformOfFintype (Fin 3)).map fun i : Fin 3 =>
            fun _ => ((i.val : ℤ) - 1 : ZMod (2 ^ (κ + 4)))) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => κ + 1) (fun κ => κ + 1) (fun _ => 1)
        (fun κ => 2 ^ (κ + 4)))
      εLWE)
    (hneg : ∀ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => εLWE κ prof) :
    DecisionModuleLWR (fun κ => κ + 1) (fun κ => κ + 1) (fun _ => 1)
      (fun κ => 2 ^ (κ + 4)) (fun _ => 4) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨hpq, hbound, hq, hp, hB, hborder, hunif, _⟩ := lwr_reduction_params_satisfiable
  have ⟨_, _, _, _, _, _, _, _, hconc⟩ :=
    decisionModuleLWRWith_controlWithin_of_moduleLWEWith hLWE hpq
      (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j) hq hp hB
  let _ := hconc
  exact decisionModuleLWRWith_of_moduleLWEWith_controlWithin hLWE hneg hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

example
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) κ).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    ComputationallyIndistinguishable
        (generatorEnsemble (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
        (fun κ => BitString.uniformList (2 * κ)) ∧
      PseudorandomFunction
        (GGM.eval (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1))) := by
  obtain ⟨hmwp, hq, hwp, hA, _, _, _⟩ := lwr_ggm_params_satisfiable
  obtain ⟨_, _, _, _, _, _, hpack⟩ :=
    lwrPRG_controlWithin_of_fixedMatrixControlWithin (m := id) (q := fun _ => 16)
      (wp := fun _ => 2) (fun _ _ _ => 1) hwp hmwp hprg
  have hgen : ComputationallyIndistinguishable
      (generatorEnsemble (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
      (fun κ => BitString.uniformList (2 * κ)) :=
    indistinguishable_of_controlWithin hpack fun prof hprof =>
      hneg _ (ControlTime.polynomiallyBounded_prepareSteps hprof)
  have hfixed : FixedMatrixBinaryLWR id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) :=
    indistinguishable_of_controlWithin hprg hneg
  exact ⟨hgen, lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR (fun _ _ _ => 1) hq hwp hmwp hA
    hfixed⟩

example (adversary : OracleDistinguisher) (hadversary : IsOraclePPT encBool adversary) (κ : ℕ)
    (hqueries : (adversary κ []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval
        (prfRealGame id (GGM.eval (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
          adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) =
      dyadicSize κ * dyadicSize 1 *
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) κ).map
              fun v => encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
              adversary (fun _ => 1) κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
              fun v => encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
              adversary (fun _ => 1) κ)) ∧
      Game.advantage (ProbComp.eval
          (prfRealGame id (GGM.eval (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
            adversary κ))
          (ProbComp.eval (prfIdealGame id id adversary κ)) ≤
        ∑ depth ∈ Finset.range κ, ∑ split ∈ Finset.range 1,
          Game.advantage
            (distinguishingGame
              ((lwrPRGOutputDist id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) κ).map
                fun v => encList encNat (List.ofFn fun i => (v i).val))
              (lwrGGMSpliceDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
                adversary depth split 1 κ))
            (distinguishingGame
              ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
                fun v => encList encNat (List.ofFn fun i => (v i).val))
              (lwrGGMSpliceDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
                adversary depth split 1 κ)) ∧
      IsPPT encBool
        (lwrGGMDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
          adversary (fun _ => 1)) ∧
      IsPPT encBool
        (lwrGGMSpliceDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
          adversary 0 0 1) := by
  obtain ⟨hmwp, hq, hwp, hA, _, _, _⟩ := lwr_ggm_params_satisfiable
  exact ⟨lwrGGM_advantage_eq (fun _ _ _ => 1) κ (hmwp κ) adversary (fun _ => 1) hqueries,
    lwrGGM_advantage_le_doubleHybrid (fun _ _ _ => 1) κ (hmwp κ) adversary 1 hqueries,
    isPPT_lwrGGMDistinguisher (fun _ _ _ => 1) hq hwp hA hadversary (ComputableInPolyTime.const 1),
    isPPT_lwrGGMSpliceDistinguisher (fun _ _ _ => 1) hq hwp hA hadversary 0 0 1⟩

example
    (secretLaw : (κ : ℕ) → PMF (Fin (κ + 1) → ZMod (2 ^ (κ + 4))))
    {κ q : ℕ} (errorLaw : PMF (Fin q → Fin 1 → ZMod (2 ^ (κ + 4))))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound 1 e)
    {A : LWRRomAdversary} (hA : (A κ []).IsQueryBounded q) :
    Game.advantage
        (lwrRomWordRealGame (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
          secretLaw A κ)
        (lwrRomWordIdealGame (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
          A κ) ≤
      ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.roundedDistinguisher 4
            (lwrRomWordDistinguisher (fun _ => q) (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4))
              (fun _ => 4) (fun κ => κ + 1) A κ)) +
        ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.borderDistinguisher 4 1) +
        ModuleLWR.roundingSlack q 1 (2 ^ (κ + 4)) 4 1 := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨hpq, _, _, _, _, _, _, _⟩ := lwr_reduction_params_satisfiable
  exact lwrRomWordPRF_advantage_le_moduleLWE (fun _ => q) (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4))
    (fun _ => 4) (fun κ => κ + 1) (fun _ => 1) secretLaw κ errorLaw (hpq κ) hB A hA

example :
    haveI : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
    ¬ Game.IndistinguishableWithin
      (lwrRomWordRealGame (fun _ => 0) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
        fun _ => PMF.uniformOfFintype _)
      (lwrRomWordIdealGame (fun _ => 0) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1))
      (fun κ (_ : Unit) A => (A κ []).IsQueryBounded 1)
      (fun _ _ => 1 / 2) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  exact not_lwrRomWordPRF_indistinguishableWithin_of_zeroSample (fun _ => 0)
    (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1) _ (κ := 0) (r := ())
    (isQueryBounded_lwrRomFirstZeroDistinguisher (fun κ => κ + 1) 0 [])
    (Or.inl rfl) (lt_tsub_iff_left.mpr (by norm_num))

example :
    ¬ Game.Indistinguishable
      (lwrRomWordRealGame (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1)
        fun _ => PMF.uniformOfFintype _)
      (lwrRomWordIdealGame (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1))
      (IsOraclePPT encBool) := by
  obtain ⟨hinLen, _⟩ := lwr_romPRF_params_satisfiable
  exact not_lwrRomWordPRF_of_zeroSample (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1)
    _ hinLen (Filter.Frequently.of_forall fun _ => ⟨le_rfl, Or.inl rfl⟩)

example :
    ModuleLWR.advantage (p := 2) (m := 1) (d := 1) (n := 1) (q := 3)
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
      (ModuleLWR.firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) 0) = (1 / 18 : ℝ≥0) :=
  ModuleLWR.advantage_firstCoordZeroDistinguisher_q3_p2_uniform 0

example :
    ¬ DecisionModuleLWR (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2) :=
  ModuleLWR.not_decisionModuleLWR_q3_p2

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : ModuleLWR.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 3) (fun _ => 2)) n => ModuleLWR.realGame 2 (PMF.uniformOfFintype _) (D n))
      (fun D n => ModuleLWR.randomGame 2 (D n))
      (ModuleLWR.WithinControl (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2))
      (fun _ _ => 1 / 20) :=
  ModuleLWR.not_moduleLWR_controlWithin_q3_p2 (κ := 0) (fun _ _ => by norm_num)

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : ModuleLWR.Distinguisher (fun _ => 1) (fun _ => 0) (fun _ => 1)
        (fun _ => 2) (fun _ => 2)) n => ModuleLWR.realGame 2 (PMF.uniformOfFintype _) (D n))
      (fun D n => ModuleLWR.randomGame 2 (D n))
      (ModuleLWR.WithinControl (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2))
      (fun _ _ => 1 / 3) :=
  ModuleLWR.not_controlWithin_of_zeroSample (fun _ => PMF.uniformOfFintype _)
    (fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩) (κ := 0) (Or.inl rfl)
    fun _ _ => lt_tsub_iff_left.mpr (by norm_num)

example :
    ¬ DecisionModuleLWRWith (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (fun _ => PMF.uniformOfFintype _) :=
  ModuleLWR.not_decisionModuleLWRWith_of_zeroSample _ (fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩)
    (Filter.Frequently.of_forall fun _ => ⟨le_rfl, Or.inl rfl⟩)

example :
    ¬ FixedMatrixBinaryLWR (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) :=
  not_fixedMatrixBinaryLWR_of_zeroMatrix (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0)
    (Filter.Frequently.of_forall fun _ => ⟨Nat.zero_lt_one, le_rfl, rfl⟩)

example :
    ¬ Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((lwrPRGOutputDist (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) n).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D n))
      (fun D n => distinguishingGame
        ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D n))
      WithinDistinguisherControl (fun _ _ => 1 / 3) :=
  not_fixedMatrixBinaryLWR_controlWithin_of_zeroMatrix (fun _ => 1) (fun _ => 2) (fun _ => 1)
    (fun _ => 0) (κ := 0) Nat.zero_lt_one rfl (fun _ _ => lt_tsub_iff_left.mpr (by norm_num))

end LWRConcrete

end CslibFrontierTests.Crypto.LWR
