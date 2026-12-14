/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Witnesses and Assumption Nonvacuity for InspiRING Ring Packing

External-module computable checks, multi-premise non-vacuity witnesses, and assumption nonvacuity
for `CslibFrontier.Crypto.Computational.RLWE.InspiRING`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   negacyclic reversal inner-product embedding at `d = 4, q = 17` and direct offline
   `preprocessPack` CRS reuse across two distinct online body vectors recovering both 4-slot
   plaintexts.
2. **Concrete multi-premise witness at `d = 4, q = 17, b = 2, ℓ = 3`** (`witness_d4_q17`):
   verifies `(2^2 : ZMod 17)⁻¹ = 13`, CRS reuse via `pack_phase_encryptLWEQueries`, and nonzero
   KSK errors (`packNoise ≠ 0`) with sharp `ℓ_∞` noise bound `‖e_pack‖_∞ ≤ 432`.
3. **Key-decoupling nonvacuity** (`not_automorphCircularSecure_zeroNoise`): proves
   `¬ AutomorphCircularSecure` at `m = 1` (`d = 2`), `Q = 1`, `q = 2`, `b = 1`, `ℓ = 1` when
   secret, KSK error, and query error are point-mass zero, with constant distinguishing advantage
   `1 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING Probability
  Turing.MultiTapeTM
open scoped Matrix NNReal

/-! ### Concrete Multi-Premise Witness at `d = 4, q = 17, b = 2, ℓ = 3` -/

private def witnessS : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private def witnessA : Fin (2 ^ 2) → Fin (2 ^ 2) → ZMod 17 :=
  ![![3, 14, 5, 11], ![7, 2, 9, 1], ![4, 13, 6, 8], ![10, 15, 12, 3]]

private def witnessMsg₁ : Fin (2 ^ 2) → ZMod 17 := ![2, 5, 11, 14]
private def witnessMsg₂ : Fin (2 ^ 2) → ZMod 17 := ![9, 1, 16, 4]

private def witnessKsk5A : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![2, 3, 5, 7], Negacyclic.ofCoeffs ![11, 1, 4, 6],
    Negacyclic.ofCoeffs ![8, 9, 2, 13]]

private def witnessKskNegA : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![6, 12, 1, 4], Negacyclic.ofCoeffs ![3, 8, 15, 2],
    Negacyclic.ofCoeffs ![14, 5, 7, 10]]

private def witnessE5 : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, -1, 0, 1],
    Negacyclic.ofCoeffs ![1, -1, 1, 0]]

private def witnessENeg : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![0, 1, 0, -1], Negacyclic.ofCoeffs ![-1, 0, 1, 0],
    Negacyclic.ofCoeffs ![0, 1, -1, 1]]

private def witnessKeyBundle (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
    KeyBundle (2 ^ 2) 17 3 where
  ksk5 := ⟨fun j => ⟨witnessKsk5A j, witnessKsk5A j * witnessS +
    (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 odd_five witnessS + castPoly (e5 j)⟩⟩
  kskNeg := ⟨fun j => ⟨witnessKskNegA j, witnessKskNegA j * witnessS +
    (2 ^ (j.val * 2) : ZMod 17) •
      galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) witnessS +
      castPoly (eNeg j)⟩⟩

private theorem witnessInv4 : (2 ^ 2 : ZMod 17)⁻¹ = 13 := by
  have hmul : (2 ^ 2 : ZMod 17) * 13 = 1 := by decide
  have hinv : (2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨⟨2 ^ 2, 13, hmul, by decide⟩, rfl⟩
  calc (2 ^ 2 : ZMod 17)⁻¹ = (2 ^ 2 : ZMod 17)⁻¹ * ((2 ^ 2 : ZMod 17) * 13) := by
        rw [hmul, mul_one]
    _ = ((2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹) * 13 := by ring
    _ = 13 := by rw [hinv, one_mul]

/-- Direct computable checks (by `decide`, without theorem rewriting) of `negacyclicRev`
inner-product embedding, `traceChain2KSK` slot isolation, and single-CRS `preprocessPack` reuse
across two distinct online LWE body vectors at `d = 4, q = 17, b = 2, ℓ = 3`. -/
example :
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let pre₀ := preprocessPack 2 witnessA kb₀
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    (negacyclicRev (witnessA 0) * witnessS).coeffs ⟨0, by decide⟩ =
        witnessA 0 ⬝ᵥ witnessS.coeffs ∧
      (traceChain2KSK 2 kb₀ ⟨(13 : ZMod 17) • negacyclicRev (witnessA 0), 0⟩).phase witnessS =
        Negacyclic.ofCoeffs ![-(witnessA 0 ⬝ᵥ witnessS.coeffs), 0, 0, 0] ∧
      (pack pre₀ qs₁.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₁ ∧
      (pack pre₀ qs₂.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₂ := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;>
    (simp only [preprocessPack, witnessInv4]; decide)

/-- Concrete multi-premise witness at `d = 4 = 2^2`, odd prime `q = 17` (`4⁻¹ = 13`), `b = 2`,
`ℓ = 3` (`17 ≤ 64`): verifies CRS reuse across two distinct online body vectors via
`pack_phase_encryptLWEQueries` and exercises nonzero KSK errors (`packNoise ≠ 0`) with sharp
`ℓ_∞` noise bound `‖e_pack‖_∞ ≤ 4 * 3 * 3 * 4 * (2^2 - 1) * 1 = 432`. -/
theorem witness_d4_q17 :
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let kb₁ := witnessKeyBundle witnessE5 witnessENeg
    let pre₀ := preprocessPack 2 witnessA kb₀
    let pre₁ := preprocessPack 2 witnessA kb₁
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    let e_pack := packNoise 2 witnessA kb₁ witnessE5 witnessENeg
    ((2 ^ 2 : ZMod 17)⁻¹ = 13 ∧ e_pack ≠ 0) ∧
      ((pack pre₀ qs₁.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₁ ∧
        (pack pre₀ qs₂.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₂) ∧
      ((pack pre₁ qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ + castPoly e_pack ∧
        ∀ i : Fin (2 ^ 2), |e_pack.coeffs i| ≤ 432) := by
  dsimp only
  have hkb (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
      IsKeyBundle 2 witnessS (witnessKeyBundle e5 eNeg) e5 eNeg :=
    ⟨fun j => by simp only [Ciphertext.phase, witnessKeyBundle]; abel,
     fun j => by simp only [Ciphertext.phase, witnessKeyBundle]; abel⟩
  have hzero :
      packNoise 2 witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0))
        (fun _ => 0) (fun _ => 0) = 0 := by
    have hbd := abs_packNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 0) (by decide) 2
      witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp)
    ext i
    simpa only [packNoiseBound, mul_zero, Nat.cast_zero, abs_nonpos_iff,
      Negacyclic.coeffs_zero, Pi.zero_apply] using hbd i
  have hph_clean (msg : Fin (2 ^ 2) → ZMod 17) :
      (pack (preprocessPack 2 witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0)))
        (encryptLWEQueries witnessS witnessA 0 msg).bodies).phase witnessS =
      Negacyclic.ofCoeffs msg := by
    have h := pack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide) ⟨8, rfl⟩ 2
      (by decide) witnessS (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (hkb _ _) witnessA 0 msg
    simpa only [encryptLWEQueries, hzero, map_zero, add_zero, Pi.zero_apply, zero_add] using h
  have he5 : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessE5 j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heNeg : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessENeg j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hnoisy_ph := pack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg
    (hkb _ _) witnessA 0 witnessMsg₁
  have hnoisy_bd := abs_packNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 1) (by decide) 2
    witnessA (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg he5 heNeg
  have hne : packNoise 2 witnessA (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg ≠
      0 := by
    simp only [packNoise, witnessInv4]
    decide
  refine ⟨⟨witnessInv4, hne⟩, ⟨hph_clean witnessMsg₁, hph_clean witnessMsg₂⟩,
    ⟨by simpa only [encryptLWEQueries, Pi.zero_apply, zero_add] using hnoisy_ph,
     fun i => (hnoisy_bd i).trans (by decide)⟩⟩

/-! ### Nonvacuity of `InspiRING.AutomorphCircularSecure` -/

private noncomputable def zeroSecret : ℕ → PMF (Fin 1 → Fin (2 ^ 1) → ZMod 2) :=
  fun _ => PMF.pure 0

private noncomputable def zeroKskErr : ℕ → PMF (Negacyclic (ZMod 2) (2 ^ 1)) :=
  fun _ => PMF.pure 0

private noncomputable def zeroQueryErr : ℕ → PMF (Fin 1 → Fin (2 ^ 1) → ZMod 2) :=
  fun _ => PMF.pure 0

private def firstKsk5BodyPos (_ : ℕ) (word : List Bool) : ProbComp Bool :=
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
  let arr := (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode pair.1
  pure (decide (0 < (((arr.headD []).headD []).getD 1 []).headD 0))

private theorem firstKsk5BodyPos_ppt : IsPPT encBool firstKsk5BodyPos := by
  have hdec1 := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hdecArr :=
    (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).computableInPolyTime
  have hread : ComputableInPolyTime
      (fun word =>
        let arr :=
          (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode
            ((Decoder.pair Decoder.bits Decoder.bits).decode word).1
        decide (0 < (((arr.headD []).headD []).getD 1 []).headD 0))
      encBits encBool := by
    polytime
  exact hread.isPPTOn.preprocess (by polytime)

private theorem firstKsk5BodyPos_decode (kb : KeyBundle (2 ^ 1) 2 1)
    (p : Matrix (Fin 1) (Fin 1) (Fin (2 ^ 1) → ZMod 2) × (Fin 1 → Fin (2 ^ 1) → ZMod 2)) :
    decide (0 < (((((Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode
      ((Decoder.pair Decoder.bits Decoder.bits).decode (encodeBase (kb, p))).1).headD []).headD
      []).getD 1 []).headD 0) = decide (0 < (keyBundleArray kb 0 0 1 0).val) := by
  rw [encodeBase, Decoder.decode_enc]
  dsimp only
  rw [encodeKeyBundle, Decoder.decode_enc]
  rfl

private theorem distinguishingGame_zeroReal (κ : ℕ) :
    distinguishingGame
      (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroSecret zeroKskErr zeroQueryErr κ)
      (firstKsk5BodyPos κ) = PMF.pure false := by
  have h0 : Negacyclic.ofCoeffs (0 : Fin (2 ^ 1) → ZMod 2) = 0 := by ext i; rfl
  have hbody (f : Fin 1 → Negacyclic (ZMod 2) (2 ^ 1) × Negacyclic (ZMod 2) (2 ^ 1))
      (hf : (f 0).2 = 0) (kskNeg : KeySwitchKey (2 ^ 1) 2 1)
      (p : Matrix (Fin 1) (Fin 1) (Fin (2 ^ 1) → ZMod 2) × (Fin 1 → Fin (2 ^ 1) → ZMod 2)) :
      decide (0 < (((((Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode
        ((Decoder.pair Decoder.bits Decoder.bits).decode
          (encodeBase (⟨⟨fun j => ⟨(f j).1, (f j).2⟩⟩, kskNeg⟩, p))).1).headD []).headD
        []).getD 1 []).headD 0) = false := by
    rw [firstKsk5BodyPos_decode]
    simp [keyBundleArray, hf]
  rw [distinguishingGame_eq_bind]
  unfold circularRealEnsemble realBaseLaw keyBundleLaw kskLaw
    zeroSecret zeroKskErr zeroQueryErr firstKsk5BodyPos
  simp only [pmf_norm, Pi.zero_apply, h0, mul_zero, map_zero, smul_zero, add_zero]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun f hf => ?_).trans
    (PMF.bind_const _ _)
  have hf0 : (f 0).2 = 0 := by
    rw [PMF.mem_support_iff, PMF.pi_apply, Finset.prod_ne_zero_iff] at hf
    have h0f := hf 0 (Finset.mem_univ 0)
    rw [PMF.bind_apply] at h0f
    obtain ⟨a, ha⟩ : ∃ a : Negacyclic (ZMod 2) (2 ^ 1),
        (PMF.uniformOfFintype (Negacyclic (ZMod 2) (2 ^ 1))) a *
          (PMF.pure (a, (0 : Negacyclic (ZMod 2) (2 ^ 1)))) (f 0) ≠ 0 := by
      by_contra h
      exact h0f (tsum_eq_zero_iff.mpr fun a => not_not.mp (not_exists.mp h a))
    have hne : (PMF.pure (a, (0 : Negacyclic (ZMod 2) (2 ^ 1)))) (f 0) ≠ 0 :=
      right_ne_zero_of_mul ha
    rw [PMF.pure_apply] at hne
    have heq : f 0 = (a, 0) := by
      by_contra h
      exact hne (ite_eq_right h)
    exact congrArg Prod.snd heq
  simp only [hbody f hf0, PMF.bind_const]

private theorem eval_coord_uniform_keyBundle :
    (PMF.uniformOfFintype (KeyBundle (2 ^ 1) 2 1)).map
        (fun kb => keyBundleArray kb 0 0 1 0) =
      PMF.uniformOfFintype (ZMod 2) := by
  have hkb :
      (PMF.uniformOfFintype (KeyBundle (2 ^ 1) 2 1)).map (fun kb => keyBundleArray kb 0 0 1 0) =
        (PMF.uniformOfFintype (Fin 2 → Fin 1 → Fin 2 → Fin (2 ^ 1) → ZMod 2)).map
          (fun arr => arr 0 0 1 0) := by
    relabel_uniform (keyBundleArrayEquiv (2 ^ 1) 2 1)
  calc (PMF.uniformOfFintype (KeyBundle (2 ^ 1) 2 1)).map
          (fun kb => keyBundleArray kb 0 0 1 0)
      = ((((PMF.uniformOfFintype (Fin 2 → Fin 1 → Fin 2 → Fin (2 ^ 1) → ZMod 2)).map
          (fun f => f 0)).map (fun f => f 0)).map (fun f => f 1)).map (fun f => f 0) := by
            rw [hkb]
            simp only [PMF.map_comp]
            rfl
    _ = PMF.uniformOfFintype (ZMod 2) := by
          rw [PMF.uniformOfFintype_pi_map_eval (0 : Fin 2),
            PMF.uniformOfFintype_pi_map_eval (0 : Fin 1),
            PMF.uniformOfFintype_pi_map_eval (1 : Fin 2),
            PMF.uniformOfFintype_pi_map_eval (0 : Fin (2 ^ 1))]

private theorem distinguishingGame_zeroHybrid_apply (κ : ℕ) :
    distinguishingGame
      (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
        zeroSecret zeroQueryErr κ)
      (firstKsk5BodyPos κ) true = 2⁻¹ := by
  have hlaw :
      distinguishingGame
        (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
          zeroSecret zeroQueryErr κ)
        (firstKsk5BodyPos κ) =
      (PMF.uniformOfFintype (ZMod 2)).map fun x => decide (0 < x.val) := by
    rw [← eval_coord_uniform_keyBundle, PMF.map_comp, distinguishingGame_eq_bind]
    unfold circularHybridEnsemble hybridBaseLaw firstKsk5BodyPos
    simp only [pmf_norm, firstKsk5BodyPos_decode, PMF.bind_const]
    rfl
  rw [hlaw, PMF.map_apply, tsum_fintype]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have h0 : ¬ (true = decide (0 < (0 : ZMod 2).val)) := by decide
  have h1 : true = decide (0 < (1 : ZMod 2).val) := by decide
  rw [ite_eq_right h0, ite_eq_left h1, zero_add, PMF.uniformOfFintype_apply, ZMod.card,
    Nat.cast_ofNat]

/-- `InspiRING.AutomorphCircularSecure` fails at `m = 1` (`d = 2`), `Q = 1`, `q = 2`, `b = 1`,
`ℓ = 1` when secret, KSK error, and query error are point-mass zero: inspecting the first body
coefficient of `ksk5` achieves constant distinguishing advantage `1 / 2`. -/
theorem not_automorphCircularSecure_zeroNoise :
    ¬ AutomorphCircularSecure (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
      zeroSecret zeroKskErr zeroQueryErr := by
  intro hcirc
  unfold AutomorphCircularSecure at hcirc
  have hneg := hcirc firstKsk5BodyPos firstKsk5BodyPos_ppt
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame
        (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
          zeroSecret zeroKskErr zeroQueryErr κ) (firstKsk5BodyPos κ))
      (distinguishingGame
        (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
          zeroSecret zeroQueryErr κ) (firstKsk5BodyPos κ)) = 2⁻¹ := by
    rw [Game.advantage, distinguishingGame_zeroReal, Game.succProbability, Game.succProbability,
      distinguishingGame_zeroHybrid_apply, PMF.pure_apply, ite_eq_right (by decide)]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    ennreal_to_nnreal
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-! ### Finite-Control Concrete Slack Regime and Zero-Noise Refutations -/

example :
    1 ≤ inspiRINGKeyBundleSlack 2 3 6 ∧ inspiRINGKeyBundleSlack 2 3 7 < 1 := by
  simp only [inspiRINGKeyBundleSlack]
  constructor
  · rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num

example :
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr n) (W n))
          (fun W n => distinguishingGame
            (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              zeroSecret zeroQueryErr n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (uniformViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 1) n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) := by
  obtain ⟨B₁, hB₁, hcirc⟩ := exists_withinDistinguisherControl_circularZeroNoise
  obtain ⟨B₂, hB₂, hview⟩ := exists_withinDistinguisherControl_clientViewZeroNoise
  obtain ⟨B₃, hB₃, hfix⟩ := exists_withinDistinguisherControl_fixedQueries_zeroNoise
  have hlt : (1 / 4 : ℝ≥0) < 1 - ((2 : ℕ) : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
    norm_num
  refine ⟨⟨B₁, hB₁, hcirc zeroQueryErr 0 (by decide) hlt⟩,
    ⟨B₂, hB₂, hview zeroKskErr 0 (by decide) hlt⟩,
    ⟨B₃, hB₃, hfix zeroKskErr 0 (by decide) (by decide) (by norm_num)⟩⟩

example :
    Game.IndistinguishableWithin
      (fun W n => distinguishingGame
        (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ _ => 0) n)
        (W n))
      (fun W n => distinguishingGame
        (uniformViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) n) (W n))
      WithinDistinguisherControl (fun _ _ => 0) :=
  clientView_trivialModulus_indistinguishableWithin (fun _ => rfl) _ _ _ _

end CslibFrontierTests.Crypto.InspiRING
