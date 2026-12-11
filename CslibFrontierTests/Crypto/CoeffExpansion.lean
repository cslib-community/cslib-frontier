/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT

/-!
# Tests for Oblivious RLWE Coefficient Expansion (`CoeffExpansion`)

External-module verification of `CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion`:

1. **Concrete expansion witness** (`witness_expand_m2_m3_Q65537`) at `m = 2` (`d = 4`), `m' = 3`
   (`d' = 8`, exercising `d < d'`), `Q = 65537` (`Odd 65537`, `65537 ≡ 1 [MOD 16]`), `q = 16`,
   `b = 6, ℓ = 3` (`65537 ≤ 2^18`): unpacks `s = ![1, 3, 5, 7, 0, 0, 0, 0]` into four constant-slot
   BFV ciphertexts decrypting to `1, 3, 5, 7`, checks the nontrivial noisy KSK bound `4540`
   (`2 * 4540 < 65537`) at `B_ksk = 1`, and confirms exact `automorphKeySwitch` count `2^2 - 1 = 3`.
2. **Failing-instance nonvacuity** (`not_circularSecure_zeroNoise`) for the novel library
   assumption `Cslib.Crypto.RLWE.CoeffExpansion.CircularSecure`, distinguishing real zero-noise
   expansion keys from uniform expansion keys at `m = 1, m' = 1, Q = 2, b = 1, ℓ = 1` with
   constant advantage `1 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CoeffExpansion

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete Non-Vacuity Witness (`m = 2, m' = 3, Q = 65537, q = 16`) -/

private def witnessZ : Negacyclic (ZMod 65537) 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, 0, -1]

private def witnessS : Negacyclic (ZMod 16) 8 :=
  Negacyclic.ofCoeffs ![1, 3, 5, 7, 0, 0, 0, 0]

private def witnessMask : Negacyclic (ZMod 65537) 8 :=
  Negacyclic.ofCoeffs ![17, 43, 91, 128, 5, 77, 199, 211]

private def witnessE0 : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, -1, 0]

private def witnessKskA : Fin 2 → Fin 3 → Negacyclic (ZMod 65537) 8 :=
  ![![Negacyclic.ofCoeffs ![3, 11, 19, 27, 35, 43, 51, 59],
      Negacyclic.ofCoeffs ![7, 15, 23, 31, 39, 47, 55, 63],
      Negacyclic.ofCoeffs ![13, 21, 29, 37, 45, 53, 61, 69]],
    ![Negacyclic.ofCoeffs ![2, 10, 18, 26, 34, 42, 50, 58],
      Negacyclic.ofCoeffs ![6, 14, 22, 30, 38, 46, 54, 62],
      Negacyclic.ofCoeffs ![12, 20, 28, 36, 44, 52, 60, 68]]]

private def witnessEKsk : Fin 2 → Fin 3 → Negacyclic ℤ 8 :=
  ![![Negacyclic.ofCoeffs ![1, 0, 0, -1, 0, 1, 0, 0],
      Negacyclic.ofCoeffs ![0, -1, 0, 0, 1, 0, -1, 0],
      Negacyclic.ofCoeffs ![0, 0, 1, 0, 0, -1, 0, 1]],
    ![Negacyclic.ofCoeffs ![-1, 0, 1, 0, 0, 0, -1, 0],
      Negacyclic.ofCoeffs ![0, 1, 0, -1, 0, 1, 0, 0],
      Negacyclic.ofCoeffs ![1, 0, 0, 0, -1, 0, 0, 1]]]

private def witnessKskClean : ExpandKey 2 3 65537 3 where
  keys r :=
    ⟨fun j =>
      let hk : Odd (2 ^ 3 / 2 ^ r.val + 1) :=
        odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt (by decide))
      { mask := witnessKskA r j
        body := witnessKskA r j * witnessZ +
          (2 ^ (j.val * 6) : ZMod 65537) • galoisAutomorph _ hk witnessZ }⟩

private def witnessKskNoisy : ExpandKey 2 3 65537 3 where
  keys r :=
    ⟨fun j =>
      let ct := (witnessKskClean.keys r).entries j
      { mask := ct.mask
        body := ct.body + castPoly (witnessEKsk r j) }⟩

private def witnessCt : Ciphertext 8 65537 where
  mask := witnessMask
  body := witnessMask * witnessZ +
    queryScale 16 65537 2 • castPoly (BFV.plainLift witnessS) + castPoly witnessE0

/-- Concrete non-vacuity witness at `m = 2 < m' = 3`, `Q = 65537`, `q = 16`, `b = 6, ℓ = 3`:
unpacks `s = ![1, 3, 5, 7, 0, 0, 0, 0]` into four constant-slot BFV ciphertexts decrypting to
`1, 3, 5, 7`, verifies the nontrivial noisy KSK bound `4540` (`2 * 4540 < 65537`) at `B_ksk = 1`,
and confirms exact `automorphKeySwitch` call count `3`. -/
theorem witness_expand_m2_m3_Q65537 :
    let hm : (2 : ℕ) ≤ 3 := by decide
    (2 < 3 ∧ 2 ^ 2 < 2 ^ 3 ∧ Odd 65537 ∧ 65537 ≡ 1 [MOD 16] ∧
      65537 ≤ 2 ^ (3 * 6) ∧ 2 * 4540 < 65537) ∧
    ((expandWithCount hm 6 witnessKskClean 2 le_rfl witnessCt).2 = 3 ∧
      (expandBuild hm 6 witnessKskClean 2 le_rfl witnessCt).internalNodes = 3) ∧
    (BFV.decrypt 16 witnessZ (expand hm 6 witnessKskClean witnessCt 0) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 1 ∧
      BFV.decrypt 16 witnessZ (expand hm 6 witnessKskClean witnessCt 1) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 3 ∧
      BFV.decrypt 16 witnessZ (expand hm 6 witnessKskClean witnessCt 2) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 5 ∧
      BFV.decrypt 16 witnessZ (expand hm 6 witnessKskClean witnessCt 3) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 7) ∧
    (∀ j : Fin 4, ∃ ϵ : Negacyclic ℤ 8,
      (expand hm 6 witnessKskNoisy witnessCt j).phase witnessZ =
        (BFV.delta 65537 16 : ZMod 65537) •
          algebraMap (ZMod 65537) (Negacyclic (ZMod 65537) 8)
            ((castPoly (q := 65537) (BFV.plainLift witnessS)).coeffs
              (Fin.castLE (by decide) j)) + castPoly ϵ ∧
      ∀ i : Fin 8, |ϵ.coeffs i| ≤ 4540) := by
  dsimp only
  let hm : (2 : ℕ) ≤ 3 := by decide
  have hs_supp : ∀ i : Fin 8, 2 ^ 2 ≤ i.val → witnessS.coeffs i = 0 := fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | decide
  have he0 : ∀ i : Fin 8, |witnessE0.coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hph : witnessCt.phase witnessZ =
      queryScale 16 65537 2 • castPoly (BFV.plainLift witnessS) + castPoly witnessE0 := by
    simp only [witnessCt, Ciphertext.phase]
    ring
  have hksk_clean : IsExpandKey hm 6 witnessZ witnessKskClean 0 := fun r => by
    refine ⟨fun _ => 0, fun j => ?_, fun _ i => by simp⟩
    simp only [witnessKskClean, Ciphertext.phase, stepAutomorph, map_zero, add_zero]
    ring
  have hksk_noisy : IsExpandKey hm 6 witnessZ witnessKskNoisy 1 := fun r => by
    refine ⟨witnessEKsk r, fun j => ?_, fun j i => ?_⟩
    · simp only [witnessKskNoisy, witnessKskClean, Ciphertext.phase, stepAutomorph]
      ring
    · fin_cases r <;> fin_cases j <;> fin_cases i <;> decide
  have hdec := fun j => expand_bfv_decrypt_eq (m := 2) (m' := 3) (q := 16) (Q := 65537)
    (ℓ := 3) (B_ksk := 0) (B_0 := 1) hm (by decide) 6 (by decide)
    witnessZ witnessKskClean hksk_clean witnessCt witnessS witnessE0 hs_supp hph he0 (by decide) j
  obtain ⟨_, _, _, hd0⟩ := hdec 0
  obtain ⟨_, _, _, hd1⟩ := hdec 1
  obtain ⟨_, _, _, hd2⟩ := hdec 2
  obtain ⟨_, _, _, hd3⟩ := hdec 3
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    expand_keySwitch_count_eq hm 6 witnessKskClean witnessCt,
    ⟨by simpa [witnessS] using hd0, by simpa [witnessS] using hd1,
      by simpa [witnessS] using hd2, by simpa [witnessS] using hd3⟩, fun j => ?_⟩
  have hs_cast_supp : ∀ i : Fin 8, 2 ^ 2 ≤ i.val →
      (castPoly (q := 65537) (BFV.plainLift witnessS)).coeffs i = 0 := fun i hi => by
    simp [coeffs_mapPoly, BFV.coeffs_plainLift, hs_supp i hi]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := expand_phase_and_noise_le (m := 2) (m' := 3) (q := 16)
    (Q := 65537) (ℓ := 3) (B_ksk := 1) (B_0 := 1) hm (by decide) 6 (by decide)
    witnessZ witnessKskNoisy hksk_noisy witnessCt
    (castPoly (BFV.plainLift witnessS)) witnessE0 hs_cast_supp hph he0 j
  exact ⟨ϵ, hϵ_ph, fun i => (hϵ_bd i).trans (show ((_ : ℕ) : ℤ) ≤ 4540 by decide)⟩

/-! ### Failing-Instance Nonvacuity for `RLWE.CoeffExpansion.CircularSecure` -/

private noncomputable def zeroLaw : PMF (Fin 1 → Fin 2 → ZMod 2) :=
  PMF.pure 0

/-- Poly-time distinguisher checking whether the constant coefficient of the first KSK entry's
body polynomial is zero. -/
private def firstKskBodyZero : Distinguisher :=
  fun _ word =>
    let ksksWord := ((Decoder.pair Decoder.bits Decoder.bits).decode word).2
    let ksk0Word := ((Decoder.list Decoder.bits).decode ksksWord).headD []
    let ct0Word := ((Decoder.list Decoder.bits).decode ksk0Word).headD []
    let bList := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode ct0Word).2
    pure (bList.headD 1 == 0)

private theorem firstKskBodyZero_ppt : IsPPT encBool firstKskBodyZero := by
  unfold firstKskBodyZero
  ppt

private theorem firstKskBodyZero_encode (κ : ℕ) (ksks : ExpandKey 1 1 2 1)
    (sampleWord : List Bool) :
    firstKskBodyZero κ (encodeExpandAndSample ksks sampleWord) =
      pure ((((ksks.keys 0).entries 0).body.coeffs 0).val == 0) := by
  simp only [firstKskBodyZero, encodeExpandAndSample, encodeExpandKey, encodeKSK,
    encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc,
    List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  rfl

/-- Failing-instance nonvacuity for `RLWE.CoeffExpansion.CircularSecure`: at
`m = 1, m' = 1, Q = 2, b = 1, ℓ = 1` with zero secret and zero noise, `firstKskBodyZero`
distinguishes `circularRealEnsemble` from `circularIdealEnsemble` with advantage `1 / 2`. -/
theorem not_circularSecure_zeroNoise :
    ¬ CircularSecure (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => le_rfl) (fun _ => zeroLaw) (fun _ => zeroLaw) := by
  intro h
  have hneg := h firstKskBodyZero firstKskBodyZero_ppt
  have hreal (κ : ℕ) :
      distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
        (firstKskBodyZero κ) true = 1 := by
    have hpmf : distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
        (firstKskBodyZero κ) = PMF.pure true := by
      let : Finite (KeySwitchKey (2 ^ 1) 2 1) :=
        Finite.of_injective
          (fun k : KeySwitchKey (2 ^ 1) 2 1 => fun j => ((k.entries j).mask, (k.entries j).body))
          fun ⟨_⟩ ⟨_⟩ h => by
            congr; funext j
            exact Ciphertext.ext (congrArg (fun f => (f j).1) h) (congrArg (fun f => (f j).2) h)
      have hbind_pi {α β : Type} [Finite α] (q : Fin 1 → PMF α) (f : α → PMF β) :
          (PMF.pi q).bind (fun a => f (a 0)) = (q 0).bind f := by
        rw [← PMF.pi_map_eval q 0, PMF.bind_map]
        rfl
      simp only [distinguishingGame_eq_bind, circularRealEnsemble, expandKSKLaw, polyLaw,
        zeroLaw, pmf_norm, firstKskBodyZero_encode, ProbComp.eval_pure, PMF.bind_const]
      rw [hbind_pi _ (fun k : KeySwitchKey (2 ^ 1) 2 1 =>
        PMF.pure ((((k.entries 0).body.coeffs 0).val == 0)))]
      simp only [kskLaw, pmf_norm]
      rw [hbind_pi _ (fun p : Negacyclic (ZMod 2) (2 ^ 1) × Negacyclic (ZMod 2) (2 ^ 1) =>
        PMF.pure (((p.2.coeffs 0).val == 0)))]
      have hz : (Negacyclic.ofCoeffs ((0 : Fin 1 → Fin (2 ^ 1) → ZMod 2) 0) :
          Negacyclic (ZMod 2) (2 ^ 1)) = 0 := rfl
      simp only [hz, mul_zero, map_zero, smul_zero, add_zero, pmf_norm, Negacyclic.coeffs_zero,
        PMF.bind_const]
      rfl
    rw [hpmf, PMF.pure_apply_self]
  have hideal (κ : ℕ) :
      distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 1) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
        (firstKskBodyZero κ) true = 2⁻¹ := by
    let eRaw : RawExpandKey 1 1 2 1 ≃ ZMod 2 × (ZMod 2 × ZMod 2 × ZMod 2) :=
      { toFun := fun raw =>
          ((raw 0 0).2.coeffs 0,
            ((raw 0 0).2.coeffs 1, (raw 0 0).1.coeffs 0, (raw 0 0).1.coeffs 1))
        invFun := fun t _ _ =>
          (Negacyclic.ofCoeffs ![t.2.2.1, t.2.2.2], Negacyclic.ofCoeffs ![t.1, t.2.1])
        left_inv := fun raw => by
          funext r j
          fin_cases r
          fin_cases j
          ext i <;> fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have hpmf : distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 1) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
        (firstKskBodyZero κ) =
        (PMF.uniformOfFintype (ZMod 2)).map (fun x : ZMod 2 => x.val == 0) := by
      simp only [distinguishingGame_eq_bind, circularIdealEnsemble, uniformExpandKey, pmf_norm,
        firstKskBodyZero_encode, ProbComp.eval_pure, PMF.bind_const]
      rw [← PMF.uniformOfFintype_map_equiv eRaw.symm,
        ← Cslib.Probability.PMF.uniformOfFintype_prod]
      have heval (a : ZMod 2) (x : ZMod 2 × ZMod 2 × ZMod 2) :
          (((ExpandKey.ofRaw (eRaw.symm (a, x))).keys 0).entries 0).body.coeffs 0 = a := rfl
      simp only [pmf_norm, heval, PMF.bind_const]
      rfl
    rw [hpmf, PMF.map_apply, tsum_fintype]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hcard : (Fintype.card (ZMod 2) : ENNReal) = 2 := by norm_num
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [PMF.uniformOfFintype_apply, hcard,
      show ((0 : ZMod 2).val == 0) = true by decide,
      show ((1 : ZMod 2).val == 0) = false by decide, ↓reduceIte, Bool.true_eq_false, add_zero]
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
        (firstKskBodyZero κ))
      (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 1) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
        (firstKskBodyZero κ)) = 2⁻¹ := by
    have hs1 : Game.succProbability
        (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
          (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
          (firstKskBodyZero κ)) = 1 := by
      ennreal_to_nnreal [Game.succProbability] using hreal κ
    have hs2 : Game.succProbability
        (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
          (fun _ => 1) (fun _ => zeroLaw) (fun _ => zeroLaw) κ)
          (firstKskBodyZero κ)) = 2⁻¹ := by
      ennreal_to_nnreal [Game.succProbability] using hideal κ
    rw [Game.advantage, hs1, hs2]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

end CslibFrontierTests.Crypto.CoeffExpansion
