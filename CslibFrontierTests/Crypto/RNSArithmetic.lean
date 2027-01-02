/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

meta import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybrid
meta import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.Native
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.RNSEvalKeys
import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Witnesses and Regression Tests for BEHZ '16 / HPS '19 RNS Arithmetic

External-module concrete witnesses for `CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic`:

1. **Primary Scalar & Basis Witness** (`witness_rns_3_5_7_msk11_t2`): `B = [3, 5, 7]` (`Q = 105`),
   `m_sk = 11`, `t = 2`, jointly exercising `rnsRingEquiv`, BEHZ unsigned overflow (`α = 2 = k - 1`
   at `x = 4`), exact Shenoy–Kumaresan base conversion (unsigned and centered), HPS '19 exact &
   dyadic simple scaling + complex scaling `Q → P = 11`, and BGV RNS `ModDown` dropping `q_last = 7`
   from `105` onto `B' = [3, 5]`.
2. **Centered Overflow Sharpness Witness** (`witness_rns_centered_sharp_k4`): `B4 = [3, 5, 7, 11]`
   (`Q = 1155`), attaining `α = -2` at `x = (443 : ZMod 1155)` (`|α| = 2 = 4 / 2`), alongside
   `behz_exactBconvSK_centered_eq` at the sharp threshold `k = 4, m_sk = 5` (`2 * (4 / 2) < 5`).
3. **Polynomial & Ciphertext Decryption Tests**: concrete `d = 2` checks for `rnsPolyEquiv_phase`,
   `behz_exactBconvSKPoly_eq`, `hpsRNSBFVDecryptExact_eq_decrypt`,
   `hpsRNSBFVDecryptDyadic_correct`, `hps_complexScalingPoly_rns_eq_and_error`, and
   `bgvRNSModDownPoly_phase_error_le`.
4. **Materialized RNS-CRT Hybrid Key-Switching Compiled `#eval` Checks (`section RNSHybrid`)**:
   finite regression checks verifying functional agreement and non-vacuous phase bounds (`< 38` in
   `ZMod 77`) via `@[csimp]` on `d = 4, B = [7, 11]` across three single-shot calls
   (`rnsHybridKeySwitch`, `rnsHybridRelin`, `rnsHybridAutomorphKeySwitch`) and three `16`-step
   chains (`16`-step `rnsHybridAutomorphKeySwitch` with `g = 5`, `16`-step repeated
   multiplication, and `16`-step repeated squaring), with `P = 13` on the five noisy fixtures and
   `P = 1` on the exact repeated-squaring fixture `relSqN`.
5. **Hoisted-CRT `rnsDecodePoly` Compiled `#guard` Checks (`section RNSNativeDecode`)**:
   zero-stdout compiled `#guard` regression tests verifying exact agreement between `rnsDecodePoly`
   and the scalar reference across edge cases (`d = 0`, `qs = []`, `limbs = []`, mismatched
   `qs.length` vs `limbs.length`, ragged limbs, non-coprime/unit/zero moduli, unreduced residues),
   plus a `d = 4,096`, `k = 6` (32-to-59-bit primes, 287-bit modulus `Q`) round-trip and RNS
   polynomial addition scaling check.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.RNSArithmetic

open Cslib Cslib.Crypto.RLWE

/-- Concrete 3-prime RNS basis `B = [3, 5, 7]` (`Q = 105`). -/
private def rnsBasis357 : RNSBasis 3 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 2-prime RNS basis `B' = [3, 5]` (`Q' = 15`), obtained from `[3, 5, 7]` by dropping
`q_last = 7`. -/
private def rnsBasis35 : RNSBasis 2 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 4-prime RNS basis `B4 = [3, 5, 7, 11]` (`Q = 1155`) witnessing sharpness of centered
overflow `|α| = 2 = 4 / 2`. -/
private def rnsBasis35711 : RNSBasis 4 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 11
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 4-prime RNS basis `B_sharp = [3, 7, 11, 13]` (`Q = 3003`) for testing
`behz_exactBconvSK_centered_eq` at the sharp threshold `k = 4, m_sk = 5`. -/
private def rnsBasis371113 : RNSBasis 4 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 13
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 2-prime RNS target basis `P = [11, 13]` (`Q'' = 143`, coprime to `[3, 5, 7]`) for
RNS-to-RNS complex scaling tests. -/
private def rnsBasis1113 : RNSBasis 2 where
  q := fun | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem invZMod_eq_of_mul {k : ℕ} (B : RNSBasis k) (i : Fin k) (u : ZMod (B.q i))
    (h : (B.cofactorNat i : ZMod (B.q i)) * u = 1) : B.invZMod i = u := by
  calc B.invZMod i = 1 * B.invZMod i := (one_mul _).symm
    _ = ((B.cofactorNat i : ZMod (B.q i)) * u) * B.invZMod i := by rw [h]
    _ = u * ((B.cofactorNat i : ZMod (B.q i)) * B.invZMod i) := by ring
    _ = u := by rw [B.cofactorNat_mul_invZMod i, mul_one]

private theorem witness_rns357_sum :
    (∑ i : Fin 3, rnsCoeffUnsigned rnsBasis357 4 i *
      rnsBasis357.cofactor i) = (4 % (rnsBasis357.Q : ℤ)) + 2 * (rnsBasis357.Q : ℤ) := by
  have hQ : rnsBasis357.Q = 105 := by decide
  rw [Fin.sum_univ_three, hQ]
  have hc0 : rnsBasis357.cofactor 0 = 35 := by decide
  have hc1 : rnsBasis357.cofactor 1 = 21 := by decide
  have hc2 : rnsBasis357.cofactor 2 = 15 := by decide
  have hi0 : rnsBasis357.invZMod 0 = 2 :=
    invZMod_eq_of_mul rnsBasis357 0 2 (by
      rw [show rnsBasis357.cofactorNat 0 = 35 by decide]; decide)
  have hi1 : rnsBasis357.invZMod 1 = 1 :=
    invZMod_eq_of_mul rnsBasis357 1 1 (by
      rw [show rnsBasis357.cofactorNat 1 = 21 by decide]; decide)
  have hi2 : rnsBasis357.invZMod 2 = 1 :=
    invZMod_eq_of_mul rnsBasis357 2 1 (by
      rw [show rnsBasis357.cofactorNat 2 = 15 by decide]; decide)
  simp only [rnsCoeffUnsigned, RNSBasis.inv, hi0, hi1, hi2, hc0, hc1, hc2]
  decide

/-- Primary scalar & basis non-vacuity witness on `B = [3, 5, 7]` (`Q = 105`, `m_sk = 11`,
`t = 2`). -/
theorem witness_rns_3_5_7_msk11_t2 :
    rnsBasis357.Q = 105 ∧
    (rnsRingEquiv rnsBasis357).symm (rnsRingEquiv rnsBasis357 (4 : ZMod rnsBasis357.Q)) = 4 ∧
    (∑ i : Fin 3, rnsCoeffUnsigned rnsBasis357 4 i *
        rnsBasis357.cofactor i) = (4 % (rnsBasis357.Q : ℤ)) + 2 * (rnsBasis357.Q : ℤ) ∧
    (∀ p : ℕ, behzExactBconvSK rnsBasis357 11
      (fun i => ((4 : ℤ) : ZMod (rnsBasis357.q i))) ((4 : ℤ) : ZMod 11) p = ((4 : ℤ) : ZMod p)) ∧
    (∀ p : ℕ, behzExactBconvSKCentered rnsBasis357 11
      (fun i => ((-19 : ℤ) : ZMod (rnsBasis357.q i))) ((-19 : ℤ) : ZMod 11) p =
        ((-19 : ℤ) : ZMod p)) ∧
    (round (∑ i : Fin 3,
        (((2 : ℤ) * rnsCoeffUnsigned rnsBasis357 4 i : ℤ) : ℚ) / (rnsBasis357.qInt i : ℚ)) ≡
      round ((((2 : ℤ) * 4 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)) [ZMOD 2]) ∧
    (hpsSimpleScalingDyadic rnsBasis357 2 6 (rnsCoeffUnsigned rnsBasis357 4) ≡
      round ((((2 : ℤ) * 4 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)) [ZMOD 2]) ∧
    (hpsComplexScalingMod rnsBasis357 2 6 11
        (fun i => ((200 : ℤ) : ZMod (rnsBasis357.q i))) ((200 : ℤ) : ZMod 11) =
      (hpsComplexScalingInt rnsBasis357 2 6 200 : ZMod 11) ∧
      |(hpsComplexScalingInt rnsBasis357 2 6 200 : ℚ) -
          (((2 : ℤ) * 200 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)| ≤
        1 / 2 + (3 : ℚ) * 2 / (2 : ℚ) ^ 6) ∧
    (rnsBasis35.Q * 7 = 105 ∧
      (7 : ℤ) ∣ 37 + 2 * bgvRNSModDownDelta 2 7 (37 : ZMod 7) ∧
      bgvRNSModDownInt 2 7 37 ≡ 37 [ZMOD 2] ∧
      |(bgvRNSModDownInt 2 7 37 : ℚ) - (37 : ℚ) / (7 : ℕ)| ≤ (2 : ℚ) / 2 ∧
      ∀ i : Fin 2, bgvRNSModDown rnsBasis35 2 7
        (fun j => ((37 : ℤ) : ZMod (rnsBasis35.q j))) ((37 : ℤ) : ZMod 7) i =
        (bgvRNSModDownInt 2 7 37 : ZMod (rnsBasis35.q i))) := by
  have hQ : rnsBasis357.Q = 105 := by decide
  have hQ' : rnsBasis35.Q = 15 := by decide
  have hcop11 : Nat.Coprime rnsBasis357.Q 11 := by rw [hQ]; decide
  have hcop7 : Nat.Coprime rnsBasis35.Q 7 := by rw [hQ']; decide
  refine ⟨hQ, (rnsRingEquiv rnsBasis357).left_inv 4, witness_rns357_sum,
    behz_exactBconvSK_eq rnsBasis357 11 hcop11 (by decide) (by decide) (by rw [hQ]; decide),
    behz_exactBconvSK_centered_eq rnsBasis357 11 hcop11 (by decide) (by rw [hQ]; decide),
    hps_simpleScaling_exact rnsBasis357 2 4 _ (rnsCoeffUnsigned_modEq rnsBasis357 4),
    hps_simpleScaling_dyadic rnsBasis357 2 6 (ε := (1 : ℚ) / 8) 4 _
      (rnsCoeffUnsigned_modEq rnsBasis357 4) (by norm_num) ?_,
    ⟨hps_complexScaling_mod_eq rnsBasis357 2 6 11 hcop11 200,
      hps_complexScaling_error rnsBasis357 2 6 200⟩,
    ⟨by rw [hQ'], bgvRNSModDown_dvd 2 7 (by decide) 37,
      bgvRNSModDown_modEq_of_one 2 7 (by decide) 37,
      bgvRNSModDown_error_le 2 7 (by decide) (by decide) 37,
      bgvRNSModDown_eq_cast rnsBasis35 2 7 hcop7 (by decide) 37⟩⟩
  have hround : round (((((2 : ℕ) : ℤ) * 4 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)) = 0 := by
    rw [hQ, round_eq_zero_iff, Set.mem_Ico]; constructor <;> norm_num
  rw [hround, hQ]; norm_num

/-- Sharpness witness for `fastBconv_overflow_centered` at `k = 4`, `B4 = [3, 5, 7, 11]`
(`Q = 1155`): at `x = (443 : ZMod 1155)`, centered CRT reconstruction attains `α = -2`, meeting
`|α| = 2 = 4 / 2` with equality; also verifies `behz_exactBconvSK_centered_eq` at `k = 4, m_sk = 5`
on `[3, 7, 11, 13]` (`2 * (4 / 2) < 5`). -/
theorem witness_rns_centered_sharp_k4 :
    rnsBasis35711.Q = 1155 ∧
    (let x : ZMod rnsBasis35711.Q := ((443 : ℤ) : ZMod rnsBasis35711.Q)
    let c := rnsCoeffCentered rnsBasis35711 (rnsRingEquiv rnsBasis35711 x)
    (∑ i : Fin 4, c i * rnsBasis35711.cofactor i) = x.valMinAbs + (-2) * (rnsBasis35711.Q : ℤ) ∧
    |(-2 : ℤ)| = (4 / 2 : ℕ)) ∧
    (∀ p : ℕ, behzExactBconvSKCentered rnsBasis371113 5
      (fun i => ((-17 : ℤ) : ZMod (rnsBasis371113.q i))) ((-17 : ℤ) : ZMod 5) p =
        ((-17 : ℤ) : ZMod p)) := by
  have hQ : rnsBasis35711.Q = 1155 := by decide
  have hQ' : rnsBasis371113.Q = 3003 := by decide
  have : NeZero rnsBasis35711.Q := ⟨rnsBasis35711.Q_ne_zero⟩
  refine ⟨hQ, ⟨?_, by decide⟩, behz_exactBconvSK_centered_eq rnsBasis371113 5
    (by rw [hQ']; decide) (by decide) (by rw [hQ']; decide)⟩
  have hvma : ((443 : ℤ) : ZMod rnsBasis35711.Q).valMinAbs = 443 :=
    (ZMod.valMinAbs_spec _ 443).mpr ⟨rfl, by rw [hQ]; constructor <;> norm_num⟩
  have hres : rnsRingEquiv rnsBasis35711 ((443 : ℤ) : ZMod rnsBasis35711.Q) =
      fun i => ((443 : ℤ) : ZMod (rnsBasis35711.q i)) := by
    funext i; exact rnsRingEquiv_intCast rnsBasis35711 443 i
  have hi0 : rnsBasis35711.invZMod 0 = 1 :=
    invZMod_eq_of_mul rnsBasis35711 0 1 (by
      rw [show rnsBasis35711.cofactorNat 0 = 385 by decide]; decide)
  have hi1 : rnsBasis35711.invZMod 1 = 1 :=
    invZMod_eq_of_mul rnsBasis35711 1 1 (by
      rw [show rnsBasis35711.cofactorNat 1 = 231 by decide]; decide)
  have hi2 : rnsBasis35711.invZMod 2 = 2 :=
    invZMod_eq_of_mul rnsBasis35711 2 2 (by
      rw [show rnsBasis35711.cofactorNat 2 = 165 by decide]; decide)
  have hi3 : rnsBasis35711.invZMod 3 = 2 :=
    invZMod_eq_of_mul rnsBasis35711 3 2 (by
      rw [show rnsBasis35711.cofactorNat 3 = 105 by decide]; decide)
  have hc0 : rnsBasis35711.cofactor 0 = 385 := by decide
  have hc1 : rnsBasis35711.cofactor 1 = 231 := by decide
  have hc2 : rnsBasis35711.cofactor 2 = 165 := by decide
  have hc3 : rnsBasis35711.cofactor 3 = 105 := by decide
  rw [hvma, hres, hQ, Fin.sum_univ_four]
  simp only [rnsCoeffCentered, hi0, hi1, hi2, hi3, hc0, hc1, hc2, hc3]
  decide

/-- Concrete `d = 2` polynomial RNS BFV decryption and BEHZ base-conversion witness on
`B = [3, 5, 7]` (`Q = 105, t = 2, m_sk = 11, prec = 6`). -/
theorem witness_poly_rns_bfv_decryption :
    let m : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 0]
    let s : Negacyclic (ZMod rnsBasis357.Q) 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Negacyclic (ZMod rnsBasis357.Q) 2 := Negacyclic.ofCoeffs ![13, 29]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let phase : Negacyclic (ZMod rnsBasis357.Q) 2 :=
      castPoly ((BFV.delta rnsBasis357.Q 2 : ℤ) • BFV.plainLift m + v)
    let ct : Ciphertext 2 rnsBasis357.Q := ⟨a, phase + a * s⟩
    (rnsPolyEquiv rnsBasis357 2 (ct.phase s) 0 =
      Ciphertext.phase (rnsPolyEquiv rnsBasis357 2 s 0)
        ⟨rnsPolyEquiv rnsBasis357 2 ct.mask 0, rnsPolyEquiv rnsBasis357 2 ct.body 0⟩) ∧
    (hpsRNSBFVDecryptExact rnsBasis357 2 (rnsPolyEquiv rnsBasis357 2 (ct.phase s)) =
        BFV.decrypt 2 s ct) ∧
    (hpsRNSBFVDecryptDyadic rnsBasis357 2 6 (rnsPolyEquiv rnsBasis357 2 (ct.phase s)) = m) ∧
    (behzExactBconvSKPoly rnsBasis357 11
        (fun i => castPoly (q := rnsBasis357.q i) (Negacyclic.ofCoeffs ![4, 99]))
        (castPoly (q := 11) (Negacyclic.ofCoeffs ![4, 99])) 13 =
      castPoly (q := 13) (Negacyclic.ofCoeffs ![4, 99])) := by
  intro m s a v phase ct
  have hQ : rnsBasis357.Q = 105 := by decide
  have hcop11 : Nat.Coprime rnsBasis357.Q 11 := by rw [hQ]; decide
  have hph : ct.phase s = castPoly ((BFV.delta rnsBasis357.Q 2 : ℤ) • BFV.plainLift m + v) := by
    simp [ct, Ciphertext.phase, phase]
  refine ⟨rnsPolyEquiv_phase rnsBasis357 s ct 0,
    hpsRNSBFVDecryptExact_eq_decrypt rnsBasis357 2 s ct, ?_, ?_⟩
  · refine hpsRNSBFVDecryptDyadic_correct rnsBasis357 2 6 (ε := (1 : ℚ) / 8)
      (by norm_num) s ct m v hph fun j => ?_
    fin_cases j <;> simp [v, hQ] <;> norm_num
  · refine behz_exactBconvSKPoly_eq rnsBasis357 11 hcop11 (by decide)
      (Negacyclic.ofCoeffs ![4, 99]) ?_ ?_ 13 <;> intro j <;> fin_cases j <;> simp <;> omega

/-- Concrete `d = 2` polynomial BGV RNS `ModDown` (`q_last = 7` dropped onto `B' = [3, 5]`) and
RNS-to-RNS complex scaling witness. -/
theorem witness_poly_rns_moddown_and_scaling :
    let a : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![37, -19]
    let b : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![41, 25]
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a' := bgvRNSModDownPolyInt 2 7 a
    let b' := bgvRNSModDownPolyInt 2 7 b
    (bgvRNSModDownPoly rnsBasis35 2 7 (fun i => castPoly (q := rnsBasis35.q i) a) (castPoly a) =
      rnsPolyEquiv rnsBasis35 2 (castPoly (q := rnsBasis35.Q) a')) ∧
    (∀ j : Fin 2, (7 : ℤ) * (b' - a' * s).coeffs j ≡ (b - a * s).coeffs j [ZMOD 2]) ∧
    (∀ j : Fin 2,
      |((b' - a' * s).coeffs j : ℚ) - ((b - a * s).coeffs j : ℚ) / (7 : ℕ)| ≤
        ((2 : ℚ) / 2) * (1 + ∑ l : Fin 2, |(s.coeffs l : ℚ)|)) ∧
    (hpsComplexScalingPolyRNS rnsBasis357 rnsBasis1113 2 6
        (fun i => castPoly (q := rnsBasis357.q i) a)
        (fun l => castPoly (q := rnsBasis1113.q l) a) =
      rnsPolyEquiv rnsBasis1113 2
        (castPoly (q := rnsBasis1113.Q) (hpsComplexScalingPolyInt rnsBasis357 2 6 a))) := by
  intro a b s a' b'
  have hQ : rnsBasis357.Q = 105 := by decide
  have hQ' : rnsBasis35.Q = 15 := by decide
  have hQ'' : rnsBasis1113.Q = 143 := by decide
  have hcop7 : Nat.Coprime rnsBasis35.Q 7 := by rw [hQ']; decide
  have hcop143 : Nat.Coprime rnsBasis357.Q rnsBasis1113.Q := by rw [hQ, hQ'']; decide
  have hmd := bgvRNSModDownPoly_phase_error_le rnsBasis35 2 7 (by decide) hcop7 (by decide) a b s
  have hsc := hps_complexScalingPoly_rns_eq_and_error rnsBasis357 rnsBasis1113 2 6 hcop143 a
  exact ⟨hmd.1, hmd.2.2.1, hmd.2.2.2, hsc.1⟩

section RNSHybrid

private meta def rnsBasis711 : RNSBasis 2 where
  q := ![7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private meta def runMaterializedRNSHybrid (steps : ℕ) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  let B := rnsBasis711
  let hg : Odd 5 := by decide
  let s₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
  let s₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let e : Fin 2 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let ak : Fin 2 → Negacyclic (ZMod (B.Q * 13)) 4 :=
    ![Negacyclic.ofCoeffs ![3, 5, 7, 11], Negacyclic.ofCoeffs ![2, 4, 6, 8]]
  let mkKSK (t : ℕ) (s_in : Negacyclic ℤ 4) (err : Fin 2 → Negacyclic ℤ 4) :
      KeySwitchKey 4 (B.Q * 13) 2 := ⟨fun j =>
    ⟨ak j, ak j * castPoly s₂ +
      ((13 * B.cofactorNat j : ℕ) : ZMod (B.Q * 13)) • castPoly s_in +
      (t : ZMod (B.Q * 13)) • castPoly (err j)⟩⟩
  let ct₁ : Ciphertext 4 B.Q :=
    ⟨Negacyclic.ofCoeffs ![13, 29, 41, 53], Negacyclic.ofCoeffs ![7, 19, 31, 61]⟩
  let ct₂ : Ciphertext 4 B.Q :=
    ⟨Negacyclic.ofCoeffs ![5, 17, 23, 37], Negacyclic.ofCoeffs ![11, 21, 43, 59]⟩
  let aUnit : Negacyclic (ZMod B.Q) 4 := Negacyclic.ofCoeffs ![5, 17, 23, 37]
  let ctUnit : Ciphertext 4 B.Q := ⟨aUnit, aUnit * castPoly s₂ + 1⟩
  let errLe (diff : Negacyclic (ZMod B.Q) 4) (bd : ℤ) : Bool :=
    (List.finRange 4).all fun i => decide (|(diff.coeffs i).valMinAbs| ≤ bd)
  let sw2 := rnsHybridKeySwitch B 2 13 (mkKSK 2 s₁ e) ct₁
  let rel := rnsHybridRelin B 2 13 (mkKSK 2 (s₂ ^ 2) e) (tensorMul ct₁ ct₂)
  let autk1 := mkKSK 1 (galoisAutomorph 5 hg s₂) e
  let rlk1 := mkKSK 1 (s₂ ^ 2) e
  let rlkExact : KeySwitchKey 4 (B.Q * 1) 2 := ⟨fun j =>
    let a : Negacyclic (ZMod (B.Q * 1)) 4 :=
      if j.val = 0 then Negacyclic.ofCoeffs ![3, 5, 7, 11] else Negacyclic.ofCoeffs ![2, 4, 6, 8]
    ⟨a, a * castPoly s₂ + ((1 * B.cofactorNat j : ℕ) : ZMod (B.Q * 1)) • castPoly (s₂ ^ 2)⟩⟩
  let rot1 := rnsHybridAutomorphKeySwitch B 1 13 5 hg autk1 ct₁
  let rotN := Fin.foldl steps (fun c _ => rnsHybridAutomorphKeySwitch B 1 13 5 hg autk1 c) ct₁
  let relMulN := Fin.foldl steps (fun c _ => rnsHybridRelin B 1 13 rlk1 (tensorMul c ctUnit)) ct₁
  -- Exact repeated squaring (`P = 1`, zero key-switch error).
  let relSqN :=
    Fin.foldl steps (fun c _ => rnsHybridRelin B 1 1 rlkExact (tensorMul c c)) ctUnit
  (errLe (sw2.phase (castPoly s₂) - ct₁.phase (castPoly s₁)) 8,
    errLe (rel.phase (castPoly s₂) - (tensorMul ct₁ ct₂).phase (castPoly s₂)) 8,
    errLe (rot1.phase (castPoly s₂) - galoisAutomorph 5 hg (ct₁.phase (castPoly s₂))) 4,
    errLe (rotN.phase (castPoly s₂) - ct₁.phase (castPoly s₂)) 4,
    errLe (relMulN.phase (castPoly s₂) - ct₁.phase (castPoly s₂)) 4,
    decide (relSqN.phase (castPoly s₂) = 1))

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval runMaterializedRNSHybrid 16

end RNSHybrid

section RNSNativeDecode

set_option linter.hashCommand false

private meta def rnsDecodePolyRef (d : ℕ) (qs : List ℕ) (limbs : List (List ℕ)) : List ℕ :=
  (List.range d).map fun j =>
    rnsDecodeScalar qs (limbs.map fun limb => limb.getD j 0)

private meta def rnsDecodeEdgeCases : List (ℕ × List ℕ × List (List ℕ)) :=
  [ (0, [5, 7, 11], [[1, 2], [3, 4], [5, 6]]),
    (0, [], []),
    (0, [0, 5], [[1], [2]]),
    (5, [], [[1, 2, 3], [4, 5]]),
    (5, [5, 7, 11], []),
    (5, [5, 7], [[1, 2, 3, 4, 5], [2, 3, 4, 5, 6], [9, 8, 7, 6, 5]]),
    (5, [5, 7, 11], [[1, 2, 3], [4, 5, 6, 7]]),
    (6, [5, 7, 11], [[], [1, 2], [3, 4, 5, 6, 7, 8, 9]]),
    (4, [6, 10], [[1, 3, 5, 0], [3, 7, 9, 2]]),
    (4, [4, 6, 9], [[3, 2, 1, 0], [5, 4, 3, 2], [8, 7, 6, 5]]),
    (4, [0, 5], [[1, 2, 3], [4, 5, 6, 7]]),
    (4, [5, 0], [[1, 2, 3, 4], [5, 6]]),
    (3, [0], [[1, 2, 3]]),
    (4, [1, 5], [[0, 7, 2, 3], [4, 1, 0, 2]]),
    (3, [1, 1], [[2, 3, 4], [5, 6, 7]]),
    (4, [5, 7, 11], [[17, 120, 300, 42], [9, 250, 14, 199], [400, 0, 384, 77]]) ]

#guard rnsDecodeEdgeCases.all fun (d, qs, limbs) =>
  rnsDecodePoly d qs limbs == rnsDecodePolyRef d qs limbs

private meta def rnsScalingPrimes : List ℕ :=
  [4294967291, 1099511627689, 281474976710597,
   4503599627370449, 72057594037927931, 576460752303423433]

private meta def mkScalingPoly (d Q seed step : ℕ) : List ℕ :=
  (List.range d).map fun j =>
    if j = 0 then 0
    else if j = 1 then Q - 1
    else if j = 2 then Q / 2
    else (seed + j * step + j * j * 1000000007) % Q

private meta def checkRnsDecodeScaling : Bool :=
  let d := 4096
  let qs := rnsScalingPrimes
  let Q := qs.prod
  let stepA := Q / 4097 + 12345678901234567890123456789
  let stepB := Q / 2053 + 98765432109876543210987654321
  let polyA := mkScalingPoly d Q 17 stepA
  let polyB := mkScalingPoly d Q 31 stepB
  let limbsA := rnsEncodePoly qs polyA
  let limbsB := rnsEncodePoly qs polyB
  let decA := rnsDecodePoly d qs limbsA
  let decSum := rnsDecodePoly d qs (rnsPolyAddResidues qs limbsA limbsB)
  let expSum := List.zipWith (fun x y => (x + y) % Q) polyA polyB
  let raggedLimbs := match limbsA with
    | l0 :: rest => l0.take 2048 :: rest
    | [] => []
  let decRagged := rnsDecodePoly d qs raggedLimbs
  let raggedCheck := [0, 1, 2047, 2048, 4095].all fun j =>
    decRagged.getD j 0 == rnsDecodeScalar qs (raggedLimbs.map fun limb => limb.getD j 0)
  decA == polyA && decSum == expSum && raggedCheck

#guard checkRnsDecodeScaling

end RNSNativeDecode

section PublicKeyRNSEvalKeys

open Cslib.Crypto Cslib.Crypto.RLWE.PublicKey Cslib.Negacyclic Probability Turing.MultiTapeTM

private def witRnsBasis1719 : RNSBasis 2 where
  q := ![17, 19]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witBasis10091021 : RNSBasis 2 where
  q := ![1009, 1021]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witBasisEmpty : RNSBasis 0 where
  q := Fin.elim0
  hq i := i.elim0
  hcop i := i.elim0

private noncomputable abbrev witRnsCkksFam (dVal qVal ηVal : ℕ) [NeZero qVal] : Family where
  d _ := dVal
  q _ := qVal
  η _ := ηVal
  sampleS _ := OracleComp.replicate dVal (ProbComp.sampleModNat 1 2)
  sampleEPk _ := OracleComp.replicate dVal (ProbComp.sampleModNat 1 2)
  sampleU _ := OracleComp.replicate dVal (ProbComp.sampleModNat 1 2)
  sampleE0 _ := OracleComp.replicate dVal (ProbComp.sampleModNat 1 2)
  sampleE1 _ := OracleComp.replicate dVal (ProbComp.sampleModNat 1 2)

private theorem witMod2_exceeds_le_zero (d q : ℕ) (hq : 2 < q) :
    Game.succProbability ((ProbComp.eval (OracleComp.replicate d
      (ProbComp.sampleModNat 1 2))).map (exceedsBoundRes d q 1)) ≤ 0 := by
  rw [Game.succProbability_map_le_iff_toOuterMeasure_le]
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun l hl => ?_).le
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff d _ l).mp hl
  have hfalse : exceedsBoundRes d q 1 l = false := by
    simp only [exceedsBoundRes, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_lt]
    intro i hi
    have hlt : i < l.length := hlen ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hm := hmem l[i] (List.getElem_mem hlt)
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hm
    obtain ⟨x, -, hx⟩ := hm
    rw [← hx]
    have hxm : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have : NeZero q := ⟨by omega⟩
    have hv : ((x.val % 2 : ℕ) : ZMod q).valMinAbs = ((x.val % 2 : ℕ) : ℤ) :=
      ZMod.valMinAbs_natCast_eq_self.mpr (by omega)
    rw [valMinAbsResidue_eq, Int.cast_natCast, hv, abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  simp [hfalse]

private theorem witRnsCkks_encode_bounds :
    let z : Fin (4 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let m_poly : Negacyclic ℤ 4 := CKKS.encode (m := 2) (by decide) 256 z
    (∀ i : Fin 4, |m_poly.coeffs i| ≤ (130 : ℤ)) ∧
    (∀ j : Fin (4 / 2), ‖CKKS.embedInt (by decide) m_poly j - (256 : ℂ) * z j‖ ≤ 2) := by
  intro z m_poly
  have herr (j : Fin (4 / 2)) : ‖CKKS.embedInt (by decide) m_poly j - (256 : ℂ) * z j‖ ≤ 2 :=
    (CKKS.norm_embedInt_encode_sub_le (m := 2) (by decide) 256 z j).trans (by norm_num)
  refine ⟨fun i => Int.cast_le (R := ℝ) |>.mp ?_, herr⟩
  simpa only [Int.cast_abs, Int.cast_ofNat] using
    CKKS.abs_coeffs_int_le_of_embedInt (m := 2) (by decide) m_poly (fun j => by
      have hnz : ‖(256 : ℂ) * z j‖ = 128 := by
        fin_cases j
        · simp [z]
          norm_num
        · simp [z]
          norm_num
      exact (norm_le_norm_sub_add _ ((256 : ℂ) * z j)).trans
        ((add_le_add (herr j) hnz.le).trans (by norm_num))) i

-- Multi-prime KSK round-trip, BFV/BGV evaluation-key game equalities (incl. `η = 324`
-- where `(η : ZMod 323) = 1` and `η ≠ 1`), and `k = 0, d = 0 (η = 2), ℓ = 0, k_aut = 0` corners.
example :
    let ksk : KeySwitchKey 4 witRnsBasis1719.Q 3 := ⟨fun j =>
      ⟨ofCoeffs ![j.val, j.val + 1, 2, 3], ofCoeffs ![5, j.val + 7, 11, 13]⟩⟩
    let ksk0 : KeySwitchKey 0 witBasisEmpty.Q 0 := ⟨Fin.elim0⟩
    let F := witRnsCkksFam 4 323 324
    let F0 := witRnsCkksFam 0 323 2
    rnsDecodeKSKWord 4 (List.ofFn witRnsBasis1719.q)
      (rnsEncodeKSKWord 4 (List.ofFn witRnsBasis1719.q) (encodeKSK ksk)) = encodeKSK ksk ∧
    rnsDecodeKSKWord 0 [] (rnsEncodeKSKWord 0 [] (encodeKSK ksk0)) = encodeKSK ksk0 ∧
    rnsPKDecryptErrorGameWithBFVRelin F (fun _ => [17, 19]) (fun _ => 1) (fun _ => 2)
      (rnsBFVDecryptWord 4 3 [17, 19]) [] [] 0 =
      rnsPKDecryptErrorGame F (fun _ => [17, 19]) (rnsBFVDecryptWord 4 3 [17, 19]) [] [] 0 ∧
    rnsPKDecryptErrorGameWithBFVRelin F0 (fun _ => [17, 19]) (fun _ => 1) (fun _ => 2)
      (rnsBFVDecryptWord 0 3 [17, 19]) [] [] 0 =
      rnsPKDecryptErrorGame F0 (fun _ => [17, 19]) (rnsBFVDecryptWord 0 3 [17, 19]) [] [] 0 ∧
    rnsPKDecryptErrorGameWithBGVEvalKeys F (fun _ => [17, 19]) (fun _ => 1) (fun _ => 2)
      (fun _ => 7) (rnsBGVDecryptWord 4 3 [17, 19]) [] [] 0 =
      rnsPKDecryptErrorGame F (fun _ => [17, 19]) (rnsBGVDecryptWord 4 3 [17, 19]) [] [] 0 ∧
    rnsPKDecryptErrorGameWithBGVEvalKeys F (fun _ => [17, 19]) (fun _ => 1) (fun _ => 2)
      (fun _ => 0) (rnsBGVDecryptWord 4 3 [17, 19]) [] [] 0 =
      rnsPKDecryptErrorGame F (fun _ => [17, 19]) (rnsBGVDecryptWord 4 3 [17, 19]) [] [] 0 :=
  ⟨rnsDecodeKSKWord_rnsEncodeKSKWord witRnsBasis1719 _,
    rnsDecodeKSKWord_rnsEncodeKSKWord witBasisEmpty _,
    rnsBFVDecryptErrorGameWithRelin_eq _ _ _ _ _ _ _ _ (fun _ => by decide),
    rnsBFVDecryptErrorGameWithRelin_eq _ _ _ _ _ _ _ _ (fun h => absurd rfl h),
    rnsBGVDecryptErrorGameWithEvalKeys_eq _ _ _ _ _ _ _ _ _,
    rnsBGVDecryptErrorGameWithEvalKeys_eq _ _ _ _ _ _ _ _ _⟩

private noncomputable abbrev witOverflowFam (ηVal : ℕ) : Family where
  d _ := 4
  q _ := 323
  η _ := ηVal
  sampleS _ := pure [0, 0, 0, 0]
  sampleEPk _ := pure [0, 0, 0, 0]
  sampleU _ := pure [0, 0, 0, 0]
  sampleE0 _ := pure [0, 0, 0, 0]
  sampleE1 _ := pure [80, 0, 0, 0]

private theorem witOverflow_succ_eq_one (ηVal : ℕ)
    (rdec dec : List Bool → List Bool → Option (List Bool))
    (msg exp : List Bool) (hmsg : validMsgWord 4 323 msg = true)
    (heq_game : rnsPKDecryptErrorGame (witOverflowFam ηVal) (fun _ => [17, 19]) rdec msg exp 0 =
      pkDecryptErrorGame (witOverflowFam ηVal) dec msg exp 0)
    (hneq : ∀ aL : List ℕ,
      dec (encList encNat [0, 0, 0, 0]) (encodeCiphertext (encryptDet ηVal
        (keyGenDet ηVal (decodePolyResidues 4 323 [0, 0, 0, 0])
          (decodePolyResidues 4 323 aL) (decodePolyResidues 4 323 [0, 0, 0, 0]))
        (decodePolyResidues 4 323 [0, 0, 0, 0]) (decodePolyResidues 4 323 [0, 0, 0, 0])
        (decodePolyResidues 4 323 [80, 0, 0, 0])
        (decodePolyResidues 4 323 ((Decoder.list Decoder.nat).decode msg)))) ≠ some exp) :
    Game.succProbability
      (rnsPKDecryptErrorGame (witOverflowFam ηVal) (fun _ => [17, 19]) rdec msg exp 0) = 1 := by
  rw [heq_game, Game.succProbability]
  have hg : pkDecryptErrorGame (witOverflowFam ηVal) dec msg exp 0 = PMF.pure true := by
    simp only [pkDecryptErrorGame, pmf_norm, Family.eval_keyGen,
      Family.eval_encrypt (witOverflowFam ηVal) 0 _ msg hmsg, witOverflowFam]
    simp only [show ∀ aL, decide _ = true from fun aL => decide_eq_true (hneq aL), PMF.bind_const]
  rw [hg]
  simp

-- Exact `= 1` noise-overflow negative witnesses for `rnsPKDecryptErrorGameWithBFVRelin` and
-- `rnsPKDecryptErrorGameWithBGVEvalKeys` on `witRnsBasis1719` (`d = 4, t = 3, Q = 323`, zero
-- secret/ephemeral/errors except `e₁ = [80, 0, 0, 0]`, decrypting `0` to `1 ≠ 0` at coeff `0`).
example :
    let msg := encList encNat (coeffResidues (0 : Negacyclic (ZMod 323) 4))
    let exp := encList encNat (coeffResidues (0 : Negacyclic (ZMod 3) 4))
    Game.succProbability (rnsPKDecryptErrorGameWithBFVRelin (witOverflowFam 1)
      (fun _ => [17, 19]) (fun _ => 1) (fun _ => 2) (rnsBFVDecryptWord 4 3 [17, 19]) msg exp 0) =
        1 ∧
    Game.succProbability (rnsPKDecryptErrorGameWithBGVEvalKeys (witOverflowFam 3)
      (fun _ => [17, 19]) (fun _ => 1) (fun _ => 2) (fun _ => 7)
      (rnsBGVDecryptWord 4 3 [17, 19]) msg exp 0) = 1 := by
  intro msg exp
  have hsv (ηVal : ℕ) : ∀ s ∈ (ProbComp.eval ((witOverflowFam ηVal).sampleS 0)).support,
      validMsgWord 4 323 (encList encNat s) = true := fun s hs => by
    simp only [pmf_norm, PMF.mem_support_pure_iff] at hs
    subst hs
    exact validMsgWord_encList rfl (by decide)
  have hz : decodePolyResidues 4 323 [0, 0, 0, 0] = 0 := by
    ext i
    simp only [coeffs_zero, Pi.zero_apply]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
  have hdm : decodePolyResidues 4 323 ((Decoder.list Decoder.nat).decode msg) = 0 := by
    simp only [msg, Decoder.decode_enc, decodePolyResidues_coeffResidues]
  rw [rnsBFVDecryptErrorGameWithRelin_eq _ _ _ _ _ _ _ _ (fun _ => by decide),
    rnsBGVDecryptErrorGameWithEvalKeys_eq]
  refine ⟨witOverflow_succ_eq_one 1 _ (bfvDecryptWord 4 3 323) msg exp
      (validMsgWord_coeffResidues _)
      (rnsBFVDecryptErrorGame_eq (witOverflowFam 1) witRnsBasis1719 (fun _ => [17, 19]) 0 3
        (by decide) rfl (hsv 1) msg exp (validMsgWord_coeffResidues _)) fun aL heq => ?_,
    witOverflow_succ_eq_one 3 _ (bgvDecryptWord 4 3 323) msg exp (validMsgWord_coeffResidues _)
      (rnsBGVDecryptErrorGame_eq (witOverflowFam 3) witRnsBasis1719 (fun _ => [17, 19]) 0 3
        (by decide) rfl (hsv 3) msg exp (validMsgWord_coeffResidues _)) fun aL heq => ?_⟩
  · rw [bfvDecryptWord_eq _ (validMsgWord_encList (d := 4) (q := 323) rfl (by decide))] at heq
    have h0 := congrArg (fun l => l.getD 0 0) ((encList encNat).injective (Option.some.inj heq))
    simp only [hdm, coeffResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, show (0 : ℕ) < 4 by omega, ↓reduceDIte, Option.getD_some, BFV.decrypt,
      phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, add_zero, hz,
      zero_mul, zero_add, sub_zero, coeffs_zero, Pi.zero_apply, ZMod.val_zero] at h0
    have h80 : (decodePolyResidues 4 323 [80, 0, 0, 0]).coeffs ⟨0, by omega⟩ =
        ((80 : ℤ) : ZMod 323) := by simp [decodePolyResidues]
    rw [h80, ← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)] at h0
    revert h0
    decide
  · rw [bgvDecryptWord_eq _ (validMsgWord_encList (d := 4) (q := 323) rfl (by decide))] at heq
    have h0 := congrArg (fun l => l.getD 0 0) ((encList encNat).injective (Option.some.inj heq))
    simp only [hdm, coeffResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, show (0 : ℕ) < 4 by omega, ↓reduceDIte, Option.getD_some, BGV.decrypt,
      phase_encryptDet_keyGenDet, add_zero, hz,
      zero_mul, zero_add, sub_zero, coeffs_zero, Pi.zero_apply, ZMod.val_zero] at h0
    have h80 : (((3 : ℕ) : ZMod 323) • decodePolyResidues 4 323 [80, 0, 0, 0]).coeffs
        ⟨0, by omega⟩ = ((240 : ℤ) : ZMod 323) := by
      simp [decodePolyResidues]
      norm_num
    simp only [coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly, h80] at h0
    revert h0
    decide

-- Multi-prime `RNSBasis 2` (`[1009, 1021]`, `Q = 1030189`), `d = 4`, 2 distinct nonzero CKKS
-- slots `z = ![1/2, -(1/2)]`: strict `< 1` passing witness for both games.
example :
    let qs : ℕ → List ℕ := fun _ => [1009, 1021]
    let zAct : Fin (4 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let msg := encList encNat (coeffResidues (castPoly (q := 1030189)
      (CKKS.encode (m := 2) (by decide) 256 zAct)))
    let hd : (witRnsCkksFam 4 1030189 1030190).d 0 ≠ 0 := by decide
    Game.succProbability
      (rnsCKKSDecryptErrorGame (witRnsCkksFam 4 1030189 1030190) qs 0 hd msg 256 zAct (1 / 4))
      < 1 ∧
    Game.succProbability
      (rnsCKKSDecryptErrorGameWithEvalKeys (witRnsCkksFam 4 1030189 1030190) qs
        (fun _ => 1) (fun _ => 2) (fun _ => 7) 0 hd msg 256 zAct (1 / 4)) < 1 := by
  intro qs zAct msg hd
  obtain ⟨hbd, herr⟩ := witRnsCkks_encode_bounds
  have h0 := witMod2_exceeds_le_zero 4 1030189 (by decide)
  have hη : ((witRnsCkksFam 4 1030189 1030190).η 0 :
      ZMod ((witRnsCkksFam 4 1030189 1030190).q 0)) = 1 := by decide
  have hle := succProbability_rnsCKKSDecryptErrorGame_le (witRnsCkksFam 4 1030189 1030190)
    witBasis10091021 qs 0 hd (by decide) (by decide) (CKKS.encode (m := 2) (by decide) 256 zAct)
    (Δ := 256) (E_m := 2) (ε_target := 1 / 4) zAct 130 1 1 1 1 (fun _ => hη)
    (fun _ => by norm_num) (fun _ => hbd) herr (fun _ => by decide)
    (fun _ => by norm_num [witRnsCkksFam, pkNoiseBound])
    0 0 0 0 0 (fun _ => h0) (fun _ => h0) (fun _ => h0) (fun _ => h0) (fun _ => h0)
  rw [rnsCKKSDecryptErrorGameWithEvalKeys_eq]
  exact ⟨hle.trans_lt (by norm_num), hle.trans_lt (by norm_num)⟩

-- Multi-prime `RNSBasis 2` (`[1009, 1021]`, `Q = 1030189`), `d = 4`, 2 distinct nonzero CKKS
-- slots `z = ![1/2, -(1/2)]`: exact `= 1` target-slot mismatch failure witness for both games.
example :
    let qs : ℕ → List ℕ := fun _ => [1009, 1021]
    let zAct : Fin (4 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let zBad : Fin (4 / 2) → ℂ := ![(3 / 2 : ℂ), -(1 / 2 : ℂ)]
    let msg := encList encNat (coeffResidues (castPoly (q := 1030189)
      (CKKS.encode (m := 2) (by decide) 256 zAct)))
    let hd : (witRnsCkksFam 4 1030189 1030190).d 0 ≠ 0 := by decide
    Game.succProbability
      (rnsCKKSDecryptErrorGame (witRnsCkksFam 4 1030189 1030190) qs 0 hd msg 256 zBad (1 / 2))
      = 1 ∧
    Game.succProbability
      (rnsCKKSDecryptErrorGameWithEvalKeys (witRnsCkksFam 4 1030189 1030190) qs
        (fun _ => 1) (fun _ => 2) (fun _ => 7) 0 hd msg 256 zBad (1 / 2)) = 1 := by
  intro qs zAct zBad msg hd
  obtain ⟨hbd, herr⟩ := witRnsCkks_encode_bounds
  have h0 := witMod2_exceeds_le_zero 4 1030189 (by decide)
  have hη : ((witRnsCkksFam 4 1030189 1030190).η 0 :
      ZMod ((witRnsCkksFam 4 1030189 1030190).q 0)) = 1 := by decide
  have hmis : (1 / 2 : ℝ) + (2 + (4 : ℝ) * (pkNoiseBound 4 1 1 1 1 : ℝ)) / 256 <
      ‖zAct ⟨0, by decide⟩ - zBad ⟨0, by decide⟩‖ := by
    have hsub : zAct ⟨0, by decide⟩ - zBad ⟨0, by decide⟩ = -1 := by
      change (1 / 2 : ℂ) - (3 / 2 : ℂ) = -1
      norm_num
    rw [hsub, norm_neg, norm_one]
    norm_num [pkNoiseBound]
  have heq1 := succProbability_rnsCKKSDecryptErrorGame_eq_one (witRnsCkksFam 4 1030189 1030190)
    witBasis10091021 qs 0 hd (by decide) (by decide) (CKKS.encode (m := 2) (by decide) 256 zAct)
    (by norm_num : (0 : ℝ) < 256) zAct zBad 130 1 1 1 1 hη hbd ⟨0, by decide⟩
    (herr ⟨0, by decide⟩) (by decide) hmis h0 h0 h0 h0 h0
  rw [rnsCKKSDecryptErrorGameWithEvalKeys_eq]
  exact ⟨heq1, heq1⟩

-- Degenerate `d = 1` boundary witness exercising the vacuous `2 ≤ F.d κ →` guard on
-- `succProbability_rnsCKKSDecryptErrorGame_le` (with `η = 0`, `Δ = -1`, and `0` tail bounds).
example :
    let qs : ℕ → List ℕ := fun _ => [17, 19]
    let z : Fin (1 / 2) → ℂ := fun j => j.elim0
    let msg := encList encNat (coeffResidues (castPoly (q := 323) (0 : Negacyclic ℤ 1)))
    Game.succProbability
      (rnsCKKSDecryptErrorGame (witRnsCkksFam 1 323 0) qs 0 (by decide) msg (-1) z (-1)) ≤ 0 := by
  intro qs z msg
  have hle := succProbability_rnsCKKSDecryptErrorGame_le (witRnsCkksFam 1 323 0) witRnsBasis1719
    qs 0 (by decide) (by decide) (by decide) (0 : Negacyclic ℤ 1) (Δ := -1) (E_m := 0)
    (ε_target := -1) z 0 0 0 0 0 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun j => j.elim0) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) 0 0 0 0 0
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))
  simpa only [msg, map_zero, add_zero] using hle

-- Growing uniform poly-time / strict PPT certificates for all new word-level RNS evaluation-key
-- algorithms and `rnsCKKSPhaseWord`.
example :
    let d : ℕ → ℕ := fun κ => 2 * (κ + 1)
    let qs : ℕ → List ℕ := fun κ => [2 * κ + 3, 2 * κ + 5]
    let F : Family :=
      { d := d
        q := fun κ => (qs κ).prod
        η := fun _ => 1
        neZero_q := fun κ => ⟨by
          simp only [qs, List.prod_cons, List.prod_nil, mul_one]
          positivity⟩
        sampleS := fun κ => OracleComp.replicate (d κ) (ProbComp.sampleModNat 1 2)
        sampleEPk := fun κ => OracleComp.replicate (d κ) (ProbComp.sampleModNat 1 2)
        sampleU := fun κ => OracleComp.replicate (d κ) (ProbComp.sampleModNat 1 2)
        sampleE0 := fun κ => OracleComp.replicate (d κ) (ProbComp.sampleModNat 1 2)
        sampleE1 := fun κ => OracleComp.replicate (d κ) (ProbComp.sampleModNat 1 2) }
    ComputableInPolyTime (fun p : ℕ × List Bool => rnsEncodeKSKWord (d p.1) (qs p.1) p.2)
      (encProd encUnary encBits) encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => rnsDecodeKSKWord (d p.1) (qs p.1) p.2)
      (encProd encUnary encBits) encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      rnsCKKSPhaseWord (d p.1) (qs p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encBits) ∧
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, epk, msg⟩ => rnsEncryptWithAuxKey F qs κ epk msg) ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (rnsBFVKeyGenWithRelin F qs (fun _ => 1) (fun κ => κ + 1)) ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (rnsBGVKeyGenWithEvalKeys F qs (fun _ => 1) (fun κ => κ + 1) (fun κ => 2 * κ + 1)) := by
  intro d qs F
  have hd : ComputableInPolyTime d encUnary encUnary := by realize_ppt [d]
  have hqs : ComputableInPolyTime qs encUnary (encList encNat) := by realize_ppt [qs]
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    (by realize_ppt : ComputableInPolyTime (fun κ => (2 * κ + 3) * (2 * κ + 5))
      encUnary encNat).of_enc_eq fun κ => by
        simp [F, qs]
  have hη : ComputableInPolyTime F.η encUnary encNat := ComputableInPolyTime.const 1
  have hb : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encNat := ComputableInPolyTime.const 1
  have hℓ : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary := by realize_ppt
  have hk : ComputableInPolyTime (fun κ => 2 * κ + 1) encUnary encUnary := by realize_ppt
  have hS : IsPPTOn encUnary (encList encNat) F.sampleS := by
    have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
      isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
    realize_ppt [F, d]
  exact ⟨computableInPolyTime_rnsEncodeKSKWord (hd.comp (ComputableInPolyTime.fst _ _))
      (hqs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _),
    computableInPolyTime_rnsDecodeKSKWord (hd.comp (ComputableInPolyTime.fst _ _))
      (hqs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _),
    computableInPolyTime_rnsCKKSPhaseWord hd hqs,
    isPPTOn_rnsEncryptWithAuxKey hd hq hη hqs hS hS hS,
    isPPTOn_rnsBFVKeyGenWithRelin hd hq hb hℓ hqs hS hS,
    isPPTOn_rnsBGVKeyGenWithEvalKeys hd hq hη hb hℓ hk hqs hS hS⟩

end PublicKeyRNSEvalKeys

end CslibFrontierTests.Crypto.RNSArithmetic
