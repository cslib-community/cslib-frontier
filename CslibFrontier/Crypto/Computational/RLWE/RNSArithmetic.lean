/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Foundations.NumberTheory.CRTCircle
public import CslibFrontier.Foundations.NumberTheory.CRTSign

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BEHZ '16 / HPS '19 RNS Arithmetic & Basis Conversion for FHE

Formalizes Residue Number System (RNS) arithmetic, fast and exact base conversions, BFV
scale-and-round routines, and BGV prime-dropping modulus switching over `ZMod Q` and
`Negacyclic (ZMod Q) d`:

1. **RNS Basis & Ring Isomorphisms** (`RNSBasis`, `rnsRingEquiv`, `rnsPolyEquiv`):
   computable Chinese Remainder Theorem ring isomorphisms `ZMod B.Q ≃+* (∀ i, ZMod (B.q i))` and
   `Negacyclic (ZMod B.Q) d ≃+* (∀ i, Negacyclic (ZMod (B.q i)) d)` built directly from
   `Cslib.crtCofactor` and local modular inverses.
2. **BEHZ '16 Fast & Exact Shenoy–Kumaresan Base Conversion** (`fastBconv`,
   `fastBconv_overflow_unsigned`, `fastBconv_overflow_centered`, `behzExactBconvSK`,
   `behz_exactBconvSK_eq`, `behzExactBconvSKCentered`, `behz_exactBconvSK_centered_eq`):
   sharp overflow bounds `0 ≤ α ≤ k - 1` (unsigned, `k ≥ 1`) and `|α| ≤ k / 2` (centered), plus
   exact redundant-modulus recovery `behzExactBconvSK x p = x` for every target modulus `p` under
   `k ≤ m_sk` (unsigned) or `2 * (k / 2) < m_sk` (centered).
3. **HPS '19 Exact & Dyadic BFV Scale-and-Round** (`hps_simpleScaling_exact`,
   `hps_simpleScaling_dyadic`, `hpsRNSBFVDecryptExact_eq_decrypt`,
   `hpsRNSBFVDecryptDyadic_correct`, `hps_complexScaling_mod_eq`, `hps_complexScaling_error`):
   exact and `prec`-bit dyadic RNS BFV decryption matching `BFV.decrypt` directly via
   `Cslib.crt_circle_identity` and `Cslib.crt_dyadicCircleApprox_close`, plus RNS BFV
   multiplication complex scaling `Q → P` with error `≤ 1/2 + k * t / 2 ^ prec`.
4. **BGV RNS `ModDown`** (`bgvRNSModDown`, `bgvRNSModDown_dvd`,
   `bgvRNSModDown_eq_cast`, `bgvRNSModDown_modEq`, `bgvRNSModDown_modEq_of_one`,
   `bgvRNSModDown_zmod_eq`, `bgvRNSModDown_error_le`, `bgvRNSModDownPoly_phase_error_le`):
   prime-dropping congruence-preserving modulus switch `Q' * q_last → Q'` with exact divisibility,
   plaintext-modulus congruence, `|c' - c / q_last| ≤ t / 2`, and polynomial phase error bound.

## Scope

This module provides computable RNS representations, exact/dyadic BFV scaling, Shenoy–Kumaresan
base conversion, and BGV prime-dropping `ModDown` operations and algebraic error bounds; primary
paper PDFs were not locally inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.RNSBasis`, `Cslib.Crypto.RLWE.rnsRingEquiv`,
  `Cslib.Crypto.RLWE.rnsPolyEquiv`: pairwise coprime RNS basis and computable scalar and
  negacyclic CRT equivalences.
* `Cslib.Crypto.RLWE.fastBconv`, `Cslib.Crypto.RLWE.fastBconvCentered`,
  `Cslib.Crypto.RLWE.behzExactBconvSK`, `Cslib.Crypto.RLWE.behzExactBconvSKCentered`,
  `Cslib.Crypto.RLWE.behzExactBconvSKPoly`: BEHZ '16 / Shenoy–Kumaresan fast and exact base
  conversions.
* `Cslib.Crypto.RLWE.hpsSimpleScalingDyadic`, `Cslib.Crypto.RLWE.hpsRNSBFVDecryptExact`,
  `Cslib.Crypto.RLWE.hpsRNSBFVDecryptDyadic`, `Cslib.Crypto.RLWE.hpsComplexScalingMod`,
  `Cslib.Crypto.RLWE.hpsComplexScalingPolyRNS`: HPS '19 BFV RNS simple decryption scaling and
  complex multiplication scaling.
* `Cslib.Crypto.RLWE.bgvRNSModDown`, `Cslib.Crypto.RLWE.bgvRNSModDownInt`,
  `Cslib.Crypto.RLWE.bgvRNSModDownPoly`, `Cslib.Crypto.RLWE.bgvRNSModDownPolyInt`: BGV
  prime-dropping `ModDown` routines.

## Main results

* `Cslib.Crypto.RLWE.fastBconv_overflow_unsigned`,
  `Cslib.Crypto.RLWE.fastBconv_overflow_centered`: unsigned and centered CRT reconstruction
  overflow bounds.
* `Cslib.Crypto.RLWE.behz_exactBconvSK_eq`, `Cslib.Crypto.RLWE.behz_exactBconvSK_centered_eq`,
  `Cslib.Crypto.RLWE.behz_exactBconvSKPoly_eq`: zero-error Shenoy–Kumaresan base conversion.
* `Cslib.Crypto.RLWE.hps_simpleScaling_exact`, `Cslib.Crypto.RLWE.hps_simpleScaling_dyadic`,
  `Cslib.Crypto.RLWE.hpsRNSBFVDecryptExact_eq_decrypt`,
  `Cslib.Crypto.RLWE.hpsRNSBFVDecryptDyadic_correct`: exact equivalence with `BFV.decrypt` and
  dyadic decryption correctness.
* `Cslib.Crypto.RLWE.hps_complexScaling_mod_eq`, `Cslib.Crypto.RLWE.hps_complexScaling_error`,
  `Cslib.Crypto.RLWE.hps_complexScalingPoly_rns_eq_and_error`: RNS consistency and error bound
  for HPS '19 complex scaling.
* `Cslib.Crypto.RLWE.bgvRNSModDown_dvd`, `Cslib.Crypto.RLWE.bgvRNSModDown_eq_cast`,
  `Cslib.Crypto.RLWE.bgvRNSModDown_modEq_of_one`, `Cslib.Crypto.RLWE.bgvRNSModDown_zmod_eq`,
  `Cslib.Crypto.RLWE.bgvRNSModDown_error_le`, `Cslib.Crypto.RLWE.bgvRNSModDownPoly_phase_error_le`:
  BGV `ModDown` divisibility, plaintext-modulus congruence, and phase scaling error bounds.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], SAC 2016 / LNCS, 2017.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019 / LNCS, 2019.
* [A. P. Shenoy and R. Kumaresan, *Fast base extension using a redundant modulus in
  RNS*][ShenoyKumaresan1989], IEEE Trans. Computers 38(2), 1989.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Finset

/-! ## Section 1: RNS Basis and CRT Ring Isomorphisms -/

/-- An RNS (Residue Number System) basis of `k` pairwise coprime moduli `q_i > 1`. -/
structure RNSBasis (k : ℕ) where
  /-- The `k` pairwise coprime RNS moduli. -/
  q : Fin k → ℕ
  /-- Every RNS modulus is strictly greater than `1`. -/
  hq : ∀ i, 1 < q i
  /-- The RNS moduli are pairwise coprime. -/
  hcop : Pairwise fun i j => Nat.Coprime (q i) (q j)

namespace RNSBasis

variable {k : ℕ} (B : RNSBasis k)

/-- The composite RNS modulus `Q = ∏ i, q_i`. -/
@[expose] def Q : ℕ := ∏ i : Fin k, B.q i

/-- The `i`-th RNS modulus viewed in `ℤ`. -/
@[expose] def qInt (i : Fin k) : ℤ := (B.q i : ℤ)

/-- Natural-number CRT cofactor `Q_i = ∏_{j ≠ i} q_j`. -/
@[expose] def cofactorNat (i : Fin k) : ℕ := ∏ j ∈ univ.erase i, B.q j

/-- Integer CRT cofactor `Q_i = crtCofactor B.qInt i`. -/
@[expose] def cofactor (i : Fin k) : ℤ := crtCofactor B.qInt i

/-- Local modular inverse `Q_i⁻¹ mod q_i` in `ZMod (B.q i)`. -/
@[expose] def invZMod (i : Fin k) : ZMod (B.q i) := (B.cofactorNat i : ZMod (B.q i))⁻¹

/-- Canonical integer representative `inv_i ∈ [0, q_i)` of `Q_i⁻¹ mod q_i`. -/
@[expose] def inv (i : Fin k) : ℤ := ((B.invZMod i).val : ℤ)

theorem q_pos (i : Fin k) : 0 < B.q i := lt_trans zero_lt_one (B.hq i)

theorem q_ne_zero (i : Fin k) : B.q i ≠ 0 := (B.q_pos i).ne'

theorem qInt_pos (i : Fin k) : 0 < B.qInt i := by rw [qInt]; exact_mod_cast B.q_pos i

theorem Q_pos : 0 < B.Q :=
  Finset.prod_induction B.q (fun n => 0 < n) (fun _ _ ha hb => Nat.mul_pos ha hb) Nat.one_pos
    fun i _ => B.q_pos i

theorem Q_ne_zero : B.Q ≠ 0 := B.Q_pos.ne'

theorem prod_qInt_eq_Q : (∏ i : Fin k, B.qInt i) = (B.Q : ℤ) := by
  simp [Q, qInt]

theorem q_dvd_Q (i : Fin k) : B.q i ∣ B.Q := dvd_prod_of_mem B.q (mem_univ i)

theorem cofactor_eq_natCast (i : Fin k) : B.cofactor i = (B.cofactorNat i : ℤ) := by
  simp [cofactor, crtCofactor, cofactorNat, qInt]

theorem q_mul_cofactorNat (i : Fin k) : B.q i * B.cofactorNat i = B.Q :=
  mul_prod_erase univ B.q (mem_univ i)

theorem qInt_mul_cofactor (i : Fin k) : B.qInt i * B.cofactor i = (B.Q : ℤ) := by
  rw [cofactor, mul_crtCofactor, prod_qInt_eq_Q]

theorem cofactorNat_pos (i : Fin k) : 0 < B.cofactorNat i :=
  Finset.prod_induction B.q (fun n => 0 < n) (fun _ _ ha hb => Nat.mul_pos ha hb) Nat.one_pos
    fun j _ => B.q_pos j

theorem cofactor_pos (i : Fin k) : 0 < B.cofactor i := by
  rw [cofactor_eq_natCast]; exact_mod_cast B.cofactorNat_pos i

theorem q_dvd_cofactorNat {i j : Fin k} (hij : i ≠ j) : B.q i ∣ B.cofactorNat j :=
  dvd_prod_of_mem B.q (mem_erase.mpr ⟨hij, mem_univ i⟩)

theorem hcop_int : Pairwise fun i j => IsCoprime (B.qInt i) (B.qInt j) :=
  fun _ _ h => Nat.isCoprime_iff_coprime.mpr (B.hcop h)

theorem coprime_cofactorNat (i : Fin k) : Nat.Coprime (B.cofactorNat i) (B.q i) :=
  Nat.Coprime.prod_left fun _ hj => B.hcop (mem_erase.mp hj).1

theorem cofactorNat_mul_invZMod (i : Fin k) :
    (B.cofactorNat i : ZMod (B.q i)) * B.invZMod i = 1 :=
  ZMod.coe_mul_inv_eq_one (B.cofactorNat i) (B.coprime_cofactorNat i)

theorem cofactor_mul_inv_modEq (i : Fin k) :
    B.cofactor i * B.inv i ≡ 1 [ZMOD B.qInt i] := by
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  rw [qInt, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one, cofactor_eq_natCast,
    inv, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact B.cofactorNat_mul_invZMod i

end RNSBasis

/-- Computable RNS CRT ring isomorphism `ZMod B.Q ≃+* (∀ i, ZMod (B.q i))`. -/
@[expose] def rnsRingEquiv {k : ℕ} (B : RNSBasis k) :
    ZMod B.Q ≃+* (∀ i : Fin k, ZMod (B.q i)) :=
  let toF : ZMod B.Q →+* (∀ i : Fin k, ZMod (B.q i)) :=
    RingHom.pi fun i => ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))
  let invF : (∀ i : Fin k, ZMod (B.q i)) → ZMod B.Q := fun v =>
    ∑ i : Fin k, (((v i * B.invZMod i).val : ℕ) : ZMod B.Q) * (B.cofactorNat i : ZMod B.Q)
  have hright : Function.RightInverse invF toF := fun v => by
    funext j
    have : NeZero (B.q j) := ⟨B.q_ne_zero j⟩
    simp only [toF, invF, RingHom.pi_apply, map_sum, map_mul, map_natCast]
    rw [sum_eq_single j]
    · rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (B.invZMod j), B.cofactorNat_mul_invZMod j,
        mul_one]
    · intro i _ hij
      have h0 : (B.cofactorNat i : ZMod (B.q j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (B.q_dvd_cofactorNat hij.symm)
      rw [h0, mul_zero]
    · intro hj; exact absurd (mem_univ j) hj
  have hleft : Function.LeftInverse invF toF := by
    have : NeZero B.Q := ⟨B.Q_ne_zero⟩
    have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    have hcard : Fintype.card (ZMod B.Q) = Fintype.card (∀ i : Fin k, ZMod (B.q i)) := by
      rw [ZMod.card, Fintype.card_pi]; simp [RNSBasis.Q]
    have hbij := (Fintype.bijective_iff_surjective_and_card toF).mpr ⟨hright.surjective, hcard⟩
    exact fun x => hbij.1 (hright (toF x))
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

@[simp] theorem rnsRingEquiv_apply {k : ℕ} (B : RNSBasis k) (x : ZMod B.Q) (i : Fin k) :
    rnsRingEquiv B x i = ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i)) x := rfl

theorem rnsRingEquiv_symm_apply {k : ℕ} (B : RNSBasis k) (v : ∀ i : Fin k, ZMod (B.q i)) :
    (rnsRingEquiv B).symm v =
      ∑ i : Fin k, (((v i * B.invZMod i).val : ℕ) : ZMod B.Q) *
        (B.cofactorNat i : ZMod B.Q) := rfl

theorem rnsRingEquiv_intCast {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsRingEquiv B (x : ZMod B.Q) i = (x : ZMod (B.q i)) := by
  simp [rnsRingEquiv_apply]

/-- Computable RNS CRT isomorphism on negacyclic polynomial rings
`Negacyclic (ZMod B.Q) d ≃+* (∀ i, Negacyclic (ZMod (B.q i)) d)`. -/
@[expose] def rnsPolyEquiv {k : ℕ} (B : RNSBasis k) (d : ℕ) :
    Negacyclic (ZMod B.Q) d ≃+* (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :=
  let toF : Negacyclic (ZMod B.Q) d →+* (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :=
    RingHom.pi fun i => mapPoly (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i)))
  { toFun := toF
    invFun := fun f => Negacyclic.ofCoeffs fun j =>
      (rnsRingEquiv B).symm fun i => (f i).coeffs j
    left_inv := fun p => by
      ext j
      simp only [toF, RingHom.pi_apply, coeffs_mapPoly]
      exact (rnsRingEquiv B).left_inv (p.coeffs j)
    right_inv := fun f => by
      funext i; ext j
      have h := congrFun ((rnsRingEquiv B).apply_symm_apply fun l => (f l).coeffs j) i
      simpa only [toF, RingHom.pi_apply, Negacyclic.coeffs_ofCoeffs, coeffs_mapPoly,
        rnsRingEquiv_apply] using h
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

@[simp] theorem rnsPolyEquiv_apply {k : ℕ} (B : RNSBasis k) (d : ℕ)
    (p : Negacyclic (ZMod B.Q) d) (i : Fin k) :
    rnsPolyEquiv B d p i = mapPoly (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))) p := rfl

@[simp] theorem rnsPolyEquiv_coeffs {k : ℕ} (B : RNSBasis k) (d : ℕ)
    (p : Negacyclic (ZMod B.Q) d) (i : Fin k) (j : Fin d) :
    (rnsPolyEquiv B d p i).coeffs j = rnsRingEquiv B (p.coeffs j) i := rfl

/-- RLWE decryption phase `b - a * s` commutes componentwise with `rnsPolyEquiv`. -/
theorem rnsPolyEquiv_phase {k d : ℕ} (B : RNSBasis k)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q) (i : Fin k) :
    rnsPolyEquiv B d (ct.phase s) i =
      Ciphertext.phase (rnsPolyEquiv B d s i)
        ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩ := by
  simp [Ciphertext.phase]

/-! ## Section 2: BEHZ '16 Fast & Exact Shenoy–Kumaresan Base Conversion -/

/-- Unsigned CRT coefficient `c_i = (x * Q_i⁻¹) mod q_i ∈ [0, q_i)` via `Cslib.crtCoefficient`. -/
@[expose] def rnsCoeffUnsigned {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) : ℤ :=
  crtCoefficient (B.qInt i) (B.inv i) x

/-- Unsigned CRT coefficient computed purely from RNS residues `r : ∀ i, ZMod (B.q i)`. -/
@[expose] def rnsCoeffUnsignedOfRes {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (i : Fin k) : ℤ :=
  ((r i * B.invZMod i).val : ℤ)

/-- Centered CRT coefficient `c_i = ((r_i * Q_i⁻¹ : ZMod q_i).valMinAbs) ∈ (-q_i/2, q_i/2]`. -/
@[expose] def rnsCoeffCentered {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (i : Fin k) : ℤ :=
  (r i * B.invZMod i).valMinAbs

theorem rnsCoeffUnsignedOfRes_intCast {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsCoeffUnsignedOfRes B (fun j => (x : ZMod (B.q j))) i = rnsCoeffUnsigned B x i := by
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hmem := crtCoefficient_mem (B.qInt_pos i) (B.inv i) x
  have hcast :
      ((rnsCoeffUnsigned B x i : ℤ) : ZMod (B.q i)) = (x : ZMod (B.q i)) * B.invZMod i := by
    rw [rnsCoeffUnsigned, crtCoefficient, RNSBasis.qInt, ZMod.intCast_mod, Int.cast_mul,
      RNSBasis.inv, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hnat : rnsCoeffUnsigned B x i = (((rnsCoeffUnsigned B x i).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg hmem.1).symm
  have hlt : (rnsCoeffUnsigned B x i).toNat < B.q i := by
    have : (rnsCoeffUnsigned B x i : ℤ) < (B.q i : ℤ) := hmem.2
    omega
  rw [rnsCoeffUnsignedOfRes, ← hcast, hnat, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]

theorem rnsCoeffUnsigned_modEq {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsCoeffUnsigned B x i * B.cofactor i ≡ x [ZMOD B.qInt i] :=
  crtCoefficient_modEq (B.qInt i) (B.inv i) x (B.cofactor i) (B.cofactor_mul_inv_modEq i)

theorem rnsCoeffCentered_modEq {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsCoeffCentered B (fun j => (x : ZMod (B.q j))) i * B.cofactor i ≡ x [ZMOD B.qInt i] := by
  rw [RNSBasis.qInt, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, rnsCoeffCentered,
    ZMod.coe_valMinAbs, RNSBasis.cofactor_eq_natCast, Int.cast_natCast, mul_assoc,
    mul_comm (B.invZMod i), B.cofactorNat_mul_invZMod i, mul_one]

/-- Integer CRT sum identity derived directly from `Cslib.crt_circle_identity`:
any valid CRT coefficient vector satisfies `∑ i, c_i * Q_i = x + z * Q` for some `z : ℤ`. -/
theorem rns_crt_sum_eq_add_mul {k : ℕ} (B : RNSBasis k) (c : Fin k → ℤ) (x : ℤ)
    (hc : ∀ i, c i * B.cofactor i ≡ x [ZMOD B.qInt i]) :
    ∃ z : ℤ, (∑ i : Fin k, c i * B.cofactor i) = x + z * (B.Q : ℤ) := by
  obtain ⟨z, hz⟩ := crt_circle_identity B.qInt c x B.qInt_pos B.hcop_int hc
  rw [B.prod_qInt_eq_Q] at hz
  refine ⟨z, ?_⟩
  have hQ0 : ((B.Q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast B.Q_ne_zero
  have hmul : (∑ i : Fin k, (c i : ℚ) * (B.cofactor i : ℚ)) =
      ((B.Q : ℤ) : ℚ) * (∑ i : Fin k, (c i : ℚ) / (B.qInt i : ℚ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hqi : (B.qInt i : ℚ) ≠ 0 := by exact_mod_cast (B.qInt_pos i).ne'
    have hQi : ((B.Q : ℤ) : ℚ) = (B.qInt i : ℚ) * (B.cofactor i : ℚ) := by
      exact_mod_cast (B.qInt_mul_cofactor i).symm
    rw [hQi]; field_simp
  have hrat : (∑ i : Fin k, (c i : ℚ) * (B.cofactor i : ℚ)) =
      (x : ℚ) + (z : ℚ) * ((B.Q : ℤ) : ℚ) := by
    rw [hmul, show ∑ i, (c i : ℚ) / (B.qInt i : ℚ) = (x : ℚ) / ((B.Q : ℤ) : ℚ) + (z : ℚ) by
      linarith]
    field_simp
  exact_mod_cast hrat

/-- BEHZ '16 unsigned fast base conversion `FastBconv(r, p) = ∑ i, c_i * Q_i mod p`,
computed purely from the RNS residues `r` in basis `B`. -/
@[expose] def fastBconv {k : ℕ} (B : RNSBasis k) (r : ∀ i : Fin k, ZMod (B.q i)) (p : ℕ) :
    ZMod p :=
  ∑ i : Fin k, (rnsCoeffUnsignedOfRes B r i : ZMod p) * (B.cofactorNat i : ZMod p)

/-- BEHZ '16 centered fast base conversion `FastBconvCentered(r, p) = ∑ i, c_i^± * Q_i mod p`,
computed purely from the RNS residues `r` in basis `B`. -/
@[expose] def fastBconvCentered {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (p : ℕ) : ZMod p :=
  ∑ i : Fin k, (rnsCoeffCentered B r i : ZMod p) * (B.cofactorNat i : ZMod p)

/-- **Unsigned Fast Base Conversion Overflow** (after Bajard–Eynard–Hasan–Zucca): for `k ≥ 1` and
any integer `x`, the unsigned CRT lift `∑ i, rnsCoeffUnsigned B x i * Q_i` equals
`(x % Q) + α * Q` with `0 ≤ α ≤ k - 1`. -/
theorem fastBconv_overflow_unsigned {k : ℕ} (B : RNSBasis k) (hk : 1 ≤ k) (x : ℤ) :
    ∃ α : ℤ,
      (∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i) =
        (x % (B.Q : ℤ)) + α * (B.Q : ℤ) ∧
      0 ≤ α ∧ α ≤ (k : ℤ) - 1 := by
  obtain ⟨z, hz⟩ := rns_crt_sum_eq_add_mul B (rnsCoeffUnsigned B x) x (rnsCoeffUnsigned_modEq B x)
  have hQ : (0 : ℤ) < (B.Q : ℤ) := by exact_mod_cast B.Q_pos
  let α : ℤ := z + x / (B.Q : ℤ)
  have heq : (∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i) =
      (x % (B.Q : ℤ)) + α * (B.Q : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod x (B.Q : ℤ)
    rw [hz]; dsimp only [α]; linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i :=
    sum_nonneg fun i _ =>
      mul_nonneg (crtCoefficient_mem (B.qInt_pos i) (B.inv i) x).1 (B.cofactor_pos i).le
  have hsum_lt : (∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i) <
      (k : ℤ) * (B.Q : ℤ) := by
    calc (∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i)
        ≤ ∑ i : Fin k, ((B.qInt i - 1) * B.cofactor i) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (by
              unfold rnsCoeffUnsigned
              linarith [(crtCoefficient_mem (B.qInt_pos i) (B.inv i) x).2])
            (B.cofactor_pos i).le
      _ ≤ ∑ _i : Fin k, ((B.Q : ℤ) - 1) := sum_le_sum fun i _ => by
          have := B.qInt_mul_cofactor i; have := B.cofactor_pos i; linarith
      _ = (k : ℤ) * ((B.Q : ℤ) - 1) := by simp [mul_sub]
      _ < (k : ℤ) * (B.Q : ℤ) := by
          have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
          nlinarith
  have hmod_lo : 0 ≤ x % (B.Q : ℤ) := Int.emod_nonneg x hQ.ne'
  have hmod_hi : x % (B.Q : ℤ) < (B.Q : ℤ) := Int.emod_lt_of_pos x hQ
  refine ⟨α, heq, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **Centered Fast Base Conversion Overflow**: for any `x : ZMod B.Q`, using centered CRT
coefficients `c_i = ((rnsRingEquiv B x i * B.invZMod i).valMinAbs)`, the lift satisfies
`∑ i, c_i * Q_i = x.valMinAbs + α * Q` with `2 * |α| ≤ k` (equivalently `|α| ≤ k / 2`). -/
theorem fastBconv_overflow_centered {k : ℕ} (B : RNSBasis k) (x : ZMod B.Q) :
    let c : Fin k → ℤ := rnsCoeffCentered B (rnsRingEquiv B x)
    ∃ α : ℤ,
      (∑ i : Fin k, c i * B.cofactor i) = x.valMinAbs + α * (B.Q : ℤ) ∧
      2 * |α| ≤ (k : ℤ) ∧ |α| ≤ (k / 2 : ℕ) := by
  intro c
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : NeZero B.Q := ⟨B.Q_ne_zero⟩
    have hQ1 : B.Q = 1 := by simp [RNSBasis.Q]
    have hQZ : (B.Q : ℤ) = 1 := by exact_mod_cast hQ1
    have hx1 := (ZMod.valMinAbs_mem_Ioc x).1
    have hx2 := (ZMod.valMinAbs_mem_Ioc x).2
    rw [hQZ] at hx1 hx2
    have hx0 : x.valMinAbs = 0 := by omega
    exact ⟨0, by simp [hx0], by simp, by simp⟩
  · have hres : rnsRingEquiv B x = fun j => (x.valMinAbs : ZMod (B.q j)) := by
      funext j
      rw [← rnsRingEquiv_intCast B x.valMinAbs j, ZMod.coe_valMinAbs]
    have hc : ∀ i, c i * B.cofactor i ≡ x.valMinAbs [ZMOD B.qInt i] := fun i => by
      simpa only [c, hres] using rnsCoeffCentered_modEq B x.valMinAbs i
    obtain ⟨α, hα⟩ := rns_crt_sum_eq_add_mul B c x.valMinAbs hc
    have : NeZero B.Q := ⟨B.Q_ne_zero⟩
    have hQ : (0 : ℤ) < (B.Q : ℤ) := by exact_mod_cast B.Q_pos
    have hx_ioc := ZMod.valMinAbs_mem_Ioc x
    have hterm : ∀ i : Fin k,
        -(B.Q : ℤ) < 2 * (c i * B.cofactor i) ∧ 2 * (c i * B.cofactor i) ≤ (B.Q : ℤ) := by
      intro i
      have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
      have hci := ZMod.valMinAbs_mem_Ioc (rnsRingEquiv B x i * B.invZMod i)
      change -(B.qInt i) < c i * 2 ∧ c i * 2 ≤ B.qInt i at hci
      have hcof : 0 < B.cofactor i := B.cofactor_pos i
      rw [← B.qInt_mul_cofactor i]
      constructor <;> nlinarith
    have hsum_lo : -(k : ℤ) * (B.Q : ℤ) < 2 * ∑ i : Fin k, c i * B.cofactor i := by
      rw [mul_sum]
      calc -(k : ℤ) * (B.Q : ℤ) = ∑ _i : Fin k, -(B.Q : ℤ) := by simp
        _ < ∑ i : Fin k, 2 * (c i * B.cofactor i) :=
          sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, mem_univ _⟩ fun i _ => (hterm i).1
    have hsum_hi : 2 * ∑ i : Fin k, c i * B.cofactor i ≤ (k : ℤ) * (B.Q : ℤ) := by
      rw [mul_sum]
      calc ∑ i : Fin k, 2 * (c i * B.cofactor i) ≤ ∑ _i : Fin k, (B.Q : ℤ) :=
            sum_le_sum fun i _ => (hterm i).2
        _ = (k : ℤ) * (B.Q : ℤ) := by simp
    have hsub : 2 * α * (B.Q : ℤ) =
        2 * (∑ i : Fin k, c i * B.cofactor i) - 2 * x.valMinAbs := by linarith
    have hlo : -((k : ℤ) + 1) * (B.Q : ℤ) < 2 * α * (B.Q : ℤ) := by
      rw [hsub]; linarith [hx_ioc.2]
    have hhi : 2 * α * (B.Q : ℤ) < ((k : ℤ) + 1) * (B.Q : ℤ) := by
      rw [hsub]; linarith [hx_ioc.1]
    have h2α_lo : -((k : ℤ) + 1) < 2 * α := by nlinarith
    have h2α_hi : 2 * α < (k : ℤ) + 1 := by nlinarith
    exact ⟨α, hα, by rcases abs_cases α with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega,
      by rcases abs_cases α with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- **BEHZ '16 / Shenoy–Kumaresan Exact Base Conversion (Unsigned)**: given RNS residues `r` in
basis `B` and redundant residue `r_sk` mod `m_sk`, recovers the exact overflow `α ∈ [0, k - 1]`
mod `m_sk` and outputs `(x : ZMod p)` for any target modulus `p`. -/
@[expose] def behzExactBconvSK {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (r : ∀ i : Fin k, ZMod (B.q i)) (r_sk : ZMod m_sk) (p : ℕ) : ZMod p :=
  let α_sk : ZMod m_sk := (fastBconv B r m_sk - r_sk) * (B.Q : ZMod m_sk)⁻¹
  fastBconv B r p - (α_sk.val : ZMod p) * (B.Q : ZMod p)

/-- **Exactness of unsigned Shenoy–Kumaresan base conversion** (BEHZ '16): when `k ≤ m_sk`,
`Nat.Coprime B.Q m_sk`, and `0 ≤ x < B.Q`, `behzExactBconvSK` computes `(x : ZMod p)` with
**zero approximation error** for every target modulus `p : ℕ`. -/
theorem behz_exactBconvSK_eq {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (hcop : Nat.Coprime B.Q m_sk) (hms : k ≤ m_sk)
    {x : ℤ} (hx0 : 0 ≤ x) (hxQ : x < (B.Q : ℤ)) (p : ℕ) :
    behzExactBconvSK B m_sk (fun i => (x : ZMod (B.q i))) (x : ZMod m_sk) p = (x : ZMod p) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hQ1 : B.Q = 1 := by simp [RNSBasis.Q]
    have hx_zero : x = 0 := by omega
    subst hx_zero
    simp [behzExactBconvSK, fastBconv]
  obtain ⟨α, hα, hα0, hαhi⟩ := fastBconv_overflow_unsigned B hk x
  rw [Int.emod_eq_of_lt hx0 hxQ] at hα
  have hfast : ∀ m : ℕ, fastBconv B (fun i => (x : ZMod (B.q i))) m =
      ((x + α * (B.Q : ℤ) : ℤ) : ZMod m) := fun m => by
    rw [← hα, fastBconv, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [rnsCoeffUnsignedOfRes_intCast, Int.cast_mul, RNSBasis.cofactor_eq_natCast,
      Int.cast_natCast]
  have hα_zmod : (fastBconv B (fun i => (x : ZMod (B.q i))) m_sk - (x : ZMod m_sk)) *
      (B.Q : ZMod m_sk)⁻¹ = (α : ZMod m_sk) := by
    rw [hfast m_sk, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_cancel_left, mul_assoc,
      ZMod.coe_mul_inv_eq_one B.Q hcop, mul_one]
  have hα_val : (((fastBconv B (fun i => (x : ZMod (B.q i))) m_sk - (x : ZMod m_sk)) *
      (B.Q : ZMod m_sk)⁻¹).val : ℤ) = α := by
    rw [hα_zmod]
    have hnat : α = (α.toNat : ℤ) := (Int.toNat_of_nonneg hα0).symm
    have hlt : α.toNat < m_sk := by omega
    rw [hnat, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
  unfold behzExactBconvSK
  dsimp only
  rw [hfast p, show (((fastBconv B (fun i => (x : ZMod (B.q i))) m_sk - (x : ZMod m_sk)) *
      (B.Q : ZMod m_sk)⁻¹).val : ZMod p) = (α : ZMod p) by
    rw [← hα_val, Int.cast_natCast]]
  push_cast; ring

/-- **BEHZ '16 / Shenoy–Kumaresan Exact Base Conversion (Centered)**: uses centered CRT
coefficients `c_i^± ∈ (-q_i/2, q_i/2]` and centered overflow recovery `α ∈ (-m_sk/2, m_sk/2]`
to convert signed integers `2 * |x| < Q` exactly to any target modulus `p`. -/
@[expose] def behzExactBconvSKCentered {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (r : ∀ i : Fin k, ZMod (B.q i)) (r_sk : ZMod m_sk) (p : ℕ) : ZMod p :=
  let α_hat : ℤ := ((fastBconvCentered B r m_sk - r_sk) * (B.Q : ZMod m_sk)⁻¹).valMinAbs
  fastBconvCentered B r p - (α_hat : ZMod p) * (B.Q : ZMod p)

/-- **Exactness of centered Shenoy–Kumaresan base conversion**: when `Nat.Coprime B.Q m_sk`,
`2 * (k / 2) < m_sk`, and `2 * |x| < B.Q`, `behzExactBconvSKCentered` computes `(x : ZMod p)` with
**zero approximation error** for every target modulus `p : ℕ`. -/
theorem behz_exactBconvSK_centered_eq {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (hcop : Nat.Coprime B.Q m_sk) (hms : 2 * (k / 2) < m_sk)
    {x : ℤ} (hx : 2 * |x| < (B.Q : ℤ)) (p : ℕ) :
    behzExactBconvSKCentered B m_sk (fun i => (x : ZMod (B.q i))) (x : ZMod m_sk) p =
      (x : ZMod p) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero m_sk := ⟨by omega⟩
  have hx_vma : (x : ZMod B.Q).valMinAbs = x := (ZMod.valMinAbs_spec (x : ZMod B.Q) x).mpr
    ⟨rfl, by rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> constructor <;> linarith⟩
  obtain ⟨α, hα, -, hα_div⟩ := fastBconv_overflow_centered B (x : ZMod B.Q)
  have hres : rnsRingEquiv B (x : ZMod B.Q) = fun i => (x : ZMod (B.q i)) := by
    funext i; exact rnsRingEquiv_intCast B x i
  rw [hres, hx_vma] at hα
  have hfast : ∀ m : ℕ, fastBconvCentered B (fun i => (x : ZMod (B.q i))) m =
      ((x + α * (B.Q : ℤ) : ℤ) : ZMod m) := fun m => by
    rw [← hα, fastBconvCentered, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, RNSBasis.cofactor_eq_natCast, Int.cast_natCast]
  have hα_zmod : (fastBconvCentered B (fun i => (x : ZMod (B.q i))) m_sk - (x : ZMod m_sk)) *
      (B.Q : ZMod m_sk)⁻¹ = (α : ZMod m_sk) := by
    rw [hfast m_sk, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_cancel_left, mul_assoc,
      ZMod.coe_mul_inv_eq_one B.Q hcop, mul_one]
  have hα_vma : (α : ZMod m_sk).valMinAbs = α := (ZMod.valMinAbs_spec (α : ZMod m_sk) α).mpr
    ⟨rfl, by rcases abs_cases α with ⟨h1, _⟩ | ⟨h1, _⟩ <;> constructor <;> omega⟩
  unfold behzExactBconvSKCentered
  dsimp only
  rw [hα_zmod, hα_vma, hfast p]
  push_cast; ring

/-- Coefficientwise lift of unsigned Shenoy–Kumaresan exact base conversion to `Negacyclic`. -/
@[expose] def behzExactBconvSKPoly {k d : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (r_sk : Negacyclic (ZMod m_sk) d) (p : ℕ) : Negacyclic (ZMod p) d :=
  Negacyclic.ofCoeffs fun j =>
    behzExactBconvSK B m_sk (fun i => (r i).coeffs j) (r_sk.coeffs j) p

/-- Polynomial exactness of `behzExactBconvSKPoly` for `0 ≤ f_j < B.Q`. -/
theorem behz_exactBconvSKPoly_eq {k d : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (hcop : Nat.Coprime B.Q m_sk) (hms : k ≤ m_sk)
    (f : Negacyclic ℤ d) (hf0 : ∀ j, 0 ≤ f.coeffs j) (hfQ : ∀ j, f.coeffs j < (B.Q : ℤ))
    (p : ℕ) :
    behzExactBconvSKPoly B m_sk (fun i => castPoly (q := B.q i) f) (castPoly (q := m_sk) f) p =
      castPoly (q := p) f := by
  ext j
  exact behz_exactBconvSK_eq B m_sk hcop hms (hf0 j) (hfQ j) p

/-! ## Section 3: HPS '19 Exact & Dyadic BFV Scale-and-Round -/

/-- **HPS '19 Exact Simple Scaling**: multiplying `crt_circle_identity` by `t` shows
`round (∑ i, (t * c_i) / q_i)` matches `round ((t * x) / B.Q)` modulo `t`. -/
theorem hps_simpleScaling_exact {k : ℕ} (B : RNSBasis k) (t : ℕ) (x : ℤ) (c : Fin k → ℤ)
    (hc : ∀ i, c i * B.cofactor i ≡ x [ZMOD B.qInt i]) :
    round (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) ≡
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ)) [ZMOD (t : ℤ)] := by
  obtain ⟨z, hz⟩ := crt_circle_identity B.qInt c x B.qInt_pos B.hcop_int hc
  rw [B.prod_qInt_eq_Q] at hz
  have hsum : (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) =
      (((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) + (((t : ℤ) * z : ℤ) : ℚ) := by
    have hmul : (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) =
        (t : ℚ) * (∑ i : Fin k, (c i : ℚ) / (B.qInt i : ℚ)) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; ring
    rw [hmul, show ∑ i, (c i : ℚ) / (B.qInt i : ℚ) = (x : ℚ) / ((B.Q : ℤ) : ℚ) + (z : ℚ) by
      linarith]
    push_cast; ring
  rw [hsum, round_add_intCast]
  exact (Int.modEq_iff_dvd).mpr ⟨-z, by ring⟩

/-- HPS '19 `prec`-bit dyadic RNS simple scaling via `Cslib.crtCircleApprox`. -/
@[expose] def hpsSimpleScalingDyadic {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (c : Fin k → ℤ) : ℤ :=
  round ((t : ℚ) * crtCircleApprox B.qInt prec c)

/-- **HPS '19 Dyadic Simple Scaling** (via `Cslib.crt_dyadicCircleApprox_close`): with `prec`-bit
dyadic precision `k * t / 2 ^ prec < ε`, `hpsSimpleScalingDyadic` matches
`round ((t * x) / B.Q)` modulo `t` whenever the BFV scaled phase stays `ε` away from half-integers:
`|(t * x / Q) - round (t * x / Q)| < 1 / 2 - ε`. -/
theorem hps_simpleScaling_dyadic {k : ℕ} (B : RNSBasis k) (t prec : ℕ)
    {ε : ℚ} (x : ℤ) (c : Fin k → ℤ)
    (hc : ∀ i, c i * B.cofactor i ≡ x [ZMOD B.qInt i])
    (hprec : (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec < ε)
    (hnoise : |(((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) -
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ))| < 1 / 2 - ε) :
    hpsSimpleScalingDyadic B t prec c ≡
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ)) [ZMOD (t : ℤ)] := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [hpsSimpleScalingDyadic]
  have htQ : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have hεt : (Fintype.card (Fin k) : ℚ) / (2 : ℚ) ^ prec < ε / (t : ℚ) := by
    rw [Fintype.card_fin, lt_div_iff₀ htQ]
    simpa [mul_div_right_comm] using hprec
  obtain ⟨z, hz⟩ := crt_dyadicCircleApprox_close B.qInt c x prec B.qInt_pos B.hcop_int hc hεt
  rw [B.prod_qInt_eq_Q] at hz
  have hclose : |(t : ℚ) * crtCircleApprox B.qInt prec c -
      ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) + (((t : ℤ) * z : ℤ) : ℚ))| < ε := by
    have hmul : (t : ℚ) * |dyadicCircleApprox prec (fun i => (c i : ℚ) / B.qInt i) -
        (x : ℚ) / (B.Q : ℤ) - z| < (t : ℚ) * (ε / (t : ℚ)) :=
      mul_lt_mul_of_pos_left hz htQ
    rw [← abs_of_pos htQ, ← abs_mul, abs_of_pos htQ, mul_div_cancel₀ _ htQ.ne'] at hmul
    convert hmul using 2
    rw [crtCircleApprox]; push_cast; ring
  set r : ℤ := round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ))
  have hdist : |(t : ℚ) * crtCircleApprox B.qInt prec c - ((r + (t : ℤ) * z : ℤ) : ℚ)| < 1 / 2 := by
    have hsplit : (t : ℚ) * crtCircleApprox B.qInt prec c - ((r + (t : ℤ) * z : ℤ) : ℚ) =
        ((t : ℚ) * crtCircleApprox B.qInt prec c -
          ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) + (((t : ℤ) * z : ℤ) : ℚ))) +
        ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) - (r : ℚ)) := by push_cast; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hround : hpsSimpleScalingDyadic B t prec c = r + (t : ℤ) * z := by
    unfold hpsSimpleScalingDyadic
    rw [round_eq_iff, Set.mem_Ico]
    rw [abs_lt] at hdist
    constructor <;> linarith
  rw [hround]
  exact (Int.modEq_iff_dvd).mpr ⟨-z, by ring⟩

/-- Exact HPS '19 RNS BFV decryption from the RNS representation of `ct.phase s`. -/
@[expose] def hpsRNSBFVDecryptExact {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (phase_rns : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) : Negacyclic (ZMod t) d :=
  Negacyclic.ofCoeffs fun j =>
    let c : Fin k → ℤ := rnsCoeffUnsignedOfRes B fun i => (phase_rns i).coeffs j
    (round (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) : ZMod t)

private theorem rnsPhase_coeff_crt_modEq {k d : ℕ} (B : RNSBasis k)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q) (j : Fin d) (i : Fin k) :
    rnsCoeffUnsignedOfRes B (fun l => (rnsPolyEquiv B d (ct.phase s) l).coeffs j) i *
        B.cofactor i ≡ ((ct.phase s).coeffs j).valMinAbs [ZMOD B.qInt i] := by
  set x : ℤ := ((ct.phase s).coeffs j).valMinAbs
  have hres : (fun l => (rnsPolyEquiv B d (ct.phase s) l).coeffs j) =
      (fun l => (x : ZMod (B.q l))) := by
    funext l
    rw [rnsPolyEquiv_coeffs, ← rnsRingEquiv_intCast B x l, ZMod.coe_valMinAbs]
  rw [hres, rnsCoeffUnsignedOfRes_intCast]
  exact rnsCoeffUnsigned_modEq B x i

private theorem modulusSwitch_eq_round_valMinAbs {Q : ℕ} (t : ℕ) (a : ZMod Q) :
    ZMod.modulusSwitch t a = (round ((((t : ℤ) * a.valMinAbs : ℤ) : ℚ) / (Q : ℕ)) : ZMod t) := by
  unfold ZMod.modulusSwitch
  congr 2; push_cast; ring

/-- **Exact bridge to `BFV.decrypt`**: HPS '19 exact RNS simple scaling on the RNS phase
`rnsPolyEquiv B d (ct.phase s)` equals `BFV.decrypt t s ct` identically on every ciphertext. -/
theorem hpsRNSBFVDecryptExact_eq_decrypt {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q) :
    hpsRNSBFVDecryptExact B t (rnsPolyEquiv B d (ct.phase s)) = BFV.decrypt t s ct := by
  ext j
  simp only [hpsRNSBFVDecryptExact, Negacyclic.coeffs_ofCoeffs, BFV.decrypt,
    modulusSwitch_eq_round_valMinAbs]
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mpr
    (hps_simpleScaling_exact B t _ _ (rnsPhase_coeff_crt_modEq B s ct j))

/-- Dyadic `prec`-bit HPS '19 RNS BFV decryption from the RNS phase representation. -/
@[expose] def hpsRNSBFVDecryptDyadic {k d : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (phase_rns : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) : Negacyclic (ZMod t) d :=
  Negacyclic.ofCoeffs fun j =>
    let c : Fin k → ℤ := rnsCoeffUnsignedOfRes B fun i => (phase_rns i).coeffs j
    (hpsSimpleScalingDyadic B t prec c : ZMod t)

private theorem bfv_phase_round_margin {q t : ℕ} (hq : 0 < q)
    {ε : ℚ} (x m_j v_j : ℤ)
    (hdvd : (q : ℤ) ∣ x - ((BFV.delta q t : ℤ) * m_j + v_j))
    (hm : |m_j| ≤ (t - 1 : ℕ))
    (hnoise : 2 * ((t : ℚ) * |(v_j : ℚ)| + ((q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * (q : ℚ)) :
    |(((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ) -
      round ((((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ))| < 1 / 2 - ε := by
  have hqQ : (0 : ℚ) < (q : ℕ) := by exact_mod_cast hq
  have hqt : (t : ℤ) * (BFV.delta q t : ℤ) + ((q % t : ℕ) : ℤ) = (q : ℤ) := by
    exact_mod_cast Nat.div_add_mod q t
  obtain ⟨K, hK⟩ := hdvd
  have hscaled : (t : ℤ) * x = (q : ℤ) * (m_j + (t : ℤ) * K) +
      ((t : ℤ) * v_j - ((q % t : ℕ) : ℤ) * m_j) := by
    linear_combination m_j * hqt + (t : ℤ) * hK
  set e : ℤ := (t : ℤ) * v_j - ((q % t : ℕ) : ℤ) * m_j
  have he_bd : |(e : ℚ)| < (1 / 2 - ε) * (q : ℕ) := by
    have htri := abs_sub ((t : ℚ) * (v_j : ℚ)) (((q % t : ℕ) : ℚ) * (m_j : ℚ))
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) t),
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (q % t))] at htri
    have hmQ : |(m_j : ℚ)| ≤ ((t - 1 : ℕ) : ℚ) := by exact_mod_cast hm
    have hrm := mul_le_mul_of_nonneg_left hmQ (Nat.cast_nonneg (α := ℚ) (q % t))
    have heQ : (e : ℚ) = (t : ℚ) * (v_j : ℚ) - ((q % t : ℕ) : ℚ) * (m_j : ℚ) := by
      simp only [e, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [heQ]; linarith
  have hdiv : (((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ) - ((m_j + (t : ℤ) * K : ℤ) : ℚ) =
      (e : ℚ) / (q : ℕ) := by
    have hsQ : (((t : ℤ) * x : ℤ) : ℚ) =
        ((q : ℕ) : ℚ) * ((m_j + (t : ℤ) * K : ℤ) : ℚ) + (e : ℚ) := by exact_mod_cast hscaled
    rw [hsQ]; field_simp; ring
  calc |(((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ) - round ((((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ))|
      ≤ |(((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ) - ((m_j + (t : ℤ) * K : ℤ) : ℚ)| := round_le _ _
    _ = |(e : ℚ)| / (q : ℕ) := by rw [hdiv, abs_div, abs_of_pos hqQ]
    _ < 1 / 2 - ε := (div_lt_iff₀ hqQ).mpr he_bd

/-- **Dyadic bridge to `BFV.decrypt` and `BFV.decrypt_correct`**: with `prec`-bit precision
`k * t / 2 ^ prec < ε` and `ε`-margin BFV noise
`2 * (t * |v_j| + (B.Q % t) * (t - 1)) < (1 - 2 * ε) * B.Q`, dyadic RNS decryption recovers
`m` exactly. -/
theorem hpsRNSBFVDecryptDyadic_correct {k d : ℕ} (B : RNSBasis k) (t prec : ℕ) [NeZero t]
    {ε : ℚ} (hprec : (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec < ε)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m + v))
    (hnoise : ∀ j : Fin d,
      2 * ((t : ℚ) * |(v.coeffs j : ℚ)| + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
        (1 - 2 * ε) * (B.Q : ℚ)) :
    hpsRNSBFVDecryptDyadic B t prec (rnsPolyEquiv B d (ct.phase s)) = m := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have hε0 : 0 ≤ ε := le_of_lt (lt_of_le_of_lt (by positivity) hprec)
  have hdec : BFV.decrypt t s ct = m := by
    refine BFV.decrypt_correct s ct m v hphase fun j => ?_
    have hj : (2 : ℚ) * ((t : ℚ) * |(v.coeffs j : ℚ)| +
        ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) < (B.Q : ℚ) := by
      have := hnoise j; nlinarith
    have hlt : ((2 * ((t : ℤ) * |v.coeffs j| + ((B.Q % t * (t - 1) : ℕ) : ℤ)) : ℤ) : ℚ) <
        ((B.Q : ℤ) : ℚ) := by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_abs, Int.cast_natCast,
        Nat.cast_mul]
      exact hj
    exact Int.cast_lt.mp hlt
  rw [← hdec]
  ext j
  simp only [hpsRNSBFVDecryptDyadic, Negacyclic.coeffs_ofCoeffs, BFV.decrypt,
    modulusSwitch_eq_round_valMinAbs]
  set x : ℤ := ((ct.phase s).coeffs j).valMinAbs
  have hdvd : (B.Q : ℤ) ∣
      x - ((BFV.delta B.Q t : ℤ) * (BFV.plainLift m).coeffs j + v.coeffs j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs]
    have hj := congrArg (fun p : Negacyclic (ZMod B.Q) d => p.coeffs j) hphase
    simpa only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, sub_eq_zero] using hj
  have hmargin := bfv_phase_round_margin B.Q_pos x ((BFV.plainLift m).coeffs j) (v.coeffs j)
    hdvd (BFV.abs_plainLift_le m j) (hnoise j)
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mpr
    (hps_simpleScaling_dyadic B t prec x _ (rnsPhase_coeff_crt_modEq B s ct j) hprec hmargin)

/-- Dyadic rounded quotient correction `w` in HPS '19 complex scaling `Q → P`. -/
@[expose] def hpsComplexScalingW {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (c : Fin k → ℤ) : ℤ :=
  round ((t : ℚ) *
    ((dyadicSumNumerator prec fun i => (c i : ℚ) / (B.qInt i : ℚ) : ℚ) / (2 : ℚ) ^ prec))

/-- Exact integer output of HPS '19 complex scaling `⌊(t / Q) · y⌉` at `prec`-bit dyadic
precision: `(t * y - (∑ i, (t * c_i) * Q_i - w * Q)) / Q`. -/
@[expose] def hpsComplexScalingInt {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (y : ℤ) : ℤ :=
  let c := rnsCoeffUnsigned B y
  let w := hpsComplexScalingW B t prec c
  ((t : ℤ) * y - ((∑ i : Fin k, ((t : ℤ) * c i) * B.cofactor i) - w * (B.Q : ℤ))) / (B.Q : ℤ)

/-- Pure RNS HPS '19 complex scaling `Q → P`: computes
`hpsComplexScalingInt B t prec y mod P` using only the RNS residues `r_Q` in basis `B`,
the residue `y_P` mod `P`, and `prec`-bit dyadic rounding. -/
@[expose] def hpsComplexScalingMod {k : ℕ} (B : RNSBasis k) (t prec P : ℕ)
    (r_Q : ∀ i : Fin k, ZMod (B.q i)) (y_P : ZMod P) : ZMod P :=
  let c := rnsCoeffUnsignedOfRes B r_Q
  let w := hpsComplexScalingW B t prec c
  (w : ZMod P) + (t : ZMod P) *
    (y_P * (B.Q : ZMod P)⁻¹ - ∑ i : Fin k, (c i : ZMod P) * (B.q i : ZMod P)⁻¹)

private theorem hpsComplexScaling_exact_div {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (y : ℤ) :
    ∃ α : ℤ,
      (∑ i : Fin k, rnsCoeffUnsigned B y i * B.cofactor i) = y + α * (B.Q : ℤ) ∧
      hpsComplexScalingInt B t prec y =
        hpsComplexScalingW B t prec (rnsCoeffUnsigned B y) - (t : ℤ) * α := by
  obtain ⟨α, hα⟩ := rns_crt_sum_eq_add_mul B (rnsCoeffUnsigned B y) y (rnsCoeffUnsigned_modEq B y)
  refine ⟨α, hα, ?_⟩
  have hQ0 : (B.Q : ℤ) ≠ 0 := by exact_mod_cast B.Q_ne_zero
  unfold hpsComplexScalingInt
  dsimp only
  have hsum : (∑ i : Fin k, (t : ℤ) * rnsCoeffUnsigned B y i * B.cofactor i) =
      (t : ℤ) * (y + α * (B.Q : ℤ)) := by
    rw [← hα, mul_sum]; refine sum_congr rfl fun i _ => by ring
  rw [hsum, show (t : ℤ) * y - ((t : ℤ) * (y + α * (B.Q : ℤ)) -
      hpsComplexScalingW B t prec (rnsCoeffUnsigned B y) * (B.Q : ℤ)) =
      (hpsComplexScalingW B t prec (rnsCoeffUnsigned B y) - (t : ℤ) * α) * (B.Q : ℤ) by ring,
    Int.mul_ediv_cancel _ hQ0]

/-- **Exact RNS consistency of HPS '19 complex scaling `Q → P`**: for any target modulus `P`
coprime to `B.Q`, the pure RNS routine `hpsComplexScalingMod` equals
`(hpsComplexScalingInt B t prec y : ZMod P)`. -/
theorem hps_complexScaling_mod_eq {k : ℕ} (B : RNSBasis k) (t prec P : ℕ)
    (hcop : Nat.Coprime B.Q P) (y : ℤ) :
    hpsComplexScalingMod B t prec P (fun i => (y : ZMod (B.q i))) (y : ZMod P) =
      (hpsComplexScalingInt B t prec y : ZMod P) := by
  obtain ⟨α, hα, hquot⟩ := hpsComplexScaling_exact_div B t prec y
  have hq_inv : ∀ i : Fin k,
      (B.cofactorNat i : ZMod P) * (B.Q : ZMod P)⁻¹ = (B.q i : ZMod P)⁻¹ := fun i => by
    have hcop_i : Nat.Coprime (B.q i) P := hcop.coprime_dvd_left (B.q_dvd_Q i)
    have h1 := ZMod.coe_mul_inv_eq_one (B.q i) hcop_i
    have h2 := ZMod.coe_mul_inv_eq_one B.Q hcop
    have hmul : (B.q i : ZMod P) * (B.cofactorNat i : ZMod P) = (B.Q : ZMod P) := by
      rw [← Nat.cast_mul, B.q_mul_cofactorNat i]
    calc (B.cofactorNat i : ZMod P) * (B.Q : ZMod P)⁻¹
        = (B.q i : ZMod P)⁻¹ * ((B.q i : ZMod P) * (B.cofactorNat i : ZMod P)) *
            (B.Q : ZMod P)⁻¹ := by rw [← mul_assoc, mul_comm (B.q i : ZMod P)⁻¹, h1, one_mul]
      _ = (B.q i : ZMod P)⁻¹ * ((B.Q : ZMod P) * (B.Q : ZMod P)⁻¹) := by rw [hmul, mul_assoc]
      _ = (B.q i : ZMod P)⁻¹ := by rw [h2, mul_one]
  have hres : rnsCoeffUnsignedOfRes B (fun i => (y : ZMod (B.q i))) = rnsCoeffUnsigned B y := by
    funext i; exact rnsCoeffUnsignedOfRes_intCast B y i
  have hsumP : (∑ i : Fin k, (rnsCoeffUnsigned B y i : ZMod P) * (B.q i : ZMod P)⁻¹) =
      (y : ZMod P) * (B.Q : ZMod P)⁻¹ + (α : ZMod P) := by
    have hcast : (∑ i : Fin k, (rnsCoeffUnsigned B y i : ZMod P) * (B.cofactorNat i : ZMod P)) =
        (y : ZMod P) + (α : ZMod P) * (B.Q : ZMod P) := by
      have h := congrArg (Int.cast : ℤ → ZMod P) hα
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_add, RNSBasis.cofactor_eq_natCast,
        Int.cast_natCast] using h
    calc (∑ i : Fin k, (rnsCoeffUnsigned B y i : ZMod P) * (B.q i : ZMod P)⁻¹)
        = (∑ i : Fin k, (rnsCoeffUnsigned B y i : ZMod P) * (B.cofactorNat i : ZMod P)) *
            (B.Q : ZMod P)⁻¹ := by
          rw [sum_mul]; refine sum_congr rfl fun i _ => by rw [mul_assoc, hq_inv i]
      _ = ((y : ZMod P) + (α : ZMod P) * (B.Q : ZMod P)) * (B.Q : ZMod P)⁻¹ := by rw [hcast]
      _ = (y : ZMod P) * (B.Q : ZMod P)⁻¹ + (α : ZMod P) := by
          rw [add_mul, mul_assoc, ZMod.coe_mul_inv_eq_one B.Q hcop, mul_one]
  unfold hpsComplexScalingMod
  dsimp only
  rw [hres, hsumP, hquot, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

/-- **HPS '19 Complex Scaling Error Bound**: RNS BFV multiplication scaling `Q → P` at `prec`-bit
dyadic precision approximates `(t / Q) · y` within `|err| ≤ 1/2 + k * t / 2 ^ prec` for arbitrary
integers `y : ℤ`. -/
theorem hps_complexScaling_error {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (y : ℤ) :
    |(hpsComplexScalingInt B t prec y : ℚ) - (((t : ℤ) * y : ℤ) : ℚ) / (B.Q : ℕ)| ≤
      1 / 2 + (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec := by
  obtain ⟨α, hα, hquot⟩ := hpsComplexScaling_exact_div B t prec y
  set c := rnsCoeffUnsigned B y
  set f : Fin k → ℚ := fun i => (c i : ℚ) / (B.qInt i : ℚ)
  set s_approx : ℚ := (t : ℚ) * ((dyadicSumNumerator prec f : ℚ) / (2 : ℚ) ^ prec)
  have hsum_eq : (∑ i : Fin k, f i) = (y : ℚ) / (B.Q : ℕ) + (α : ℚ) := by
    have hQ0 : ((B.Q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast B.Q_ne_zero
    have h1 : ((B.Q : ℕ) : ℚ) * (∑ i : Fin k, f i) =
        ∑ i : Fin k, (c i : ℚ) * (B.cofactor i : ℚ) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hqi : (B.qInt i : ℚ) ≠ 0 := by exact_mod_cast (B.qInt_pos i).ne'
      have hQi : ((B.Q : ℕ) : ℚ) = (B.qInt i : ℚ) * (B.cofactor i : ℚ) := by
        exact_mod_cast (B.qInt_mul_cofactor i).symm
      dsimp only [f]; rw [hQi]; field_simp
    have h2 : (∑ i : Fin k, (c i : ℚ) * (B.cofactor i : ℚ)) =
        (y : ℚ) + (α : ℚ) * ((B.Q : ℕ) : ℚ) := by exact_mod_cast hα
    rw [h2] at h1
    apply mul_left_cancel₀ hQ0
    rw [h1]; field_simp
  have herr_id : (hpsComplexScalingInt B t prec y : ℚ) - (((t : ℤ) * y : ℤ) : ℚ) / (B.Q : ℕ) =
      ((round s_approx : ℚ) - s_approx) + (s_approx - (t : ℚ) * (∑ i : Fin k, f i)) := by
    rw [hquot, hpsComplexScalingW, hsum_eq]
    push_cast; ring
  have hdyad := dyadicSumNumerator_error prec f
  have hd_bd : |s_approx - (t : ℚ) * (∑ i : Fin k, f i)| ≤
      (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec := by
    have hsub : s_approx - (t : ℚ) * (∑ i : Fin k, f i) =
        -((t : ℚ) * ((∑ i : Fin k, f i) - (dyadicSumNumerator prec f : ℚ) / (2 : ℚ) ^ prec)) := by
      dsimp only [s_approx]; ring
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg t), abs_of_nonneg hdyad.1]
    have hmul := mul_le_mul_of_nonneg_left hdyad.2 (Nat.cast_nonneg (α := ℚ) t)
    calc (t : ℚ) * ((∑ i : Fin k, f i) - (dyadicSumNumerator prec f : ℚ) / (2 : ℚ) ^ prec)
        ≤ (t : ℚ) * ((Fintype.card (Fin k) : ℚ) / (2 : ℚ) ^ prec) := hmul
      _ = (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec := by rw [Fintype.card_fin]; ring
  have hr_bd : |(round s_approx : ℚ) - s_approx| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round s_approx
  rw [herr_id]
  exact (abs_add_le _ _).trans (add_le_add hr_bd hd_bd)

/-- Coefficientwise lift of HPS '19 complex scaling `Q → P` to integer negacyclic polynomials. -/
@[expose] def hpsComplexScalingPolyInt {k d : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (y : Negacyclic ℤ d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun j => hpsComplexScalingInt B t prec (y.coeffs j)

/-- Coefficientwise pure-RNS lift of HPS '19 complex scaling from basis `B` to target basis `B'`. -/
@[expose] def hpsComplexScalingPolyRNS {k k' d : ℕ} (B : RNSBasis k) (B' : RNSBasis k')
    (t prec : ℕ) (r_Q : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (r_P : ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d) :
    ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d :=
  fun l => Negacyclic.ofCoeffs fun j =>
    hpsComplexScalingMod B t prec (B'.q l) (fun i => (r_Q i).coeffs j) ((r_P l).coeffs j)

/-- Polynomial RNS-to-RNS complex scaling matches `hpsComplexScalingPolyInt` in every limb of `B'`
and satisfies the coefficientwise error bound `≤ 1 / 2 + k * t / 2 ^ prec`. -/
theorem hps_complexScalingPoly_rns_eq_and_error {k k' d : ℕ} (B : RNSBasis k) (B' : RNSBasis k')
    (t prec : ℕ) (hcop : Nat.Coprime B.Q B'.Q) (y : Negacyclic ℤ d) :
    (hpsComplexScalingPolyRNS B B' t prec
        (fun i => castPoly (q := B.q i) y) (fun l => castPoly (q := B'.q l) y) =
      rnsPolyEquiv B' d (castPoly (q := B'.Q) (hpsComplexScalingPolyInt B t prec y))) ∧
    ∀ j : Fin d,
      |((hpsComplexScalingPolyInt B t prec y).coeffs j : ℚ) -
          (((t : ℤ) * y.coeffs j : ℤ) : ℚ) / (B.Q : ℕ)| ≤
        1 / 2 + (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec := by
  refine ⟨?_, fun j => hps_complexScaling_error B t prec (y.coeffs j)⟩
  funext l; ext j
  simp only [hpsComplexScalingPolyRNS, Negacyclic.coeffs_ofCoeffs, rnsPolyEquiv_coeffs,
    castPoly, coeffs_mapPoly, Int.coe_castRingHom, hpsComplexScalingPolyInt, rnsRingEquiv_intCast]
  exact hps_complexScaling_mod_eq B t prec (B'.q l) (hcop.coprime_dvd_right (B'.q_dvd_Q l))
    (y.coeffs j)

/-! ## Section 4: BGV RNS `ModDown` (Prime-Dropping Modulus Switch) -/

/-- BGV RNS `ModDown` centered correction `δ = (-c_last * t⁻¹ : ZMod q_last).valMinAbs`. -/
@[expose] def bgvRNSModDownDelta (t q_last : ℕ) (c_last : ZMod q_last) : ℤ :=
  (-c_last * (t : ZMod q_last)⁻¹).valMinAbs

/-- Pure RNS BGV `ModDown` dropping `q_last` from `Q = B'.Q * q_last`:
`c'_i = (c_i + t * δ) * q_last⁻¹ mod q_i`. -/
@[expose] def bgvRNSModDown {k : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (r : ∀ i : Fin k, ZMod (B'.q i)) (c_last : ZMod q_last) : ∀ i : Fin k, ZMod (B'.q i) :=
  let δ : ℤ := bgvRNSModDownDelta t q_last c_last
  fun i => (r i + (t : ZMod (B'.q i)) * (δ : ZMod (B'.q i))) * (q_last : ZMod (B'.q i))⁻¹

/-- Exact integer quotient `c' = (c + t * δ) / q_last` of BGV RNS `ModDown`. -/
@[expose] def bgvRNSModDownInt (t q_last : ℕ) (c : ℤ) : ℤ :=
  (c + (t : ℤ) * bgvRNSModDownDelta t q_last (c : ZMod q_last)) / (q_last : ℤ)

/-- **Exact divisibility of BGV RNS `ModDown`**: when `Nat.Coprime t q_last`, `q_last` divides
`c + t * δ`, so `q_last * c' = c + t * δ`. -/
theorem bgvRNSModDown_dvd (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (q_last : ℤ) ∣ c + (t : ℤ) * bgvRNSModDownDelta t q_last (c : ZMod q_last) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    bgvRNSModDownDelta, ZMod.coe_valMinAbs, neg_mul, mul_neg, ← mul_assoc,
    mul_comm (t : ZMod q_last), mul_assoc, ZMod.coe_mul_inv_eq_one t hcop, mul_one,
    add_neg_cancel]

/-- Exact integer multiplication identity `q_last * bgvRNSModDownInt t q_last c = c + t * δ`. -/
theorem bgvRNSModDown_mul_eq (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (q_last : ℤ) * bgvRNSModDownInt t q_last c =
      c + (t : ℤ) * bgvRNSModDownDelta t q_last (c : ZMod q_last) :=
  Int.mul_ediv_cancel' (bgvRNSModDown_dvd t q_last hcop c)

/-- **Exact RNS consistency of BGV `ModDown`**: for every remaining limb `q_i` of `B'`,
`bgvRNSModDown` computes `(bgvRNSModDownInt t q_last c : ZMod (B'.q i))`. -/
theorem bgvRNSModDown_eq_cast {k : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (hcop_Q : Nat.Coprime B'.Q q_last) (hcop_t : Nat.Coprime t q_last) (c : ℤ) (i : Fin k) :
    bgvRNSModDown B' t q_last (fun j => (c : ZMod (B'.q j))) (c : ZMod q_last) i =
      (bgvRNSModDownInt t q_last c : ZMod (B'.q i)) := by
  have hcop_i : Nat.Coprime q_last (B'.q i) := (hcop_Q.coprime_dvd_left (B'.q_dvd_Q i)).symm
  have hcast := congrArg (Int.cast : ℤ → ZMod (B'.q i)) (bgvRNSModDown_mul_eq t q_last hcop_t c)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hcast
  unfold bgvRNSModDown
  dsimp only
  rw [← hcast, mul_comm (q_last : ZMod (B'.q i)), mul_assoc,
    ZMod.coe_mul_inv_eq_one q_last hcop_i, mul_one]

/-- **General plaintext-modulus congruence of BGV `ModDown`**: `q_last * c' ≡ c [ZMOD t]`. -/
theorem bgvRNSModDown_modEq (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (q_last : ℤ) * bgvRNSModDownInt t q_last c ≡ c [ZMOD (t : ℤ)] := by
  rw [bgvRNSModDown_mul_eq t q_last hcop c]
  exact (Int.modEq_iff_dvd).mpr ⟨-bgvRNSModDownDelta t q_last (c : ZMod q_last), by ring⟩

/-- **Exact congruence `c' ≡ c [ZMOD t]`** when `q_last ≡ 1 [MOD t]` (standard BGV prime choice). -/
theorem bgvRNSModDown_modEq_of_one (t q_last : ℕ) (h1 : q_last ≡ 1 [MOD t]) (c : ℤ) :
    bgvRNSModDownInt t q_last c ≡ c [ZMOD (t : ℤ)] := by
  have hcop : Nat.Coprime t q_last := (Nat.coprime_of_mul_modEq_one 1 (by simpa using h1)).symm
  have h1z : (q_last : ℤ) ≡ 1 [ZMOD (t : ℤ)] := Int.natCast_modEq_iff.mpr h1
  calc bgvRNSModDownInt t q_last c
      = 1 * bgvRNSModDownInt t q_last c := (one_mul _).symm
    _ ≡ (q_last : ℤ) * bgvRNSModDownInt t q_last c [ZMOD (t : ℤ)] := h1z.symm.mul_right _
    _ ≡ c [ZMOD (t : ℤ)] := bgvRNSModDown_modEq t q_last hcop c

/-- **General explicit `ZMod t` relation of BGV `ModDown`**:
`(c' : ZMod t) = (q_last : ZMod t)⁻¹ * (c : ZMod t)` for any coprime `t, q_last`. -/
theorem bgvRNSModDown_zmod_eq (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (bgvRNSModDownInt t q_last c : ZMod t) = (q_last : ZMod t)⁻¹ * (c : ZMod t) := by
  have hcast : (q_last : ZMod t) * (bgvRNSModDownInt t q_last c : ZMod t) = (c : ZMod t) := by
    simpa [Int.cast_mul, Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff _ _ t).mpr (bgvRNSModDown_modEq t q_last hcop c)
  calc (bgvRNSModDownInt t q_last c : ZMod t)
      = ((q_last : ZMod t)⁻¹ * (q_last : ZMod t)) * (bgvRNSModDownInt t q_last c : ZMod t) := by
        rw [mul_comm (q_last : ZMod t)⁻¹, ZMod.coe_mul_inv_eq_one q_last hcop.symm, one_mul]
    _ = (q_last : ZMod t)⁻¹ * (c : ZMod t) := by rw [mul_assoc, hcast]

private theorem abs_bgvRNSModDownDelta_le {t q_last : ℕ} (hq : 0 < q_last) (c : ℤ) :
    |bgvRNSModDownDelta t q_last (c : ZMod q_last)| ≤ (q_last / 2 : ℕ) := by
  have : NeZero q_last := ⟨hq.ne'⟩
  rw [bgvRNSModDownDelta, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

/-- **Rounding / noise-scaling bound of BGV RNS `ModDown`**:
`|c' - c / q_last| ≤ t / 2` for every `q_last > 0` coprime to `t`. -/
theorem bgvRNSModDown_error_le (t q_last : ℕ) (hq : 0 < q_last) (hcop : Nat.Coprime t q_last)
    (c : ℤ) :
    |(bgvRNSModDownInt t q_last c : ℚ) - (c : ℚ) / (q_last : ℕ)| ≤ (t : ℚ) / 2 := by
  have hqQ : (0 : ℚ) < (q_last : ℕ) := by exact_mod_cast hq
  have hmul : ((q_last : ℕ) : ℚ) * (bgvRNSModDownInt t q_last c : ℚ) =
      (c : ℚ) + (t : ℚ) * (bgvRNSModDownDelta t q_last (c : ZMod q_last) : ℚ) := by
    exact_mod_cast bgvRNSModDown_mul_eq t q_last hcop c
  have hdiff : (bgvRNSModDownInt t q_last c : ℚ) - (c : ℚ) / (q_last : ℕ) =
      (t : ℚ) * (bgvRNSModDownDelta t q_last (c : ZMod q_last) : ℚ) / (q_last : ℕ) := by
    apply mul_left_cancel₀ hqQ.ne'
    field_simp; linarith
  have hδ : 2 * |(bgvRNSModDownDelta t q_last (c : ZMod q_last) : ℚ)| ≤ (q_last : ℕ) := by
    have h2 : (2 : ℤ) * |bgvRNSModDownDelta t q_last (c : ZMod q_last)| ≤ (q_last : ℤ) := by
      have := abs_bgvRNSModDownDelta_le (t := t) hq c; omega
    exact_mod_cast h2
  rw [hdiff, abs_div, abs_mul, abs_of_pos hqQ, abs_of_nonneg (Nat.cast_nonneg t),
    div_le_div_iff₀ hqQ (by norm_num : (0 : ℚ) < 2)]
  nlinarith [Nat.cast_nonneg (α := ℚ) t]

/-- Coefficientwise lift of pure-RNS BGV `ModDown` to `Negacyclic` polynomials. -/
@[expose] def bgvRNSModDownPoly {k d : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (r : ∀ i : Fin k, Negacyclic (ZMod (B'.q i)) d)
    (c_last : Negacyclic (ZMod q_last) d) :
    ∀ i : Fin k, Negacyclic (ZMod (B'.q i)) d :=
  fun i => Negacyclic.ofCoeffs fun j =>
    bgvRNSModDown B' t q_last (fun l => (r l).coeffs j) (c_last.coeffs j) i

/-- Coefficientwise integer lift of BGV `ModDown` to `Negacyclic ℤ d`. -/
@[expose] def bgvRNSModDownPolyInt {d : ℕ} (t q_last : ℕ) (p : Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun j => bgvRNSModDownInt t q_last (p.coeffs j)

private theorem bgvRNSModDownPoly_phase_eq {d : ℕ} (t q_last : ℕ)
    (hcop_t : Nat.Coprime t q_last) (a b s : Negacyclic ℤ d) :
    let a' := bgvRNSModDownPolyInt t q_last a
    let b' := bgvRNSModDownPolyInt t q_last b
    let δa : Negacyclic ℤ d := Negacyclic.ofCoeffs fun j =>
      bgvRNSModDownDelta t q_last (a.coeffs j : ZMod q_last)
    let δb : Negacyclic ℤ d := Negacyclic.ofCoeffs fun j =>
      bgvRNSModDownDelta t q_last (b.coeffs j : ZMod q_last)
    (q_last : ℤ) • (b' - a' * s) = (b - a * s) + (t : ℤ) • (δb - δa * s) := by
  intro a' b' δa δb
  have ha' : (q_last : ℤ) • a' = a + (t : ℤ) • δa := by
    ext j; exact bgvRNSModDown_mul_eq t q_last hcop_t (a.coeffs j)
  have hb' : (q_last : ℤ) • b' = b + (t : ℤ) • δb := by
    ext j; exact bgvRNSModDown_mul_eq t q_last hcop_t (b.coeffs j)
  rw [smul_sub, ← smul_mul_assoc, hb', ha', add_mul, smul_mul_assoc, smul_sub]
  abel

private theorem bgvRNSModDownPoly_coeff_bound {d : ℕ} (t q_last : ℕ)
    (hq : 0 < q_last) (hcop_t : Nat.Coprime t q_last) (a b s : Negacyclic ℤ d) (j : Fin d) :
    let a' := bgvRNSModDownPolyInt t q_last a
    let b' := bgvRNSModDownPolyInt t q_last b
    |((b' - a' * s).coeffs j : ℚ) - ((b - a * s).coeffs j : ℚ) / (q_last : ℕ)| ≤
      ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|) := by
  intro a' b'
  have hqQ : (0 : ℚ) < (q_last : ℕ) := by exact_mod_cast hq
  let δa : Negacyclic ℤ d := Negacyclic.ofCoeffs fun l =>
    bgvRNSModDownDelta t q_last (a.coeffs l : ZMod q_last)
  let δb : Negacyclic ℤ d := Negacyclic.ofCoeffs fun l =>
    bgvRNSModDownDelta t q_last (b.coeffs l : ZMod q_last)
  have hδa : ∀ l : Fin d, |δa.coeffs l| ≤ (q_last / 2 : ℕ) :=
    fun l => abs_bgvRNSModDownDelta_le hq (a.coeffs l)
  have hmul : |(δa * s).coeffs j| ≤ (∑ l : Fin d, |s.coeffs l|) * (q_last / 2 : ℕ) := by
    rw [Negacyclic.coeffs_mul, negacyclicMul_comm]; exact abs_negacyclicMul_le_sum_abs_mul hδa j
  have hnoise : |(δb - δa * s).coeffs j| ≤ (1 + ∑ l : Fin d, |s.coeffs l|) * (q_last / 2 : ℕ) := by
    have hδb : |δb.coeffs j| ≤ (q_last / 2 : ℕ) := abs_bgvRNSModDownDelta_le hq (b.coeffs j)
    have htri := abs_sub (δb.coeffs j) ((δa * s).coeffs j)
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply]; nlinarith
  have h2 : (2 : ℚ) * |((δb - δa * s).coeffs j : ℚ)| ≤
      (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|) * (q_last : ℕ) := by
    have h2q : (2 : ℤ) * ((q_last / 2 : ℕ) : ℤ) ≤ (q_last : ℤ) := by omega
    have hnn : 0 ≤ (1 : ℤ) + ∑ l : Fin d, |s.coeffs l| :=
      add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)
    have hint : 2 * |(δb - δa * s).coeffs j| ≤ (1 + ∑ l : Fin d, |s.coeffs l|) * (q_last : ℤ) :=
      calc 2 * |(δb - δa * s).coeffs j|
          ≤ (1 + ∑ l : Fin d, |s.coeffs l|) * (2 * ((q_last / 2 : ℕ) : ℤ)) := by linarith
        _ ≤ (1 + ∑ l : Fin d, |s.coeffs l|) * (q_last : ℤ) := mul_le_mul_of_nonneg_left h2q hnn
    exact_mod_cast hint
  have hj := congrArg (fun p : Negacyclic ℤ d => p.coeffs j)
    (bgvRNSModDownPoly_phase_eq t q_last hcop_t a b s)
  simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul] at hj
  have hdiff : ((b' - a' * s).coeffs j : ℚ) - ((b - a * s).coeffs j : ℚ) / (q_last : ℕ) =
      (t : ℚ) * ((δb - δa * s).coeffs j : ℚ) / (q_last : ℕ) := by
    have hjQ : ((q_last : ℕ) : ℚ) * ((b' - a' * s).coeffs j : ℚ) =
        ((b - a * s).coeffs j : ℚ) + (t : ℚ) * ((δb - δa * s).coeffs j : ℚ) := by
      exact_mod_cast hj
    apply mul_left_cancel₀ hqQ.ne'; field_simp; linarith
  rw [hdiff, abs_div, abs_mul, abs_of_pos hqQ, abs_of_nonneg (Nat.cast_nonneg t), div_le_iff₀ hqQ]
  nlinarith [Nat.cast_nonneg (α := ℚ) t]

/-- **Polynomial BGV RNS `ModDown` consistency and ciphertext phase scaling bound**:
dropping `q_last` componentwise on `(a, b)` matches `bgvRNSModDownPolyInt` in every RNS limb of
`B'`, scales the decryption phase `p = b - a * s` to `p' = b' - a' * s` satisfying
`q_last • p' ≡ p [ZMOD t]` and `|p'_j - p_j / q_last| ≤ (t / 2) * (1 + ‖s‖₁)`. -/
theorem bgvRNSModDownPoly_phase_error_le {k d : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (hq : 0 < q_last) (hcop_Q : Nat.Coprime B'.Q q_last) (hcop_t : Nat.Coprime t q_last)
    (a b s : Negacyclic ℤ d) :
    let a' := bgvRNSModDownPolyInt t q_last a
    let b' := bgvRNSModDownPolyInt t q_last b
    (bgvRNSModDownPoly B' t q_last (fun i => castPoly (q := B'.q i) a) (castPoly a) =
        rnsPolyEquiv B' d (castPoly (q := B'.Q) a')) ∧
    (bgvRNSModDownPoly B' t q_last (fun i => castPoly (q := B'.q i) b) (castPoly b) =
        rnsPolyEquiv B' d (castPoly (q := B'.Q) b')) ∧
    (∀ j : Fin d, (q_last : ℤ) * (b' - a' * s).coeffs j ≡ (b - a * s).coeffs j [ZMOD (t : ℤ)]) ∧
    (∀ j : Fin d,
      |((b' - a' * s).coeffs j : ℚ) - ((b - a * s).coeffs j : ℚ) / (q_last : ℕ)| ≤
        ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|)) := by
  intro a' b'
  refine ⟨?_, ?_, ?_, fun j => bgvRNSModDownPoly_coeff_bound t q_last hq hcop_t a b s j⟩
  · funext i; ext j
    simpa [bgvRNSModDownPoly, a', bgvRNSModDownPolyInt] using
      bgvRNSModDown_eq_cast B' t q_last hcop_Q hcop_t (a.coeffs j) i
  · funext i; ext j
    simpa [bgvRNSModDownPoly, b', bgvRNSModDownPolyInt] using
      bgvRNSModDown_eq_cast B' t q_last hcop_Q hcop_t (b.coeffs j) i
  · intro j
    have hj := congrArg (fun p : Negacyclic ℤ d => p.coeffs j)
      (bgvRNSModDownPoly_phase_eq t q_last hcop_t a b s)
    simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul] at hj
    rw [hj]
    exact (Int.modEq_iff_dvd).mpr ⟨-((Negacyclic.ofCoeffs fun l =>
      bgvRNSModDownDelta t q_last (b.coeffs l : ZMod q_last)) -
      (Negacyclic.ofCoeffs fun l =>
        bgvRNSModDownDelta t q_last (a.coeffs l : ZMod q_last)) * s).coeffs j, by ring⟩

end Cslib.Crypto.RLWE
