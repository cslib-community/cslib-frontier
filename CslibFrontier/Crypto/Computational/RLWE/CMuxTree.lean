/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RGSW
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism

import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Binary CMux Tree and RGSW Monomial Folding

Builds two algebraic RLWE-RGSW constructions on top of
`CslibFrontier.Crypto.Computational.RLWE.RGSW` and
`CslibFrontier.Crypto.Computational.RLWE.Automorphism`:

1. **Binary CMux tree** (`cmuxTree`, `phase_cmuxTree_bits`, `cmuxTree_correct_and_noise_le`):
   depth-`k` binary selection over `2 ^ k` arbitrary RLWE ciphertexts using `k` Boolean RGSW
   selector ciphertexts indexed by `Cslib.BitString.equivFin`, preserving the selected leaf's
   phase up to additive integer noise `≤ k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)` with no phase or
   noise hypotheses on unselected leaves.
2. **Monomial folding** (`strided_lt`, `coeffs_negacyclicMonomial_shift_inv`,
   `ofCoeffs_eq_sum_strided`, `rgswExternalProduct_monomialFold_correct`): extracting slot
   `rStar : Fin t` from a `t`-strided packed RLWE ciphertext into coefficients `0 .. (d / t - 1)`
   via a single RGSW external product with `X^(2 * d - rStar * (d / t))`.

## Scope

This module provides deterministic algebraic phase identities and worst-case base-`2^b` gadget
`ℓ_∞` noise bounds over `Negacyclic (ZMod q) d`; no computational security proof (IND-CPA / RLWE
distinguishing reduction), primary-source internal PDF section/theorem locators, or
`register_result` entries are claimed here.

## Main definitions

* `Cslib.Crypto.RLWE.cmuxTree`: depth-`k` binary CMux selection tree.

## Main results

* `Cslib.Crypto.RLWE.phase_cmuxTree_bits`, `Cslib.Crypto.RLWE.cmuxTree_correct_and_noise_le`:
  depth-`k` CMux tree pure phase selection (via `Cslib.BitString.equivFin`) with linear-in-`k`
  additive noise growth and no hypotheses on unselected leaves.
* `Cslib.Crypto.RLWE.strided_lt`, `Cslib.Crypto.RLWE.coeffs_negacyclicMonomial_shift_inv`,
  `Cslib.Crypto.RLWE.ofCoeffs_eq_sum_strided`,
  `Cslib.Crypto.RLWE.rgswExternalProduct_monomialFold_correct`: strided index bound,
  monomial orthogonality, strided `Negacyclic.ofCoeffs` regrouping, and single-product
  monomial folding correctness with additive noise bound.

## References

Background references for RGSW external products and homomorphic CMux trees (primary PDFs were not
locally inspected for internal theorem/section locators):

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Negacyclic

/-! ### Binary CMux Tree -/

/-- Binary CMux tree of depth `k` folding `2 ^ k` RLWE ciphertexts into one RLWE ciphertext using
`k` RGSW bit-selector ciphertexts. -/
@[expose] def cmuxTree {d q : ℕ} (b ℓ : ℕ) :
    ∀ k : ℕ, (Fin k → RGSWCiphertext d q ℓ) → (Fin (2 ^ k) → Ciphertext d q) → Ciphertext d q
  | 0, _, cts => cts ⟨0, Nat.zero_lt_one⟩
  | k + 1, sel, cts =>
    cmuxTree b ℓ k (fun lvl => sel lvl.succ) fun j =>
      rgswCMux b ℓ (sel 0)
        (cts ⟨2 * j.val, by rw [pow_succ']; have := j.isLt; omega⟩)
        (cts ⟨2 * j.val + 1, by rw [pow_succ']; have := j.isLt; omega⟩)

/-- Binary CMux tree phase selection and noise bound for arbitrary LSB-first selector bits `bits`:
folding `2 ^ k` arbitrary RLWE ciphertexts preserves `(cts (BitString.equivFin k bits)).phase s`
up to additive integer noise at most `k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`, with no phase or
noise hypotheses on unselected leaves. -/
theorem phase_cmuxTree_bits {d q : ℕ} [NeZero q] (b ℓ B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d) :
    ∀ (k : ℕ) (bits : BitString k) (sel : Fin k → RGSWCiphertext d q ℓ)
      (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d),
      (∀ lvl, IsRGSW b s (if bits lvl then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl)) →
      (∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw) →
      (∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw) →
      ∀ (cts : Fin (2 ^ k) → Ciphertext d q),
        ∃ e_tree : Negacyclic ℤ d,
          (cmuxTree b ℓ k sel cts).phase s =
            (cts (BitString.equivFin k bits)).phase s + castPoly e_tree ∧
          ∀ i : Fin d,
            |e_tree.coeffs i| ≤ k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)
  | 0, bits, _, _, _, _, _, _, cts => by
      have h0 : BitString.equivFin 0 bits = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have hlt := (BitString.equivFin 0 bits).isLt
        simp only [pow_zero] at hlt
        omega
      refine ⟨0, ?_, fun _ => by simp⟩
      simp [cmuxTree, h0]
  | k + 1, bits, sel, e₀, e₁, hsel, he₀, he₁, cts => by
      have hbound (j : Fin (2 ^ k)) (bit : Bool) : 2 * j.val + bit.toNat < 2 ^ (k + 1) := by
        have hj := j.isLt
        have hb : bit.toNat ≤ 1 := by cases bit <;> decide
        rw [pow_succ']
        omega
      let nextCts : Fin (2 ^ k) → Ciphertext d q := fun j =>
        rgswCMux b ℓ (sel 0) (cts ⟨2 * j.val, hbound j false⟩) (cts ⟨2 * j.val + 1, hbound j true⟩)
      obtain ⟨e_rec, hrec_ph, hrec_bd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s
        k (Fin.tail bits) (fun lvl => sel lvl.succ) (fun lvl => e₀ lvl.succ)
        (fun lvl => e₁ lvl.succ) (fun lvl => hsel lvl.succ) (fun lvl => he₀ lvl.succ)
        (fun lvl => he₁ lvl.succ) nextCts
      let jStar : Fin (2 ^ k) := BitString.equivFin k (Fin.tail bits)
      obtain ⟨hstep_ph, hstep_bd⟩ := phase_rgswCMux_bool b ℓ B_rgsw hq s (bits 0) (sel 0)
        (e₀ 0) (e₁ 0) (hsel 0) (he₀ 0) (he₁ 0)
        (cts ⟨2 * jStar.val, hbound jStar false⟩) (cts ⟨2 * jStar.val + 1, hbound jStar true⟩)
      have hidx : (⟨2 * jStar.val + (bits 0).toNat, hbound jStar (bits 0)⟩ : Fin (2 ^ (k + 1))) =
          BitString.equivFin (k + 1) bits := by
        apply Fin.ext
        have h := BitString.val_equivFin_cons (bits 0) (Fin.tail bits)
        rw [Fin.cons_self_tail] at h
        rw [h]
        exact Nat.add_comm _ _
      let e_step := rgswExtNoise b ℓ
        (cts ⟨2 * jStar.val + 1, hbound jStar true⟩ - cts ⟨2 * jStar.val, hbound jStar false⟩)
        (e₀ 0) (e₁ 0)
      refine ⟨e_step + e_rec, ?_, fun i => ?_⟩
      · change (cmuxTree b ℓ k (fun lvl => sel lvl.succ) nextCts).phase s = _
        rw [hrec_ph]
        dsimp only [nextCts]
        rw [hstep_ph, map_add, ← add_assoc, ← hidx]
        cases bits 0 <;> simp [e_step]
      · rw [Negacyclic.coeffs_add, Pi.add_apply]
        calc
          |e_step.coeffs i + e_rec.coeffs i| ≤ |e_step.coeffs i| + |e_rec.coeffs i| :=
            abs_add_le _ _
          _ ≤ 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw +
                k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) :=
            add_le_add (hstep_bd i) (hrec_bd i)
          _ = (k + 1 : ℕ) * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
            push_cast
            ring

/-- Binary CMux tree correctness and linear-in-`k` noise bound: folding `2 ^ k` arbitrary RLWE
ciphertexts along the `k` LSB-first bit-selectors of `rStar : Fin (2 ^ k)` preserves
`(cts rStar).phase s` up to additive integer noise at most
`k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`, with no phase or noise hypotheses on unselected
leaves. -/
theorem cmuxTree_correct_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_rgsw k : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d)
    (rStar : Fin (2 ^ k)) (sel : Fin k → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hsel : ∀ lvl : Fin k,
      IsRGSW b s (if rStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (cts : Fin (2 ^ k) → Ciphertext d q) :
    ∃ e_tree : Negacyclic ℤ d,
      (cmuxTree b ℓ k sel cts).phase s = (cts rStar).phase s + castPoly e_tree ∧
      ∀ i : Fin d,
        |e_tree.coeffs i| ≤ k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
  have hbits : (fun lvl : Fin k => rStar.val.testBit lvl.val) =
      (BitString.equivFin k).symm rStar :=
    funext fun lvl => (BitString.equivFin_symm_apply rStar lvl).symm
  obtain ⟨e_tree, hph, hbd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s k
    (fun lvl => rStar.val.testBit lvl.val) sel e₀ e₁ hsel he₀ he₁ cts
  rw [hbits, Equiv.apply_symm_apply] at hph
  exact ⟨e_tree, hph, hbd⟩

/-! ### Monomial Folding via RGSW External Product -/

/-- Strided coefficient index `r * (d / t) + w` is strictly below `d`. -/
theorem strided_lt {d t : ℕ} (r : Fin t) (w : Fin (d / t)) : r.val * (d / t) + w.val < d :=
  calc
    r.val * (d / t) + w.val < r.val * (d / t) + d / t := Nat.add_lt_add_left w.isLt _
    _ = (r.val + 1) * (d / t) := by rw [Nat.succ_mul]
    _ ≤ t * (d / t) := Nat.mul_le_mul_right (d / t) r.isLt
    _ ≤ d := Nat.mul_div_le d t

/-- A coefficient vector over `Fin d` supported on the first `t * (d / t)` indices regroups into
`t` strided partitions of width `d / t`. -/
theorem ofCoeffs_eq_sum_strided {R : Type*} [CommRing R] {d t : ℕ}
    (g : Fin d → R) (hzero : ∀ i : Fin d, t * (d / t) ≤ i.val → g i = 0) :
    Negacyclic.ofCoeffs g = ∑ r : Fin t, ∑ w : Fin (d / t),
      g ⟨r.val * (d / t) + w.val, strided_lt r w⟩ •
        negacyclicMonomial (r.val * (d / t) + w.val) := by
  let hk : t * (d / t) + (d - t * (d / t)) = d := Nat.add_sub_cancel' (Nat.mul_div_le d t)
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial (Negacyclic.ofCoeffs g)]
  rw [← (finCongr hk).sum_comp, Fin.sum_trunc _ fun j => ?_,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => ?_
    rw [show (finCongr hk) (Fin.castAdd (d - t * (d / t)) (finProdFinEquiv (r, w))) =
        ⟨r.val * (d / t) + w.val, strided_lt r w⟩ from
      Fin.ext (by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd,
        finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]),
      Negacyclic.coeffs_ofCoeffs]
  · rw [Negacyclic.coeffs_ofCoeffs, hzero _ (by
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.le_add_right]), zero_smul]

/-- Multiplying a `t`-strided monomial `X^(r * (d / t) + w)` by the inverse shift
`X^(2 * d - rStar * (d / t))` in `Negacyclic R d` places `1` at coefficient `i` (with
`i < d / t`) if and only if `r = rStar` and `w = i`, and `0` otherwise. -/
theorem coeffs_negacyclicMonomial_shift_inv {R : Type*} [CommRing R] {d t : ℕ}
    (r rStar : Fin t) (w i : Fin (d / t)) :
    (negacyclicMonomial (R := R) (d := d) (r.val * (d / t) + w.val) *
      negacyclicMonomial (2 * d - rStar.val * (d / t))).coeffs
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
      if r = rStar ∧ w = i then 1 else 0 := by
  have hrStar_le : rStar.val * (d / t) ≤ d := (strided_lt rStar i).le.trans' (Nat.le_add_right _ _)
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul, coeffs_negacyclicMonomial]
  set e := r.val * (d / t) + w.val + (2 * d - rStar.val * (d / t))
  by_cases heq : r = rStar
  · subst heq
    have hw_lt : w.val < d := Nat.lt_of_lt_of_le w.isLt (Nat.div_le_self d t)
    have he : e = 2 * d + w.val := by omega
    have hmod2 : e % (2 * d) = w.val := by
      rw [he, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2, Nat.mod_eq_of_lt hw_lt, Nat.div_eq_of_lt hw_lt, pow_zero]
    by_cases hwi : w = i
    · subst hwi
      simp
    · simp [hwi, show w.val ≠ i.val from fun h => hwi (Fin.ext h)]
  · have hne : e % d ≠ i.val := by
      intro hmod
      have hadd : e + rStar.val * (d / t) = 2 * d + (r.val * (d / t) + w.val) := by omega
      have hmod_lhs : (e + rStar.val * (d / t)) % d = r.val * (d / t) + w.val := by
        rw [hadd, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (strided_lt r w)]
      have hrStar_lt : rStar.val * (d / t) < d :=
        lt_of_le_of_lt (Nat.le_add_right _ _) (strided_lt rStar i)
      have hmod_rhs : (e + rStar.val * (d / t)) % d = rStar.val * (d / t) + i.val := by
        rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hrStar_lt, add_comm i.val,
          Nat.mod_eq_of_lt (strided_lt rStar i)]
      have heq_sum : r.val * (d / t) + w.val = rStar.val * (d / t) + i.val :=
        hmod_lhs.symm.trans hmod_rhs
      have hs_pos : 0 < d / t := Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt
      have hr_eq : r.val = rStar.val := by
        have h1 := congrArg (· / (d / t)) heq_sum
        rw [mul_comm r.val, mul_comm rStar.val, Nat.mul_add_div hs_pos, Nat.mul_add_div hs_pos,
          Nat.div_eq_of_lt w.isLt, Nat.div_eq_of_lt i.isLt, add_zero, add_zero] at h1
        exact h1
      exact heq (Fin.ext hr_eq)
    simp [heq, Nat.mod_mod_of_dvd e (dvd_mul_left d 2), hne]

/-- Monomial folding via RGSW external product: a single RGSW external product with `C_mono`
encrypting `X^(2 * d - rStar * (d / t))` extracts slot `rStar` from a `t`-strided packed RLWE
ciphertext into coefficients `0 .. (d / t - 1)` with `ℓ_∞` noise at most
`B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem rgswExternalProduct_monomialFold_correct {d q t : ℕ} [NeZero q]
    (b ℓ B_rgsw B_in : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rStar : Fin t) (C_mono : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b s (negacyclicMonomial (2 * d - rStar.val * (d / t))) C_mono e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (ct : Ciphertext d q) (f : Fin t → Fin (d / t) → ZMod q) (e_in : Negacyclic ℤ d)
    (hct : ct.phase s =
      (∑ r : Fin t, ∑ w : Fin (d / t),
        f r w • negacyclicMonomial (r.val * (d / t) + w.val)) + castPoly e_in)
    (hein : ∀ i : Fin d, |e_in.coeffs i| ≤ B_in) :
    let mono := negacyclicMonomial (R := ℤ) (d := d) (2 * d - rStar.val * (d / t))
    let e_out := mono * e_in + rgswExtNoise b ℓ ct e₀ e₁
    (∀ i : Fin (d / t),
      ((rgswExternalProduct b ℓ C_mono ct).phase s).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
        f rStar i + (castPoly (q := q) e_out).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩) ∧
    (∀ i : Fin d, |e_out.coeffs i| ≤ B_in + 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
  dsimp only
  set monoZ := negacyclicMonomial (R := ℤ) (d := d) (2 * d - rStar.val * (d / t))
  set monoQ := negacyclicMonomial (R := ZMod q) (d := d) (2 * d - rStar.val * (d / t))
  have hcast_mono : castPoly (q := q) monoZ = monoQ :=
    mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) _
  have hph := phase_rgswExternalProduct b ℓ hq s monoQ C_mono e₀ e₁ hC ct
  rw [hph, hct, mul_add, Finset.mul_sum, map_add, map_mul, hcast_mono]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Negacyclic.coeffs_add, Pi.add_apply, add_assoc]
    congr 1
    rw [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single rStar]
    · simp only [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have h1 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) rStar rStar i i
        simp only [↓reduceIte, and_self] at h1
        rw [mul_comm monoQ, h1, mul_one]
      · intro w _ hwi
        have h0 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) rStar rStar w i
        simp only [hwi, and_false, ↓reduceIte] at h0
        rw [mul_comm monoQ, h0, mul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    · intro r _ hr
      simp only [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have h0 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) r rStar w i
      simp only [hr, false_and, ↓reduceIte] at h0
      rw [mul_comm monoQ, h0, mul_zero]
    · exact fun hr => absurd (Finset.mem_univ rStar) hr
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_negacyclicMonomial_mul_le (2 * d - rStar.val * (d / t)) hein i)
      (abs_rgswExtNoise_le b ℓ B_rgsw ct e₀ e₁ he₀ he₁ i))

end Cslib.Crypto.RLWE
