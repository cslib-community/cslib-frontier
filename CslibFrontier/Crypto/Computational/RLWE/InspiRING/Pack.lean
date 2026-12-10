/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Basic

/-!
# InspiRING Offline CRS Preprocessing and Online Ring Packing

Formalizes the shared LWE query ciphertext format (`LWEQueries`, `encryptLWEQueries`), offline CRS
preprocessing (`preprocessPack`), and single-addition online packing (`pack`) for InspiRING
LWE-to-RLWE ring packing over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`, odd modulus `q`):

1. **Shared LWE query format** (`LWEQueries`, `encryptLWEQueries`): structured batch of `Q` scalar
   LWE ciphertexts `(masks, bodies)` shared across packing correctness here and fixed-query
   pseudorandomness in `Security`.
2. **Offline CRS preprocessing & single-addition online packing** (`preprocessPack`, `pack`,
   `phase_pack`, `packNoise`, `packNoiseBound`):
   - `preprocessPack b a kb` depends only on the CRS LWE masks `a : Fin (2^m) → Fin (2^m) → ZMod q`
     and the 2-KSK key bundle `kb` (never on online bodies `b_vec`), applying `traceChain2KSK` to
     `((2^m)⁻¹ • negacyclicRev (a i), 0)`, scaling slot `i` by `X^i`, and summing into a single
     preprocessed RLWE ciphertext.
   - `pack pre b_vec := ⟨pre.mask, Negacyclic.ofCoeffs b_vec + pre.body⟩` executes a single
     polynomial addition online (zero NTTs, zero polynomial multiplications, zero key-switches).
3. **Exact phase identity & sharp `ℓ_∞` noise bound** (`pack_phase`, `pack_phase_encryptLWEQueries`,
   `abs_packNoise_le`): for `1 ≤ m`, odd `q`, and `q ≤ 2 ^ (ℓ * b)`,
   `(pack (preprocessPack b a kb) b_vec).phase s = ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) +
     castPoly (packNoise b a kb e5 eNeg)`
   with `‖packNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk`.

## Scope

This module proves deterministic algebraic phase recovery and worst-case `ℓ_∞` noise bounds for
InspiRING ring packing given caller-supplied `IsKeyBundle` parameters (`1 ≤ m`, odd `q`,
`q ≤ 2 ^ (ℓ * b)`). It does not construct a full PIR protocol, sampled-noise decryption failure
bounds, or uniform polynomial runtime certificates; full PIR/FHE scheme objectives are tracked in
[roadmap/cryptography.md](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.LWEQueries`, `Cslib.Crypto.RLWE.InspiRING.encryptLWEQueries`:
  structured batch of `Q` scalar LWE ciphertexts and modular-error encryption shared with
  `Security`.
* `Cslib.Crypto.RLWE.InspiRING.preprocessPack`, `Cslib.Crypto.RLWE.InspiRING.pack`: offline
  mask-only CRS preprocessing and single-addition online packing.
* `Cslib.Crypto.RLWE.InspiRING.packNoise`, `Cslib.Crypto.RLWE.InspiRING.packNoiseBound`: exact
  integer packing noise polynomial and closed-form sharp `ℓ_∞` bound.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.phase_pack`: additive online phase update of `pack`.
* `Cslib.Crypto.RLWE.InspiRING.pack_phase`,
  `Cslib.Crypto.RLWE.InspiRING.pack_phase_encryptLWEQueries`: exact packed-phase identity for
  arbitrary `(a, b_vec)` and for `encryptLWEQueries`.
* `Cslib.Crypto.RLWE.InspiRING.abs_packNoise_le`: sharp `ℓ_∞` packing noise bound.

## References

Background references for InspiRING ring packing (primary PDFs were not locally inspected for
internal theorem/section locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Shared LWE Query Ciphertexts -/

/-- A batch of `Q` scalar LWE ciphertexts `(masks, bodies)` in dimension `d` modulo `q`. -/
@[ext]
structure LWEQueries (Q d q : ℕ) where
  /-- Public LWE mask vectors `a_r ∈ (ZMod q)^d`. -/
  masks : Fin Q → Fin d → ZMod q
  /-- Ciphertext bodies `b_r ∈ ZMod q`. -/
  bodies : Fin Q → ZMod q

/-- Encrypt `Q` modular plaintexts `msg : Fin Q → ZMod q` under secret `s`, masks `a`, and modular
errors `e`: produces `{ masks := a, bodies := fun r => a r ⬝ᵥ s.coeffs + e r + msg r }`. Shared
between packing correctness here and fixed-query pseudorandomness in `Security`. -/
@[expose] def encryptLWEQueries {Q d q : ℕ} (s : Negacyclic (ZMod q) d)
    (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) : LWEQueries Q d q where
  masks := a
  bodies := fun r => a r ⬝ᵥ s.coeffs + e r + msg r

/-! ### Offline CRS Preprocessing and Online Packing -/

/-- Offline CRS preprocessing: depends only on the CRS LWE masks
`a : Fin (2^m) → Fin (2^m) → ZMod q` and the 2-KSK key bundle `kb` (never on online LWE bodies).
Runs `traceChain2KSK` on `⟨(2^m)⁻¹ • negacyclicRev (a i), 0⟩`, scales slot `i` by `X^i`, and sums
mask and body components into a single preprocessed RLWE ciphertext. -/
@[expose] def preprocessPack {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) : Ciphertext (2 ^ m) q :=
  let slot (i : Fin (2 ^ m)) : Ciphertext (2 ^ m) q :=
    (traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
      (negacyclicMonomial i.val)
  { mask := ∑ i : Fin (2 ^ m), (slot i).mask
    body := ∑ i : Fin (2 ^ m), (slot i).body }

/-- Single-addition online InspiRING packing: combines offline preprocessed `pre` with online LWE
bodies `b_vec : Fin d → ZMod q` using one polynomial addition (zero NTTs, zero multiplications,
and zero key-switches online). -/
@[expose] def pack {d q : ℕ} (pre : Ciphertext d q) (b_vec : Fin d → ZMod q) : Ciphertext d q where
  mask := pre.mask
  body := Negacyclic.ofCoeffs b_vec + pre.body

/-- Online `pack` adds `Negacyclic.ofCoeffs b_vec` to `pre.phase s`. -/
theorem phase_pack {d q : ℕ} (s : Negacyclic (ZMod q) d) (pre : Ciphertext d q)
    (b_vec : Fin d → ZMod q) :
    (pack pre b_vec).phase s = Negacyclic.ofCoeffs b_vec + pre.phase s := by
  simp only [Ciphertext.phase, pack]
  ring

/-- Exact integer packing noise polynomial over `Negacyclic ℤ (2^m)` induced by `preprocessPack`
(independent of the online bodies `b_vec`). -/
@[expose] def packNoise {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) :
    Negacyclic ℤ (2 ^ m) :=
  -∑ i : Fin (2 ^ m),
    negacyclicMonomial i.val *
      traceChain2KSKNoise b kb e5 eNeg ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩

/-- Closed-form sharp `ℓ_∞` packing noise bound
`2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk`. -/
@[expose] def packNoiseBound (m b ℓ B_ksk : ℕ) : ℕ :=
  2 ^ m * (2 ^ m - 1) * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk

private theorem two_pow_mul_inv_eq_one_of_odd {m q : ℕ} (hq : Odd q) :
    (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := by
  have hunit : IsUnit (2 ^ m : ZMod q) := by
    have hcop : Nat.Coprime (2 ^ m) q := (Nat.coprime_two_left.mpr hq).pow_left m
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime (2 ^ m) q).mpr hcop
  exact ZMod.mul_inv_of_unit (2 ^ m : ZMod q) hunit

/-- Exact InspiRING packed-phase identity: for `d = 2^m` (`1 ≤ m`), odd modulus `q`, and
`q ≤ 2 ^ (ℓ * b)`, packing `(a, b_vec)` via `preprocessPack` and `pack` yields decryption phase
`Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) + castPoly (packNoise ...)`. -/
theorem pack_phase {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q) (b : ℕ)
    (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (b_vec : Fin (2 ^ m) → ZMod q) :
    (pack (preprocessPack b a kb) b_vec).phase s =
      Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) +
        castPoly (packNoise b a kb e5 eNeg) := by
  have : NeZero q := ⟨by rcases hq_odd with ⟨k, rfl⟩; omega⟩
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hinv : (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := two_pow_mul_inv_eq_one_of_odd hq_odd
  have hpre :
      (preprocessPack b a kb).phase s =
        Negacyclic.ofCoeffs (fun i => -(a i ⬝ᵥ s.coeffs)) +
          castPoly (packNoise b a kb e5 eNeg) := by
    have hsum_ph :
        (preprocessPack b a kb).phase s =
          ∑ i : Fin (2 ^ m),
            ((traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
              (negacyclicMonomial i.val)).phase s := by
      simp only [Ciphertext.phase, preprocessPack, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hsum_ph]
    have hterm (i : Fin (2 ^ m)) :
        ((traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
          (negacyclicMonomial i.val)).phase s =
        (-(a i ⬝ᵥ s.coeffs)) • negacyclicMonomial i.val -
          castPoly (negacyclicMonomial i.val *
            traceChain2KSKNoise b kb e5 eNeg ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩) := by
      rw [Ciphertext.phase_mulConst, traceChain2KSK_phase hm b hq_decomp s kb e5 eNeg hkb]
      have hct0 :
          (Ciphertext.phase s ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).coeffs
              ⟨0, Nat.two_pow_pos m⟩ =
            -((2 ^ m : ZMod q)⁻¹ * (a i ⬝ᵥ s.coeffs)) := by
        simp only [Ciphertext.phase, zero_sub, smul_mul_assoc, Negacyclic.coeffs_neg,
          Negacyclic.coeffs_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          coeffs_zero_negacyclicRev_mul hd]
      have hcast_mon :
          castPoly (q := q) (negacyclicMonomial (d := 2 ^ m) i.val) = negacyclicMonomial i.val :=
        mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) i.val
      rw [hct0, mul_sub, map_mul, hcast_mon]
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, ← mul_assoc, hinv, one_mul,
        mul_smul_comm, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, packNoise, map_neg, map_sum, sub_eq_add_neg]
    congr 1
    simpa only [Negacyclic.coeffs_ofCoeffs] using
      (eq_sum_coeffs_smul_negacyclicMonomial
        (Negacyclic.ofCoeffs (fun i : Fin (2 ^ m) => -(a i ⬝ᵥ s.coeffs)))).symm
  rw [phase_pack, hpre, ← add_assoc]
  congr 1
  ext i
  simp [sub_eq_add_neg]

/-- Packing `qs := encryptLWEQueries s a e msg` recovers `Negacyclic.ofCoeffs (e + msg)` plus
`castPoly (packNoise b a kb e5 eNeg)`. -/
theorem pack_phase_encryptLWEQueries {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (b : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (e msg : Fin (2 ^ m) → ZMod q) :
    let qs := encryptLWEQueries s a e msg
    (pack (preprocessPack b qs.masks kb) qs.bodies).phase s =
      Negacyclic.ofCoeffs (fun i => e i + msg i) + castPoly (packNoise b a kb e5 eNeg) := by
  dsimp only [encryptLWEQueries]
  rw [pack_phase hm hq_odd b hq_decomp s kb e5 eNeg hkb]
  congr 2
  funext i
  ring

/-- Sharp `ℓ_∞` noise bound for InspiRING packing:
`‖packNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` whenever `1 ≤ m` and both KSK
error vectors are bounded by `B_ksk`. -/
theorem abs_packNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (i : Fin (2 ^ m)) :
    |(packNoise b a kb e5 eNeg).coeffs i| ≤ packNoiseBound m b ℓ B_ksk := by
  simp only [packNoise, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg,
    Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    abs_negacyclicMonomial_mul_le j.val
      (abs_traceChain2KSKNoise_le hm b kb e5 eNeg he5 heNeg _) i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, packNoiseBound]
  push_cast
  exact le_of_eq (by ring)

end Cslib.Crypto.RLWE.InspiRING
