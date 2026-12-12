/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core

import Mathlib.Tactic.Linarith

/-!
# Two-Dimensional ReInsPIRe: CMux-Tree and Monomial Folding

Correctness of the two second-dimension folding strategies of ReInsPIRe over
`Negacyclic (ZMod q) (2 ^ m)`, built on the one-dimensional multi-table core
(`ReInsPIRe.Core`) and the RGSW CMux tree / monomial folding of `RLWE.CMuxTree`:

1. **CMux-tree folding** (`reinspire2DAnswer`, `reinspire2D_correct`): the server packs each of
   `t = 2 ^ k` first-dimension databases `D2 r₂` with InspiRING, folds the `t` packed ciphertexts
   into one with the `k` RGSW bit-selectors of the target `r₂*` (`cmuxTree`), and modulus-switches;
   the client decodes the exact rows `D2 r₂* c (idx c)`.
2. **Monomial folding** (`reinspireMonoAnswer`, `reinspireMono_correct`): when `W = d / P`
   (so `P` partitions of width `W` fit into one packed ciphertext, zero-padded on any remainder
   slots `≥ P * (d / P)`), a single RGSW external product with an encryption of
   `X^{2d - r₂* (d / P)}` rotates partition `r₂*` into coefficients `0 .. d / P - 1`, from which
   the client decodes the record `D r₂* (idx r₂*)`.

## Scope

Deterministic worst-case correctness under explicit integer noise budgets; the RGSW selectors are
supplied as valid encryptions (`RLWE.IsRGSW`). Sampled-noise failure probabilities, security of
the RGSW selector ciphertexts, and machine runtime certificates are not formalized here (tracked
under #12909). No primary-source internal theorem/section locators or `register_result` entries are
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.reinspire2DAnswer`: CMux-tree folded server answer.
* `Cslib.Crypto.Protocols.PIR.Computational.reinspireMonoAnswer`: monomial-folded server answer.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.reinspire2D_correct`: exact two-dimensional decoding
  with noise budget `B_row + B_pack + k * B_ext + B_ms`.
* `Cslib.Crypto.Protocols.PIR.Computational.reinspireMono_correct`: exact decoding of the rotated
  partition with noise budget `B_row + B_pack + B_ext + B_ms`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE
open scoped BigOperators

/-! ### CMux-Tree Folding -/

/-- **Two-dimensional ReInsPIRe server answer (CMux tree)**: for every block, packs the `2 ^ k`
first-dimension databases `D2 r₂` with InspiRING, folds the packed ciphertexts with the RGSW
selectors `sel` (`cmuxTree`), and switches to `(q_a, q_b)`. -/
def reinspire2DAnswer (prm : ReInsPIReParams) (k : ℕ) (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (sel : Fin k → RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm) :
    Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB := fun blk =>
  asymModSwitch prm.qA prm.qB (cmuxTree prm.bDec prm.ℓ k sel fun r2 =>
    InspiRING.pack
      (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) qry.kb)
      (reinspireBlockBodies prm (D2 r2) qry.bodies blk))

/-- Unfolding equation for `reinspire2DAnswer`. -/
theorem reinspire2DAnswer_apply (prm : ReInsPIReParams) (k : ℕ)
    (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (sel : Fin k → RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm)
    (blk : Fin prm.numBlocks) :
    reinspire2DAnswer prm k D2 a sel qry blk =
      asymModSwitch prm.qA prm.qB (cmuxTree prm.bDec prm.ℓ k sel fun r2 =>
        InspiRING.pack
          (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) qry.kb)
          (reinspireBlockBodies prm (D2 r2) qry.bodies blk)) := by rfl

/-- **Two-dimensional ReInsPIRe correctness (CMux tree)**: if the RGSW selectors encrypt the
LSB-first bits of `r₂*` and
`2 * p * (N_max * (p - 1) * B_e + B_pack + k * B_ext + B_ms) + 2 * (p - 1) * (q % p) < q`, with
`B_ext = 2 * ℓ * d * (2 ^ b_dec - 1) * B_rgsw`, then `reinspireDecode` returns the exact rows
`D2 r₂* c (idx c)` of the selected first-dimension database. -/
theorem reinspire2D_correct (prm : ReInsPIReParams) (hval : prm.Valid) (k B_s B_ksk B_e B_rgsw : ℕ)
    (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (r2Star : Fin (2 ^ k))
    (sel : Fin k → RGSWCiphertext prm.d prm.q prm.ℓ)
    (e₀ e₁ : Fin k → Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hsel : ∀ lvl : Fin k, IsRGSW prm.bDec (castPoly (q := prm.q) s_int)
      (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (hnoise :
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_tree := k * (2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw)
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_tree + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (reinspire2DAnswer prm k D2 a sel (reinspireQuery prm s kb a e idx)) =
      fun c => D2 r2Star c (idx c) := by
  let s := castPoly (q := prm.q) s_int
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  let qry := reinspireQuery prm s kb a e idx
  funext c w
  rw [reinspireDecode_apply]
  dsimp only
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
  rw [reinspire2DAnswer_apply]
  set cts : Fin (2 ^ k) → Ciphertext prm.d prm.q := fun r2 =>
    InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) kb)
      (reinspireBlockBodies prm (D2 r2) qry.bodies blk)
  obtain ⟨e_tree, htree_ph, htree_bd⟩ := cmuxTree_correct_and_noise_le prm.bDec prm.ℓ B_rgsw k
    hval.qDecomp s r2Star sel e₀ e₁ hsel he₀ he₁ cts
  have hpack_ph : (cts r2Star).phase s = _ := InspiRING.pack_phase hval.mPos hval.qOdd prm.bDec
    hval.qDecomp s kb e5 eNeg hkb (reinspireBlockMasks prm (D2 r2Star) a blk)
    (reinspireBlockBodies prm (D2 r2Star) qry.bodies blk)
  have hpack_bd := InspiRING.abs_packNoise_le hval.mPos prm.bDec
    (reinspireBlockMasks prm (D2 r2Star) a blk) kb e5 eNeg he5 heNeg
  set e_pack := InspiRING.packNoise prm.bDec (reinspireBlockMasks prm (D2 r2Star) a blk) kb e5 eNeg
  have hkb_eq : (reinspireQuery prm s kb a e idx).kb = kb := by rw [reinspireQuery_eq]
  have hmid : |e_pack.coeffs j + e_tree.coeffs j| ≤
      (InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk +
        k * (2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw) : ℕ) := by
    have hp := hpack_bd j
    have ht := htree_bd j
    have h := abs_add_le (e_pack.coeffs j) (e_tree.coeffs j)
    push_cast at hp ht ⊢
    linarith
  rw [hkb_eq]
  refine reinspireDecode_postPack_of_phase prm hval B_s _ _ s_int hs
    (cmuxTree prm.bDec prm.ℓ k sel cts) j (D2 r2Star c (idx c) w) _
    (e_pack.coeffs j + e_tree.coeffs j) (abs_rowError_le prm (D2 r2Star) e he c w) hmid ?_
    (lt_of_le_of_lt (le_of_eq (by ring)) hnoise)
  rw [htree_ph, hpack_ph]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom]
  rw [reinspireQuery_slot_phase prm (D2 r2Star) s kb a e idx c w]
  push_cast
  ring

/-! ### Monomial Folding -/

/-- **Two-dimensional ReInsPIRe server answer (monomial folding)**: for every block, packs the
first-dimension database with InspiRING, multiplies the packed ciphertext by the RGSW encryption
`C_mono` of a negacyclic monomial (`rgswExternalProduct`), and switches to `(q_a, q_b)`. -/
def reinspireMonoAnswer (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm) :
    Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB := fun blk =>
  asymModSwitch prm.qA prm.qB (rgswExternalProduct prm.bDec prm.ℓ C_mono
    (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
      (reinspireBlockBodies prm D qry.bodies blk)))

/-- Unfolding equation for `reinspireMonoAnswer`. -/
theorem reinspireMonoAnswer_apply (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) (qry : ReInsPIReQuery prm)
    (blk : Fin prm.numBlocks) :
    reinspireMonoAnswer prm D a C_mono qry blk =
      asymModSwitch prm.qA prm.qB (rgswExternalProduct prm.bDec prm.ℓ C_mono
        (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
          (reinspireBlockBodies prm D qry.bodies blk))) := by rfl

/-- **Two-dimensional ReInsPIRe correctness (monomial folding)**: if `W = d / P` (so the `P`
partitions fit in one packed ciphertext, zero-padded on remainder slots `≥ P * (d / P)`), `C_mono`
encrypts `X^{2d - r₂* (d / P)}`, and
`2 * p * (N_max * (p - 1) * B_e + B_pack + B_ext + B_ms) + 2 * (p - 1) * (q % p) < q` with
`B_ext = 2 * ℓ * d * (2 ^ b_dec - 1) * B_rgsw`, then `reinspireDecode` on partition `0`
recovers the target record `D r₂* (idx r₂*)` of partition `r₂*`. -/
theorem reinspireMono_correct (prm : ReInsPIReParams) (hval : prm.Valid)
    (hW : prm.W = prm.d / prm.P) (B_s B_ksk B_e B_rgsw : ℕ)
    (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (r2Star : Fin prm.P)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) (e₀ e₁ : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hC : IsRGSW prm.bDec (castPoly (q := prm.q) s_int)
      (negacyclicMonomial (2 * prm.d - r2Star.val * (prm.d / prm.P))) C_mono e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (hnoise :
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_ext := 2 * prm.ℓ * prm.d * (2 ^ prm.bDec - 1 : ℕ) * B_rgsw
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_ext + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s
        (reinspireMonoAnswer prm D a C_mono (reinspireQuery prm s kb a e idx)) ⟨0, r2Star.pos⟩ =
      D r2Star (idx r2Star) := by
  intro s
  funext w
  rw [reinspireDecode_apply]
  dsimp only
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  set qry := reinspireQuery prm s kb a e idx
  set lin := (⟨0, r2Star.pos⟩ : Fin prm.P).val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm ⟨0, r2Star.pos⟩ w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
  have hlt_w : w.val < prm.d := lt_of_lt_of_le w.isLt (hW ▸ Nat.div_le_self _ _)
  have hblk0 : blk.val = 0 := by
    simpa only [blk, lin, Fin.val_mk, zero_mul, zero_add] using Nat.div_eq_of_lt hlt_w
  set g : Fin prm.d → ZMod prm.q := fun i =>
    reinspireBlockBodies prm D qry.bodies blk i - reinspireBlockMasks prm D a blk i ⬝ᵥ s.coeffs
  set packed := InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk)
    kb) (reinspireBlockBodies prm D qry.bodies blk)
  set e_pack := InspiRING.packNoise prm.bDec (reinspireBlockMasks prm D a blk) kb e5 eNeg
  have hzero : ∀ i : Fin prm.d, prm.P * (prm.d / prm.P) ≤ i.val → g i = 0 := fun i hi => by
    have hnot : ¬ (blk.val * prm.d + i.val < prm.P * prm.W) := by
      rw [hblk0, hW]
      omega
    simp only [g, reinspireBlockBodies_apply, reinspireBlockMasks_apply, dite_eq_right hnot,
      dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_self]
  have hpack_ph : packed.phase s = (∑ r : Fin prm.P, ∑ w : Fin (prm.d / prm.P),
      g ⟨r.val * (prm.d / prm.P) + w.val, RLWE.strided_lt r w⟩ •
        negacyclicMonomial (r.val * (prm.d / prm.P) + w.val)) + castPoly e_pack := by
    rw [InspiRING.pack_phase hval.mPos hval.qOdd prm.bDec hval.qDecomp s kb e5 eNeg hkb,
      ← RLWE.ofCoeffs_eq_sum_strided g hzero]
  obtain ⟨hmono_ph, hmono_bd⟩ := rgswExternalProduct_monomialFold_correct prm.bDec prm.ℓ B_rgsw
    (InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk) hval.qDecomp s r2Star C_mono e₀ e₁ hC
    he₀ he₁ packed _ e_pack hpack_ph
    (InspiRING.abs_packNoise_le hval.mPos prm.bDec _ kb e5 eNeg he5 heNeg)
  set folded := rgswExternalProduct prm.bDec prm.ℓ C_mono packed
  have hj_eq : j = ⟨w.val, hlt_w⟩ := Fin.ext (by
    simpa only [j, lin, Fin.val_mk, zero_mul, zero_add] using Nat.mod_eq_of_lt hlt_w)
  have hmono := hmono_ph (Fin.cast hW w)
  simp only [Fin.val_cast, g] at hmono
  rw [reinspireMonoAnswer_apply, congrArg ReInsPIReQuery.kb (reinspireQuery_eq prm s kb a e idx)]
  refine reinspireDecode_postPack_of_phase prm hval B_s _ _ s_int hs folded j
    (D r2Star (idx r2Star) w) _ _ (abs_rowError_le prm D e he r2Star w) (hmono_bd j) ?_
    (lt_of_le_of_lt (le_of_eq (by ring)) hnoise)
  have hlt : r2Star.val * prm.W + w.val < prm.d := by
    simpa only [Fin.val_cast, ← hW] using RLWE.strided_lt r2Star (Fin.cast hW w)
  have hb : ⟨_, linearSlot_div_d_lt_numBlocks prm r2Star w⟩ = blk :=
    Fin.ext ((Nat.div_eq_of_lt hlt).trans hblk0.symm)
  have hj : ⟨_, Nat.mod_lt _ (Nat.two_pow_pos prm.m)⟩ =
      (⟨r2Star.val * (prm.d / prm.P) + w.val, RLWE.strided_lt r2Star (Fin.cast hW w)⟩ :
        Fin prm.d) :=
    Fin.ext ((Nat.mod_eq_of_lt hlt).trans (congrArg (fun x => r2Star.val * x + w.val) hW))
  have hslot := reinspireQuery_slot_phase prm D s kb a e idx r2Star w
  dsimp only at hslot
  rw [hb, hj] at hslot
  rw [hj_eq, hmono, coeffs_mapPoly, Int.coe_castRingHom, hslot]

end Cslib.Crypto.Protocols.PIR.Computational
