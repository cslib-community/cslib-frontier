/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe

/-!
# Concrete Non-Vacuity Witnesses for ReInsPIRe (`t = 1`) Core

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe` (`ReInsPIRe.Core`):

1. **Multi-table `d = 4, P = 2, N = ![2, 3], W = 2, p = 2, q = 65537` witness**: verifies
   `ReInsPIReParams.Valid`, `asymModSwitchNoiseBound = 64`, `InspiRING.packNoiseBound = 9072`,
   exact multi-table retrieval under nonzero KSK/query/modulus-switch noise, and exact `901` upload
   and `88` download bit counts.
2. **Symmetric specialization & non-divisible `ZMod.modulusSwitch` wraparound witness**: exercises
   `asymModSwitch_eq_moduleLWEModulusSwitch` and `modulusSwitch_scaled_add_eq` on `p = 3, q = 257`
   with negative noise.
3. **External defining-equation check**: exercises all non-exposed defining equations without
   `import all`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRReInsPIRe

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open scoped BigOperators

/-- Concrete ReInsPIRe (`t = 1`) witness parameters (`d=4, P=2, N=![2,3], W=2, p=2, q=65537`). -/
private def reinspireWitnessParams : ReInsPIReParams where
  m := 2; q := 65537; p := 2; bDec := 6; ℓ := 3
  qA := 4096; qB := 1024; qReq := 65537; P := 2; N := ![2, 3]; W := 2

/-- **Concrete non-vacuity witness (`witness_reinspire_d4_p2`)**: verifies exact multi-table
retrieval with `B_e = B_ksk = B_s = 1`, asymmetric `(4096, 1024)` switch (`B_ms = 64`),
`B_pack = 9072`, `4 * 9139 + 2 = 36558 < 65537`, and exact wire counts (`901` upload, `88`
download bits). -/
theorem witness_reinspire_d4_p2
    (D : ReInsPIReDB reinspireWitnessParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := reinspireWitnessParams
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65537) 4 := castPoly s_int
    let e5 : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : InspiRING.KeyBundle 4 65537 3 :=
      { ksk5 := ⟨fun j => ⟨ksk5A j, ksk5A j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph 5 InspiRING.odd_five s + castPoly (e5 j)⟩⟩
        kskNeg := ⟨fun j => ⟨kskNegA j, kskNegA j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph (2 * 2 ^ 2 - 1) (InspiRING.odd_two_mul_two_pow_sub_one 2) s +
            castPoly (eNeg j)⟩⟩ }
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    let ans := reinspireAnswer prm D a qry
    let u : ReInsPIReUploadWire prm := ⟨kb, qry.bodies⟩
    (prm.numBlocks = 1 ∧ prm.totalRows = 5 ∧ prm.maxHeight = 3 ∧
      asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 ∧
      InspiRING.packNoiseBound 2 6 3 1 = 9072) ∧
    (reinspireDecode prm s ans = fun c => D c (idx c)) ∧
    (decodeReInsPIReUpload prm (encodeReInsPIReUpload prm u) = u ∧
      (encodeReInsPIReUpload prm u).length = 901 ∧
      (encodeReInsPIReDownload prm ans).length = 88) := by
  extract_lets prm s_int s e5 eNeg kb qry ans u
  have hval : prm.Valid := ⟨by decide, ⟨32768, by decide⟩, by decide, by decide, by decide,
    by decide, by decide⟩
  have hmax : prm.maxHeight = 3 := by change Finset.univ.sup (![2, 3] : Fin 2 → ℕ) = 3; decide
  have htot : prm.totalRows = 5 := by change ∑ c : Fin 2, (![2, 3] : Fin 2 → ℕ) c = 5; decide
  have hclog_q : Nat.clog 2 65537 = 17 := le_antisymm (Nat.clog_le_of_le_pow (by decide)) (by
    by_contra hlt; have h16 : Nat.clog 2 65537 ≤ 16 := by omega
    have := (Nat.le_pow_clog (by decide) 65537).trans (Nat.pow_le_pow_right (by decide) h16); omega)
  have hclog_a : Nat.clog 2 4096 = 12 := Nat.clog_pow 2 12 (by decide)
  have hclog_b : Nat.clog 2 1024 = 10 := Nat.clog_pow 2 10 (by decide)
  have hms : asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  have hkb : InspiRING.IsKeyBundle (m := 2) (q := 65537) (ℓ := 3) 6 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left])
  refine ⟨⟨by decide, htot, hmax, hms, hpk⟩, ?_, ?_⟩
  · refine reinspire_correct prm hval 1 1 1 s_int (fun i => by fin_cases i <;> decide) kb e5 eNeg
      hkb (fun _ i => by fin_cases i <;> decide) (fun _ i => by fin_cases i <;> decide)
      D a (fun _ _ => 1) (fun _ _ => by decide) idx ?_
    rw [hmax]
    change 2 * 2 * (3 * (2 - 1) * 1 + InspiRING.packNoiseBound 2 6 3 1 +
      asymModSwitchNoiseBound 65537 4096 1024 4 1) + 2 * (2 - 1) * (65537 % 2) < 65537
    rw [hms, hpk]; decide
  · have : NeZero prm.q := ⟨by decide⟩
    have : NeZero prm.qReq := ⟨by decide⟩
    obtain ⟨hu, hd⟩ := reinspire_communication_bits_eq prm u ans
    rw [hu, hd, htot]
    refine ⟨decodeReInsPIReUpload_encode prm u, ?_⟩
    dsimp only [prm, reinspireWitnessParams, ReInsPIReParams.d]
    rw [hclog_q, hclog_a, hclog_b]; decide

/-- Exercise `modulusSwitch_scaled_add_eq` on odd modulus `q = 257, p = 3` (`3 ∤ 257`) with
negative noise, plus `asymModSwitch_eq_moduleLWEModulusSwitch`. -/
example (ct : Ciphertext 4 257) :
    ZMod.modulusSwitch 3 (((((2 : ZMod 3).val : ℤ) * (257 / 3 : ℕ) + (-5 : ℤ) : ℤ)) : ZMod 257) =
      (2 : ZMod 3) ∧
    (asymModSwitch 64 64 ct).mask.coeffs =
      (moduleLWEModulusSwitch 64 (k := 1) (n := 4) (q := 257)
        (fun _ => ct.mask.coeffs, ct.body.coeffs)).1 0 ∧
    (asymModSwitch 64 64 ct).body.coeffs =
      (moduleLWEModulusSwitch 64 (k := 1) (n := 4) (q := 257)
        (fun _ => ct.mask.coeffs, ct.body.coeffs)).2 :=
  ⟨modulusSwitch_scaled_add_eq (q := 257) (2 : ZMod 3) (-5) (by decide),
   (asymModSwitch_eq_moduleLWEModulusSwitch 64 ct).1,
   (asymModSwitch_eq_moduleLWEModulusSwitch 64 ct).2⟩

/-- Exercise non-exposed defining-equation lemmas from an external `module` without `import all`. -/
example (prm : ReInsPIReParams) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (D : ReInsPIReDB prm)
    (qry : ReInsPIReQuery prm) (blk : Fin prm.numBlocks)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB)
    (c : Fin prm.P) (w : Fin prm.W) (ct : Ciphertext prm.d prm.q)
    (act : AsymRLWECt prm.d prm.qA prm.qB)
    (hm : Negacyclic (ZMod prm.q) prm.d) (j : Fin prm.d) :
    (polyModSwitch prm.qA hm).coeffs j = ZMod.modulusSwitch prm.qA (hm.coeffs j) ∧
    (asymModSwitch prm.qA prm.qB ct).mask = polyModSwitch prm.qA ct.mask ∧
    (asymModSwitch prm.qA prm.qB ct).body = polyModSwitch prm.qB ct.body ∧
    (asymModRescale prm.q act).mask = polyModSwitch prm.q act.mask ∧
    (asymModRescale prm.q act).body = polyModSwitch prm.q act.body ∧
    (reinspireQuery prm s kb a e idx).kb = kb ∧
    (reinspireBlockMasks prm D a blk j =
      if h : blk.val * prm.d + j.val < prm.P * prm.W then
        have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
        let c : Fin prm.P := ⟨(blk.val * prm.d + j.val) / prm.W,
          Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
        let w : Fin prm.W := ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
        fun l => ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * a c r l
      else 0) ∧
    (reinspireBlockBodies prm D qry.bodies blk j =
      if h : blk.val * prm.d + j.val < prm.P * prm.W then
        have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
        let c : Fin prm.P := ⟨(blk.val * prm.d + j.val) / prm.W,
          Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
        let w : Fin prm.W := ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
        ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * qry.bodies c r
      else 0) ∧
    reinspireAnswer prm D a qry blk = asymModSwitch prm.qA prm.qB
      (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
        (reinspireBlockBodies prm D qry.bodies blk)) ∧
    reinspireDecode prm s ans c w = ZMod.modulusSwitch prm.p
      (((asymModRescale prm.q (ans ⟨(c.val * prm.W + w.val) / prm.d,
        linearSlot_div_d_lt_numBlocks prm c w⟩)).phase s).coeffs
        ⟨(c.val * prm.W + w.val) % prm.d,
          Nat.mod_lt (c.val * prm.W + w.val) (Nat.two_pow_pos prm.m)⟩) := by
  exact ⟨polyModSwitch_coeffs .., asymModSwitch_mask .., asymModSwitch_body ..,
    asymModRescale_mask .., asymModRescale_body ..,
    congrArg ReInsPIReQuery.kb (reinspireQuery_eq ..),
    reinspireBlockMasks_apply .., reinspireBlockBodies_apply ..,
    reinspireAnswer_apply .., reinspireDecode_apply ..⟩

end CslibFrontierTests.Crypto.ComputationalPIRReInsPIRe
