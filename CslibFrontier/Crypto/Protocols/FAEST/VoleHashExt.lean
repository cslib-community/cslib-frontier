/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.VoleHash
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.GF2Pow64
import Mathlib.Tactic.Positivity

/-!
# Concrete `BinaryField 128` / `BinaryField 64` FAEST-128s `voleHash` & `zkHashEval` Instantiation

Instantiates `voleHash_isUniversalHash_spec` and `zkHashEval_isUniversalHash` from
`CslibFrontier/Crypto/Protocols/FAEST/VoleHash.lean` on `faest128sVoleHashParams` over
`Cslib.BinaryField 128` (identified with `𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)` in
`CslibFrontier/Foundations/FieldTheory/Finite/GF2Pow128.lean`) and `Cslib.BinaryField 64`
(identified with `𝔽₂[X] / (X^64 + X^4 + X^3 + X + 1)` in
`CslibFrontier/Foundations/FieldTheory/Finite/GF2Pow64.lean`),
reusing `BinaryField.equivBits` and `BinaryField.card`, backed by inline `private example`
non-vacuity witnesses (`0 < collisionProb ≤ RHS < 1`) (intermediate step toward #4987).

## Main definitions

* `Cslib.Crypto.FAEST.faest128sEnc1`, `Cslib.Crypto.FAEST.faest128sEnc2`,
  `Cslib.Crypto.FAEST.faest128sEmb`, `Cslib.Crypto.FAEST.faest128sTrunc`: concrete
  `BinaryField 128` / `BinaryField 64` / `BitString 16` homomorphisms for `faest128sVoleHashParams`.

## Main results

* `Cslib.Crypto.FAEST.faest128s_voleHash_isUniversalHash`: concrete FAEST-128s `voleHash`
  universality achieving the tight bound `2 ^ (-144) + 2 ^ (-179)`.
* `Cslib.Crypto.FAEST.faest128s_zkHash_isUniversalHash`: concrete FAEST-128s `zkHashEvalKeyed`
  universality achieving `(n - 1)^2 / 2^192 + 2^(-128)`.
* `Cslib.Crypto.FAEST.val_equivFin_coeffPolyHash_64_snoc`: bitwise Horner step (`reduceGf64Code ∘
  clmul` + XOR) for FAEST-128s's secondary `BinaryField 64` polynomial hash branch.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* `CslibFrontier/Crypto/Protocols/FAEST/VoleHash.lean`,
  `CslibFrontier/Foundations/FieldTheory/Finite/BinaryField.lean`,
  `CslibFrontier/Foundations/FieldTheory/Finite/GF2Pow64.lean`, and
  `CslibFrontier/Foundations/FieldTheory/Finite/GF2Pow128.lean`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Probability
open scoped ENNReal

/-- Explicit additive equivalence `BitString 128 ≃+ BinaryField 128`. -/
@[expose] noncomputable def faest128sEnc1 : BitString 128 ≃+ BinaryField 128 :=
  (BinaryField.equivBits (w := 128) (by decide)).symm

/-- Explicit additive equivalence `BitString 64 ≃+ BinaryField 64`. -/
@[expose] noncomputable def faest128sEnc2 : BitString 64 ≃+ BinaryField 64 :=
  (BinaryField.equivBits (w := 64) (by decide)).symm

/-- Injective `𝔽₂`-linear zero-extension embedding `BinaryField 64 →+ BinaryField 128` used by
FAEST-128s `voleHash` and `zkHashEvalKeyed`. -/
@[expose] noncomputable def faest128sEmb : BinaryField 64 →+ BinaryField 128 where
  toFun y := faest128sEnc1 (BitString.zeroExtend (d := 64) (d' := 128) (faest128sEnc2.symm y))
  map_zero' := by
    have hz : BitString.zeroExtend (d := 64) (d' := 128) (0 : BitString 64) = 0 := by
      funext i
      dsimp only [BitString.zeroExtend]
      split_ifs <;> rfl
    rw [map_zero, hz, map_zero]
  map_add' y₁ y₂ := by
    have hze : ∀ a b : BitString 64,
        BitString.zeroExtend (d := 64) (d' := 128) (a + b) =
          BitString.zeroExtend (d := 64) (d' := 128) a +
          BitString.zeroExtend (d := 64) (d' := 128) b := by
      intro a b
      funext i
      dsimp only [BitString.zeroExtend, Pi.add_apply]
      split_ifs <;> rfl
    rw [map_add, hze, map_add]

/-- Injectivity of `faest128sEmb`. -/
theorem faest128sEmb_injective : Function.Injective faest128sEmb :=
  faest128sEnc1.injective.comp
    ((BitString.zeroExtend_injective (by omega : 64 ≤ 128)).comp faest128sEnc2.symm.injective)

/-- Surjective `16`-bit tail truncation `BinaryField 128 →+ BitString 16`
(`UNIVERSAL_HASH_B = 2 B`). -/
@[expose] noncomputable def faest128sTrunc : BinaryField 128 →+ BitString 16 where
  toFun x i := faest128sEnc1.symm x (Fin.castLE (by omega) i)
  map_zero' := by
    funext i
    rw [map_zero]
    rfl
  map_add' x y := by
    funext i
    rw [map_add]
    rfl

/-- Surjectivity of `faest128sTrunc`. -/
theorem faest128sTrunc_surjective : Function.Surjective faest128sTrunc := by
  intro g
  refine ⟨faest128sEnc1 (BitString.zeroExtend (d := 16) (d' := 128) g), funext fun i => ?_⟩
  simp only [faest128sTrunc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  dsimp only [BitString.zeroExtend]
  have hlt : (Fin.castLE (by omega : 16 ≤ 128) i).val < 16 := i.isLt
  simp only [hlt, ↓reduceDIte]
  rfl

/-- **Concrete FAEST-128s `voleHash` universality theorem**: instantiates
`voleHash_isUniversalHash_spec` on `faest128sVoleHashParams` (`λ = 128`, `B = 16`,
compressed prefix `lHat = 1536`, total input `1680` bits) over `BinaryField 128` and
`BinaryField 64`, achieving the sharp bound `2 ^ (-144) + 2 ^ (-179)`. -/
theorem faest128s_voleHash_isUniversalHash :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64)))
      (voleHash (lHat := faest128sVoleHashParams.lHat)
        faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc)
      (((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹) :=
  voleHash_isUniversalHash_spec (F₁ := BinaryField 128) (F₂ := BinaryField 64)
    (G_B := BitString 16) (p := faest128sVoleHashParams) (by decide) rfl (by decide)
    BitString.card faest128sEnc1 faest128sEnc2 faest128sEmb faest128sEmb_injective
    faest128sTrunc faest128sTrunc_surjective

/-- **Concrete FAEST-128s `zkHashEvalKeyed` universality theorem**: instantiates
`zkHashEval_isUniversalHash` over `BinaryField 128` and `BinaryField 64` using `faest128sEmb`,
achieving exact bound `(n - 1) ^ 2 / 2 ^ 192 + 2 ^ (-128)`. -/
theorem faest128s_zkHash_isUniversalHash (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64)))
      (zkHashEvalKeyed (n := n) faest128sEmb)
      ((((n - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  have hbase := zkHashEval_isUniversalHash (F₁ := BinaryField 128) (F₂ := BinaryField 64)
    faest128sEmb faest128sEmb_injective n
  have hmul : (Fintype.card (BinaryField 128) : ℝ≥0∞) * (Fintype.card (BinaryField 64) : ℝ≥0∞) =
      (2 : ℝ≥0∞) ^ 192 := by
    rw [BinaryField.card (w := 128) (by decide), BinaryField.card (w := 64) (by decide),
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have h128 : (Fintype.card (BinaryField 128) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 128 := by
    rw [BinaryField.card (w := 128) (by decide), Nat.cast_pow, Nat.cast_ofNat]
  rw [hmul, h128] at hbase
  exact hbase

/-- One Horner block step of FAEST-128s's secondary `BinaryField 64` polynomial hash
(`coeffPolyHash` with `faest128sEnc2`) in `BinaryField.equivFin` coordinates is carryless
multiplication (`Cslib.clmul`) and two-pass bitwise reduction modulo `X^64 + X^4 + X^3 + X + 1`
(`Cslib.GF2Pow64.reduceGf64Code`), followed by XOR with the `64`-bit block. -/
theorem val_equivFin_coeffPolyHash_64_snoc (k : BinaryField 64) {m : ℕ}
    (x : Fin m → BinaryField 64) (a : BitString 64) :
    (BinaryField.equivFin (by decide)
      (coeffPolyHash k (Fin.snoc x (faest128sEnc2 a)))).val =
      GF2Pow64.reduceGf64Code
        (clmul (BinaryField.equivFin (by decide) (coeffPolyHash k x)).val
          (BinaryField.equivFin (by decide) k).val) ^^^
        (BitString.equivFin 64 a).val := by
  have hstep : coeffPolyHash k (Fin.snoc x (faest128sEnc2 a)) =
      coeffPolyHash k x * k + faest128sEnc2 a := by
    simp only [coeffPolyHash, Fin.foldl_succ_last, Fin.snoc_castSucc, Fin.snoc_last]
  have hval : (BinaryField.equivFin (by decide) (faest128sEnc2 a)).val =
      (BitString.equivFin 64 a).val := by
    change (BitString.equivFin 64
      ((BinaryField.equivBits (w := 64) (by decide)) (faest128sEnc2 a))).val = _
    rw [faest128sEnc2, AddEquiv.apply_symm_apply]
  rw [hstep, BinaryField.val_equivFin_add, GF2Pow64.val_equivFin_mul_64, hval]

-- Small `ZMod 2` single-block (`1 / 4`) and two-block separation witnesses.
private example :
    let e1 : BitString 1 ≃+ ZMod 2 :=
      (AddEquiv.funUnique (Fin 1) Bool).trans BitString.bitEquiv.symm.toAddEquiv
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2)))
      (voleHashCore (lHat := 1) e1 e1 (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)))
      (((2 : ℝ≥0∞) ^ (1 + 1))⁻¹) ∧
    ∃ x y : BitString 2, x ≠ y ∧ ∃ k : VoleHashKey (ZMod 2) (ZMod 2),
      voleHashCore (lHat := 2) e1 e1 (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x ≠
      voleHashCore (lHat := 2) e1 e1 (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y := by
  let e1 : BitString 1 ≃+ ZMod 2 :=
    (AddEquiv.funUnique (Fin 1) Bool).trans BitString.bitEquiv.symm.toAddEquiv
  refine ⟨voleHashCore_isDeltaUniversalHash_singleBlock (secBits := 1) (tailB := 1) (lHat := 1)
    (w₂ := 1) le_rfl (by decide) e1 e1 (AddMonoidHom.id (ZMod 2)) Function.injective_id
    (AddMonoidHom.id (ZMod 2)) Function.surjective_id,
    (fun _ => false), (fun _ => true), fun h => Bool.false_ne_true (congrFun h 0),
    ⟨1, 0, 1, 0, 0, 0⟩, fun h => ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [voleHashCore, splitBlocks, ceilDiv, coeffPolyHash, Fin.foldl_succ, Fin.foldl_zero,
    AddMonoidHom.id_apply, AddEquiv.trans_apply, AddEquiv.funUnique_apply,
    BitString.bitEquiv] at h1
  revert h1
  decide

-- Concrete FAEST-128s `voleHash` witness: `0 < collisionProb ≤ 2^(-144) + 2^(-179) < 1`.
private example :
    ∃ x y : BitString faest128sVoleHashParams.lHat × (BinaryField 128 × BitString 16), x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
            voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} ∧
      (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
            voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} ≤
        ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹ ∧
      ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹ < 1 := by
  classical
  let x : BitString faest128sVoleHashParams.lHat × (BinaryField 128 × BitString 16) := 0
  let y : BitString faest128sVoleHashParams.lHat × (BinaryField 128 × BitString 16) :=
    (fun _ => true, 0)
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun (congrArg Prod.fst h) ⟨0, by decide⟩)
  let k0 : VoleHashKey (BinaryField 128) (BinaryField 64) := ⟨0, 0, 0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
            voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, voleHash, voleHashCore, k0, zero_mul, add_zero, map_zero]
      rfl
  have hlt1 : ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹ < 1 := by
    have h1 : ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr (by norm_num)
    have h2 : ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr (by norm_num)
    exact (ENNReal.add_lt_add h1 h2).trans_eq ENNReal.inv_two_add_inv_two
  exact ⟨x, y, hxy, hpos, faest128s_voleHash_isUniversalHash x y hxy, hlt1⟩

-- Non-vacuous concrete FAEST-128s `zkHashEvalKeyed` witness (`n = 321`):
-- `0 < collisionProb ≤ 320^2 / 2^192 + 2^(-128) < 1`.
private example :
    ∃ x y : (Fin 321 → BinaryField 128) × BinaryField 128, x ≠ y ∧
      0 < (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} ∧
      (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} ≤
        ((((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) ∧
      ((((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) < 1 := by
  classical
  let x : (Fin 321 → BinaryField 128) × BinaryField 128 := 0
  let y : (Fin 321 → BinaryField 128) × BinaryField 128 := (fun _ => 1, 0)
  have hxy : x ≠ y := fun h => zero_ne_one (congrFun (congrArg Prod.fst h) ⟨0, by decide⟩)
  let k0 : ZkHashKey (BinaryField 128) (BinaryField 64) := ⟨0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, zkHashEvalKeyed, zkHashEval_eq_coeffPolyHash, k0,
        zero_mul, add_zero]
      rfl
  have hlt1 : ((((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) < 1 := by
    have h1 : (((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) < (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_lt_iff (Or.inl (by positivity))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
      have hpow : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ 192 = (2 : ℝ≥0∞) ^ 191 := by
        rw [show (192 : ℕ) = 1 + 191 from rfl, pow_add, pow_one, ← mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
      rw [hpow]
      exact_mod_cast (by decide : (321 - 1) ^ 2 < 2 ^ 191)
    have h2 : ((2 : ℝ≥0∞) ^ 128)⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr (by norm_num)
    exact (ENNReal.add_lt_add h1 h2).trans_eq ENNReal.inv_two_add_inv_two
  exact ⟨x, y, hxy, hpos, faest128s_zkHash_isUniversalHash 321 x y hxy, hlt1⟩

end Cslib.Crypto.FAEST
