/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import Aeneas
public import P521Codec.Generated.P521Sec1Codec
public import P521Codec.Spec.Params
public import P521Codec.Spec.Field
public import P521Codec.Spec.Curve
public import P521Codec.Spec.Sec1
public import P521Codec.Proofs.FieldBase
public import P521Codec.Proofs.FieldMul
public import P521Codec.Proofs.FieldBytes

@[expose] public section

namespace P521Codec

open Aeneas Aeneas.Std Result WP
open p521_sec1_codec p521_sec1_codec.field p521_sec1_codec.curve
open NistP521

set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

/-! ## Curve Abstraction Functions, Validity Invariants, and Modular Helpers -/

/-- Abstraction of Aeneas `curve.AffinePoint` to finite `NistP521.AffinePoint`. -/
def affToSpec (p : curve.AffinePoint) : NistP521.AffinePoint :=
  .affine (feToNat p.x % p521) (feToNat p.y % p521)

/-- Weak-reduced coordinate invariant for affine points. -/
def AffValid (p : curve.AffinePoint) : Prop :=
  FeWeak p.x ∧ FeWeak p.y

/-- Canonical coordinate invariant for affine points. -/
def AffCanonical (p : curve.AffinePoint) : Prop :=
  FeCanonical p.x ∧ FeCanonical p.y

theorem AffCanonical.toValid {p : curve.AffinePoint} (h : AffCanonical p) : AffValid p :=
  ⟨h.1.toWeak, h.2.toWeak⟩

instance p521_neZero : NeZero p521 := ⟨Nat.ne_of_gt p521_pos⟩

theorem zmod_eq_iff_mod {a b : Nat} : (a : ZMod p521) = (b : ZMod p521) ↔ a % p521 = b % p521 :=
  ZMod.natCast_eq_natCast_iff' a b p521

theorem zmod_fadd (a b : Nat) : ((fadd p521 a b : Nat) : ZMod p521) = (a : ZMod p521) + (b : ZMod p521) := by
  unfold fadd; rw [ZMod.natCast_mod, Nat.cast_add]

theorem zmod_fmul (a b : Nat) : ((fmul p521 a b : Nat) : ZMod p521) = (a : ZMod p521) * (b : ZMod p521) := by
  unfold fmul; rw [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_fsqr (a : Nat) : ((fsqr p521 a : Nat) : ZMod p521) = (a : ZMod p521) ^ 2 := by
  rw [fsqr_eq_fmul, zmod_fmul, sq]

theorem zmod_fneg (a : Nat) : ((fneg p521 a : Nat) : ZMod p521) = -(a : ZMod p521) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← zmod_fadd, fneg_fadd_cancel p521_pos]; rfl

theorem zmod_fsub (a b : Nat) : ((fsub p521 a b : Nat) : ZMod p521) = (a : ZMod p521) - (b : ZMod p521) := by
  rw [fsub_eq_fadd_fneg p521_pos, zmod_fadd, zmod_fneg, sub_eq_add_neg]

theorem zmod_a521 : ((a521 : Nat) : ZMod p521) = -3 := by
  apply eq_neg_of_add_eq_zero_left
  have h : a521 + 3 = p521 := by unfold a521 p521; decide
  have hc : ((a521 + 3 : Nat) : ZMod p521) = 0 := by rw [h, ZMod.natCast_self]
  simpa [Nat.cast_add] using hc

/-- Reusable Aeneas loop specification combinator via decreasing natural measure. -/
theorem aeneas_loop_spec {α β : Type} {body : α → Result (ControlFlow α β)}
    (inv : α → Prop) (measure : α → Nat) (post : β → Prop)
    (hStep : ∀ s, inv s →
      body s ⦃ fun
        | ControlFlow.done r => post r
        | ControlFlow.cont s' => inv s' ∧ measure s' < measure s ⦄)
    (s0 : α) (hInit : inv s0) :
    loop body s0 ⦃ post ⦄ :=
  loop.spec_decr_nat measure inv post body s0 hStep hInit

/-! ## On-Curve Membership & SEC 1 Uncompressed Point Encoding / Decoding -/

/-- `point_is_on_curve`: panic-free for `AffValid p`, returns `1` iff `OnCurve P521Curve (affToSpec p)`. -/
@[step]
theorem point_is_on_curve_spec (p : curve.AffinePoint) (hp : AffValid p) :
    point_is_on_curve p ⦃ r =>
      (r.val = 0 ∨ r.val = 1) ∧
      (r.val = 1 ↔ OnCurve P521Curve (affToSpec p)) ∧
      (r.val = 0 ↔ ¬ OnCurve P521Curve (affToSpec p)) ⦄ := by
  rcases hp with ⟨hpx, hpy⟩
  have hpx8 : FeBound 8 p.x := hpx.toBound (by decide)
  have hpy8 : FeBound 8 p.y := hpy.toBound (by decide)
  have hpx1 : FeBound 1 p.x := hpx.toBound1
  unfold point_is_on_curve
  step as ⟨y2, hy2W, hy2M⟩
  step as ⟨x2, hx2W, hx2M⟩
  have hx2_8 : FeBound 8 x2 := hx2W.toBound (by decide)
  step as ⟨x3, hx3W, hx3M⟩
  step with (fe_mul3_unreduced_spec p.x hpx1 (by decide)) as ⟨f, hfB, hfVal⟩
  have hf32 : FeBound 32 f := hfB.mono (by decide)
  step as ⟨x3_m, hx3mW, hx3mM⟩
  have hx3_1 : FeBound 1 x3 := hx3W.toBound1
  have hx3m_1 : FeBound 1 x3_m := hx3mW.toBound1
  step as ⟨f1, hf1W, hf1M⟩
  have hf1_1 : FeBound 1 f1 := hf1W.toBound1
  have hB1 : FeBound 1 FE_B := fe_b_canonical.toBound (by decide)
  step as ⟨rhs, hrhsW, hrhsM⟩
  have hy2_32 : FeBound 32 y2 := hy2W.toBound (by decide)
  have hrhs_32 : FeBound 32 rhs := hrhsW.toBound (by decide)
  refine WP.spec_mono (fe_ct_eq_spec y2 rhs hy2_32 hrhs_32) ?_
  rintro r ⟨hbit, h1, h0⟩
  have hrhs_eq : feToNat rhs % p521 =
      fadd p521 (fadd p521 (fmul p521 (fsqr p521 (feToNat p.x % p521)) (feToNat p.x % p521))
                           (fmul p521 a521 (feToNat p.x % p521))) b521 := by
    rw [← Nat.mod_eq_of_lt (fadd_lt p521_pos), ← zmod_eq_iff_mod]
    rw [zmod_eq_iff_mod.mpr (hrhsM.trans (Nat.mod_eq_of_lt (fadd_lt p521_pos)).symm), zmod_fadd,
        fe_b_spec, zmod_eq_iff_mod.mpr (hf1M.trans (Nat.mod_eq_of_lt (fsub_lt p521_pos)).symm), zmod_fsub,
        zmod_eq_iff_mod.mpr (hx3M.trans (Nat.mod_eq_of_lt (fmul_lt p521_pos)).symm), zmod_fmul,
        zmod_eq_iff_mod.mpr (hx2M.trans (Nat.mod_eq_of_lt (fsqr_lt p521_pos)).symm), zmod_fsqr,
        zmod_eq_iff_mod.mpr hx3mM, hfVal, Nat.cast_mul,
        zmod_fadd, zmod_fadd, zmod_fmul, zmod_fsqr, zmod_fmul, zmod_a521, ZMod.natCast_mod, Nat.cast_ofNat]
    ring
  have hy2_eq : feToNat y2 % p521 = fsqr p521 (feToNat p.y % p521) := by
    rw [hy2M, fsqr_mod]
  have hiff : feToNat y2 % p521 = feToNat rhs % p521 ↔ OnCurve P521Curve (affToSpec p) := by
    rw [hy2_eq, hrhs_eq]
    unfold OnCurve affToSpec P521Curve
    have hxlt : feToNat p.x % p521 < p521 := Nat.mod_lt _ p521_pos
    have hylt : feToNat p.y % p521 < p521 := Nat.mod_lt _ p521_pos
    simp [hxlt, hylt]
  exact ⟨hbit, h1.trans hiff, h0.trans (not_congr hiff)⟩

@[step]
theorem point_from_uncompressed_bytes_loop_spec
    (bytes : Std.Array Std.U8 133#usize)
    (xb0 yb0 : Std.Array Std.U8 66#usize) (i0 : Std.Usize)
    (hi0 : i0.val ≤ 66)
    (hxb0 : ∀ j, j < i0.val → xb0[j]! = bytes[1 + j]!)
    (hyb0 : ∀ j, j < i0.val → yb0[j]! = bytes[67 + j]!) :
    point_from_uncompressed_bytes_loop bytes xb0 yb0 i0 ⦃ xb yb =>
      (∀ j, j < 66 → xb[j]! = bytes[1 + j]!) ∧
      (∀ j, j < 66 → yb[j]! = bytes[67 + j]!) ⦄ := by
  unfold point_from_uncompressed_bytes_loop
  let inv : (Std.Array Std.U8 66#usize × Std.Array Std.U8 66#usize × Std.Usize) → Prop :=
    fun s => s.2.2.val ≤ 66 ∧
      (∀ j, j < s.2.2.val → s.1[j]! = bytes[1 + j]!) ∧
      (∀ j, j < s.2.2.val → s.2.1[j]! = bytes[67 + j]!)
  let meas : (Std.Array Std.U8 66#usize × Std.Array Std.U8 66#usize × Std.Usize) → Nat :=
    fun s => 66 - s.2.2.val
  let post : (Std.Array Std.U8 66#usize × Std.Array Std.U8 66#usize) → Prop :=
    fun r => (∀ j, j < 66 → r.1[j]! = bytes[1 + j]!) ∧ (∀ j, j < 66 → r.2[j]! = bytes[67 + j]!)
  refine aeneas_loop_spec inv meas post ?_ (xb0, yb0, i0) ⟨hi0, hxb0, hyb0⟩
  rintro ⟨xb, yb, i⟩ ⟨hle, hxb, hyb⟩
  dsimp only [inv, meas, post] at hle hxb hyb ⊢
  unfold point_from_uncompressed_bytes_loop.body
  split
  · next hlt =>
    have hilt : i.val < 66 := by scalar_tac
    have h66 : (66#usize).val = 66 := rfl
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, ha⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨a1, ha1⟩
    step as ⟨i5, hi5⟩
    refine ⟨by omega, ?_, ?_, by omega⟩
    · intro j hj
      by_cases hji : j = i.val
      · subst hji
        rw [ha, array_getElem!_set_eq _ _ _ _ (by omega) rfl, hi2]
        rw [Std.Array.getElem!_Nat_eq, getElem!_pos bytes.val (1 + i.val) (by simp; omega)]
        congr 1
      · rw [ha, array_getElem!_set_ne _ _ _ _ (by omega)]
        exact hxb j (by omega)
    · intro j hj
      by_cases hji : j = i.val
      · subst hji
        rw [ha1, array_getElem!_set_eq _ _ _ _ (by omega) rfl, hi4]
        rw [Std.Array.getElem!_Nat_eq, getElem!_pos bytes.val (67 + i.val) (by simp; omega)]
        congr 1
      · rw [ha1, array_getElem!_set_ne _ _ _ _ (by omega)]
        exact hyb j (by omega)
  · next hge =>
    have hieq : i.val = 66 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun j hj => hxb j (by omega), fun j hj => hyb j (by omega)⟩

/-- `point_from_uncompressed_bytes`: panic-free and exact refinement of
    `NistP521.decodeUncompressedPoint P521Curve`. -/
@[step]
theorem point_from_uncompressed_bytes_spec (bytes : Std.Array Std.U8 133#usize) :
    point_from_uncompressed_bytes bytes ⦃ pt valid =>
      (valid.val = 0 ∨ valid.val = 1) ∧
      (valid.val = 1 → AffCanonical pt ∧ decodeUncompressedPoint P521Curve (aeneasBytesToList bytes) = some (affToSpec pt)) ∧
      (valid.val = 0 → pt = AFFINE_ZERO ∧ decodeUncompressedPoint P521Curve (aeneasBytesToList bytes) = none) ⦄ := by
  unfold point_from_uncompressed_bytes
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (bytes[0]!).val := by
    rw [hi1, u8_cast_u64_val, hi, Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by simp)]
  step as ⟨prefix_ok, hpre_bit, hpre_1, hpre_0⟩
  step as ⟨xb1, yb1, hxb, hyb⟩
  step as ⟨x, x_ok, hx_bit, hx_iff, hx_ok, hx_zero⟩
  step as ⟨y, y_ok, hy_bit, hy_iff, hy_ok, hy_zero⟩
  have hxv : FeWeak x := by
    rcases hx_bit with h0 | h1
    · rw [hx_zero h0]; exact fe_zero_canonical.toWeak
    · exact (hx_ok h1).1.toWeak
  have hyv : FeWeak y := by
    rcases hy_bit with h0 | h1
    · rw [hy_zero h0]; exact fe_zero_canonical.toWeak
    · exact (hy_ok h1).1.toWeak
  step as ⟨on_curve, hon_bit, hon_1, hon_0⟩
  · exact ⟨hxv, hyv⟩
  step as ⟨i2, hi2, _⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨valid, hvalid, _⟩
  have hvalid_eq : valid.val = if prefix_ok.val = 1 ∧ x_ok.val = 1 ∧ y_ok.val = 1 ∧ on_curve.val = 1 then 1 else 0 := by
    simp only [hvalid, hi3, hi2, UScalar.val_and]
    rcases hpre_bit with hp | hp <;> rcases hx_bit with hx | hx <;>
    rcases hy_bit with hy | hy <;> rcases hon_bit with ho | ho <;>
      simp [hp, hx, hy, ho]
  have hvalid_bit : valid.val = 0 ∨ valid.val = 1 := by rw [hvalid_eq]; split <;> simp
  step as ⟨fx, hfx⟩
  step as ⟨fy, hfy⟩
  -- Relate `aeneasBytesToList bytes` to `tag :: (aeneasBytesToList xb1 ++ aeneasBytesToList yb1)`
  have hlist : aeneasBytesToList bytes =
      UInt8.ofBitVec (bytes[0]!).bv :: (aeneasBytesToList xb1 ++ aeneasBytesToList yb1) := by
    apply List.ext_getElem
    · simp [aeneasBytesToList]
    · intro j h1 h2
      have hj : j < 133 := by simpa [aeneasBytesToList] using h1
      simp only [aeneasBytesToList, List.getElem_map]
      cases j with
      | zero =>
        simp [Std.Array.getElem!_Nat_eq, getElem!_pos]
      | succ k =>
        simp only [List.getElem_cons_succ]
        by_cases hk : k < 66
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
          have h := hxb k hk
          have hk1 : 1 + k < bytes.val.length := by simp; omega
          have hk2 : k < xb1.val.length := by simp; omega
          simp only [Std.Array.getElem!_Nat_eq, getElem!_pos xb1.val k hk2, getElem!_pos bytes.val (1 + k) hk1] at h
          have heq : k + 1 = 1 + k := by omega
          simp only [heq, h]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
          have h := hyb (k - 66) (by omega)
          have hk1 : 67 + (k - 66) < bytes.val.length := by simp; omega
          have hk2 : k - 66 < yb1.val.length := by simp; omega
          simp only [Std.Array.getElem!_Nat_eq, getElem!_pos yb1.val (k - 66) hk2, getElem!_pos bytes.val (67 + (k - 66)) hk1] at h
          simp only [List.length_map, Std.Array.length_eq, UScalar.ofNatCore_val_eq]
          have heq : k + 1 = 67 + (k - 66) := by omega
          simp only [heq, h]
  have hlen66 : (aeneasBytesToList xb1).length = 66 := by rw [aeneasBytesToList_length]; rfl
  have htake : (aeneasBytesToList xb1 ++ aeneasBytesToList yb1).take 66 = aeneasBytesToList xb1 := by
    rw [List.take_left' hlen66]
  have hdrop : (aeneasBytesToList xb1 ++ aeneasBytesToList yb1).drop 66 = aeneasBytesToList yb1 := by
    rw [List.drop_left' hlen66]
  have hlen_rest : (aeneasBytesToList xb1 ++ aeneasBytesToList yb1).length = 2 * 66 := by
    simp [aeneasBytesToList_length]
  have htag_iff : prefix_ok.val = 1 ↔ UInt8.ofBitVec (bytes[0]!).bv = (0x04 : UInt8) := by
    have hi1_4 : i1 = 4#u64 ↔ i1.val = 4 := ⟨fun h => by rw [h]; rfl, fun h => u64_eq_of_val h⟩
    rw [hpre_1, hi1_4, hi1v]
    constructor
    · intro h
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simpa using h
    · intro h
      have := congrArg UInt8.toNat h
      simpa using this
  have hp521_len : coordByteLen P521Curve.p = 66 := p521_coordByteLen
  refine ⟨hvalid_bit, ?_, ?_⟩
  · intro hv1
    have hcond : prefix_ok.val = 1 ∧ x_ok.val = 1 ∧ y_ok.val = 1 ∧ on_curve.val = 1 := by
      rw [hvalid_eq] at hv1; split at hv1 <;> omega
    rcases hcond with ⟨hp1, hx1, hy1, ho1⟩
    have ⟨hxCan, hxNat⟩ := hx_ok hx1
    have ⟨hyCan, hyNat⟩ := hy_ok hy1
    have hon : OnCurve P521Curve (affToSpec { x := x, y := y }) := hon_1.mp ho1
    have hfx' : fx = x := by rw [hfx]; simp [hv1]
    have hfy' : fy = y := by rw [hfy]; simp [hv1]
    rw [hfx', hfy']
    refine ⟨⟨hxCan, hyCan⟩, ?_⟩
    rw [hlist]
    unfold decodeUncompressedPoint
    simp only [hp521_len, htag_iff.mp hp1, hlen_rest, and_self, ite_true, htake, hdrop]
    have hxmod : feToNat x % p521 = bytesToNatBE (aeneasBytesToList xb1) := by
      rw [hxNat, Nat.mod_eq_of_lt (hx_iff.mp hx1)]
    have hymod : feToNat y % p521 = bytesToNatBE (aeneasBytesToList yb1) := by
      rw [hyNat, Nat.mod_eq_of_lt (hy_iff.mp hy1)]
    unfold affToSpec at hon ⊢
    rw [hxmod, hymod] at hon ⊢
    simp [hon]
  · intro hv0
    have hfx' : fx = FE_ZERO := by rw [hfx]; simp [hv0]
    have hfy' : fy = FE_ZERO := by rw [hfy]; simp [hv0]
    refine ⟨by unfold AFFINE_ZERO; rw [hfx', hfy'], ?_⟩
    rw [hlist]
    unfold decodeUncompressedPoint
    simp only [hp521_len, hlen_rest, and_true, htake, hdrop]
    by_cases htag : UInt8.ofBitVec (bytes[0]!).bv = (0x04 : UInt8)
    · simp only [htag, ite_true]
      have hp1 : prefix_ok.val = 1 := htag_iff.mpr htag
      by_cases hxlt : bytesToNatBE (aeneasBytesToList xb1) < p521
      · have hx1 : x_ok.val = 1 := hx_iff.mpr hxlt
        by_cases hylt : bytesToNatBE (aeneasBytesToList yb1) < p521
        · have hy1 : y_ok.val = 1 := hy_iff.mpr hylt
          have ho0 : on_curve.val = 0 := by
            rw [hvalid_eq] at hv0
            rcases hon_bit with h | h
            · exact h
            · simp [hp1, hx1, hy1, h] at hv0
          have hnot : ¬ OnCurve P521Curve (affToSpec { x := x, y := y }) := hon_0.mp ho0
          have ⟨_, hxNat⟩ := hx_ok hx1
          have ⟨_, hyNat⟩ := hy_ok hy1
          unfold affToSpec at hnot
          rw [hxNat, hyNat, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hnot
          simp [hnot]
        · have hnot : ¬ OnCurve P521Curve (.affine (bytesToNatBE (aeneasBytesToList xb1)) (bytesToNatBE (aeneasBytesToList yb1))) := by
            unfold OnCurve P521Curve; intro h; exact hylt h.2.1
          simp [hnot]
      · have hnot : ¬ OnCurve P521Curve (.affine (bytesToNatBE (aeneasBytesToList xb1)) (bytesToNatBE (aeneasBytesToList yb1))) := by
          unfold OnCurve P521Curve; intro h; exact hxlt h.1
        simp [hnot]
    · simp only [htag, ite_false]

@[step]
theorem point_to_uncompressed_bytes_loop_spec
    (xb yb : Std.Array Std.U8 66#usize)
    (out0 : Std.Array Std.U8 133#usize) (i0 : Std.Usize)
    (hi0 : i0.val ≤ 66)
    (h0 : out0[0]! = 4#u8)
    (hxb0 : ∀ j, j < i0.val → out0[1 + j]! = xb[j]!)
    (hyb0 : ∀ j, j < i0.val → out0[67 + j]! = yb[j]!) :
    point_to_uncompressed_bytes_loop xb yb out0 i0 ⦃ out =>
      out[0]! = 4#u8 ∧
      (∀ j, j < 66 → out[1 + j]! = xb[j]!) ∧
      (∀ j, j < 66 → out[67 + j]! = yb[j]!) ⦄ := by
  unfold point_to_uncompressed_bytes_loop
  let inv : (Std.Array Std.U8 133#usize × Std.Usize) → Prop :=
    fun s => s.2.val ≤ 66 ∧ s.1[0]! = 4#u8 ∧
      (∀ j, j < s.2.val → s.1[1 + j]! = xb[j]!) ∧
      (∀ j, j < s.2.val → s.1[67 + j]! = yb[j]!)
  let meas : (Std.Array Std.U8 133#usize × Std.Usize) → Nat := fun s => 66 - s.2.val
  let post : Std.Array Std.U8 133#usize → Prop :=
    fun out => out[0]! = 4#u8 ∧ (∀ j, j < 66 → out[1 + j]! = xb[j]!) ∧ (∀ j, j < 66 → out[67 + j]! = yb[j]!)
  refine aeneas_loop_spec inv meas post ?_ (out0, i0) ⟨hi0, h0, hxb0, hyb0⟩
  rintro ⟨out, i⟩ ⟨hle, ho0, hxb, hyb⟩
  dsimp only [inv, meas, post] at hle ho0 hxb hyb ⊢
  unfold point_to_uncompressed_bytes_loop.body
  split
  · next hlt =>
    have hilt : i.val < 66 := by scalar_tac
    have h133 : (133#usize).val = 133 := rfl
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨out1, hout1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩
    step as ⟨i5, hi5⟩
    refine ⟨by omega, ?_, ?_, ?_, by omega⟩
    · rw [ha, array_getElem!_set_ne _ _ _ _ (by omega), hout1, array_getElem!_set_ne _ _ _ _ (by omega)]
      exact ho0
    · intro j hj
      rw [ha, array_getElem!_set_ne _ _ _ _ (by omega)]
      by_cases hji : j = i.val
      · subst hji
        rw [hout1, array_getElem!_set_eq _ _ _ _ (by omega) (by omega), hi1]
        exact getElem_eq_getElem!_66 xb i.val hilt
      · rw [hout1, array_getElem!_set_ne _ _ _ _ (by omega)]
        exact hxb j (by omega)
    · intro j hj
      by_cases hji : j = i.val
      · subst hji
        rw [ha, array_getElem!_set_eq _ _ _ _ (by omega) (by omega), hi3]
        exact getElem_eq_getElem!_66 yb i.val hilt
      · rw [ha, array_getElem!_set_ne _ _ _ _ (by omega), hout1, array_getElem!_set_ne _ _ _ _ (by omega)]
        exact hyb j (by omega)
  · next hge =>
    have hieq : i.val = 66 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨ho0, fun j hj => hxb j (by omega), fun j hj => hyb j (by omega)⟩

/-- `point_to_uncompressed_bytes`: panic-free for `AffValid p`, produces exact
    `0x04 || natToBytesBE 66 (x % p521) || natToBytesBE 66 (y % p521)` (matching
    `NistP521.encodeUncompressedPoint P521Curve` on curve points). -/
@[step]
theorem point_to_uncompressed_bytes_spec (p : curve.AffinePoint) (hp : AffValid p) :
    point_to_uncompressed_bytes p ⦃ out =>
      aeneasBytesToList out =
        (0x04 : UInt8) :: (natToBytesBE 66 (feToNat p.x % p521) ++ natToBytesBE 66 (feToNat p.y % p521)) ∧
      (OnCurve P521Curve (affToSpec p) →
        encodeUncompressedPoint P521Curve (affToSpec p) = some (aeneasBytesToList out)) ⦄ := by
  have hpx32 : FeBound 32 p.x := hp.1.toBound (by decide)
  have hpy32 : FeBound 32 p.y := hp.2.toBound (by decide)
  unfold point_to_uncompressed_bytes
  step as ⟨xb, hxbL, _⟩
  step as ⟨yb, hybL, _⟩
  step as ⟨a, ha⟩
  step as ⟨out, ho0, hox, hoy⟩
  · rw [ha, array_getElem!_set_eq (Std.Array.repeat 133#usize 0#u8) 0#usize 4#u8 0 (by decide) rfl]
  have hlist : aeneasBytesToList out =
      (0x04 : UInt8) :: (aeneasBytesToList xb ++ aeneasBytesToList yb) := by
    apply List.ext_getElem
    · simp [aeneasBytesToList]
    · intro j h1 h2
      have hj : j < 133 := by simpa [aeneasBytesToList] using h1
      simp only [aeneasBytesToList, List.getElem_map]
      cases j with
      | zero =>
        have h := ho0
        have hk0 : 0 < out.val.length := by simp
        rw [Std.Array.getElem!_Nat_eq, getElem!_pos out.val 0 hk0] at h
        rw [h]; rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        by_cases hk : k < 66
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
          have h := hox k hk
          have hk1 : 1 + k < out.val.length := by simp; omega
          have hk2 : k < xb.val.length := by simp; omega
          simp only [Std.Array.getElem!_Nat_eq, getElem!_pos xb.val k hk2, getElem!_pos out.val (1 + k) hk1] at h
          have heq : k + 1 = 1 + k := by omega
          simp only [heq, h]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
          have h := hoy (k - 66) (by omega)
          have hk1 : 67 + (k - 66) < out.val.length := by simp; omega
          have hk2 : k - 66 < yb.val.length := by simp; omega
          simp only [Std.Array.getElem!_Nat_eq, getElem!_pos yb.val (k - 66) hk2, getElem!_pos out.val (67 + (k - 66)) hk1] at h
          simp only [List.length_map, Std.Array.length_eq, UScalar.ofNatCore_val_eq]
          have heq : k + 1 = 67 + (k - 66) := by omega
          simp only [heq, h]
  rw [hxbL, hybL] at hlist
  refine ⟨hlist, fun hon => ?_⟩
  have hp521_len : coordByteLen P521Curve.p = 66 := p521_coordByteLen
  unfold encodeUncompressedPoint affToSpec at hon ⊢
  simp only [hp521_len, hon, ite_true, hlist]

/-! ## Extracted Rust Point Codec Roundtrip Corollaries -/

/-- Roundtrip `point_from_uncompressed_bytes (point_to_uncompressed_bytes p)`:
    for any weak-reduced (`AffValid`) on-curve point `p`, decoding succeeds with a canonical
    point representing the same curve point `affToSpec p` (and equal to `p` when `AffCanonical p`). -/
theorem point_from_to_uncompressed_bytes (p : curve.AffinePoint)
    (hp : AffValid p) (hon : OnCurve P521Curve (affToSpec p)) :
    (do let bs ← point_to_uncompressed_bytes p; point_from_uncompressed_bytes bs) ⦃ pt valid =>
      valid.val = 1 ∧ AffCanonical pt ∧ affToSpec pt = affToSpec p ∧
      (AffCanonical p → pt = p) ⦄ := by
  step as ⟨bs, _, henc⟩
  have hencEq : encodeUncompressedPoint P521Curve (affToSpec p) = some (aeneasBytesToList bs) :=
    henc hon
  have ⟨bs', henc', hdec'⟩ :=
    decode_encode_uncompressed (x := feToNat p.x % p521) (y := feToNat p.y % p521) hon
  have hbs : bs' = aeneasBytesToList bs := Option.some.inj (henc'.symm.trans hencEq)
  rw [hbs] at hdec'
  step as ⟨pt, valid, hbit, h1, h0⟩
  have hv1 : valid.val = 1 := by
    rcases hbit with hv0 | hv1
    · have hnone := (h0 hv0).2
      rw [hdec'] at hnone; cases hnone
    · exact hv1
  have ⟨hcan, hdec⟩ := h1 hv1
  have hspec : affToSpec pt = affToSpec p := Option.some.inj (hdec.symm.trans hdec')
  refine ⟨hv1, hcan, hspec, fun hpCan => ?_⟩
  have hspec' := hspec
  unfold affToSpec at hspec'
  injection hspec' with hxMod hyMod
  rcases hcan with ⟨hcx, hcy⟩
  rcases hpCan with ⟨hpx, hpy⟩
  have hcxLt : feToNat pt.x < p521 := by rcases hcx with ⟨_, _, _, _, _, _, _, _, _, h⟩; exact h
  have hcyLt : feToNat pt.y < p521 := by rcases hcy with ⟨_, _, _, _, _, _, _, _, _, h⟩; exact h
  have hpxLt : feToNat p.x < p521 := by rcases hpx with ⟨_, _, _, _, _, _, _, _, _, h⟩; exact h
  have hpyLt : feToNat p.y < p521 := by rcases hpy with ⟨_, _, _, _, _, _, _, _, _, h⟩; exact h
  rw [Nat.mod_eq_of_lt hcxLt, Nat.mod_eq_of_lt hpxLt] at hxMod
  rw [Nat.mod_eq_of_lt hcyLt, Nat.mod_eq_of_lt hpyLt] at hyMod
  have hx : pt.x = p.x := fe_canonical_unique hcx hpx hxMod
  have hy : pt.y = p.y := fe_canonical_unique hcy hpy hyMod
  cases pt; cases p; dsimp only at hx hy; rw [hx, hy]

/-- Inverse roundtrip `point_to_uncompressed_bytes (point_from_uncompressed_bytes bytes).1 = bytes`
    for every valid 133-byte SEC 1 v2.0 uncompressed encoding on NIST P-521. -/
theorem point_to_from_uncompressed_bytes (bytes : Std.Array Std.U8 133#usize)
    {P : NistP521.AffinePoint}
    (hvalid : decodeUncompressedPoint P521Curve (aeneasBytesToList bytes) = some P) :
    (do let (pt, _) ← point_from_uncompressed_bytes bytes; point_to_uncompressed_bytes pt)
      ⦃ out => out = bytes ⦄ := by
  step as ⟨pt, valid, hbit, h1, h0⟩
  have hv1 : valid.val = 1 := by
    rcases hbit with hv0 | hv1
    · have hnone := (h0 hv0).2
      rw [hvalid] at hnone; cases hnone
    · exact hv1
  have ⟨hcan, hdec⟩ := h1 hv1
  have hptValid : AffValid pt := hcan.toValid
  have hon : OnCurve P521Curve (affToSpec pt) := (decodeUncompressedPoint_onCurve hdec).1
  step as ⟨out, _, henc⟩
  have henc1 : encodeUncompressedPoint P521Curve (affToSpec pt) = some (aeneasBytesToList out) :=
    henc hon
  have henc2 : encodeUncompressedPoint P521Curve (affToSpec pt) = some (aeneasBytesToList bytes) :=
    encode_decode_uncompressed hdec
  exact aeneasBytesToList_injective (Option.some.inj (henc1.symm.trans henc2))

end P521Codec
