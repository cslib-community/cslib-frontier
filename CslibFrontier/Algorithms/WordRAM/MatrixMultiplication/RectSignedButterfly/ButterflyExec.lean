/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Model
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Execution proofs for Phases 4–7 of `RectSignedButterfly`

Proves exact `ExecWithin` certificates for the left and right `7 → 10` Kronecker butterflies
(matching `Schonhage.DenseRect.phiCoeff` and `psiCoeff`), pointwise signed multiplication, and
the in-place `10 → 10` output Kronecker butterfly (matching `Schonhage.DenseRect.chiCoeff`) via
`Schonhage.CoordinateTransform.lsbStages`.

## Main results

* `Internal.exec_phase4LeftButterflyCode`, `Internal.exec_phase5RightButterflyCode`: `L`-stage
  `7 → 10` butterflies on `buf0 ↔ buf1` and `buf2 ↔ buf1`.
* `Internal.exec_phase6PointwiseMulCode`: pointwise signed multiplication `buf0[i] *= buf2[i]`.
* `Internal.exec_phase7OutButterflyCode`: `L`-stage in-place `10 → 10` output butterfly on `buf0`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal

open Finset Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStage lsbStages lsbStage_at_triple lsbStages_natAbs_le)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect (phiCoeff psiCoeff chiCoeff)

/-! ### Phases 4–5: Left and right `7 → 10` Kronecker butterflies -/

private theorem preserves_leftSliceCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → leftSliceCode.Preserves r := by decide

private theorem preserves_rightSliceCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → rightSliceCode.Preserves r := by decide

private theorem preserves_leftSliceCode_consts :
    ∀ r ∈ ([rC1, rC2, rC3, rC4] : List (Fin 48)), leftSliceCode.Preserves r := by decide

private theorem preserves_rightSliceCode_consts :
    ∀ r ∈ ([rC1, rC2, rC3, rC4] : List (Fin 48)), rightSliceCode.Preserves r := by decide

private theorem exec_load7Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {base stride : ℕ} (hbound : base + 6 * stride ≤ 16 * widthEnv f)
    (hxIn : x.regs rInAddr = base) (hxSt : x.regs rStride = stride) :
    ∃ y, ExecWithin w load7Code x y 13 ∧ y.mem = x.mem ∧
      y.regs rOutAddr = x.regs rOutAddr ∧ y.regs rStride = stride ∧
      y.regs rV0 = x.mem base ∧ y.regs rV1 = x.mem (base + stride) ∧
      y.regs rV2 = x.mem (base + 2 * stride) ∧ y.regs rV3 = x.mem (base + 3 * stride) ∧
      y.regs rV4 = x.mem (base + 4 * stride) ∧ y.regs rV5 = x.mem (base + 5 * stride) ∧
      y.regs rV6 = x.mem (base + 6 * stride) := by
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  wram_exec [load7Code, hxIn, hxSt,
    hfit (base + stride) (by omega),
    hfit (base + stride + stride) (by omega),
    hfit (base + stride + stride + stride) (by omega),
    hfit (base + stride + stride + stride + stride) (by omega),
    hfit (base + stride + stride + stride + stride + stride) (by omega),
    hfit (base + stride + stride + stride + stride + stride + stride) (by omega)]
  exact ⟨rfl, by wram_simp, by wram_simp [hxSt], by wram_simp, by wram_simp,
    by wram_simp; congr 1; omega, by wram_simp; congr 1; omega,
    by wram_simp; congr 1; omega, by wram_simp; congr 1; omega,
    by wram_simp; congr 1; omega⟩

/-- Register state holding the 7 loaded signed lanes `v 0 .. v 6` and current stride. -/
private structure SliceRegs (stride : ℕ) (v : ℕ → ℤ) (s : Data 48) : Prop where
  st : s.regs rStride = stride
  v0 : s.regs rV0 = Signed.encode (v 0)
  v1 : s.regs rV1 = Signed.encode (v 1)
  v2 : s.regs rV2 = Signed.encode (v 2)
  v3 : s.regs rV3 = Signed.encode (v 3)
  v4 : s.regs rV4 = Signed.encode (v 4)
  v5 : s.regs rV5 = Signed.encode (v 5)
  v6 : s.regs rV6 = Signed.encode (v 6)

private theorem SliceRegs.of_acc {stride : ℕ} {v : ℕ → ℤ} {s1 s2 : Data 48}
    (h : SliceRegs stride v s1)
    (heq : ∀ r : Fin 48, 9 ≤ r.val → r ≠ rAcc → s2.regs r = s1.regs r) :
    SliceRegs stride v s2 :=
  ⟨(heq _ (by decide) (by decide)).trans h.st, (heq _ (by decide) (by decide)).trans h.v0,
   (heq _ (by decide) (by decide)).trans h.v1, (heq _ (by decide) (by decide)).trans h.v2,
   (heq _ (by decide) (by decide)).trans h.v3, (heq _ (by decide) (by decide)).trans h.v4,
   (heq _ (by decide) (by decide)).trans h.v5, (heq _ (by decide) (by decide)).trans h.v6⟩

private theorem SliceRegs.of_out {stride : ℕ} {v : ℕ → ℤ} {s1 s2 : Data 48}
    (h : SliceRegs stride v s1)
    (heq : ∀ r : Fin 48, r ≠ rOutAddr → s2.regs r = s1.regs r) :
    SliceRegs stride v s2 :=
  ⟨(heq _ (by decide)).trans h.st, (heq _ (by decide)).trans h.v0,
   (heq _ (by decide)).trans h.v1, (heq _ (by decide)).trans h.v2,
   (heq _ (by decide)).trans h.v3, (heq _ (by decide)).trans h.v4,
   (heq _ (by decide)).trans h.v5, (heq _ (by decide)).trans h.v6⟩

private theorem exec_storeBump {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {outBase stride val : ℕ} (step : ℕ) (reg : Fin 48) (z : Data 48)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (hreg : z.regs reg = val) (hout : z.regs rOutAddr = outBase + step * stride)
    (hst : z.regs rStride = stride) :
    ∃ z', ExecWithin w (storeBump reg) z z' 2 ∧
      z'.mem = Function.update z.mem (outBase + step * stride) val ∧
      z'.regs rOutAddr = outBase + (step + 1) * stride ∧
      ∀ r : Fin 48, r ≠ rOutAddr → z'.regs r = z.regs r := by
  have hf : Fits w (outBase + step * stride + stride) := fits_of_le_widthEnv hw (by
    stride_omega [houtB, hstep])
  wram_exec [storeBump, hreg, hout, hst, hf]
  exact ⟨rfl, by wram_simp; ring, fun r hr => Data.set_regs_of_ne hr _⟩

private theorem exec_storeFinal {w : ℕ} {addr val : ℕ} (z : Data 48)
    (ha : z.regs rOutAddr = addr) (hv : z.regs rAcc = val) :
    ∃ z', ExecWithin w (Code.op (B := .standard) (.store rOutAddr rAcc)) z z' 1 ∧
      z'.mem = Function.update z.mem addr val := by
  wram_exec [ha, hv]; rfl

private theorem exec_load7_sliceRegs {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride : ℕ} {v : ℕ → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (hxIn : x.regs rInAddr = inBase) (hxOut : x.regs rOutAddr = outBase)
    (hxSt : x.regs rStride = stride)
    (hmem : ∀ d < 7, x.mem (inBase + d * stride) = Signed.encode (v d)) :
    ∃ z0, ExecWithin w load7Code x z0 13 ∧ z0.mem = x.mem ∧
      SliceRegs stride v z0 ∧ z0.regs rOutAddr = outBase + 0 * stride := by
  obtain ⟨z0, hz0, hz0m, hz0Out, hz0St, hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ :=
    exec_load7Code hw x hinB hxIn hxSt
  exact ⟨z0, hz0, hz0m,
    ⟨hz0St, by rw [hv0]; simpa only [Nat.zero_mul, Nat.add_zero] using hmem 0 (by decide),
      by rw [hv1]; simpa only [Nat.one_mul] using hmem 1 (by decide),
      by rw [hv2]; exact hmem 2 (by decide), by rw [hv3]; exact hmem 3 (by decide),
      by rw [hv4]; exact hmem 4 (by decide), by rw [hv5]; exact hmem 5 (by decide),
      by rw [hv6]; exact hmem 6 (by decide)⟩,
    by rw [hz0Out, hxOut, Nat.zero_mul, Nat.add_zero]⟩

private theorem exec_slice_add_bump {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) (rA rB : Fin 48) {u1 u2 : ℤ} {v : ℕ → ℤ}
    (z : Data 48) (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (hrB : 9 ≤ rB.val) (hB : 3 * B ≤ widthEnv f)
    (hu1 : u1.natAbs ≤ B) (hu2 : u2.natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + step * stride)
    (hA : z.regs rA = Signed.encode u1) (hB' : z.regs rB = Signed.encode u2) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride) (Signed.encode (u1 + u2)) ∧
      b.regs rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (signedAdd rAcc rA rB) (.seq (storeBump rAcc) tail)) z y (20 + T) := by
  obtain ⟨a, ha, har, ham, hak⟩ := exec_signedAdd hw (dst := rAcc) hrB
    (hu1.trans (by omega)) (hu2.trans (by omega)) z hA hB'
  have sr_a := sr.of_acc hak
  obtain ⟨b, hb, hbm, hbo, hbk⟩ := exec_storeBump hw step rAcc a houtB hstep har
    (by rw [hak _ (by decide) (by decide), ho]) sr_a.st
  exact ⟨b, by rw [hbm, ham], hbo, sr_a.of_out hbk,
    fun _ _ _ ht => (ha.seq (hb.seq ht)).mono (by omega)⟩

private theorem exec_slice_sub2_bump {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) (rA rB rC : Fin 48) {u1 u2 u3 : ℤ} {v : ℕ → ℤ}
    (z : Data 48) (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (hrB : 9 ≤ rB.val) (hrC : 9 ≤ rC.val) (hrC_ne : rC ≠ rAcc) (hB : 3 * B ≤ widthEnv f)
    (hu1 : u1.natAbs ≤ B) (hu2 : u2.natAbs ≤ B) (hu3 : u3.natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + step * stride)
    (hA : z.regs rA = Signed.encode u1) (hB' : z.regs rB = Signed.encode u2)
    (hC : z.regs rC = Signed.encode u3) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride) (Signed.encode (u1 - u2 - u3)) ∧
      b.regs rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (signedSub rAcc rA rB)
          (.seq (signedSub rAcc rAcc rC) (.seq (storeBump rAcc) tail))) z y (42 + T) := by
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedSub hw (dst := rAcc) hrB
    (hu1.trans (by omega)) (hu2.trans (by omega)) z hA hB'
  have sr_a1 := sr.of_acc ha1k
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedSub hw (dst := rAcc) hrC
    ((Int.natAbs_sub_le u1 u2).trans (by omega)) (hu3.trans (by omega)) a1 ha1r
    (by rw [ha1k _ hrC hrC_ne, hC])
  have sr_a2 := sr_a1.of_acc ha2k
  obtain ⟨b, hb, hbm, hbo, hbk⟩ := exec_storeBump hw step rAcc a2 houtB hstep ha2r
    (by rw [ha2k _ (by decide) (by decide), ha1k _ (by decide) (by decide), ho]) sr_a2.st
  exact ⟨b, by rw [hbm, ha2m, ha1m], hbo, sr_a2.of_out hbk,
    fun _ _ _ ht => (ha1.seq (ha2.seq (hb.seq ht))).mono (by omega)⟩

private theorem exec_slice_add2_final {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : ℕ → ℤ} (z : Data 48) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + 9 * stride) :
    ∃ b, ExecWithin w
        (.seq (signedAdd rAcc rV0 rV1)
          (.seq (signedAdd rAcc rAcc rV2)
            (Code.op (B := .standard) (.store rOutAddr rAcc)))) z b 37 ∧
      b.mem = Function.update z.mem (outBase + 9 * stride)
        (Signed.encode (v 0 + v 1 + v 2)) := by
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedAdd hw (dst := rAcc) (by decide)
    ((hvB 0 (by decide)).trans (by omega)) ((hvB 1 (by decide)).trans (by omega)) z sr.v0 sr.v1
  have sr_a1 := sr.of_acc ha1k
  have hv01 : (v 0 + v 1).natAbs ≤ widthEnv f :=
    (Int.natAbs_add_le _ _).trans (by
      have := hvB 0 (by decide); have := hvB 1 (by decide); omega)
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedAdd hw (dst := rAcc) (by decide)
    hv01 ((hvB 2 (by decide)).trans (by omega)) a1 ha1r sr_a1.v2
  obtain ⟨b, hb, hbm⟩ := exec_storeFinal a2
    (by rw [ha2k _ (by decide) (by decide), ha1k _ (by decide) (by decide), ho]) ha2r
  exact ⟨b, (ha1.seq (ha2.seq hb)).mono (by omega), by rw [hbm, ha2m, ha1m]⟩

private theorem exec_slice_negSum_final {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : ℕ → ℤ} (z : Data 48) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + 9 * stride) :
    ∃ b, ExecWithin w
        ram[ rAcc ← #0; ⟪signedSub rAcc rAcc rV0⟫; ⟪signedSub rAcc rAcc rV1⟫;
             ⟪signedSub rAcc rAcc rV2⟫; *rOutAddr ← rAcc ] z b 62 ∧
      b.mem = Function.update z.mem (outBase + 9 * stride)
        (Signed.encode (-(v 0 + v 1 + v 2))) := by
  have hz0 : ∃ a0, ExecWithin w (Code.op (B := .standard) (.const rAcc 0)) z a0 1 ∧
      a0.mem = z.mem ∧ a0.regs rAcc = Signed.encode 0 ∧ SliceRegs stride v a0 ∧
      a0.regs rOutAddr = outBase + 9 * stride := by
    wram_exec [fits_const hw (c := 0) (by decide)]
    exact ⟨rfl, rfl, sr.of_acc (fun _ _ hne => Data.set_regs_of_ne hne 0), by wram_simp [ho]⟩
  obtain ⟨a0, ha0, ha0m, ha0r, sr0, ha0o⟩ := hz0
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedSub hw (dst := rAcc) (by decide)
    (by simp : (0 : ℤ).natAbs ≤ widthEnv f)
    ((hvB 0 (by decide)).trans (by omega)) a0 ha0r sr0.v0
  have sr1 := sr0.of_acc ha1k
  have hv0 : (0 - v 0).natAbs ≤ widthEnv f := by
    have := hvB 0 (by decide); simp only [zero_sub, Int.natAbs_neg]; omega
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedSub hw (dst := rAcc) (by decide)
    hv0 ((hvB 1 (by decide)).trans (by omega)) a1 ha1r sr1.v1
  have sr2 := sr1.of_acc ha2k
  have hv01 : (0 - v 0 - v 1).natAbs ≤ widthEnv f :=
    (Int.natAbs_sub_le _ _).trans (by
      have := hvB 0 (by decide); have := hvB 1 (by decide)
      simp only [zero_sub, Int.natAbs_neg]; omega)
  obtain ⟨a3, ha3, ha3r, ha3m, ha3k⟩ := exec_signedSub hw (dst := rAcc) (by decide)
    hv01 ((hvB 2 (by decide)).trans (by omega)) a2 ha2r sr2.v2
  obtain ⟨b, hb, hbm⟩ := exec_storeFinal a3
    (by rw [ha3k _ (by decide) (by decide), ha2k _ (by decide) (by decide),
      ha1k _ (by decide) (by decide), ha0o]) ha3r
  refine ⟨b, (ha0.seq (ha1.seq (ha2.seq (ha3.seq hb)))).mono (by omega), ?_⟩
  rw [hbm, ha3m, ha2m, ha1m, ha0m]
  congr 2; ring

private theorem mem_update10_spec {outBase stride : ℕ} {m0 m : ℕ → ℕ}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ} (hstride : 0 < stride)
    (hm : m = Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        m0 (outBase + 0 * stride) c0) (outBase + 1 * stride) c1) (outBase + 2 * stride) c2)
        (outBase + 3 * stride) c3) (outBase + 4 * stride) c4) (outBase + 5 * stride) c5)
        (outBase + 6 * stride) c6) (outBase + 7 * stride) c7) (outBase + 8 * stride) c8)
        (outBase + 9 * stride) c9) :
    (∀ d' : Fin 10, m (outBase + d'.val * stride) = match d'.val with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
      | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | _ => c9) ∧
    (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → m a = m0 a) := by
  refine ⟨fun d' => ?_, fun a ha => ?_⟩
  · fin_cases d' <;> update_simp [hm, hstride]
  · rw [hm]
    update_simp [ha ⟨0, by decide⟩, ha ⟨1, by decide⟩, ha ⟨2, by decide⟩, ha ⟨3, by decide⟩,
      ha ⟨4, by decide⟩, ha ⟨5, by decide⟩, ha ⟨6, by decide⟩, ha ⟨7, by decide⟩,
      ha ⟨8, by decide⟩, ha ⟨9, by decide⟩]

private theorem exec_leftSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride B : ℕ} {v : ℕ → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (hstride : 0 < stride) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (hxIn : x.regs rInAddr = inBase) (hxOut : x.regs rOutAddr = outBase)
    (hxSt : x.regs rStride = stride)
    (hmem : ∀ d < 7, x.mem (inBase + d * stride) = Signed.encode (v d)) :
    ∃ y, ExecWithin w leftSliceCode x y 250 ∧
      (∀ d' : Fin 10,
        y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d ∈ range 7, phiCoeff d'.val d * v d)) ∧
      (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = x.mem a) := by
  obtain ⟨z0, hz0, hz0m, sr0, hz0o⟩ := exec_load7_sliceRegs hw x hinB hxIn hxOut hxSt hmem
  obtain ⟨b0, hb0m, hb0o, sr_b0, k0⟩ := exec_slice_add_bump hw 0 rV0 rV3 z0 houtB
    (by decide) (by decide) hB (hvB 0 (by decide)) (hvB 3 (by decide)) sr0 hz0o sr0.v0 sr0.v3
  obtain ⟨b1, hb1m, hb1o, sr_b1, k1⟩ := exec_slice_add_bump hw 1 rV0 rV4 b0 houtB
    (by decide) (by decide) hB (hvB 0 (by decide)) (hvB 4 (by decide)) sr_b0 hb0o sr_b0.v0 sr_b0.v4
  obtain ⟨b2, hb2, hb2m, hb2o, hb2k⟩ :=
    exec_storeBump hw 2 rV0 b1 houtB (by decide) sr_b1.v0 hb1o sr_b1.st
  have sr_b2 := sr_b1.of_out hb2k
  obtain ⟨b3, hb3m, hb3o, sr_b3, k3⟩ := exec_slice_add_bump hw 3 rV1 rV5 b2 houtB
    (by decide) (by decide) hB (hvB 1 (by decide)) (hvB 5 (by decide)) sr_b2 hb2o sr_b2.v1 sr_b2.v5
  obtain ⟨b4, hb4m, hb4o, sr_b4, k4⟩ := exec_slice_add_bump hw 4 rV1 rV6 b3 houtB
    (by decide) (by decide) hB (hvB 1 (by decide)) (hvB 6 (by decide)) sr_b3 hb3o sr_b3.v1 sr_b3.v6
  obtain ⟨b5, hb5, hb5m, hb5o, hb5k⟩ :=
    exec_storeBump hw 5 rV1 b4 houtB (by decide) sr_b4.v1 hb4o sr_b4.st
  have sr_b5 := sr_b4.of_out hb5k
  obtain ⟨b6, hb6m, hb6o, sr_b6, k6⟩ := exec_slice_sub2_bump hw 6 rV2 rV3 rV5 b5 houtB
    (by decide) (by decide) (by decide) (by decide) hB (hvB 2 (by decide)) (hvB 3 (by decide))
    (hvB 5 (by decide)) sr_b5 hb5o sr_b5.v2 sr_b5.v3 sr_b5.v5
  obtain ⟨b7, hb7m, hb7o, sr_b7, k7⟩ := exec_slice_sub2_bump hw 7 rV2 rV4 rV6 b6 houtB
    (by decide) (by decide) (by decide) (by decide) hB (hvB 2 (by decide)) (hvB 4 (by decide))
    (hvB 6 (by decide)) sr_b6 hb6o sr_b6.v2 sr_b6.v4 sr_b6.v6
  obtain ⟨b8, hb8, hb8m, hb8o, hb8k⟩ :=
    exec_storeBump hw 8 rV2 b7 houtB (by decide) sr_b7.v2 hb7o sr_b7.st
  obtain ⟨b9, hb9, hb9m⟩ := exec_slice_negSum_final hw b8 hB hvB (sr_b7.of_out hb8k) hb8o
  have hspec := mem_update10_spec (m := b9.mem) hstride (by
    rw [hb9m, hb8m, hb7m, hb6m, hb5m, hb4m, hb3m, hb2m, hb1m, hb0m, hz0m])
  refine ⟨b9, ?_, fun d' => ?_, hspec.2⟩
  · unfold leftSliceCode
    exact (hz0.seq (k0 _ _ _ (k1 _ _ _ (hb2.seq (k3 _ _ _ (k4 _ _ _ (hb5.seq
      (k6 _ _ _ (k7 _ _ _ (hb8.seq hb9)))))))))).mono (by omega)
  · rw [hspec.1 d', phiStep_formula]; fin_cases d' <;> rfl

private theorem exec_rightSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride B : ℕ} {v : ℕ → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (hstride : 0 < stride) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (hxIn : x.regs rInAddr = inBase) (hxOut : x.regs rOutAddr = outBase)
    (hxSt : x.regs rStride = stride)
    (hmem : ∀ d < 7, x.mem (inBase + d * stride) = Signed.encode (v d)) :
    ∃ y, ExecWithin w rightSliceCode x y 250 ∧
      (∀ d' : Fin 10,
        y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d ∈ range 7, psiCoeff d'.val d * v d)) ∧
      (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = x.mem a) := by
  obtain ⟨z0, hz0, hz0m, sr0, hz0o⟩ := exec_load7_sliceRegs hw x hinB hxIn hxOut hxSt hmem
  obtain ⟨b0, hb0m, hb0o, sr_b0, k0⟩ := exec_slice_add_bump hw 0 rV0 rV3 z0 houtB
    (by decide) (by decide) hB (hvB 0 (by decide)) (hvB 3 (by decide)) sr0 hz0o sr0.v0 sr0.v3
  obtain ⟨b1, hb1m, hb1o, sr_b1, k1⟩ := exec_slice_add_bump hw 1 rV1 rV4 b0 houtB
    (by decide) (by decide) hB (hvB 1 (by decide)) (hvB 4 (by decide)) sr_b0 hb0o sr_b0.v1 sr_b0.v4
  obtain ⟨b2, hb2m, hb2o, sr_b2, k2⟩ := exec_slice_sub2_bump hw 2 rV2 rV3 rV4 b1 houtB
    (by decide) (by decide) (by decide) (by decide) hB (hvB 2 (by decide)) (hvB 3 (by decide))
    (hvB 4 (by decide)) sr_b1 hb1o sr_b1.v2 sr_b1.v3 sr_b1.v4
  obtain ⟨b3, hb3m, hb3o, sr_b3, k3⟩ := exec_slice_add_bump hw 3 rV0 rV5 b2 houtB
    (by decide) (by decide) hB (hvB 0 (by decide)) (hvB 5 (by decide)) sr_b2 hb2o sr_b2.v0 sr_b2.v5
  obtain ⟨b4, hb4m, hb4o, sr_b4, k4⟩ := exec_slice_add_bump hw 4 rV1 rV6 b3 houtB
    (by decide) (by decide) hB (hvB 1 (by decide)) (hvB 6 (by decide)) sr_b3 hb3o sr_b3.v1 sr_b3.v6
  obtain ⟨b5, hb5m, hb5o, sr_b5, k5⟩ := exec_slice_sub2_bump hw 5 rV2 rV5 rV6 b4 houtB
    (by decide) (by decide) (by decide) (by decide) hB (hvB 2 (by decide)) (hvB 5 (by decide))
    (hvB 6 (by decide)) sr_b4 hb4o sr_b4.v2 sr_b4.v5 sr_b4.v6
  obtain ⟨b6, hb6, hb6m, hb6o, hb6k⟩ :=
    exec_storeBump hw 6 rV0 b5 houtB (by decide) sr_b5.v0 hb5o sr_b5.st
  have sr_b6 := sr_b5.of_out hb6k
  obtain ⟨b7, hb7, hb7m, hb7o, hb7k⟩ :=
    exec_storeBump hw 7 rV1 b6 houtB (by decide) sr_b6.v1 hb6o sr_b6.st
  have sr_b7 := sr_b6.of_out hb7k
  obtain ⟨b8, hb8, hb8m, hb8o, hb8k⟩ :=
    exec_storeBump hw 8 rV2 b7 houtB (by decide) sr_b7.v2 hb7o sr_b7.st
  obtain ⟨b9, hb9, hb9m⟩ := exec_slice_add2_final hw b8 hB hvB (sr_b7.of_out hb8k) hb8o
  have hspec := mem_update10_spec (m := b9.mem) hstride (by
    rw [hb9m, hb8m, hb7m, hb6m, hb5m, hb4m, hb3m, hb2m, hb1m, hb0m, hz0m])
  refine ⟨b9, ?_, fun d' => ?_, hspec.2⟩
  · unfold rightSliceCode
    exact (hz0.seq (k0 _ _ _ (k1 _ _ _ (k2 _ _ _ (k3 _ _ _ (k4 _ _ _ (k5 _ _ _
      (hb6.seq (hb7.seq (hb8.seq hb9)))))))))).mono (by omega)
  · rw [hspec.1 d', psiStep_formula]; fin_cases d' <;> rfl

private theorem kron_stage_bounds {b c L t M0 W : ℕ} (hb0 : 0 < b) (hb : b ≤ 10) (hc : 0 < c)
    (ht : t < L) (hM0 : c ^ L * M0 ≤ W) :
    b ^ (L - (t + 1)) * 10 * 10 ^ t ≤ 10 ^ L ∧
    b ^ (L - (t + 1)) * 10 ^ t ≤ 10 ^ (L - 1) ∧
    c * (c ^ t * M0) ≤ W ∧
    b ^ (L - t) / b = b ^ (L - (t + 1)) := by
  have htot : b ^ (L - (t + 1)) * 10 * 10 ^ t ≤ 10 ^ L := by
    calc b ^ (L - (t + 1)) * 10 * 10 ^ t = b ^ (L - (t + 1)) * 10 ^ (t + 1) := by
          rw [Nat.pow_succ]; ring
      _ ≤ 10 ^ (L - (t + 1)) * 10 ^ (t + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have h10 : 10 * 10 ^ (L - 1) = 10 ^ L := mul_pow_sub_one (by omega) 10
  have hnh : b ^ (L - (t + 1)) * 10 ^ t ≤ 10 ^ (L - 1) := by
    have : 10 * (b ^ (L - (t + 1)) * 10 ^ t) ≤ 10 * 10 ^ (L - 1) := by rw [h10]; linarith [htot]
    omega
  have hB : c * (c ^ t * M0) ≤ W := by
    have h1 : c * (c ^ t * M0) = c ^ (t + 1) * M0 := by rw [Nat.pow_succ]; ring
    rw [h1]; exact (Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right hc ht)).trans hM0
  have hdiv : b ^ (L - t) / b = b ^ (L - (t + 1)) := by
    rw [show L - t = (L - (t + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ hb0]
  exact ⟨htot, hnh, hB, hdiv⟩

private theorem stage_time_le (L c : ℕ) :
    L * (c * 10 ^ L + 2) ≤ (c + 4) * (L + 1) * 10 ^ L := by
  have hpos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have h1 : L * (c * 10 ^ L + 2) ≤ L * ((c + 2) * 10 ^ L) :=
    Nat.mul_le_mul_left L (by nlinarith)
  have h2 : L * ((c + 2) * 10 ^ L) ≤ (L + 1) * ((c + 4) * 10 ^ L) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  linarith

/-- Shared per-block stride upper bound for `7 → 10` and `10 → 10` butterfly inner loops. -/
private theorem stride_block_hi_lt {hi numHi r stride lo lim : ℕ}
    (hr : 0 < r) (hhi : hi < numHi) (hlo : lo < stride) (htot : numHi * r * stride ≤ lim) :
    hi * r * stride + (r - 1) * stride + lo < lim := by
  have h1 : (hi + 1) * r * stride ≤ lim :=
    (Nat.mul_le_mul_right stride (Nat.mul_le_mul_right r hhi)).trans htot
  have h2 : (hi + 1) * r * stride = hi * r * stride + (r - 1) * stride + stride := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr) with ⟨r', rfl⟩
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

/-- Shared executor for `loadStridedAddr dst radixReg baseReg`. -/
private theorem exec_loadStridedAddr {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (dst radixReg baseReg : Fin 48)
    {hi radix stride lo base : ℕ} (x : Data 48)
    (hne1 : dst ≠ rStride) (hne2 : dst ≠ rLo) (hne3 : dst ≠ baseReg)
    (hstride_pos : 0 < stride)
    (hbound : base + (hi * radix * stride + lo) ≤ 16 * widthEnv f)
    (hxHi : x.regs rHi = hi) (hxRad : x.regs radixReg = radix)
    (hxSt : x.regs rStride = stride) (hxLo : x.regs rLo = lo)
    (hxBase : x.regs baseReg = base) :
    ∃ y, ExecWithin w (loadStridedAddr dst radixReg baseReg) x y 4 ∧
      y.mem = x.mem ∧ y.regs dst = base + (hi * radix * stride + lo) ∧
      ∀ r : Fin 48, r ≠ dst → y.regs r = x.regs r := by
  have hfit := fun u (hu : u ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hu
  have hhr : hi * radix ≤ hi * radix * stride := Nat.le_mul_of_pos_right _ hstride_pos
  unfold loadStridedAddr
  wram_exec* [hxHi, hxRad, hxSt, hxLo, hxBase, hne1, hne2, hne3,
    hfit (hi * radix) (by omega), hfit (hi * radix * stride) (by omega),
    hfit (hi * radix * stride + lo) (by omega),
    hfit (base + (hi * radix * stride + lo)) (by omega)]
  exact ⟨rfl, by wram_simp, fun r hr => by wram_simp [hr]⟩

/-- Shared executor for the 2-level `(rHi, rLo)` Kronecker butterfly loop `kronHiLoop loBody`. -/
private theorem exec_kronHiLoop {f : RectCallFrame} {w numHi stride Tbody : ℕ}
    (hw : rectButterflyWidth f ≤ w) (loBody : Code .standard 48)
    (Inv : ℕ → ℕ → (ℕ → ℕ) → Prop) (x : Data 48)
    (hnumHiW : numHi ≤ 10 ^ (10 * f.level)) (hstrideW : stride ≤ 10 ^ (10 * f.level))
    (hpres : loBody.Preserves rStride ∧ loBody.Preserves rNumHi ∧ loBody.Preserves rHi ∧
      loBody.Preserves rLo ∧ loBody.Preserves rC1)
    (hstep : ∀ (hi lo : ℕ) (s : Data 48), hi < numHi → lo < stride →
      Inv hi lo s.mem → s.regs rHi = hi → s.regs rLo = lo →
      (∀ r : Fin 48, loBody.Preserves r → r ≠ rHi → r ≠ rLo → s.regs r = x.regs r) →
      ∃ z, ExecWithin w loBody s z Tbody ∧ Inv hi (lo + 1) z.mem)
    (hroll : ∀ hi < numHi, ∀ mem, Inv hi stride mem → Inv (hi + 1) 0 mem)
    (hxHi : x.regs rHi = 0) (hxNH : x.regs rNumHi = numHi)
    (hxSt : x.regs rStride = stride) (hxC1 : x.regs rC1 = 1) (hInv0 : Inv 0 0 x.mem) :
    ∃ y, ExecWithin w (kronHiLoop loBody) x y (numHi * (stride * (Tbody + 3) + 6) + 2) ∧
      Inv numHi 0 y.mem ∧
      ∀ r : Fin 48, loBody.Preserves r → r ≠ rHi → r ≠ rLo → y.regs r = x.regs r := by
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hfit := fun u (hu : u ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hu
  have hpresLo : ∀ r, loBody.Preserves r → r ≠ rLo →
      (ram[⟪loBody⟫; rLo ← rLo + rC1] : Code .standard 48).Preserves r :=
    fun _ hr hne => ⟨hr, fun h => hne (Option.some.inj h).symm⟩
  have hpresHi : ∀ r, loBody.Preserves r → r ≠ rHi → r ≠ rLo →
      (ram[rLo ← #0; while rLo < rStride do [⟪loBody⟫; rLo ← rLo + rC1];
        rHi ← rHi + rC1] : Code .standard 48).Preserves r :=
    fun _ hr hneH hneL => ⟨fun h => hneL (Option.some.inj h).symm, hpresLo _ hr hneL,
      fun h => hneH (Option.some.inj h).symm⟩
  have hpresNH := hpresHi rNumHi hpres.2.1 (by decide) (by decide)
  have hpresSt := hpresLo rStride hpres.1 (by decide)
  unfold kronHiLoop
  wram_loop_count (fun hi s => Inv hi 0 s.mem) limit numHi cost (stride * (Tbody + 3) + 4)
    [hxNH, hxHi, hpresNH, Nat.zero_le, hInv0]
  · intro hi hhi v m hHi hInvHi
    have hsReg := fun r (hr : loBody.Preserves r) (hneH : r ≠ rHi) (hneL : r ≠ rLo) =>
      Data.havoc_regs_of_preserves (hpresHi r hr hneH hneL) x v m
    wram_exec* [fits_const hw (c := 0) (by decide)]
    wram_loop_count (fun lo s => Inv hi lo s.mem) limit stride cost (Tbody + 1)
      [hsReg rStride hpres.1 (by decide) (by decide), hxSt, hpresSt, Nat.zero_le, hInvHi]
    · intro lo hlo v1 m1 hLo hInvLo
      have hloReg := fun r (hr : loBody.Preserves r) (hneH : r ≠ rHi) (hneL : r ≠ rLo) =>
        (Data.havoc_regs_of_preserves (hpresLo r hr hneL) _ v1 m1).trans
          ((Data.set_regs_of_ne hneL 0).trans (hsReg r hr hneH hneL))
      have hloHi := (Data.havoc_regs_of_preserves (hpresLo rHi hpres.2.2.1 (by decide))
        _ v1 m1).trans ((Data.set_regs_of_ne (by decide : rHi ≠ rLo) 0).trans hHi)
      have hcall := hstep hi lo _ hhi hlo ((Data.havoc_mem _ _ _ _).symm ▸ hInvLo) hloHi hLo hloReg
      wram_call hcall framed with v2 m2 hInvNext
      have hzLo := (Data.havoc_regs_of_preserves hpres.2.2.2.1 _ v2 m2).trans hLo
      have hzC1 := (Data.havoc_regs_of_preserves hpres.2.2.2.2 _ v2 m2).trans
        ((hloReg rC1 hpres.2.2.2.2 (by decide) (by decide)).trans hxC1)
      wram_exec* [hzLo, hzC1, hfit (lo + 1) (by omega)]
      exact ⟨by wram_simp, by wram_simp; exact hInvNext⟩
    · intro v1 m1 _ hInvEnd
      have hzHi := (Data.havoc_regs_of_preserves (hpresLo rHi hpres.2.2.1 (by decide))
        _ v1 m1).trans ((Data.set_regs_of_ne (by decide : rHi ≠ rLo) 0).trans hHi)
      have hzC1 := (Data.havoc_regs_of_preserves (hpresLo rC1 hpres.2.2.2.2 (by decide))
        _ v1 m1).trans ((Data.set_regs_of_ne (by decide : rC1 ≠ rLo) 0).trans
          ((hsReg rC1 hpres.2.2.2.2 (by decide) (by decide)).trans hxC1))
      wram_exec* [hzHi, hzC1, hfit (hi + 1) (by omega)]
      exact ⟨by ring_nf; omega, by wram_simp; exact hroll hi hhi m1 hInvEnd⟩
  · intro v m _ hInvDone
    exact ⟨by ring_nf; omega, hInvDone, fun r hr hneH hneL =>
      Data.havoc_regs_of_preserves (hpresHi r hr hneH hneL) x v m⟩

/-- Shared executor for the 3-level `(rStage, rHi, rLo)` Kronecker butterfly loop
`kronStageLoop divReg loBody postHi`, shared by Phases 4–5 (`7 → 10`) and Phase 7 (`10 → 10`). -/
private theorem exec_kronStageLoop {f : RectCallFrame} {w radix Tbody Tpost Tstage : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hrad0 : 0 < radix) (hrad10 : radix ≤ 10)
    (divReg : Fin 48) (loBody postHi : Code .standard 48)
    (hTstage : Tbody + Tpost + 18 ≤ 10 * Tstage)
    (StageInv : ℕ → Data 48 → Prop) (MemInv : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop) (x : Data 48)
    (hLoPres33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → loBody.Preserves r)
    (hLoPresC : ∀ r ∈ ([rC1, rC3, divReg] : List (Fin 48)), loBody.Preserves r)
    (hPostPres : ∀ r ∈ ([rL, rStage, rStride, rNumHi, rC1, rC3, divReg] : List (Fin 48)),
      postHi.Preserves r)
    (hdivNe : divReg ≠ rNumHi ∧ divReg ≠ rHi ∧ divReg ≠ rLo ∧ divReg ≠ rStride ∧ divReg ≠ rStage)
    (hStageToMem : ∀ t < 10 * f.level, ∀ s, StageInv t s → MemInv t 0 0 s.mem)
    (hStep : ∀ (t hi lo : ℕ) (s0 s : Data 48), t < 10 * f.level →
      hi < radix ^ (10 * f.level - (t + 1)) → lo < 10 ^ t →
      StageInv t s0 → MemInv t hi lo s.mem → s.regs rHi = hi → s.regs rLo = lo →
      s.regs rStride = 10 ^ t →
      (∀ r : Fin 48, loBody.Preserves r → r ≠ rHi → r ≠ rLo → r ≠ rNumHi → s.regs r = s0.regs r) →
      (∀ r : Fin 48, loBody.Preserves r → postHi.Preserves r →
        r ∉ ([rNumHi, rHi, rLo, rStride, rStage] : List (Fin 48)) → s.regs r = x.regs r) →
      ∃ z, ExecWithin w loBody s z Tbody ∧ MemInv t hi (lo + 1) z.mem)
    (hRoll : ∀ t < 10 * f.level, ∀ hi < radix ^ (10 * f.level - (t + 1)), ∀ mem,
      MemInv t hi (10 ^ t) mem → MemInv t (hi + 1) 0 mem)
    (hPost : ∀ (t : ℕ) (s0 s1 : Data 48), t < 10 * f.level →
      StageInv t s0 → MemInv t (radix ^ (10 * f.level - (t + 1))) 0 s1.mem →
      (∀ r : Fin 48, loBody.Preserves r → r ≠ rHi → r ≠ rLo → r ≠ rNumHi → s1.regs r = s0.regs r) →
      ∃ s2, ExecWithin w postHi s1 s2 Tpost ∧ s2.mem = s1.mem ∧
        StageInv (t + 1) ((s2.set rStride (10 ^ (t + 1))).set rStage (t + 1)))
    (hxL : x.regs rL = 10 * f.level) (hxStg : x.regs rStage = 0)
    (hxStr : x.regs rStride = 1) (hxNH : x.regs rNumHi = radix ^ (10 * f.level))
    (hxC1 : x.regs rC1 = 1) (hxC3 : x.regs rC3 = 10) (hxDiv : x.regs divReg = radix)
    (hInv0 : StageInv 0 x) :
    ∃ y, ExecWithin w (kronStageLoop divReg loBody postHi) x y
        ((Tstage + 4) * (10 * f.level + 1) * 10 ^ (10 * f.level) + 2) ∧
      StageInv (10 * f.level) y ∧
      ∀ r : Fin 48, loBody.Preserves r → postHi.Preserves r →
        r ∉ ([rNumHi, rHi, rLo, rStride, rStage] : List (Fin 48)) → y.regs r = x.regs r := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit := fun u (hu : u ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hu
  have hpresBody : ∀ r : Fin 48, loBody.Preserves r → postHi.Preserves r →
      r ∉ ([rNumHi, rHi, rLo, rStride, rStage] : List (Fin 48)) →
      (ram[rNumHi ← rNumHi / divReg; rHi ← #0; ⟪kronHiLoop loBody⟫; ⟪postHi⟫;
        rStride ← rStride * rC3; rStage ← rStage + rC1] : Code .standard 48).Preserves r := by
    intro r hlo hpo hnot
    have hne : ∀ q ∈ ([rNumHi, rHi, rLo, rStride, rStage] : List (Fin 48)), some q ≠ some r :=
      fun q hq heq => hnot (Option.some.inj heq ▸ hq)
    exact ⟨hne rNumHi (by decide), hne rHi (by decide),
      ⟨hne rLo (by decide), ⟨hlo, hne rLo (by decide)⟩, hne rHi (by decide)⟩,
      hpo, hne rStride (by decide), hne rStage (by decide)⟩
  have hpresL := hpresBody rL (hLoPres33 rL (by decide) (by decide)) (hPostPres rL (by simp))
    (by decide)
  have hpresC1 := hpresBody rC1 (hLoPresC rC1 (by simp)) (hPostPres rC1 (by simp)) (by decide)
  have hpresC3 := hpresBody rC3 (hLoPresC rC3 (by simp)) (hPostPres rC3 (by simp)) (by decide)
  have hpresDiv := hpresBody divReg (hLoPresC divReg (by simp)) (hPostPres divReg (by simp)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact hdivNe)
  unfold kronStageLoop
  wram_loop_count (fun t s => StageInv t s ∧ s.regs rStride = 10 ^ t ∧
      s.regs rNumHi = radix ^ (L - t))
    limit L cost (Tstage * 10 ^ L)
    [hxL, hxStg, hpresL, Nat.zero_le, hInv0, hxStr, hxNH, Nat.pow_zero, Nat.sub_zero]
  · intro t htlt v m hStg ⟨hsInv, hsStr, hsNH⟩
    let stride := 10 ^ t
    let numHi := radix ^ (L - (t + 1))
    obtain ⟨_, hnh_stride, _, hnh_div⟩ :=
      kron_stage_bounds (b := radix) (c := 1) (M0 := 0) (W := 0) hrad0 hrad10 (by decide) htlt
        (by simp)
    have h10_sub : 10 * 10 ^ (L - 1) = 10 ^ L := mul_pow_sub_one (by omega) 10
    have hnh_le : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have hdiv_eq := (Data.havoc_regs_of_preserves hpresDiv x v m).trans hxDiv
    have hc1_eq := (Data.havoc_regs_of_preserves hpresC1 x v m).trans hxC1
    have hc3_eq := (Data.havoc_regs_of_preserves hpresC3 x v m).trans hxC3
    have hnh_le_10 : numHi ≤ 10 ^ L := by
      have : numHi * stride ≤ 10 ^ (L - 1) := hnh_stride
      omega
    wram_exec* [hsNH, hdiv_eq, Nat.ne_of_gt hrad0, hnh_div,
      hfit (radix ^ (L - (t + 1))) (by omega), fits_const hw (c := 0) (by decide)]
    wram_call (exec_kronHiLoop (Tbody := Tbody) hw loBody (MemInv t) _ hnh_le_10
        (Nat.pow_le_pow_right (by decide) htlt.le)
        ⟨hLoPres33 rStride (by decide) (by decide), hLoPres33 rNumHi (by decide) (by decide),
         hLoPres33 rHi (by decide) (by decide), hLoPres33 rLo (by decide) (by decide),
         hLoPresC rC1 (by simp)⟩
        (fun hi lo s hhi hlo hMI hsHi hsLo hsReg =>
          have hsReg0 : ∀ r, loBody.Preserves r → r ≠ rHi → r ≠ rLo → r ≠ rNumHi →
              s.regs r = (Data.havoc _ x v m).regs r := fun r hr hH hL hNH => by
            rw [hsReg r hr hH hL, Data.set_regs_of_ne hH, Data.set_regs_of_ne hNH]
          hStep t hi lo _ s htlt hhi hlo hsInv hMI hsHi hsLo
            ((hsReg0 rStride (hLoPres33 _ (by decide) (by decide))
              (by decide) (by decide) (by decide)).trans hsStr)
            hsReg0
            (fun r hlo' hpo' hnot => by
              have hnot' : r ≠ rNumHi ∧ r ≠ rHi ∧ r ≠ rLo ∧ r ≠ rStride ∧ r ≠ rStage := by
                simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hnot
              rw [hsReg0 r hlo' hnot'.2.1 hnot'.2.2.1 hnot'.1,
                Data.havoc_regs_of_preserves (hpresBody r hlo' hpo' hnot)]))
        (fun hi hhi mem hMI => hRoll t htlt hi hhi mem hMI)
        (by wram_simp) (by wram_simp; rfl) (by wram_simp [hsStr]) (by wram_simp [hc1_eq])
        (by simpa only [Data.set_mem] using hStageToMem t htlt _ hsInv))
      with z1 ⟨hz1MI, hz1reg⟩
    have hz1R0 : ∀ r, loBody.Preserves r → r ≠ rHi → r ≠ rLo → r ≠ rNumHi →
        z1.regs r = (Data.havoc _ x v m).regs r := fun r hr hH hL hNH => by
      rw [hz1reg r hr hH hL, Data.set_regs_of_ne hH, Data.set_regs_of_ne hNH]
    wram_call (hPost t _ z1 htlt hsInv hz1MI hz1R0) with z2 ⟨hz2m, hz2Inv⟩
    have hstepR := fun r hlo hpo hH hL hNH =>
      (ExecWithin.regs_eq ‹ExecWithin w postHi z1 z2 Tpost› hpo).trans (hz1R0 r hlo hH hL hNH)
    have hz2NH : z2.regs rNumHi = numHi := by
      rw [ExecWithin.regs_eq ‹ExecWithin w postHi z1 z2 Tpost› (hPostPres rNumHi (by simp)),
        hz1reg rNumHi (hLoPres33 rNumHi (by decide) (by decide)) (by decide) (by decide)]
      wram_simp
      rfl
    have hfstr10 : Fits w (stride * 10) := hfit _ (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 10) htlt
      rw [Nat.pow_succ] at this
      omega)
    wram_exec* [
      (hstepR rStride (hLoPres33 _ (by decide) (by decide)) (hPostPres _ (by simp))
        (by decide) (by decide) (by decide)).trans hsStr,
      (hstepR rC3 (hLoPresC _ (by simp)) (hPostPres _ (by simp))
        (by decide) (by decide) (by decide)).trans hc3_eq, hfstr10,
      (hstepR rStage (hLoPres33 _ (by decide) (by decide)) (hPostPres _ (by simp))
        (by decide) (by decide) (by decide)).trans hStg,
      (hstepR rC1 (hLoPresC _ (by simp)) (hPostPres _ (by simp))
        (by decide) (by decide) (by decide)).trans hc1_eq, hfit (t + 1) (by omega)]
    refine ⟨?_, by wram_simp, by simpa only [stride, ← Nat.pow_succ] using hz2Inv,
      by wram_simp [stride, ← Nat.pow_succ], by wram_simp [hz2NH]; rfl⟩
    have h1 : numHi * (stride * (Tbody + 3) + 6) ≤
        10 ^ (L - 1) * (Tbody + 3) + 10 ^ (L - 1) * 6 := by
      rw [mul_add, ← mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hnh_stride)
        (Nat.mul_le_mul_right _ (hnh_le.trans hnh_stride))
    have h2 : 1 ≤ 10 ^ (L - 1) := Nat.pow_pos (by decide)
    have h3 := Nat.mul_le_mul_right (10 ^ (L - 1)) hTstage
    rw [← h10_sub]
    dsimp only [stride] at h1
    nlinarith
  · intro v m _ ⟨hyInv, _, _⟩
    have hst := stage_time_le L Tstage
    exact ⟨by dsimp only [L] at hst ⊢; omega, hyInv,
      fun r hlo hpo hnot => Data.havoc_regs_of_preserves (hpresBody r hlo hpo hnot) x v m⟩

private theorem preserves_loadStridedAddr {dst radixReg baseReg r : Fin 48} (hne : r ≠ dst) :
    (loadStridedAddr dst radixReg baseReg).Preserves r :=
  have h : some dst ≠ some r := fun heq => hne (Option.some.inj heq).symm
  ⟨h, h, h, h⟩

private theorem set_regs_of_gt26 {r q : Fin 48} (hr : r.val ≤ 26) (hq : 26 < q.val)
    (x : Data 48) (v : ℕ) : (x.set q v).regs r = x.regs r :=
  Data.set_regs_of_ne (by rintro rfl; omega) v

/-- Shared session preservation across `exec_kronStageLoop` for Phases 4–5 and Phase 7. -/
private theorem holdsSession_of_kronStageLoop {f : RectCallFrame} {x y x0 : Data 48}
    {loBody postHi : Code .standard 48}
    (hs : HoldsSession f x)
    (hyReg : ∀ r : Fin 48, loBody.Preserves r → postHi.Preserves r →
      r ∉ ([rNumHi, rHi, rLo, rStride, rStage] : List (Fin 48)) → y.regs r = x0.regs r)
    (hlo33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → loBody.Preserves r)
    (hpo : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → postHi.Preserves r)
    (hpre : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → x0.regs r = x.regs r) :
    HoldsSession f y :=
  holdsSession_of_eq hs fun r hr1 hr2 => by
    have hnot : r ∉ ([rNumHi, rHi, rLo, rStride, rStage] : List (Fin 48)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hr2 (by decide))
    exact (hyReg r (hlo33 r hr1 (by omega)) (hpo r hr1 hr2) hnot).trans (hpre r hr1 hr2)

/-- Shared distinct-address lemma for strided `(hi, d, lo)` writes across Phases 4–5 and 7. -/
private theorem stride_addr_ne {base hi' d' lo' hi d'' lo t : ℕ}
    (hd' : d' < 10) (hd'' : d'' < 10) (hlo' : lo' < 10 ^ t) (hlo : lo < 10 ^ t)
    (hne : ¬(hi = hi' ∧ d'' = d' ∧ lo = lo')) :
    base + ((hi' * 10 + d') * 10 ^ t + lo') ≠ base + (hi * 10 * 10 ^ t + lo) + d'' * 10 ^ t :=
  fun heq => by
    have ⟨h1, h2, h3⟩ := stride_triple_inj hd' hd'' hlo' hlo
      (show (hi' * 10 + d') * 10 ^ t + lo' = (hi * 10 + d'') * 10 ^ t + lo by linarith)
    exact hne ⟨h1.symm, h2.symm, h3.symm⟩

/-- Shared per-step index, magnitude, and destination-footprint bounds for Phases 4–5 and 7. -/
private theorem kron_step_bounds {b c L t hi lo M0 W : ℕ} {coeff : ℕ → ℕ → ℤ} {a0 : ℕ → ℤ}
    (hb0 : 0 < b) (hb10 : b ≤ 10) (hc0 : 0 < c) (ht : t < L)
    (hhi : hi < b ^ (L - (t + 1))) (hlo : lo < 10 ^ t)
    (hRowL1 : ∀ r < 10, ∑ d ∈ range b, (coeff r d).natAbs ≤ c)
    (ha0B : ∀ idx < b ^ L, (a0 idx).natAbs ≤ M0) (hM0B : c ^ L * M0 ≤ W) :
    0 < 10 ^ t ∧
    b ^ (L - t) * 10 ^ t ≤ 10 ^ L ∧
    hi * b * 10 ^ t + (b - 1) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t ∧
    hi * 10 * 10 ^ t + 9 * 10 ^ t + lo < 10 ^ L ∧
    c * (c ^ t * M0) ≤ W ∧
    (∀ d < b, (hi * b + d) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t) ∧
    (∀ d < b, (lsbStages b 10 coeff t a0 ((hi * b + d) * 10 ^ t + lo)).natAbs ≤ c ^ t * M0) ∧
    (∀ base (d' : Fin 10),
      base + (hi * 10 * 10 ^ t + lo) + d'.val * 10 ^ t ∈ (Block.mk base (10 ^ L)).footprint) := by
  have hst : 0 < 10 ^ t := Nat.pow_pos (by decide)
  obtain ⟨htot_out, _, hB_le, _⟩ := kron_stage_bounds hb0 hb10 hc0 ht hM0B
  have htot_in : b ^ (L - t) * 10 ^ t ≤ 10 ^ L :=
    (Nat.mul_le_mul_right _ (pow_le_ten_pow_of_le hb0 hb10 le_rfl)).trans
      (by rw [← Nat.pow_add, Nat.sub_add_cancel ht.le])
  have hhi_in : hi * b * 10 ^ t + (b - 1) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t := by
    refine stride_block_hi_lt hb0 hhi hlo ?_
    rw [show b ^ (L - (t + 1)) * b = b ^ (L - t) by
      rw [show L - t = (L - (t + 1)) + 1 by omega, Nat.pow_succ]]
  have hhi10 : hi * 10 * 10 ^ t + 9 * 10 ^ t + lo < 10 ^ L :=
    stride_block_hi_lt (r := 10) (by decide) hhi hlo htot_out
  have hidx : ∀ d < b, (hi * b + d) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t := fun d hd => by
    have := Nat.mul_le_mul_right (10 ^ t) (show d ≤ b - 1 by omega)
    have : (hi * b + d) * 10 ^ t + lo = hi * b * 10 ^ t + d * 10 ^ t + lo := by ring
    omega
  refine ⟨hst, htot_in, hhi_in, hhi10, hB_le, hidx,
    fun d hd => lsbStages_natAbs_le b 10 coeff c hRowL1 L t a0 M0 ha0B ht.le _ (hidx d hd),
    fun base d' => by
      simp only [Block.mem_footprint, Block.Owns]
      have := Nat.mul_le_mul_right (10 ^ t) (show d'.val ≤ 9 by omega)
      omega⟩

private theorem exec_kron7to10Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (slice : Code .standard 48) (c : ℕ → ℕ → ℤ) (initSrc : Fin 48)
    (srcBase : ℕ) (a0 : ℕ → ℤ) (M0 : ℕ)
    (hRowL1 : ∀ t < 10, ∑ d ∈ range 7, (c t d).natAbs ≤ 3)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (hpres33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → slice.Preserves r)
    (hpresC : ∀ r ∈ ([rC1, rC2, rC3, rC4] : List (Fin 48)), slice.Preserves r)
    (hslice : ∀ (s : Data 48) (inBase outBase stride B : ℕ) (v : ℕ → ℤ),
      inBase + 6 * stride ≤ 16 * widthEnv f → outBase + 9 * stride ≤ 16 * widthEnv f →
      0 < stride → 3 * B ≤ widthEnv f → (∀ d < 7, (v d).natAbs ≤ B) →
      s.regs rInAddr = inBase → s.regs rOutAddr = outBase → s.regs rStride = stride →
      (∀ d < 7, s.mem (inBase + d * stride) = Signed.encode (v d)) →
      ∃ y, ExecWithin w slice s y 250 ∧
        (∀ d' : Fin 10, y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d ∈ range 7, c d'.val d * v d)) ∧
        (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = s.mem a))
    (x : Data 48) (hs : HoldsSession f x) (hinitSrc : x.regs initSrc = srcBase)
    (hsrcRange : srcBase + 10 ^ (10 * f.level) ≤ f.scratchPtr + 4 * 10 ^ (10 * f.level))
    (hdisjBuf1 : Disjoint (Block.mk srcBase (10 ^ (10 * f.level))).footprint
      (buf1Block f).footprint)
    (hxMem : ∀ idx < 7 ^ (10 * f.level), x.mem (srcBase + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w (kron7to10Code slice initSrc) x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧
      Modifies ((Block.mk srcBase (10 ^ (10 * f.level))).footprint ∪ (buf1Block f).footprint)
        x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (srcBase + idx) = Signed.encode (lsbStages 7 10 c (10 * f.level) a0 idx) := by
  set L := 10 * f.level
  set F := (Block.mk srcBase (10 ^ L)).footprint ∪ (buf1Block f).footprint
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  let srcOf : ℕ → ℕ := fun t => if t % 2 = 0 then srcBase else f.scratchPtr + 10 ^ L
  let dstOf : ℕ → ℕ := fun t => if t % 2 = 0 then f.scratchPtr + 10 ^ L else srcBase
  have hpresLo33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → (kron7to10LoBody slice).Preserves r :=
    fun r hr1 hr2 => ⟨preserves_loadStridedAddr (by rintro rfl; exact absurd hr2 (by decide)),
      preserves_loadStridedAddr (by rintro rfl; exact absurd hr2 (by decide)), hpres33 r hr1 hr2⟩
  have hpresLoC : ∀ r ∈ ([rC1, rC3, rC2] : List (Fin 48)), (kron7to10LoBody slice).Preserves r := by
    intro r hr
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr) with
      rfl | rfl | rfl <;>
      exact ⟨preserves_loadStridedAddr (by decide), preserves_loadStridedAddr (by decide),
        hpresC _ (by decide)⟩
  let StageInv (t : ℕ) (s : Data 48) : Prop :=
    Modifies F x.mem s.mem ∧ s.regs rSrc = srcOf t ∧ s.regs rDst = dstOf t ∧
    ∀ idx < 7 ^ (L - t) * 10 ^ t, s.mem (srcOf t + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)
  let MemInv (t hi lo : ℕ) (mem : ℕ → ℕ) : Prop :=
    Modifies F x.mem mem ∧
    (∀ idx < 7 ^ (L - t) * 10 ^ t,
      mem (srcOf t + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)) ∧
    (∀ hi' < 7 ^ (L - (t + 1)), ∀ d' < 10, ∀ lo' < 10 ^ t, hi' < hi ∨ (hi' = hi ∧ lo' < lo) →
      mem (dstOf t + ((hi' * 10 + d') * 10 ^ t + lo')) =
        Signed.encode (lsbStages 7 10 c (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo')))
  unfold kron7to10Code
  wram_exec* [hinitSrc, hs.rBuf1_eq, fits_const hw (c := 0) (by decide),
    fits_const hw (c := 1) (by decide), hs.rPow7_eq, fits_const hw (c := 7) (by decide),
    fits_const hw (c := 10) (by decide)]
  have hstage := exec_kronStageLoop (radix := 7) (Tbody := 258) (Tpost := 3) (Tstage := 36)
      hw (by decide) (by decide) rC2 (kron7to10LoBody slice)
      ram[rC4 ← rSrc; rSrc ← rDst; rDst ← rC4] (by decide) StageInv MemInv
      ((((((((x.set rSrc srcBase).set rDst (f.scratchPtr + 10 ^ (10 * f.level))).set
        rStage 0).set rStride 1).set rNumHi (7 ^ (10 * f.level))).set rC1 1).set
        rC2 7).set rC3 10)
      hpresLo33 hpresLoC (by decide) (by decide)
      (fun _ _ _ ⟨hmod, _, _, hM⟩ => ⟨hmod, hM, fun _ _ _ _ _ _ h => by omega⟩)
      (fun t hi lo s0 s htlt hhi hlo ⟨_, hs0Src, hs0Dst, _⟩ ⟨hmod1, hSrcM, hDstM⟩ hsHi hsLo
          hsSt hsReg0 hsRegX => by
        obtain ⟨hstride_pos, htot_in, hhi7, hhi10, hB_le, hidx7, hvB, hw_dst⟩ :=
          kron_step_bounds (L := L) (by decide) (by decide) (by decide) htlt hhi hlo hRowL1 ha0B
            hM0B
        have hbufs : srcOf t + 10 ^ L ≤ widthEnv f ∧ dstOf t + 10 ^ L ≤ widthEnv f ∧
            Disjoint (Block.mk (srcOf t) (10 ^ L)).footprint
              (Block.mk (dstOf t) (10 ^ L)).footprint ∧
            (Block.mk (dstOf t) (10 ^ L)).footprint ⊆ F := by
          dsimp only [srcOf, dstOf, F]
          split_ifs
          · exact ⟨by omega, by omega, hdisjBuf1, subset_union_right⟩
          · exact ⟨by omega, by omega, hdisjBuf1.symm, subset_union_left⟩
        unfold kron7to10LoBody
        refine WP.exists_execWithin ?_
        have h1 := exec_loadStridedAddr hw rInAddr rC2 rSrc (hi := hi) (radix := 7)
          (stride := 10 ^ t) (lo := lo) (base := srcOf t) s (by decide) (by decide) (by decide)
          hstride_pos (by omega) hsHi
          ((hsRegX rC2 (hpresLoC _ (by decide)) (by decide) (by decide)).trans (by wram_simp))
          hsSt hsLo ((hsReg0 rSrc (hpresLo33 _ (by decide) (by decide))
            (by decide) (by decide) (by decide)).trans hs0Src)
        wram_call h1 with z1 ⟨hz1m, hz1In, hz1k⟩
        have h2 := exec_loadStridedAddr hw rOutAddr rC3 rDst (hi := hi) (radix := 10)
          (stride := 10 ^ t) (lo := lo) (base := dstOf t) z1 (by decide) (by decide) (by decide)
          hstride_pos (by omega) (by rw [hz1k _ (by decide), hsHi])
          (by rw [hz1k _ (by decide)]
              exact (hsRegX rC3 (hpresLoC _ (by decide)) (by decide) (by decide)).trans
                (by wram_simp))
          (by rw [hz1k _ (by decide), hsSt]) (by rw [hz1k _ (by decide), hsLo])
          (by rw [hz1k _ (by decide), (hsReg0 rDst (hpresLo33 _ (by decide) (by decide))
                (by decide) (by decide) (by decide)).trans hs0Dst])
        wram_call h2 with z2 ⟨hz2m, hz2Out, hz2k⟩
        have h3 := hslice z2 (srcOf t + (hi * 7 * 10 ^ t + lo)) (dstOf t + (hi * 10 * 10 ^ t + lo))
          (10 ^ t) (3 ^ t * M0) (fun d => lsbStages 7 10 c t a0 ((hi * 7 + d) * 10 ^ t + lo))
          (by omega) (by omega) hstride_pos hB_le hvB
          (by rw [hz2k _ (by decide), hz1In]) hz2Out
          (by rw [hz2k _ (by decide), hz1k _ (by decide), hsSt])
          (fun d hd => by
            rw [hz2m, hz1m, show srcOf t + (hi * 7 * 10 ^ t + lo) + d * 10 ^ t =
              srcOf t + ((hi * 7 + d) * 10 ^ t + lo) by ring]
            exact hSrcM _ (hidx7 d hd))
        wram_call h3 with z3 ⟨hz3Out, hz3Fr⟩
        refine ⟨by omega, fun a ha => ?_, fun idx hidx => ?_,
          fun hi' hhi' d' hd' lo' hlo' hlex => ?_⟩
        · rw [hz3Fr a fun d' heq => ha (hbufs.2.2.2 (heq ▸ hw_dst (dstOf t) d')), hz2m, hz1m]
          exact hmod1 a ha
        · have hsin : srcOf t + idx ∈ (Block.mk (srcOf t) (10 ^ L)).footprint := by
            simp only [Block.mem_footprint, Block.Owns]
            exact ⟨Nat.le_add_right _ _, by omega⟩
          rw [hz3Fr (srcOf t + idx) fun d' heq =>
            disjoint_left.mp hbufs.2.2.1 hsin (heq.symm ▸ hw_dst (dstOf t) d'), hz2m, hz1m]
          exact hSrcM idx hidx
        · by_cases heq : hi = hi' ∧ lo = lo'
          · rcases heq with ⟨rfl, rfl⟩
            rw [show dstOf t + ((hi * 10 + d') * 10 ^ t + lo) =
              dstOf t + (hi * 10 * 10 ^ t + lo) + d' * 10 ^ t by ring, hz3Out ⟨d', hd'⟩]
            exact congrArg Signed.encode (lsbStage_at_triple c _ t hi d' lo hd' hlo).symm
          · rw [hz3Fr _ fun d'' => stride_addr_ne hd' d''.isLt hlo' hlo (fun h => heq ⟨h.1, h.2.2⟩),
              hz2m, hz1m]
            exact hDstM hi' hhi' d' hd' lo' hlo' (by omega))
      (fun _ _ _ _ _ ⟨hm1, hsm1, hdm1⟩ =>
        ⟨hm1, hsm1, fun hi' hhi' d' hd' lo' hlo' hlex => hdm1 hi' hhi' d' hd' lo' hlo' (by omega)⟩)
      (fun t s0 s1 htlt ⟨_, hs0Src, hs0Dst, _⟩ ⟨hz1mod, _, hz1DstM⟩ hs1R0 => by
        have hswap : dstOf t = srcOf (t + 1) ∧ srcOf t = dstOf (t + 1) := by
          dsimp only [srcOf, dstOf]
          split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
        wram_exec [(hs1R0 rSrc (hpresLo33 _ (by decide) (by decide))
            (by decide) (by decide) (by decide)).trans hs0Src,
          (hs1R0 rDst (hpresLo33 _ (by decide) (by decide))
            (by decide) (by decide) (by decide)).trans hs0Dst]
        refine ⟨rfl, hz1mod, by wram_simp [hswap.1], by wram_simp [hswap.2], fun idx hidx => ?_⟩
        rw [Data.set_mem, Data.set_mem, Data.set_mem, Data.set_mem, Data.set_mem, ← hswap.1]
        have hidx' : idx < 7 ^ (L - (t + 1)) * 10 * 10 ^ t := by
          have : 7 ^ (L - (t + 1)) * 10 ^ (t + 1) = 7 ^ (L - (t + 1)) * 10 * 10 ^ t := by
            rw [Nat.pow_succ]; ring
          omega
        obtain ⟨hi', d', lo', hhi', hd', hlo', rfl⟩ :=
          idx_decomp_ten (Nat.pow_pos (by decide)) hidx'
        exact hz1DstM hi' hhi' d' hd' lo' hlo' (Or.inl hhi'))
      (by wram_simp [hs.rL_eq]) (by wram_simp) (by wram_simp) (by wram_simp [L]) (by wram_simp)
      (by wram_simp) (by wram_simp)
      ⟨Modifies.refl _ _, by wram_simp [srcOf], by wram_simp [dstOf, L], fun idx hidx => by
        simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one] at hidx
        simp only [srcOf, Nat.zero_mod, ↓reduceIte, lsbStages]
        exact hxMem idx hidx⟩
  wram_call hstage with y ⟨⟨hymod, _, _, hyMem⟩, hyReg⟩
  have hLeven : srcOf L = srcBase := by
    simp only [srcOf, L, show 10 * f.level % 2 = 0 by omega, ↓reduceIte]
  refine ⟨by dsimp only [L]; ring_nf; omega,
    holdsSession_of_kronStageLoop hs hyReg hpresLo33 (by decide)
      (fun _ _ hr2 => by repeat rw [set_regs_of_gt26 hr2 (by decide)]),
    hymod, fun idx hidx => hLeven ▸ hyMem idx (by
      dsimp only [L] at hidx ⊢
      simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)⟩

theorem exec_phase4LeftButterflyCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (x : Data 48) (hs : HoldsSession f x)
    (hxMem : ∀ idx < 7 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w phase4LeftButterflyCode x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies ((buf0Block f).footprint ∪ (buf1Block f).footprint) x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level), y.mem (f.scratchPtr + idx) =
        Signed.encode (lsbStages 7 10 phiCoeff (10 * f.level) a0 idx) :=
  exec_kron7to10Code hw leftSliceCode phiCoeff rBuf0 f.scratchPtr a0 M0
    (fun t _ => phiCoeff_rowL1 t) ha0B hM0B
    preserves_leftSliceCode preserves_leftSliceCode_consts
    (fun s _ _ _ _ _ hi ho hst hB hvB hI hO hS hm =>
      exec_leftSliceCode hw s hi ho hst hB hvB hI hO hS hm)
    x hs hs.rBuf0_eq (by omega)
    (Finset.disjoint_left.mpr fun _ ha hb => by
      simp only [Block.mem_footprint, Block.Owns, buf1Block] at ha hb; omega)
    hxMem

theorem exec_phase5RightButterflyCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (x : Data 48) (hs : HoldsSession f x)
    (hxMem : ∀ idx < 7 ^ (10 * f.level),
      x.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w phase5RightButterflyCode x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies ((buf2Block f).footprint ∪ (buf1Block f).footprint) x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) =
          Signed.encode (lsbStages 7 10 psiCoeff (10 * f.level) a0 idx) :=
  exec_kron7to10Code hw rightSliceCode psiCoeff rBuf2
    (f.scratchPtr + 2 * 10 ^ (10 * f.level)) a0 M0 (fun t _ => psiCoeff_rowL1 t) ha0B hM0B
    preserves_rightSliceCode preserves_rightSliceCode_consts
    (fun s _ _ _ _ _ hi ho hst hB hvB hI hO hS hm =>
      exec_rightSliceCode hw s hi ho hst hB hvB hI hO hS hm)
    x hs hs.rBuf2_eq (by omega)
    (Finset.disjoint_left.mpr fun _ ha hb => by
      simp only [Block.mem_footprint, Block.Owns, buf1Block] at ha hb; omega)
    hxMem

/-! ### Phase 6: Pointwise signed multiplication -/

theorem exec_phase6PointwiseMulCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (x : Data 48) (hs : HoldsSession f x)
    (a b : ℕ → ℤ) (Ba Bb : ℕ)
    (haB : ∀ idx < 10 ^ (10 * f.level), (a idx).natAbs ≤ Ba)
    (hbB : ∀ idx < 10 ^ (10 * f.level), (b idx).natAbs ≤ Bb)
    (hBaW : Ba ≤ widthEnv f) (hBbW : Bb ≤ widthEnv f) (hProdW : Ba * Bb ≤ widthEnv f)
    (hMemA : ∀ idx < 10 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a idx))
    (hMemB : ∀ idx < 10 ^ (10 * f.level),
      x.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (b idx)) :
    ∃ y, ExecWithin w phase6PointwiseMulCode x y (30 * 10 ^ (10 * f.level) + 12) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) = Signed.encode (a idx * b idx) := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  unfold phase6PointwiseMulCode
  wram_exec* [fits_const hw (c := 0) (by decide), fits_const hw (c := 1) (by decide)]
  wram_loop_count (fun idx s => Modifies (buf0Block f).footprint x.mem s.mem ∧
      (∀ j < idx, s.mem (f.scratchPtr + j) = Signed.encode (a j * b j)) ∧
      (∀ j, idx ≤ j → j < 10 ^ L → s.mem (f.scratchPtr + j) = Signed.encode (a j)))
    limit (10 ^ L) cost 23 [hs.rPow10_eq, Nat.zero_le, Modifies.refl]
  · exact fun j _ hj => hMemA j hj
  · intro idx hidxlt v m hI ⟨hmod, hdone, hrem⟩
    have hbuf0_mem : f.scratchPtr + idx ∈ (buf0Block f).footprint := by
      simp only [Block.mem_footprint, Block.Owns, buf0Block]; dsimp only [L] at hidxlt; omega
    have hnot_buf0 : f.scratchPtr + 2 * 10 ^ L + idx ∉ (buf0Block f).footprint := by
      simp only [Block.mem_footprint, Block.Owns, buf0Block]; dsimp only [L]; omega
    have hmB : m (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (b idx) :=
      (hmod _ hnot_buf0).trans (hMemB idx hidxlt)
    have habW : (a idx * b idx).natAbs ≤ widthEnv f :=
      Int.natAbs_mul (a idx) (b idx) ▸
        (Nat.mul_le_mul (haB idx hidxlt) (hbB idx hidxlt)).trans hProdW
    wram_exec* [hs.rBuf0_eq, hI, hfit (f.scratchPtr + idx) (by omega), hrem idx le_rfl hidxlt,
      hs.rBuf2_eq,
      hfit (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) (by dsimp only [L] at *; omega), hmB]
    wram_call (exec_signedMul hw (dst := rAcc) (by decide)
        ((haB idx hidxlt).trans hBaW) ((hbB idx hidxlt).trans hBbW) habW _
        (by wram_simp) (by wram_simp))
      framed with v1 m1 ⟨hz1r, hz1m, _⟩
    wram_exec* [hz1r, hI, hfit (idx + 1) (by omega)]
    refine ⟨by wram_simp, fun addr haddr => ?_, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · have hne : addr ≠ f.scratchPtr + idx := fun heq => haddr (heq ▸ hbuf0_mem)
      wram_simp [hne, hz1m]; exact hmod addr haddr
    · by_cases hjeq : j = idx
      · subst hjeq; wram_simp
      · have hne : f.scratchPtr + j ≠ f.scratchPtr + idx := by omega
        wram_simp [hne, hz1m]; exact hdone j (by omega)
    · have hne : f.scratchPtr + j ≠ f.scratchPtr + idx := by omega
      wram_simp [hne, hz1m]; exact hrem j (by omega) hj2
  · intro v m _ ⟨hmod, hdone, _⟩
    exact ⟨by omega, by regs_frame, hmod, hdone⟩

/-! ### Phase 7: In-place `10 → 10` output Kronecker butterfly -/

private def partialSum (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => v 0
  | n + 1 => partialSum v n + v (n + 1)

private theorem partialSum_natAbs_le (v : ℕ → ℤ) (B : ℕ) (hv : ∀ t < 10, (v t).natAbs ≤ B)
    (n : ℕ) (hn : n < 10) : (partialSum v n).natAbs ≤ (n + 1) * B := by
  induction n with
  | zero => simp only [partialSum, Nat.zero_add, Nat.one_mul]; exact hv 0 (by decide)
  | succ n ih =>
    have h1 := Int.natAbs_add_le (partialSum v n) (v (n + 1))
    have h2 := ih (by omega)
    have h3 := hv (n + 1) hn
    have : (n + 1 + 1) * B = (n + 1) * B + B := by ring
    dsimp only [partialSum]
    omega

private theorem exec_outAddStep {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {base stride step : ℕ} {acc val : ℤ} (z : Data 48)
    (hbound : base + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (haccB : acc.natAbs ≤ widthEnv f) (hvalB : val.natAbs ≤ widthEnv f)
    (hzIn : z.regs rInAddr = base + step * stride) (hzSt : z.regs rStride = stride)
    (hzAcc : z.regs rAcc = Signed.encode acc)
    (hzMem : z.mem (base + (step + 1) * stride) = Signed.encode val) :
    ∃ z', ExecWithin w outAddStep z z' 20 ∧ z'.mem = z.mem ∧
      z'.regs rInAddr = base + (step + 1) * stride ∧ z'.regs rStride = stride ∧
      z'.regs rAcc = Signed.encode (acc + val) := by
  have hnext : base + step * stride + stride = base + (step + 1) * stride := by ring
  have hf : Fits w (base + step * stride + stride) := fits_of_le_widthEnv hw (by
    stride_omega [hbound, hstep])
  unfold outAddStep
  wram_exec* [hzIn, hzSt, hf, hnext, hzMem]
  wram_call (exec_signedAdd hw (dst := rAcc) (by decide) haccB hvalB _
      (by wram_simp [hzAcc]) (by wram_simp))
    with z' ⟨hz'r, hz'm, hz'k⟩
  exact ⟨by omega, hz'm, by rw [hz'k _ (by decide) (by decide)]; wram_simp,
    by rw [hz'k _ (by decide) (by decide)]; wram_simp [hzSt], hz'r⟩

private theorem exec_repeatOutAddStep {f : RectCallFrame} {w base stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : ℕ → ℤ}
    (hbound : base + 9 * stride ≤ 16 * widthEnv f) (hB : 10 * B ≤ widthEnv f)
    (hvB : ∀ t < 10, (v t).natAbs ≤ B) :
    ∀ (m step : ℕ) (z : Data 48), step + m < 9 →
      z.regs rInAddr = base + step * stride → z.regs rStride = stride →
      z.regs rAcc = Signed.encode (partialSum v step) →
      (∀ t < 10, z.mem (base + t * stride) = Signed.encode (v t)) →
      ∃ z', ExecWithin w (repeatCode outAddStep m) z z' ((m + 1) * 20) ∧
        z'.mem = z.mem ∧ z'.regs rInAddr = base + (step + m + 1) * stride ∧
        z'.regs rStride = stride ∧
        z'.regs rAcc = Signed.encode (partialSum v (step + m + 1)) := by
  intro m
  induction m with
  | zero =>
    intro step z hlt hzIn hzSt hzAcc hmem
    have haccB : (partialSum v step).natAbs ≤ widthEnv f :=
      (partialSum_natAbs_le v B hvB step (by omega)).trans
        ((Nat.mul_le_mul_right B (by omega)).trans hB)
    have hvW : (v (step + 1)).natAbs ≤ widthEnv f := (hvB (step + 1) (by omega)).trans (by omega)
    exact exec_outAddStep hw z hbound hlt haccB hvW hzIn hzSt hzAcc (hmem (step + 1) (by omega))
  | succ m ih =>
    intro step z hlt hzIn hzSt hzAcc hmem
    have haccB : (partialSum v step).natAbs ≤ widthEnv f :=
      (partialSum_natAbs_le v B hvB step (by omega)).trans
        ((Nat.mul_le_mul_right B (by omega)).trans hB)
    have hvW : (v (step + 1)).natAbs ≤ widthEnv f := (hvB (step + 1) (by omega)).trans (by omega)
    obtain ⟨z1, hz1, hz1m, hz1i, hz1s, hz1a⟩ :=
      exec_outAddStep hw z hbound (by omega) haccB hvW hzIn hzSt hzAcc (hmem (step + 1) (by omega))
    obtain ⟨z2, hz2, hz2m, hz2i, hz2s, hz2a⟩ :=
      ih (step + 1) z1 (by omega) hz1i hz1s hz1a (fun t ht => hz1m.symm ▸ hmem t ht)
    refine ⟨z2, (hz1.seq hz2).mono (by omega), hz2m.trans hz1m, ?_, hz2s, ?_⟩
    · simpa only [show step + 1 + m + 1 = step + (m + 1) + 1 by omega] using hz2i
    · simpa only [show step + 1 + m + 1 = step + (m + 1) + 1 by omega] using hz2a

private theorem exec_outSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {base stride B : ℕ} {v : ℕ → ℤ}
    (hbound : base + 9 * stride ≤ 16 * widthEnv f)
    (hB : 10 * B ≤ widthEnv f) (hvB : ∀ t < 10, (v t).natAbs ≤ B)
    (hxIn : x.regs rInAddr = base) (hxSt : x.regs rStride = stride)
    (hmem : ∀ t < 10, x.mem (base + t * stride) = Signed.encode (v t)) :
    ∃ y, ExecWithin w outSliceCode x y 186 ∧
      y.mem = Function.update x.mem (base + 9 * stride)
        (Signed.encode (∑ t ∈ range 10, chiCoeff 9 t * v t)) := by
  have hm0 : x.mem base = Signed.encode (v 0) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using hmem 0 (by decide)
  unfold outSliceCode
  wram_exec* [hxIn, hm0]
  wram_call (exec_repeatOutAddStep hw hbound hB hvB 8 0 _ (by decide)
    (by wram_simp [hxIn]; ring) (by wram_simp [hxSt]) (by wram_simp [partialSum]) hmem)
    with z1 ⟨hz1m, hz1i, _, hz1a⟩
  wram_exec* [hz1i, hz1a]
  rw [Data.write_mem, hz1m, chiStep_formula v ⟨9, by decide⟩]
  rfl

private theorem preserves_phase7OutLoBody :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → phase7OutLoBody.Preserves r := by decide

private theorem preserves_phase7OutLoBody_consts :
    ∀ r ∈ ([rC1, rC3, rC3] : List (Fin 48)), phase7OutLoBody.Preserves r := by decide

theorem exec_phase7OutButterflyCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (x : Data 48) (hs : HoldsSession f x)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ idx < 10 ^ (10 * f.level), (a0 idx).natAbs ≤ M0)
    (hM0B : 10 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (hxMem : ∀ idx < 10 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w phase7OutButterflyCode x y
        (26 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) =
          Signed.encode (lsbStages 10 10 chiCoeff (10 * f.level) a0 idx) := by
  set L := 10 * f.level
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  let StageInv (t : ℕ) (s : Data 48) : Prop :=
    Modifies (buf0Block f).footprint x.mem s.mem ∧
    ∀ idx < 10 ^ L, s.mem (f.scratchPtr + idx) = Signed.encode (lsbStages 10 10 chiCoeff t a0 idx)
  let MemInv (t hi lo : ℕ) (mem : ℕ → ℕ) : Prop :=
    Modifies (buf0Block f).footprint x.mem mem ∧
    ∀ hi' < 10 ^ (L - (t + 1)), ∀ d' < 10, ∀ lo' < 10 ^ t,
      mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) = Signed.encode
        (lsbStages 10 10 chiCoeff (if hi' < hi ∨ (hi' = hi ∧ lo' < lo) then t + 1 else t) a0
          ((hi' * 10 + d') * 10 ^ t + lo'))
  have htot : ∀ t < L, 10 ^ (L - (t + 1)) * 10 * 10 ^ t = 10 ^ L := fun t ht => by
    rw [show 10 ^ (L - (t + 1)) * 10 * 10 ^ t = 10 ^ (L - (t + 1)) * 10 ^ (t + 1) by
      rw [Nat.pow_succ]; ring, ← Nat.pow_add, Nat.sub_add_cancel ht]
  unfold phase7OutButterflyCode
  wram_exec* [fits_const hw (c := 0) (by decide), fits_const hw (c := 1) (by decide),
    hs.rPow10_eq, fits_const hw (c := 10) (by decide)]
  have hstage := exec_kronStageLoop (radix := 10) (Tbody := 190) (Tpost := 0) (Tstage := 22)
      hw (by decide) (by decide) rC3 phase7OutLoBody .skip (by decide) StageInv MemInv
      (((((x.set rStage 0).set rStride 1).set rNumHi (10 ^ (10 * f.level))).set rC1 1).set rC3 10)
      preserves_phase7OutLoBody preserves_phase7OutLoBody_consts (by decide) (by decide)
      (fun t htlt s ⟨hmod, hsMem⟩ => ⟨hmod, fun hi' hhi' d' hd' lo' hlo' => by
        rw [ite_eq_right (by omega)]
        exact hsMem _ (by
          have := Nat.mul_le_mul_right (10 ^ t) (show hi' * 10 + d' + 1 ≤ 10 ^ (L - (t + 1)) * 10 by
            omega)
          rw [htot t htlt] at this
          nlinarith)⟩)
      (fun t hi lo _ s htlt hhi hlo _ ⟨hmod1, hMem1⟩ hsHi hsLo hsSt _ hsRegX => by
        obtain ⟨hstride_pos, _, _, hhi10, hB_le, _, hvB, hw_dst⟩ :=
          kron_step_bounds (L := L) (by decide) (by decide) (by decide) htlt hhi hlo
            (fun r _ => chiCoeff_rowL1 r) ha0B hM0B
        unfold phase7OutLoBody
        refine WP.exists_execWithin ?_
        have h1 := exec_loadStridedAddr hw rInAddr rC3 rBuf0 (hi := hi) (radix := 10)
          (stride := 10 ^ t) (lo := lo) (base := f.scratchPtr) s (by decide) (by decide) (by decide)
          hstride_pos (by omega) hsHi
          ((hsRegX rC3 (preserves_phase7OutLoBody_consts _ (by decide))
            (by decide) (by decide)).trans (by wram_simp))
          hsSt hsLo ((hsRegX rBuf0 (preserves_phase7OutLoBody _ (by decide) (by decide))
            (by decide) (by decide)).trans (by wram_simp [hs.rBuf0_eq]))
        wram_call h1 with z1 ⟨hz1m, hz1In, hz1k⟩
        have h2 := exec_outSliceCode hw z1 (base := f.scratchPtr + (hi * 10 * 10 ^ t + lo))
          (stride := 10 ^ t) (B := 10 ^ t * M0)
          (v := fun d => lsbStages 10 10 chiCoeff t a0 ((hi * 10 + d) * 10 ^ t + lo))
          (by omega) hB_le hvB hz1In (by rw [hz1k _ (by decide), hsSt])
          (fun d hd => by
            rw [hz1m, show f.scratchPtr + (hi * 10 * 10 ^ t + lo) + d * 10 ^ t =
              f.scratchPtr + ((hi * 10 + d) * 10 ^ t + lo) by ring]
            have hm := hMem1 hi hhi d hd lo hlo
            rwa [ite_eq_right (by omega)] at hm)
        wram_call h2 with z2 hz2m
        refine ⟨by omega, fun a ha => ?_, fun hi' hhi' d' hd' lo' hlo' => ?_⟩
        · have hne : a ≠ f.scratchPtr + (hi * 10 * 10 ^ t + lo) + 9 * 10 ^ t :=
            fun h => ha (h ▸ hw_dst f.scratchPtr ⟨9, by decide⟩)
          rw [hz2m, Function.update_of_ne hne, hz1m]
          exact hmod1 a ha
        · by_cases heq : hi = hi' ∧ lo = lo'
          · rcases heq with ⟨rfl, rfl⟩
            by_cases hd9 : d' = 9
            · rcases hd9 with rfl
              rw [show f.scratchPtr + ((hi * 10 + 9) * 10 ^ t + lo) =
                f.scratchPtr + (hi * 10 * 10 ^ t + lo) + 9 * 10 ^ t by ring,
                hz2m, Function.update_self, ite_eq_left (by omega)]
              exact congrArg Signed.encode
                (lsbStage_at_triple chiCoeff _ t hi 9 lo (by decide) hlo).symm
            · have hne := stride_addr_ne (base := f.scratchPtr) (hi := hi) (hi' := hi)
                hd' (by decide : 9 < 10) hlo hlo (fun h => hd9 h.2.1.symm)
              rw [hz2m, Function.update_of_ne hne, hz1m, ite_eq_left (by omega)]
              have hlt9 : lsbStages 10 10 chiCoeff (t + 1) a0 ((hi * 10 + d') * 10 ^ t + lo) =
                  lsbStages 10 10 chiCoeff t a0 ((hi * 10 + d') * 10 ^ t + lo) := by
                rw [lsbStages, lsbStage_at_triple chiCoeff _ t hi d' lo hd' hlo]
                simpa only [show d' < 9 by omega, ↓reduceIte] using
                  chiStep_formula (fun d => lsbStages 10 10 chiCoeff t a0
                    ((hi * 10 + d) * 10 ^ t + lo)) ⟨d', hd'⟩
              rw [hlt9]
              have hm := hMem1 hi hhi d' hd' lo hlo
              rwa [ite_eq_right (by omega)] at hm
          · have hne := stride_addr_ne (base := f.scratchPtr) hd' (by decide : 9 < 10) hlo' hlo
              (fun h => heq ⟨h.1, h.2.2⟩)
            rw [hz2m, Function.update_of_ne hne, hz1m]
            simpa only [show (hi' < hi ∨ (hi' = hi ∧ lo' < lo + 1)) ↔
              (hi' < hi ∨ (hi' = hi ∧ lo' < lo)) by omega] using hMem1 hi' hhi' d' hd' lo' hlo')
      (fun t _ hi _ mem ⟨hm1, hdm1⟩ =>
        ⟨hm1, fun hi' hhi' d' hd' lo' hlo' => by
          simpa only [show (hi' < hi + 1 ∨ (hi' = hi + 1 ∧ lo' < 0)) ↔
            (hi' < hi ∨ (hi' = hi ∧ lo' < 10 ^ t)) by omega] using hdm1 hi' hhi' d' hd' lo' hlo'⟩)
      (fun t _ s1 htlt _ ⟨hz1mod, hz1Done⟩ _ =>
        ⟨s1, ⟨0, le_rfl, .skip⟩, rfl, hz1mod, fun idx hidx => by
          obtain ⟨hi', d', lo', hhi', hd', hlo', rfl⟩ :=
            idx_decomp_ten (Nat.pow_pos (by decide)) ((htot t htlt).symm ▸ hidx)
          have hm := hz1Done hi' hhi' d' hd' lo' hlo'
          rw [ite_eq_left (Or.inl hhi')] at hm
          simpa only [Data.set_mem] using hm⟩)
      (by wram_simp [hs.rL_eq]) (by wram_simp) (by wram_simp) (by wram_simp [L]) (by wram_simp)
      (by wram_simp) (by wram_simp)
      ⟨Modifies.refl _ _, fun idx hidx => by
        simpa only [Data.set_mem, lsbStages] using hxMem idx hidx⟩
  wram_call hstage with y ⟨⟨hymod, hyMem⟩, hyReg⟩
  exact ⟨by dsimp only [L]; ring_nf; omega,
    holdsSession_of_kronStageLoop hs hyReg preserves_phase7OutLoBody (by decide)
      (fun _ _ hr2 => by repeat rw [set_regs_of_gt26 hr2 (by decide)]),
    hymod, hyMem⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal
