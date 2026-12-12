/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Program
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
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

private theorem ten_pow_pred_mul_ten {L : ℕ} (hL : 0 < L) : 10 * 10 ^ (L - 1) = 10 ^ L := by
  have hsub : L = (L - 1) + 1 := by omega
  calc 10 * 10 ^ (L - 1) = 10 ^ (L - 1) * 10 := by ring
    _ = 10 ^ ((L - 1) + 1) := (Nat.pow_succ 10 (L - 1)).symm
    _ = 10 ^ L := by rw [← hsub]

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
  have h10 : 10 * 10 ^ (L - 1) = 10 ^ L := ten_pow_pred_mul_ten (by omega)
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

/-- Loop invariant for one `7 → 10` inner `lo` loop at stage `t`, block `hi`. -/
private def Kron7LoInv (f : RectCallFrame) (c : ℕ → ℕ → ℤ) (srcCur dstCur : ℕ) (a0 : ℕ → ℤ)
    (t hi : ℕ) (F : Finset ℕ) (mem0 : ℕ → ℕ) (lo : ℕ) (st : Data 48) : Prop :=
  HoldsSession f st ∧ Modifies F mem0 st.mem ∧
  st.regs rStage = t ∧ st.regs rStride = 10 ^ t ∧
  st.regs rNumHi = 7 ^ (10 * f.level - (t + 1)) ∧ st.regs rHi = hi ∧
  st.regs rSrc = srcCur ∧ st.regs rDst = dstCur ∧
  st.regs rC1 = 1 ∧ st.regs rC2 = 7 ∧ st.regs rC3 = 10 ∧
  (∀ idx < 7 ^ (10 * f.level - t) * 10 ^ t,
    st.mem (srcCur + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)) ∧
  (∀ hi' < hi, ∀ d' < 10, ∀ lo' < 10 ^ t,
    st.mem (dstCur + ((hi' * 10 + d') * 10 ^ t + lo')) =
      Signed.encode (lsbStages 7 10 c (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo'))) ∧
  (∀ d' < 10, ∀ lo' < lo,
    st.mem (dstCur + ((hi * 10 + d') * 10 ^ t + lo')) =
      Signed.encode (lsbStages 7 10 c (t + 1) a0 ((hi * 10 + d') * 10 ^ t + lo')))

private theorem exec_kron7to10LoStep {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (slice : Code .standard 48) (c : ℕ → ℕ → ℤ) (srcCur dstCur : ℕ) (a0 : ℕ → ℤ)
    (M0 t hi : ℕ) (F : Finset ℕ) (mem0 : ℕ → ℕ)
    (htlt : t < 10 * f.level) (hhi : hi < 7 ^ (10 * f.level - (t + 1)))
    (hRowL1 : ∀ d' < 10, ∑ d ∈ range 7, (c d' d).natAbs ≤ 3)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hB_le : 3 * (3 ^ t * M0) ≤ widthEnv f)
    (hsrcW : srcCur + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdstW : dstCur + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdisj : Disjoint (Block.mk srcCur (10 ^ (10 * f.level))).footprint
      (Block.mk dstCur (10 ^ (10 * f.level))).footprint)
    (hdstSub : (Block.mk dstCur (10 ^ (10 * f.level))).footprint ⊆ F)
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
    (st : Data 48) (hI : Kron7LoInv f c srcCur dstCur a0 t hi F mem0 (st.regs rLo) st)
    (hlol : st.regs rLo < 10 ^ t) :
    ∃ z, ExecWithin w ram[
        rInAddr ← rHi * rC2; rInAddr ← rInAddr * rStride;
        rInAddr ← rInAddr + rLo; rInAddr ← rSrc + rInAddr;
        rOutAddr ← rHi * rC3; rOutAddr ← rOutAddr * rStride;
        rOutAddr ← rOutAddr + rLo; rOutAddr ← rDst + rOutAddr;
        ⟪slice⟫; rLo ← rLo + rC1 ] st z 259 ∧
      Kron7LoInv f c srcCur dstCur a0 t hi F mem0 (st.regs rLo + 1) z ∧
      z.regs rLo = st.regs rLo + 1 := by
  set L := 10 * f.level
  set stride := 10 ^ t
  set lo := st.regs rLo
  have hLo1 : st.regs rLo = lo := rfl
  rcases hI with ⟨hss1, hmod1, hStg1, hStr1, hNH1, hHi1, hSrc1, hDst1,
    hC11, hC21, hC31, hSrcM, hPrevHi, hCurrHi⟩
  have hStr1' : st.regs rStride = stride := hStr1
  have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
  have htot_in : 7 ^ (L - t) * stride ≤ 10 ^ L := by
    calc 7 ^ (L - t) * 10 ^ t ≤ 10 ^ (L - t) * 10 ^ t :=
          Nat.mul_le_mul_right _ (seven_pow_le_ten_pow _)
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel htlt.le]
  have htot_out : 7 ^ (L - (t + 1)) * 10 * stride ≤ 10 ^ L :=
    (kron_stage_bounds (b := 7) (c := 1) (M0 := 0) (W := 0) (by decide) (by decide) (by decide)
      htlt (by simp)).1
  have hhi7_le : hi * 7 * stride + 6 * stride + lo < 7 ^ (L - t) * stride := by
    refine stride_block_hi_lt (r := 7) (by decide) hhi hlol ?_
    rw [show 7 ^ (L - (t + 1)) * 7 = 7 ^ (L - t) by
      rw [show L - t = (L - (t + 1)) + 1 by omega, Nat.pow_succ]]
  have hhi10_le : hi * 10 * stride + 9 * stride + lo < 10 ^ L :=
    stride_block_hi_lt (r := 10) (by decide) hhi hlol htot_out
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hst : stride ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) htlt.le
  have hfit := fun u (hu : u ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hu
  let v : ℕ → ℤ := fun d => lsbStages 7 10 c t a0 ((hi * 7 + d) * stride + lo)
  have hidx7_lt : ∀ d < 7, (hi * 7 + d) * stride + lo < 7 ^ (L - t) * stride := fun d hd => by
    have h1 : d * stride ≤ 6 * stride := Nat.mul_le_mul_right stride (by omega)
    have : (hi * 7 + d) * stride + lo = hi * 7 * stride + d * stride + lo := by ring
    omega
  have hvB : ∀ d < 7, (v d).natAbs ≤ 3 ^ t * M0 := fun d hd =>
    lsbStages_natAbs_le 7 10 c 3 hRowL1 L t a0 M0 ha0B htlt.le _ (hidx7_lt d hd)
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hHi1, hC21, hStr1', hLo1, hSrc1, hC31, hDst1,
    hfit (hi * 7) (by
      have := Nat.le_mul_of_pos_right (hi * 7) hstride_pos
      omega),
    hfit (hi * 7 * stride) (by omega), hfit (hi * 7 * stride + lo) (by omega),
    hfit (srcCur + (hi * 7 * stride + lo)) (by omega),
    hfit (hi * 10) (by
      have := Nat.le_mul_of_pos_right (hi * 10) hstride_pos
      omega),
    hfit (hi * 10 * stride) (by omega), hfit (hi * 10 * stride + lo) (by omega),
    hfit (dstCur + (hi * 10 * stride + lo)) (by omega)]
  wram_call (hslice _ (srcCur + (hi * 7 * stride + lo)) (dstCur + (hi * 10 * stride + lo))
    stride (3 ^ t * M0) v (by omega) (by omega) hstride_pos hB_le hvB
    (by wram_simp) (by wram_simp) (by wram_simp [hStr1'])
    (fun d hd => by
      wram_simp
      rw [show srcCur + (hi * 7 * stride + lo) + d * stride =
          srcCur + ((hi * 7 + d) * stride + lo) by ring]
      exact hSrcM _ (hidx7_lt d hd))) with z1 ⟨hz1Out, hz1Frame⟩
  have hreg33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → z1.regs r = st.regs r := fun r hr1 hr2 => by
    rw [ExecWithin.regs_eq ‹ExecWithin w slice _ z1 250› (hpres33 r hr1 hr2)]
    simp only [Data.set_regs_of_ne (fun h : r = rOutAddr => absurd (h ▸ hr2) (by decide)),
      Data.set_regs_of_ne (fun h : r = rInAddr => absurd (h ▸ hr2) (by decide))]
  have hregC : ∀ r ∈ ([rC1, rC2, rC3] : List (Fin 48)), z1.regs r = st.regs r := fun r hr => by
    rw [ExecWithin.regs_eq ‹ExecWithin w slice _ z1 250›
      (hpresC r (by simp only [List.mem_cons] at hr ⊢; tauto))]
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr) with rfl | rfl | rfl
      <;> wram_simp
  have hz1Lo : z1.regs rLo = lo := hreg33 rLo (by decide) (by decide)
  have hz1C1 : z1.regs rC1 = 1 := (hregC rC1 (by decide)).trans hC11
  wram_exec [hz1Lo, hz1C1, hfit (lo + 1) (by omega)]
  have hz1_writes_dst : ∀ d' : Fin 10,
      dstCur + (hi * 10 * stride + lo) + d'.val * stride ∈ (Block.mk dstCur (10 ^ L)).footprint :=
    fun d' => by
      simp only [Block.mem_footprint, Block.Owns]
      have h1 : d'.val * stride ≤ 9 * stride := Nat.mul_le_mul_right stride (by omega)
      omega
  refine ⟨⟨holdsSession_set (holdsSession_of_eq hss1 fun r hr1 hr2 =>
      hreg33 r hr1 (by omega)) (by decide), ?_,
    by wram_simp [hreg33 rStage (by decide) (by decide), hStg1],
    by wram_simp [hreg33 rStride (by decide) (by decide), hStr1],
    by wram_simp [hreg33 rNumHi (by decide) (by decide), hNH1],
    by wram_simp [hreg33 rHi (by decide) (by decide), hHi1],
    by wram_simp [hreg33 rSrc (by decide) (by decide), hSrc1],
    by wram_simp [hreg33 rDst (by decide) (by decide), hDst1],
    by wram_simp [hz1C1], by wram_simp [hregC rC2 (by decide), hC21],
    by wram_simp [hregC rC3 (by decide), hC31], ?_, ?_, ?_⟩, by wram_simp⟩
  · intro a ha
    rw [Data.set_mem, hz1Frame a (fun d' heq => ha (hdstSub (heq ▸ hz1_writes_dst d')))]
    exact hmod1 a ha
  · intro idx hidx_in
    have hidx_lt : idx < 10 ^ L := lt_of_lt_of_le hidx_in htot_in
    have hsrc_in : srcCur + idx ∈ (Block.mk srcCur (10 ^ L)).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      omega
    rw [Data.set_mem, hz1Frame (srcCur + idx) (fun d' heq =>
      Finset.disjoint_left.mp hdisj hsrc_in (heq.symm ▸ hz1_writes_dst d'))]
    exact hSrcM idx hidx_in
  · intro hi' hhi' d' hd' lo' hlo'
    rw [Data.set_mem, hz1Frame _ (fun d'' heq => by
      have ⟨h1, _, _⟩ := stride_triple_inj hd' d''.isLt hlo' hlol
        (show (hi' * 10 + d') * stride + lo' = (hi * 10 + d''.val) * stride + lo by
          dsimp only [stride] at heq ⊢
          linarith)
      omega)]
    exact hPrevHi hi' hhi' d' hd' lo' hlo'
  · intro d' hd' lo' hlo'
    by_cases hlo_eq : lo' = lo
    · rw [hlo_eq]
      rw [Data.set_mem, show dstCur + ((hi * 10 + d') * stride + lo) =
          dstCur + (hi * 10 * stride + lo) + d' * stride by ring, hz1Out ⟨d', hd'⟩]
      congr 1
      exact (lsbStage_at_triple c _ t hi d' lo hd' hlol).symm
    · rw [Data.set_mem, hz1Frame _ (fun d'' heq => by
        have ⟨_, _, h3⟩ := stride_triple_inj hd' d''.isLt (by omega) hlol
          (show (hi * 10 + d') * stride + lo' = (hi * 10 + d''.val) * stride + lo by
            dsimp only [stride] at heq ⊢
            linarith)
        exact hlo_eq h3)]
      exact hCurrHi d' hd' lo' (by omega)

private theorem exec_kron7to10LoLoop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (slice : Code .standard 48) (c : ℕ → ℕ → ℤ) (srcCur dstCur : ℕ) (a0 : ℕ → ℤ)
    (M0 t hi : ℕ) (F : Finset ℕ) (mem0 : ℕ → ℕ)
    (htlt : t < 10 * f.level) (hhi : hi < 7 ^ (10 * f.level - (t + 1)))
    (hRowL1 : ∀ d' < 10, ∑ d ∈ range 7, (c d' d).natAbs ≤ 3)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hB_le : 3 * (3 ^ t * M0) ≤ widthEnv f)
    (hsrcW : srcCur + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdstW : dstCur + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdisj : Disjoint (Block.mk srcCur (10 ^ (10 * f.level))).footprint
      (Block.mk dstCur (10 ^ (10 * f.level))).footprint)
    (hdstSub : (Block.mk dstCur (10 ^ (10 * f.level))).footprint ⊆ F)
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
    (z : Data 48) (hzLo : z.regs rLo = 0)
    (hzI : Kron7LoInv f c srcCur dstCur a0 t hi F mem0 0 z) :
    ∃ y, ExecWithin w (kron7to10LoLoop slice) z y (10 ^ t * 261 + 2) ∧
      Kron7LoInv f c srcCur dstCur a0 t hi F mem0 (10 ^ t) y := by
  obtain ⟨y, he, hI, _⟩ := ExecWithin.loop_count (w := w) (T := 259) (N := 10 ^ t)
    (index := rLo) (limit := rStride)
    (body := ram[
      rInAddr ← rHi * rC2; rInAddr ← rInAddr * rStride;
      rInAddr ← rInAddr + rLo; rInAddr ← rSrc + rInAddr;
      rOutAddr ← rHi * rC3; rOutAddr ← rOutAddr * rStride;
      rOutAddr ← rOutAddr + rLo; rOutAddr ← rDst + rOutAddr;
      ⟪slice⟫; rLo ← rLo + rC1 ])
    (Kron7LoInv f c srcCur dstCur a0 t hi F mem0)
    (fun _ h => h.2.2.2.1)
    (fun st hI hlol => exec_kron7to10LoStep hw slice c srcCur dstCur a0 M0 t hi F mem0
      htlt hhi hRowL1 ha0B hB_le hsrcW hdstW hdisj hdstSub hpres33 hpresC hslice st hI hlol)
    (by rw [hzLo]; exact Nat.zero_le _) (by rwa [hzLo])
  rw [hzLo, Nat.sub_zero] at he
  exact ⟨y, he, hI⟩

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
  set buf1Base := f.scratchPtr + 10 ^ L
  set F := (Block.mk srcBase (10 ^ L)).footprint ∪ (buf1Block f).footprint
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  let srcOf : ℕ → ℕ := fun t => if t % 2 = 0 then srcBase else buf1Base
  let dstOf : ℕ → ℕ := fun t => if t % 2 = 0 then buf1Base else srcBase
  have hdisj_sd : ∀ t, Disjoint (Block.mk (srcOf t) (10 ^ L)).footprint
      (Block.mk (dstOf t) (10 ^ L)).footprint := fun t => by
    dsimp only [srcOf, dstOf]
    split_ifs
    · exact hdisjBuf1
    · exact hdisjBuf1.symm
  have hdst_sub : ∀ t, (Block.mk (dstOf t) (10 ^ L)).footprint ⊆ F := fun t => by
    dsimp only [dstOf, F]
    split_ifs
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have hsrc_bound : ∀ t, srcOf t + 10 ^ L ≤ widthEnv f := fun t => by
    dsimp only [srcOf, buf1Base]
    split_ifs <;> omega
  have hdst_bound : ∀ t, dstOf t + 10 ^ L ≤ widthEnv f := fun t => by
    dsimp only [dstOf, buf1Base]
    split_ifs <;> omega
  let stageInv : ℕ → Data 48 → Prop := fun t s =>
    HoldsSession f s ∧ Modifies F x.mem s.mem ∧
    s.regs rStride = 10 ^ t ∧ s.regs rNumHi = 7 ^ (L - t) ∧
    s.regs rSrc = srcOf t ∧ s.regs rDst = dstOf t ∧
    s.regs rC1 = 1 ∧ s.regs rC2 = 7 ∧ s.regs rC3 = 10 ∧
    ∀ idx < 7 ^ (L - t) * 10 ^ t, s.mem (srcOf t + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)
  unfold kron7to10Code
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hinitSrc, hs.rBuf1_eq, hfit0, fits_const hw (c := 1) (by decide), hs.rPow7_eq,
    fits_const hw (c := 7) (by decide), fits_const hw (c := 10) (by decide)]
  wram_call (ExecWithin.loop_count (w := w) (T := 36 * 10 ^ L) (N := L)
      (index := rStage) (limit := rL)
      (body := ram[
        rNumHi ← rNumHi / rC2; rHi ← #0;
        while rHi < rNumHi do [ rLo ← #0; ⟪kron7to10LoLoop slice⟫; rHi ← rHi + rC1 ];
        rC4 ← rSrc; rSrc ← rDst; rDst ← rC4;
        rStride ← rStride * rC3; rStage ← rStage + rC1 ]) stageInv
      (fun _ h => h.1.rL_eq)
      (fun s hI htlt => by
        set t := s.regs rStage
        set stride := 10 ^ t
        set numHi := 7 ^ (L - (t + 1))
        have hsStg : s.regs rStage = t := rfl
        rcases hI with ⟨hss, hmod, hsStr, hsNH, hsSrc, hsDst, hsC1, hsC2, hsC3, hsMem⟩
        have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
        obtain ⟨htot_out, hnh_stride, hB_le, hnh_div⟩ :=
          kron_stage_bounds (b := 7) (c := 3) (by decide) (by decide) (by decide) htlt hM0B
        change numHi * stride ≤ 10 ^ (L - 1) at hnh_stride
        have hnh_div' : 7 ^ (L - t) / 7 = numHi := hnh_div
        have h10_sub : 10 * 10 ^ (L - 1) = 10 ^ L := ten_pow_pred_mul_ten (by omega)
        have hnh_le : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ hstride_pos
        let hiInv : ℕ → Data 48 → Prop := fun hi st =>
          HoldsSession f st ∧ Modifies F x.mem st.mem ∧
          st.regs rStage = t ∧ st.regs rStride = stride ∧ st.regs rNumHi = numHi ∧
          st.regs rSrc = srcOf t ∧ st.regs rDst = dstOf t ∧
          st.regs rC1 = 1 ∧ st.regs rC2 = 7 ∧ st.regs rC3 = 10 ∧
          (∀ idx < 7 ^ (L - t) * stride,
            st.mem (srcOf t + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)) ∧
          (∀ hi' < hi, ∀ d' < 10, ∀ lo' < stride,
            st.mem (dstOf t + ((hi' * 10 + d') * stride + lo')) =
              Signed.encode (lsbStages 7 10 c (t + 1) a0 ((hi' * 10 + d') * stride + lo')))
        have hfstr10 : Fits w (stride * 10) := hfit _ (by
          have : stride * 10 = 10 ^ (t + 1) := (Nat.pow_succ 10 t).symm
          have : 10 ^ (t + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) htlt
          omega)
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hsNH, hsC2, hnh_div', hfit numHi (by omega), hfit0]
        wram_call (ExecWithin.loop_count (w := w) (T := stride * 261 + 4) (N := numHi)
            (index := rHi) (limit := rNumHi)
            (body := ram[ rLo ← #0; ⟪kron7to10LoLoop slice⟫; rHi ← rHi + rC1 ]) hiInv
            (fun _ h => h.2.2.2.2.1)
            (fun st hIhi hhilt => by
              set hi := st.regs rHi
              have hHi1 : st.regs rHi = hi := rfl
              rcases hIhi with ⟨hss1, hmod1, hStg1, hStr1, hNH1, hSrc1, hDst1,
                hC11, hC21, hC31, hSrcM, hPrevHi⟩
              refine (WP.seq ?_).exists_execWithin
              wram_exec [hfit0]
              wram_call (exec_kron7to10LoLoop hw slice c (srcOf t) (dstOf t) a0 M0 t hi F x.mem
                htlt hhilt hRowL1 ha0B hB_le (hsrc_bound t) (hdst_bound t) (hdisj_sd t)
                (hdst_sub t) hpres33 hpresC hslice _ (by wram_simp)
                ⟨holdsSession_set hss1 (by decide), hmod1, by wram_simp [hStg1],
                  by wram_simp [hStr1, stride], by wram_simp [hNH1, numHi, L],
                  by wram_simp [hHi1], by wram_simp [hSrc1], by wram_simp [hDst1],
                  by wram_simp [hC11], by wram_simp [hC21], by wram_simp [hC31], hSrcM, hPrevHi,
                  fun _ _ _ h0 => by omega⟩)
                with z1 ⟨hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, hz1Hi, hz1Src, hz1Dst,
                  hz1C1, hz1C2, hz1C3, hz1SrcM, hz1Prev, hz1Curr⟩
              wram_exec [hz1Hi, hz1C1, hfit (hi + 1) (by omega)]
              refine ⟨⟨holdsSession_set hz1s (by decide), hz1mod,
                by wram_simp [hz1Stg], by wram_simp [hz1Str, stride],
                by wram_simp [hz1NH, numHi, L],
                by wram_simp [hz1Src], by wram_simp [hz1Dst], by wram_simp [hz1C1],
                by wram_simp [hz1C2], by wram_simp [hz1C3], hz1SrcM, ?_⟩, by wram_simp⟩
              intro hi'' hhi'' d' hd' lo' hlo'
              by_cases heq : hi'' = hi
              · subst heq
                exact hz1Curr d' hd' lo' hlo'
              · exact hz1Prev hi'' (by omega) d' hd' lo' hlo')
            (by wram_simp [Nat.zero_le])
            ⟨holdsSession_set (holdsSession_set hss (by decide)) (by decide), hmod,
              by wram_simp [hsStg], by wram_simp [hsStr, stride], by wram_simp,
              by wram_simp [hsSrc], by wram_simp [hsDst], by wram_simp [hsC1],
              by wram_simp [hsC2], by wram_simp [hsC3],
              hsMem, fun _ h0 => by wram_simp at h0⟩)
          with z1 ⟨⟨hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, hz1Src, hz1Dst,
            hz1C1, hz1C2, hz1C3, _, hz1DstM⟩, _⟩
        wram_exec [hz1Src, hz1Dst, hz1Str, hz1C3, hfstr10, hz1Stg, hz1C1, hfit (t + 1) (by omega)]
        have htime_stage : numHi * (stride * 261 + 4 + 2) + 2 + 7 ≤ 36 * 10 ^ L := by
          have : numHi * (stride * 261 + 4 + 2) = numHi * stride * 261 + numHi * 6 := by ring
          have : 1 ≤ 10 ^ (L - 1) := Nat.pow_pos (by decide)
          omega
        have hswap : dstOf t = srcOf (t + 1) ∧ srcOf t = dstOf (t + 1) := by
          dsimp only [srcOf, dstOf]
          by_cases hpar : t % 2 = 0
          · simp only [hpar, show (t + 1) % 2 ≠ 0 by omega, ↓reduceIte, and_self]
          · simp only [hpar, show (t + 1) % 2 = 0 by omega, ↓reduceIte, and_self]
        refine ⟨by
            wram_simp
            omega, ⟨holdsSession_set (holdsSession_set (holdsSession_set
            (holdsSession_set (holdsSession_set hz1s (by decide)) (by decide)) (by decide))
            (by decide)) (by decide),
          hz1mod, by wram_simp [stride, ← Nat.pow_succ], by wram_simp [hz1NH, numHi],
          by wram_simp [hswap.1], by wram_simp [hswap.2],
          by wram_simp [hz1C1], by wram_simp [hz1C2], by wram_simp [hz1C3], ?_⟩, by wram_simp⟩
        intro idx hidx
        rw [← hswap.1]
        have hidx' : idx < numHi * 10 * stride := by
          have : 7 ^ (L - (t + 1)) * 10 ^ (t + 1) = numHi * 10 * stride := by
            dsimp only [numHi, stride]
            rw [Nat.pow_succ]
            ring
          linarith
        obtain ⟨hi', d', lo', hhi', hd', hlo', rfl⟩ := idx_decomp_ten hstride_pos hidx'
        exact hz1DstM hi' hhi' d' hd' lo' hlo')
      (by wram_simp [Nat.zero_le])
      (by
        have h0 : ((((((((x.set rSrc srcBase).set rDst (f.scratchPtr + 10 ^ (10 * f.level))).set
            rStage 0).set rStride 1).set rNumHi (7 ^ (10 * f.level))).set rC1 1).set rC2 7).set
            rC3 10).regs rStage = 0 := by wram_simp
        rw [h0]
        refine ⟨holdsSession_set (holdsSession_set (holdsSession_set (holdsSession_set
          (holdsSession_set (holdsSession_set (holdsSession_set (holdsSession_set hs (by decide))
            (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
            (by decide)) (by decide),
          Modifies.refl _ _, by wram_simp [Nat.pow_zero], by wram_simp [L],
          by wram_simp [srcOf], by wram_simp [dstOf, buf1Base, L],
          by wram_simp, by wram_simp, by wram_simp, fun idx hidx => by
            simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one] at hidx
            simp only [srcOf, Nat.zero_mod, ↓reduceIte, lsbStages]
            exact hxMem idx hidx⟩))
    with y ⟨⟨hys, hymod, _, _, _, _, _, _, _, hyMem⟩, _⟩
  have hLeven : srcOf L = srcBase := by
    simp only [srcOf, L, show 10 * f.level % 2 = 0 by omega, ↓reduceIte]
  refine ⟨?_, hys, hymod, fun idx hidx => ?_⟩
  · have hst := stage_time_le (10 * f.level) 36
    change 10 * f.level * (36 * 10 ^ (10 * f.level) + 2) ≤
      40 * (10 * f.level + 1) * 10 ^ (10 * f.level) at hst
    wram_simp
    dsimp only [L]
    omega
  · rw [← hLeven]
    exact hyMem idx (by simpa only [L, Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)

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
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  unfold phase6PointwiseMulCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [fits_const hw (c := 0) (by decide), fits_const hw (c := 1) (by decide)]
  let P : ℕ → Data 48 → Prop := fun idx s =>
    HoldsSession f s ∧ Modifies (buf0Block f).footprint x.mem s.mem ∧ s.regs rT3 = 1 ∧
    (∀ j < idx, s.mem (f.scratchPtr + j) = Signed.encode (a j * b j)) ∧
    (∀ j, idx ≤ j → j < 10 ^ L → s.mem (f.scratchPtr + j) = Signed.encode (a j))
  wram_call (ExecWithin.loop_count (w := w) (T := 23) (N := 10 ^ L)
      (index := rI) (limit := rPow10)
      (body := ram[
        rAddr ← rBuf0 + rI; rV0 ← *rAddr; rAddr2 ← rBuf2 + rI; rV1 ← *rAddr2;
        ⟪signedMul rAcc rV0 rV1⟫; *rAddr ← rAcc; rI ← rI + rT3 ]) P
      (fun _ h => h.1.rPow10_eq)
      (fun s hI hidxlt => by
        set idx := s.regs rI
        have hsI : s.regs rI = idx := rfl
        rcases hI with ⟨hss, hmod, hsT3, hdone, hrem⟩
        have hbuf0_mem : f.scratchPtr + idx ∈ (buf0Block f).footprint := by
          simp only [Block.mem_footprint, Block.Owns, buf0Block]
          dsimp only [L] at hidxlt
          omega
        have hnot_buf0 : f.scratchPtr + 2 * 10 ^ L + idx ∉ (buf0Block f).footprint := by
          simp only [Block.mem_footprint, Block.Owns, buf0Block]
          dsimp only [L]
          omega
        have hmB : s.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (b idx) :=
          (hmod _ hnot_buf0).trans (hMemB idx hidxlt)
        have habW : (a idx * b idx).natAbs ≤ widthEnv f :=
          Int.natAbs_mul (a idx) (b idx) ▸
            (Nat.mul_le_mul (haB idx hidxlt) (hbB idx hidxlt)).trans hProdW
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hss.rBuf0_eq, hsI, hfit (f.scratchPtr + idx) (by omega),
          hrem idx le_rfl hidxlt, hss.rBuf2_eq,
          hfit (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) (by
            dsimp only [L] at *
            omega), hmB]
        wram_call (exec_signedMul hw (dst := rAcc) (by decide)
          ((haB idx hidxlt).trans hBaW) ((hbB idx hidxlt).trans hBbW) habW _
          (by wram_simp) (by wram_simp)) with z1 ⟨hz1r, hz1m, hz1k⟩
        have hz1Addr : z1.regs rAddr = f.scratchPtr + idx := by
          rw [hz1k _ (by decide) (by decide)]
          wram_simp
        have hz1I : z1.regs rI = idx := by
          rw [hz1k _ (by decide) (by decide)]
          wram_simp [hsI]
        have hz1T3 : z1.regs rT3 = 1 := by
          rw [hz1k _ (by decide) (by decide)]
          wram_simp [hsT3]
        wram_exec [hz1Addr, hz1r, hz1I, hz1T3, hfit (idx + 1) (by omega)]
        refine ⟨⟨holdsSession_of_eq hss (fun r hr1 hr2 => by
            rw [set_regs_of_le26 (by decide) hr2, Data.write_regs,
              hz1k r hr1 (fun h => by rw [h] at hr2; exact absurd hr2 (by decide)),
              set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
              set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
          ?_, by wram_simp [hz1T3], ?_, ?_⟩, by wram_simp⟩
        · intro addr haddr
          have hne : addr ≠ f.scratchPtr + idx := fun heq => haddr (heq ▸ hbuf0_mem)
          wram_simp [hne, hz1m]
          exact hmod addr haddr
        · intro j hj
          by_cases hjeq : j = idx
          · subst hjeq
            wram_simp
          · have hne : f.scratchPtr + j ≠ f.scratchPtr + idx := by omega
            wram_simp [hne, hz1m]
            exact hdone j (by omega)
        · intro j hj1 hj2
          have hne : f.scratchPtr + j ≠ f.scratchPtr + idx := by omega
          wram_simp [hne, hz1m]
          exact hrem j (by omega) hj2)
      (by wram_simp [Nat.zero_le])
      ⟨holdsSession_set (holdsSession_set hs (by decide)) (by decide), Modifies.refl _ _,
        by wram_simp, fun _ h0 => by wram_simp at h0, fun j _ hj => hMemA j hj⟩)
    with y ⟨⟨hys, hmod, _, hdone, _⟩, _⟩
  exact ⟨by
    wram_simp
    omega, hys, hmod, hdone⟩

/-! ### Phase 7: In-place `10 → 10` output Kronecker butterfly -/

private theorem preserves_outSliceCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → outSliceCode.Preserves r := by decide

private theorem preserves_outSliceCode_consts :
    ∀ r ∈ ([rC1, rC3] : List (Fin 48)), outSliceCode.Preserves r := by decide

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
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hzIn, hzSt, hf, hnext, hzMem]
  wram_call (exec_signedAdd hw (dst := rAcc) (by decide) haccB hvalB _
    (by wram_simp [hzAcc]) (by wram_simp)) with z' ⟨hz'r, hz'm, hz'k⟩
  refine ⟨by omega, hz'm, ?_, ?_, hz'r⟩
  · rw [hz'k _ (by decide) (by decide)]; wram_simp
  · rw [hz'k _ (by decide) (by decide)]; wram_simp [hzSt]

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
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hxIn, hm0]
  wram_call (exec_repeatOutAddStep hw hbound hB hvB 8 0 _ (by decide)
    (by wram_simp [hxIn]; ring) (by wram_simp [hxSt]) (by wram_simp [partialSum]) hmem)
    with z1 ⟨hz1m, hz1i, _, hz1a⟩
  wram_exec [hz1i, hz1a]
  rw [Data.write_mem, hz1m, chiStep_formula v ⟨9, by decide⟩]
  rfl

/-- Loop invariant for one `10 → 10` output inner `lo` loop at stage `t`, block `hi`. -/
private def OutLoInv (f : RectCallFrame) (a0 : ℕ → ℤ) (t hi : ℕ) (mem0 : ℕ → ℕ)
    (lo : ℕ) (st : Data 48) : Prop :=
  HoldsSession f st ∧ Modifies (buf0Block f).footprint mem0 st.mem ∧
  st.regs rStage = t ∧ st.regs rStride = 10 ^ t ∧
  st.regs rNumHi = 10 ^ (10 * f.level - (t + 1)) ∧ st.regs rHi = hi ∧
  st.regs rC1 = 1 ∧ st.regs rC3 = 10 ∧
  (∀ hi' < hi, ∀ d' < 10, ∀ lo' < 10 ^ t,
    st.mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) =
      Signed.encode (lsbStages 10 10 chiCoeff (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo'))) ∧
  (∀ d' < 10, ∀ lo' < lo,
    st.mem (f.scratchPtr + ((hi * 10 + d') * 10 ^ t + lo')) =
      Signed.encode (lsbStages 10 10 chiCoeff (t + 1) a0 ((hi * 10 + d') * 10 ^ t + lo'))) ∧
  (∀ d' < 10, ∀ lo', lo ≤ lo' → lo' < 10 ^ t →
    st.mem (f.scratchPtr + ((hi * 10 + d') * 10 ^ t + lo')) =
      Signed.encode (lsbStages 10 10 chiCoeff t a0 ((hi * 10 + d') * 10 ^ t + lo'))) ∧
  (∀ hi', hi + 1 ≤ hi' → hi' < 10 ^ (10 * f.level - (t + 1)) → ∀ d' < 10, ∀ lo' < 10 ^ t,
    st.mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) =
      Signed.encode (lsbStages 10 10 chiCoeff t a0 ((hi' * 10 + d') * 10 ^ t + lo')))

private theorem exec_phase7OutLoStep {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 t hi : ℕ) (mem0 : ℕ → ℕ)
    (htlt : t < 10 * f.level) (hhi : hi < 10 ^ (10 * f.level - (t + 1)))
    (ha0B : ∀ i < 10 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hB_le : 10 * (10 ^ t * M0) ≤ widthEnv f)
    (st : Data 48) (hI : OutLoInv f a0 t hi mem0 (st.regs rLo) st) (hlol : st.regs rLo < 10 ^ t) :
    ∃ z, ExecWithin w ram[
        rInAddr ← rHi * rC3; rInAddr ← rInAddr * rStride;
        rInAddr ← rInAddr + rLo; rInAddr ← rBuf0 + rInAddr;
        ⟪outSliceCode⟫; rLo ← rLo + rC1 ] st z 192 ∧
      OutLoInv f a0 t hi mem0 (st.regs rLo + 1) z ∧ z.regs rLo = st.regs rLo + 1 := by
  set L := 10 * f.level
  set stride := 10 ^ t
  set numHi := 10 ^ (L - (t + 1))
  set lo := st.regs rLo
  have hLo1 : st.regs rLo = lo := rfl
  rcases hI with ⟨hss1, hmod1, hStg1, hStr1, hNH1, hHi1, hC11, hC31,
    hPrev, hDone, hCurRem, hNextRem⟩
  have hStr1' : st.regs rStride = stride := hStr1
  have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit := fun u (hu : u ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hu
  have htot : numHi * 10 * stride = 10 ^ L := by
    dsimp only [numHi, stride]
    calc 10 ^ (L - (t + 1)) * 10 * 10 ^ t = 10 ^ (L - (t + 1)) * 10 ^ (t + 1) := by
          rw [Nat.pow_succ]
          ring
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel htlt]
  have hhi10_le : hi * 10 * stride + 9 * stride + lo < 10 ^ L :=
    stride_block_hi_lt (r := 10) (by decide) hhi hlol htot.le
  have hst : stride ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) htlt.le
  let v : ℕ → ℤ := fun d => lsbStages 10 10 chiCoeff t a0 ((hi * 10 + d) * stride + lo)
  have hvB : ∀ d < 10, (v d).natAbs ≤ 10 ^ t * M0 := fun d hd => by
    refine lsbStages_natAbs_le 10 10 chiCoeff 10 (fun t _ => chiCoeff_rowL1 t) L t a0 M0 ha0B
      htlt.le _ ?_
    rw [← Nat.pow_add, Nat.sub_add_cancel htlt.le]
    have h1 : d * stride ≤ 9 * stride := Nat.mul_le_mul_right stride (by omega)
    have : (hi * 10 + d) * stride + lo = hi * 10 * stride + d * stride + lo := by ring
    omega
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hHi1, hC31, hStr1', hLo1, hss1.rBuf0_eq,
    hfit (hi * 10) (by
      have := Nat.le_mul_of_pos_right (hi * 10) hstride_pos
      omega),
    hfit (hi * 10 * stride) (by omega), hfit (hi * 10 * stride + lo) (by omega),
    hfit (f.scratchPtr + (hi * 10 * stride + lo)) (by omega)]
  wram_call (exec_outSliceCode hw _ (base := f.scratchPtr + (hi * 10 * stride + lo))
    (stride := stride) (B := 10 ^ t * M0) (v := v) (by omega) hB_le hvB
    (by wram_simp) (by wram_simp [hStr1'])
    (fun d hd => by
      wram_simp
      have haddr : f.scratchPtr + (hi * 10 * stride + lo) + d * stride =
          f.scratchPtr + ((hi * 10 + d) * stride + lo) := by ring
      exact haddr ▸ hCurRem d hd lo le_rfl hlol)) with z1 hz1m
  have hreg33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → z1.regs r = st.regs r := fun r hr1 hr2 => by
    rw [ExecWithin.regs_eq ‹ExecWithin w outSliceCode _ z1 186› (preserves_outSliceCode r hr1 hr2)]
    have hneIn : r ≠ rInAddr := fun h => by rw [h] at hr2; exact absurd hr2 (by decide)
    simp only [Data.set_regs_of_ne hneIn]
  have hregC : ∀ r ∈ ([rC1, rC3] : List (Fin 48)), z1.regs r = st.regs r := fun r hr => by
    rw [ExecWithin.regs_eq ‹ExecWithin w outSliceCode _ z1 186›
      (preserves_outSliceCode_consts r hr)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> wram_simp
  have hz1Lo : z1.regs rLo = lo := hreg33 rLo (by decide) (by decide)
  have hz1C1 : z1.regs rC1 = 1 := (hregC rC1 (by decide)).trans hC11
  wram_exec [hz1Lo, hz1C1, hfit (lo + 1) (by omega)]
  have haddr9 : f.scratchPtr + (hi * 10 * stride + lo) + 9 * stride =
      f.scratchPtr + ((hi * 10 + 9) * stride + lo) := by ring
  have hmem9_in : f.scratchPtr + ((hi * 10 + 9) * stride + lo) ∈ (buf0Block f).footprint := by
    simp only [Block.mem_footprint, Block.Owns, buf0Block]
    have : (hi * 10 + 9) * stride + lo = hi * 10 * stride + 9 * stride + lo := by ring
    dsimp only [L] at hhi10_le
    omega
  have hne_upd : ∀ {hi' d' lo' : ℕ}, d' < 10 → lo' < stride → (hi' ≠ hi ∨ d' ≠ 9 ∨ lo' ≠ lo) →
      (z1.set rLo (lo + 1)).mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) =
        st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) := by
    intro hi' d' lo' hd' hlo' hdiff
    have hne : f.scratchPtr + ((hi' * 10 + d') * stride + lo') ≠
        f.scratchPtr + ((hi * 10 + 9) * stride + lo) := fun heq => by
      have ⟨h1, h2, h3⟩ := stride_triple_inj hd' (by decide) hlo' hlol
        (show (hi' * 10 + d') * stride + lo' = (hi * 10 + 9) * stride + lo by omega)
      omega
    wram_simp [hz1m, haddr9, Function.update_of_ne hne]
  refine ⟨⟨holdsSession_set (holdsSession_of_eq hss1 fun r hr1 hr2 =>
      hreg33 r hr1 (by omega)) (by decide), ?_,
    by wram_simp [hreg33 rStage (by decide) (by decide), hStg1],
    by wram_simp [hreg33 rStride (by decide) (by decide), hStr1],
    by wram_simp [hreg33 rNumHi (by decide) (by decide), hNH1],
    by wram_simp [hreg33 rHi (by decide) (by decide), hHi1],
    by wram_simp [hz1C1], by wram_simp [hregC rC3 (by decide), hC31],
    ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · intro a ha
    have hne : a ≠ f.scratchPtr + ((hi * 10 + 9) * stride + lo) := fun heq => ha (heq ▸ hmem9_in)
    wram_simp [hz1m, haddr9, Function.update_of_ne hne]
    exact hmod1 a ha
  · intro hi' hhi' d' hd' lo' hlo'
    exact (hne_upd hd' hlo' (Or.inl (by omega))).trans (hPrev hi' hhi' d' hd' lo' hlo')
  · intro d' hd' lo' hlo'
    by_cases hlo_eq : lo' = lo
    · rw [hlo_eq]
      by_cases hd9 : d' = 9
      · rcases hd9 with rfl
        rw [Data.set_mem, hz1m, haddr9, Function.update_self]
        exact congrArg Signed.encode (lsbStage_at_triple chiCoeff _ t hi 9 lo (by decide) hlol).symm
      · rw [hne_upd hd' hlol (Or.inr (Or.inl hd9))]
        have hlt9 : lsbStages 10 10 chiCoeff (t + 1) a0 ((hi * 10 + d') * stride + lo) =
            lsbStages 10 10 chiCoeff t a0 ((hi * 10 + d') * stride + lo) := by
          rw [lsbStages, lsbStage_at_triple chiCoeff _ t hi d' lo hd' hlol]
          have := chiStep_formula (fun d => lsbStages 10 10 chiCoeff t a0
            ((hi * 10 + d) * stride + lo)) ⟨d', hd'⟩
          simpa only [show d' < 9 by omega, ↓reduceIte] using this
        exact hlt9 ▸ hCurRem d' hd' lo le_rfl hlol
    · exact (hne_upd hd' (by omega) (Or.inr (Or.inr hlo_eq))).trans (hDone d' hd' lo' (by omega))
  · intro d' hd' lo' hlo1 hlo2
    exact (hne_upd hd' hlo2 (Or.inr (Or.inr (by omega)))).trans (hCurRem d' hd' lo' (by omega) hlo2)
  · intro hi' hhi1 hhi2 d' hd' lo' hlo'
    exact (hne_upd hd' hlo' (Or.inl (by omega))).trans (hNextRem hi' hhi1 hhi2 d' hd' lo' hlo')

private theorem exec_phase7OutLoLoop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 t hi : ℕ) (mem0 : ℕ → ℕ)
    (htlt : t < 10 * f.level) (hhi : hi < 10 ^ (10 * f.level - (t + 1)))
    (ha0B : ∀ i < 10 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hB_le : 10 * (10 ^ t * M0) ≤ widthEnv f)
    (z : Data 48) (hzLo : z.regs rLo = 0)
    (hzI : OutLoInv f a0 t hi mem0 0 z) :
    ∃ y, ExecWithin w phase7OutLoLoop z y (10 ^ t * 194 + 2) ∧
      OutLoInv f a0 t hi mem0 (10 ^ t) y := by
  obtain ⟨y, he, hI, _⟩ := ExecWithin.loop_count (w := w) (T := 192) (N := 10 ^ t)
    (index := rLo) (limit := rStride)
    (body := ram[
      rInAddr ← rHi * rC3; rInAddr ← rInAddr * rStride;
      rInAddr ← rInAddr + rLo; rInAddr ← rBuf0 + rInAddr;
      ⟪outSliceCode⟫; rLo ← rLo + rC1 ])
    (OutLoInv f a0 t hi mem0)
    (fun _ h => h.2.2.2.1)
    (fun st hI hlol => exec_phase7OutLoStep hw a0 M0 t hi mem0 htlt hhi ha0B hB_le st hI hlol)
    (by rw [hzLo]; exact Nat.zero_le _) (by rwa [hzLo])
  rw [hzLo, Nat.sub_zero] at he
  exact ⟨y, he, hI⟩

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
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  let stageInv : ℕ → Data 48 → Prop := fun t s =>
    HoldsSession f s ∧ Modifies (buf0Block f).footprint x.mem s.mem ∧
    s.regs rStride = 10 ^ t ∧ s.regs rNumHi = 10 ^ (L - t) ∧
    s.regs rC1 = 1 ∧ s.regs rC3 = 10 ∧
    ∀ idx < 10 ^ L, s.mem (f.scratchPtr + idx) = Signed.encode (lsbStages 10 10 chiCoeff t a0 idx)
  unfold phase7OutButterflyCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hfit0, fits_const hw (c := 1) (by decide), hs.rPow10_eq,
    fits_const hw (c := 10) (by decide)]
  wram_call (ExecWithin.loop_count (w := w) (T := 22 * 10 ^ L) (N := L)
      (index := rStage) (limit := rL)
      (body := ram[
        rNumHi ← rNumHi / rC3; rHi ← #0;
        while rHi < rNumHi do [ rLo ← #0; ⟪phase7OutLoLoop⟫; rHi ← rHi + rC1 ];
        rStride ← rStride * rC3; rStage ← rStage + rC1 ]) stageInv
      (fun _ h => h.1.rL_eq)
      (fun s hI htlt => by
        set t := s.regs rStage
        set stride := 10 ^ t
        set numHi := 10 ^ (L - (t + 1))
        have hsStg : s.regs rStage = t := rfl
        rcases hI with ⟨hss, hmod, hsStr, hsNH, hsC1, hsC3, hsMem⟩
        have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
        obtain ⟨_, _, hB_le, hnh_div⟩ :=
          kron_stage_bounds (b := 10) (c := 10) (by decide) (by decide) (by decide) htlt hM0B
        have hnh_div' : 10 ^ (L - t) / 10 = numHi := hnh_div
        have h10_sub : 10 * 10 ^ (L - 1) = 10 ^ L := ten_pow_pred_mul_ten (by omega)
        have hnh_stride : numHi * stride = 10 ^ (L - 1) := by
          dsimp only [numHi, stride]
          rw [← Nat.pow_add, show L - (t + 1) + t = L - 1 by omega]
        have htot : numHi * 10 * stride = 10 ^ L := by
          rw [show numHi * 10 * stride = 10 * (numHi * stride) by ring, hnh_stride, h10_sub]
        have hnh_le : numHi ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        let hiInv : ℕ → Data 48 → Prop := fun hi st =>
          HoldsSession f st ∧ Modifies (buf0Block f).footprint x.mem st.mem ∧
          st.regs rStage = t ∧ st.regs rStride = stride ∧ st.regs rNumHi = numHi ∧
          st.regs rC1 = 1 ∧ st.regs rC3 = 10 ∧
          (∀ hi' < hi, ∀ d' < 10, ∀ lo' < stride,
            st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) = Signed.encode
              (lsbStages 10 10 chiCoeff (t + 1) a0 ((hi' * 10 + d') * stride + lo'))) ∧
          (∀ hi', hi ≤ hi' → hi' < numHi → ∀ d' < 10, ∀ lo' < stride,
            st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) =
              Signed.encode (lsbStages 10 10 chiCoeff t a0 ((hi' * 10 + d') * stride + lo')))
        have hfstr10 : Fits w (stride * 10) := hfit _ (by
          have : stride * 10 = 10 ^ (t + 1) := (Nat.pow_succ 10 t).symm
          have : 10 ^ (t + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) htlt
          omega)
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hsNH, hsC3, hnh_div', hfit numHi (by omega), hfit0]
        wram_call (ExecWithin.loop_count (w := w) (T := stride * 194 + 4) (N := numHi)
            (index := rHi) (limit := rNumHi)
            (body := ram[ rLo ← #0; ⟪phase7OutLoLoop⟫; rHi ← rHi + rC1 ]) hiInv
            (fun _ h => h.2.2.2.2.1)
            (fun st hIhi hhilt => by
              set hi := st.regs rHi
              have hHi1 : st.regs rHi = hi := rfl
              rcases hIhi with ⟨hss1, hmod1, hStg1, hStr1, hNH1, hC11, hC31, hPrev, hRem⟩
              refine (WP.seq ?_).exists_execWithin
              wram_exec [hfit0]
              wram_call (exec_phase7OutLoLoop hw a0 M0 t hi x.mem htlt hhilt ha0B hB_le _
                (by wram_simp)
                ⟨holdsSession_set hss1 (by decide), hmod1, by wram_simp [hStg1],
                  by wram_simp [hStr1, stride], by wram_simp [hNH1, numHi, L],
                  by wram_simp [hHi1], by wram_simp [hC11], by wram_simp [hC31],
                  hPrev, fun _ _ _ h0 => by omega,
                  fun d' hd' lo' _ hlo' => hRem hi le_rfl hhilt d' hd' lo' hlo',
                  fun hi' h1 h2 d' hd' lo' hlo' => hRem hi' (by omega) h2 d' hd' lo' hlo'⟩)
                with z1 ⟨hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, hz1Hi, hz1C1, hz1C3,
                  hz1Prev, hz1Done, _, hz1Next⟩
              wram_exec [hz1Hi, hz1C1, hfit (hi + 1) (by omega)]
              refine ⟨⟨holdsSession_set hz1s (by decide), hz1mod, by wram_simp [hz1Stg],
                by wram_simp [hz1Str, stride], by wram_simp [hz1NH, numHi, L],
                by wram_simp [hz1C1], by wram_simp [hz1C3], ?_, hz1Next⟩, by wram_simp⟩
              intro hi' hhi' d' hd' lo' hlo'
              by_cases heq : hi' = hi
              · subst heq
                exact hz1Done d' hd' lo' hlo'
              · exact hz1Prev hi' (by omega) d' hd' lo' hlo')
            (by wram_simp [Nat.zero_le])
            ⟨holdsSession_set (holdsSession_set hss (by decide)) (by decide), hmod,
              by wram_simp [hsStg], by wram_simp [hsStr, stride], by wram_simp, by wram_simp [hsC1],
              by wram_simp [hsC3], fun _ h0 => by wram_simp at h0,
              fun hi' _ hhi' d' hd' lo' hlo' => hsMem _ (by
                have h1 : hi' * 10 + d' + 1 ≤ numHi * 10 := by omega
                have h2 := Nat.mul_le_mul_right stride h1
                rw [htot] at h2
                nlinarith)⟩)
          with z1 ⟨⟨hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, hz1C1, hz1C3, hz1Done, _⟩, _⟩
        wram_exec [hz1Str, hz1C3, hfstr10, hz1Stg, hz1C1, hfit (t + 1) (by omega)]
        have htime : numHi * (stride * 194 + 4 + 2) + 2 + 4 ≤ 22 * 10 ^ L := by
          have : numHi * (stride * 194 + 4 + 2) = numHi * stride * 194 + numHi * 6 := by ring
          have : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ hstride_pos
          have : 1 ≤ 10 ^ (L - 1) := Nat.pow_pos (by decide)
          omega
        refine ⟨by
            wram_simp
            omega,
          ⟨holdsSession_set (holdsSession_set hz1s (by decide)) (by decide), hz1mod,
            by wram_simp [stride, ← Nat.pow_succ], by wram_simp [hz1NH, numHi],
            by wram_simp [hz1C1], by wram_simp [hz1C3], ?_⟩, by wram_simp⟩
        intro idx hidx
        obtain ⟨hi', d', lo', hhi', hd', hlo', rfl⟩ := idx_decomp_ten hstride_pos (htot.symm ▸ hidx)
        exact hz1Done hi' hhi' d' hd' lo' hlo')
      (by wram_simp [Nat.zero_le])
      ⟨holdsSession_set (holdsSession_set (holdsSession_set (holdsSession_set
        (holdsSession_set hs (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
        Modifies.refl _ _, by wram_simp [Nat.pow_zero], by wram_simp [L],
        by wram_simp, by wram_simp,
        fun idx hidx => by
          wram_simp [lsbStages]
          exact hxMem idx hidx⟩)
    with y ⟨⟨hys, hymod, _, _, _, _, hyMem⟩, _⟩
  refine ⟨?_, hys, hymod, hyMem⟩
  have hst := stage_time_le (10 * f.level) 22
  change 10 * f.level * (22 * 10 ^ (10 * f.level) + 2) ≤
    26 * (10 * f.level + 1) * 10 ^ (10 * f.level) at hst
  wram_simp
  dsimp only [L]
  omega

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal
