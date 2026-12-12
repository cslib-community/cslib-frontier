/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDCharacterization
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDCanonicalize
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `O((n + 1) * 3 ^ n)` Decider for Unknown-Order OBDD Width MCSP

Verifies Phase 2 of the unknown-order layered OBDD width decider (`OBDDReg.widthDPCode`) on top of
the canonicalized subcube counts from `OBDDCanonicalize`, and packages the complete structured
Word-RAM decider `permOBDDWidthCode` with its execution theorem `permOBDDWidthCode_exec`.

## Main definitions

* `Cslib.MCSP.permOBDDWidthCode`: structured 28-register Word-RAM decider for `PermOBDDWidthMCSP`.

## Main results

* `Cslib.MCSP.permOBDDWidthCode_exec`: structured execution bound (`≤ 64 * (n + 1) * 3 ^ n + 255`)
  at word width `w ≥ 2 * n + 4`.

## Implementation notes

The subset-DP loop invariants `WidthDPInv` and `WidthInnerInv` are packaged as documented
`Prop`-valued structures with named fields so outer and inner loop steps access `dpArr`,
`countArr`, and base registers directly without tuple projection chains.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace OBDDReg

attribute [local wram_arith] cntBase dpBase idBase stampBase valBase

/-- Outer subset-DP invariant for `widthDPCode` after filling `dpArr[0..lim)`. -/
private structure WidthDPInv (x : MCSP.Instance) (lim : ℕ) (d : Data 28) : Prop where
  lim_pos : 1 ≤ lim
  base : BaseRegs x d
  rU_eq : d.regs rU = lim
  dp_eq : ∀ S < lim, d.mem (dpBase x.arity + S) =
    widthDP x.function (maskToFinset (n := x.arity) S)
  cnt_eq : ∀ U < 2 ^ x.arity, d.mem (cntBase x.arity + U) =
    (subfunctions x.function (maskToFinset (n := x.arity) U)).card

/-- Running minimum of `widthDP x.function (S.erase v)` over variables `v ∈ S` with `v < i`. -/
private def widthMinUpTo (x : MCSP.Instance) (S i : ℕ) : ℕ :=
  if h : ((maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i).Nonempty
  then ((maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i).inf' h
    fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v)
  else 2 ^ x.arity + 1

/-- Inner loop invariant for `widthInnerBody` scanning candidate last variables `0..i` in `S`. -/
private structure WidthInnerInv (x : MCSP.Instance) (S : ℕ) (mem0 : ℕ → ℕ) (i : ℕ)
    (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = S
  rRowU_eq : d.regs rRowU = i
  rRowUp_eq : d.regs rRowUp = 2 ^ i
  rSub_eq : d.regs rSub = widthMinUpTo x S i
  mem_eq : d.mem = mem0

private theorem exec_widthInnerBody (x : MCSP.Instance) {w S i : ℕ} {mem0 : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) (hilt : i < x.arity)
    (hydp : ∀ T < S, mem0 (dpBase x.arity + T) = widthDP x.function (maskToFinset (n := x.arity) T))
    {d : Data 28} (hd : WidthInnerInv x S mem0 i d) :
    ∃ z, ExecWithin w widthInnerBody d z 11 ∧
      WidthInnerInv x S mem0 (i + 1) z ∧ z.regs rRowU = i + 1 := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  let fi : Fin x.arity := ⟨i, hilt⟩
  have h2i_lt : 2 ^ i < 2 ^ x.arity := Nat.pow_lt_pow_right Nat.one_lt_two hilt
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by
    rw [pow_succ]
    ring
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have hn_lt := Nat.lt_two_pow_self (n := x.arity)
  have h2i_le := Nat.pow_le_pow_right Nat.two_pos hilt
  have h2i_pos := Nat.two_pow_pos i
  have hfand : Fits w (S &&& 2 ^ i) := obdd_addr_fits hw (by omega)
  have hfi1 : Fits w (i + 1) := obdd_addr_fits hw (by omega)
  have hf2i1 : Fits w (2 ^ (i + 1)) := obdd_addr_fits hw (by omega)
  have hfSsub : Fits w (S - 2 ^ i) := obdd_addr_fits hw (by omega)
  have hfdpSub : Fits w (dpBase x.arity + (S - 2 ^ i)) := obdd_addr_fits hw (by wram_omega)
  -- When bit `i` is set in `S`, relate `dpArr[S - 2^i]` to inserting `fi` into `widthMinUpTo`.
  have hbit1 : ¬S &&& 2 ^ i = 0 →
      d.mem (dpBase x.arity + (S - 2 ^ i)) =
        widthDP x.function ((maskToFinset (n := x.arity) S).erase fi) ∧
      widthMinUpTo x S (i + 1) =
        min (widthDP x.function ((maskToFinset (n := x.arity) S).erase fi))
          (widthMinUpTo x S i) := fun hc_bit => by
    have hmem : fi ∈ maskToFinset (n := x.arity) S := by
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, fi]
      cases h : S.testBit i
      · exact absurd (by simp [Nat.and_two_pow, h]) hc_bit
      · rfl
    refine ⟨by rw [hd.mem_eq, hydp (S - 2 ^ i) (by omega), (maskToFinset_sub_two_pow hS_lt hmem).2],
      ?_⟩
    dsimp only [widthMinUpTo]
    rw [finsetFilter_lt_succ_of_mem hilt hmem]
    have hwdp := widthDP_le_two_pow x.function ((maskToFinset (n := x.arity) S).erase fi)
    exact inf'_insert_dite fi _ _ _ (by omega)
  wram_exec [widthInnerBody, hd.base.zero, hd.base.one, hd.base.n, hd.base.dpB,
    hd.rU_eq, hd.rRowU_eq, hd.rRowUp_eq, hd.rSub_eq, h2i_add]
  · have hnotmem : fi ∉ maskToFinset (n := x.arity) S := by
      have h0 : S &&& 2 ^ i = 0 := ‹_›
      have hbit : S.testBit i = false := by
        cases h : S.testBit i <;> simp [Nat.and_two_pow, h] at h0 ⊢
      simp [maskToFinset, fi, hbit]
    have hmin_eq : widthMinUpTo x S (i + 1) = widthMinUpTo x S i := by
      simp only [widthMinUpTo, finsetFilter_lt_succ_of_notMem hilt hnotmem]
    refine ⟨{
      base := by repeat (first | exact hd.base | apply BaseRegs.st _ (by decide))
      rU_eq := by wram_simp [hd.rU_eq]
      rRowU_eq := by wram_simp
      rRowUp_eq := by wram_simp [h2i_add]
      rSub_eq := by wram_simp [hd.rSub_eq, hmin_eq]
      mem_eq := by simp only [Data.set_mem, hd.mem_eq]
    }, by wram_simp⟩
  · have hc_lt : d.mem (dpBase x.arity + (S - 2 ^ i)) < widthMinUpTo x S i := ‹_›
    obtain ⟨hread_dp, hmin_eq⟩ := hbit1 ‹_›
    have hmin_val : widthMinUpTo x S (i + 1) =
        widthDP x.function ((maskToFinset (n := x.arity) S).erase fi) := by
      rw [hmin_eq, min_eq_left]
      rw [hread_dp] at hc_lt
      omega
    refine ⟨{
      base := by repeat (first | exact hd.base | apply BaseRegs.st _ (by decide))
      rU_eq := by wram_simp [hd.rU_eq]
      rRowU_eq := by wram_simp
      rRowUp_eq := by wram_simp [h2i_add]
      rSub_eq := by wram_simp [hread_dp, hmin_val]
      mem_eq := by simp only [Data.set_mem, hd.mem_eq]
    }, by wram_simp⟩
  · have hc_ge : ¬d.mem (dpBase x.arity + (S - 2 ^ i)) < widthMinUpTo x S i := ‹_›
    obtain ⟨hread_dp, hmin_eq⟩ := hbit1 ‹_›
    have hmin_val : widthMinUpTo x S (i + 1) = widthMinUpTo x S i := by
      rw [hmin_eq, min_eq_right]
      rw [hread_dp] at hc_ge
      omega
    refine ⟨{
      base := by repeat (first | exact hd.base | apply BaseRegs.st _ (by decide))
      rU_eq := by wram_simp [hd.rU_eq]
      rRowU_eq := by wram_simp
      rRowUp_eq := by wram_simp [h2i_add]
      rSub_eq := by wram_simp [hd.rSub_eq, hmin_val]
      mem_eq := by simp only [Data.set_mem, hd.mem_eq]
    }, by wram_simp⟩

private theorem exec_widthOuterBody (x : MCSP.Instance) {w S : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    {y : Data 28} (hy : WidthDPInv x S y) :
    ∃ z, ExecWithin w widthOuterBody y z (13 * x.arity + 21) ∧
      WidthDPInv x (S + 1) z ∧ z.regs rU = S + 1 := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hS_ne : (maskToFinset (n := x.arity) S).Nonempty :=
    maskToFinset_nonempty_of_pos hy.lim_pos hS_lt
  have hfN1 : Fits w (2 ^ x.arity + 1) := obdd_addr_fits hw (by omega)
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  unfold widthOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hy.base.twoN, hy.base.one, hy.base.n, hy.base.all, hy.base.cntB, hy.base.dpB,
    hy.rU_eq]
  refine WP.name fun d2 hd2 => ?_
  have hd2_rRowU : d2.regs rRowU = 0 := by wram_simp [hd2]
  have hd2_Iin : WidthInnerInv x S y.mem 0 d2 := by
    subst hd2
    exact
      { base := by repeat (first | exact hy.base | apply BaseRegs.st _ (by decide))
        rU_eq := by wram_simp [hy.rU_eq]
        rRowU_eq := by wram_simp
        rRowUp_eq := by wram_simp [Nat.pow_zero]
        rSub_eq := by
          wram_simp [widthMinUpTo, Nat.not_lt_zero, Finset.filter_false, Finset.not_nonempty_empty,
            dite_false]
        mem_eq := rfl }
  -- Scan all `n` candidate last variables via `widthInnerBody`.
  have hinner : ∃ z1, ExecWithin w (.loop (.lt rRowU rN) widthInnerBody) d2 z1
      ((x.arity - 0) * (11 + 2) + 2) ∧ WidthInnerInv x S y.mem x.arity z1 ∧
      z1.regs rRowU = x.arity := by
    rw [← hd2_rRowU]
    apply ExecWithin.loop_count (index := rRowU) (limit := rN) (N := x.arity) (T := 11)
      (WidthInnerInv x S y.mem)
    · exact fun _ hd => hd.base.n
    · exact fun _ hd hilt => exec_widthInnerBody x hw hS_lt hilt hy.dp_eq hd
    · omega
    · simpa only [hd2_rRowU] using hd2_Iin
  wram_call hinner with z1 ⟨hz1I, _⟩
  have hmin_all : widthMinUpTo x S x.arity =
      (maskToFinset (n := x.arity) S).inf' hS_ne
        fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v) := by
    have hfilt : ((maskToFinset (n := x.arity) S).filter
        fun v : Fin x.arity => v.val < x.arity) = maskToFinset (n := x.arity) S := by
      ext v
      simp
    simp only [widthMinUpTo, hfilt, dite_eq_left hS_ne]
  have hcnt_comp : z1.mem (cntBase x.arity + (2 ^ x.arity - 1 - S)) =
      (subfunctions x.function (maskToFinset (n := x.arity) S)ᶜ).card := by
    rw [hz1I.mem_eq, hy.cnt_eq (2 ^ x.arity - 1 - S) (by omega), maskToFinset_compl hS_lt]
  have hfallS : Fits w (2 ^ x.arity - 1 - S) := obdd_addr_fits hw (by omega)
  have hfcntS : Fits w (cntBase x.arity + (2 ^ x.arity - 1 - S)) :=
    obdd_addr_fits hw (by wram_omega)
  have hfdpS : Fits w (dpBase x.arity + S) := obdd_addr_fits hw (by wram_omega)
  have hfS1 : Fits w (S + 1) := obdd_addr_fits hw (by omega)
  -- Combine `widthMinUpTo` with `countArr[allM - S]` and store `dpArr[S]`.
  have hupd_mem (v : ℕ) (hmax_eq : widthDP x.function (maskToFinset (n := x.arity) S) = v) :
      (∀ T < S + 1, Function.update z1.mem (dpBase x.arity + S) v (dpBase x.arity + T) =
        widthDP x.function (maskToFinset (n := x.arity) T)) ∧
      (∀ U < 2 ^ x.arity, Function.update z1.mem (dpBase x.arity + S) v (cntBase x.arity + U) =
        (subfunctions x.function (maskToFinset (n := x.arity) U)).card) := by
    refine ⟨fun T hT => ?_, fun U hU => ?_⟩
    · by_cases hTS : T = S
      · subst hTS
        rw [Function.update_self, hmax_eq]
      · update_simp
        rw [hz1I.mem_eq]
        exact hy.dp_eq T (by omega)
    · update_simp
      rw [hz1I.mem_eq]
      exact hy.cnt_eq U hU
  have hfinish (v : ℕ) (hv : widthDP x.function (maskToFinset (n := x.arity) S) = v)
      {d' : Data 28} (hdb' : BaseRegs x d') (hdU' : d'.regs rU = S + 1)
      (hdm' : d'.mem = Function.update z1.mem (dpBase x.arity + S) v) :
      WidthDPInv x (S + 1) d' ∧ d'.regs rU = S + 1 := by
    obtain ⟨hdp_u, hcnt_u⟩ := hupd_mem v hv
    exact ⟨{
      lim_pos := by omega
      base := hdb'
      rU_eq := hdU'
      dp_eq := fun T hT => hdm' ▸ hdp_u T hT
      cnt_eq := fun U hU => hdm' ▸ hcnt_u U hU
    }, hdU'⟩
  wram_exec [hz1I.base.all, hz1I.base.cntB, hz1I.base.dpB, hz1I.base.one,
    hz1I.rU_eq, hz1I.rSub_eq, hcnt_comp, hmin_all]
  · exact hfinish _ ((widthDP_eq_of_nonempty x.function hS_ne).trans (max_eq_left (le_of_lt ‹_›)))
      (by repeat (first | exact hz1I.base | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)))
      (by wram_simp) (by simp only [Data.set_mem, Data.write_mem])
  · exact hfinish _
      ((widthDP_eq_of_nonempty x.function hS_ne).trans (max_eq_right (Nat.le_of_not_lt ‹_›)))
      (by repeat (first | exact hz1I.base | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)))
      (by wram_simp) (by simp only [Data.set_mem, Data.write_mem])

/-- Execution of `widthDPCode` starting from the canonicalized subcube table. -/
private theorem exec_widthDPCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w)
    {d0 : Data 28} (hb : BaseRegs x d0) (hc : CanonUpTo x (2 ^ x.arity) d0.mem) :
    ∃ y, ExecWithin w widthDPCode d0 y (15 * x.arity * 2 ^ x.arity + 23 * 2 ^ x.arity + 18) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ PermOBDDWidthMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set N := 2 ^ x.arity
  have hfcntAll : Fits w (cntBase x.arity + (N - 1)) := obdd_addr_fits hw (by wram_omega)
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hcnt_all : d0.mem (cntBase x.arity + (N - 1)) = widthDP x.function ∅ := by
    rw [hc.cnt (N - 1) (by omega), widthDP_empty, maskToFinset_all]
  unfold widthDPCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.cntB, hb.all, hb.dpB, hcnt_all]
  refine WP.name fun d1 hd1 => ?_
  have hd1_rU : d1.regs rU = 1 := hd1 ▸ (by wram_simp)
  have hd1_I : WidthDPInv x 1 d1 := by
    subst hd1
    refine
      { lim_pos := le_rfl
        base := by repeat (first | exact hb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide))
        rU_eq := by wram_simp
        dp_eq := ?_
        cnt_eq := ?_ }
    · intro S hS
      obtain rfl : S = 0 := by omega
      rw [maskToFinset_zero]
      simpa only [Data.set_mem, Data.write_mem, Nat.add_zero, Function.update_self] using hcnt_all
    · intro U hU
      update_simp
      exact hc.cnt U hU
  -- Run the outer subset-DP counting loop over `S = 1 .. 2 ^ n - 1`.
  have hloop : ∃ z, ExecWithin w (.loop (.lt rU rTwoN) widthOuterBody) d1 z
      ((N - 1) * ((13 * x.arity + 21) + 2) + 2) ∧ WidthDPInv x N z ∧ z.regs rU = N := by
    rw [← hd1_rU]
    apply ExecWithin.loop_count (index := rU) (limit := rTwoN) (N := N) (T := 13 * x.arity + 21)
      (WidthDPInv x)
    · exact fun _ hy => hy.base.twoN
    · exact fun _ hy hlt => exec_widthOuterBody x hw hlt hy
    · omega
    · simpa only [hd1_rU] using hd1_I
  wram_call hloop with z ⟨hzI, _⟩
  have hdp_all : z.mem (dpBase x.arity + (2 ^ x.arity - 1)) = widthDP x.function Finset.univ := by
    rw [hzI.dp_eq (N - 1) (by omega), maskToFinset_all]
  have hmul_le : (N - 1) * (13 * x.arity + 21 + 2) ≤ 15 * x.arity * N + 23 * N := by
    have h1 : (N - 1) * (13 * x.arity + 21 + 2) ≤ N * (13 * x.arity + 23) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have h2 : N * (13 * x.arity + 23) = 13 * x.arity * N + 23 * N := by ring
    have h3 : 13 * x.arity * N ≤ 15 * x.arity * N := Nat.mul_le_mul_right N (by omega)
    omega
  wram_call (exec_dpDecisionCode x hw hzI.base hdp_all) with y ⟨hy1, hyiff⟩
  exact ⟨by omega, hy1, hyiff.trans (mem_permOBDDWidthMCSP_iff_widthDP_le x).symm⟩

end OBDDReg

/-- Structured Word-RAM decider for `PermOBDDWidthMCSP`. -/
def permOBDDWidthCode : Code .standard 28 :=
  ram[ ⟪OBDDReg.canonicalizeCode⟫; ⟪OBDDReg.widthDPCode⟫ ]

/-- Structured execution bound for `permOBDDWidthCode` (`≤ 64 * (n + 1) * 3 ^ n + 255`). -/
theorem permOBDDWidthCode_exec (x : MCSP.Instance) {w : ℕ} (hw : 2 * x.arity + 4 ≤ w) :
    permOBDDWidthCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ PermOBDDWidthMCSP) (64 * (x.arity + 1) * 3 ^ x.arity + 255) := by
  obtain ⟨y1, he1, hb1, hc1⟩ := OBDDReg.exec_canonicalizeCode x hw
  obtain ⟨y2, he2, hle, hiff⟩ := OBDDReg.exec_widthDPCode x hw hb1 hc1
  refine ⟨y2, (he1.seq he2).mono ?_, hle, hiff⟩
  cases hn : x.arity with
  | zero => simp
  | succ m =>
    have h23 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
    have h23n : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * 3 ^ (m + 1) := Nat.mul_le_mul_left _ h23
    have hge1 : 3 ^ (m + 1) ≤ (m + 1) * 3 ^ (m + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    have hexp : 64 * (m + 1 + 1) * 3 ^ (m + 1) =
        64 * ((m + 1) * 3 ^ (m + 1)) + 64 * 3 ^ (m + 1) := by ring
    have h15 : 15 * (m + 1) * 2 ^ (m + 1) = 15 * ((m + 1) * 2 ^ (m + 1)) := by ring
    omega

end Cslib.MCSP
