/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.CartesianTree
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.LCAProgram

import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Linear-Time Word-RAM Cartesian Tree and End-to-End `O(n + q)` General Array RMQ

This module implements the linear-time Word-RAM monotonic-stack Cartesian tree builder
(`cartesianBuildCode`), its linear-time CSR converter (`cartesianToCSRCode`), and the complete
end-to-end Farach-Colton–Bender `⟨O(n), O(1)⟩` general-array RMQ program (`rmqCode` /
`rmqProgram`) over `Cslib.WordRAM.Basis.standard` (`Fin 28`).

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.optFinVal`: Word-RAM encoding of
  `Option (Fin n)` (`none ↦ n`, `some u ↦ u.val`).
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianBuildCode`,
  `cartesianToCSRCode`: linear-time Word-RAM Cartesian tree builder and CSR converter.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RMQInput`, `encodeRMQInput`,
  `rmqBatchAnswers`: canonical general-array batch RMQ input/output specification.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.rmqCode`, `rmqProgram`: end-to-end
  `O(n + q)` Word-RAM general RMQ program.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianBuildCode_spec`: constructs the
  Cartesian tree arrays `(left, right)` and root in `60 * n + 12` instructions via the potential
  `2 * (n - i) + stack.length`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianToCSRCode_spec`: converts
  `(left, right)` to CSR `(childOffset, flatChildren)` in `22 * n + 12` instructions.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.rmqCode_exec`,
  `rmqProgram_computesListInTime`: end-to-end `640 * n + 87 * q + 142` instruction certificate
  from `State.init`, with `¬ReadsWidth` and `IsRandFree`.

## Implementation notes

* `rmqCode` composes `rmqBuildTourCode` (Cartesian tree + CSR + Euler tour in `146 * n + 69`
  instructions) directly with `lcaIndexAndQueryCode` (`494 * n + 87 * q + 72` instructions).
* `rmqBuildTourCode_spec` and `init_rmq_mem` avoid `let` bindings in theorem statements and
  use `init_mem_of_pos` + `update_simp` throughout.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Reg

/-! ### Linear-Time Word-RAM Cartesian Tree Builder -/

/-- Push/attach subroutine of `cartesianStepCode`: sets `left[i] := last`, `right[i] := n`,
attaches `i` as the right child of the stack top (if nonempty), pushes `i`, and advances `i`. -/
private def cartesianPushCode : Code .standard 28 := ram[
  w8 ← blkSize + w0;
  *w8 ← w2;
  w8 ← blkSq + w0;
  *w8 ← nVerts;
  if zero < w1 then [
    w8 ← w1 - one;
    w8 ← numBlk + w8;
    w8 ← *w8;
    w8 ← blkSq + w8;
    *w8 ← w0
  ] else [
    w8 ← zero
  ];
  w8 ← numBlk + w1;
  *w8 ← w0;
  w1 ← w1 + one;
  w2 ← nVerts;
  w0 ← w0 + one ]

/-- One step of the single-loop linear-time monotonic-stack Cartesian tree builder: either pops a
strictly larger stack top (setting `last := top`) or pushes the current index `i`. -/
private def cartesianStepCode : Code .standard 28 := ram[
  if zero < w1 then [
    w3 ← w1 - one;
    w4 ← numBlk + w3;
    w4 ← *w4;
    w5 ← padBase + w0;
    w5 ← *w5;
    w6 ← padBase + w4;
    w6 ← *w6;
    if w5 < w6 then [
      w2 ← w4;
      w1 ← w3
    ] else [
      ⟪cartesianPushCode⟫
    ]
  ] else [
    ⟪cartesianPushCode⟫
  ] ]

/-- Linear-time Word-RAM monotonic-stack Cartesian tree builder: takes `n` in `nVerts`, `arrBase`
in `w0`, and `ctBase` in `w1`, writing `left[0..n-1]` at `ctBase` (`none` = `n`), `right[0..n-1]`
at `ctBase + n`, and returning `root.val` in `w0` and `ctBase` in `w1`. -/
def cartesianBuildCode : Code .standard 28 := ram[
  padBase ← w0;
  blkSize ← w1;
  blkSq ← w1 + nVerts;
  numBlk ← blkSq + nVerts;
  w0 ← zero;
  w1 ← zero;
  w2 ← nVerts;
  while w0 < nVerts do [
    ⟪cartesianStepCode⟫
  ];
  w0 ← *numBlk;
  w1 ← blkSize ]

/-- `cartesianBuildCode` never reads physical word width. -/
theorem cartesianBuildCode_not_readsWidth : ¬cartesianBuildCode.ReadsWidth := by decide

/-- `cartesianBuildCode` is deterministic (`rand`-free). -/
theorem cartesianBuildCode_isRandFree : cartesianBuildCode.IsRandFree := by decide

/-- Encoding of `Option (Fin n)` into Word-RAM cells (`none ↦ n`, `some u ↦ u.val`). -/
@[expose] def optFinVal {n : ℕ} : Option (Fin n) → ℕ
  | none => n
  | some u => u.val

/-- Loop invariant for `cartesianBuildCode` at index `i ≤ n`, remaining stack `rem`, and
last-popped option `last`. -/
private structure CartBuildInv {n : ℕ} (A : Fin n → ℕ) (arrBase ctBase : ℕ) (m0 : ℕ → ℕ)
    (i : ℕ) (hi : i ≤ n) (rem : List (Fin n)) (last : Option (Fin n)) (z : Data 28) : Prop where
  h0 : z.regs zero = 0
  h1 : z.regs one = 1
  h2 : z.regs two = 2
  hn : z.regs nVerts = n
  harr : z.regs padBase = arrBase
  hL : z.regs blkSize = ctBase
  hR : z.regs blkSq = ctBase + n
  hS : z.regs numBlk = ctBase + 2 * n
  hi_reg : z.regs w0 = i
  hsp_reg : z.regs w1 = rem.length
  hlast_reg : z.regs w2 = optFinVal last
  hsp_le : rem.length ≤ i
  hrem_lt : ∀ u ∈ rem, u.val < i
  hstk_mem : ∀ j (hj : j < rem.length),
    z.mem (ctBase + 2 * n + (rem.length - 1 - j)) = (rem[j]'hj).val
  hL_mem : ∀ u (hu : u < i),
    z.mem (ctBase + u) = optFinVal ((cartesianRun A i hi).left ⟨u, lt_of_lt_of_le hu hi⟩)
  hR_mem : ∀ u (hu : u < i),
    z.mem (ctBase + n + u) = optFinVal ((cartesianRun A i hi).right ⟨u, lt_of_lt_of_le hu hi⟩)
  hpop : ∀ (hlt : i < n),
    popWhileGt A ⟨i, hlt⟩ rem last = popWhileGt A ⟨i, hlt⟩ (cartesianRun A i hi).stack none
  hdone : i = n → rem = (cartesianRun A i hi).stack
  hframe : ∀ a, ¬(ctBase ≤ a ∧ a < ctBase + 3 * n) → z.mem a = m0 a

private theorem cartesianPushCode_spec {w n arrBase ctBase : ℕ} {A : Fin n → ℕ} {m0 : ℕ → ℕ}
    (hfit : Fits w (ctBase + 3 * n)) {i : ℕ} {hi : i ≤ n} {rem : List (Fin n)}
    {last : Option (Fin n)} {z z1 : Data 28}
    (hinv : CartBuildInv A arrBase ctBase m0 i hi rem last z)
    (hi_lt : i < n)
    (hstop : popWhileGt A ⟨i, hi_lt⟩ rem last = (last, rem))
    (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw0 : z1.regs w0 = i) (hw1 : z1.regs w1 = rem.length) (hw2 : z1.regs w2 = optFinVal last) :
    ∃ z', ExecWithin w cartesianPushCode z1 z' 17 ∧
      CartBuildInv A arrBase ctBase m0 (i + 1) hi_lt (⟨i, hi_lt⟩ :: rem) none z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 := by
  set st := cartesianRun A i hi
  have hpop_eq : popWhileGt A ⟨i, hi_lt⟩ st.stack none = (last, rem) :=
    (hinv.hpop hi_lt).symm.trans hstop
  have hrun_succ : cartesianRun A (i + 1) hi_lt = cartesianStep A st ⟨i, hi_lt⟩ := rfl
  have hst_R_i : st.right ⟨i, hi_lt⟩ = none := cartesianRun_right_eq_none A hi_lt
  have hz1_0 : z1.regs zero = 0 := (hregs_lt zero (by decide)).trans hinv.h0
  have hz1_1 : z1.regs one = 1 := (hregs_lt one (by decide)).trans hinv.h1
  have hz1_2 : z1.regs two = 2 := (hregs_lt two (by decide)).trans hinv.h2
  have hz1_n : z1.regs nVerts = n := (hregs_lt nVerts (by decide)).trans hinv.hn
  have hz1_arr : z1.regs padBase = arrBase := (hregs_lt padBase (by decide)).trans hinv.harr
  have hz1_L : z1.regs blkSize = ctBase := (hregs_lt blkSize (by decide)).trans hinv.hL
  have hz1_R : z1.regs blkSq = ctBase + n := (hregs_lt blkSq (by decide)).trans hinv.hR
  have hz1_S : z1.regs numBlk = ctBase + 2 * n := (hregs_lt numBlk (by decide)).trans hinv.hS
  have hf_Li : Fits w (ctBase + i) := hfit.of_le (by omega)
  have hf_Ri : Fits w (ctBase + n + i) := hfit.of_le (by omega)
  have hf_Ssp : Fits w (ctBase + 2 * n + rem.length) := hfit.of_le (by have := hinv.hsp_le; omega)
  have hf_sp1 : Fits w (rem.length + 1) := hfit.of_le (by have := hinv.hsp_le; omega)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by omega)
  refine (fun h : WP w cartesianPushCode z1 fun z' T_s =>
      T_s ≤ 17 ∧ CartBuildInv A arrBase ctBase m0 (i + 1) hi_lt (⟨i, hi_lt⟩ :: rem) none z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 =>
    let ⟨z', _, he, ht, hi', hfr, hd⟩ := h
    ⟨z', he.mono ht, hi', hfr, hd⟩) ?_
  cases hrem : rem with
  | nil =>
    -- Case 1: empty remaining stack, `i` becomes the new root.
    subst hrem
    have hw1_0 : z1.regs w1 = 0 := hw1
    wram_exec [cartesianPushCode, hz1_0, hz1_1, hz1_n, hz1_L, hz1_R, hz1_S, hw0, hw1_0, hw2,
      hf_Li, hf_Ri, hf_Ssp, hf_sp1, hf_i1]
    refine ⟨?_, fun r hr15 hr18 => by
        simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18]
        exact hregs_lt r hr18,
      by
        wram_simp [hinv.hi_reg, hinv.hsp_reg]
        omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        harr := by wram_simp [hz1_arr]
        hL := by wram_simp [hz1_L]
        hR := by wram_simp [hz1_R]
        hS := by wram_simp [hz1_S]
        hi_reg := by wram_simp
        hsp_reg := by
          wram_simp
          rfl
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := by simp
        hrem_lt := fun u hu => by
          simp only [List.mem_singleton] at hu
          subst hu
          dsimp only
          omega
        hstk_mem := fun j hj => by
          have hj0 : j = 0 := by
            simp at hj
            omega
          subst hj0
          simp only [List.length_singleton, Nat.sub_self, Nat.add_zero, List.getElem_cons_zero]
          update_simp
        hL_mem := fun u hu => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
          dsimp only
          by_cases hui : u = i
          · subst hui
            change _ = optFinVal (Function.update st.left ⟨u, hi_lt⟩ last ⟨u, hi_lt⟩)
            rw [Function.update_self]
            update_simp
          · have hne : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) ≠ ⟨i, hi_lt⟩ := fun h =>
              hui (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            update_simp
            rw [hmem_eq]
            exact hinv.hL_mem u (by omega)
        hR_mem := fun u hu => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
          dsimp only
          by_cases hui : u = i
          · subst hui
            update_simp
            rw [hst_R_i, optFinVal]
          · update_simp
            rw [hmem_eq]
            exact hinv.hR_mem u (by omega)
        hpop := fun hlt => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
        hdone := fun _ => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
        hframe := fun a ha => by
          update_simp
          rw [hmem_eq]
          exact hinv.hframe a ha }
  | cons p rest =>
    -- Case 2: nonempty remaining stack `p :: rest`, attach `i` as `right[p]` and push `i`.
    subst hrem
    have hp_lt : p.val < i := hinv.hrem_lt p (by simp)
    have hsp_pos : 0 < (p :: rest).length := Nat.succ_pos _
    have hsp_le_i : (p :: rest).length ≤ i := hinv.hsp_le
    have hmem_top : z1.mem (ctBase + 2 * n + ((p :: rest).length - 1)) = p.val := by
      rw [hmem_eq]
      have h0 := hinv.hstk_mem 0 (by simp)
      simpa using h0
    have hf_sp1' : Fits w ((p :: rest).length - 1) := hfit.of_le (by omega)
    have hf_Stop : Fits w (ctBase + 2 * n + ((p :: rest).length - 1)) := hfit.of_le (by omega)
    have hf_Rp : Fits w (ctBase + n + p.val) := hfit.of_le (by omega)
    wram_exec [cartesianPushCode, hz1_0, hz1_1, hz1_n, hz1_L, hz1_R, hz1_S, hw0, hw1, hw2,
      hsp_pos, hmem_top, hf_Li, hf_Ri, hf_Ssp, hf_sp1, hf_i1, hf_sp1', hf_Stop, hf_Rp]
    refine ⟨?_, fun r hr15 hr18 => by
        simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18]
        exact hregs_lt r hr18,
      by
        wram_simp [hinv.hi_reg, hinv.hsp_reg]
        omega⟩
    refine
      { h0 := by wram_simp [hz1_0]
        h1 := by wram_simp [hz1_1]
        h2 := by wram_simp [hz1_2]
        hn := by wram_simp [hz1_n]
        harr := by wram_simp [hz1_arr]
        hL := by wram_simp [hz1_L]
        hR := by wram_simp [hz1_R]
        hS := by wram_simp [hz1_S]
        hi_reg := by wram_simp
        hsp_reg := by
          wram_simp
          rfl
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := by
          have := hinv.hsp_le
          simp at this ⊢
          omega
        hrem_lt := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · dsimp only
            omega
          · exact lt_trans (hinv.hrem_lt u hu') (Nat.lt_succ_self i)
        hstk_mem := fun j hj => by
          cases j with
          | zero =>
            simp only [List.length_cons, List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
            update_simp
          | succ j =>
            have hj_old : j < (p :: rest).length := by
              simp only [List.length_cons] at hj ⊢
              omega
            simp only [List.length_cons, List.getElem_cons_succ]
            have hidx : rest.length + 1 + 1 - 1 - (j + 1) = rest.length - j := by omega
            rw [hidx]
            update_simp
            rw [hmem_eq]
            have h0 := hinv.hstk_mem j hj_old
            simpa [List.length_cons] using h0
        hL_mem := fun u hu => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
          dsimp only
          by_cases hui : u = i
          · subst hui
            change _ = optFinVal (Function.update st.left ⟨u, hi_lt⟩ last ⟨u, hi_lt⟩)
            rw [Function.update_self]
            update_simp
          · have hne : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) ≠ ⟨i, hi_lt⟩ := fun h =>
              hui (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            update_simp
            rw [hmem_eq]
            exact hinv.hL_mem u (by omega)
        hR_mem := fun u hu => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
          dsimp only
          by_cases hup : u = p.val
          · have hfin : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) = p := Fin.ext hup
            rw [hfin, Function.update_self, optFinVal]
            update_simp
          · have hne_p : (⟨u, lt_of_lt_of_le hu hi_lt⟩ : Fin n) ≠ p := fun h =>
              hup (congrArg Fin.val h)
            rw [Function.update_of_ne hne_p]
            by_cases hui : u = i
            · subst hui
              update_simp
              rw [hst_R_i, optFinVal]
            · update_simp
              rw [hmem_eq]
              exact hinv.hR_mem u (by omega)
        hpop := fun hlt => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
        hdone := fun _ => by
          rw [hrun_succ]
          unfold cartesianStep
          rw [hpop_eq]
        hframe := fun a ha => by
          update_simp
          rw [hmem_eq]
          exact hinv.hframe a ha }

private theorem cartesianStepCode_spec {w n arrBase ctBase : ℕ} {A : Fin n → ℕ} {m0 : ℕ → ℕ}
    (harr_disj : arrBase + n ≤ ctBase) (hfit : Fits w (ctBase + 3 * n))
    (harr_mem : ∀ u (hu : u < n), m0 (arrBase + u) = A ⟨u, hu⟩)
    {i : ℕ} {hi : i ≤ n} {rem : List (Fin n)} {last : Option (Fin n)} {z : Data 28}
    (hinv : CartBuildInv A arrBase ctBase m0 i hi rem last z) (hi_lt : i < n) :
    ∃ z' i', ∃ (hi' : i' ≤ n), ∃ rem' last', ExecWithin w cartesianStepCode z z' 28 ∧
      CartBuildInv A arrBase ctBase m0 i' hi' rem' last' z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 := by
  refine (fun h : WP w cartesianStepCode z fun z' T_s =>
      T_s ≤ 28 ∧ ∃ i', ∃ (hi' : i' ≤ n), ∃ rem' last',
        CartBuildInv A arrBase ctBase m0 i' hi' rem' last' z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        2 * (n - z'.regs w0) + z'.regs w1 < 2 * (n - z.regs w0) + z.regs w1 =>
    let ⟨z', _, he, ht, i', hi', rem', last', hci, hfr, hd⟩ := h
    ⟨z', i', hi', rem', last', he.mono ht, hci, hfr, hd⟩) ?_
  cases hrem : rem with
  | nil =>
    have hsp0 : z.regs w1 = 0 := by simpa [hrem] using hinv.hsp_reg
    wram_exec [cartesianStepCode, hinv.h0, hsp0]
    refine WP.of_spec (cartesianPushCode_spec hfit (z := z) (hrem ▸ hinv) hi_lt rfl rfl
      (fun _ _ => rfl) hinv.hi_reg (by simpa [hrem] using hinv.hsp_reg) hinv.hlast_reg) ?_
    rintro z' ⟨hci, hfr, hd⟩
    exact ⟨by omega, i + 1, hi_lt, [⟨i, hi_lt⟩], none, hci, hfr, hd⟩
  | cons top rest =>
    subst hrem
    have hsp_eq : z.regs w1 = (top :: rest).length := hinv.hsp_reg
    have hsp_pos : 0 < (top :: rest).length := Nat.succ_pos _
    have hsp_le_i : (top :: rest).length ≤ i := hinv.hsp_le
    have hmem_top : z.mem (ctBase + 2 * n + ((top :: rest).length - 1)) = top.val := by
      have h0 := hinv.hstk_mem 0 (by simp)
      simpa using h0
    have hmem_Ai : z.mem (arrBase + i) = A ⟨i, hi_lt⟩ := by
      rw [hinv.hframe _ (by omega)]
      exact harr_mem i hi_lt
    have hmem_At : z.mem (arrBase + top.val) = A top := by
      rw [hinv.hframe _ (by omega)]
      exact harr_mem top.val top.isLt
    have hf_sp1 : Fits w ((top :: rest).length - 1) := hfit.of_le (by omega)
    have hf_Stop : Fits w (ctBase + 2 * n + ((top :: rest).length - 1)) := hfit.of_le (by omega)
    have hf_Ai : Fits w (arrBase + i) := hfit.of_le (by omega)
    have hf_At : Fits w (arrBase + top.val) := hfit.of_le (by omega)
    wram_exec [cartesianStepCode, hinv.h0, hinv.h1, hinv.harr, hinv.hS, hinv.hi_reg, hsp_eq,
      hsp_pos, hmem_top, hmem_Ai, hmem_At, hf_sp1, hf_Stop, hf_Ai, hf_At]
    · -- Pop branch: `A ⟨i, hi_lt⟩ < A top`.
      refine ⟨i, hi, rest, some top, ?_, fun r hr15 hr18 => by
          simp (discharger := decide) only [regs_set_of_lt18 hr18],
        by
          wram_simp [hinv.hi_reg, hsp_eq]
          omega⟩
      refine
        { h0 := by wram_simp [hinv.h0]
          h1 := by wram_simp [hinv.h1]
          h2 := by wram_simp [hinv.h2]
          hn := by wram_simp [hinv.hn]
          harr := by wram_simp [hinv.harr]
          hL := by wram_simp [hinv.hL]
          hR := by wram_simp [hinv.hR]
          hS := by wram_simp [hinv.hS]
          hi_reg := by wram_simp [hinv.hi_reg]
          hsp_reg := by
            wram_simp
            simp
          hlast_reg := by wram_simp [optFinVal]
          hsp_le := by
            simp at hsp_le_i
            omega
          hrem_lt := fun u hu => hinv.hrem_lt u (List.mem_cons_of_mem top hu)
          hstk_mem := fun j hj => by
            wram_simp
            have h0 := hinv.hstk_mem (j + 1) (Nat.succ_lt_succ hj)
            have hidx : rest.length - 1 - j = (top :: rest).length - 1 - (j + 1) := by
              simp
              omega
            rw [hidx]
            exact h0
          hL_mem := by
            wram_simp
            exact hinv.hL_mem
          hR_mem := by
            wram_simp
            exact hinv.hR_mem
          hpop := fun hlt => by
            have h1 := hinv.hpop hlt
            dsimp only [popWhileGt] at h1
            simpa [hc] using h1
          hdone := fun h => by omega
          hframe := by
            wram_simp
            exact hinv.hframe }
    · -- Push branch: `¬(A ⟨i, hi_lt⟩ < A top)`.
      have hstop : popWhileGt A ⟨i, hi_lt⟩ (top :: rest) last = (last, top :: rest) := by
        simp [popWhileGt, hc]
      refine WP.of_spec (cartesianPushCode_spec hfit (z := z) hinv hi_lt hstop rfl
        (fun r hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18])
        (by wram_simp [hinv.hi_reg]) (by wram_simp [hsp_eq]) (by wram_simp [hinv.hlast_reg])) ?_
      rintro z' ⟨hci, hfr, hd⟩
      exact ⟨by omega, i + 1, hi_lt, ⟨i, hi_lt⟩ :: top :: rest, none, hci, hfr, hd⟩

/-- **Linear-time Word-RAM Cartesian tree theorem:** `cartesianBuildCode` constructs the exact
Cartesian tree of `A : Fin n → ℕ` (`1 ≤ n`) in `60 * n + 12` instructions, writing `left` and
`right` child arrays into `[ctBase, ctBase + 2 * n)` and returning `(cartesianTree A hn).root` in
`w0` and `ctBase` in `w1`. -/
theorem cartesianBuildCode_spec {w n arrBase ctBase : ℕ} (A : Fin n → ℕ) (hn : 1 ≤ n)
    (harr_disj : arrBase + n ≤ ctBase) (hfit : Fits w (ctBase + 3 * n))
    {x : Data 28}
    (harr_mem : ∀ u (hu : u < n), x.mem (arrBase + u) = A ⟨u, hu⟩)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = arrBase) (hw1 : x.regs w1 = ctBase) :
    ∃ y, ExecWithin w cartesianBuildCode x y (60 * n + 12) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      y.regs w0 = (cartesianTree A hn).root.val ∧ y.regs w1 = ctBase ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ u : Fin n, y.mem (ctBase + u.val) = optFinVal ((cartesianRun A n le_rfl).left u) ∧
        y.mem (ctBase + n + u.val) = optFinVal ((cartesianRun A n le_rfl).right u)) ∧
      (∀ a, ¬(ctBase ≤ a ∧ a < ctBase + 3 * n) → y.mem a = x.mem a) := by
  have hf_R : Fits w (ctBase + n) := hfit.of_le (by omega)
  have hf_S : Fits w (ctBase + n + n) := hfit.of_le (by omega)
  wram_exec [cartesianBuildCode, h0, h1, h2, hn_reg, hw0, hw1, hf_R, hf_S]
  let I (z : Data 28) : Prop :=
    (∃ i, ∃ (hi : i ≤ n), ∃ rem last, CartBuildInv A arrBase ctBase x.mem i hi rem last z) ∧
    ∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z.regs r = x.regs r
  let meas (z : Data 28) : ℕ := 2 * (n - z.regs w0) + z.regs w1
  let z0 : Data 28 :=
    (((((((x.set padBase arrBase).set blkSize ctBase).set blkSq (ctBase + n)).set
      numBlk (ctBase + n + n)).set w0 0).set w1 0).set w2 n)
  have hinit : I z0 := by
    refine ⟨⟨0, Nat.zero_le n, [], none, ?_⟩, fun r hr15 hr18 => by
      dsimp only [z0]
      simp (discharger := decide) only [regs_set_of_lt18 hr18, regs_set_of_ge15 hr15]⟩
    dsimp only [z0]
    exact
      { h0 := by wram_simp [h0]
        h1 := by wram_simp [h1]
        h2 := by wram_simp [h2]
        hn := by wram_simp [hn_reg]
        harr := by wram_simp
        hL := by wram_simp
        hR := by wram_simp
        hS := by
          wram_simp
          omega
        hi_reg := by wram_simp
        hsp_reg := by
          wram_simp
          rfl
        hlast_reg := by wram_simp [optFinVal]
        hsp_le := Nat.zero_le 0
        hrem_lt := fun _ h => by simp at h
        hstk_mem := fun _ hj => by simp at hj
        hL_mem := fun _ hu => by omega
        hR_mem := fun _ hu => by omega
        hpop := fun _ => rfl
        hdone := fun h => by omega
        hframe := fun _ _ => by wram_simp }
  refine WP.of_spec (ExecWithin.loop_invariant (T := 28) I meas
    (fun s ⟨⟨i, hi, rem, last, hinv⟩, hfr⟩ hc => by
      have hi_lt : i < n := by simpa only [Cond.holds_lt, hinv.hi_reg, hinv.hn] using hc
      obtain ⟨s', i', hi', rem', last', he, hinv', hfr', hdec⟩ :=
        cartesianStepCode_spec harr_disj hfit harr_mem hinv hi_lt
      exact ⟨s', he, ⟨⟨i', hi', rem', last', hinv'⟩,
        fun r hr15 hr18 => (hfr' r hr15 hr18).trans (hfr r hr15 hr18)⟩, hdec⟩)
    hinit) ?_
  rintro y1 ⟨⟨⟨i, hi, rem, last, hinv⟩, hfr⟩, hstop⟩
  have hi_eq : i = n := by
    simp only [Cond.holds_lt, hinv.hi_reg, hinv.hn, not_lt] at hstop
    omega
  subst hi_eq
  have hrem_eq : rem = (cartesianRun A i le_rfl).stack := hinv.hdone rfl
  have hne : rem ≠ [] := by
    rw [hrem_eq]
    exact cartesianRun_stack_ne_nil A hn
  have hrt_mem : y1.mem (ctBase + 2 * i) = (cartesianTree A hn).root.val := by
    have h0 := hinv.hstk_mem (rem.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)
    rw [Nat.sub_self, Nat.add_zero] at h0
    rw [h0]
    have hlast : rem[rem.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) =
        rem.getLast hne := (List.getLast_eq_getElem hne).symm
    rw [hlast, cartesianTree_root_eq]
    congr 1
    simp [hrem_eq]
  wram_exec [hinv.hS, hinv.hL, hrt_mem]
  have hmeas_z0 : meas z0 = 2 * i := by
    dsimp only [meas, z0]
    wram_simp
  refine ⟨by
      change 1 + 1 + (meas z0 * (28 + 2) + 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 60 * i + 12
      rw [hmeas_z0]
      omega,
    by wram_simp [hinv.h0], by wram_simp [hinv.h1], by wram_simp [hinv.h2],
    by wram_simp [hinv.hn], by wram_simp, by wram_simp,
    fun r hr15 hr18 => by
      simp (discharger := decide) only [regs_set_of_lt18 hr18]
      exact hfr r hr15 hr18,
    fun u => by
      wram_simp
      exact ⟨hinv.hL_mem u.val u.isLt, hinv.hR_mem u.val u.isLt⟩,
    by
      wram_simp
      exact hinv.hframe⟩

/-! ### Linear-Time Cartesian-to-CSR Conversion -/

/-- One step of `cartesianToCSRCode`: emits `offset[u]` and appends `left[u]` / `right[u]`
(when `< n`) to `flatChildren`. -/
private def cartesianToCSRStepCode : Code .standard 28 := ram[
  w4 ← numBlk + w0;
  *w4 ← w1;
  w4 ← blkSize + w0;
  w4 ← *w4;
  if w4 < nVerts then [
    w5 ← padBase + w1;
    *w5 ← w4;
    w1 ← w1 + one
  ] else [
    w4 ← w4
  ];
  w4 ← blkSq + w0;
  w4 ← *w4;
  if w4 < nVerts then [
    w5 ← padBase + w1;
    *w5 ← w4;
    w1 ← w1 + one
  ] else [
    w4 ← w4
  ];
  w0 ← w0 + one ]

/-- Linear-time converter from `(left, right)` Cartesian tree arrays at `ctBase` to CSR `(offset,
flatChildren)` at `offBase = ctBase + 3 * n` and `childBase = ctBase + 4 * n + 1`. -/
def cartesianToCSRCode : Code .standard 28 := ram[
  blkSize ← w0;
  blkSq ← w0 + nVerts;
  numBlk ← blkSq + nVerts;
  numBlk ← numBlk + nVerts;
  padBase ← numBlk + nVerts;
  padBase ← padBase + one;
  w0 ← zero;
  w1 ← zero;
  while w0 < nVerts do [
    ⟪cartesianToCSRStepCode⟫
  ];
  w4 ← numBlk + nVerts;
  *w4 ← w1 ]

/-- `cartesianToCSRCode` never reads physical word width. -/
theorem cartesianToCSRCode_not_readsWidth : ¬cartesianToCSRCode.ReadsWidth := by decide

/-- `cartesianToCSRCode` is deterministic (`rand`-free). -/
theorem cartesianToCSRCode_isRandFree : cartesianToCSRCode.IsRandFree := by decide

/-- **Linear-time Word-RAM Cartesian-to-CSR theorem:** `cartesianToCSRCode` converts the `(left,
right)` arrays at `[ctBase, ctBase + 2 * n)` into the exact CSR arrays `(childOffset, flatChildren)`
of `cartesianTree A hn` at `[ctBase + 3 * n, ctBase + 5 * n)` in `22 * n + 12` instructions. -/
theorem cartesianToCSRCode_spec {w n ctBase : ℕ} (A : Fin n → ℕ) (hn : 1 ≤ n)
    (hfit : Fits w (ctBase + 5 * n)) {x : Data 28}
    (hLR : ∀ u : Fin n, x.mem (ctBase + u.val) = optFinVal ((cartesianRun A n le_rfl).left u) ∧
      x.mem (ctBase + n + u.val) = optFinVal ((cartesianRun A n le_rfl).right u))
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = ctBase) :
    ∃ y, ExecWithin w cartesianToCSRCode x y (22 * n + 12) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nVerts = n ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ u ≤ n, y.mem (ctBase + 3 * n + u) = (cartesianTree A hn).childOffset u) ∧
      (∀ e (he : e < n - 1), y.mem (ctBase + 4 * n + 1 + e) =
        ((cartesianTree A hn).flatChildren[e]'(by
          rw [RootedTree.length_flatChildren]; exact he)).val) ∧
      (∀ a, ¬(ctBase + 3 * n ≤ a ∧ a < ctBase + 5 * n) → y.mem a = x.mem a) := by
  set T := cartesianTree A hn
  set st := cartesianRun A n le_rfl
  set offB := ctBase + 3 * n
  set chB := ctBase + 4 * n + 1
  wram_exec * [cartesianToCSRCode, h0, h1, hn_reg, hw0]
  have hoff_eq : ctBase + n + n + n = offB := by omega
  have hch_eq_base : offB + n + 1 = chB := by omega
  wram_loop_count
    (fun u z => u ≤ n ∧ z.regs w1 = T.childOffset u ∧
      (∀ k < u, z.mem (offB + k) = T.childOffset k) ∧
      (∀ e (he : e < n - 1), e < T.childOffset u → z.mem (chB + e) =
        (T.flatChildren[e]'(by rw [T.length_flatChildren]; exact he)).val) ∧
      (∀ a, ¬(offB ≤ a ∧ a < ctBase + 5 * n) → z.mem a = x.mem a))
    limit n cost 20 [hn_reg, Nat.zero_le]
  · exact ⟨by simp [RootedTree.childOffset], fun _ _ h => by simp [RootedTree.childOffset] at h⟩
  · intro u hu_lt vr mem hu ⟨hu_le, hze, hzoff, hzch, hzout⟩
    have hoff_succ : T.childOffset (u + 1) = T.childOffset u + (T.children ⟨u, hu_lt⟩).length :=
      T.childOffset_succ hu_lt
    have hoff_u1_le : T.childOffset (u + 1) ≤ n - 1 := by
      rw [← T.childOffset_n]
      exact T.childOffset_mono hu_lt
    have hL_eq : mem (ctBase + u) = optFinVal (st.left ⟨u, hu_lt⟩) := by
      rw [hzout _ (by omega)]
      exact (hLR ⟨u, hu_lt⟩).1
    have hR_eq : mem (ctBase + n + u) = optFinVal (st.right ⟨u, hu_lt⟩) := by
      rw [hzout _ (by omega)]
      exact (hLR ⟨u, hu_lt⟩).2
    have hch_eq : T.children ⟨u, hu_lt⟩ = (st.left ⟨u, hu_lt⟩).toList ++
        (st.right ⟨u, hu_lt⟩).toList := cartesianTree_children_eq A hn ⟨u, hu_lt⟩
    -- Case-split on the four `(left[u], right[u])` combinations.
    cases hstL : st.left ⟨u, hu_lt⟩ <;> cases hstR : st.right ⟨u, hu_lt⟩
    · have hch_nil : (T.children ⟨u, hu_lt⟩).length = 0 := by simp [hch_eq, hstL, hstR]
      have hL_u : mem (ctBase + u) = n := by rw [hL_eq, hstL, optFinVal]
      have hR_u : mem (ctBase + n + u) = n := by rw [hR_eq, hstR, optFinVal]
      wram_exec * [cartesianToCSRStepCode, h1, hn_reg, hoff_eq, hu, hze, hL_u, hR_u]
      refine ⟨by wram_simp [hu], by omega, by wram_simp [hze, hoff_succ, hch_nil],
        fun k hk => ?_,
        fun e he he_lt => by
          have he' : e < T.childOffset u := by omega
          update_simp
          exact hzch e he he',
        fun a ha => by
          update_simp
          exact hzout a ha⟩
      by_cases hku : k = u
      · subst hku
        update_simp
      · update_simp
        exact hzoff k (by omega)
    · rename_i rc
      have hch_len : (T.children ⟨u, hu_lt⟩).length = 1 := by simp [hch_eq, hstL, hstR]
      have hflat0 := T.flatChildren_getElem ⟨u, hu_lt⟩ (by omega : 0 < _)
      have hflat0_val : (T.flatChildren[T.childOffset u]'hflat0.1).val = rc.val := by
        simpa [hch_eq, hstL, hstR] using congrArg Fin.val hflat0.2
      have hL_u : mem (ctBase + u) = n := by rw [hL_eq, hstL, optFinVal]
      have hR_u : mem (ctBase + n + u) = rc.val := by rw [hR_eq, hstR, optFinVal]
      wram_exec * [cartesianToCSRStepCode, h1, hn_reg, hoff_eq, hch_eq_base, hu, hze, hL_u, hR_u,
        rc.isLt]
      refine ⟨by wram_simp [hu], by omega, by wram_simp [hoff_succ, hch_len],
        fun k hk => ?_, fun e he he_lt => ?_, fun a ha => by
          update_simp
          simpa only [Data.havoc_mem] using hzout a ha⟩
      · by_cases hku : k = u
        · subst hku
          update_simp
        · update_simp
          simpa only [Data.havoc_mem] using hzoff k (by omega)
      · by_cases heo : e = T.childOffset u
        · subst heo
          update_simp
          exact hflat0_val.symm
        · update_simp
          simpa only [Data.havoc_mem] using hzch e he (by omega)
    · rename_i lc
      have hch_len : (T.children ⟨u, hu_lt⟩).length = 1 := by simp [hch_eq, hstL, hstR]
      have hflat0 := T.flatChildren_getElem ⟨u, hu_lt⟩ (by omega : 0 < _)
      have hflat0_val : (T.flatChildren[T.childOffset u]'hflat0.1).val = lc.val := by
        simpa [hch_eq, hstL, hstR] using congrArg Fin.val hflat0.2
      have hL_u : mem (ctBase + u) = lc.val := by rw [hL_eq, hstL, optFinVal]
      have hR_u : mem (ctBase + n + u) = n := by rw [hR_eq, hstR, optFinVal]
      wram_exec * [cartesianToCSRStepCode, h1, hn_reg, hoff_eq, hch_eq_base, hu, hze, hL_u, hR_u,
        lc.isLt]
      refine ⟨by wram_simp [hu], by omega, by wram_simp [hoff_succ, hch_len],
        fun k hk => ?_, fun e he he_lt => ?_, fun a ha => by
          update_simp
          simpa only [Data.havoc_mem] using hzout a ha⟩
      · by_cases hku : k = u
        · subst hku
          update_simp
        · update_simp
          simpa only [Data.havoc_mem] using hzoff k (by omega)
      · by_cases heo : e = T.childOffset u
        · subst heo
          update_simp
          exact hflat0_val.symm
        · update_simp
          simpa only [Data.havoc_mem] using hzch e he (by omega)
    · rename_i lc rc
      have hch_len : (T.children ⟨u, hu_lt⟩).length = 2 := by simp [hch_eq, hstL, hstR]
      have hflat0 := T.flatChildren_getElem ⟨u, hu_lt⟩ (by omega : 0 < _)
      have hflat0_val : (T.flatChildren[T.childOffset u]'hflat0.1).val = lc.val := by
        simpa [hch_eq, hstL, hstR] using congrArg Fin.val hflat0.2
      have hflat1 := T.flatChildren_getElem ⟨u, hu_lt⟩ (by omega : 1 < _)
      have hflat1_val : (T.flatChildren[T.childOffset u + 1]'hflat1.1).val = rc.val := by
        simpa [hch_eq, hstL, hstR] using congrArg Fin.val hflat1.2
      have hL_u : mem (ctBase + u) = lc.val := by rw [hL_eq, hstL, optFinVal]
      have hR_u : mem (ctBase + n + u) = rc.val := by rw [hR_eq, hstR, optFinVal]
      wram_exec * [cartesianToCSRStepCode, h1, hn_reg, hoff_eq, hch_eq_base, hu, hze, hL_u, hR_u,
        lc.isLt, rc.isLt]
      refine ⟨by wram_simp [hu], by omega, by wram_simp [hoff_succ, hch_len],
        fun k hk => ?_, fun e he he_lt => ?_, fun a ha => by
          update_simp
          simpa only [Data.havoc_mem] using hzout a ha⟩
      · by_cases hku : k = u
        · subst hku
          update_simp
        · update_simp
          simpa only [Data.havoc_mem] using hzoff k (by omega)
      · by_cases he1 : e = T.childOffset u + 1
        · subst he1
          update_simp
          exact hflat1_val.symm
        · by_cases he0 : e = T.childOffset u
          · subst he0
            update_simp
            exact hflat0_val.symm
          · update_simp
            simpa only [Data.havoc_mem] using hzch e he (by omega)
  · intro vr mem _ ⟨_, hye, hyoff, hych, hyout⟩
    wram_exec * [hn_reg, hoff_eq, hye]
    refine ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [hn_reg],
      fun r hr12 hr18 => ?_, fun u hu => ?_, fun e he => by
        update_simp
        exact hych e he (by rw [T.childOffset_n]; exact he),
      fun a ha => by
        update_simp
        exact hyout a ha⟩
    · have hpres : Code.Preserves r cartesianToCSRStepCode := by
        revert r hr12 hr18
        decide +kernel
      obtain ⟨hw0', hw1', hw4', hblk, hblkSq, hnb, hpad⟩ :
          r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w4 ∧ r ≠ blkSize ∧ r ≠ blkSq ∧ r ≠ numBlk ∧ r ≠ padBase := by
        revert r hr12 hr18
        decide +kernel
      wram_simp [hw0', hw1', hw4', hblk, hblkSq, hnb, hpad, Data.havoc_regs_of_preserves hpres]
    · by_cases hun : u = n
      · subst hun
        update_simp
      · update_simp
        exact hyoff u (by omega)

/-! ### General Array Batch RMQ Program (`O(n + q)` time from `State.init`) -/

/-- Batch general-array RMQ input instance: an arbitrary array `arr : Fin n → ℕ` (`0 < n`) and a
list of valid query ranges `(l, r)` with `l ≤ r`. -/
structure RMQInput where
  /-- Array length (`0 < n`). -/
  n : ℕ
  /-- Positivity proof (`0 < n`). -/
  n_pos : 0 < n
  /-- Arbitrary natural-number array `A : Fin n → ℕ`. -/
  arr : Fin n → ℕ
  /-- Query ranges `(l, r)` with `l ≤ r`. -/
  queries : List (Fin n × Fin n)
  /-- Every query satisfies `l ≤ r`. -/
  queries_le : ∀ p ∈ queries, p.1.val ≤ p.2.val

/-- Canonical Word-RAM input tape encoding for general array RMQ:
`[n, q, A[0], ..., A[n-1], l_0, r_0, ..., l_{q-1}, r_{q-1}]`. -/
@[expose] def encodeRMQInput (inp : RMQInput) : List ℕ :=
  [inp.n, inp.queries.length] ++ (List.finRange inp.n).map inp.arr ++
    inp.queries.flatMap (fun p => [p.1.val, p.2.val])

/-- Exact RMQ answer list computed via LCA on the Cartesian tree of `inp.arr`. -/
@[expose] def rmqBatchAnswers (inp : RMQInput) : List ℕ :=
  inp.queries.map (fun p => ((cartesianTree inp.arr inp.n_pos).lca p.1 p.2).val)

/-- Length of `rmqBatchAnswers inp` equals `inp.queries.length`. -/
theorem length_rmqBatchAnswers (inp : RMQInput) :
    (rmqBatchAnswers inp).length = inp.queries.length := by
  simp [rmqBatchAnswers]

/-- Every decoded answer of `rmqBatchAnswers inp` is `some k` where `k` is an exact RMQ minimum
index on `inp.arr`. -/
theorem decodeAnswer_rmqBatch (inp : RMQInput) {j : ℕ} (hj : j < inp.queries.length) :
    ∃ k, decodeAnswer (rmqBatchAnswers inp) j = some k ∧
      IsRMQ (fun m => if hm : m < inp.n then inp.arr ⟨m, hm⟩ else 0)
        inp.queries[j].1.val inp.queries[j].2.val k := by
  refine ⟨((cartesianTree inp.arr inp.n_pos).lca inp.queries[j].1 inp.queries[j].2).val,
    by simp [decodeAnswer, rmqBatchAnswers, hj], ?_⟩
  have hle : inp.queries[j].1.val ≤ inp.queries[j].2.val :=
    inp.queries_le _ (List.getElem_mem hj)
  have hrmq := isRMQ_lca_cartesianTree inp.arr inp.n_pos hle inp.queries[j].2.isLt
  refine ⟨hrmq.left_le, hrmq.le_right, fun k hlk hkr => ?_⟩
  have hkn : k < inp.n := lt_of_le_of_lt hkr inp.queries[j].2.isLt
  have hln : ((cartesianTree inp.arr inp.n_pos).lca inp.queries[j].1 inp.queries[j].2).val <
      inp.n := Fin.isLt _
  simpa [hln, hkn] using hrmq.min_le k hlk hkr

/-- Initial tape layout lemma for `Data.init (encodeRMQInput inp)`. -/
private theorem init_rmq_mem (inp : RMQInput) :
    (Data.init (encodeRMQInput inp) : Data 28).mem 1 = inp.n ∧
    (Data.init (encodeRMQInput inp) : Data 28).mem 2 = inp.queries.length ∧
    (∀ u (hu : u < inp.n),
      (Data.init (encodeRMQInput inp) : Data 28).mem (3 + u) = inp.arr ⟨u, hu⟩) ∧
    (∀ j (hj : j < inp.queries.length),
      (Data.init (encodeRMQInput inp) : Data 28).mem (3 + inp.n + 2 * j) =
        inp.queries[j].1.val ∧
      (Data.init (encodeRMQInput inp) : Data 28).mem (3 + inp.n + 2 * j + 1) =
        inp.queries[j].2.val) := by
  have hget_pair : ∀ (qs : List (Fin inp.n × Fin inp.n)) (j : ℕ) (hj : j < qs.length),
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j) 0 = qs[j].1.val ∧
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j + 1) 0 = qs[j].2.val := by
    intro qs
    induction qs with
    | nil =>
      intro _ hj
      simp at hj
    | cons a tl ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        simpa [Nat.mul_add, Nat.add_assoc] using ih j (by simpa using hj)
  have hget2 : ∀ (a b : ℕ) (xs : List ℕ) (t : ℕ),
      (a :: b :: xs).getD (2 + t) 0 = xs.getD t 0 := fun _ _ _ _ => by
    rw [Nat.add_comm 2, List.getD_cons_succ, List.getD_cons_succ]
  refine ⟨by simp [encodeRMQInput], by simp [encodeRMQInput], fun u hu => ?_, fun j hj => ?_⟩
  · rw [init_mem_of_pos _ (by omega)]
    have hsub : 3 + u - 1 = 2 + u := by omega
    rw [hsub, encodeRMQInput, List.append_assoc, List.cons_append, List.cons_append,
      List.nil_append, hget2, List.getD_append _ _ _ _ (by simp [hu]),
      List.getD_eq_getElem _ _ (by simp [hu])]
    simp
  · constructor
    · rw [init_mem_of_pos _ (by omega)]
      have hsub : 3 + inp.n + 2 * j - 1 = 2 + (inp.n + 2 * j) := by omega
      rw [hsub, encodeRMQInput, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append, hget2, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      exact (hget_pair inp.queries j hj).1
    · rw [init_mem_of_pos _ (by omega)]
      have hsub : 3 + inp.n + 2 * j + 1 - 1 = 2 + (inp.n + (2 * j + 1)) := by omega
      rw [hsub, encodeRMQInput, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append, hget2, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      exact (hget_pair inp.queries j hj).2

/-- First half of `rmqCode`: reads header, builds the Cartesian tree, converts to CSR, and
computes its Euler tour in `O(n)` time. -/
private def rmqBuildTourCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  two ← #2;
  nVerts ← *one;
  qCount ← *two;
  w4 ← #3;
  qBase ← w4 + nVerts;
  w1 ← two * qCount;
  w1 ← qBase + w1;
  w0 ← w4;
  ⟪cartesianBuildCode⟫;
  tourBase ← w0;
  w0 ← w1;
  firstBase ← w1;
  ⟪cartesianToCSRCode⟫;
  w0 ← tourBase;
  w1 ← firstBase + nVerts;
  w1 ← w1 + nVerts;
  w1 ← w1 + nVerts;
  w2 ← w1 + nVerts;
  w2 ← w2 + one;
  w3 ← w2 + nVerts;
  w3 ← w3 - one;
  ⟪eulerTourCode⟫ ]

/-- **Complete Farach-Colton–Bender `⟨O(n), O(1)⟩` Word-RAM RMQ program code:** builds the
Cartesian tree in `O(n)`, converts to CSR in `O(n)`, computes its Euler tour in `O(n)`, builds the
Four-Russians `±1` RMQ index in `O(n)`, and answers every RMQ query in `O(1)` worst-case time. -/
def rmqCode : Code .standard 28 := .seq rmqBuildTourCode lcaIndexAndQueryCode

/-- Compiled canonical Word-RAM `Program` for general array RMQ (`O(n)` build + `O(1)`/query). -/
def rmqProgram : Program .standard 28 := rmqCode.program out

/-- `rmqCode` never reads physical word width. -/
theorem rmqCode_not_readsWidth : ¬rmqCode.ReadsWidth := by
  simp only [rmqCode, rmqBuildTourCode, Code.ReadsWidth, cartesianBuildCode_not_readsWidth,
    cartesianToCSRCode_not_readsWidth, eulerTourCode_not_readsWidth,
    lcaIndexAndQueryCode_not_readsWidth]
  decide

/-- `rmqCode` is deterministic (`rand`-free). -/
theorem rmqCode_isRandFree : rmqCode.IsRandFree := by
  simp only [rmqCode, rmqBuildTourCode, Code.IsRandFree, cartesianBuildCode_isRandFree,
    cartesianToCSRCode_isRandFree, eulerTourCode_isRandFree, lcaIndexAndQueryCode_isRandFree]
  decide

/-- `rmqProgram` never reads physical word width. -/
theorem rmqProgram_not_readsWidth : ¬rmqProgram.ReadsWidth :=
  Code.not_readsWidth_program rmqCode_not_readsWidth out

/-- `rmqProgram` is deterministic (`rand`-free). -/
theorem rmqProgram_isRandFree : rmqProgram.IsRandFree :=
  Code.isRandFree_program.mpr rmqCode_isRandFree

/-- Postcondition of `rmqBuildTourCode`: Euler tour, depth, first-occurrence, and query arrays
ready for `lcaIndexAndQueryCode`. -/
private structure RMQTourState (inp : RMQInput) (y : Data 28) : Prop where
  h0 : y.regs zero = 0
  h1 : y.regs one = 1
  h2 : y.regs two = 2
  hn : y.regs nVerts = inp.n
  hm : y.regs mLen = 2 * inp.n - 1
  htb : y.regs tourBase = (3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 2 * inp.n
  hfb : y.regs firstBase = (3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 6 * inp.n - 2
  hqb : y.regs qBase = 3 + inp.n
  hqc : y.regs qCount = inp.queries.length
  htour : ∀ i (hi : i < 2 * inp.n - 1),
    y.mem ((3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 2 * inp.n + i) =
      ((cartesianTree inp.arr inp.n_pos).eulerTour[i]'(by
        rw [RootedTree.length_eulerTour]; exact hi)).val ∧
    y.mem ((3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 4 * inp.n - 1 + i) =
      (cartesianTree inp.arr inp.n_pos).eulerDepth i
  hfirst : ∀ v : Fin inp.n,
    y.mem ((3 + inp.n + 2 * inp.queries.length + 5 * inp.n) + 6 * inp.n - 2 + v.val) =
      (cartesianTree inp.arr inp.n_pos).firstOcc v
  hqs : ∀ j (hj : j < inp.queries.length),
    y.mem (3 + inp.n + 2 * j) = inp.queries[j].1.val ∧
    y.mem (3 + inp.n + 2 * j + 1) = inp.queries[j].2.val

/-- Execution certificate for `rmqBuildTourCode`: builds the Cartesian tree, CSR arrays, and Euler
tour of `inp.arr` in `146 * n + 69` instructions. -/
private theorem rmqBuildTourCode_spec {w : ℕ} (inp : RMQInput)
    (hw : Fits w (38 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w rmqBuildTourCode (Data.init (encodeRMQInput inp)) y (146 * inp.n + 69) ∧
      RMQTourState inp y := by
  set n := inp.n
  set q := inp.queries.length
  set T := cartesianTree inp.arr inp.n_pos
  set ctBase := 3 + n + 2 * q
  set etBase := ctBase + 5 * n
  have hn : 1 ≤ n := inp.n_pos
  obtain ⟨hn1, hq2, harr_m, hq_m⟩ := init_rmq_mem inp
  have hf3 : Fits w 3 := hw.of_le (by omega)
  have hf_qb : Fits w (3 + n) := hw.of_le (by omega)
  have hf_2q : Fits w (2 * q) := hw.of_le (by omega)
  have hf_ct : Fits w ctBase := hw.of_le (by omega)
  -- Phase 1: build the Cartesian tree `(left, right)` arrays at `ctBase`.
  wram_exec [rmqBuildTourCode, hn1, hq2, hf3, hf_qb, hf_2q, hf_ct]
  refine WP.of_spec (cartesianBuildCode_spec inp.arr hn (arrBase := 3) (ctBase := ctBase)
    (by omega) (hw.of_le (by omega)) harr_m (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp; rfl)) ?_
  rintro y1 ⟨hy1_0, hy1_1, hy1_2, hy1_n, hy1_rt, hy1_ct, hy1_hi, hy1_LR, hy1_frame⟩
  have hy1_qb : y1.regs qBase = 3 + n :=
    (hy1_hi qBase (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy1_qc : y1.regs qCount = q :=
    (hy1_hi qCount (by decide) (by decide)).trans (by wram_simp; rfl)
  -- Phase 2: convert `(left, right)` arrays to CSR `(childOffset, flatChildren)`.
  wram_exec [hy1_rt, hy1_ct]
  refine WP.of_spec (cartesianToCSRCode_spec inp.arr hn (ctBase := ctBase) (hw.of_le (by omega))
    hy1_LR (by wram_simp [hy1_0]) (by wram_simp [hy1_1]) (by wram_simp [hy1_2])
    (by wram_simp [hy1_n]) (by wram_simp)) ?_
  rintro y2 ⟨hy2_0, hy2_1, hy2_2, hy2_n, hy2_hi, hy2_off, hy2_ch, hy2_frame⟩
  have hy2_rt : y2.regs tourBase = T.root.val :=
    (hy2_hi tourBase (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy2_ct : y2.regs firstBase = ctBase :=
    (hy2_hi firstBase (by decide) (by decide)).trans (by wram_simp)
  have hy2_qb : y2.regs qBase = 3 + n :=
    (hy2_hi qBase (by decide) (by decide)).trans (by wram_simp [hy1_qb])
  have hy2_qc : y2.regs qCount = q :=
    (hy2_hi qCount (by decide) (by decide)).trans (by wram_simp [hy1_qc])
  -- Phase 3: compute the Euler tour, depths, and first occurrences at `etBase`.
  have hf_c1 : Fits w (ctBase + n) := hw.of_le (by omega)
  have hf_c2 : Fits w (ctBase + n + n) := hw.of_le (by omega)
  have hf_c3 : Fits w (ctBase + n + n + n) := hw.of_le (by omega)
  have hf_c4 : Fits w (ctBase + n + n + n + n) := hw.of_le (by omega)
  have hf_c41 : Fits w (ctBase + n + n + n + n + 1) := hw.of_le (by omega)
  have hf_c51 : Fits w (ctBase + n + n + n + n + 1 + n) := hw.of_le (by omega)
  have hf_c5 : Fits w (ctBase + n + n + n + n + 1 + n - 1) := hw.of_le (by omega)
  wram_exec [hy2_1, hy2_n, hy2_rt, hy2_ct, hf_c1, hf_c2, hf_c3, hf_c4, hf_c41, hf_c51, hf_c5]
  refine WP.of_spec (eulerTourCode_spec T (offBase := ctBase + 3 * n)
    (childBase := ctBase + 4 * n + 1) (etBase := etBase) hn (by omega) (by omega)
    (hw.of_le (by omega)) hy2_off hy2_ch (by wram_simp [hy2_0]) (by wram_simp [hy2_1])
    (by wram_simp [hy2_2]) (by wram_simp [hy2_n]) (by wram_simp)
    (by wram_simp; omega) (by wram_simp; omega) (by wram_simp; omega)) ?_
  rintro y3 ⟨hy3_0, hy3_1, hy3_2, hy3_n, hy3_m, hy3_tb, hy3_fb, hy3_hi, hy3_tour, hy3_first,
    hy3_frame⟩
  refine ⟨by omega,
    { h0 := hy3_0
      h1 := hy3_1
      h2 := hy3_2
      hn := hy3_n
      hm := hy3_m
      htb := hy3_tb
      hfb := hy3_fb
      hqb := (hy3_hi qBase (by decide) (by decide)).trans (by wram_simp [hy2_qb]; rfl)
      hqc := (hy3_hi qCount (by decide) (by decide)).trans (by wram_simp [hy2_qc]; rfl)
      htour := hy3_tour
      hfirst := hy3_first
      hqs := fun j hj => by
        rw [hy3_frame _ (by omega), hy3_frame _ (by omega)]
        simp only [Data.set_mem]
        rw [hy2_frame _ (by omega), hy2_frame _ (by omega)]
        simp only [Data.set_mem]
        rw [hy1_frame _ (by omega), hy1_frame _ (by omega)]
        exact hq_m j hj }⟩

/-- End-to-end execution theorem for `rmqCode`: computes `rmqBatchAnswers inp` in
`640 * n + 87 * q + 141` instructions (`O(n + q)` time, `O(n + q)` space). -/
theorem rmqCode_exec {w : ℕ} (inp : RMQInput)
    (hw : Fits w (38 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w rmqCode (Data.init (encodeRMQInput inp)) y
        (640 * inp.n + 87 * inp.queries.length + 141) ∧
      outputList y.mem (y.regs out) = rmqBatchAnswers inp ∧
      Fits w (y.regs out + (rmqBatchAnswers inp).length) := by
  set n := inp.n
  set q := inp.queries.length
  set T := cartesianTree inp.arr inp.n_pos
  set etBase := 3 + n + 2 * q + 5 * n
  have hn : 1 ≤ n := inp.n_pos
  wram_exec [rmqCode]
  refine WP.of_spec (rmqBuildTourCode_spec inp hw) ?_
  rintro y3 hy3
  refine WP.of_spec (lcaIndexAndQueryCode_spec T inp.queries (etBase := etBase)
    (qBaseVal := 3 + n) hn (by omega)
    (hw.of_le (by dsimp only [etBase, q, n]; omega))
    hy3.h0 hy3.h1 hy3.h2 hy3.hn hy3.hm hy3.htb hy3.hfb hy3.hqb hy3.hqc
    hy3.htour hy3.hfirst hy3.hqs) ?_
  rintro y ⟨hlist, hfit_out⟩
  refine ⟨by omega, hlist, ?_⟩
  rwa [length_rmqBatchAnswers]

/-- **Canonical Word-RAM `ComputesListInTime` certificate for general array RMQ:** `rmqProgram`
computes `rmqBatchAnswers inp` from `State.init (encodeRMQInput inp)` in `640 * n + 87 * q + 142`
instructions (`O(n + q)` time, `O(n + q)` space, `O(1)` worst-case query time via `lcaQueryCode`,
`¬ReadsWidth`, `IsRandFree`). -/
theorem rmqProgram_computesListInTime :
    rmqProgram.ComputesListInTime (fun _ inp => encodeRMQInput inp)
      (fun inp _ => 640 * inp.n + 87 * inp.queries.length + 142)
      (fun inp w => Fits w (38 * inp.n + 3 * inp.queries.length + 16))
      rmqBatchAnswers :=
  rmqCode.computesListInTime_program out fun inp _ hw _ => rmqCode_exec inp hw

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
