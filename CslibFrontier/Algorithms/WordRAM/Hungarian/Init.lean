/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Hungarian.MemLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# Outer potential initialization and per-phase array initialization

Internal subroutines `initOuterCode` and `initPhaseCode` for the Word-RAM Hungarian solver.
-/

public section

namespace Cslib.Algorithms.WordRAM.Hungarian

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Reg

/-- Inner loop body scanning row `idx` for its minimum entry. -/
private def rowMinBody : Code .standard 28 := ram[
  addr ← idx * rn; addr ← addr + idx2; addr ← baseC + addr; val ← *addr;
  if val < acc then [ acc ← val ] else [ tmp ← zero ];
  idx2 ← idx2 + one ]

/-- Compute `hgRowMin` of row `idx` into `acc`. -/
private def rowMinCode : Code .standard 28 :=
  .seq (ram[ addr ← idx * rn; addr ← addr + idx; addr ← baseC + addr; acc ← *addr; idx2 ← #0 ])
    (.loop (.lt idx2 rn) rowMinBody)

private theorem exec_rowMinCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ}
    (hCW : ∀ u v, C (u, v) ≤ W) (u : Fin n) (x : Data 28)
    (hb : BaseRegs n bC M x) (hC : CostMem bC C x.mem) (hu : x.regs idx = u.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w rowMinCode x y (10 * n + 7) ∧
      (∀ i : Fin 28, i.val < 22 → y.regs i = x.regs i) ∧
      y.mem = x.mem ∧
      y.regs acc = (hgRowMin (fun p => (C p : ℤ)) u).toNat := by
  let c : Fin n × Fin n → ℤ := fun p => (C p : ℤ)
  let P (k : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs acc ≤ W ∧
      (y.regs acc : ℤ) = ((List.finRange n).take k).foldl (fun a v => min a (c (u, v))) (c (u, u))
  have hpres : ∀ i : Fin 28, i.val < 22 → rowMinBody.Preserves i := by decide
  have hmul_uu : u.val * n + u.val < n * n := Cslib.Matrix.pairIndex_lt (u, u)
  refine WP.exists_execWithin ?_
  wram_exec * [rowMinCode, hC u u]
  refine WP.loop_count (N := n) (T := 8) P (by decide) (by wram_simp [hb.hrn])
    (by wram_simp [Nat.zero_le]) ⟨rfl, by wram_simp [hCW u u], by wram_simp [c]; rfl⟩ ?_ ?_
  · intro k hk v m hidx ⟨hmem, haccW, haccEq⟩
    wram_simp [P, Data.havoc_mem] at hidx hmem haccW haccEq
    let v' : Fin n := ⟨k, hk⟩
    have hmul_lt : u.val * n + k < n * n := Cslib.Matrix.pairIndex_lt (u, v')
    have hload : x.mem (bC + (u.val * n + k)) = C (u, v') := hC u v'
    have htk := List.take_succ_finRange hk
    wram_exec * [rowMinBody, hidx, hmem, hload]
    all_goals
      refine ⟨by wram_simp, by wram_simp [hmem], ?_, ?_⟩
      · wram_simp; first | exact hCW u v' | exact haccW
      · wram_simp
        rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ← haccEq]
        dsimp only [c, v'] at *
        simp only [min_def]
        split_ifs <;> omega
  · intro v m _ ⟨hmem, _, haccEq⟩
    wram_simp [P, Data.havoc_mem] at hmem haccEq ⊢
    refine ⟨by omega, fun i hi => by rw [Data.havoc_regs_of_preserves (hpres i hi)]; wram_simp,
      hmem, ?_⟩
    rw [List.take_of_length_le (by simp)] at haccEq
    have hnonneg := (hgRowMin_bounds (c := c)
      (fun u' v' => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hCW u' v')⟩) u).1
    change (v acc : ℤ) = hgRowMin c u at haccEq
    dsimp only [c] at haccEq hnonneg
    omega

/-- Body of `initYCode`: compute row minimum and store it into `y[idx]`. -/
private def initYBody : Code .standard 28 :=
  .seq rowMinCode (ram[ addr ← baseY + idx; *addr ← acc; idx ← idx + one ])

/-- Populate `y[0..n)` with `hgRowMin`. -/
private def initYCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) initYBody)

private theorem exec_initYCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ}
    (hCW : ∀ u v, C (u, v) ≤ W) (x : Data 28)
    (hb : BaseRegs n bC M x) (hC : CostMem bC C x.mem)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w initYCode x y (10 * n * n + 12 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ u : Fin n, y.mem (bC + n * n + u.val) = (hgRowMin (fun p => (C p : ℤ)) u).toNat) ∧
      (∀ a, ¬(bC + n * n ≤ a ∧ a < bC + n * n + n) → y.mem a = x.mem a) := by
  let d := bC + n * n
  refine (exec_prefixWriteLoop (T := 10 * n + 10) (d := d) x
    (fun u => (hgRowMin (fun p => (C p : ℤ)) u).toNat)
    hb.hrn (by decide) ?_).imp fun y h => ⟨h.1.mono (by nlinarith), h.2⟩
  intro y hr hlt hf
  set u : Fin n := ⟨y.regs idx, hlt⟩
  refine WP.exists_execWithin ?_
  unfold initYBody
  wram_call (exec_rowMinCode hCW u y (by regs_frame)
      (hC.of_outside fun a ha => hf a (by omega)) rfl hfit) with y₁ ⟨hr₁, hmem₁, hacc₁⟩
  wram_exec *
  exact ⟨by wram_simp [hmem₁, hacc₁, d], fun i hi => by wram_simp [hr₁ i (by omega), hr i hi],
    by wram_simp *⟩

private theorem exec_fillConst_at {w n bC M W d v : ℕ} (dst valReg : Fin 28)
    (hd_lt : dst.val < 21) (hv_lt : valReg.val < 21) (x : Data 28)
    (hb : BaseRegs n bC M x) (hd : x.regs dst = d) (hv : x.regs valReg = v)
    (hdst : d + n ≤ bC + n * n + 8 * n + 1) (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w (fillConst dst valReg) x y (5 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ k < n, y.mem (d + k) = v) ∧
      (∀ a, ¬(d ≤ a ∧ a < d + n) → y.mem a = x.mem a) := by
  simpa only [hd, hv] using exec_fillConst dst valReg hd_lt hv_lt x hb (hd ▸ hdst) (by fits)

/-- Initialize `y`, `nz`, `colMate`, and `rowMate` before the first phase. -/
def initOuterCode : Code .standard 28 :=
  .seq initYCode
    (.seq (fillConst baseNZ zero)
      (.seq (fillConst baseColMate rn) (fillConst baseRowMate rn)))

theorem exec_initOuterCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ}
    (hCW : ∀ u v, C (u, v) ≤ W) (x : Data 28)
    (hb : BaseRegs n bC M x) (hC : CostMem bC C x.mem)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w initOuterCode x y (10 * n * n + 27 * n + 12) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      OuterMem bC (Vector.ofFn (hgRowMin fun p => (C p : ℤ))) (Vector.replicate n 0)
        (Vector.replicate n none) y.mem ∧
      (∀ a, ¬(bC + n * n ≤ a ∧ a < bC + n * n + 8 * n + 1 ∧ a ≠ bC + n * n + 7 * n) →
        y.mem a = x.mem a) := by
  refine WP.exists_execWithin ?_
  unfold initOuterCode
  wram_call (exec_initYCode hCW x hb hC hfit) with y₁ ⟨hr₁, hy₁, hf₁⟩
  wram_call (exec_fillConst_at baseNZ zero (by decide) (by decide) y₁ (by regs_frame)
      (by regs_frame) (by regs_frame) (by omega) hfit) with y₂ ⟨hr₂, hnz₂, hf₂⟩
  wram_call (exec_fillConst_at baseColMate rn (by decide) (by decide) y₂ (by regs_frame)
      (by regs_frame) (by regs_frame) (by omega) hfit) with y₃ ⟨hr₃, hcm₃, hf₃⟩
  wram_call (exec_fillConst_at baseRowMate rn (by decide) (by decide) y₃ (by regs_frame)
      (by regs_frame) (by regs_frame) (by omega) hfit) with y₄ ⟨hr₄, hrm₄, hf₄⟩
  refine ⟨by nlinarith, by regs_frame, ⟨fun i => ?_, fun j => ?_, fun j => ?_,
    fun _ _ hm => by simp [vget] at hm, fun i _ => hrm₄ i.val i.isLt⟩, by mem_frame⟩
  · simp only [vget, Vector.getElem_ofFn]; mem_frame [hy₁ i]
  · simp only [vget, Vector.getElem_replicate]; mem_frame [hnz₂ j.val j.isLt]
  · simp only [vget, Vector.getElem_replicate, encodeOptFin]; mem_frame [hcm₃ j.val j.isLt]

/-- Initialize `minv[j] := C[rr, j] + nz[j] - y[rr]` for `j = 0 .. n - 1`. -/
private def initMinvBody : Code .standard 28 := ram[
  addr ← rr * rn; addr ← addr + idx; addr ← baseC + addr; val ← *addr;
  addr ← baseNZ + idx; val2 ← *addr; val ← val + val2;
  addr ← baseY + rr; val2 ← *addr; val ← val - val2;
  addr ← baseMinv + idx; *addr ← val; idx ← idx + one ]

/-- Compute initial column slacks for phase `rr`. -/
private def initMinvCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) initMinvBody)

private theorem exec_initMinvCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ}
    {y₀ z₀ : Vector ℤ n} {mate₀ : Vector (Option (Fin n)) n}
    (hCW : ∀ u v, C (u, v) ≤ W)
    (hOB : HgOuterBound (fun p => (C p : ℤ)) W y₀ z₀ mate₀)
    (r : Fin n) (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C x.mem) (hOM : OuterMem bC y₀ z₀ mate₀ x.mem)
    (hr_reg : x.regs rr = r.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w initMinvCode x y (15 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ j : Fin n, y.mem (bC + n * n + 5 * n + j.val) =
        (hgRed (fun p => (C p : ℤ)) y₀ z₀ r j).toNat) ∧
      (∀ a, ¬(bC + n * n + 5 * n ≤ a ∧ a < bC + n * n + 6 * n) → y.mem a = x.mem a) := by
  let d := bC + n * n + 5 * n
  refine (exec_prefixWriteLoop (T := 13) (d := d) x
    (fun j => (hgRed (fun p => (C p : ℤ)) y₀ z₀ r j).toNat) hb.hrn (by decide) ?_).imp
    fun y ⟨he, hr, hm, hf⟩ =>
      ⟨he.mono (by omega), hr, hm, fun a ha => hf a (by simp only [d]; omega)⟩
  intro y hr hlt hf
  set j : Fin n := ⟨y.regs idx, hlt⟩
  have hmul : r.val * n + y.regs idx < n * n := Cslib.Matrix.pairIndex_lt (r, j)
  have hi := r.isLt
  obtain ⟨hle_sub, hsum, hred⟩ := hOM.hgRed_nat_eq hC (m := y.mem)
    (fun a _ ha => hf a (by dsimp only [d]; omega)) r j (hCW r j) (hOB.y_bounds r)
    (hOB.z_bounds j) (hOB.feas r j)
  dsimp only [j] at hle_sub hsum hred
  refine WP.exists_execWithin ?_
  wram_exec * [initMinvBody, hle_sub]
  exact ⟨by wram_simp [d, hred, j], fun i hi => by wram_simp [hr i hi], by wram_simp⟩

/-- Initialize all phase arrays (`used`, `tree`, `bestRow`, `minv`, and `augmented = 0`). -/
def initPhaseCode : Code .standard 28 :=
  .seq (fillConst baseUsed zero)
    (.seq (fillConst baseTree zero)
      (.seq (ram[ addr ← baseTree + rr; *addr ← one ])
        (.seq (fillConst baseBestRow rr)
          (.seq initMinvCode (ram[ augmented ← #0 ])))))

theorem exec_initPhaseCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ}
    {y₀ z₀ : Vector ℤ n} {mate₀ : Vector (Option (Fin n)) n}
    (hCW : ∀ u v, C (u, v) ≤ W)
    (hOB : HgOuterBound (fun p => (C p : ℤ)) W y₀ z₀ mate₀)
    (r : Fin n) (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C x.mem) (hOM : OuterMem bC y₀ z₀ mate₀ x.mem)
    (hr_reg : x.regs rr = r.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w initPhaseCode x y (30 * n + 15) ∧
      (∀ i : Fin 28, i.val < 17 → y.regs i = x.regs i) ∧
      y.regs augmented = 0 ∧
      StepMem bC (hgInit (fun p => (C p : ℤ)) y₀ z₀ mate₀ r) (fun _ => r) y.mem ∧
      (∀ a, ¬(bC + n * n + 3 * n ≤ a ∧ a < bC + n * n + 7 * n) → y.mem a = x.mem a) := by
  have hr_lt := r.isLt
  refine WP.exists_execWithin ?_
  unfold initPhaseCode
  wram_call (exec_fillConst_at baseUsed zero (by decide) (by decide) x hb
      hb.hbaseUsed hb.hzero (by omega) hfit) with y₁ ⟨hr₁, hused₁, hf₁⟩
  wram_call (exec_fillConst_at baseTree zero (by decide) (by decide) y₁ (by regs_frame)
      (by regs_frame) (by regs_frame) (by omega) hfit) with y₂ ⟨hr₂, htree₂, hf₂⟩
  wram_exec *
  wram_call (exec_fillConst_at baseBestRow rr (by decide) (by decide) _ (by regs_frame)
      (by regs_frame) (by regs_frame) (by omega) hfit) with y₄ ⟨hr₄, hbest₄, hf₄⟩
  wram_call (exec_initMinvCode hCW hOB r y₄ (by regs_frame)
      (hC.of_outside fun a ha => by mem_frame) (by struct_frame hOM) (by regs_frame) hfit)
    with y₅ ⟨hr₅, hminv₅, hf₅⟩
  wram_exec *
  refine ⟨fun i hi => ?_, by wram_simp, ?_, by mem_frame⟩
  · have hi21 : i.val < 21 := by omega
    wram_simp [hr₅ i hi21, hr₄ i hi21]
    regs_frame
  refine ⟨by struct_frame hOM, fun j => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [hgInit_used, Bool.false_eq_true, ↓reduceIte]
    mem_frame [hused₁ j.val j.isLt]
  · rw [hgInit_tree]
    by_cases hir : i = r
    · subst hir; simp only [decide_true, ↓reduceIte]; mem_frame
    · have hne : bC + n * n + 4 * n + i.val ≠ bC + n * n + 4 * n + r.val :=
        fun h => hir (Fin.ext (by omega))
      simp only [decide_eq_true_eq, hir, ↓reduceIte]
      mem_frame [htree₂ i.val i.isLt]
  · rw [hgInit_minv]; exact hminv₅ j
  · mem_frame [hbest₄ j.val j.isLt]


end Cslib.Algorithms.WordRAM.Hungarian
