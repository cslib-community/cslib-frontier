/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
public import CslibFrontier.Algorithms.WordRAM.Hungarian.Regs
public import CslibFrontier.Computability.WordRAM.CountingLoop
public import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Matrix.PairChunks

/-!
# Internal scratch registers, phase memory invariants, and loop helpers

Internal support module for the `O(n³)` Word-RAM Hungarian implementation, providing scratch
register indices, `OuterMem`, `StepMem`, reduced-cost arithmetic, `fillConst`, `exec_forLoop` and
`exec_prefixWriteLoop`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Hungarian

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow

namespace Reg

/-- Current phase root row `r`. -/
abbrev rr : Fin 28 := ⟨16, by decide⟩
/-- Phase termination flag (`0` while growing the tree, `1` once augmented). -/
abbrev augmented : Fin 28 := ⟨17, by decide⟩
/-- Chosen minimum-slack unused column `j₁`. -/
abbrev rj1 : Fin 28 := ⟨18, by decide⟩
/-- Minimum slack `δ = minv[j₁]`. -/
abbrev rdelta : Fin 28 := ⟨19, by decide⟩
/-- Matched row `i₀ = colMate[j₁]`. -/
abbrev ri0 : Fin 28 := ⟨20, by decide⟩
/-- Primary loop index. -/
abbrev idx : Fin 28 := ⟨21, by decide⟩
/-- Secondary loop index / augmenting-path column cursor. -/
abbrev idx2 : Fin 28 := ⟨22, by decide⟩
/-- Scratch address register. -/
abbrev addr : Fin 28 := ⟨24, by decide⟩
/-- Scratch value register 1. -/
abbrev val : Fin 28 := ⟨25, by decide⟩
/-- Scratch value register 2. -/
abbrev val2 : Fin 28 := ⟨26, by decide⟩
/-- Scratch temporary register. -/
abbrev tmp : Fin 28 := ⟨27, by decide⟩

end Reg

open Reg

theorem BaseRegs.of_eq {n bC M : ℕ} {x y : Data 28} (h : BaseRegs n bC M x)
    (heq : ∀ i : Fin 28, i.val < 16 → y.regs i = x.regs i) : BaseRegs n bC M y where
  hzero := (heq zero (by decide)).trans h.hzero
  hone := (heq one (by decide)).trans h.hone
  htwo := (heq two (by decide)).trans h.htwo
  hrn := (heq rn (by decide)).trans h.hrn
  hrnn := (heq rnn (by decide)).trans h.hrnn
  hrM := (heq rM (by decide)).trans h.hrM
  hbaseC := (heq baseC (by decide)).trans h.hbaseC
  hbaseY := (heq baseY (by decide)).trans h.hbaseY
  hbaseNZ := (heq baseNZ (by decide)).trans h.hbaseNZ
  hbaseColMate := (heq baseColMate (by decide)).trans h.hbaseColMate
  hbaseUsed := (heq baseUsed (by decide)).trans h.hbaseUsed
  hbaseTree := (heq baseTree (by decide)).trans h.hbaseTree
  hbaseMinv := (heq baseMinv (by decide)).trans h.hbaseMinv
  hbaseBestRow := (heq baseBestRow (by decide)).trans h.hbaseBestRow
  houtBase := (heq outBase (by decide)).trans h.houtBase
  hbaseRowMate := (heq baseRowMate (by decide)).trans h.hbaseRowMate


theorem CostMem.of_outside {n bC : ℕ} {C : Fin n × Fin n → ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : CostMem bC C m₁) (hout : ∀ a, a < bC + n * n → m₂ a = m₁ a) : CostMem bC C m₂ := by
  intro u v
  have hlt : u.val * n + v.val < n * n := Cslib.Matrix.pairIndex_lt (u, v)
  rw [hout _ (by omega)]
  exact h u v

/-- Encode `Option (Fin n)` as `n` for `none` and `i.val` for `some i`. -/
@[expose] def encodeOptFin {n : ℕ} : Option (Fin n) → ℕ
  | none => n
  | some i => i.val

/-- Between-phase memory representation of `(y, z, mate)` at layout `bC`. -/
structure OuterMem {n : ℕ} (bC : ℕ) (y z : Vector ℤ n) (mate : Vector (Option (Fin n)) n)
    (mem : ℕ → ℕ) : Prop where
  /-- `y` block stores `(vget y i).toNat`. -/
  hy : ∀ i : Fin n, mem (bC + n * n + i.val) = (vget y i).toNat
  /-- `nz` block stores `(-vget z j).toNat`. -/
  hnz : ∀ j : Fin n, mem (bC + n * n + n + j.val) = (-vget z j).toNat
  /-- `colMate` block stores `encodeOptFin (vget mate j)`. -/
  hcol : ∀ j : Fin n, mem (bC + n * n + 2 * n + j.val) = encodeOptFin (vget mate j)
  /-- Matched rows map to their matched column in `rowMate`. -/
  hrow_some : ∀ j i : Fin n, vget mate j = some i →
    mem (bC + n * n + 7 * n + 1 + i.val) = j.val
  /-- Unmatched rows hold sentinel `n` in `rowMate`. -/
  hrow_none : ∀ i : Fin n, (∀ j : Fin n, vget mate j ≠ some i) →
    mem (bC + n * n + 7 * n + 1 + i.val) = n

/-- Within-phase memory representation of `(s, bestRow)` at layout `bC`. -/
structure StepMem {n : ℕ} (bC : ℕ) (s : HgState n) (bestRow : Fin n → Fin n)
    (mem : ℕ → ℕ) : Prop extends OuterMem bC s.y s.z s.mate mem where
  /-- `used` block stores `0`/`1` flags for `s.used`. -/
  hused : ∀ j : Fin n, mem (bC + n * n + 3 * n + j.val) = if vget s.used j = true then 1 else 0
  /-- `tree` block stores `0`/`1` flags for `s.tree`. -/
  htree : ∀ i : Fin n, mem (bC + n * n + 4 * n + i.val) = if vget s.tree i = true then 1 else 0
  /-- `minv` block stores `(vget s.minv j).toNat`. -/
  hminv : ∀ j : Fin n, mem (bC + n * n + 5 * n + j.val) = (vget s.minv j).toNat
  /-- `bestRow` block stores `(bestRow j).val`. -/
  hbest : ∀ j : Fin n, mem (bC + n * n + 6 * n + j.val) = (bestRow j).val

theorem hgRed_nat_eq {n W : ℕ} {C : Fin n × Fin n → ℕ} {y z : Vector ℤ n} {i j : Fin n}
    (hCW : C (i, j) ≤ W)
    (hy : 0 ≤ vget y i ∧ vget y i ≤ W)
    (hz : -(W : ℤ) ≤ vget z j ∧ vget z j ≤ 0)
    (hfeas : 0 ≤ hgRed (fun p => (C p : ℤ)) y z i j) :
    (vget y i).toNat ≤ C (i, j) + (-vget z j).toNat ∧
      C (i, j) + (-vget z j).toNat ≤ 2 * W ∧
      C (i, j) + (-vget z j).toNat - (vget y i).toNat =
        (hgRed (fun p => (C p : ℤ)) y z i j).toNat := by
  unfold hgRed at hfeas ⊢
  dsimp only at hfeas ⊢
  omega

/-- Reading the cost and its two potentials from the unchanged prefix of the Hungarian layout
computes the nonnegative reduced cost. The addition is bounded by `2 * W` and the subtraction
does not underflow. -/
theorem OuterMem.hgRed_nat_eq {n bC W : ℕ} {C : Fin n × Fin n → ℕ} {y z : Vector ℤ n}
    {mate : Vector (Option (Fin n)) n} {m₀ m : ℕ → ℕ} (hOM : OuterMem bC y z mate m₀)
    (hC : CostMem bC C m₀) (hread : ∀ a, bC ≤ a → a < bC + n * n + 2 * n → m a = m₀ a)
    (i j : Fin n) (hCW : C (i, j) ≤ W) (hy : 0 ≤ vget y i ∧ vget y i ≤ W)
    (hz : -(W : ℤ) ≤ vget z j ∧ vget z j ≤ 0) (hfeas : 0 ≤ hgRed (fun p => (C p : ℤ)) y z i j) :
    let cVal := m (bC + (i.val * n + j.val))
    let nzVal := m (bC + n * n + n + j.val)
    let yVal := m (bC + n * n + i.val)
    yVal ≤ cVal + nzVal ∧ cVal + nzVal ≤ 2 * W ∧
      cVal + nzVal - yVal = (hgRed (fun p => (C p : ℤ)) y z i j).toNat := by
  have hij : i.val * n + j.val < n * n := Cslib.Matrix.pairIndex_lt (i, j)
  have hi := i.isLt
  have hj := j.isLt
  dsimp only
  rw [hread _ (by omega) (by omega), hread _ (by omega) (by omega), hread _ (by omega) (by omega),
    hC i j, hOM.hnz, hOM.hy]
  exact Hungarian.hgRed_nat_eq hCW hy hz hfeas

theorem exec_forLoop {w N T : ℕ} {idxReg limReg : Fin 28}
    {body : Code .standard 28} (P : ℕ → Data 28 → Prop)
    (hlim : ∀ y, P (y.regs idxReg) y → y.regs limReg = N)
    (hbody : ∀ y, P (y.regs idxReg) y → y.regs idxReg < N →
      ∃ z, ExecWithin w body y z T ∧ P (y.regs idxReg + 1) z ∧
        z.regs idxReg = y.regs idxReg + 1)
    {x : Data 28} (h0 : P 0 (x.set idxReg 0)) :
    ∃ y, ExecWithin w (.seq (ram[ idxReg ← #0 ]) (.loop (.lt idxReg limReg) body)) x y
      (N * (T + 2) + 3) ∧ P N y := by
  have hs₀ : ExecWithin w (ram[ idxReg ← #0 ] : Code .standard 28) x (x.set idxReg 0) 1 := by
    refine WP.execWithin ?_
    wram_exec
    rfl
  have hidx0 : (x.set idxReg 0).regs idxReg = 0 := Data.set_regs_self x idxReg 0
  have h0' : P ((x.set idxReg 0).regs idxReg) (x.set idxReg 0) := by
    rw [hidx0]
    exact h0
  obtain ⟨y, hl, hPN, _⟩ := ExecWithin.loop_count P hlim hbody
    (by rw [hidx0]; exact Nat.zero_le N) h0'
  refine ⟨y, (hs₀.seq hl).mono ?_, hPN⟩
  rw [hidx0, Nat.sub_zero]
  omega

/-- Execute a native counting loop from index `0` to `N` whose iteration `j` stores `e j` at
`d + j`. The state invariant `R` supplies the unchanged limit register. Each body execution may
read the memory outside the cells stored so far, which still agrees with the initial state, and
must store `e j` at `d + j` and nowhere else, preserve `R` and advance the counter by one. At exit
`[d, d + N)` holds `e` and every other cell is unchanged. The bound excludes setup and the final
program halt. -/
private theorem loop_prefixWrite {B : Basis} {r w N T d : ℕ} {index limit : Fin r}
    {body : Code B r} {x : Data r} (R : Data r → Prop) (e : Fin N → ℕ)
    (hlimit : ∀ y, R y → y.regs limit = N)
    (hbody : ∀ y, R y → (hlt : y.regs index < N) →
      (∀ a, ¬(d ≤ a ∧ a < d + y.regs index) → y.mem a = x.mem a) →
      ∃ z, ExecWithin w body y z T ∧
        z.mem = Function.update y.mem (d + y.regs index) (e ⟨y.regs index, hlt⟩) ∧ R z ∧
        z.regs index = y.regs index + 1)
    (hx : x.regs index = 0) (hR : R x) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y (N * (T + 2) + 2) ∧ R y ∧
      (∀ j : Fin N, y.mem (d + j) = e j) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + N) → y.mem a = x.mem a := by
  let e' (i : ℕ) : ℕ := if h : i < N then e ⟨i, h⟩ else 0
  let P (j : ℕ) (y : Data r) : Prop :=
    R y ∧ (∀ i < j, y.mem (d + i) = e' i) ∧ ∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = x.mem a
  obtain ⟨y, hy, ⟨hRy, hm, hf⟩, -⟩ := ExecWithin.loop_count (index := index)
    (limit := limit) (body := body) (N := N) P (fun y hy => hlimit y hy.1)
    (fun y ⟨hRy, hm, hf⟩ hlt => by
      obtain ⟨z, hz, hmz, hRz, hiz⟩ := hbody y hRy hlt hf
      rw [show e ⟨y.regs index, hlt⟩ = e' (y.regs index) by simp only [e', hlt, dite_true]] at hmz
      exact ⟨z, hz, ⟨hRz, prefix_write_step hm hf hmz⟩, hiz⟩)
    (by omega) ⟨hR, fun i hi => by omega, fun _ _ => rfl⟩
  rw [hx, Nat.sub_zero] at hy
  exact ⟨y, hy, hRy, fun j => (hm j j.isLt).trans (by simp only [e', j.isLt, dite_true]), hf⟩

/-- Run the prefix-write loop after `idx ← 0`, keeping the registers below `idx`: iteration
`j` of the loop bounded by `limReg` stores `e j` at `d + j`. -/
theorem exec_prefixWriteLoop {w N T d : ℕ} {limReg : Fin 28} {body : Code .standard 28}
    (x : Data 28) (e : Fin N → ℕ) (hlim : x.regs limReg = N) (hlimReg : limReg.val < 21)
    (hbody : ∀ y, (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) → (hlt : y.regs idx < N) →
      (∀ a, ¬(d ≤ a ∧ a < d + y.regs idx) → y.mem a = x.mem a) →
      ∃ z, ExecWithin w body y z T ∧
        z.mem = Function.update y.mem (d + y.regs idx) (e ⟨y.regs idx, hlt⟩) ∧
        (∀ i : Fin 28, i.val < 21 → z.regs i = x.regs i) ∧ z.regs idx = y.regs idx + 1) :
    ∃ y, ExecWithin w (.seq (ram[ idx ← #0 ]) (.loop (.lt idx limReg) body)) x y
        (N * (T + 2) + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧ (∀ j : Fin N, y.mem (d + j) = e j) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + N) → y.mem a = x.mem a := by
  obtain ⟨y, hy, hr, hm, hf⟩ := loop_prefixWrite (x := x.set idx 0) (d := d)
    (fun y => ∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) e
    (fun y hy => (hy limReg hlimReg).trans hlim) hbody (Data.set_regs_self x idx 0)
    (fun i hi => Data.set_regs_of_ne (fun h => by subst h; simp at hi) _)
  have hs₀ : ExecWithin w (ram[ idx ← #0 ] : Code .standard 28) x (x.set idx 0) 1 :=
    ExecWithin.op (o := .const idx 0) (x := x) (Data.put_of_fits (fits_zero w))
  exact ⟨y, (hs₀.seq hy).mono (by omega), hr, hm, hf⟩

/-! ### Reusable leaf loops -/

/-- Fill `[dst, dst + n)` with `valReg`. -/
abbrev fillConst (dst valReg : Fin 28) : Code .standard 28 :=
  Cslib.WordRAM.fillConst dst rn valReg one idx addr

theorem exec_fillConst {w n bC M : ℕ} (dst valReg : Fin 28)
    (hd_lt : dst.val < 21) (hv_lt : valReg.val < 21) (x : Data 28)
    (hb : BaseRegs n bC M x) (hdst : x.regs dst + n ≤ bC + n * n + 8 * n + 1)
    (hfit : Fits w (bC + n * n + 8 * n + 2)) :
    ∃ y, ExecWithin w (fillConst dst valReg) x y (5 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ k < n, y.mem (x.regs dst + k) = x.regs valReg) ∧
      (∀ a, ¬(x.regs dst ≤ a ∧ a < x.regs dst + n) → y.mem a = x.mem a) := by
  have hne : ∀ j : Fin 28, j.val < 21 → idx ≠ j ∧ addr ≠ j := fun j hj =>
    ⟨fun h => by subst h; simp at hj, fun h => by subst h; simp at hj⟩
  obtain ⟨y, he, hr, _, hmem⟩ := Cslib.WordRAM.fillConst_exec (w := w)
    (base := dst) (len := rn) (val := valReg) (one := one) (idx := idx) (addr := addr)
    (hne dst hd_lt).1 (by decide) (hne valReg hv_lt).1 (by decide)
    (hne dst hd_lt).2 (by decide) (hne valReg hv_lt).2 (by decide) (by decide)
    hb.hone (by rw [hb.hrn]; exact hfit.of_le (by omega))
    (by rw [hb.hrn]; exact hfit.of_le (by omega))
  rw [hb.hrn] at he hmem
  exact ⟨y, he.within, fun i hi => hr i (hne i hi).1.symm (hne i hi).2.symm,
    fun k hk => by rw [hmem]; exact fill_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩,
    fun a ha => by rw [hmem]; exact fill_of_not_owns ha⟩


end Cslib.Algorithms.WordRAM.Hungarian
