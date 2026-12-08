/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Hungarian.MemLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Dual potential and slack adjustment (`dualCode`)

Internal `O(n)` subroutine applying `hgDual` across `y`, `nz`, and `minv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Hungarian

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Reg

/-- Conditional vector addition body: if `flag[idx] = 1` then `target[idx] += rdelta`. -/
private def condAddBody (flagBase targetBase : Fin 28) : Code .standard 28 := ram[
  addr ← flagBase + idx; val ← *addr;
  addr ← targetBase + idx; val2 ← *addr;
  if val = one then [ val2 ← val2 + rdelta ] else [ tmp ← zero ];
  *addr ← val2; idx ← idx + one ]

/-- Conditional vector addition loop over `0 .. n - 1`. -/
private def condAddCode (flagBase targetBase : Fin 28) : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) (condAddBody flagBase targetBase))

/-- Dual slack update body (`minv[j] -= rdelta` on unused columns). -/
private def dualMinvBody : Code .standard 28 := ram[
  addr ← baseUsed + idx; val ← *addr;
  addr ← baseMinv + idx; val2 ← *addr;
  if val = zero then [ val2 ← val2 - rdelta ] else [ tmp ← zero ];
  *addr ← val2; idx ← idx + one ]

/-- Dual slack update loop. -/
private def dualMinvCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) dualMinvBody)

/-- Complete `O(n)` dual update `hgDual s (vget s.minv j₁)`. -/
def dualCode : Code .standard 28 :=
  .seq (condAddCode baseTree baseY) (.seq (condAddCode baseUsed baseNZ) dualMinvCode)

private theorem exec_condAddCode {w n : ℕ}
    (flagBase targetBase : Fin 28) (hf_lt : flagBase.val < 21) (ht_lt : targetBase.val < 21)
    {bF bT : ℕ} {δ : ℤ} {flag : Fin n → Bool} {cur : Fin n → ℤ}
    (x : Data 28) (hrn : x.regs rn = n) (hone : x.regs one = 1)
    (hbF : x.regs flagBase = bF) (hbT : x.regs targetBase = bT)
    (hdisj : bT + n ≤ bF ∨ bF + n ≤ bT) (hδ0 : 0 ≤ δ) (hdelta : x.regs rdelta = δ.toNat)
    (hflag : ∀ k : Fin n, x.mem (bF + k.val) = if flag k = true then 1 else 0)
    (hcur : ∀ k : Fin n, x.mem (bT + k.val) = (cur k).toNat)
    (hcur0 : ∀ k : Fin n, 0 ≤ cur k)
    (hfitF : Fits w (bF + n)) (hfitT : Fits w (bT + n))
    (hfitAdd : ∀ k : Fin n, flag k = true → Fits w (cur k + δ).toNat) :
    ∃ y, ExecWithin w (condAddCode flagBase targetBase) x y (11 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ k : Fin n, y.mem (bT + k.val) = (if flag k = true then cur k + δ else cur k).toNat) ∧
      (∀ a, ¬(bT ≤ a ∧ a < bT + n) → y.mem a = x.mem a) := by
  refine (exec_prefixWriteLoop (T := 9) (d := bT) x
    (fun k => (if flag k = true then cur k + δ else cur k).toNat) hrn (by decide) ?_).imp
    fun y h => ⟨h.1.mono (by omega), h.2⟩
  intro y hr hlt hf
  set k₀ : Fin n := ⟨y.regs idx, hlt⟩
  have hfk : y.mem (bF + y.regs idx) = if flag k₀ = true then 1 else 0 :=
    (hf _ (by omega)).trans (hflag k₀)
  have hck : y.mem (bT + y.regs idx) = (cur k₀).toNat := (hf _ (by omega)).trans (hcur k₀)
  have hta : targetBase ≠ addr := Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le ht_lt (by decide)))
  have htv : targetBase ≠ val := Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le ht_lt (by decide)))
  have hk0 := hcur0 k₀
  have hsum : (cur k₀).toNat + δ.toNat = (cur k₀ + δ).toNat := by omega
  refine WP.exists_execWithin ?_
  cases ht : flag k₀ <;>
    (try have := hsum ▸ hfitAdd k₀ ht) <;>
    wram_exec * [condAddBody, hta, htv, ht]
  all_goals exact ⟨by wram_simp * [hta, htv, ht, hsum, Bool.false_eq_true],
    fun i hi => by wram_simp [hr i hi], by wram_simp⟩

private theorem exec_dualMinvCode {w n bU bM : ℕ} {j₁ : Fin n} {s : HgState n}
    (hδ0 : 0 ≤ vget s.minv j₁)
    (hmin : ∀ j, vget s.used j = false → vget s.minv j₁ ≤ vget s.minv j)
    (x : Data 28) (hrn : x.regs rn = n) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hbU : x.regs baseUsed = bU) (hbM : x.regs baseMinv = bM)
    (hdisj : bM + n ≤ bU ∨ bU + n ≤ bM)
    (hused_x : ∀ j : Fin n, x.mem (bU + j.val) = if vget s.used j = true then 1 else 0)
    (hminv_x : ∀ j : Fin n, x.mem (bM + j.val) = (vget s.minv j).toNat)
    (hdelta : x.regs rdelta = (vget s.minv j₁).toNat)
    (hfitU : Fits w (bU + n)) (hfitM : Fits w (bM + n))
    (hfitSub : ∀ j : Fin n, vget s.used j = false →
      Fits w ((vget s.minv j).toNat - (vget s.minv j₁).toNat)) :
    ∃ y, ExecWithin w dualMinvCode x y (11 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ j : Fin n, y.mem (bM + j.val) = (vget (hgDual s (vget s.minv j₁)).minv j).toNat) ∧
      (∀ a, ¬(bM ≤ a ∧ a < bM + n) → y.mem a = x.mem a) := by
  refine (exec_prefixWriteLoop (T := 9) (d := bM) x
    (fun j => (vget (hgDual s (vget s.minv j₁)).minv j).toNat) hrn (by decide) ?_).imp
    fun y h => ⟨h.1.mono (by omega), h.2⟩
  intro y hr hlt hf
  set j : Fin n := ⟨y.regs idx, hlt⟩
  have hu_j : y.mem (bU + y.regs idx) = if vget s.used j = true then 1 else 0 :=
    (hf _ (by omega)).trans (hused_x j)
  have hm_j : y.mem (bM + y.regs idx) = (vget s.minv j).toNat := (hf _ (by omega)).trans (hminv_x j)
  refine WP.exists_execWithin ?_
  cases hu : vget s.used j <;>
    (try have hle := hmin j hu) <;>
    (try have hfs := hfitSub j hu) <;>
    wram_exec * [dualMinvBody, hu]
  all_goals refine ⟨?_, fun i hi => by wram_simp [hr i hi], by wram_simp⟩
  · wram_simp * [hgDual_minv, hu, Bool.false_eq_true]
    congr 1
    omega
  · wram_simp * [hgDual_minv, hu]

theorem exec_dualCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ} {r j₁ : Fin n}
    {s : HgState n} {bestRow : Fin n → Fin n}
    (hCW : ∀ u v, C (u, v) ≤ W)
    (hSI : HgStepInv (fun p => (C p : ℤ)) W r s bestRow)
    (hj₁ : vget s.used j₁ = false)
    (hmin : ∀ j, vget s.used j = false → vget s.minv j₁ ≤ vget s.minv j)
    (x : Data 28) (hb : BaseRegs n bC M x) (hSM : StepMem bC s bestRow x.mem)
    (hdelta : x.regs rdelta = (vget s.minv j₁).toNat)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w dualCode x y (33 * n + 9) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      StepMem bC (hgDual s (vget s.minv j₁)) bestRow y.mem ∧
      (∀ a, a < bC + n * n ∨ bC + n * n + 6 * n ≤ a → y.mem a = x.mem a) := by
  have hSD := hgStepInv_dual (c := fun p => (C p : ℤ))
    (fun u v => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hCW u v)⟩) hSI hj₁ hmin
  have hδ0 := (hSI.minv_bounds j₁).1
  have hfit_y (i : Fin n) (ht : vget s.tree i = true) :
      Fits w (vget s.y i + vget s.minv j₁).toNat := by
    have := hSD.y_bounds i
    rw [hgDual_y, ite_eq_left ht] at this
    exact hfit.of_le (by omega)
  have hfit_z (j : Fin n) (hu : vget s.used j = true) :
      Fits w (-vget s.z j + vget s.minv j₁).toNat := by
    have := hSD.z_bounds j
    rw [hgDual_z, ite_eq_left hu] at this
    exact hfit.of_le (by omega)
  have hfit_m (j : Fin n) (_ : vget s.used j = false) :
      Fits w ((vget s.minv j).toNat - (vget s.minv j₁).toNat) := by
    have := hSI.minv_bounds j
    exact hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold dualCode
  wram_call (exec_condAddCode baseTree baseY (bF := bC + n * n + 4 * n) (bT := bC + n * n)
      (δ := vget s.minv j₁) (hflag := hSM.htree) (hcur := hSM.hy)
      (hcur0 := fun i => (hSI.y_bounds i).1) (hfitAdd := hfit_y))
    with y₁ ⟨hr₁, hy₁, hf₁⟩
  wram_call (exec_condAddCode baseUsed baseNZ (bF := bC + n * n + 3 * n) (bT := bC + n * n + n)
      (δ := vget s.minv j₁) (flag := vget s.used) (cur := fun j => -vget s.z j)
      (hcur0 := fun j => neg_nonneg.mpr (hSI.z_bounds j).2) (hfitAdd := hfit_z))
    with y₂ ⟨hr₂, hnz₂, hf₂⟩
  · wram_call (exec_dualMinvCode (bU := bC + n * n + 3 * n) (bM := bC + n * n + 5 * n)
        (j₁ := j₁) (s := s) (hfitSub := hfit_m))
      with y₃ ⟨hr₃, hminv₃, hf₃⟩
    · refine ⟨by omega, by regs_frame, ?_, by mem_frame⟩
      struct_frame hSM
      · rw [hgDual_y]
        mem_frame [hy₁ i]
      · rw [hgDual_z, apply_ite Neg.neg, sub_eq_add_neg, neg_add, neg_neg]
        mem_frame [hnz₂ j]
    · exact fun j => by mem_frame [hSM.hused j]
    · exact fun j => by mem_frame [hSM.hminv j]
  · exact fun j => by mem_frame [hSM.hused j]
  · exact fun j => by mem_frame [hSM.hnz j]

end Cslib.Algorithms.WordRAM.Hungarian
