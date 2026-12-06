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
import CslibFrontier.Foundations.Data.Matrix.PairChunks

/-!
# Alternating-tree extension and slack relaxation (`extendCode`)

Internal `O(n)` subroutine applying `hgExtend` and updating `bestRow` and `minv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Hungarian

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Reg

/-- Update `bestRow[idx]` if `idx` is unused and relaxing via `ri0` strictly lowers slack. -/
private def relaxBestRowBody : Code .standard 28 := ram[
  addr ← baseBestRow + idx; val2 ← *addr;
  addr ← baseUsed + idx; val ← *addr;
  if val = zero then [
    addr ← ri0 * rn; addr ← addr + idx; addr ← baseC + addr; val ← *addr;
    addr ← baseNZ + idx; tmp ← *addr; val ← val + tmp;
    addr ← baseY + ri0; tmp ← *addr; val ← val - tmp;
    addr ← baseMinv + idx; tmp ← *addr;
    if val < tmp then [ val2 ← ri0 ] else [ tmp ← zero ]
  ] else [ tmp ← zero ];
  addr ← baseBestRow + idx; *addr ← val2; idx ← idx + one ]

/-- Update `bestRow` across all columns. -/
private def relaxBestRowCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) relaxBestRowBody)

/-- Update `minv[idx]` if `idx` is unused and relaxing via `ri0` lowers slack. -/
private def relaxMinvBody : Code .standard 28 := ram[
  addr ← baseMinv + idx; val2 ← *addr;
  addr ← baseUsed + idx; val ← *addr;
  if val = zero then [
    addr ← ri0 * rn; addr ← addr + idx; addr ← baseC + addr; val ← *addr;
    addr ← baseNZ + idx; tmp ← *addr; val ← val + tmp;
    addr ← baseY + ri0; tmp ← *addr; val ← val - tmp;
    if val < val2 then [ val2 ← val ] else [ tmp ← zero ]
  ] else [ tmp ← zero ];
  addr ← baseMinv + idx; *addr ← val2; idx ← idx + one ]

/-- Update `minv` across all columns. -/
private def relaxMinvCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) relaxMinvBody)

/-- Extend the tree by `rj1` and its mate `ri0`, then relax `bestRow` and `minv`. -/
def extendCode : Code .standard 28 :=
  .seq (ram[ addr ← baseUsed + rj1; *addr ← one; addr ← baseTree + ri0; *addr ← one ])
    (.seq relaxBestRowCode relaxMinvCode)

theorem exec_extendCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ} {r j₁ i₀ : Fin n}
    {s : HgState n} {bestRow : Fin n → Fin n}
    (hCW : ∀ u v, C (u, v) ≤ W)
    (hSI : HgStepInv (fun p => (C p : ℤ)) W r s bestRow)
    (x : Data 28) (hb : BaseRegs n bC M x)
    (hC : CostMem bC C x.mem) (hSM : StepMem bC s bestRow x.mem)
    (hrj1 : x.regs rj1 = j₁.val) (hri0 : x.regs ri0 = i₀.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w extendCode x y (48 * n + 10) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      StepMem bC (hgExtend (fun p => (C p : ℤ)) s j₁ i₀)
        (fun j => if vget (vset s.used j₁ true) j = false ∧
          hgRed (fun p => (C p : ℤ)) s.y s.z i₀ j < vget s.minv j then i₀ else bestRow j) y.mem ∧
      (∀ a, a < bC + n * n ∨ bC + n * n + 7 * n ≤ a → y.mem a = x.mem a) := by
  let used' := vset s.used j₁ true
  let tree' := vset s.tree i₀ true
  let bestRow' : Fin n → Fin n := fun j =>
    if vget used' j = false ∧ hgRed (fun p => (C p : ℤ)) s.y s.z i₀ j < vget s.minv j then
      i₀
    else bestRow j
  have hflag_upd (m : ℕ → ℕ) (b : ℕ) (v : Vector Bool n) (k₀ k : Fin n)
      (hv : m (b + k.val) = if vget v k = true then 1 else 0) :
      Function.update m (b + k₀.val) 1 (b + k.val) =
        if vget (vset v k₀ true) k = true then 1 else 0 := by
    rcases eq_or_ne k k₀ with rfl | hne
    · simp
    · rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega))), hv, vget_vset_ne _ _ hne.symm]
  let m₀ := Function.update (Function.update x.mem (bC + n * n + 3 * n + j₁.val) 1)
    (bC + n * n + 4 * n + i₀.val) 1
  have hused₀ (j : Fin n) : m₀ (bC + n * n + 3 * n + j.val) =
      if vget used' j = true then 1 else 0 :=
    (Function.update_of_ne (by omega) _ _).trans (hflag_upd x.mem _ s.used j₁ j (hSM.hused j))
  have htree₀ (i : Fin n) : m₀ (bC + n * n + 4 * n + i.val) =
      if vget tree' i = true then 1 else 0 :=
    hflag_upd _ _ s.tree i₀ i ((Function.update_of_ne (by omega) _ _).trans (hSM.htree i))
  have hout₀ (a : ℕ) (ha : ¬(bC + n * n + 3 * n ≤ a ∧ a < bC + n * n + 5 * n)) :
      m₀ a = x.mem a :=
    (Function.update_of_ne (by omega) _ _).trans (Function.update_of_ne (by omega) _ _)
  have hflag (j : Fin n) : (if vget (vset s.used j₁ true) j = true then 1 else 0 : ℕ) = 0 ↔
      vget (vset s.used j₁ true) j = false := by simp
  have hlt_red (j : Fin n) :
      (hgRed (fun p => (C p : ℤ)) s.y s.z i₀ j).toNat < (vget s.minv j).toNat ↔
        hgRed (fun p => (C p : ℤ)) s.y s.z i₀ j < vget s.minv j := by
    rw [Int.toNat_lt (hSI.feas i₀ j), Int.toNat_of_nonneg (hSI.minv_bounds j).1]
  have hrelax_ctx (y : Data 28) (hlt : y.regs idx < n)
      (hlo : ∀ a, a < bC + n * n + 5 * n → y.mem a = m₀ a)
      (hmi : y.mem (bC + n * n + 5 * n + y.regs idx) = m₀ (bC + n * n + 5 * n + y.regs idx)) :=
    And.intro ((hlo (bC + n * n + 3 * n + y.regs idx) (by omega)).trans (hused₀ ⟨y.regs idx, hlt⟩))
      (And.intro (hmi.trans ((hout₀ _ (by omega)).trans (hSM.hminv ⟨y.regs idx, hlt⟩)))
        (And.intro
          (id (α := i₀.val * n + y.regs idx < n * n)
            (Cslib.Matrix.pairIndex_lt (i₀, ⟨y.regs idx, hlt⟩)))
          (hSM.toOuterMem.hgRed_nat_eq hC (m := y.mem)
            (fun a _ ha => (hlo a (by omega)).trans (hout₀ a (by omega)))
            i₀ ⟨y.regs idx, hlt⟩ (hCW i₀ _) (hSI.y_bounds i₀) (hSI.z_bounds _) (hSI.feas i₀ _))))
  refine WP.exists_execWithin ?_
  wram_exec * [extendCode]
  unfold relaxBestRowCode relaxMinvCode
  wram_call (exec_prefixWriteLoop (T := 23) (d := bC + n * n + 6 * n)
      (e := fun j => (bestRow' j).val))
    with y₁ ⟨hr₁, hbest₁, hf₁⟩
  · wram_call (exec_prefixWriteLoop (T := 21) (d := bC + n * n + 5 * n)
        (e := fun j => (vget (hgExtend (fun p => (C p : ℤ)) s j₁ i₀).minv j).toNat))
      with y₂ ⟨hr₂, hminv₂, hf₂⟩
    · refine ⟨by omega, fun i hi => by wram_simp [hr₂ i hi, hr₁ i hi], ?_, by mem_frame⟩
      struct_frame hSM
      · exact (hf₂ _ (by omega)).trans ((hf₁ _ (by omega)).trans (hused₀ j))
      · exact (hf₂ _ (by omega)).trans ((hf₁ _ (by omega)).trans (htree₀ i))
    · intro y hr hlt hf
      set j : Fin n := ⟨y.regs idx, hlt⟩
      obtain ⟨hu_j, hm_j, hmul, hle_sub, hsum, hred⟩ :=
        hrelax_ctx y hlt
          (fun a ha => (hf a (by omega)).trans (hf₁ a (by omega)))
          ((hf _ (by omega)).trans (hf₁ _ (by omega)))
      refine WP.exists_execWithin ?_
      wram_exec * [relaxMinvBody, hred, hle_sub] <;>
        refine ⟨?_, fun i hi => by wram_simp [hr i hi], by wram_simp⟩
      all_goals wram_simp [hgExtend, hgRelax_minv, j]
      case pos.pos hu => simp [(hflag j).mp hu, min_eq_right ((hlt_red j).mp hc).le, j]
      case pos.neg hu => simp [(hflag j).mp hu, min_eq_left (not_lt.mp (mt (hlt_red j).mpr hc)), j]
      case neg => simp [Bool.eq_true_of_not_eq_false (mt (hflag j).mpr hc), j]
  · intro y hr hlt hf
    set j : Fin n := ⟨y.regs idx, hlt⟩
    have hbest_j : y.mem (bC + n * n + 6 * n + y.regs idx) = (bestRow j).val :=
      (hf _ (by omega)).trans ((hout₀ _ (by omega)).trans (hSM.hbest j))
    obtain ⟨hu_j, hm_j, hmul, hle_sub, hsum, hred⟩ :=
      hrelax_ctx y hlt (fun a ha => hf a (by omega)) (hf _ (by omega))
    dsimp only at hle_sub hsum hred
    refine WP.exists_execWithin ?_
    wram_exec * [relaxBestRowBody, hred, hle_sub] <;>
      refine ⟨?_, fun i hi => by wram_simp [hr i hi], by wram_simp⟩
    all_goals wram_simp [bestRow', used', j]
    case pos.pos hu => simp [(hflag j).mp hu, (hlt_red j).mp hc, j]
    case pos.neg => simp [mt (hlt_red j).mpr hc, j]
    case neg => simp [mt (hflag j).mpr hc, j]

end Cslib.Algorithms.WordRAM.Hungarian
