/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Hungarian.Instance
public import CslibFrontier.Algorithms.WordRAM.Hungarian.MemLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Input decoding, cost shifting, and output cost encoding subroutines

Internal `O(n²)` / `O(n)` pre- and post-processing steps (`setupCode`, `scanMaxCode`,
`fillCCode`, `sumCostCode`) around `coreCode` for `Data.init inst.encode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Hungarian

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Reg

/-- Read `n = mem[1]` and set up all constants and array bases starting at `baseC = 2 + n * n`. -/
def setupCode : Code .standard 28 := ram[
  zero ← #0; one ← #1; two ← #2;
  rn ← *one; rnn ← rn * rn; rM ← #0;
  baseC ← two + rnn;
  baseY ← baseC + rnn;
  baseNZ ← baseY + rn;
  baseColMate ← baseNZ + rn;
  baseUsed ← baseColMate + rn;
  baseTree ← baseUsed + rn;
  baseMinv ← baseTree + rn;
  baseBestRow ← baseMinv + rn;
  outBase ← baseBestRow + rn;
  baseRowMate ← outBase + one ]

/-- Scan input words `2 .. 2 + n² - 1` for `rM = max |cost|`. -/
private def scanMaxBody : Code .standard 28 := ram[
  addr ← two + idx; val ← *addr; val ← val / two;
  if rM < val then [ rM ← val ] else [ tmp ← zero ];
  idx ← idx + one ]

/-- Compute `rM` across all `n²` encoded entries. -/
def scanMaxCode : Code .standard 28 :=
  .seq (ram[ rM ← #0; idx ← #0 ]) (.loop (.lt idx rnn) scanMaxBody)

/-- Decode `Signed.encode` word `2 + idx` and store shifted cost `(cost + rM).toNat` at
`baseC + idx`. -/
private def fillCBody : Code .standard 28 := ram[
  addr ← two + idx; val ← *addr;
  val2 ← val / two; tmp ← val % two;
  if tmp = zero then [ val ← rM + val2 ] else [ val ← rM - val2 ];
  addr ← baseC + idx; *addr ← val; idx ← idx + one ]

/-- Populate `[baseC, baseC + n²)` with nonnegative shifted costs. -/
def fillCCode : Code .standard 28 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx rnn) fillCBody)

/-- Accumulate `C[idx, rowMate[idx]]` into `acc`. -/
private def sumCostBody : Code .standard 28 := ram[
  addr ← baseRowMate + idx; val ← *addr;
  addr ← idx * rn; addr ← addr + val; addr ← baseC + addr; val ← *addr;
  acc ← acc + val; idx ← idx + one ]

/-- Compute `Signed.encode` of the optimal unshifted matching cost into `acc`. -/
def sumCostCode : Code .standard 28 :=
  .seq (ram[ acc ← #0; idx ← #0 ])
    (.seq (.loop (.lt idx rn) sumCostBody)
      (ram[ val ← rn * rM;
            if acc < val then [
              val2 ← val - acc; acc ← two * val2; acc ← acc + one
            ] else [
              val2 ← acc - val; acc ← two * val2 ] ]))


private theorem wordBound_fits_layout {w : ℕ} (inst : Instance) (hw : Fits w inst.wordBound) :
    Fits w (2 + inst.n * inst.n + inst.n * inst.n + 8 * inst.n + 4 * inst.maxMag + 2) :=
  hw.of_le (by unfold Instance.wordBound; nlinarith)

theorem exec_setupCode {w : ℕ} (inst : Instance) (hw : Fits w inst.wordBound) :
    ∃ y₁, ExecWithin w setupCode (Data.init inst.encode) y₁ 16 ∧
      BaseRegs inst.n (2 + inst.n * inst.n) 0 y₁ ∧
      y₁.mem = (Data.init inst.encode : Data 28).mem := by
  have hfit_lay := wordBound_fits_layout inst hw
  refine WP.exists_execWithin ?_
  wram_exec * [setupCode, inst.init_mem_n]
  refine ⟨?_, rfl⟩
  constructor <;> first | (wram_simp; done) | (wram_simp; omega)

theorem exec_scanMaxCode {w : ℕ} (inst : Instance) (hw : Fits w inst.wordBound)
    (y₁ : Data 28) (hb₁ : BaseRegs inst.n (2 + inst.n * inst.n) 0 y₁)
    (hmem₁ : y₁.mem = (Data.init inst.encode : Data 28).mem) :
    ∃ y₂, ExecWithin w scanMaxCode y₁ y₂ (9 * inst.n * inst.n + 4) ∧
      BaseRegs inst.n (2 + inst.n * inst.n) (y₂.regs rM) y₂ ∧
      y₂.mem = (Data.init inst.encode : Data 28).mem ∧
      y₂.regs rM ≤ inst.maxMag ∧
      (∀ u v : Fin inst.n, (inst.cost (u, v)).natAbs ≤ y₂.regs rM) := by
  let n := inst.n
  let bC := 2 + n * n
  let x₀ : Data 28 := Data.init inst.encode
  have hfit_lay := wordBound_fits_layout inst hw
  have hpres : ∀ i : Fin 28, i.val < 16 → i ≠ rM → scanMaxBody.Preserves i := by decide
  let PM (k : ℕ) (y : Data 28) : Prop :=
    y.mem = x₀.mem ∧ y.regs rM ≤ inst.maxMag ∧
      (∀ q : ℕ, (hq : q < k) → (hq' : q < n * n) →
        (inst.cost (finProdFinEquiv.symm ⟨q, hq'⟩)).natAbs ≤ y.regs rM)
  refine WP.exists_execWithin ?_
  wram_exec * [scanMaxCode]
  refine WP.loop_count (N := n * n) (T := 7) PM (by decide) (by wram_simp [hb₁.hrnn]; rfl)
    (by wram_simp [Nat.zero_le])
    ⟨hmem₁, by wram_simp [Nat.zero_le], fun _ hq _ => by wram_simp at hq⟩ ?_ ?_
  · intro k hk v m hidx ⟨hmem, hM_le, hM_ge⟩
    wram_simp [PM, Data.havoc_mem] at hidx hmem hM_le hM_ge
    let p := finProdFinEquiv.symm ⟨k, hk⟩
    have hp_mul : p.1.val * n + p.2.val = k :=
      (Cslib.Matrix.pairIndex_eq_val_finProdFinEquiv p).trans
        (congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨k, hk⟩))
    have hload : x₀.mem (2 + k) = Signed.encode (inst.cost p) := by
      rw [← hp_mul]; exact inst.init_mem_cost p.1 p.2
    have hdiv : Signed.encode (inst.cost p) / 2 = (inst.cost p).natAbs := Signed.encode_div_two _
    have hmag_le : (inst.cost p).natAbs ≤ inst.maxMag := inst.natAbs_cost_le_maxMag p.1 p.2
    wram_exec * [scanMaxBody, hidx, hmem, hload, hdiv]
    all_goals
      refine ⟨by wram_simp, by wram_simp [hmem], by wram_simp [hmag_le, hM_le], fun q hq hq' => ?_⟩
      wram_simp
      rcases eq_or_ne q k with rfl | hne
      · first | exact le_rfl | exact le_of_not_gt ‹_›
      · first | exact (hM_ge q (by omega) hq').trans (le_of_lt ‹_›) | exact hM_ge q (by omega) hq'
  · intro v m _ ⟨hmem, hM_le, hM_ge⟩
    wram_simp [PM, Data.havoc_mem] at hmem hM_le hM_ge ⊢
    have hregs : ∀ i : Fin 28, i.val < 16 → i ≠ rM →
        (((y₁.set rM 0).set idx 0).havoc scanMaxBody v m).regs i = y₁.regs i :=
      fun i hi hne => by rw [Data.havoc_regs_of_preserves (hpres i hi hne)]; wram_simp [hne]
    have hrM_eq : (((y₁.set rM 0).set idx 0).havoc scanMaxBody v m).regs rM = v rM := by wram_simp
    refine ⟨by nlinarith, by regs_frame, hmem, hM_le, fun u v' => ?_⟩
    have hq : u.val * n + v'.val < n * n := Cslib.Matrix.pairIndex_lt (u, v')
    have h := hM_ge (u.val * n + v'.val) hq hq
    have hp_eq : (⟨u.val * n + v'.val, hq⟩ : Fin (n * n)) = finProdFinEquiv (u, v') :=
      Fin.ext (Cslib.Matrix.pairIndex_eq_val_finProdFinEquiv (u, v'))
    rwa [hp_eq, finProdFinEquiv.symm_apply_apply] at h

theorem exec_fillCCode {w M : ℕ} (inst : Instance) (hw : Fits w inst.wordBound)
    (hM_le : M ≤ inst.maxMag) (hM_ge : ∀ u v : Fin inst.n, (inst.cost (u, v)).natAbs ≤ M)
    (y₂ : Data 28) (hb₂ : BaseRegs inst.n (2 + inst.n * inst.n) M y₂)
    (hmem₂ : y₂.mem = (Data.init inst.encode : Data 28).mem) :
    ∃ y₃, ExecWithin w fillCCode y₂ y₃ (12 * inst.n * inst.n + 3) ∧
      BaseRegs inst.n (2 + inst.n * inst.n) M y₃ ∧
      CostMem (2 + inst.n * inst.n) (fun p => (inst.cost p + (M : ℤ)).toNat) y₃.mem := by
  let n := inst.n
  let bC := 2 + n * n
  let C : Fin n × Fin n → ℕ := fun p => (inst.cost p + (M : ℤ)).toNat
  have hfit_lay := wordBound_fits_layout inst hw
  refine (exec_prefixWriteLoop (T := 10) (d := bC) y₂ (fun q => C (finProdFinEquiv.symm q))
    hb₂.hrnn (by decide) ?_).imp fun y₃ ⟨he₃, hr₃, hm₃, _⟩ =>
      ⟨he₃.mono (by nlinarith), hb₂.of_eq (fun i hi => hr₃ i (by omega)), fun u v => ?_⟩
  · intro y hr hlt hf
    set p := finProdFinEquiv.symm ⟨y.regs idx, hlt⟩
    have hp_mul : p.1.val * n + p.2.val = y.regs idx :=
      (Cslib.Matrix.pairIndex_eq_val_finProdFinEquiv p).trans
        (congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨y.regs idx, hlt⟩))
    have hload : y.mem (2 + y.regs idx) = Signed.encode (inst.cost p) := by
      rw [hf _ (by simp only [bC]; omega), hmem₂, ← hp_mul]
      exact inst.init_mem_cost p.1 p.2
    have hdiv : Signed.encode (inst.cost p) / 2 = (inst.cost p).natAbs := Signed.encode_div_two _
    have hmod : Signed.encode (inst.cost p) % 2 = if inst.cost p < 0 then 1 else 0 :=
      Signed.encode_mod_two _
    have hmag_M : (inst.cost p).natAbs ≤ M := hM_ge p.1 p.2
    have hmag_le : (inst.cost p).natAbs ≤ inst.maxMag := inst.natAbs_cost_le_maxMag p.1 p.2
    refine WP.exists_execWithin ?_
    by_cases hneg : inst.cost p < 0
    · simp only [hneg, ↓reduceIte] at hmod
      wram_exec * [fillCBody, hload, hdiv, hmod]
      have heq : M - (inst.cost p).natAbs = (inst.cost p + M).toNat := by omega
      exact ⟨by wram_simp [bC, C, heq]; rfl, fun i hi => by wram_simp [hr i hi], by wram_simp⟩
    · simp only [hneg, ↓reduceIte] at hmod
      wram_exec * [fillCBody, hload, hdiv, hmod]
      have heq : M + (inst.cost p).natAbs = (inst.cost p + M).toNat := by omega
      exact ⟨by wram_simp [bC, C, heq]; rfl, fun i hi => by wram_simp [hr i hi], by wram_simp⟩
  · have h := hm₃ (finProdFinEquiv (u, v))
    rw [finProdFinEquiv.symm_apply_apply,
      ← Cslib.Matrix.pairIndex_eq_val_finProdFinEquiv] at h
    exact h

theorem exec_sumCostCode {w M : ℕ} (inst : Instance) (hw : Fits w inst.wordBound)
    (hM_le : M ≤ inst.maxMag)
    (hC_cast : ∀ p : Fin inst.n × Fin inst.n,
      (((inst.cost p + (M : ℤ)).toNat : ℕ) : ℤ) = inst.cost p + (M : ℤ))
    (hC_le : ∀ u v : Fin inst.n, (inst.cost (u, v) + (M : ℤ)).toNat ≤ 2 * M)
    (y₄ : Data 28) (hb₄ : BaseRegs inst.n (2 + inst.n * inst.n) M y₄)
    (hC₄ : CostMem (2 + inst.n * inst.n) (fun p => (inst.cost p + (M : ℤ)).toNat) y₄.mem)
    (hrm_eq : ∀ u : Fin inst.n,
      y₄.mem ((2 + inst.n * inst.n) + inst.n * inst.n + 7 * inst.n + 1 + u.val) =
        (inst.assignedCol u).val) :
    ∃ y₆, ExecWithin w sumCostCode y₄ y₆ (10 * inst.n + 10) ∧
      BaseRegs inst.n (2 + inst.n * inst.n) M y₆ ∧
      y₆.mem = y₄.mem ∧
      y₆.regs acc = inst.encodedMinCost := by
  let n := inst.n
  let bC := 2 + n * n
  let C : Fin n × Fin n → ℕ := fun p => (inst.cost p + (M : ℤ)).toNat
  have hfit_lay := wordBound_fits_layout inst hw
  have hfit_enc : Fits w (2 * (n * (2 * inst.maxMag)) + 1) :=
    hw.of_le (by unfold Instance.wordBound; simp only [n]; nlinarith)
  have hpres : ∀ i : Fin 28, i.val < 21 → sumCostBody.Preserves i := by decide
  let PS (k : ℕ) (y : Data 28) : Prop :=
    y.mem = y₄.mem ∧
      y.regs acc = (((List.finRange n).take k).map fun u => C (u, inst.assignedCol u)).sum ∧
      y.regs acc ≤ k * (2 * M)
  refine WP.exists_execWithin ?_
  unfold sumCostCode
  wram_exec *
  refine WP.loop_count (N := n) (T := 8) PS (by decide) (by wram_simp [hb₄.hrn]; rfl)
    (by wram_simp [Nat.zero_le]) ⟨rfl, by wram_simp; rfl, by wram_simp [Nat.zero_le]⟩ ?_ ?_
  · intro k hk v m hidx ⟨hmem, hacc_eq, hacc_le⟩
    wram_simp [PS, Data.havoc_mem] at hidx hmem hacc_eq hacc_le
    let u : Fin n := ⟨k, hk⟩
    let v' := inst.assignedCol u
    have hrm_u : y₄.mem (2 + inst.n * inst.n + inst.n * inst.n + 7 * inst.n + 1 + k) = v'.val :=
      hrm_eq u
    have hmul : k * inst.n + v'.val < inst.n * inst.n := Cslib.Matrix.pairIndex_lt (u, v')
    have hC_uv : y₄.mem (2 + inst.n * inst.n + (k * inst.n + v'.val)) = C (u, v') := hC₄ u v'
    have hC_uv_le : C (u, v') ≤ 2 * M := hC_le u v'
    have hacc_next : v acc + C (u, v') ≤ inst.n * (2 * inst.maxMag) := by
      have h1 : v acc + C (u, v') ≤ (k + 1) * (2 * M) := by nlinarith
      exact h1.trans (Nat.mul_le_mul (by omega) (by omega))
    wram_exec * [sumCostBody, hidx, hmem, hrm_u, hC_uv]
    refine ⟨by wram_simp, by wram_simp [hmem], ?_, by wram_simp; nlinarith⟩
    wram_simp
    rw [List.take_succ_finRange hk, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← hacc_eq]
  · intro v m _ ⟨hmem, hacc₅, hacc₅_le⟩
    wram_simp [PS, Data.havoc_mem] at hmem hacc₅ hacc₅_le
    have hregs : ∀ i : Fin 28, i.val < 21 →
        (((y₄.set acc 0).set idx 0).havoc sumCostBody v m).regs i = y₄.regs i :=
      fun i hi => by rw [Data.havoc_regs_of_preserves (hpres i hi)]; wram_simp
    have hsum_z : (v acc : ℤ) =
        matchingCost inst.cost (hungarian inst.cost).matching + (inst.n * M : ℕ) := by
      rw [List.take_of_length_le (by simp), ← Fin.sum_univ_def] at hacc₅
      rw [hacc₅, Nat.cast_sum]
      simp only [C, hC_cast]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        inst.sum_cost_assignedCol]
      push_cast
      ring
    set opt := matchingCost inst.cost (hungarian inst.cost).matching
    have hnM_le : inst.n * M ≤ inst.n * (2 * inst.maxMag) := Nat.mul_le_mul_left inst.n (by omega)
    have hacc_ub : v acc ≤ inst.n * (2 * inst.maxMag) :=
      hacc₅_le.trans (Nat.mul_le_mul_left inst.n (by omega))
    wram_exec *
    all_goals
      refine ⟨hb₄.of_eq fun i hi => ?_, by wram_simp [hmem], ?_⟩
      · have : i.val < 21 := by omega
        wram_simp [hregs i this]
      · wram_simp
        unfold Instance.encodedMinCost Signed.encode
        split_ifs <;> omega


end Cslib.Algorithms.WordRAM.Hungarian
