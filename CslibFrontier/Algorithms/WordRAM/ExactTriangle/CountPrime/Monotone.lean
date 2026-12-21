/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.State
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Monotone
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Tactic.UpdateSimp

/-!
# CountPrime workspace setup, numerical budgets, and modulus monotonicity

Actual native setup (`logarithm`, `layout`, and their composition `setup`) computes the ceiling
binary logarithm, the padded power-of-two side, and every matrix/residue/spread/workspace
pointer without any caller-supplied layout or depth certificate. The numerical scalar, address,
workspace, and native instruction budgets (`addressBudget`, `magnitudeBudget`, `memoryEnd`,
`readyCost`, `cost`) are monotone in the runtime modulus, allowing prime selection to call the
counter across candidate primes under one uniform admission, frame envelope, and step budget.

## Main definitions

* `layoutWordBound`, `LayoutRegisters`, `LayoutLocal`: physical envelope, computed pointer
  postcondition, and register footprint of `layout`.
* `addressBudget`, `MetadataRegister`, `CounterRegisters`: persistent metadata bank and address
  envelope established by `setup`.
* `magnitudeBudget`, `memoryEnd`, `readyCost`, `cost`: signed magnitude, workspace end, and
  native instruction budgets for the modular counter.

## Main results

* `exec_layout`, `exec_logarithm`, `exec_setup`: charged execution of the native power, ceiling
  logarithm, and combined setup routines.
* `magnitudeBudget_monotone_modulus`, `addressBudget_monotone_modulus`,
  `memoryEnd_monotone_modulus`, `cost_monotone_modulus`: monotonicity of all counter budgets in
  the runtime modulus.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM

/-- Original-parameter physical envelope for real layout arithmetic and power evaluation. -/
@[expose] def layoutWordBound (n p k scratch : ℕ) : ℕ :=
  scratch + 3 * (n * n) + 2 ^ k + 4 * (4 ^ k * p) + k + 2 * p + 16

/-- The actual metadata words computed by the native layout routine. This internal
postcondition contains no execution, time or multiplication contract. -/
structure LayoutRegisters (n p k scratch : ℕ) (x : Data 128) : Prop where
  /-- Original side survives the power call and all pointer arithmetic. -/
  side_eq : x.regs Reg.side = n
  /-- Original modulus survives. -/
  modulus_eq : x.regs Reg.modulus = p
  /-- Computed depth survives. -/
  depth_eq : x.regs Reg.depth = k
  /-- Original workspace base survives. -/
  scratch_eq : x.regs Reg.scratch = scratch
  /-- Actual native power result. -/
  paddedSide_eq : x.regs Reg.paddedSide = 2 ^ k
  /-- Original matrix length. -/
  cells_eq : x.regs Reg.cells = n * n
  /-- Padded cyclic-coefficient matrix length. -/
  area_eq : x.regs Reg.area = 4 ^ k * p
  /-- Padded scalar-matrix length. -/
  paddedCells_eq : x.regs Reg.paddedCells = 4 ^ k
  /-- Canonical signed positive modulus word. -/
  encodedModulus_eq : x.regs Reg.encodedModulus = 2 * p
  /-- First actual residue block. -/
  residueAB_eq : x.regs Reg.residueAB = scratch
  /-- Second actual residue block. -/
  residueBC_eq : x.regs Reg.residueBC = scratch + n * n
  /-- Third actual residue block. -/
  residueAC_eq : x.regs Reg.residueAC = scratch + 2 * (n * n)
  /-- Actual spread table. -/
  spread_eq : x.regs Reg.spread = scratch + 3 * (n * n)
  /-- Actual first coefficient matrix. -/
  matrixP_eq : x.regs Reg.matrixP = scratch + 3 * (n * n) + 2 ^ k
  /-- Actual second coefficient matrix. -/
  matrixQ_eq : x.regs Reg.matrixQ = scratch + 3 * (n * n) + 2 ^ k + 4 ^ k * p
  /-- Actual product coefficient matrix. -/
  matrixR_eq : x.regs Reg.matrixR = scratch + 3 * (n * n) + 2 ^ k + 2 * (4 ^ k * p)
  /-- Reusable native Strassen scratch begins after all three coefficient matrices. -/
  productScratch_eq : x.regs Reg.productScratch =
    scratch + 3 * (n * n) + 2 ^ k + 3 * (4 ^ k * p)

/-- Registers actually written by layout, including the complete low power bank. -/
@[expose] def LayoutLocal (i : Fin 128) : Prop := i.val < 5 ∨ i = Reg.paddedSide ∨
  i = Reg.cells ∨ i = Reg.paddedCells ∨ i = Reg.area ∨ i = Reg.encodedModulus ∨
  i = Reg.residueAB ∨ i = Reg.residueBC ∨ i = Reg.residueAC ∨ i = Reg.spread ∨
  i = Reg.matrixP ∨ i = Reg.matrixQ ∨ i = Reg.matrixR ∨ i = Reg.productScratch

instance (i : Fin 128) : Decidable (LayoutLocal i) :=
  inferInstanceAs (Decidable (i.val < 5 ∨ i = Reg.paddedSide ∨
    i = Reg.cells ∨ i = Reg.paddedCells ∨ i = Reg.area ∨ i = Reg.encodedModulus ∨
    i = Reg.residueAB ∨ i = Reg.residueBC ∨ i = Reg.residueAC ∨ i = Reg.spread ∨
    i = Reg.matrixP ∨ i = Reg.matrixQ ∨ i = Reg.matrixR ∨ i = Reg.productScratch))

/-- Compute every layout word through actual power/arithmetic instructions. All memory and
original argument registers survive; every intermediate fit follows from original n,p,k,scratch. -/
theorem exec_layout {w n p k scratch : ℕ} (x : Data 128)
    (hp : 0 < p) (hn : x.regs Reg.side = n) (hpr : x.regs Reg.modulus = p)
    (hk : x.regs Reg.depth = k) (hs : x.regs Reg.scratch = scratch)
    (h2 : x.regs Reg.two = 2) (hw : Fits w (layoutWordBound n p k scratch)) :
    ∃ y, ExecWithin w layout x y (4 * k + 20) ∧ LayoutRegisters n p k scratch y ∧
      y.mem = x.mem ∧ ∀ i, ¬LayoutLocal i → y.regs i = x.regs i := by
  have hsquare : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; rfl
  have harea : 4 ^ k ≤ 4 ^ k * p := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4 ^ k) (Nat.succ_le_of_lt hp)
  unfold layoutWordBound at hw
  wram_exec * [layout]
  wram_call (Power.exec 2 k (by decide) _ (by wram_simp) (by wram_simp) (by fits))
    canonical (Fin.castLE_injective _) with s ⟨value, _, _, memory, _, _⟩
  have value' : s.regs 0 = 2 ^ k := value
  wram_exec * [value', hsquare]
  refine ⟨⟨by wram_simp [hn], by wram_simp [hpr], by wram_simp [hk], by wram_simp [hs],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, by wram_simp; omega, by wram_simp; omega⟩,
    by wram_simp [memory], fun i hi => ?_⟩
  have hn' (j : Fin 128) (hj : LayoutLocal j) : i ≠ j := fun he => hi (he ▸ hj)
  have hval : 5 ≤ i.val := Nat.le_of_not_lt fun h => hi (Or.inl h)
  have hne2 : i ≠ Reg.low2 ∧ i ≠ Reg.low3 := by
    constructor <;> (intro h; subst i; contradiction)
  repeat rw [Data.set_regs_of_ne (hn' _ (by decide))]
  rw [Data.extend_castLE_regs_of_le _ _ i hval]
  wram_simp [hne2.1, hne2.2]

/-- Compute the real ceiling binary logarithm and establish the four native constants.
All original counter argument registers and memory are preserved. -/
theorem exec_logarithm {w : ℕ} (x : Data 128)
    (hw : Fits w (x.regs Reg.side + Nat.clog 2 (x.regs Reg.side) + 8)) :
    ∃ y, ExecWithin w logarithm x y (5 * Nat.clog 2 (x.regs Reg.side) + 11) ∧
      y.regs Reg.depth = Nat.clog 2 (x.regs Reg.side) ∧
      y.regs Reg.zero = 0 ∧ y.regs Reg.one = 1 ∧ y.regs Reg.two = 2 ∧ y.regs Reg.four = 4 ∧
      y.mem = x.mem ∧
      ∀ i, 4 ≤ i.val → i ≠ Reg.depth → i ≠ Reg.zero → i ≠ Reg.one →
        i ≠ Reg.two → i ≠ Reg.four → y.regs i = x.regs i := by
  unfold logarithm
  wram_exec *
  wram_call (NatClog.exec _ (by fits) (by wram_simp [NatClog.arg]; fits)
      (by wram_simp [NatClog.arg]; fits)) canonical (Fin.castLE_injective _)
    with t ⟨result, memory, _, _⟩
  wram_exec * [NatClog.result, result]
  wram_simp [NatClog.arg, memory, result]
  intro i hi hd h0 h1 h2 h4
  have hlow0 : i ≠ Reg.low0 := fun h => by subst i; contradiction
  rw [Data.set_regs_of_ne hd, Data.extend_castLE_regs_of_le _ _ i hi]
  update_simp [Data.set_regs]

/-- Original scalar/pointer envelope for actual address, index, length and count arithmetic.
The signed arithmetic magnitude envelope is accounted for separately. -/
@[expose] def addressBudget (n p k scratch a b c : ℕ) : ℕ :=
  32 * (a + b + c + scratch + n * n * n + n * n + 4 ^ k * p + 4 ^ k +
    2 ^ k + k + p + n + 4)

/-- Exactly the persistent counter metadata, excluding its mutable raw result. -/
@[expose] def MetadataRegister (j : Fin 128) : Prop :=
  64 ≤ j.val ∧ (j.val ≤ 86 ∨ j.val = 98 ∨ j.val = 101) ∧ j ≠ Reg.result

instance (j : Fin 128) : Decidable (MetadataRegister j) :=
  inferInstanceAs
    (Decidable (64 ≤ j.val ∧ (j.val ≤ 86 ∨ j.val = 98 ∨ j.val = 101) ∧ j ≠ Reg.result))

/-- The actual computed layout, protected original pointers and initialized constants. -/
structure CounterRegisters (n p k scratch a b c : ℕ) (x : Data 128) : Prop where
  /-- Computed powers, matrix lengths and all workspace pointers. -/
  layout : LayoutRegisters n p k scratch x
  /-- Original AB pointer. -/
  inputAB : x.regs Reg.inputAB = a
  /-- Original BC pointer. -/
  inputBC : x.regs Reg.inputBC = b
  /-- Original AC pointer. -/
  inputAC : x.regs Reg.inputAC = c
  /-- Actual constant zero. -/
  zero : x.regs Reg.zero = 0
  /-- Actual constant one. -/
  one : x.regs Reg.one = 1
  /-- Raw two, also the canonical signed word for one. -/
  two : x.regs Reg.two = 2
  /-- Actual constant four. -/
  four : x.regs Reg.four = 4

/-- Native stages that leave the persistent metadata unchanged retain its computed meaning. -/
theorem CounterRegisters.congr {n p k scratch a b c : ℕ} {x y : Data 128}
    (h : CounterRegisters n p k scratch a b c x)
    (keep : ∀ j, MetadataRegister j → y.regs j = x.regs j) :
    CounterRegisters n p k scratch a b c y := by
  rcases h with ⟨L, ha, hb, hc, h0, h1, h2, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases L
    constructor <;> rwa [keep _ (by decide)]
  all_goals rwa [keep _ (by decide)]

/-- Execute the actual depth calculation and layout, with every argument, constant, power and
pointer instruction charged. The input contains no padding-depth or layout certificate. -/
theorem exec_setup {W n p scratch a b c : ℕ} (x : Data 128) (hp0 : 0 < p)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (ha : x.regs Reg.inputAB = a) (hb : x.regs Reg.inputBC = b)
    (hc : x.regs Reg.inputAC = c) (hs : x.regs Reg.scratch = scratch)
    (hw : Fits W (layoutWordBound n p (Nat.clog 2 n) scratch + n + Nat.clog 2 n + 8)) :
    ∃ y, ExecWithin W setup x y (9 * Nat.clog 2 n + 31) ∧
      CounterRegisters n p (Nat.clog 2 n) scratch a b c y ∧ y.mem = x.mem := by
  obtain ⟨s, logRun, depth, h0, h1, h2, h4, memory, keep⟩ :=
    exec_logarithm (w := W) x (hn.symm ▸ by fits)
  have sk : s.regs Reg.depth = Nat.clog 2 n := by simpa only [hn] using depth
  obtain ⟨y, layoutRun, L, ym, yr⟩ := exec_layout (w := W) s hp0
    (by regs_frame) (by regs_frame) sk (by regs_frame) h2 (by fits)
  refine ⟨y, (logRun.seq layoutRun).mono (by rw [hn]; omega),
    ⟨L, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame⟩, ym.trans memory⟩

/-- The original entry/modulus bounds and the proved recursive signed magnitude envelope. -/
@[expose] def magnitudeBudget (p k A : ℕ) : ℕ := A + p + 2 * (p + 4) * 16 ^ k + 1

/-- The workspace ends after the actual root/descendant frame stack. -/
@[expose] def memoryEnd (n p k scratch : ℕ) : ℕ :=
  scratch + 3 * (n * n) + 2 ^ k + 4 * (4 ^ k * p) + 7 * (k + 1)

/-- Three real residue calls, table/two matrix writers, actual Strassen and the count scan. -/
@[expose] def readyCost (n p k : ℕ) : ℕ :=
  Strassen.traceBudget p k + (14 * p + 48) * 4 ^ k + 11 * (2 ^ k - 1) +
    91 * (n * n) + 4 * k + 81

/-- Complete caller execution, including its actual logarithm and layout setup, before halt. -/
@[expose] def cost (n p : ℕ) : ℕ := readyCost n p (Nat.clog 2 n) + 9 * Nat.clog 2 n + 31

/-- Increasing the modulus increases the signed magnitude budget. -/
theorem magnitudeBudget_monotone_modulus (k A : ℕ) :
    Monotone (fun p => magnitudeBudget p k A) := by
  intro p q hpq
  dsimp only [magnitudeBudget]
  gcongr

/-- One address envelope suffices for every modulus below its supplied maximum. -/
theorem addressBudget_monotone_modulus (n k scratch a b c : ℕ) :
    Monotone (fun p => addressBudget n p k scratch a b c) := by
  intro p q hpq
  dsimp only [addressBudget]
  gcongr

/-- All counter workspaces end before the workspace for the largest admitted modulus. -/
theorem memoryEnd_monotone_modulus (n k scratch : ℕ) :
    Monotone (fun p => memoryEnd n p k scratch) := by
  intro p q hpq
  dsimp only [memoryEnd]
  gcongr

/-- The complete native pre-halt counter cost is monotone in its runtime modulus. -/
theorem cost_monotone_modulus (n : ℕ) : Monotone (cost n) := by
  intro p q hpq
  have := Strassen.traceBudget_monotone (Nat.clog 2 n) hpq
  dsimp only [cost, readyCost]
  gcongr

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
