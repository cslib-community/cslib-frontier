/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native Convolution-3SUM matrix-building kernel and loop

This module provides the fixed native unsigned word-RAM graph builder for one tripartite
Convolution-3SUM instance: guarded signed weight selection, row-major memory layout, single-cell
construction of all three matrices, and the complete matrix-filling loop.

The constructions directly adapt `pickStmt`, `putStmt`, `ConvFill.Args.filled`, `fillCells`, and
`convFillBody` of Anthropic's [pinned graph builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem21a/Convolution/Fill.lean),
using the existing unsigned word RAM, its sign-and-magnitude encoding, and its proved subtraction
block. Every row/column calculation, index calculation, guarded input read, optional negation,
store, and loop instruction is charged; the graph builder does not invoke an Exact Triangle solver.

## Main definitions

* `Weight.select`: guarded read, falling back to the encoded filler.
* `Weight.store`: select, optionally negate, and store one graph weight.
* `Fill.Args`: layout and values of one tripartite instance.
* `Fill.Args.filled`: the memory after writing a prefix of each matrix.
* `Cell.step`: compute and write one cell of each matrix.
* `Fill.body`: one matrix cell and the loop-counter increment.
* `Fill.program`: initialize counters and fill all three matrices.

## Main results

* `Weight.exec_store`: at most twenty-eight native instructions at width `w + 2`.
* `Fill.Args.filled_ab`, `Fill.Args.filled_bc`, `Fill.Args.filled_ac`: reading a cell of each
  matrix prefix.
* `Fill.Args.filled_succ`: one round consists of exactly three writes.
* `Fill.Args.input_filled`: matrix writes preserve the input.
* `Fill.Args.matrices_filled`: the completed memory contains the mathematical reduction.
* `Cell.exec_step`: exact memory effect and a constant charged native instruction bound.
* `Fill.exec`: the complete matrix builder with charged time and memory correctness.

## References

* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013]
-/

@[expose] public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Weight

open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Cslib.Algorithms.ThreeSum (pick)

/-- Encoded signed index to read. -/
abbrev index : Fin 14 := ⟨9, by decide⟩
/-- Unsigned input length. -/
abbrev len : Fin 14 := ⟨10, by decide⟩
/-- Unsigned input base address. -/
abbrev base : Fin 14 := ⟨11, by decide⟩
/-- Encoded fallback value. -/
abbrev filler : Fin 14 := ⟨12, by decide⟩
/-- Unsigned destination address. -/
abbrev dest : Fin 14 := ⟨13, by decide⟩

/-- Select a signed input word into `right`, rejecting negative indices before any load. -/
def select : Code .standard 14 := ram[
  two ← #2; zero ← #0; magA ← index / two; signA ← index % two;
  right ← filler;
  if signA = zero then [
    if magA < len then [ magA ← base + magA; right ← *magA ]
    else [ right ← right ] ] else [ right ← right ] ]

/-- Store a selected weight, optionally negated; all five argument registers are preserved. -/
def store (negate : Bool) : Code .standard 14 :=
  .seq (.seq select (.op (.const left 0)))
    (.seq (if negate then subtract else .op (.copy result right)) (.op (.store dest result)))

private theorem exec_select {w N b : ℕ} {μ : ℕ → ℤ} {fill z : ℤ} (x : Data 14)
    (hindex : x.regs index = encode z) (hlen : x.regs len = N)
    (hbase : x.regs base = b) (hfiller : x.regs filler = encode fill)
    (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hz : GenericRAM.Signed.Fits w z) (haddr : Fits (w + 2) (b + N)) :
    ∃ y, ExecWithin (w + 2) select x y 9 ∧
      y.regs right = encode (pick N μ fill z) ∧ y.mem = x.mem := by
  have hsign : Fits (w + 2) (if z < 0 then 1 else 0) := by split_ifs <;> fits
  have hmag : Fits (w + 2) z.natAbs := by
    have := (encode_fits hz).mono (by omega : w + 1 ≤ w + 2)
    unfold encode at this
    split_ifs at this <;> fits
  refine WP.exists_execWithin ?_
  wram_exec * [select, hindex, hlen, hbase, hfiller, encode_div_two, encode_mod_two]
  · have hnn : 0 ≤ z := by
      split_ifs at *
      omega
    have hlt : z < N := by omega
    have heq : z.natAbs = z.toNat := by omega
    wram_simp [heq, hmem z.toNat (by omega)]
    simp [pick, hnn, hlt]
  · have hnot : ¬(0 ≤ z ∧ z < N) := fun ⟨hnn, hlt⟩ => hc (by omega)
    wram_simp [hfiller]
    simp [pick, hnot]
  · have hneg : ¬0 ≤ z := by split_ifs at hc <;> omega
    wram_simp [hfiller]
    simp [pick, hneg]

/-- A selected signed weight is stored within twenty-eight unsigned instructions. All address
arithmetic is charged, but computing the signed index and preparing arguments are caller costs.
The signed bounds are satisfiable even for negative, zero and out-of-range indices. -/
theorem exec_store {w N b d : ℕ} {μ : ℕ → ℤ} {fill z : ℤ} (negate : Bool) (x : Data 14)
    (hindex : x.regs index = encode z) (hlen : x.regs len = N)
    (hbase : x.regs base = b) (hfiller : x.regs filler = encode fill)
    (hdest : x.regs dest = d) (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hz : GenericRAM.Signed.Fits w z) (hfill : GenericRAM.Signed.Fits w fill)
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i)) (haddr : Fits (w + 2) (b + N)) :
    ∃ y, ExecWithin (w + 2) (store negate) x y 28 ∧
      y.mem = Function.update x.mem d
        (encode (if negate then -pick N μ fill z else pick N μ fill z)) ∧
      ∀ i : Fin 14, 9 ≤ i.val → y.regs i = x.regs i := by
  have hval : GenericRAM.Signed.Fits w (pick N μ fill z) := by
    unfold pick
    split_ifs with h
    · exact hμ _ (by omega)
    · exact hfill
  have hpres : ∀ i : Fin 14, 9 ≤ i.val → (store negate).Preserves i := by
    cases negate <;> decide
  obtain ⟨y, he, hym⟩ : ∃ y, ExecWithin (w + 2) (store negate) x y 28 ∧
      y.mem = Function.update x.mem d
        (encode (if negate then -pick N μ fill z else pick N μ fill z)) := by
    refine WP.exists_execWithin ?_
    wram_exec * [store]
    wram_call (exec_select x hindex hlen hbase hfiller hmem hz haddr) framed
      with v m ⟨hvr, hvm⟩
    cases negate <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · wram_exec * [hvr, hvm, hdest]
      wram_simp [hvm]
    · wram_exec *
      wram_call (exec_subtract (GenericRAM.Signed.fits_zero hz.1) hval _
        (by wram_simp [encode]; decide) (by wram_simp [hvr])) framed with v₁ m₁ ⟨hyr, hym, _⟩
      wram_simp at hym
      wram_exec * [hyr, hym, hvm, hdest]
      wram_simp [GenericRAM.Signed.Arithmetic.eval, zero_sub, hym, hvm]
  exact ⟨y, he, hym, fun i hi => he.regs_eq (hpres i hi)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Weight

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Fill

open Cslib.WordRAM.Signed (encode)
open Cslib.Algorithms.ThreeSum

/-- Input length, matrix side and instance number, input base and three matrix bases, input
values, and the filler. The bounds and disjointness assumptions belong to the execution theorem. -/
structure Args where
  /-- Input length. -/
  N : ℕ
  /-- Side length of each matrix. -/
  t : ℕ
  /-- Instance number. -/
  s : ℕ
  /-- Input base address. -/
  base : ℕ
  /-- AB matrix base address. -/
  ab : ℕ
  /-- BC matrix base address. -/
  bc : ℕ
  /-- AC matrix base address. -/
  ac : ℕ
  /-- Mathematical input values. -/
  values : ℕ → ℤ
  /-- Invalid-index filler. -/
  filler : ℤ

namespace Args

/-- The encoded AB weight in row-major cell `q`. -/
def valueAB (A : Args) (q : ℕ) : ℕ := encode (pick A.N A.values A.filler q)

/-- The encoded BC weight; a negative index is rejected before reading the input. -/
def valueBC (A : Args) (q : ℕ) : ℕ :=
  encode (pick A.N A.values A.filler ((q % A.t * A.t + A.s : ℕ) - ((q / A.t : ℕ) : ℤ)))

/-- The encoded AC weight; invalid entries retain the positive filler. -/
def valueAC (A : Args) (q : ℕ) : ℕ :=
  encode (-pick A.N A.values (-A.filler) ((q / A.t + q % A.t) * A.t + A.s : ℕ))

/-- The memory after writing the first `q` cells of all three matrices. -/
def filled (A : Args) (mem : ℕ → ℕ) (q : ℕ) : ℕ → ℕ := fun a =>
  if A.ab ≤ a ∧ a < A.ab + q then A.valueAB (a - A.ab)
  else if A.bc ≤ a ∧ a < A.bc + q then A.valueBC (a - A.bc)
  else if A.ac ≤ a ∧ a < A.ac + q then A.valueAC (a - A.ac)
  else mem a

/-- A zero-length prefix leaves all memory unchanged. -/
@[simp]
theorem filled_zero (A : Args) (mem : ℕ → ℕ) : A.filled mem 0 = mem := by
  funext a
  simp only [filled, Nat.add_zero]
  split_ifs <;> omega

/-- Reading cell `p < q` of the AB prefix returns `A.valueAB p`. -/
theorem filled_ab (A : Args) (mem : ℕ → ℕ) (q : ℕ) {p : ℕ} (hp : p < q) :
    A.filled mem q (A.ab + p) = A.valueAB p := by
  rw [filled, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- Reading cell `p < q` of the BC prefix returns `A.valueBC p`. -/
theorem filled_bc (A : Args) (mem : ℕ → ℕ) (q : ℕ) {p : ℕ}
    (hb : A.ab + q ≤ A.bc) (hp : p < q) : A.filled mem q (A.bc + p) = A.valueBC p := by
  rw [filled, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- Reading cell `p < q` of the AC prefix returns `A.valueAC p`. -/
theorem filled_ac (A : Args) (mem : ℕ → ℕ) (q : ℕ) {p : ℕ}
    (hb : A.ab + q ≤ A.bc) (hc : A.bc + q ≤ A.ac) (hp : p < q) :
    A.filled mem q (A.ac + p) = A.valueAC p := by
  rw [filled, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
    Nat.add_sub_cancel_left]

/-- One round writes one cell of each matrix, in AB, BC, AC order. -/
theorem filled_succ (A : Args) (mem : ℕ → ℕ) {q : ℕ}
    (hbc : A.ab + A.t * A.t ≤ A.bc) (hac : A.bc + A.t * A.t ≤ A.ac)
    (hq : q < A.t * A.t) :
    A.filled mem (q + 1) =
      Function.update (Function.update (Function.update (A.filled mem q)
        (A.ab + q) (A.valueAB q)) (A.bc + q) (A.valueBC q)) (A.ac + q) (A.valueAC q) := by
  funext a
  by_cases hab : a = A.ab + q
  · rw [hab, A.filled_ab mem (q + 1) (Nat.lt_succ_self q)]
    update_simp
  by_cases hbc' : a = A.bc + q
  · rw [hbc', A.filled_bc mem (q + 1) (by omega) (Nat.lt_succ_self q)]
    update_simp
  by_cases hac' : a = A.ac + q
  · rw [hac', A.filled_ac mem (q + 1) (by omega) (by omega) (Nat.lt_succ_self q)]
    update_simp
  have habiff : (A.ab ≤ a ∧ a < A.ab + (q + 1)) ↔ (A.ab ≤ a ∧ a < A.ab + q) := by omega
  have hbciff : (A.bc ≤ a ∧ a < A.bc + (q + 1)) ↔ (A.bc ≤ a ∧ a < A.bc + q) := by omega
  have haciff : (A.ac ≤ a ∧ a < A.ac + (q + 1)) ↔ (A.ac ≤ a ∧ a < A.ac + q) := by omega
  update_simp
  simp only [filled, habiff, hbciff, haciff]

/-- Cells outside the three written prefixes retain their old contents. -/
theorem outside_filled (A : Args) (mem : ℕ → ℕ) (q a : ℕ)
    (hab : ¬(A.ab ≤ a ∧ a < A.ab + q)) (hbc : ¬(A.bc ≤ a ∧ a < A.bc + q))
    (hac : ¬(A.ac ≤ a ∧ a < A.ac + q)) : A.filled mem q a = mem a := by
  simp [filled, hab, hbc, hac]

/-- Disjoint matrix prefixes preserve all input cells. -/
theorem input_filled (A : Args) (mem : ℕ → ℕ) (q : ℕ)
    (hinput : A.base + A.N ≤ A.ab) (hbc : A.ab ≤ A.bc) (hac : A.bc ≤ A.ac)
    {i : ℕ} (hi : i < A.N) : A.filled mem q (A.base + i) = mem (A.base + i) :=
  A.outside_filled mem q _ (by omega) (by omega) (by omega)

/-- The fully written blocks contain the three matrices of the mathematical reduction. -/
theorem matrices_filled (A : Args) (mem : ℕ → ℕ)
    (hbc : A.ab + A.t * A.t ≤ A.bc) (hac : A.bc + A.t * A.t ≤ A.ac)
    (a b c : Fin A.t) :
    A.filled mem (A.t * A.t) (A.ab + a.val * A.t + b.val) =
        encode (weightAB A.N A.values A.filler a b) ∧
    A.filled mem (A.t * A.t) (A.bc + b.val * A.t + c.val) =
        encode (weightBC A.N A.s A.values A.filler b c) ∧
    A.filled mem (A.t * A.t) (A.ac + a.val * A.t + c.val) =
        encode (weightAC A.N A.s A.values A.filler a c) := by
  have hcell (i j : Fin A.t) : i.val * A.t + j.val < A.t * A.t := by stride_omega [i.isLt, j.isLt]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc, A.filled_ab mem _ (hcell a b), weightAB_eq_pick]
    rfl
  · rw [Nat.add_assoc, A.filled_bc mem _ hbc (hcell b c), weightBC_eq_pick]
    simp only [valueBC, Nat.mul_add_div_of_lt _ c.isLt, Nat.mul_add_mod_of_lt c.isLt]
  · rw [Nat.add_assoc, A.filled_ac mem _ hbc hac (hcell a c), weightAC_eq_pick]
    simp only [valueAC, Nat.mul_add_div_of_lt _ c.isLt, Nat.mul_add_mod_of_lt c.isLt]

end Args
end Cslib.Algorithms.WordRAM.ThreeSum.Fill

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Cell

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.ThreeSum (pick)

/-- Current row-major cell. -/
abbrev cell : Fin 28 := 14
/-- Number of vertices per part. -/
abbrev side : Fin 28 := 15
/-- Instance number. -/
abbrev inst : Fin 28 := 16
/-- Base address of matrix AB. -/
abbrev matAB : Fin 28 := 17
/-- Base address of matrix BC. -/
abbrev matBC : Fin 28 := 18
/-- Base address of matrix AC. -/
abbrev matAC : Fin 28 := 19
/-- Input length. -/
abbrev len : Fin 28 := 10
/-- Input base address. -/
abbrev base : Fin 28 := 11
/-- Signed encoded filler. -/
abbrev filler : Fin 28 := 12

/-- Encoded source index. -/
abbrev index : Fin 28 := 9
/-- Current destination address. -/
abbrev dest : Fin 28 := 13
/-- Saved encoded filler. -/
abbrev saved : Fin 28 := 22
/-- Encoded negation of the filler. -/
abbrev negFill : Fin 28 := 23
/-- Computed row of the current cell. -/
abbrev row : Fin 28 := 24
/-- Computed column of the current cell. -/
abbrev col : Fin 28 := 25
/-- Place the fourteen weight registers at the start of the cell register file. -/
def embedding (i : Fin 14) : Fin 28 := ⟨i.val, by omega⟩
private theorem embedding_injective : Function.Injective embedding := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 28 => k.val) h

/-- The existing weight kernel embedded in the larger register file. -/
def writeWeight (negate : Bool) : Code .standard 28 :=
  (Weight.store negate).rename embedding

private theorem weight_preserves (negate : Bool) :
    ∀ i : Fin 28, 9 ≤ i.val → (writeWeight negate).Preserves i := by
  cases negate <;> decide

private theorem exec_weight {w N b d : ℕ} {μ : ℕ → ℤ} {fill z : ℤ}
    (negate : Bool) (x : Data 28)
    (hindex : x.regs index = encode z) (hlen : x.regs len = N)
    (hbase : x.regs base = b) (hfiller : x.regs filler = encode fill)
    (hdest : x.regs dest = d) (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hz : GenericRAM.Signed.Fits w z) (hfill : GenericRAM.Signed.Fits w fill)
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i)) (haddr : Fits (w + 2) (b + N)) :
    ∃ y, ExecWithin (w + 2) (writeWeight negate) x y 28 ∧
      y.mem = Function.update x.mem d
        (encode (if negate then -pick N μ fill z else pick N μ fill z)) ∧
      ∀ i : Fin 28, 9 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨y, he, hm, -⟩ := Weight.exec_store negate (x.comap embedding)
    hindex hlen hbase hfiller hdest hmem hz hfill hμ haddr
  have hr := he.rename embedding_injective
  exact ⟨_, hr, hm, fun i hi => hr.regs_eq (weight_preserves negate i hi)⟩

/-- Save the filler, compute the coordinates and prepare its negation operands. -/
def prepareSetup : Code .standard 28 := ram[
  saved ← filler; row ← cell / side; col ← cell % side; left ← #0; right ← filler ]

/-- Compute the row and column, save the filler, and form its signed negation. -/
def prepare : Code .standard 28 := ram[
  ⟪prepareSetup⟫; ⟪subtract⟫; negFill ← result ]

/-- Write the AB cell, including encoding its index and calculating its address. -/
def setupAB : Code .standard 28 := ram[ index ← cell + cell; dest ← matAB + cell ]

/-- Write the AB cell after computing its index and destination. -/
def putAB : Code .standard 28 := ram[ ⟪setupAB⟫; ⟪writeWeight false⟫ ]

/-- Write BC, testing for a negative index before unsigned subtraction. -/
def setupBC : Code .standard 28 := ram[
  index ← col * side; index ← index + inst;
  if index < row then [ index ← #3 ] else [
    index ← index - row; index ← index + index ];
  dest ← matBC + cell ]

/-- Write BC after computing its guarded signed index and destination. -/
def putBC : Code .standard 28 := ram[ ⟪setupBC⟫; ⟪writeWeight false⟫ ]

/-- Write AC with negated filler before negating the selected value, then restore the filler. -/
def setupAC : Code .standard 28 := ram[
  index ← row + col; index ← index * side; index ← index + inst;
  index ← index + index; dest ← matAC + cell; filler ← negFill ]

/-- Write AC and restore the caller's positive filler. -/
def putAC : Code .standard 28 := ram[
  ⟪setupAC⟫; ⟪writeWeight true⟫; filler ← saved ]

/-- Compute and write all three entries at the current row-major cell. -/
def step : Code .standard 28 := ram[
  ⟪prepare⟫; ⟪putAB⟫; ⟪putBC⟫; ⟪putAC⟫ ]

private theorem step_preserves : ∀ i : Fin 28,
    i.val = 10 ∨ i.val = 11 ∨ (14 ≤ i.val ∧ i.val ≤ 21) ∨ 26 ≤ i.val →
      step.Preserves i := by decide +kernel

private theorem picked_index {N a b : ℕ} {μ : ℕ → ℤ} {F : ℤ} :
    pick N μ F (if a < b then -1 else (a - b : ℕ)) =
      pick N μ F ((a : ℤ) - b) := by
  by_cases h : a < b
  · simp [h, pick]
  · simp only [h, ↓reduceIte, show ((a - b : ℕ) : ℤ) = (a : ℤ) - b by omega]

private theorem exec_prepare {w q t : ℕ} {F : ℤ} (x : Data 28)
    (hq : x.regs cell = q) (ht : x.regs side = t) (hf : x.regs filler = encode F)
    (hrow : Fits (w + 2) (q / t)) (hcol : Fits (w + 2) (q % t))
    (hF : GenericRAM.Signed.Fits w F) :
    ∃ y, ExecWithin (w + 2) prepare x y 23 ∧ y.mem = x.mem ∧
      y.regs row = q / t ∧ y.regs col = q % t ∧
      y.regs saved = encode F ∧ y.regs negFill = encode (-F) := by
  wram_exec [prepare, prepareSetup, hq, ht, hf]
  wram_call (exec_subtract (GenericRAM.Signed.fits_zero hF.1) hF _
    (by wram_simp [encode]; decide) (by wram_simp)) framed with v m ⟨hur, hum, _⟩
  wram_exec [hur, hum]
  wram_simp [hum, GenericRAM.Signed.Arithmetic.eval, zero_sub]

private theorem exec_AB {w N b d q : ℕ} {μ : ℕ → ℤ} {F : ℤ} (x : Data 28)
    (hcell : x.regs cell = q) (hmat : x.regs matAB = d)
    (hlen : x.regs len = N) (hbase : x.regs base = b) (hfiller : x.regs filler = encode F)
    (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hq : GenericRAM.Signed.Fits w (q : ℤ)) (hF : GenericRAM.Signed.Fits w F)
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (haddr : Fits (w + 2) (b + N)) (hd : Fits (w + 2) (d + q)) :
    ∃ y, ExecWithin (w + 2) putAB x y 30 ∧
      y.mem = Function.update x.mem (d + q) (encode (pick N μ F q)) := by
  have hqfit : Fits (w + 2) (q + q) := by
    simpa only [encode_natCast_eq_add_self] using (encode_fits hq).mono (by omega : w + 1 ≤ w + 2)
  wram_exec [putAB, setupAB, hcell, hmat]
  wram_call (exec_weight (d := d + q) false _
    (by wram_simp [encode_natCast_eq_add_self]) (by wram_simp [hlen]) (by wram_simp [hbase])
    (by wram_simp [hfiller]) (by wram_simp) (by wram_simp; exact hmem)
    hq hF hμ haddr) with y ⟨hym, _⟩
  wram_simp at hym
  exact ⟨by omega, hym⟩

private theorem exec_BC {w N b d q r c t s : ℕ} {μ : ℕ → ℤ} {F : ℤ} (x : Data 28)
    (hcell : x.regs cell = q) (hmat : x.regs matBC = d)
    (hrow : x.regs row = r) (hcol : x.regs col = c)
    (ht : x.regs side = t) (hs : x.regs inst = s)
    (hlen : x.regs len = N) (hbase : x.regs base = b) (hfiller : x.regs filler = encode F)
    (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hidx : GenericRAM.Signed.Fits w ((c * t + s : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w F) (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (haddr : Fits (w + 2) (b + N)) (hd : Fits (w + 2) (d + q)) :
    ∃ y, ExecWithin (w + 2) putBC x y 35 ∧
      y.mem = Function.update x.mem (d + q) (encode (pick N μ F ((c * t + s : ℕ) - (r : ℤ)))) := by
  let a := c * t + s
  have hfit : Fits (w + 2) (a + a) := by
    simpa only [encode_natCast_eq_add_self] using (encode_fits hidx).mono (by omega : w + 1 ≤ w + 2)
  have h3 : Fits (w + 2) 3 := (show Fits 2 3 from by decide).mono (by omega)
  wram_exec [putBC, setupBC, hcell, hmat, hrow, hcol, ht, hs]
  · have hix : GenericRAM.Signed.Fits w (-1 : ℤ) :=
      ⟨hidx.1, by have := hidx.2.1; have := hidx.2.2; omega, by have := hidx.2.2; omega⟩
    wram_call (exec_weight (d := d + q) (z := -1) false _
      (by wram_simp [encode]; decide) (by wram_simp [hlen]) (by wram_simp [hbase])
      (by wram_simp [hfiller]) (by wram_simp) (by wram_simp; exact hmem)
      hix hF hμ haddr) with y ⟨hym, _⟩
    wram_simp at hym
    exact ⟨by omega, by simpa only [← picked_index, hc, ↓reduceIte, Bool.false_eq_true] using hym⟩
  · have hix : GenericRAM.Signed.Fits w ((a - r : ℕ) : ℤ) :=
      hidx.of_natAbs_le (by rw [Int.natAbs_natCast]; dsimp [a]; omega)
    wram_call (exec_weight (d := d + q) (z := (a - r : ℕ)) false _
      (by wram_simp [encode_natCast_eq_add_self, a]) (by wram_simp [hlen]) (by wram_simp [hbase])
      (by wram_simp [hfiller]) (by wram_simp) (by wram_simp; exact hmem)
      hix hF hμ haddr) with y ⟨hym, _⟩
    wram_simp at hym
    exact ⟨by omega, by simpa only [← picked_index, hc, ↓reduceIte, Bool.false_eq_true] using hym⟩

private theorem exec_AC {w N b d q r c t s : ℕ} {μ : ℕ → ℤ} {F : ℤ} (x : Data 28)
    (hcell : x.regs cell = q) (hmat : x.regs matAC = d)
    (hrow : x.regs row = r) (hcol : x.regs col = c)
    (ht : x.regs side = t) (hs : x.regs inst = s)
    (hlen : x.regs len = N) (hbase : x.regs base = b)
    (hsaved : x.regs saved = encode F) (hneg : x.regs negFill = encode (-F))
    (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hidx : GenericRAM.Signed.Fits w (((r + c) * t + s : ℕ) : ℤ))
    (hpos : 0 < t) (hF : GenericRAM.Signed.Fits w (-F))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (haddr : Fits (w + 2) (b + N)) (hd : Fits (w + 2) (d + q)) :
    ∃ y, ExecWithin (w + 2) putAC x y 35 ∧
      y.mem = Function.update x.mem (d + q)
        (encode (-pick N μ (-F) ((r + c) * t + s : ℕ))) ∧
      y.regs filler = encode F := by
  let a := (r + c) * t + s
  have hfit : Fits (w + 2) (a + a) := by
    simpa only [encode_natCast_eq_add_self] using (encode_fits hidx).mono (by omega : w + 1 ≤ w + 2)
  have hrc_le : r + c ≤ a := by dsimp [a]; nlinarith
  wram_exec [putAC, setupAC, hcell, hmat, hrow, hcol, ht, hs, hneg]
  wram_call (exec_weight (d := d + q) (z := (a : ℤ)) true _
    (by wram_simp [encode_natCast_eq_add_self, a]) (by wram_simp [hlen]) (by wram_simp [hbase])
    (by wram_simp) (by wram_simp) (by wram_simp; exact hmem)
    hidx hF hμ haddr) framed with v m ⟨hum, _⟩
  wram_exec [hsaved]
  wram_simp [hum, a]

/-- All index computations, three guarded loads, optional signed negation, stores and argument
preparation take at most 128 native instructions. The final halt is excluded. Input cells precede
the AB and BC destinations, and the AC destination may alias the input; the three writes occur
in AB, BC, AC order. -/
theorem exec_step {w N b ab bc ac q t s : ℕ} {μ : ℕ → ℤ} {F : ℤ} (x : Data 28)
    (hcell : x.regs cell = q) (ht : x.regs side = t) (hs : x.regs inst = s)
    (hab : x.regs matAB = ab) (hbc : x.regs matBC = bc) (hac : x.regs matAC = ac)
    (hlen : x.regs len = N) (hbase : x.regs base = b) (hf : x.regs filler = encode F)
    (hmem : ∀ i < N, x.mem (b + i) = encode (μ i))
    (hq : q < t * t) (hidx : GenericRAM.Signed.Fits w ((2 * (t * t) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w F) (hnF : GenericRAM.Signed.Fits w (-F))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (haddr : Fits (w + 2) (b + N))
    (habfit : Fits (w + 2) (ab + q)) (hbcfit : Fits (w + 2) (bc + q))
    (hacfit : Fits (w + 2) (ac + q))
    (hbelowAB : b + N ≤ ab) (hbelowBC : b + N ≤ bc) :
    ∃ y, ExecWithin (w + 2) step x y 128 ∧
      y.mem = Function.update (Function.update (Function.update x.mem
        (ab + q) (encode (pick N μ F q)))
        (bc + q) (encode (pick N μ F ((q % t * t + s : ℕ) - ((q / t : ℕ) : ℤ)))))
        (ac + q) (encode (-pick N μ (-F) ((q / t + q % t) * t + s : ℕ))) ∧
      y.regs filler = x.regs filler ∧
      ∀ i : Fin 28, i.val = 10 ∨ i.val = 11 ∨
        (14 ≤ i.val ∧ i.val ≤ 21) ∨ 26 ≤ i.val → y.regs i = x.regs i := by
  have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hnat (k : ℕ) (hk : k ≤ 2 * (t * t) + s + 1) : GenericRAM.Signed.Fits w (k : ℤ) :=
    hidx.of_natAbs_le (by rwa [Int.natAbs_natCast])
  have hfits (k : ℕ) (hk : k ≤ 2 * (t * t) + s + 1) : Fits (w + 2) k :=
    ((encode_fits (hnat k hk)).mono (by omega)).of_le (by rw [encode_natCast_eq_add_self]; omega)
  obtain ⟨y, he, hym, hyf⟩ : ∃ y, ExecWithin (w + 2) step x y 128 ∧
      y.mem = Function.update (Function.update (Function.update x.mem
        (ab + q) (encode (pick N μ F q)))
        (bc + q) (encode (pick N μ F ((q % t * t + s : ℕ) - ((q / t : ℕ) : ℤ)))))
        (ac + q) (encode (-pick N μ (-F) ((q / t + q % t) * t + s : ℕ))) ∧
      y.regs filler = x.regs filler := by
    wram_exec [step]
    wram_call (exec_prepare x hcell ht hf
      (hfits _ (Nat.le_trans (Nat.div_le_self _ _) (by omega)))
      (hfits _ (Nat.le_trans (Nat.mod_le _ _) (by omega))) hF)
      framed with v₁ m₁ ⟨hpm, hpr, hpc, hpF, hpnF⟩
    wram_call (exec_AB _ (by wram_simp [hcell]) (by wram_simp [hab]) (by wram_simp [hlen])
      (by wram_simp [hbase]) (by wram_simp [hf]) (by wram_simp [hpm]; exact hmem)
      (hnat _ (by omega)) hF hμ haddr habfit) framed with v₂ m₂ ham
    have hamem : ∀ i < N, m₂ (b + i) = encode (μ i) := fun i hi => by
      rw [ham, Function.update_of_ne (by omega), hpm]; exact hmem i hi
    wram_call (exec_BC (r := q / t) (c := q % t) (t := t) (s := s) _
      (by wram_simp [hcell]) (by wram_simp [hbc]) (by wram_simp [hpr])
      (by wram_simp [hpc]) (by wram_simp [ht]) (by wram_simp [hs]) (by wram_simp [hlen])
      (by wram_simp [hbase]) (by wram_simp [hf]) (by wram_simp; exact hamem)
      (hnat _ (by stride_omega)) hF hμ haddr hbcfit) framed with v₃ m₃ hvm
    have hvmem : ∀ i < N, m₃ (b + i) = encode (μ i) := fun i hi => by
      rw [hvm, Function.update_of_ne (by omega)]; exact hamem i hi
    wram_call (exec_AC (r := q / t) (c := q % t) (t := t) (s := s) _
      (by wram_simp [hcell]) (by wram_simp [hac]) (by wram_simp [hpr])
      (by wram_simp [hpc]) (by wram_simp [ht]) (by wram_simp [hs]) (by wram_simp [hlen])
      (by wram_simp [hbase]) (by wram_simp [hpF]) (by wram_simp [hpnF])
      (by wram_simp; exact hvmem)
      (hnat _ (by rw [Nat.add_mul]; stride_omega [Nat.div_lt_of_lt_mul hq]))
      htpos hnF hμ haddr hacfit) with y ⟨hym, hyf⟩
    wram_simp at hym
    exact ⟨by omega, by rw [hym, hvm, ham, hpm], hyf.trans hf.symm⟩
  exact ⟨y, he, hym, hyf, fun i hi => he.regs_eq (step_preserves i hi)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Cell

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Fill

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Register holding the number of cells in each matrix. -/
abbrev area : Fin 28 := 20
/-- Loop increment. -/
abbrev one : Fin 28 := 21

/-- Write all three weights at the current cell and advance the counter. -/
def body : Code .standard 28 := ram[
  ⟪Cell.step⟫; Cell.cell ← Cell.cell + one ]

/-- Initialize the counter and matrix area, then write each row-major cell. -/
def program : Code .standard 28 :=
  .seq (ram[ Cell.cell ← #0; one ← #1; area ← Cell.side * Cell.side ])
    (.loop (.lt Cell.cell area) body)

/-- Fill three disjoint matrices within `131t² + 5` native instructions, excluding the halt.
All matrix addresses and the one-past-end addresses fit target words. The signed index bound
and both signs of the filler fit the source width. The program keeps its input and parameters. -/
theorem exec {w : ℕ} (A : Args) (x : Data 28)
    (ht : x.regs Cell.side = A.t) (hs : x.regs Cell.inst = A.s)
    (hab : x.regs Cell.matAB = A.ab) (hbc : x.regs Cell.matBC = A.bc)
    (hac : x.regs Cell.matAC = A.ac) (hlen : x.regs Cell.len = A.N)
    (hbase : x.regs Cell.base = A.base) (hf : x.regs Cell.filler = encode A.filler)
    (hmem : ∀ i < A.N, x.mem (A.base + i) = encode (A.values i))
    (hidx : GenericRAM.Signed.Fits w ((2 * (A.t * A.t) + A.s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w A.filler) (hnF : GenericRAM.Signed.Fits w (-A.filler))
    (hμ : ∀ i < A.N, GenericRAM.Signed.Fits w (A.values i))
    (haddr : Fits (w + 2) (A.base + A.N))
    (habfit : Fits (w + 2) (A.ab + A.t * A.t))
    (hbcfit : Fits (w + 2) (A.bc + A.t * A.t))
    (hacfit : Fits (w + 2) (A.ac + A.t * A.t))
    (hbelow : A.base + A.N ≤ A.ab)
    (hABBC : A.ab + A.t * A.t ≤ A.bc) (hBCAC : A.bc + A.t * A.t ≤ A.ac) :
    ∃ y, ExecWithin (w + 2) program x y (131 * (A.t * A.t) + 5) ∧
      y.mem = A.filled x.mem (A.t * A.t) ∧
      y.regs Cell.side = A.t ∧ y.regs Cell.inst = A.s ∧
      y.regs Cell.matAB = A.ab ∧ y.regs Cell.matBC = A.bc ∧ y.regs Cell.matAC = A.ac ∧
      y.regs Cell.len = A.N ∧ y.regs Cell.base = A.base ∧
      y.regs Cell.filler = encode A.filler := by
  let P (i : Fin 28) : Prop := i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨
    (15 ≤ i.val ∧ i.val ≤ 19)
  let Inv (j : ℕ) (y : Data 28) : Prop :=
    (∀ i, P i → y.regs i = x.regs i) ∧ y.regs one = 1 ∧
    y.regs area = A.t * A.t ∧
    y.mem = A.filled x.mem j
  have hbody (y : Data 28) (hy : Inv (y.regs Cell.cell) y) (hlt : y.regs Cell.cell < A.t * A.t) :
      ∃ z, ExecWithin (w + 2) body y z 129 ∧ Inv (y.regs Cell.cell + 1) z ∧
        z.regs Cell.cell = y.regs Cell.cell + 1 := by
    obtain ⟨hr, ho, ha, hm⟩ := hy
    have hinput : ∀ i < A.N, y.mem (A.base + i) = encode (A.values i) := fun i hi => by
      rw [hm, A.input_filled x.mem _ hbelow (by omega) (by omega) hi]; exact hmem i hi
    wram_exec [body]
    wram_call (Cell.exec_step y rfl
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame)
      hinput hlt hidx hF hnF hμ haddr (by fits) (by fits) (by fits) hbelow (by omega))
      framed with v m ⟨hzmem, hzf, hzreg⟩
    wram_exec (disch := first | fits | omega) [ho]
    refine ⟨⟨?_, by wram_simp [ho], by wram_simp [ha], ?_⟩, by wram_simp⟩
    · intro i hi
      have hne : i ≠ Cell.cell := Fin.ne_of_val_ne (by dsimp only [P, Cell.cell] at hi ⊢; omega)
      rw [Data.set_regs_of_ne hne]
      by_cases hif : i = Cell.filler
      · subst i; wram_simp [hzf, hr _ hi]
      · have hiv : i.val ≠ 12 := fun hv => hif (Fin.ext hv)
        exact (hzreg i (by dsimp only [P] at hi; omega)).trans (hr i hi)
    · wram_simp
      rw [A.filled_succ x.mem hABBC hBCAC hlt, ← hm]
      simpa only [Args.valueAB, Args.valueBC, Args.valueAC] using hzmem
  wram_exec (disch := first | fits | omega) [program, ht]
  wram_call (ExecWithin.loop_count Inv (fun _ hy => hy.2.2.1) hbody (by wram_simp; omega)
    ⟨fun i hi => by
      have hne : i ≠ area ∧ i ≠ one ∧ i ≠ Cell.cell := by
        dsimp only [P] at hi
        refine ⟨?_, ?_, ?_⟩ <;>
          (intro h; have := congrArg Fin.val h; norm_num [area, one, Cell.cell] at this; omega)
      wram_simp [hne.1, hne.2.1, hne.2.2],
      by wram_simp, by wram_simp, by wram_simp [Args.filled_zero]⟩)
    with y ⟨⟨hr, _, _, hm⟩, _⟩
  exact ⟨by wram_simp; omega, hm, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Fill

end
