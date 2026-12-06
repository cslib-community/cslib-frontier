/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native zero/one matrices for an Exact Triangle instance

The input contains ordinary unsigned residues. Each output cell computes its row, middle vertex
and label through charged division/remainder instructions. Cells outside the selected piece are
zero; all other cells test the required modular adjacency. The same seventeen registers serve
the left `n×D` and right `D×n` matrices, with no supplied indexing table.

The X/Y output entries are raw unsigned words `0` and `1`. A consumer using canonical
`Signed.encode` matrix entries must double each entry while copying it into that input and
charge the conversion instruction. Scalar headers, pointers and query coordinates remain raw
unsigned words.

This directly adapts the adjacency formulas in the pinned
[Theorem 17 instance builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/WriteMatrices.lean).
The native implementation visits each output cell once; the source clears and then marks cells.

## Main definitions

* `WriteMatrices.Args`: matrix dimensions, residue/piece parameters and memory blocks.
* `WriteMatrices.entry`: the zero/one value at a flat output position.
* `WriteMatrices.program`: fixed native left/right matrix builders.

## Main results

* `WriteMatrices.exec`: complete charged execution and the output/input frame.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.WriteMatrices

open Cslib.WordRAM

/-- Runtime arguments of one matrix-building call. -/
structure Args where
  /-- Residue matrix base. -/
  src : ℕ
  /-- Output matrix base. -/
  dst : ℕ
  /-- Number of vertices in each outer part. -/
  n : ℕ
  /-- Padded middle dimension. -/
  D : ℕ
  /-- Positive modulus. -/
  p : ℕ
  /-- First vertex of the selected piece. -/
  first : ℕ
  /-- Number of vertices in the piece. -/
  length : ℕ
  /-- A–B query residue. -/
  rho : ℕ

/-- Raw unsigned zero/one row-major adjacency. A true side chooses the right `D×n` matrix;
false chooses the left `n×D` matrix. The source residue matrix has shape `n×n`. A signed-matrix
consumer encodes these entries by doubling them. -/
def entry (rightSide : Bool) (A : Args) (R : ℕ → ℕ) (q : ℕ) : ℕ :=
  let line := if rightSide then q % A.n else q / A.D
  let middle := if rightSide then q / A.n else q % A.D
  let label := middle % A.p
  let vertex := middle / A.p
  if vertex < A.length then
    let r := R (line * A.n + A.first + vertex)
    let wanted := if rightSide then (A.p - r) % A.p else (r + A.rho) % A.p
    if label = wanted then 1 else 0
  else 0

/-- Every raw adjacency entry is a zero/one word, including padding. -/
theorem entry_le_one (side : Bool) (A : Args) (R : ℕ → ℕ) (q : ℕ) :
    entry side A R q ≤ 1 := by
  cases side <;> dsimp only [entry] <;> split_ifs <;> omega

/-- Residue input pointer. -/
abbrev src : Fin 17 := 0
/-- Output matrix pointer. -/
abbrev dst : Fin 17 := 1
/-- Outer dimension. -/
abbrev size : Fin 17 := 2
/-- Middle dimension. -/
abbrev dimension : Fin 17 := 3
/-- Modulus. -/
abbrev modulus : Fin 17 := 4
/-- First vertex of the piece. -/
abbrev first : Fin 17 := 5
/-- Piece length. -/
abbrev length : Fin 17 := 6
/-- Query residue. -/
abbrev rho : Fin 17 := 7
/-- Flat output cursor. -/
abbrev idx : Fin 17 := 8
/-- Number of output cells. -/
abbrev area : Fin 17 := 9
/-- Selected source row. -/
abbrev line : Fin 17 := 10
/-- Selected vertex within the piece. -/
abbrev vertex : Fin 17 := 11
/-- Middle label. -/
abbrev label : Fin 17 := 12
/-- Address temporary. -/
abbrev addr : Fin 17 := 13
/-- Residue and output value temporary. -/
abbrev value : Fin 17 := 14
/-- Constant zero. -/
abbrev zero : Fin 17 := 15
/-- Constant one. -/
abbrev one : Fin 17 := 16

/-- The eight runtime arguments occupy registers 0–7. -/
structure Entry (A : Args) (x : Data 17) : Prop where
  /-- Source pointer. -/
  src : x.regs src = A.src
  /-- Destination pointer. -/
  dst : x.regs dst = A.dst
  /-- Outer dimension. -/
  size : x.regs size = A.n
  /-- Middle dimension. -/
  dimension : x.regs dimension = A.D
  /-- Modulus. -/
  modulus : x.regs modulus = A.p
  /-- First vertex. -/
  first : x.regs first = A.first
  /-- Piece length. -/
  length : x.regs length = A.length
  /-- Query residue. -/
  rho : x.regs rho = A.rho

/-- Compute the source row and decode the middle label using actual arithmetic instructions. -/
def indices (rightSide : Bool) : Code .standard 17 :=
  if rightSide then ram[
    line ← idx % size; vertex ← idx / size; label ← vertex % modulus;
    vertex ← vertex / modulus ]
  else ram[
    line ← idx / dimension; vertex ← idx % dimension; label ← vertex % modulus;
    vertex ← vertex / modulus ]

/-- Read the selected residue and form its required label. -/
def readLabel (rightSide : Bool) : Code .standard 17 :=
  .seq (ram[ addr ← line * size; addr ← addr + first; addr ← addr + vertex;
    addr ← src + addr; value ← *addr ])
    (if rightSide then ram[ value ← modulus - value; value ← value % modulus ]
    else ram[ value ← value + rho; value ← value % modulus ])

/-- Write one zero/one cell and increment the flat cursor. -/
def body (rightSide : Bool) : Code .standard 17 :=
  .seq (indices rightSide)
    (.seq (.branch (.lt vertex length)
      (.seq (readLabel rightSide)
        (.branch (.eq label value) (.op (.copy value one)) (.op (.copy value zero))))
      (.op (.copy value zero)))
      (ram[ addr ← dst + idx; *addr ← value; idx ← idx + one ]))

/-- The complete builder initializes constants and visits all output positions once. -/
def program (rightSide : Bool) : Code .standard 17 :=
  .seq (ram[ zero ← #0; one ← #1; idx ← #0; area ← size * dimension ])
    (.loop (.lt idx area) (body rightSide))

/-- The instruction graph has fixed size and never reads the physical word width. -/
theorem program_fixed (rightSide : Bool) :
    (program rightSide).size ≤ 64 ∧ ¬(program rightSide).ReadsWidth := by
  cases rightSide <;> decide

/-- Construct every entry of a left or right instance matrix in `20nD+6` native instructions,
excluding the halt. The source is an actual residue array below the output. All cells outside
the output block and all eight arguments are preserved. No adjacency table is supplied. -/
theorem exec {w : ℕ} (side : Bool) (A : Args) (R : ℕ → ℕ) (x : Data 17)
    (hx : Entry A x) (hrho : A.rho < A.p) (hpiece : A.first + A.length ≤ A.n)
    (hR : ∀ i < A.n * A.n, R i < A.p)
    (hinput : ∀ i < A.n * A.n, x.mem (A.src + i) = R i)
    (hsrc : Fits w (A.src + A.n * A.n)) (hdst : Fits w (A.dst + A.n * A.D))
    (hmod : Fits w (2 * A.p)) (hdisj : A.src + A.n * A.n ≤ A.dst) :
    ∃ y, ExecWithin w (program side) x y (20 * (A.n * A.D) + 6) ∧ Entry A y ∧
      y.regs idx = A.n * A.D ∧
      (Block.mk A.dst (A.n * A.D)).Realizes y.mem (fun i => entry side A R i) ∧
      (∀ a, ¬(Block.mk A.dst (A.n * A.D)).Owns a → y.mem a = x.mem a) := by
  let E := entry side A R
  rcases hside : side with _ | _ <;> (
    refine WP.exists_execWithin ?_
    wram_exec [program, hx.size, hx.dimension]
    wram_fold (fun rest y =>
        y.regs idx + rest.length = A.n * A.D ∧
        (∀ j < y.regs idx, y.mem (A.dst + j) = E j) ∧
        ∀ a, ¬(A.dst ≤ a ∧ a < A.dst + y.regs idx) → y.mem a = x.mem a)
      over (List.replicate (A.n * A.D) ()) cost (fun _ => 18)
    case init => wram_simp; exact ⟨by simp, fun _ h => h.elim, fun _ _ => trivial⟩
    case exit => rintro v m ⟨hk, -⟩; omega
    case step =>
      rintro _ as v m ⟨hk, hym, hyout⟩
      have hlt : v idx < A.n * A.D := by omega
      refine ⟨by omega, ?_⟩
      simp only [body, indices, Bool.false_eq_true, ↓reduceIte]
      wram_exec [hx.dst, hx.size, hx.dimension, hx.modulus, hx.length]
      · have hv := hc; clear hc
        have hrow : (if side then v idx % A.n else v idx / A.D) < A.n := by
          simp only [hside, Bool.false_eq_true, ↓reduceIte]; stride_omega
        simp only [hside, Bool.false_eq_true, ↓reduceIte] at hrow
        have hpoint : (if side then v idx % A.n else v idx / A.D) * A.n + A.first +
            (if side then v idx / A.n else v idx % A.D) / A.p < A.n * A.n := by
          simp only [hside, Bool.false_eq_true, ↓reduceIte]; stride_omega
        have hkey := hR _ hpoint
        have hread : m (A.src + ((if side then v idx % A.n else v idx / A.D) * A.n + A.first +
            (if side then v idx / A.n else v idx % A.D) / A.p)) =
            R ((if side then v idx % A.n else v idx / A.D) * A.n + A.first +
              (if side then v idx / A.n else v idx % A.D) / A.p) := by
          rw [hyout _ (by omega)]; exact hinput _ hpoint
        simp only [hside, Bool.false_eq_true, ↓reduceIte] at hpoint hkey hread
        have hfit1 : Fits w ((if side then v idx % A.n else v idx / A.D) * A.n + A.first) := by
          simp only [hside, Bool.false_eq_true, ↓reduceIte]
          exact hsrc.of_le ((Nat.le_add_right _ _).trans (hpoint.le.trans (Nat.le_add_left _ _)))
        simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfit1
        rw [readLabel]
        simp only [Bool.false_eq_true, ↓reduceIte]
        wram_exec [hx.src, hx.dst, hx.size, hx.modulus, hx.first, hx.rho, hread]
        all_goals
          simp only [Data.set_regs_self, Data.set_mem, Data.write_mem, Data.havoc_mem]
          refine ⟨by omega, fun j hj => ?_, fun a ha => ?_⟩
          · by_cases h : j = v idx
            · subst j; update_simp; simp [E, entry, hside, hv, hc]
            · update_simp; exact hym j (by omega)
          · update_simp; exact hyout a (by omega)
      · wram_simp [Data.write_mem]
        refine ⟨by omega, fun j hj => ?_, fun a ha => ?_⟩
        · by_cases h : j = v idx
          · subst j; update_simp; simp [E, entry, hside, hc]
          · update_simp; exact hym j (by omega)
        · update_simp; exact hyout a (by omega)
    case post =>
      rintro v m ⟨hk, hym, hyout⟩
      have hend : v idx = A.n * A.D := by omega
      refine ⟨by simp [List.sum_replicate]; omega,
        ⟨by wram_simp [hx.src], by wram_simp [hx.dst], by wram_simp [hx.size],
         by wram_simp [hx.dimension], by wram_simp [hx.modulus], by wram_simp [hx.first],
         by wram_simp [hx.length], by wram_simp [hx.rho]⟩,
        hend, fun i => by
          simpa only [Block.read, E, hside] using hym i (by simpa only [hend] using i.isLt),
        fun a ha => hyout a (by simpa only [hend, Block.Owns] using ha)⟩)

end Cslib.Algorithms.WordRAM.ExactTriangle.WriteMatrices
