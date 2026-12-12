/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Splitting
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native zero/one instance matrices, modular semantics and record pairs

This module constructs and characterizes the native zero/one matrices and six-word records for an
Exact Triangle instance:

* `WriteMatrices.program` writes either the left `n×D` or right `D×n` raw unsigned zero/one
  adjacency matrix from ordinary unsigned residues in seventeen registers, visiting each output
  cell once with charged division/remainder instructions and zeroing padded positions. A consumer
  using canonical `Signed.encode` matrix entries doubles each entry while copying and charges the
  conversion instruction; scalar headers, pointers and query coordinates remain raw unsigned words.
* `MatrixSpec` identifies the active middle positions `vertex * p + label` of `WriteMatrices.entry`
  with the modular adjacency relations of `lopInstance` and confirms padded positions are zero.
* `InstancePair.program` writes a six-word record `(rho,piece,queries,count,X,Y)` followed
  immediately by the raw unsigned zero/one matrices `X : n×D` and `Y : D×n`, reusing
  `WriteMatrices.program` and sharing the earlier query words by reference. `setup`, `writeHeader`,
  `deliverLeft`, `deliverRight` and `matrix` are exposed internal stages reused by the complete
  catalogue controller.

This directly adapts the adjacency formulas in the pinned
[Theorem 17 instance builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/WriteMatrices.lean).

## Main definitions

* `WriteMatrices.Args`: matrix dimensions, residue/piece parameters and memory blocks.
* `WriteMatrices.entry`: the zero/one value at a flat output position.
* `WriteMatrices.program`: fixed native left/right matrix builders.
* `InstancePair.program`: fixed thirty-two-register matrix-pair and record writer.
* `InstancePair.leftArgs`, `InstancePair.rightArgs`: existing matrix-writer arguments read
  directly from the runtime registers.

## Main results

* `WriteMatrices.exec`: complete charged execution and the output/input frame.
* `MatrixSpec.left_entry`, `MatrixSpec.right_entry`: left adjacency is `label ≡ weight + rho`,
  right adjacency is `label ≡ -weight`.
* `MatrixSpec.left_padding`, `MatrixSpec.right_padding`: padded middle positions are zero.
* `MatrixSpec.left_lopInstance`, `MatrixSpec.right_lopInstance`: raw matrix ones are exactly
  the corresponding edges of the existing finite lopsided instance.
* `InstancePair.exec`: both exact matrices and the real record, with a combined outside frame
  and a `40nD+38` charged instruction bound before halt.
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

end

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.MatrixSpec

open Cslib.Algorithms.ExactTriangle WriteMatrices

private theorem eq_mod_iff {p label r : ℕ} (hl : label < p) :
    label = r % p ↔ (label : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
  rw [Int.natCast_modEq_iff]
  change label = r % p ↔ label % p = r % p
  rw [Nat.mod_eq_of_lt hl]

private theorem residue_modEq {p : ℕ} (hp : 0 < p) (w : ℤ) :
    ((w.natMod p : ℕ) : ℤ) ≡ w [ZMOD (p : ℤ)] := resFin_modEq (by omega) w

private theorem left_label {p label rho : ℕ} (hl : label < p) (w : ℤ) :
    label = (w.natMod p + rho) % p ↔
      (label : ℤ) ≡ w + (rho : ℤ) [ZMOD (p : ℤ)] := by
  rw [eq_mod_iff hl]
  have h := (residue_modEq (by omega : 0 < p) w).add (Int.ModEq.refl (rho : ℤ))
  rw [Nat.cast_add]
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

private theorem right_label {p label : ℕ} (hl : label < p) (w : ℤ) :
    label = (p - w.natMod p) % p ↔ (label : ℤ) ≡ -w [ZMOD (p : ℤ)] := by
  rw [eq_mod_iff hl]
  have hr : w.natMod p < p := Int.natMod_lt (by omega)
  have hp0 : (p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h := hp0.sub (residue_modEq (by omega : 0 < p) w)
  rw [Nat.cast_sub hr.le]
  simp only [zero_sub] at h
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- The native left matrix has exactly the intended modular adjacency at every active middle
vertex. Pointers do not enter this semantic assertion. -/
theorem left_entry (A : Args) (R : ℕ → ℕ) (a : Fin A.n) (v : Fin A.length)
    (label : Fin A.p) (hpad : A.length * A.p ≤ A.D) (w : ℤ)
    (hR : R (a.val * A.n + A.first + v.val) = w.natMod A.p) :
    entry false A R (a.val * A.D + (v.val * A.p + label.val)) =
      if (label.val : ℤ) ≡ w + (A.rho : ℤ) [ZMOD (A.p : ℤ)] then 1 else 0 := by
  have hm : v.val * A.p + label.val < A.D := by stride_omega [v.isLt, label.isLt]
  simp only [entry, Bool.false_eq_true, ↓reduceIte, Nat.mul_add_div_of_lt _ hm,
    Nat.mul_add_mod_of_lt hm, Nat.mul_add_mod_of_lt label.isLt, Nat.mul_add_div_of_lt _ label.isLt,
    v.isLt, hR, left_label label.isLt]

/-- The right matrix uses the negated B–C weight and the transposed residue lookup. -/
theorem right_entry (A : Args) (R : ℕ → ℕ) (b : Fin A.n) (v : Fin A.length)
    (label : Fin A.p) (w : ℤ)
    (hR : R (b.val * A.n + A.first + v.val) = w.natMod A.p) :
    entry true A R ((v.val * A.p + label.val) * A.n + b.val) =
      if (label.val : ℤ) ≡ -w [ZMOD (A.p : ℤ)] then 1 else 0 := by
  simp only [entry, ↓reduceIte, Nat.mul_add_div_of_lt _ b.isLt, Nat.mul_add_mod_of_lt b.isLt,
    Nat.mul_add_mod_of_lt label.isLt, Nat.mul_add_div_of_lt _ label.isLt, v.isLt, hR,
    right_label label.isLt]

/-- A padded middle column is zero even if its input residue would otherwise match. -/
theorem left_padding (A : Args) (R : ℕ → ℕ) (a : Fin A.n) (middle : Fin A.D)
    (hpad : A.length ≤ middle.val / A.p) :
    entry false A R (a.val * A.D + middle.val) = 0 := by
  simp only [entry, Bool.false_eq_true, ↓reduceIte,
    Nat.mul_add_mod_of_lt middle.isLt, show ¬middle.val / A.p < A.length by omega]

/-- A padded middle row of the right matrix is zero. -/
theorem right_padding (A : Args) (R : ℕ → ℕ) (b : Fin A.n) (middle : Fin A.D)
    (hpad : A.length ≤ middle.val / A.p) :
    entry true A R (middle.val * A.n + b.val) = 0 := by
  simp only [entry, ↓reduceIte, Nat.mul_add_div_of_lt _ b.isLt,
    show ¬middle.val / A.p < A.length by omega]

/-- Active left cells are precisely the adjacency of the existing finite lopsided instance.
The source-array equation relates original weights to their actual Euclidean residues, and
the local-to-original vertex equation identifies the selected piece coordinate. -/
theorem left_lopInstance (A : Args) (R : ℕ → ℕ)
    (wAB wBC wAC : Fin A.n → Fin A.n → ℤ) (g chunk k : ℕ) (rho : Fin A.p)
    (hrho : A.rho = rho.val) (a c : Fin A.n) (v : Fin A.length) (label : Fin A.p)
    (hpiece : c ∈ piece A.n A.D g k) (hvertex : A.first + v.val = c.val)
    (hpad : A.length * A.p ≤ A.D)
    (hR : ∀ a c, R (a.val * A.n + c.val) = (wAC a c).natMod A.p) :
    entry false A R (a.val * A.D + (v.val * A.p + label.val)) = 1 ↔
      (lopInstance wAB wBC wAC A.D g A.p ⟨rho, chunk, k⟩).adjA
        a (⟨c, hpiece⟩, label) := by
  rw [left_entry A R a v label hpad (wAC a c) (by rw [Nat.add_assoc, hvertex, hR]), hrho]
  simp [lopInstance]

/-- Active right cells are precisely the adjacency of the same finite lopsided instance;
the stored right matrix uses its original B–C row and local middle vertex. -/
theorem right_lopInstance (A : Args) (R : ℕ → ℕ)
    (wAB wBC wAC : Fin A.n → Fin A.n → ℤ) (g chunk k : ℕ) (rho : Fin A.p)
    (b c : Fin A.n) (v : Fin A.length) (label : Fin A.p)
    (hpiece : c ∈ piece A.n A.D g k) (hvertex : A.first + v.val = c.val)
    (hR : ∀ b c, R (b.val * A.n + c.val) = (wBC b c).natMod A.p) :
    entry true A R ((v.val * A.p + label.val) * A.n + b.val) = 1 ↔
      (lopInstance wAB wBC wAC A.D g A.p ⟨rho, chunk, k⟩).adjB
        (⟨c, hpiece⟩, label) b := by
  rw [right_entry A R b v label (wBC b c) (by rw [Nat.add_assoc, hvertex, hR])]
  simp [lopInstance]

end Cslib.Algorithms.WordRAM.ExactTriangle.MatrixSpec

namespace Cslib.Algorithms.WordRAM.ExactTriangle.InstancePair

open Cslib.WordRAM

/-- Computed A–C residue-array pointer. -/
abbrev srcLeft : Fin 32 := 17
/-- Computed B–C residue-array pointer. -/
abbrev srcRight : Fin 32 := 18
/-- First word of the instance record. -/
abbrev base : Fin 32 := 19
/-- Outer matrix dimension. -/
abbrev size : Fin 32 := 20
/-- Padded middle matrix dimension. -/
abbrev dimension : Fin 32 := 21
/-- Positive residue modulus. -/
abbrev modulus : Fin 32 := 22
/-- First original vertex in the piece. -/
abbrev first : Fin 32 := 23
/-- Actual number of vertices in the piece. -/
abbrev length : Fin 32 := 24
/-- Query residue. -/
abbrev rho : Fin 32 := 25
/-- Actual query-pair pointer. -/
abbrev queries : Fin 32 := 26
/-- Actual number of query pairs. -/
abbrev count : Fin 32 := 27
/-- Index of the original piece. -/
abbrev piece : Fin 32 := 28
/-- Constant one, preserved by both matrix calls. -/
abbrev one : Fin 32 := 29
/-- Header cursor. -/
abbrev addr : Fin 32 := 30
/-- Number of words in one matrix. -/
abbrev area : Fin 32 := 31

/-- Existing left-matrix arguments, with its output following the six-word record. -/
@[expose]
def leftArgs (x : Data 32) : WriteMatrices.Args where
  src := x.regs srcLeft
  dst := x.regs base + 6
  n := x.regs size
  D := x.regs dimension
  p := x.regs modulus
  first := x.regs first
  length := x.regs length
  rho := x.regs rho

/-- Existing right-matrix arguments, immediately following the left matrix. -/
@[expose]
def rightArgs (x : Data 32) : WriteMatrices.Args :=
  { leftArgs x with
    src := x.regs srcRight
    dst := x.regs base + 6 + x.regs size * x.regs dimension }

/-- Compute the left output pointer and matrix area with native arithmetic. -/
@[expose]
def setup : Code .standard 32 :=
  let dst : Fin 32 := 1
  ram[ one ← #1; addr ← #6; dst ← base + addr; area ← size * dimension ]

/-- Write the actual query reference and both computed matrix pointers. -/
@[expose]
def writeHeader : Code .standard 32 :=
  let dst : Fin 32 := 1
  let scratch : Fin 32 := 0
  ram[ addr ← base; *addr ← rho; addr ← addr + one; *addr ← piece;
    addr ← addr + one; *addr ← queries; addr ← addr + one; *addr ← count;
    addr ← addr + one; *addr ← dst; addr ← addr + one;
    scratch ← dst + area; *addr ← scratch ]

/-- Deliver the seven remaining left-matrix arguments; its destination is already computed. -/
@[expose]
def deliverLeft : Code .standard 32 :=
  let src : Fin 32 := 0
  let n : Fin 32 := 2
  let D : Fin 32 := 3
  let p : Fin 32 := 4
  let start : Fin 32 := 5
  let len : Fin 32 := 6
  let residue : Fin 32 := 7
  ram[ src ← srcLeft; n ← size; D ← dimension; p ← modulus;
    start ← first; len ← length; residue ← rho ]

/-- The left writer preserves its argument registers, so only the source and output pointer
change for the right call. -/
@[expose]
def deliverRight : Code .standard 32 :=
  let src : Fin 32 := 0
  let dst : Fin 32 := 1
  ram[ src ← srcRight; dst ← dst + area ]

/-- Reuse either native matrix writer in the lower seventeen registers. -/
@[expose]
def matrix (side : Bool) : Code .standard 32 :=
  (WriteMatrices.program side).rename (Fin.castLE (by decide))

/-- Complete record and matrix-pair construction. -/
@[expose]
def program : Code .standard 32 :=
  .seq (.seq setup writeHeader) (.seq deliverLeft (.seq (matrix false)
    (.seq deliverRight (matrix true))))

/-- Finite code independent of every runtime dimension and physical width. -/
theorem program_fixed : program.size ≤ 160 ∧ ¬program.ReadsWidth := by decide

/-- Six raw unsigned record words: residue, piece index, shared query pointer/count, then the
two computed matrix pointers. Matrix entries themselves are raw zero/one words. -/
@[expose]
def recordWords (x : Data 32) : Fin 6 → ℕ :=
  ![x.regs rho, x.regs piece, x.regs queries, x.regs count, (leftArgs x).dst, (rightArgs x).dst]

/-- Write both actual matrices and their shared-query instance record. The source arrays are
ordinary residue words before the output region. Existing `WriteMatrices.entry` supplies the
semantics; no adjacency array, execution or time contract is an input. Halt is excluded. -/
theorem exec {w : ℕ} (x : Data 32) (L R : ℕ → ℕ)
    (hrho : x.regs rho < x.regs modulus)
    (hpiece : x.regs first + x.regs length ≤ x.regs size)
    (hL : ∀ i < x.regs size * x.regs size, L i < x.regs modulus)
    (hR : ∀ i < x.regs size * x.regs size, R i < x.regs modulus)
    (hleft : ∀ i < x.regs size * x.regs size, x.mem (x.regs srcLeft + i) = L i)
    (hright : ∀ i < x.regs size * x.regs size, x.mem (x.regs srcRight + i) = R i)
    (hsL : x.regs srcLeft + x.regs size * x.regs size ≤ x.regs base)
    (hsR : x.regs srcRight + x.regs size * x.regs size ≤ x.regs base)
    (hfit : Fits w (x.regs base + 6 + 2 * (x.regs size * x.regs dimension) +
      x.regs srcLeft + x.regs srcRight + 2 * (x.regs size * x.regs size) +
        2 * x.regs modulus + 7)) :
    ∃ y, ExecWithin w program x y (40 * (x.regs size * x.regs dimension) + 38) ∧
      (Block.mk (x.regs base) 6).Realizes y.mem (recordWords x) ∧
      (Block.mk (leftArgs x).dst (x.regs size * x.regs dimension)).Realizes y.mem
        (fun i => WriteMatrices.entry false (leftArgs x) L i) ∧
      (Block.mk (rightArgs x).dst (x.regs size * x.regs dimension)).Realizes y.mem
        (fun i => WriteMatrices.entry true (rightArgs x) R i) ∧
      (∀ a, ¬(x.regs base ≤ a ∧
        a < x.regs base + 6 + 2 * (x.regs size * x.regs dimension)) → y.mem a = x.mem a) := by
  let A := leftArgs x
  let B := rightArgs x
  wram_exec [program, setup, writeHeader, deliverLeft, matrix]
  wram_call (WriteMatrices.exec false A L _ ..) canonical
    [A, leftArgs, hrho, hpiece, hL, hsL]
    with v ⟨hvEntry, -, hvleft, hvframe⟩
  · wram_simp [Data.write_mem] at hvframe
    have hfitB : Fits w (A.dst + x.regs size * x.regs dimension) :=
      hfit.of_le (by dsimp [A, leftArgs]; omega)
    wram_exec [deliverRight, matrix, hvEntry.dst]
    wram_call (WriteMatrices.exec true B R _ ..) canonical
      [B, A, rightArgs, leftArgs, Block.Owns, hvEntry.size, hvEntry.dimension, hvEntry.modulus,
        hvEntry.first, hvEntry.length, hvEntry.rho, hrho, hpiece, hR, hsR]
      with z ⟨-, -, hzright, hzframe⟩
    · wram_simp at hzframe
      refine ⟨by wram_simp [A, B, rightArgs, leftArgs]; omega, ?_, ?_, hzright, ?_⟩
      · intro i
        wram_simp [Block.read]
        have hi : i.val < 6 := i.isLt
        rw [hzframe _ (by dsimp [Block.Owns, B, rightArgs, leftArgs]; omega),
            hvframe _ (by dsimp [Block.Owns, A, leftArgs]; omega)]
        fin_cases i <;>
          (simp only [recordWords, leftArgs, rightArgs]; update_simp)
      · intro i
        wram_simp [Block.read]
        have hi := i.isLt
        rw [hzframe _ (by dsimp [Block.Owns, B, rightArgs, leftArgs, A] at hi ⊢; omega)]
        exact hvleft i
      · intro j hj
        wram_simp
        rw [hzframe _ (by dsimp [Block.Owns, B, rightArgs, leftArgs]; omega),
            hvframe _ (by dsimp [Block.Owns, A, leftArgs]; omega)]
        update_simp
    · intro i hi
      wram_simp [Data.write_mem]
      rw [hvframe _ (by dsimp [Block.Owns, B, A, rightArgs, leftArgs] at hi ⊢; omega)]
      dsimp [B, rightArgs, leftArgs] at hi ⊢; update_simp; exact hright i hi
  · intro i hi
    wram_simp [Data.write_mem]
    dsimp [A, leftArgs] at hi ⊢; update_simp; exact hleft i hi

end Cslib.Algorithms.WordRAM.ExactTriangle.InstancePair

end
