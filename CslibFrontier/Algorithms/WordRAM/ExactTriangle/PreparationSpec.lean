/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.Instances
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# Exact finite meaning and locality of prepared native instances

Every catalogue, query, record and matrix word described by `Instances.Output` lies below its
heap boundary. A consumer may change the workspace above that boundary while preserving all
those words and the producer registers, then reframe the readback contract against the current
state (`Instances.Output.reframe`, `Instances.Output.transfer`) without re-running the producer.

The native catalogue enumerates the existing residue classes, chunks and pieces. The
`PreparationSpec` results identify its actual output count and per-instance records with that
finite construction; matrix meaning and padding reuse `MatrixSpec.left_lopInstance`,
`MatrixSpec.right_lopInstance` and `WriteMatrices.entry` from `InstancePair`.

## Main results

* `Instances.Output.reframe`, `Instances.Output.transfer`: transport prepared readback across
  workspace changes above the producer heap.
* `Instances.Output.output_le_heap`, `Instances.Output.inputEnd_le_heap`,
  `Instances.Output.heap_le_budget`: region ordering and budget bounds for the prepared heap.
* `PreparationSpec.count_eq_card`: the actual output counter is the finite instance cardinality.
* `PreparationSpec.index_unique`: unique existing finite coordinates for each output record.
* `PreparationSpec.instance_readback`: descriptor and matrices for each finite index,
  with the record bounded by the heap.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.Instances

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle

/-- Transport the actual prepared readback through changes above the heap. The new frame is
relative to the current state, not to the original producer input. No execution is asserted. -/
theorem Output.reframe {n D g p : ℕ} (values : ℕ → ℤ) {initial y z : Data 64}
    (h : Output n D g p values initial y) (hregs : z.regs = y.regs)
    (hmem : Set.EqOn z.mem y.mem (Set.Iio (y.regs heap))) :
    Output n D g p values z z := by
  let N := n * n
  let R := fun q => (values q % (p : ℤ)).toNat
  let C := fun rho => Nat.count (fun q => R q = rho) N
  let K := ChunkCatalogue.before C (queryCap n D) p
  let H := numPieces n D g
  let desc := 5 + 6 * N + p + 2 * N * p
  let out := desc + 3 * K
  let stop := out + (K * H) * (6 + 2 * (n * D))
  have hh : y.regs heap = stop := h.2.2.2.2.2.1
  have mem_eq (a : ℕ) (ha : a < stop) : z.mem a = y.mem a :=
    hmem (by simpa only [Set.mem_Iio, hh] using ha)
  have desc_lt {i : ℕ} (hi : i < K) : desc + 3 * i + 2 < stop := by omega
  have query_lt {rho q : ℕ} (hrho : rho < p) (hq : q < N) :
      5 + 6 * N + p + 2 * N * rho + 2 * Nat.count (fun k => R k = rho) q + 1 < stop := by
    have := Nat.count_le (fun k => R k = rho) (n := q)
    dsimp only [stop, out, desc]
    stride_omega
  dsimp only [stop, out, desc, K, H, C, R, N] at mem_eq desc_lt query_lt
  struct_frame h
  · rw [mem_eq _ (by have := query_lt ‹_› ‹_›; omega)]; exact ‹_›
  · rw [mem_eq _ (query_lt ‹_› ‹_›)]; exact ‹_›
  · rw [mem_eq _ (by have := desc_lt (ChunkCatalogue.before_add_lt _ _ ‹_› ‹_›); omega)]; exact ‹_›
  · rw [mem_eq _ (by have := desc_lt (ChunkCatalogue.before_add_lt _ _ ‹_› ‹_›); omega)]; exact ‹_›
  · rw [mem_eq _ (desc_lt (ChunkCatalogue.before_add_lt _ _ ‹_› ‹_›))]; exact ‹_›
  all_goals
    have hlt : _ < _ * numPieces n D g := ‹_›
    have hd := desc_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hlt))
    dsimp only [Block.Realizes]
    intro j
    have hj := j.isLt
    change z.mem _ = _
    dsimp only
    rw [mem_eq _ (by stride_omega)]
    rw [mem_eq (5 + 6 * (n * n) + p + 2 * (n * n) * p +
      3 * (_ / numPieces n D g)) (by omega)]
    try rw [mem_eq (5 + 6 * (n * n) + p + 2 * (n * n) * p +
      3 * (_ / numPieces n D g) + 1) (by omega)]
    try rw [mem_eq (5 + 6 * (n * n) + p + 2 * (n * n) * p +
      3 * (_ / numPieces n D g) + 2) hd]
    exact ‹Block.Realizes _ _ _› j

/-- Transport prepared readback to a protected-prefix-equivalent state with its own explicit
external frame. The prefix premise covers only genuine prepared words; the external frame
is relative to the chosen initial state, and no new execution is asserted. -/
theorem Output.transfer {n D g p : ℕ} (values : ℕ → ℤ) {initial y initial' z : Data 64}
    (h : Output n D g p values initial y) (hregs : z.regs = y.regs)
    (hmem : Set.EqOn z.mem y.mem (Set.Iio (y.regs heap)))
    (hframe : ∀ q, q < 5 + 3 * (n * n) ∨ z.regs heap ≤ q → z.mem q = initial'.mem q) :
    Output n D g p values initial' z := by
  obtain ⟨hn, hD, hp, ho, hc, hh, hr, hcounts, hqueries, hdesc, hblocks, -⟩ :=
    h.reframe values hregs hmem
  exact ⟨hn, hD, hp, ho, hc, hh, hr, hcounts, hqueries, hdesc, hblocks,
    by simpa only [hh] using hframe⟩

/-- The record region starts at or before the producer's final heap pointer. -/
theorem Output.output_le_heap {n D g p : ℕ} {values : ℕ → ℤ} {initial y : Data 64}
    (h : Output n D g p values initial y) : y.regs output ≤ y.regs heap := by
  rw [h.2.2.2.1, h.2.2.2.2.2.1]
  exact Nat.le_add_right _ _

/-- Original headers and signed matrices precede every prepared record and its workspace. -/
theorem Output.inputEnd_le_heap {n D g p : ℕ} {values : ℕ → ℤ} {initial y : Data 64}
    (h : Output n D g p values initial y) : 5 + 3 * (n * n) ≤ y.regs heap := by
  obtain ⟨-, -, -, -, -, hh, -⟩ := h
  dsimp only at hh
  omega

/-- The computed heap fits the original preparation budget, independently of old registers
or dirty memory outside the original arrays. -/
theorem Output.heap_le_budget {n D g p : ℕ} (values : ℕ → ℤ) {initial y : Data 64}
    (h : Output n D g p values initial y) (hD : 1 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) :
    y.regs heap ≤ budget n D g p := by
  let C := fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) (n * n)
  let K := ChunkCatalogue.before C (queryCap n D) p
  let H := numPieces n D g
  have hK : K ≤ p * (n * n) := ChunkCatalogue.before_le
    (one_le_queryCap hD hDn) (fun _ _ => Nat.count_le _) le_rfl
  have hB : 0 < pieceSize D g := by
    have hs : 0 < sOf D := Nat.sqrt_pos.mpr hD
    have hc : sOf D ≤ pieceSize D g * g := Nat.le_ceilDiv_mul (a := sOf D) (by omega)
    exact Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.zero_mul] at hc; omega
  have hH : H ≤ n := (Nat.ceilDiv_le_iff hB).mpr (Nat.le_mul_of_pos_right n hB)
  have hKH := Nat.mul_le_mul hK hH
  obtain ⟨-, -, -, -, -, hh, -⟩ := h
  change y.regs heap = 5 + 6 * (n * n) + p + 2 * (n * n) * p + 3 * K +
    (K * H) * (6 + 2 * (n * D)) at hh
  dsimp only [budget]
  stride_omega

end Cslib.Algorithms.WordRAM.ExactTriangle.Instances

namespace Cslib.Algorithms.WordRAM.ExactTriangle.PreparationSpec

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle Cslib.Matrix

/-- The counter of an actual native output is exactly the existing finite instance count.
The weight-array correspondence concerns only the original A–B input, not supplied classes. -/
theorem count_eq_card {n D g p : ℕ} (values : ℕ → ℤ) (wAB : Fin n → Fin n → ℤ)
    (hp : p ≠ 0) (hAB : ∀ a b, values (Cslib.Matrix.pairIndex (a, b)) = wAB a b)
    {initial y : Data 64} (h : Instances.Output n D g p values initial y) :
    y.regs Instances.produced = (instanceIndices wAB D g p).card := by
  obtain ⟨-, -, -, -, hc, -, -, -, -, -, -, -⟩ := h
  exact hc.trans (QuerySpec.before_mul_numPieces wAB hp
    (fun q => (values q % (p : ℤ)).toNat) (by intro q; rw [hAB]; rfl) D g)

private theorem pieces_pos {n D g : ℕ} (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) :
    0 < numPieces n D g := by
  have hcover : n ≤ numPieces n D g * pieceSize D g := Nat.le_ceilDiv_mul (pieceSize_pos hD hg)
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, Nat.zero_mul] at hcover
  omega

/-- Every occupied native instance slot has exactly one existing finite class/chunk/piece
index. This uses the standard dependent finite-sum enumeration and ordinary division/remainder;
there is no second definition of a residue class or finite instance. -/
theorem index_unique {n D g p : ℕ} (values : ℕ → ℤ) (wAB : Fin n → Fin n → ℤ)
    (hp : p ≠ 0) (hAB : ∀ a b, values (Cslib.Matrix.pairIndex (a, b)) = wAB a b)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (i : ℕ) :
    let C := fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) (n * n)
    let H := numPieces n D g
    i < ChunkCatalogue.before C (queryCap n D) p * H →
      ∃! idx : InstanceIndex p, idx ∈ instanceIndices wAB D g p ∧
        i = (ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk) * H +
          idx.piece := by
  let C := fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) (n * n)
  let H := numPieces n D g
  have hH : 0 < H := pieces_pos hD hDn hg
  have hCount (rho : Fin p) : (residueClass wAB p rho).card = C rho.val :=
    QuerySpec.card_residueClass wAB hp (fun q => (values q % (p : ℤ)).toNat)
      (by intro q; rw [hAB]; rfl) rho
  dsimp only
  intro hi
  change i < ChunkCatalogue.before C (queryCap n D) p * H at hi
  obtain ⟨rc, hrc, huniq⟩ := ChunkCatalogue.before_index C (queryCap n D) p (i / H)
    ((Nat.div_lt_iff_lt_mul hH).mpr hi)
  let out : InstanceIndex p := ⟨rc.1, rc.2.val, i % H⟩
  have hout : out ∈ instanceIndices wAB D g p := by
    refine (mem_instanceIndices wAB out).2 ⟨?_, Nat.mod_lt _ hH⟩
    change rc.2.val < numChunks (residueClass wAB p rc.1) (queryCap n D)
    rw [numChunks, hCount]; exact rc.2.isLt
  refine ⟨out, ⟨hout, ?_⟩, ?_⟩
  · change i = (ChunkCatalogue.before C (queryCap n D) rc.1.val + rc.2.val) * H + i % H
    rw [← hrc]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod i H).symm
  · intro other hother
    obtain ⟨hk, hj⟩ := (mem_instanceIndices wAB other).mp hother.1
    have hchunk : other.chunk < C other.residue.val ⌈/⌉ queryCap n D := by
      simpa only [numChunks, hCount] using hk
    let rc' : (rho : Fin p) × Fin (C rho.val ⌈/⌉ queryCap n D) :=
      ⟨other.residue, ⟨other.chunk, hchunk⟩⟩
    have heq : i = (ChunkCatalogue.before C (queryCap n D) other.residue.val + other.chunk) * H +
        other.piece := hother.2
    have hdiv : i / H = ChunkCatalogue.before C (queryCap n D) other.residue.val + other.chunk := by
      rw [heq]; exact Nat.mul_add_div_of_lt _ hj
    have hmod : i % H = other.piece := by rw [heq, Nat.mul_add_mod_of_lt hj]
    have he : rc' = rc := huniq rc' hdiv
    exact InstanceIndex.ext (congrArg Sigma.fst he) (congrArg (fun q => q.2.val) he) hmod.symm

/-- Each existing finite instance is stored at its computed native ordinal. Its six-word
record contains the exact residue, piece, existing query-chunk pointer/cardinality and both
matrix pointers. The matrix readback reuses the same entry formulas as `MatrixSpec` (in
`InstancePair`), including their modular adjacency and zero-padding results. The whole record
ends within the producer's heap. -/
theorem instance_readback {n D g p : ℕ} (values : ℕ → ℤ) (wAB : Fin n → Fin n → ℤ)
    (hp : p ≠ 0) (hAB : ∀ a b, values (Cslib.Matrix.pairIndex (a, b)) = wAB a b)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g)
    {initial y : Data 64} (h : Instances.Output n D g p values initial y)
    (idx : InstanceIndex p) (hidx : idx ∈ instanceIndices wAB D g p) :
    let N := n * n
    let R := fun q => (values q % (p : ℤ)).toNat
    let C := fun rho => Nat.count (fun q => R q = rho) N
    let H := numPieces n D g
    let B := pieceSize D g
    let K := ChunkCatalogue.before C (queryCap n D) p
    let ord := ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk
    let base := 5 + 6 * N + p + 2 * N * p + 3 * K + (ord * H + idx.piece) * (6 + 2 * (n * D))
    let A : WriteMatrices.Args :=
      ⟨5 + 5 * N, base + 6, n, D, p, idx.piece * B, min B (n - idx.piece * B), idx.residue.val⟩
    let A' := { A with src := 5 + 4 * N, dst := base + 6 + n * D }
    (Block.mk base 6).Realizes y.mem
      ![idx.residue.val, idx.piece, 5 + 6 * N + p + 2 * idx.residue.val * N +
        2 * (idx.chunk * queryCap n D),
        min (queryCap n D) ((residueClass wAB p idx.residue).card - idx.chunk * queryCap n D),
        base + 6, base + 6 + n * D] ∧
      (Block.mk A.dst (n * D)).Realizes y.mem
        (fun j => WriteMatrices.entry false A (fun q => R (2 * N + q)) j) ∧
      (Block.mk A'.dst (n * D)).Realizes y.mem
        (fun j => WriteMatrices.entry true A' (fun q => R (N + q)) j) ∧
      base + 6 + 2 * (n * D) ≤ y.regs Instances.heap := by
  let N := n * n
  let R := fun q => (values q % (p : ℤ)).toNat
  let C := fun rho => Nat.count (fun q => R q = rho) N
  let H := numPieces n D g
  let K := ChunkCatalogue.before C (queryCap n D) p
  let ord := ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk
  let i := ord * H + idx.piece
  let desc := 5 + 6 * N + p + 2 * N * p
  have hH : 0 < H := pieces_pos hD hDn hg
  obtain ⟨hk, hj⟩ := (mem_instanceIndices wAB idx).mp hidx
  have hCount : (residueClass wAB p idx.residue).card = C idx.residue.val :=
    QuerySpec.card_residueClass wAB hp R
      (by intro q; dsimp only [R]; rw [hAB]; rfl) idx.residue
  have hchunk : idx.chunk < C idx.residue.val ⌈/⌉ queryCap n D := by
    simpa only [numChunks, hCount] using hk
  have hord : ord < K := ChunkCatalogue.before_add_lt C (queryCap n D) idx.residue.isLt hchunk
  have hi : i < K * H := by dsimp only [i]; stride_omega
  have hdiv : i / H = ord := by dsimp only [i]; exact Nat.mul_add_div_of_lt ord hj
  have hmod : i % H = idx.piece := by dsimp only [i]; exact Nat.mul_add_mod_of_lt hj
  obtain ⟨-, -, -, -, -, hheap, -, -, -, hdesc, hblocks, -⟩ := h
  have hd := hdesc idx.residue.val idx.residue.isLt idx.chunk hchunk
  have hresidue : y.mem (desc + 3 * ord) = idx.residue.val := hd.1
  have hquery : y.mem (desc + 3 * ord + 1) =
      5 + 6 * N + p + 2 * idx.residue.val * N + 2 * (idx.chunk * queryCap n D) := hd.2.1
  have hcount : y.mem (desc + 3 * ord + 2) =
      min (queryCap n D) ((residueClass wAB p idx.residue).card - idx.chunk * queryCap n D) := by
    rw [hCount]; exact hd.2.2
  obtain ⟨hr, hL, hR⟩ := hblocks i hi
  dsimp only at hr hL hR
  rw [hdiv, hmod, hresidue, hquery, hcount] at hr
  rw [hdiv, hmod, hresidue] at hL hR
  refine ⟨hr, hL, hR, ?_⟩
  rw [hheap]
  change desc + 3 * K + i * (6 + 2 * (n * D)) + 6 + 2 * (n * D) ≤
    desc + 3 * K + K * H * (6 + 2 * (n * D))
  stride_omega

end Cslib.Algorithms.WordRAM.ExactTriangle.PreparationSpec

end
