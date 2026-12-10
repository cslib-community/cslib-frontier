/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.Instances
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.InputSpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationSpec
import CslibFrontier.Tactic.StrideOmega

/-!
# Pure record data, query spans, and source-span readback

Record ordinals, query spans, raw zero/one matrix values, first-record existence, and pure
source-span readback (`PreparedRecord`, `prepared_record`, `producer_readback`) are shared by
both per-record product backends without importing or executing either product backend.

## Main definitions

* `RecordProduct.producerBank`: embedding of the 64-register producer bank into 320 registers.
* `RecordProduct.matrixArgs`, `RecordProduct.leftMatrix`, `RecordProduct.rightMatrix`: value-only
  views of the raw left and right zero/one adjacency matrices written by the producer.
* `RecordProduct.recordOrdinal`, `RecordProduct.recordQueryCount`, `RecordProduct.recordQueries`:
  computed ordinal, descriptor query count, and query-array pointer for an `InstanceIndex`.
* `RecordProduct.produce`, `RecordProduct.preparationTime`: renamed producer code and time budget.
* `RecordProduct.PreparedRecord`: descriptor, raw matrix blocks, and protected query coordinates.

## Main results

* `RecordProduct.queryCap_mul_two_pow_le`: power-of-four occurrence sparsity bound.
* `RecordProduct.output_query_coordinates`: producer scanner stores identify each chunk occurrence.
* `RecordProduct.matrices_zero_one`: raw readback matrices are zero/one valued.
* `RecordProduct.recordQueryCount_pos`: occupied instances have nonempty query slices.
* `RecordProduct.first_index`: ordinal zero names an existing finite instance.
* `RecordProduct.query_end_le_output`: shared query array precedes the output slot.
* `RecordProduct.decodedQueries_chunkOf`: decoded query block matches `chunkOf` without duplicates.
* `RecordProduct.prepared_record`, `RecordProduct.raw_left_block`, `RecordProduct.raw_right_block`,
  `RecordProduct.producer_readback`: pure source-span readback from `Instances.Output`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle Cslib.Matrix
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- The existing computed chunk capacity supplies the stronger occurrence bound at `4^m`. -/
theorem queryCap_mul_two_pow_le (n m : ℕ) : queryCap n (D m) * 2 ^ m ≤ n ^ 2 := by
  have hmul := (Nat.mul_le_mul_right (D m) (Nat.sqrt_le ((n ^ 2) ^ 2 / D m))).trans
    (Nat.div_mul_le_self ((n ^ 2) ^ 2) (D m))
  have hD : D m = (2 ^ m) ^ 2 := by
    change (2 ^ 2) ^ m = (2 ^ m) ^ 2
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  refine (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp ?_
  change (Nat.sqrt ((n ^ 2) ^ 2 / D m) * 2 ^ m) ^ 2 ≤ _
  rw [mul_pow, ← hD]
  simpa only [pow_two] using hmul

/-- The producer's actual scanner stores identify every local chunk occurrence with its
unique existing finite pair. Thus neither coordinate range nor the query count is supplied
as an independent adapter certificate. -/
theorem output_query_coordinates {n D g p : ℕ} (values : ℕ → ℤ)
    (wAB : Fin n → Fin n → ℤ) (hp : p ≠ 0)
    (hAB : ∀ a b, values (pairIndex (a, b)) = wAB a b)
    (hD : 1 ≤ D) (hDn : D ≤ n)
    {initial y : Data 64} (h : Instances.Output n D g p values initial y)
    (rho : Fin p) (k : ℕ)
    (hk : k < numChunks (residueClass wAB p rho) (queryCap n D)) :
    let q := 5 + 6 * (n * n) + p + 2 * rho.val * (n * n) + 2 * (k * queryCap n D)
    let Q := min (queryCap n D) ((residueClass wAB p rho).card - k * queryCap n D)
    (∀ i < Q, y.mem (q + 2 * i) < n ∧ y.mem (q + 2 * i + 1) < n) ∧
      (∀ i < Q, ∃! pair : Fin n × Fin n,
        pair ∈ chunkOf wAB D p rho k ∧
        rankIn (residueClass wAB p rho) pair = k * queryCap n D + i ∧
        y.mem (q + 2 * i) = pair.1.val ∧ y.mem (q + 2 * i + 1) = pair.2.val) := by
  let R := fun q => (values q % (p : ℤ)).toNat
  have hR (pair : Fin n × Fin n) : R (pairIndex pair) = (resFin hp (wAB pair.1 pair.2)).val :=
    congrArg (fun z : ℤ => (z % p).toNat) (hAB pair.1 pair.2)
  have hread (q : ℕ) (hq : q < n * n) (hrho : R q = rho.val) :
      y.mem (5 + 6 * (n * n) + p + 2 * rho.val * (n * n) +
        2 * Nat.count (fun j => R j = rho.val) q) = q / n ∧
      y.mem (5 + 6 * (n * n) + p + 2 * rho.val * (n * n) +
        2 * Nat.count (fun j => R j = rho.val) q + 1) = q % n := by
    simpa only [R, Nat.mul_right_comm 2 (n * n) rho.val] using
      h.2.2.2.2.2.2.2.2.1 rho.val rho.isLt q hq hrho
  have hpair (i : ℕ) (hi : i < min (queryCap n D)
      ((residueClass wAB p rho).card - k * queryCap n D)) :=
    QuerySpec.chunk_readback wAB hp R hR D rho y.mem
      (5 + 6 * (n * n) + p + 2 * rho.val * (n * n)) hread (one_le_queryCap hD hDn) k hk i hi
  have haddr (i : ℕ) :
      5 + 6 * (n * n) + p + 2 * rho.val * (n * n) + 2 * (k * queryCap n D + i) =
        5 + 6 * (n * n) + p + 2 * rho.val * (n * n) + 2 * (k * queryCap n D) + 2 * i := by
    omega
  refine ⟨fun i hi => ?_, fun i hi => by simpa only [haddr i] using hpair i hi⟩
  obtain ⟨pair, hpair, -⟩ := hpair i hi
  rw [haddr i] at hpair
  exact ⟨hpair.2.2.1 ▸ pair.1.isLt, hpair.2.2.2 ▸ pair.2.isLt⟩

/-- The unchanged complete producer occupies the original low register bank. -/
@[expose] def producerBank (i : Fin 64) : Fin 320 := i.castLE (by decide)

/-- Existing native writer arguments, with pointer fields omitted from the value-only view. -/
@[expose] def matrixArgs (n D g p rho piece : ℕ) : WriteMatrices.Args :=
  ⟨0, 0, n, D, p, piece * pieceSize D g,
    min (pieceSize D g) (n - piece * pieceSize D g), rho⟩

/-- Exact raw left adjacency matrix written by the actual producer. -/
@[expose] def leftMatrix (m n g p : ℕ) (values : ℕ → ℤ) (idx : InstanceIndex p) :
    Matrix (Fin n) (Fin (D m)) ℤ := fun a k =>
  (WriteMatrices.entry false (matrixArgs n (D m) g p idx.residue.val idx.piece)
    (fun q => (values (2 * (n * n) + q) % (p : ℤ)).toNat) (a.val * D m + k.val) : ℤ)

/-- Exact raw right adjacency matrix, in its actual `D×n` storage order. -/
@[expose] def rightMatrix (m n g p : ℕ) (values : ℕ → ℤ) (idx : InstanceIndex p) :
    Matrix (Fin (D m)) (Fin n) ℤ := fun k a =>
  (WriteMatrices.entry true (matrixArgs n (D m) g p idx.residue.val idx.piece)
    (fun q => (values (n * n + q) % (p : ℤ)).toNat) (k.val * n + a.val) : ℤ)

/-- The readback matrices satisfy the raw callee's original-entry hypotheses. -/
theorem matrices_zero_one (m n g p : ℕ) (values : ℕ → ℤ) (idx : InstanceIndex p) :
    (∀ a k, 0 ≤ leftMatrix m n g p values idx a k ∧
      leftMatrix m n g p values idx a k ≤ 1) ∧
    (∀ k a, 0 ≤ rightMatrix m n g p values idx k a ∧
      rightMatrix m n g p values idx k a ≤ 1) := by
  exact ⟨fun _ _ => ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (WriteMatrices.entry_le_one false ..)⟩,
    fun _ _ => ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (WriteMatrices.entry_le_one true ..)⟩⟩

/-- The actual computed ordinal of an existing finite class/chunk/piece. This is a value
specification for the caller's selection register, not a table supplied to the adapter. -/
@[expose] def recordOrdinal (n D g p : ℕ) (values : ℕ → ℤ) (idx : InstanceIndex p) : ℕ :=
  let C := fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) (n * n)
  (ChunkCatalogue.before C (queryCap n D) idx.residue.val + idx.chunk) * numPieces n D g + idx.piece

/-- Actual descriptor occurrence count, rather than an assumed sparse set size. -/
@[expose] def recordQueryCount (n D p : ℕ) (values : ℕ → ℤ) (idx : InstanceIndex p) : ℕ :=
  min (queryCap n D)
    (Nat.count (fun q => (values q % (p : ℤ)).toNat = idx.residue.val) (n * n) -
      idx.chunk * queryCap n D)

/-- Every occupied finite instance has a nonempty actual descriptor query slice. -/
theorem recordQueryCount_pos {n D g p : ℕ} (values : ℕ → ℤ) (hp : p ≠ 0)
    (hD : 1 ≤ D) (hDn : D ≤ n) (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) D g p) :
    0 < recordQueryCount n D p values idx := by
  let wAB := fun a b : Fin n => values (pairIndex (a, b))
  let R := fun q => (values q % (p : ℤ)).toNat
  have hk := ((mem_instanceIndices wAB idx).mp hidx).1
  have hcard := QuerySpec.card_residueClass wAB hp R (by intro q; rfl) idx.residue
  have hcap : 0 < queryCap n D := one_le_queryCap hD hDn
  have hkcard : idx.chunk * queryCap n D < (residueClass wAB p idx.residue).card := by
    by_contra h
    have hc := (Nat.ceilDiv_le_iff hcap).mpr
      (by omega : (residueClass wAB p idx.residue).card ≤ idx.chunk * queryCap n D)
    change idx.chunk < (residueClass wAB p idx.residue).card ⌈/⌉ queryCap n D at hk
    omega
  rw [hcard] at hkcard
  simp only [recordQueryCount, lt_min_iff, hcap, true_and, tsub_pos_iff_lt]
  exact hkcard

/-- Actual query pointer into the protected producer catalogue. -/
@[expose] def recordQueries (n D p : ℕ) (idx : InstanceIndex p) : ℕ :=
  5 + 6 * (n * n) + p + 2 * idx.residue.val * (n * n) + 2 * (idx.chunk * queryCap n D)

/-- The complete real producer, using its original low bank. -/
@[expose] def produce : Code .standard 320 := Instances.program.rename producerBank

/-- The unchanged producer's original-header budget, including its standalone halt. -/
@[expose] def preparationTime (n D g p : ℕ) (values : List ℤ) : ℕ :=
  let C := fun rho => Nat.count (fun q => (values.getD q 0 % (p : ℤ)).toNat = rho) (n * n)
  Instances.timeBound n D p (ChunkCatalogue.before C (queryCap n D) p) (numPieces n D g)

/-- Under the real producer geometry, ordinal zero always names an existing finite instance. -/
theorem first_index {n D g p : ℕ} (values : ℕ → ℤ)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (hp : p ≠ 0) :
    ∃ idx : InstanceIndex p,
      idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) D g p ∧
      recordOrdinal n D g p values idx = 0 := by
  let wAB := fun a b : Fin n => values (pairIndex (a, b))
  let R := fun q => (values q % (p : ℤ)).toNat
  let C := fun rho => Nat.count (fun q => R q = rho) (n * n)
  let a : Fin n := ⟨0, by omega⟩
  let rho := resFin hp (wAB a a)
  have hcard : 0 < (residueClass wAB p rho).card :=
    Finset.card_pos.mpr ⟨(a, a), (mem_residueClass wAB hp rho (a, a)).mpr rfl⟩
  have hchunks : 0 < numChunks (residueClass wAB p rho) (queryCap n D) :=
    pos_of_mul_pos_left
      (hcard.trans_le (Nat.le_ceilDiv_mul (one_le_queryCap (by omega) hDn))) (Nat.zero_le _)
  have hpieces : 0 < numPieces n D g :=
    pos_of_mul_pos_left
      ((show 0 < n by omega).trans_le (Nat.le_ceilDiv_mul (pieceSize_pos hD hg))) (Nat.zero_le _)
  have hcount : 0 < ChunkCatalogue.before C (queryCap n D) p * numPieces n D g := by
    rw [QuerySpec.before_mul_numPieces wAB hp R fun _ => rfl]
    exact Finset.card_pos.mpr ⟨⟨rho, 0, 0⟩, (mem_instanceIndices wAB _).mpr ⟨hchunks, hpieces⟩⟩
  obtain ⟨idx, ⟨hidx, hzero⟩, -⟩ :=
    PreparationSpec.index_unique values wAB hp (fun _ _ => rfl) hD hDn hg 0 hcount
  exact ⟨idx, hidx, hzero.symm⟩

/-- The shared query array is protected below the output slot, not merely below the end of
an all-record allocation. Duplicate occurrences keep their full two-word footprint. -/
theorem query_end_le_output {n D g p : ℕ} (values : ℕ → ℤ)
    (hp : p ≠ 0) (hD : 1 ≤ D) (hDn : D ≤ n) (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) D g p) :
    let N := n * n
    let C := fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) N
    recordQueries n D p idx + 2 * recordQueryCount n D p values idx ≤
      5 + 6 * N + p + 2 * N * p + 3 * ChunkCatalogue.before C (queryCap n D) p := by
  intro N C
  have hpos := recordQueryCount_pos values hp hD hDn idx hidx
  have hcount : C idx.residue.val ≤ N := Nat.count_le _
  have hQ : idx.chunk * queryCap n D + recordQueryCount n D p values idx ≤ N := by
    dsimp only [recordQueryCount, C, N] at hpos hcount ⊢
    omega
  have hrho := Nat.mul_le_mul_right (2 * N) (Nat.succ_le_of_lt idx.residue.isLt)
  rw [recordQueries]
  dsimp only [N] at hQ hrho ⊢
  nlinarith only [hQ, hrho, Nat.zero_le (3 * ChunkCatalogue.before C (queryCap n D) p)]

/-- The actual decoded list consists of all pairs of the existing chunk, once each, in
increasing class rank. The indexed equation specifies the order as well as set membership. -/
theorem decodedQueries_chunkOf {n D g p : ℕ} (values : ℕ → ℤ)
    (wAB : Fin n → Fin n → ℤ) (hn : 0 < n) (hp : p ≠ 0)
    (hAB : ∀ a b, values (pairIndex (a, b)) = wAB a b)
    (hD : 1 ≤ D) (hDn : D ≤ n)
    {initial y : Data 64} (h : Instances.Output n D g p values initial y)
    (rho : Fin p) (k : ℕ)
    (hk : k < numChunks (residueClass wAB p rho) (queryCap n D)) :
    let q := 5 + 6 * (n * n) + p + 2 * rho.val * (n * n) + 2 * (k * queryCap n D)
    let Q := min (queryCap n D) ((residueClass wAB p rho).card - k * queryCap n D)
    let qs := decodedQueries hn y.mem q Q
    (∀ i : Fin qs.length, qs.get i ∈ chunkOf wAB D p rho k ∧
      rankIn (residueClass wAB p rho) (qs.get i) = k * queryCap n D + i.val) ∧
      qs.Nodup ∧ qs.toFinset = chunkOf wAB D p rho k := by
  let S := residueClass wAB p rho
  let cap := queryCap n D
  let q := 5 + 6 * (n * n) + p + 2 * rho.val * (n * n) + 2 * (k * cap)
  let Q := min cap (S.card - k * cap)
  let qs := decodedQueries hn y.mem q Q
  obtain ⟨-, hpair⟩ := output_query_coordinates values wAB hp hAB hD hDn h rho k hk
  have hget (i : Fin qs.length) : qs.get i ∈ chunkOf wAB D p rho k ∧
      rankIn S (qs.get i) = k * cap + i.val := by
    obtain ⟨pair, ⟨hmem, hrank, hvA, hvB⟩, -⟩ :=
      hpair i.val (by simpa only [qs, decodedQueries_length] using i.isLt)
    obtain ⟨h1, h2⟩ := decodedQueries_get_val hn y.mem q Q i
      (hvA ▸ pair.1.isLt) (hvB ▸ pair.2.isLt)
    exact Prod.ext (Fin.ext (h1.trans hvA)) (Fin.ext (h2.trans hvB)) ▸ ⟨hmem, hrank⟩
  refine ⟨hget, List.nodup_iff_injective_get.mpr fun i j hij => Fin.ext (Nat.add_left_cancel
    ((hget i).2.symm.trans ((congrArg (rankIn S) hij).trans (hget j).2))), ?_⟩
  ext pair
  simp only [List.mem_toFinset, List.mem_iff_get]
  refine ⟨fun ⟨i, he⟩ => he ▸ (hget i).1, fun hm => ?_⟩
  obtain ⟨hS, hk_eq⟩ : pair ∈ S ∧ rankIn S pair / cap = k := by
    simpa only [chunkOf, chunk, Finset.mem_filter, S, cap] using hm
  have hrank := rankIn_lt_card hS
  have hcap : 0 < cap := one_le_queryCap hD hDn
  let i : Fin qs.length := ⟨rankIn S pair % cap, by
    rw [decodedQueries_length]
    stride_omega⟩
  exact ⟨i, rankIn_injOn S (Finset.mem_filter.mp (hget i).1).1 hS
    ((hget i).2.trans (by stride_omega))⟩

/-- The raw descriptor and matrix blocks of one prepared record, together with its
protected query coordinates. The coordinates lie before the producer's record region. -/
structure PreparedRecord (n D g p : ℕ) (values : ℕ → ℤ) (y : Data 64)
    (idx : InstanceIndex p) (base : ℕ) : Prop where
  /-- The entire physical record lies below or ends at the heap. -/
  recordEnd : base + 6 + 2 * (n * D) ≤ y.regs Instances.heap
  /-- The entire interleaved query span lies before the record region. -/
  queryEnd : recordQueries n D p idx + 2 * recordQueryCount n D p values idx ≤
    y.regs Instances.output
  /-- The six physical descriptor fields at the selected record address. -/
  descriptor : (Block.mk base 6).Realizes y.mem
    ![idx.residue.val, idx.piece, recordQueries n D p idx, recordQueryCount n D p values idx,
      base + 6, base + 6 + n * D]
  /-- The raw left matrix follows the descriptor. -/
  left : (Block.mk (base + 6) (n * D)).Realizes y.mem (fun j =>
    WriteMatrices.entry false (matrixArgs n D g p idx.residue.val idx.piece)
      (fun q => (values (2 * (n * n) + q) % (p : ℤ)).toNat) j)
  /-- The raw right matrix follows the left matrix. -/
  right : (Block.mk (base + 6 + n * D) (n * D)).Realizes y.mem (fun j =>
    WriteMatrices.entry true (matrixArgs n D g p idx.residue.val idx.piece)
      (fun q => (values (n * n + q) % (p : ℤ)).toNat) j)
  /-- Every word in the query span denotes an original vertex. -/
  queryCoordinates : ∀ j < recordQueryCount n D p values idx,
    y.mem (recordQueries n D p idx + 2 * j) < n ∧
      y.mem (recordQueries n D p idx + 2 * j + 1) < n

/-- A finite instance selects an actual record and intact query span in the producer output. -/
theorem prepared_record {n D g p : ℕ} (values : ℕ → ℤ)
    {initial y : Data 64} (h : Instances.Output n D g p values initial y)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (hp : p ≠ 0)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) D g p) :
    PreparedRecord n D g p values y idx
      (y.regs Instances.output + recordOrdinal n D g p values idx * (6 + 2 * (n * D))) := by
  let wAB := fun a b : Fin n => values (pairIndex (a, b))
  let count := fun rho => Nat.count (fun q => (values q % (p : ℤ)).toNat = rho) (n * n)
  have hchunk := ((mem_instanceIndices wAB idx).mp hidx).1
  have hcard : (residueClass wAB p idx.residue).card = count idx.residue.val :=
    QuerySpec.card_residueClass wAB hp _ (fun _ => rfl) idx.residue
  have hout := h.2.2.2.1
  obtain ⟨descriptor, left, right, hend⟩ := PreparationSpec.instance_readback values wAB hp
    (fun _ _ => rfl) hD hDn hg h idx hidx
  have hcoord := (output_query_coordinates values wAB hp (fun _ _ => rfl)
    (by lia) hDn h idx.residue idx.chunk hchunk).1
  constructor
  · rw [hout]
    exact hend
  · rw [hout]
    exact query_end_le_output values hp (by lia) hDn idx hidx
  · rw [hout]
    simpa only [recordOrdinal, recordQueries, recordQueryCount, hcard, count] using descriptor
  · rw [hout]
    exact left
  · rw [hout]
    exact right
  · simpa only [recordQueries, recordQueryCount, hcard, count] using hcoord

/-- A record's raw left block, as written by the producer, reads as the original left input of the
ordinary queried product. -/
theorem raw_left_block {m n g p s : ℕ} (values : ℕ → ℤ) (idx : InstanceIndex p)
    (mem : ℕ → ℕ) (qs : List (Fin n × Fin n))
    (hleft : (Block.mk s (n * D m)).Realizes mem (fun j =>
      WriteMatrices.entry false (matrixArgs n (D m) g p idx.residue.val idx.piece)
        (fun q => (values (2 * (n * n) + q) % (p : ℤ)).toNat) j)) :
    ∀ a < n * D m, mem (s + a) =
      (State.init (QueriedProduct.input true (19 * m)
        (leftMatrix m n g p values idx) (rightMatrix m n g p values idx) qs) :
          State 160).data.mem (5 + a) := by
  refine raw_left_words mem _ _ qs fun a k => ?_
  have hflat : a.val * D m + k.val < n * D m := by
    rw [Nat.mul_comm a.val]
    exact Nat.mul_add_lt_mul_of_lt_of_lt a.isLt k.isLt
  simpa only [leftMatrix, Int.toNat_natCast, Block.Realizes, Block.read] using hleft ⟨_, hflat⟩

/-- A record's raw right block, in its `D×n` storage order, reads as the original right input of
the ordinary queried product. -/
theorem raw_right_block {m n g p t : ℕ} (hn : 0 < n) (values : ℕ → ℤ) (idx : InstanceIndex p)
    (mem : ℕ → ℕ) (qs : List (Fin n × Fin n))
    (hright : (Block.mk t (n * D m)).Realizes mem (fun j =>
      WriteMatrices.entry true (matrixArgs n (D m) g p idx.residue.val idx.piece)
        (fun q => (values (n * n + q) % (p : ℤ)).toNat) j)) :
    ∀ a < n * D m, mem (t + a) =
      (State.init (QueriedProduct.input true (19 * m)
        (leftMatrix m n g p values idx) (rightMatrix m n g p values idx) qs) :
          State 160).data.mem (5 + n * D m + a) := by
  refine raw_right_words hn mem _ _ qs fun k a => ?_
  have hflat : k.val * n + a.val < n * D m := by
    rw [Nat.mul_comm k.val, Nat.mul_comm n (D m)]
    exact Nat.mul_add_lt_mul_of_lt_of_lt k.isLt a.isLt
  simpa only [rightMatrix, Int.toNat_natCast, Block.Realizes, Block.read] using hright ⟨_, hflat⟩

/-- Derive both raw source matrices, ordered coordinate words, protected spans and occurrence
sparsity from genuine producer output, without invoking either product backend. -/
theorem producer_readback {m n g p : ℕ} (values : ℕ → ℤ)
    (initial : Data 64) (x : Data 320)
    (h : Instances.Output n (D m) g p values initial (x.comap producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p) :
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    let ord := recordOrdinal n (D m) g p values idx
    let base := x.regs 39 + ord * (6 + 2 * (n * D m))
    let q := recordQueries n (D m) p idx
    let qs := decodedQueries hn x.mem q (recordQueryCount n (D m) p values idx)
    x.mem 1 = D m ∧ x.mem 3 = n ∧
      base + 6 ≤ x.regs 42 ∧
      (Block.mk base 6).Realizes x.mem
        ![idx.residue.val, idx.piece, q, qs.length, base + 6, base + 6 + n * D m] ∧
      base + 6 + n * D m ≤ x.regs 42 ∧
      base + 6 + n * D m + n * D m ≤ x.regs 42 ∧
      q + 2 * qs.length ≤ x.regs 42 ∧
      (∀ a < n * D m, x.mem (base + 6 + a) =
        (State.init (QueriedProduct.input true (19 * m)
          (leftMatrix m n g p values idx) (rightMatrix m n g p values idx) qs) :
            State 160).data.mem (5 + a)) ∧
      (∀ a < n * D m, x.mem (base + 6 + n * D m + a) =
        (State.init (QueriedProduct.input true (19 * m)
          (leftMatrix m n g p values idx) (rightMatrix m n g p values idx) qs) :
            State 160).data.mem (5 + n * D m + a)) ∧
      (∀ a < 2 * qs.length, x.mem (q + a) =
        (State.init (QueriedProduct.input true (19 * m)
          (leftMatrix m n g p values idx) (rightMatrix m n g p values idx) qs) :
            State 160).data.mem (5 + 2 * (n * D m) + a)) ∧
      qs.length * 2 ^ m ≤ n ^ 2 := by
  have hDn : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  have hn : 0 < n := lt_of_lt_of_le (by lia) hDn
  let q := recordQueries n (D m) p idx
  let Q := recordQueryCount n (D m) p values idx
  let qs := decodedQueries hn x.mem q Q
  obtain ⟨recordEnd, queryEnd, descriptor, left, right, coordinates⟩ :=
    prepared_record values h hD hDn hg hp idx hidx
  change x.regs 39 + _ * _ + 6 + 2 * (n * D m) ≤ x.regs 42 at recordEnd
  have hframe := h.2.2.2.2.2.2.2.2.2.2.2
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ qs.length * 2 ^ m ≤ n ^ 2
  rw [decodedQueries_length]
  exact ⟨(hframe 1 (Or.inl (by lia))).trans hheaderD,
    (hframe 3 (Or.inl (by lia))).trans hheaderN,
    le_trans (Nat.le_add_right _ _) recordEnd, descriptor,
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _) recordEnd,
    by simpa only [two_mul, Nat.add_assoc] using recordEnd,
    queryEnd.trans h.output_le_heap,
    raw_left_block values idx x.mem qs left,
    raw_right_block hn values idx x.mem qs right,
    decodedQueries_words hn x.mem _ _ coordinates,
    (Nat.mul_le_mul_right (2 ^ m) (min_le_left _ _)).trans (queryCap_mul_two_pow_le n m)⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct
