/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Splitting
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.Chunks
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native residue-class queries and finite ExactTriangle chunks

`QueryScan.program` scans a square residue matrix and writes the row and column of each entry
equal to the runtime query residue in row-major order, with prefix ranks given by `Nat.count`.
`Classes.program` calls `QueryScan.program` for each residue, storing the computed class count and
its coordinate pairs in a disjoint block of capacity `2n²`. No class-membership or query-list
table is supplied as input.

The finite splitting construction uses `Matrix.rankIn` on pairs. The `QuerySpec` results identify
the native counts and prefix ranks with the existing row-major residue classes and chunks; they
introduce no alternative notion of a residue class or chunk.

This directly adapts the query-class construction in the pinned
[Theorem 17 class builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Classes.lean).

## Main definitions

* `QueryScan.program`: the fixed twelve-register query scan.
* `Classes.program`: fixed twenty-register class enumeration.

## Main results

* `QueryScan.exec`: actual scan execution, exact ranks and the output-prefix frame.
* `Classes.exec`: actual execution, class counts, coordinate readback and a memory frame.
* `QuerySpec.card_residueClass`: the native count is the finite class cardinality.
* `QuerySpec.rank_residueClass`: native prefix rank is the existing finite rank.
* `QuerySpec.mem_chunkOf`: consecutive native query slices are the existing chunks.
* `QuerySpec.query_readback`: every occupied native query slot names exactly one class member.
* `QuerySpec.chunk_readback`: each local chunk slot names its unique existing finite member.
* `QuerySpec.before_eq_totalChunks`: the native catalogue count is the existing finite count.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.QueryScan

open Cslib.WordRAM

/-- Square residue input pointer. -/
abbrev src : Fin 12 := 0
/-- Output pointer for consecutive row/column pairs. -/
abbrev dst : Fin 12 := 1
/-- Matrix side. -/
abbrev size : Fin 12 := 2
/-- Selected residue. -/
abbrev residue : Fin 12 := 3
/-- Flat input cursor. -/
abbrev idx : Fin 12 := 4
/-- Input area. -/
abbrev area : Fin 12 := 5
/-- Number of emitted pairs. -/
abbrev count : Fin 12 := 6
/-- Address temporary. -/
abbrev addr : Fin 12 := 7
/-- Loaded residue. -/
abbrev key : Fin 12 := 8
/-- Constant one. -/
abbrev one : Fin 12 := 9
/-- Output row. -/
abbrev row : Fin 12 := 10
/-- Output column. -/
abbrev col : Fin 12 := 11

/-- Every successful match computes both coordinates and stores their two words. -/
def body : Code .standard 12 := ram[
  addr ← src + idx; key ← *addr;
  if key = residue then [
    row ← idx / size; col ← idx % size; addr ← count + count; addr ← addr + dst;
    *addr ← row; addr ← addr + one; *addr ← col; count ← count + one
  ] else [ count ← count ];
  idx ← idx + one ]

/-- Constants, counters and matrix area are initialized by actual instructions. -/
def program : Code .standard 12 :=
  .seq (ram[ one ← #1; idx ← #0; count ← #0; area ← size * size ])
    (.loop (.lt idx area) body)

/-- The query scanner has a fixed instruction graph and no physical-width reads. -/
theorem program_fixed : program.size ≤ 32 ∧ ¬program.ReadsWidth := by decide

/-- Scan an actual residue matrix, preserving the input and all cells outside the emitted pair
prefix. Each selected flat position is stored at its exact row-major rank, counted by `Nat.count`.
The final halt is excluded from the `14n²+6` instruction bound. -/
theorem exec {w : ℕ} (x : Data 12) (R : ℕ → ℕ) (h1 : Fits w 1)
    (hinput : ∀ i < x.regs size * x.regs size, x.mem (x.regs src + i) = R i)
    (hsrc : Fits w (x.regs src + x.regs size * x.regs size))
    (hdst : Fits w (x.regs dst + 2 * (x.regs size * x.regs size)))
    (hdisj : x.regs src + x.regs size * x.regs size ≤ x.regs dst) :
    ∃ y, ExecWithin w program x y (14 * (x.regs size * x.regs size) + 6) ∧
      y.regs idx = x.regs size * x.regs size ∧
      y.regs count = Nat.count (fun j => R j = x.regs residue) (x.regs size * x.regs size) ∧
      (∀ i : Fin 12, i.val < 4 → y.regs i = x.regs i) ∧
      (∀ q < x.regs size * x.regs size, R q = x.regs residue →
        y.mem (x.regs dst + 2 * Nat.count (fun j => R j = x.regs residue) q) = q / x.regs size ∧
        y.mem (x.regs dst + 2 * Nat.count (fun j => R j = x.regs residue) q + 1) =
          q % x.regs size) ∧
      (∀ a, ¬(x.regs dst ≤ a ∧ a < x.regs dst + 2 * y.regs count) → y.mem a = x.mem a) := by
  set n := x.regs size
  set d := x.regs dst
  let C := Nat.count (fun j => R j = x.regs residue)
  wram_exec [program]
  wram_fold (fun rest y =>
      y.regs idx + rest.length = n * n ∧
      y.regs count = C (y.regs idx) ∧
      (∀ q < y.regs idx, R q = x.regs residue →
        y.mem (d + 2 * C q) = q / n ∧ y.mem (d + 2 * C q + 1) = q % n) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + 2 * C (y.regs idx)) → y.mem a = x.mem a)
    over (List.replicate (n * n) ()) cost (fun _ => 12)
  case init =>
    wram_simp
    exact ⟨by simp, by simp [C], fun _ h => h.elim, fun _ _ => trivial⟩
  case exit => rintro v m ⟨hk, -⟩; dsimp only [n] at hk; omega
  case step =>
    rintro _ as v m ⟨hk, hcnt, hcells, hout⟩
    have hlt : v idx < n * n := by omega
    have hcle : C (v idx) ≤ v idx := Nat.count_le _
    have hdiv : v idx / n ≤ v idx := Nat.div_le_self ..
    have hmod : v idx % n ≤ v idx := Nat.mod_le ..
    have hread : m (x.regs src + v idx) = R (v idx) := by
      rw [hout _ (by omega)]; exact hinput _ hlt
    have hsucc : C (v idx + 1) = C (v idx) + if R (v idx) = x.regs residue then 1 else 0 :=
      Nat.count_succ _ _
    refine ⟨by dsimp only [n] at hlt; omega, ?_⟩
    wram_exec [body, hread, hcnt]
    · have haddr_eq : C (v idx) + C (v idx) + d = d + 2 * C (v idx) := by omega
      wram_simp [hc, hsucc, haddr_eq, Data.write_mem]
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj hkey
        by_cases hji : j = v idx
        · subst j; exact ⟨by update_simp, by update_simp⟩
        · have hrank : C j < C (v idx) := Nat.count_strict_mono hkey (by omega)
          obtain ⟨hrow, hcol⟩ := hcells j (by omega) hkey
          exact ⟨by update_simp; exact hrow, by update_simp; exact hcol⟩
      · intro a ha; update_simp; exact hout a (by omega)
    · wram_simp [hc, hsucc]
      exact ⟨by omega, fun j hj hkey => hcells j (by
          have : j ≠ v idx := fun h => hc (h ▸ hkey); omega) hkey, hout⟩
  case post =>
    rintro v m ⟨hk, hcnt, hcells, hout⟩
    have hend : v idx = n * n := by omega
    refine ⟨by simp [List.sum_replicate]; omega, hend, by simpa only [hend] using hcnt,
      fun i hi => by
        have h : body.Preserves i ∧ i ≠ one ∧ i ≠ idx ∧ i ≠ count ∧ i ≠ area := by
          revert i hi; decide
        rw [Data.havoc_regs_of_preserves h.1]
        wram_simp [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2],
      by simpa only [hend] using hcells, fun a ha => hout a (by simpa only [← hcnt] using ha)⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.QueryScan

namespace Cslib.Algorithms.WordRAM.ExactTriangle.Classes

open Cslib.WordRAM

/-- Source residue matrix. -/
abbrev src : Fin 20 := 0
/-- Query-scanner output pointer. -/
abbrev dst : Fin 20 := 1
/-- Matrix side. -/
abbrev size : Fin 20 := 2
/-- Query-scanner selected residue. -/
abbrev residue : Fin 20 := 3
/-- Query-scanner emitted count. -/
abbrev count : Fin 20 := 6
/-- Array of class counts. -/
abbrev counts : Fin 20 := 12
/-- Array of disjoint query blocks. -/
abbrev queries : Fin 20 := 13
/-- Number of residues to enumerate. -/
abbrev modulus : Fin 20 := 14
/-- Current class. -/
abbrev cursor : Fin 20 := 15
/-- Constant one. -/
abbrev one : Fin 20 := 16
/-- Count address. -/
abbrev addr : Fin 20 := 17
/-- Capacity in words of a query block. -/
abbrev stride : Fin 20 := 18

/-- Reuse the certified scanner with a disjoint register bank for the outer loop. -/
def scan : Code .standard 20 := QueryScan.program.rename (Fin.castLE (by decide))

/-- Compute the class's output pointer, scan, record its count, and advance. -/
def body : Code .standard 20 :=
  .seq (ram[ dst ← cursor * stride; dst ← dst + queries; residue ← cursor ])
    (.seq scan (ram[ addr ← counts + cursor; *addr ← count; cursor ← cursor + one ]))

/-- The modulus is runtime data; the program itself is independent of it. -/
def program : Code .standard 20 :=
  .seq (ram[ one ← #1; cursor ← #0; stride ← size * size; stride ← stride + stride ])
    (.loop (.lt cursor modulus) body)

/-- Fixed instruction graph, with no physical-width reads. -/
theorem program_fixed : program.size ≤ 64 ∧ ¬program.ReadsWidth := by decide

/-- Enumerate every residue class into actual count and coordinate arrays. The source matrix,
count array and query capacity blocks must occur in that order. The final halt is excluded. -/
theorem exec {w : ℕ} (x : Data 20) (R : ℕ → ℕ) (h1 : Fits w 1)
    (hinput : ∀ q < x.regs size * x.regs size, x.mem (x.regs src + q) = R q)
    (hsource : x.regs src + x.regs size * x.regs size ≤ x.regs counts)
    (hblocks : x.regs counts + x.regs modulus ≤ x.regs queries)
    (hcount : Fits w (x.regs counts + x.regs modulus))
    (hquery : Fits w (x.regs queries + 2 * (x.regs size * x.regs size) * x.regs modulus))
    (harea : Fits w (2 * (x.regs size * x.regs size))) :
    ∃ y, ExecWithin w program x y
        (x.regs modulus * (14 * (x.regs size * x.regs size) + 14) + 6) ∧
      y.regs cursor = x.regs modulus ∧
      (∀ j < x.regs modulus,
        y.mem (x.regs counts + j) = Nat.count (fun q => R q = j)
          (x.regs size * x.regs size)) ∧
      (∀ j < x.regs modulus, ∀ q < x.regs size * x.regs size, R q = j →
        y.mem (x.regs queries + 2 * (x.regs size * x.regs size) * j +
          2 * Nat.count (fun k => R k = j) q) = q / x.regs size ∧
        y.mem (x.regs queries + 2 * (x.regs size * x.regs size) * j +
          2 * Nat.count (fun k => R k = j) q + 1) = q % x.regs size) ∧
      (∀ a, ¬(x.regs counts ≤ a ∧ a < x.regs counts + x.regs modulus) →
        ¬(x.regs queries ≤ a ∧
          a < x.regs queries + 2 * (x.regs size * x.regs size) * x.regs modulus) →
        y.mem a = x.mem a) := by
  set n := x.regs size
  set p := x.regs modulus
  set b := x.regs counts
  set d := x.regs queries
  let s := 2 * (n * n)
  let C (j q : ℕ) := Nat.count (fun k => R k = j) q
  have hs_eq : x.regs size * x.regs size + x.regs size * x.regs size = s := by
    dsimp only [s, n]; omega
  have hquery' : Fits w (d + s * p) := hquery
  have hsz : ∀ h, x.regs (Fin.castLE h QueryScan.size) = n := fun _ => rfl
  have hsr : ∀ h, x.regs (Fin.castLE h QueryScan.src) = x.regs src := fun _ => rfl
  wram_exec [program, hs_eq]
  wram_fold (fun rest y =>
      y.regs cursor + rest.length = p ∧
      (∀ j < y.regs cursor, y.mem (b + j) = C j (n * n)) ∧
      (∀ j < y.regs cursor, ∀ q < n * n, R q = j →
        y.mem (d + s * j + 2 * C j q) = q / n ∧
        y.mem (d + s * j + 2 * C j q + 1) = q % n) ∧
      ∀ a, ¬(b ≤ a ∧ a < b + y.regs cursor) →
        ¬(d ≤ a ∧ a < d + s * y.regs cursor) → y.mem a = x.mem a)
    over (List.replicate p ()) cost (fun _ => 14 * (n * n) + 12)
  case init =>
    wram_simp
    exact ⟨by simp, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ => trivial⟩
  case exit => rintro v m ⟨hk, -⟩; omega
  case step =>
    rintro _ as v m ⟨hk, hcounts, hpairs, hframe⟩
    have hstep : s * (v cursor + 1) = s * v cursor + s := Nat.mul_succ s (v cursor)
    have hdst_eq : v cursor * s + x.regs queries = d + s * v cursor := by
      rw [Nat.mul_comm, Nat.add_comm]
    have hread : ∀ q < n * n, m (x.regs src + q) = R q := fun q hq =>
      (hframe _ (by omega) (by omega)).trans (hinput q hq)
    refine ⟨by omega, ?_⟩
    wram_exec [body, scan, hdst_eq]
    wram_call (QueryScan.exec _ R h1 (by wram_simp [hsz, hsr]; exact hread) ..) canonical
      [hsz, hsr, s] with u ⟨-, huc, -, hupairs, huframe⟩
    wram_simp [hsz] at huc hupairs huframe
    change u.regs QueryScan.count = C (v cursor) (n * n) at huc
    rw [huc] at huframe
    have hcle : C (v cursor) (n * n) ≤ n * n := Nat.count_le _
    wram_exec [huc]
    wram_simp [hsz, Data.write_mem]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro k hk'
      by_cases hkj : k = v cursor
      · subst k; update_simp
      · update_simp; rw [huframe _ (by omega)]; exact hcounts k (by omega)
    · intro k hk' q hq hkey
      have hrank : C k q < n * n := (Nat.count_le _).trans_lt hq
      by_cases hkj : k = v cursor
      · rw [hkj] at hkey ⊢
        exact ⟨by update_simp; exact (hupairs q hq hkey).1,
          by update_simp; exact (hupairs q hq hkey).2⟩
      · obtain ⟨hp1, hp2⟩ := hpairs k (by omega) q hq hkey
        refine ⟨?_, ?_⟩
        · update_simp; rw [huframe _ (by dsimp only [C] at hrank hcle ⊢; stride_omega)]; exact hp1
        · update_simp; rw [huframe _ (by dsimp only [C] at hrank hcle ⊢; stride_omega)]; exact hp2
    · intro a hab had
      update_simp
      rw [huframe a (by dsimp only [C] at hcle ⊢; omega)]
      exact hframe a (by omega) (by stride_omega)
  case post =>
    rintro v m ⟨hk, hcounts, hpairs, hframe⟩
    have hdone : v cursor = p := by omega
    refine ⟨by simp [List.sum_replicate], hdone, by simpa only [hdone] using hcounts,
      by simpa only [hdone] using hpairs, by simpa only [hdone] using hframe⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.Classes

end

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.QuerySpec

open Cslib.Matrix Cslib.Algorithms.ExactTriangle

private theorem card_of_mem_pairIndex {n N : ℕ} (hN : N ≤ n * n)
    (S : Finset (Fin n × Fin n)) (P : ℕ → Prop) [DecidablePred P]
    (hS : ∀ q, q ∈ S ↔ pairIndex q < N ∧ P (pairIndex q)) :
    S.card = Nat.count P N := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun q _ => pairIndex q)
    (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hS q).mp hq).1, ((hS q).mp hq).2⟩)
    (fun _ _ _ _ h => pairIndex_injective h) fun k hk => ?_
  obtain ⟨hkN, hkP⟩ := Finset.mem_filter.mp hk
  let q := finProdFinEquiv.symm (⟨k, (Finset.mem_range.mp hkN).trans_le hN⟩ : Fin (n * n))
  have hq : pairIndex q = k := by
    rw [pairIndex_eq_val_finProdFinEquiv]
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)
  exact ⟨q, (hS q).mpr ⟨hq ▸ Finset.mem_range.mp hkN, hq ▸ hkP⟩, hq⟩

variable {n p : ℕ} (wAB : Fin n → Fin n → ℤ) (hp : p ≠ 0) (R : ℕ → ℕ)
  (hR : ∀ q : Fin n × Fin n, R (pairIndex q) = (resFin hp (wAB q.1 q.2)).val)

include hp hR

private theorem mem_class (rho : Fin p) (q : Fin n × Fin n) :
    q ∈ residueClass wAB p rho ↔ R (pairIndex q) = rho.val := by
  rw [mem_residueClass wAB hp, hR q]
  exact ⟨fun h => congrArg Fin.val h.symm, fun h => (Fin.ext h).symm⟩

/-- The count emitted by the native class scanner equals the existing finite class size. -/
theorem card_residueClass (rho : Fin p) :
    (residueClass wAB p rho).card = Nat.count (fun q => R q = rho.val) (n * n) :=
  card_of_mem_pairIndex le_rfl _ _ fun q => by
    rw [mem_class wAB hp R hR]
    exact ⟨fun h => ⟨pairIndex_lt q, h⟩, And.right⟩

/-- The concatenation controller's final counter is exactly the existing total chunk count.
The native table uses `Nat.count`; `card_residueClass` identifies each summand. -/
theorem before_eq_totalChunks (D : ℕ) :
    ChunkCatalogue.before (fun rho => Nat.count (fun q => R q = rho) (n * n))
      (queryCap n D) p = totalChunks wAB D p := by
  rw [totalChunks, ChunkCatalogue.before, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun rho _ => ?_
  rw [numChunks, card_residueClass wAB hp R hR]

/-- Iterating every actual catalogue entry over every piece creates exactly the existing
finite instance set's cardinality. This is the multiplier used by the native matrix caller. -/
theorem before_mul_numPieces (D g : ℕ) :
    ChunkCatalogue.before (fun rho => Nat.count (fun q => R q = rho) (n * n))
      (queryCap n D) p * numPieces n D g = (instanceIndices wAB D g p).card := by
  rw [before_eq_totalChunks wAB hp R hR, card_instanceIndices]

/-- Prefix rank agrees with the existing row-major rank used to split query chunks. -/
theorem rank_residueClass (rho : Fin p) (q : Fin n × Fin n) :
    rankIn (residueClass wAB p rho) q =
      Nat.count (fun j => R j = rho.val) (pairIndex q) :=
  card_of_mem_pairIndex (pairIndex_lt q).le _ _ fun r => by
    simp only [Finset.mem_filter, mem_class wAB hp R hR]
    exact and_comm

/-- Dividing the actual prefix rank by the query capacity gives precisely `chunkOf`. -/
theorem mem_chunkOf (D : ℕ) (rho : Fin p) (j : ℕ) (q : Fin n × Fin n) :
    q ∈ chunkOf wAB D p rho j ↔ R (pairIndex q) = rho.val ∧
      Nat.count (fun k => R k = rho.val) (pairIndex q) / queryCap n D = j := by
  simp only [chunkOf, chunk, Finset.mem_filter, mem_class wAB hp R hR,
    rank_residueClass wAB hp R hR]

/-- Every occupied native query slot names exactly one member of the existing residue class.
The readback premise is precisely the rank-indexed conclusion of `Classes.exec`; in particular,
this rules out unspecified or duplicate pairs below the computed count. -/
theorem query_readback (rho : Fin p) (mem : ℕ → ℕ) (base : ℕ)
    (hread : ∀ q < n * n, R q = rho.val →
      mem (base + 2 * Nat.count (fun j => R j = rho.val) q) = q / n ∧
      mem (base + 2 * Nat.count (fun j => R j = rho.val) q + 1) = q % n)
    (k : ℕ) (hk : k < (residueClass wAB p rho).card) :
    ∃! q : Fin n × Fin n, q ∈ residueClass wAB p rho ∧
      rankIn (residueClass wAB p rho) q = k ∧
      mem (base + 2 * k) = q.1.val ∧ mem (base + 2 * k + 1) = q.2.val := by
  rw [card_residueClass wAB hp R hR] at hk
  let P (q : ℕ) := R q = rho.val
  let t := Nat.nth P k
  have ht : t < n * n := Nat.nth_lt_of_lt_count hk
  have hfinite (hf : (Set.ofPred P).Finite) : k < hf.toFinset.card :=
    hk.trans_le (Nat.count_le_card hf (n * n))
  have htP : P t := Nat.nth_mem k hfinite
  have hcount : Nat.count P t = k := Nat.count_nth hfinite
  let q := finProdFinEquiv.symm (⟨t, ht⟩ : Fin (n * n))
  have hqindex : pairIndex q = t := by
    rw [pairIndex_eq_val_finProdFinEquiv]
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨t, ht⟩)
  have hq : q ∈ residueClass wAB p rho := (mem_class wAB hp R hR rho q).mpr (hqindex.symm ▸ htP)
  have hrank : rankIn (residueClass wAB p rho) q = k := by
    rw [rank_residueClass wAB hp R hR, hqindex, hcount]
  have hcoords := hread t ht htP
  change mem (base + 2 * Nat.count P t) = t / n ∧
    mem (base + 2 * Nat.count P t + 1) = t % n at hcoords
  rw [hcount] at hcoords
  have htq : t = q.1.val * n + q.2.val := hqindex.symm
  have hq2 := q.2.isLt
  rw [htq] at hcoords
  exact ⟨q, ⟨hq, hrank, hcoords.1.trans (by stride_omega), hcoords.2.trans (by stride_omega)⟩,
    fun r hr => rankIn_injOn _ hr.1 hq (hr.2.1.trans hrank.symm)⟩

/-- Every occupied position of a native chunk names exactly one member of the existing finite
chunk. The local position is translated to its actual global class rank; the scanner's readback
premise is unchanged, so no list or ordering certificate is assumed. -/
theorem chunk_readback (D : ℕ) (rho : Fin p) (mem : ℕ → ℕ) (base : ℕ)
    (hread : ∀ q < n * n, R q = rho.val →
      mem (base + 2 * Nat.count (fun j => R j = rho.val) q) = q / n ∧
      mem (base + 2 * Nat.count (fun j => R j = rho.val) q + 1) = q % n)
    (hcap : 0 < queryCap n D) (k : ℕ)
    (hk : k < numChunks (residueClass wAB p rho) (queryCap n D))
    (r : ℕ) (hr : r < min (queryCap n D)
      ((residueClass wAB p rho).card - k * queryCap n D)) :
    ∃! q : Fin n × Fin n, q ∈ chunkOf wAB D p rho k ∧
      rankIn (residueClass wAB p rho) q = k * queryCap n D + r ∧
      mem (base + 2 * (k * queryCap n D + r)) = q.1.val ∧
      mem (base + 2 * (k * queryCap n D + r) + 1) = q.2.val := by
  have hkcard : k * queryCap n D < (residueClass wAB p rho).card :=
    not_le.mp fun hle => not_le.mpr
      (show k < (residueClass wAB p rho).card ⌈/⌉ queryCap n D from hk)
      ((Nat.ceilDiv_le_iff hcap).mpr hle)
  have hrCap : r < queryCap n D := hr.trans_le (min_le_left _ _)
  have hrRem := hr.trans_le (min_le_right _ _)
  obtain ⟨q, hq, huniq⟩ := query_readback wAB hp R hR rho mem base hread
    (k * queryCap n D + r) (by omega)
  have hchunk : q ∈ chunkOf wAB D p rho k := by
    rw [mem_chunkOf wAB hp R hR, ← rank_residueClass wAB hp R hR, hq.2.1]
    exact ⟨(mem_class wAB hp R hR rho q).mp hq.1, by stride_omega⟩
  exact ⟨q, ⟨hchunk, hq.2⟩, fun q' hq' => huniq q'
    ⟨(mem_class wAB hp R hR rho q').mpr ((mem_chunkOf wAB hp R hR D rho k q').mp hq'.1).1, hq'.2⟩⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.QuerySpec

end
