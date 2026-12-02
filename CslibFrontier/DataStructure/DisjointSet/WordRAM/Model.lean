/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import CslibFrontier.Computability.WordRAM.Subroutine

/-!
# Word-RAM memory layout and representation invariant for Disjoint-Set forests

This module defines the register layout, contiguous memory layout, and representation invariant
coupling a Word-RAM memory block `[base, base + 2 * n + 1)` directly to `UnionFind.State n`
(`Batteries.UnionFind` of size `n` paired with an explicit component counter).

## Memory layout

A disjoint-set forest on `Fin n` occupies `2 * n + 1` contiguous words starting at `base`:

* `base + 0`: maintained number of equivalence classes (`numComponents`);
* `base + 1 + i` (`0 ≤ i < n`): `parent[i]`;
* `base + 1 + n + i` (`0 ≤ i < n`): `rank[i]`.

Whenever the `2 * n` parent/rank cells satisfy the structural forest invariants (`IsForestMem`),
`stateOfMem base n mem` reconstructs the exact corresponding `UnionFind.State n` as a pure function
of the memory slice `[base, base + 2 * n + 1)`. This allows Tarjan's potential functions
(`UnionFind.tarjanPotential`, `UnionFind.tarjanPotentialAt`) to lift directly to `Data 17 → ℕ`
while satisfying `SubroutineBase.potential_supported` automatically.

## Main definitions

* `Cslib.DataStructure.DisjointSet.WordRAM.Reg`: fixed 17-register layout (`rFrontier`, `rBase`,
  `rLen`, operation tags/arguments, `rAns`, and loop/link scratch registers).
* `Cslib.DataStructure.DisjointSet.WordRAM.IsForestMem`: structural parent-bounds and strict
  rank-increase invariant on `[base + 1, base + 2 * n + 1)`.
* `Cslib.DataStructure.DisjointSet.WordRAM.stateOfMem`: canonical `UnionFind.State n` extracted
  from `[base, base + 2 * n + 1)`.
* `Cslib.DataStructure.DisjointSet.WordRAM.MatchesState`: exact cell-by-cell agreement between
  Word-RAM memory `[base, base + 2 * n + 1)` and a `UnionFind.State n`.
* `Cslib.DataStructure.DisjointSet.WordRAM.Rep`: bounded Word-RAM representation invariant for
  `Partition n` at `[base, base + 2 * n + 1)` and word width `w`.

## Main results

* `stateOfMem_congr`: `stateOfMem b n mem` depends only on `[b, b + 2 * n + 1)`.
* `MatchesState.stateOfMem_eq`: any memory matching `s : UnionFind.State n` reconstructs `s`
  exactly (`stateOfMem b n mem = s`).
* `Rep.supported`: `Rep` depends only on persistent registers `rBase`, `rLen` and memory in
  `[b, b + 2 * n + 1)`.
* `rank_succ_lt_of_ne_roots`: equal-rank distinct roots under `ValidRank` satisfy
  `uf.rank ry + 1 < uf.size`, ensuring rank increments never overflow `Fits w (b + 2 * n + 1)`.
* `find_parent_of_rank_lt`, `find_parent_eq`: public parent-update characterizations of
  `Batteries.UnionFind.find` used to verify two-pass path compression.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms* (3rd
  ed.), MIT Press, 2009, Chapter 21][CLRS2009].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
-/

public section

namespace Cslib.DataStructure.DisjointSet.WordRAM

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ## Register assignment -/

-- Fixed 17-register layout for the Word-RAM disjoint-set subroutine. Only `rBase` and `rLen`
-- are persistent across operations (`persistentRegCount = 2`).
namespace Reg
/-- Bump-pointer frontier register (`base + 2 * n + 1` after initialization). -/
abbrev rFrontier : Fin 17 := 0
/-- Persistent base address `base` of `[base, base + 2 * n + 1)`. -/
abbrev rBase : Fin 17 := 1
/-- Persistent universe size `n` (also `initParams 0`). -/
abbrev rLen : Fin 17 := 2
/-- Operation tag bit 0 (`0` for `same` / `numComponents`, `1` for `union`). -/
abbrev rTag0 : Fin 17 := 3
/-- Operation tag bit 1 (`0` for `same` / `union`, `1` for `numComponents`). -/
abbrev rTag1 : Fin 17 := 4
/-- First element operand `x` (for `same` and `union`). -/
abbrev rArgX : Fin 17 := 5
/-- Second element operand `y` (for `same` and `union`). -/
abbrev rArgY : Fin 17 := 6
/-- Primary output register (also `curReg` during `zeroFillCode` and saved `r₁` during ops). -/
abbrev rAns : Fin 17 := 7
/-- Constant `0` register (`zeroReg` during `zeroFillCode`). -/
abbrev rZero : Fin 17 := 8
/-- Constant `1` register (`oneReg` during `zeroFillCode`). -/
abbrev rOne : Fin 17 := 9
/-- Cached start address `base + 1` of the parent array. -/
abbrev rPBase : Fin 17 := 10
/-- Input element register for `findCode` (also holds `rankBase = base + 1 + n` in `linkCode`). -/
abbrev rStart : Fin 17 := 11
/-- Output root register for `findCode` (holds `r₂` after the second `find`). -/
abbrev rRoot : Fin 17 := 12
/-- Traversal cursor in `findCode` and loop counter in `initSetupCode` (also `rank[r₁]`). -/
abbrev rCur : Fin 17 := 13
/-- Loaded parent in `findCode`, write cursor in `initSetupCode`, and `rank[r₂]` in `linkCode`. -/
abbrev rPar : Fin 17 := 14
/-- `0`/`1` continuation flag in `findCode` loops (also parent-write address in `linkCode`). -/
abbrev rFlag : Fin 17 := 15
/-- Address scratch register in `findCode` and `linkCode`. -/
abbrev rTmp1 : Fin 17 := 16
end Reg

open Reg

/-! ## Word-fit and `Batteries.UnionFind` helpers -/

/-- `Fits w (b + 2 * n + 1)` implies `Fits w 1` (and hence `0 < w`) for every `b, n`. -/
theorem fits_one_of_block {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) : Fits w 1 :=
  hfit.of_le (by omega)

/-- Under `ValidRank`, two distinct equal-rank roots in `uf` satisfy `uf.rank ry + 1 < uf.size`. -/
theorem rank_succ_lt_of_ne_roots {uf : Batteries.UnionFind} (hvalid : UnionFind.ValidRank uf)
    {rx ry : ℕ} (hrx_lt : rx < uf.size) (hry_lt : ry < uf.size)
    (hrx_root : uf.parent rx = rx) (hry_root : uf.parent ry = ry)
    (hne : rx ≠ ry) (hrk : uf.rank rx = uf.rank ry) :
    uf.rank ry + 1 < uf.size := by
  have hsub : UnionFind.equivClass uf rx ∪ UnionFind.equivClass uf ry ⊆ Finset.range uf.size :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (UnionFind.equivClass uf rx).card + (UnionFind.equivClass uf ry).card ≤ uf.size := by
    rw [← Finset.card_union_of_disjoint (UnionFind.disjoint_equivClass_of_ne uf hne)]
    exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_range, le_refl])
  have hx := hrk ▸ hvalid hrx_lt hrx_root
  have hy := hvalid hry_lt hry_root
  have hpow : 2 ^ (uf.rank ry + 1) ≤ uf.size := by
    rw [Nat.pow_succ]
    omega
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self hpow

/-- `Batteries.UnionFind.find` leaves the parent of every node whose rank is strictly below the
starting node's rank unchanged. -/
theorem find_parent_of_rank_lt (uf : Batteries.UnionFind) (z : Fin uf.size) {j : ℕ}
    (hlt : uf.rank j < uf.rank z.val) :
    (uf.find z).1.parent j = uf.parent j := by
  rw [UnionFind.find_parent_eq_parentD_findAux]
  by_cases h : uf.arr[z.val].parent = z.val
  · rw [Batteries.UnionFind.findAux_s, ite_eq_left h]
  · rw [Batteries.UnionFind.parentD_findAux,
      ite_eq_right (fun heq => by subst heq; exact Nat.lt_irrefl _ hlt)]
    have hlt' : uf.rank j < uf.rank uf.arr[z.val].parent := hlt.trans (uf.rank'_lt z.val z.isLt h)
    have _ := Nat.sub_lt_sub_left (uf.lt_rankMax z.val) (uf.rank'_lt z.val z.isLt h)
    simpa only [UnionFind.find_parent_eq_parentD_findAux] using
      find_parent_of_rank_lt uf ⟨uf.arr[z.val].parent, uf.parent'_lt z.val z.isLt⟩ hlt'
termination_by uf.rankMax - uf.rank z.val

/-- One-step recursive equation for `(uf.find z).1.parent i`. -/
theorem find_parent_eq (uf : Batteries.UnionFind) (z : Fin uf.size) (i : ℕ) :
    (uf.find z).1.parent i =
      if i = z.val then uf.rootD z.val
      else if uf.arr[z.val].parent = z.val then uf.parent i
      else (uf.find ⟨uf.arr[z.val].parent, uf.parent'_lt z.val z.isLt⟩).1.parent i := by
  rw [UnionFind.find_parent_eq_parentD_findAux, Batteries.UnionFind.parentD_findAux]
  by_cases hi : i = z.val
  · simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
    by_cases h : uf.arr[z.val].parent = z.val
    · rw [ite_eq_left h, Batteries.UnionFind.findAux_s]
      simp only [h, ↓reduceIte]
    · rw [ite_eq_right h, UnionFind.find_parent_eq_parentD_findAux]

/-! ## Structural forest memory and canonical `UnionFind.State n` extraction -/

/-- Structural forest invariant on the `2 * n` parent/rank words `[b + 1, b + 2 * n + 1)`:
every `parent[i]` lies in `Fin n`, and non-root parent pointers strictly increase `rank`. -/
structure IsForestMem (b n : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Every in-bounds node's stored parent lies in `Fin n`. -/
  parent_lt : ∀ i < n, mem (b + 1 + i) < n
  /-- Every non-root parent pointer strictly increases stored rank. -/
  rank_lt : ∀ i < n, mem (b + 1 + i) ≠ i →
    mem (b + 1 + n + i) < mem (b + 1 + n + mem (b + 1 + i))

private theorem mem_footprint_of_lt {b n k : ℕ} (hk : k < 2 * n + 1) :
    b + k ∈ (Block.mk b (2 * n + 1)).footprint := by
  simp only [Block.mem_footprint, Block.Owns]
  omega

private theorem isForestMem_congr {b n : ℕ} {mem mem' : ℕ → ℕ}
    (hmem : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, mem' a = mem a)
    (hf : IsForestMem b n mem) : IsForestMem b n mem' where
  parent_lt i hi := by
    rw [hmem (b + 1 + i) (by rw [Nat.add_assoc]; exact mem_footprint_of_lt (by omega))]
    exact hf.parent_lt i hi
  rank_lt i hi hne := by
    have hp : mem' (b + 1 + i) = mem (b + 1 + i) :=
      hmem (b + 1 + i) (by rw [Nat.add_assoc]; exact mem_footprint_of_lt (by omega))
    have hlt := hf.parent_lt i hi
    rw [hp] at hne ⊢
    rw [hmem (b + 1 + n + i)
        (by rw [Nat.add_assoc, Nat.add_assoc]; exact mem_footprint_of_lt (by omega)),
      hmem (b + 1 + n + mem (b + 1 + i))
        (by rw [Nat.add_assoc, Nat.add_assoc]; exact mem_footprint_of_lt (by omega))]
    exact hf.rank_lt i hi hne

private def ufOfMem (b n : ℕ) (mem : ℕ → ℕ) (hf : IsForestMem b n mem) : Batteries.UnionFind where
  arr := Array.ofFn fun i : Fin n => ⟨mem (b + 1 + i.val), mem (b + 1 + n + i.val)⟩
  parentD_lt {i} hi := by
    simp only [Array.size_ofFn] at hi
    simp only [Batteries.UnionFind.parentD, Array.size_ofFn, hi, ↓reduceDIte, Array.getElem_ofFn]
    exact hf.parent_lt i hi
  rankD_lt {i} hne := by
    by_cases hi : i < n
    · have hp_eq : Batteries.UnionFind.parentD
          (Array.ofFn fun j : Fin n =>
            (⟨mem (b + 1 + j.val), mem (b + 1 + n + j.val)⟩ : Batteries.UFNode)) i =
          mem (b + 1 + i) := by
        simp only [Batteries.UnionFind.parentD, Array.size_ofFn, hi, ↓reduceDIte,
          Array.getElem_ofFn]
      rw [hp_eq] at hne ⊢
      have hp_lt := hf.parent_lt i hi
      simp only [Batteries.UnionFind.rankD, Array.size_ofFn, hi, hp_lt, ↓reduceDIte,
        Array.getElem_ofFn]
      exact hf.rank_lt i hi hne
    · exfalso
      apply hne
      simp only [Batteries.UnionFind.parentD, Array.size_ofFn, hi, ↓reduceDIte]

private theorem size_ufOfMem (b n : ℕ) (mem : ℕ → ℕ) (hf : IsForestMem b n mem) :
    (ufOfMem b n mem hf).size = n := by
  simp only [ufOfMem, Batteries.UnionFind.size, Array.size_ofFn]

private theorem parent_ufOfMem {b n : ℕ} {mem : ℕ → ℕ} (hf : IsForestMem b n mem) {i : ℕ}
    (hi : i < n) : (ufOfMem b n mem hf).parent i = mem (b + 1 + i) := by
  simp only [ufOfMem, Batteries.UnionFind.parent, Batteries.UnionFind.parentD, Array.size_ofFn, hi,
    ↓reduceDIte, Array.getElem_ofFn]

private theorem rank_ufOfMem {b n : ℕ} {mem : ℕ → ℕ} (hf : IsForestMem b n mem) {i : ℕ}
    (hi : i < n) : (ufOfMem b n mem hf).rank i = mem (b + 1 + n + i) := by
  simp only [ufOfMem, Batteries.UnionFind.rank, Batteries.UnionFind.rankD, Array.size_ofFn, hi,
    ↓reduceDIte, Array.getElem_ofFn]

/-- Canonical `UnionFind.State n` extracted from `[b, b + 2 * n + 1)`, falling back to
`UnionFind.init n` outside `IsForestMem` so potentials are total on all `Data 17`. -/
noncomputable def stateOfMem (b n : ℕ) (mem : ℕ → ℕ) : UnionFind.State n :=
  open Classical in
  if h : IsForestMem b n mem then
    { uf := ufOfMem b n mem h
      size_eq := size_ufOfMem b n mem h
      numComp := mem b }
  else
    UnionFind.init n

private theorem unionFind_ext_mem {u v : Batteries.UnionFind}
    (hsz : u.size = v.size)
    (hp : ∀ i < u.size, u.parent i = v.parent i)
    (hr : ∀ i < u.size, u.rank i = v.rank i) : u = v := by
  cases u with
  | mk arr₁ _ _ =>
    cases v with
    | mk arr₂ _ _ =>
      congr 1
      refine Array.ext hsz fun i hi₁ hi₂ => ?_
      have hp' := hp i hi₁
      have hr' := hr i hi₁
      simp only [Batteries.UnionFind.parent, Batteries.UnionFind.parentD,
        Batteries.UnionFind.rank, Batteries.UnionFind.rankD, hi₁, hi₂, ↓reduceDIte] at hp' hr'
      cases h1 : arr₁[i]
      cases h2 : arr₂[i]
      rw [h1, h2] at hp' hr'
      exact congrArg₂ Batteries.UFNode.mk hp' hr'

private theorem state_ext {n : ℕ} {s₁ s₂ : UnionFind.State n}
    (huf : s₁.uf = s₂.uf) (hnc : s₁.numComp = s₂.numComp) : s₁ = s₂ := by
  cases s₁
  cases s₂
  cases huf
  cases hnc
  rfl

/-- `stateOfMem b n mem` depends only on memory words in `[b, b + 2 * n + 1)`. -/
theorem stateOfMem_congr {b n : ℕ} {mem mem' : ℕ → ℕ}
    (hmem : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, mem' a = mem a) :
    stateOfMem b n mem' = stateOfMem b n mem := by
  have hiff : IsForestMem b n mem' ↔ IsForestMem b n mem :=
    ⟨isForestMem_congr fun a ha => (hmem a ha).symm, isForestMem_congr hmem⟩
  unfold stateOfMem
  by_cases hf : IsForestMem b n mem
  · have hf' : IsForestMem b n mem' := hiff.mpr hf
    simp only [hf, hf', ↓reduceDIte]
    refine state_ext
      (unionFind_ext_mem (by rw [size_ufOfMem, size_ufOfMem]) (fun i hi => ?_) (fun i hi => ?_)) ?_
    · rw [size_ufOfMem] at hi
      rw [parent_ufOfMem hf' hi, parent_ufOfMem hf hi]
      exact hmem (b + 1 + i) (by rw [Nat.add_assoc]; exact mem_footprint_of_lt (by omega))
    · rw [size_ufOfMem] at hi
      rw [rank_ufOfMem hf' hi, rank_ufOfMem hf hi]
      exact hmem (b + 1 + n + i)
        (by rw [Nat.add_assoc, Nat.add_assoc]; exact mem_footprint_of_lt (by omega))
    · exact hmem b (by
        simpa only [Nat.add_zero] using mem_footprint_of_lt (b := b) (n := n) (k := 0) (by omega))
  · have hf' : ¬ IsForestMem b n mem' := mt hiff.mp hf
    simp only [hf, hf', ↓reduceDIte]

/-- Exact cell-by-cell agreement between memory `[b, b + 2 * n + 1)` and `s : UnionFind.State n`.
-/
structure MatchesState (b n : ℕ) (s : UnionFind.State n) (mem : ℕ → ℕ) : Prop where
  /-- Cell `b` stores `s.numComp`. -/
  numComp_eq : mem b = s.numComp
  /-- Cell `b + 1 + i` stores `s.uf.parent i` for every `i < n`. -/
  parent_eq : ∀ i < n, mem (b + 1 + i) = s.uf.parent i
  /-- Cell `b + 1 + n + i` stores `s.uf.rank i` for every `i < n`. -/
  rank_eq : ∀ i < n, mem (b + 1 + n + i) = s.uf.rank i

namespace MatchesState

private theorem isForestMem {b n : ℕ} {s : UnionFind.State n} {mem : ℕ → ℕ}
    (hm : MatchesState b n s mem) : IsForestMem b n mem where
  parent_lt i hi := by
    have hsz : s.uf.size = n := s.size_eq
    rw [hm.parent_eq i hi]
    have hlt := (s.uf.parent_lt i).mpr (by omega)
    omega
  rank_lt i hi hne := by
    have hsz : s.uf.size = n := s.size_eq
    rw [hm.parent_eq i hi] at hne ⊢
    have hp_lt : s.uf.parent i < n := by
      have hlt := (s.uf.parent_lt i).mpr (by omega)
      omega
    rw [hm.rank_eq i hi, hm.rank_eq _ hp_lt]
    exact s.uf.rank_lt hne

/-- Any memory matching `s : UnionFind.State n` reconstructs `s` exactly via `stateOfMem`. -/
theorem stateOfMem_eq {b n : ℕ} {s : UnionFind.State n} {mem : ℕ → ℕ}
    (hm : MatchesState b n s mem) : stateOfMem b n mem = s := by
  have hf := hm.isForestMem
  unfold stateOfMem
  simp only [hf, ↓reduceDIte]
  refine state_ext (unionFind_ext_mem ?_ (fun i hi => ?_) (fun i hi => ?_)) hm.numComp_eq
  · rw [size_ufOfMem, s.size_eq]
  · rw [size_ufOfMem] at hi
    rw [parent_ufOfMem hf hi, hm.parent_eq i hi]
  · rw [size_ufOfMem] at hi
    rw [rank_ufOfMem hf hi, hm.rank_eq i hi]

/-- Any `IsForestMem` memory matches its extracted `stateOfMem b n mem`. -/
private theorem of_isForestMem {b n : ℕ} {mem : ℕ → ℕ} (hf : IsForestMem b n mem) :
    MatchesState b n (stateOfMem b n mem) mem where
  numComp_eq := by simp only [stateOfMem, hf, ↓reduceDIte]
  parent_eq i hi := by
    simp only [stateOfMem, hf, ↓reduceDIte]
    exact (parent_ufOfMem hf hi).symm
  rank_eq i hi := by
    simp only [stateOfMem, hf, ↓reduceDIte]
    exact (rank_ufOfMem hf hi).symm

/-- Memory initialized with `numComponents = n`, `parent[i] = i`, and `rank[i] = 0` matches
`UnionFind.init n`. -/
theorem init {b n : ℕ} {mem : ℕ → ℕ}
    (hnc : mem b = n)
    (hp : ∀ i < n, mem (b + 1 + i) = i)
    (hr : ∀ i < n, mem (b + 1 + n + i) = 0) :
    MatchesState b n (UnionFind.init n) mem where
  numComp_eq := hnc
  parent_eq i hi := by simpa only [UnionFind.init, UnionFind.parent_ofSize] using hp i hi
  rank_eq i hi := by simpa only [UnionFind.init, UnionFind.rank_ofSize] using hr i hi

end MatchesState

/-! ## Word-RAM representation invariant -/

/-- Bounded Word-RAM representation invariant for `Partition n` at `[b, b + 2 * n + 1)` and word
width `w`: persistent registers hold `b` and `n`, the memory block encodes a structurally valid
forest, and `stateOfMem b n x.mem` satisfies `UnionFind.Rep p`. -/
structure Rep (b n w : ℕ) (p : Partition n) (x : Data 17) : Prop where
  /-- All registers and memory words fit in `w` bits. -/
  bounded : x.Bounded w
  /-- Persistent base register holds `b`. -/
  base_eq : x.regs rBase = b
  /-- Persistent size register holds `n`. -/
  size_eq : x.regs rLen = n
  /-- Parent/rank cells in `[b + 1, b + 2 * n + 1)` form a valid forest. -/
  forest : IsForestMem b n x.mem
  /-- Extracted `UnionFind.State n` represents `p` with `ValidRank`. -/
  uf_rep : UnionFind.Rep p (stateOfMem b n x.mem)

namespace Rep

/-- Extract exact cell-by-cell agreement with `stateOfMem b n x.mem`. -/
theorem matchesState {b n w : ℕ} {p : Partition n} {x : Data 17} (hr : Rep b n w p x) :
    MatchesState b n (stateOfMem b n x.mem) x.mem :=
  MatchesState.of_isForestMem hr.forest

/-- Build `Rep b n w p x` from exact memory agreement with a represented `UnionFind.State n`. -/
theorem of_matches {b n w : ℕ} {p : Partition n} {s : UnionFind.State n} {x : Data 17}
    (hbdd : x.Bounded w) (hb : x.regs rBase = b) (hn : x.regs rLen = n)
    (hm : MatchesState b n s x.mem) (hrep : UnionFind.Rep p s) :
    Rep b n w p x where
  bounded := hbdd
  base_eq := hb
  size_eq := hn
  forest := hm.isForestMem
  uf_rep := hm.stateOfMem_eq.symm ▸ hrep

/-- `Rep` depends only on persistent registers (`rBase`, `rLen`) and `[b, b + 2 * n + 1)`. -/
theorem supported {b n w : ℕ} {p : Partition n} {x x' : Data 17}
    (hb : x'.regs rBase = x.regs rBase)
    (hn : x'.regs rLen = x.regs rLen)
    (hmem : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, x'.mem a = x.mem a)
    (hbdd : x'.Bounded w) (hr : Rep b n w p x) :
    Rep b n w p x' where
  bounded := hbdd
  base_eq := hb.trans hr.base_eq
  size_eq := hn.trans hr.size_eq
  forest := isForestMem_congr hmem hr.forest
  uf_rep := (stateOfMem_congr hmem).symm ▸ hr.uf_rep

end Rep

end Cslib.DataStructure.DisjointSet.WordRAM
