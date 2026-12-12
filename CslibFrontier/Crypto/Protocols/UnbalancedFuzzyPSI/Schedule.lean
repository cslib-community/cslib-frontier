/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned
public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unbalanced `L_∞` Fuzzy PSI: Spatial-Hash Partitioning and Padded Batch Schedule

Original formalization of the spatial-hash partitioned database and mandatory-dummy `R`-round
batch PIR schedule for unbalanced `L_∞` fuzzy PSI, motivated by Meng, Wang, Zhou, and Liang
([MengWangZhouLiang2026], USENIX Security 2026) and stacked on
`CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing` and
`CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned`:

1. **Cover-cell parameterization and ideal functionality** (`cellBase`, `coverCell`,
   `coverCell_mem_cellCoverLinf`, `image_coverCell_eq_cellCoverLinf`,
   `exists_coverCell_eq_gridCell`, `ballBit`, `fuzzyMatch`, `image_fuzzyMatch`,
   `ballBit_eq_decide_mem_fuzzyMatch`): bridges Boolean-indexed cover selectors `Fin d → Bool` to
   `StructureAwarePSI.cellCoverLinf` and defines exact `L_∞` ball-membership bits and the ideal
   fuzzy-match set `{b | ∃ i, distLinf (Y b) (X i) ≤ δ}`.
2. **Spatial-hash partitioned database** (`colorFiber`, `partitionDB`, `UFPSIParams`,
   `spatialPartitionDB`): hashes each PIR key `k = (g, offset)` by its grid cell `cellColor g` into
   `P` partitions (`PartitionedDB P (colorFiber pp.color) Bool`) storing the union ball-membership
   bit `ballBit δ X (cellBase δ g + offset)` (never a raw center).
3. **Multi-query collision scheduling with mandatory dummy padding** (`clientKeys`, `keysOfColor`,
   `slotRound`, `slotColor`, `repeatCPIR`, `repeatDB`, `scheduleIdx`, `slotKey`,
   `scheduleIdx_eq_dummy`, `scheduleIdx_cases`, `exists_slotKey_of_mem`): schedules the client's
   `≤ n * 2 ^ d` distinct PIR keys across `R` rounds over `R * P` batch slots, querying every
   partition in every round using the public dummy key whenever a partition has fewer than `R` real
   keys (`R = n * 2 ^ d` always suffices).

## Scope

* Original formalization motivated by [MengWangZhouLiang2026]; primary paper PDFs were not locally
  inspected for internal theorem or section locators.
* The unified protocol execution (`unbalancedFPSI`), exact correctness, communication bounds,
  computational client privacy, retrieval-level sender privacy, and the raw-center leakage trap
  land in `CslibFrontier.Crypto.Protocols.UnbalancedFuzzyPSI`.

## Main definitions

* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.cellBase`, `.coverCell`, `.ballBit`, `.fuzzyMatch`:
  grid-cell origin, selector-indexed cover cells, exact ball-membership bit, and ideal output.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.colorFiber`, `.partitionDB`, `.UFPSIParams`,
  `.spatialPartitionDB`: public protocol parameters and spatial-hash partitioned database.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.cubeList`, `.clientKeys`, `.keysOfColor`,
  `.slotRound`, `.slotColor`, `.repeatCPIR`, `.repeatDB`, `.scheduleIdx`, `.slotKey`: padded
  `R`-round batch PIR schedule over `R * P` slots.

## Main results

* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.image_coverCell_eq_cellCoverLinf`,
  `.exists_coverCell_eq_gridCell`, `.card_image_coverCell_le`: equivalence between selector-indexed
  cover cells and `StructureAwarePSI.cellCoverLinf`.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.image_fuzzyMatch`,
  `.ballBit_eq_decide_mem_fuzzyMatch`: ideal output characterization.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.mem_clientKeys_iff`, `.length_clientKeys_le`,
  `.mem_keysOfColor_iff`, `.length_keysOfColor_le`, `.sum_slotColor`: key count and per-partition
  load bounds (`≤ n * 2 ^ d`).
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.scheduleIdx_val_of_slotKey`,
  `.scheduleIdx_eq_dummy`, `.scheduleIdx_cases`, `.exists_slotKey_of_mem`: mandatory dummy padding
  and completeness of the `R`-round schedule when no partition is overloaded.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [S. Meng, X. Wang, X. Zhou, and B. Liang, *Unbalanced Fuzzy Private Set Intersection for `L_∞`
  Distance: Achieving Sublinear Communication with Large Set Size*][MengWangZhouLiang2026],
  USENIX Security 2026.
* [G. Garimella, M. Rosulek, and J. Singh, *Structure-Aware Private Set Intersection, with
  Applications to Fuzzy Matching*][GarimellaRosulekSingh2022], CRYPTO 2022, pp. 323–352.
-/

public section

namespace Cslib.Crypto.Protocols.UnbalancedFuzzyPSI

open Cslib Cslib.Crypto.Protocols.PIR.Computational Cslib.Crypto.Protocols.StructureAwarePSI
open scoped BigOperators

/-! ### 1. Cover-Cell Parameterization and Ideal Functionality -/

section Geometry

variable {d N : ℕ}

/-- Lower corner `(2 * δ + 1) • g` of the width-`(2 * δ + 1)` grid cell `g`. -/
@[expose] def cellBase (δ : ℕ) (g : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ((2 * δ + 1 : ℕ) : ℤ) * g i

/-- Selector-indexed cover cell of `y` for `s : Fin d → Bool`: coordinate `i` picks the grid cell
of `y i + δ` if `s i` and `y i - δ` otherwise. -/
@[expose] def coverCell (δ : ℕ) (y : Fin d → ℤ) (s : Fin d → Bool) : Fin d → ℤ :=
  fun i => (if s i then y i + δ else y i - δ) / ((2 * δ + 1 : ℕ) : ℤ)

/-- Every selector-indexed `coverCell δ y s` lies in `StructureAwarePSI.cellCoverLinf δ y`. -/
theorem coverCell_mem_cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) (s : Fin d → Bool) :
    coverCell δ y s ∈ cellCoverLinf δ y := by
  rw [mem_cellCoverLinf_iff]
  intro i
  cases h : s i <;> simp [coverCell, h]

/-- The image of `coverCell δ y` over all `s : Fin d → Bool` equals `cellCoverLinf δ y`. -/
theorem image_coverCell_eq_cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) :
    Finset.univ.image (coverCell δ y) = cellCoverLinf δ y := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_cellCoverLinf_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact mem_cellCoverLinf_iff.mp (coverCell_mem_cellCoverLinf δ y s)
  · intro hz
    refine ⟨fun i => decide (z i = (y i + δ) / ((2 * δ + 1 : ℕ) : ℤ)), funext fun i => ?_⟩
    by_cases h : z i = (y i + δ) / ((2 * δ + 1 : ℕ) : ℤ)
    · simp [coverCell, h]
    · simp only [coverCell, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ((hz i).resolve_right h).symm

/-- **Spatial cover completeness**: if `distLinf x y ≤ δ`, then `gridCell δ x` equals
`coverCell δ y s` for some selector `s : Fin d → Bool`. -/
theorem exists_coverCell_eq_gridCell {δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    ∃ s, coverCell δ y s = gridCell δ x := by
  have hmem := mem_cellCoverLinf_of_distLinf_le h
  rw [← image_coverCell_eq_cellCoverLinf] at hmem
  simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hmem

/-- **Spatial cover size bound**: every query point has at most `2 ^ d` distinct cover cells. -/
theorem card_image_coverCell_le (δ : ℕ) (y : Fin d → ℤ) :
    (Finset.univ.image (coverCell δ y)).card ≤ 2 ^ d := by
  rw [image_coverCell_eq_cellCoverLinf]
  exact card_cellCoverLinf_le δ y

/-- Exact `L_∞` ball-membership bit of `z` against the server set `X`. -/
@[expose] def ballBit (δ : ℕ) (X : Fin N → Fin d → ℤ) (z : Fin d → ℤ) : Bool :=
  decide (∃ i, distLinf z (X i) ≤ δ)

/-- Ideal unbalanced fuzzy-PSI output: indices of client points within `L_∞` distance `δ` of some
server center. -/
@[expose] def fuzzyMatch {n : ℕ} (δ : ℕ) (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) :
    Finset (Fin n) :=
  Finset.univ.filter fun b => ∃ i, distLinf (Y b) (X i) ≤ δ

/-- The matched client points are exactly `{y ∈ Y | ∃ i, distLinf y (X i) ≤ δ}`. -/
theorem image_fuzzyMatch {n : ℕ} (δ : ℕ) (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) :
    (fuzzyMatch δ X Y).image Y =
      (Finset.univ.image Y).filter fun y => ∃ i, distLinf y (X i) ≤ δ := by
  ext y
  simp only [fuzzyMatch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, hb⟩
  · rintro ⟨⟨b, rfl⟩, hb⟩
    exact ⟨b, hb, rfl⟩

/-- The ball bit of a client point is the indicator of membership in `fuzzyMatch`. -/
theorem ballBit_eq_decide_mem_fuzzyMatch {n : ℕ} (δ : ℕ) (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (b : Fin n) :
    ballBit δ X (Y b) = decide (b ∈ fuzzyMatch δ X Y) := by
  simp [ballBit, fuzzyMatch]

end Geometry

/-! ### 2. Spatial-Hash Partitioned Database -/

/-- Fiber of keys assigned to partition `c : Fin P` under `color : K → Fin P`. -/
abbrev colorFiber {P : ℕ} {K : Type} (color : K → Fin P) (c : Fin P) : Type :=
  {k : K // color k = c}

/-- Split a flat table `D : K → β` across `P` partitions along `color : K → Fin P`. -/
@[expose] def partitionDB {P : ℕ} {K β : Type} (color : K → Fin P) (D : K → β) :
    PartitionedDB P (colorFiber color) β :=
  fun _ x => D x.val

/-- Public parameters of the unbalanced fuzzy-PSI protocol over a PIR key space `K`: radius `δ`,
batch round count `R`, key encoder `key g o` of a `(grid cell, in-cell offset)` pair with decoders
`cell`/`offset`, spatial hash `cellColor` of grid cells into `P` partitions, and one public dummy
key per partition. -/
structure UFPSIParams (d P : ℕ) (K : Type) where
  /-- `L_∞` matching radius. -/
  δ : ℕ
  /-- Number of batch rounds; each round queries every partition exactly once. -/
  R : ℕ
  /-- Encoding of a `(grid cell, offset)` pair as a PIR key. -/
  key : (Fin d → ℤ) → (Fin d → ℤ) → K
  /-- Grid-cell component of a PIR key. -/
  cell : K → Fin d → ℤ
  /-- Offset component of a PIR key, relative to `cellBase δ (cell k)`. -/
  offset : K → Fin d → ℤ
  /-- Spatial hash of grid cells into the `P` partitions. -/
  cellColor : (Fin d → ℤ) → Fin P
  /-- Public dummy key for every partition, queried on partitions without a real query. -/
  dummy : (c : Fin P) → {k : K // cellColor (cell k) = c}

namespace UFPSIParams

variable {d P : ℕ} {K : Type} (pp : UFPSIParams d P K)

/-- Partition of a PIR key: the spatial hash of its grid cell. -/
@[expose] def color : K → Fin P := fun k => pp.cellColor (pp.cell k)

/-- Lattice point `cellBase δ (cell k) + offset k` addressed by a PIR key. -/
@[expose] def point (k : K) : Fin d → ℤ := cellBase pp.δ (pp.cell k) + pp.offset k

/-- PIR key queried by the client for point `y` in its cover cell `coverCell δ y s`. -/
@[expose] def queryKey (y : Fin d → ℤ) (s : Fin d → Bool) : K :=
  pp.key (coverCell pp.δ y s) (y - cellBase pp.δ (coverCell pp.δ y s))

/-- The key encoding faithfully represents every `(cover cell, offset)` pair queried for `Y`. -/
@[expose] def IsFaithfulOn {n : ℕ} (Y : Fin n → Fin d → ℤ) : Prop :=
  ∀ b s, pp.cell (pp.queryKey (Y b) s) = coverCell pp.δ (Y b) s ∧
    pp.offset (pp.queryKey (Y b) s) = Y b - cellBase pp.δ (coverCell pp.δ (Y b) s)

/-- On faithful keys, the addressed lattice point is the queried client point. -/
theorem point_queryKey {n : ℕ} {Y : Fin n → Fin d → ℤ} (h : pp.IsFaithfulOn Y) (b : Fin n)
    (s : Fin d → Bool) : pp.point (pp.queryKey (Y b) s) = Y b := by
  rw [point, (h b s).1, (h b s).2, add_sub_cancel]

/-- **Cell-level query structure**: if `Y b` is within `δ` of a server center `x`, one of the
client's `2 ^ d` cover queries addresses `gridCell δ x`. -/
theorem exists_queryKey_cell_eq_gridCell {n : ℕ} {Y : Fin n → Fin d → ℤ} (h : pp.IsFaithfulOn Y)
    {b : Fin n} {x : Fin d → ℤ} (hx : distLinf x (Y b) ≤ pp.δ) :
    ∃ s, pp.cell (pp.queryKey (Y b) s) = gridCell pp.δ x := by
  obtain ⟨s, hs⟩ := exists_coverCell_eq_gridCell hx
  exact ⟨s, (h b s).1.trans hs⟩

/-- On faithful keys, the partition of a query is the spatial hash of its cover cell. -/
theorem color_queryKey {n : ℕ} {Y : Fin n → Fin d → ℤ} (h : pp.IsFaithfulOn Y) (b : Fin n)
    (s : Fin d → Bool) : pp.color (pp.queryKey (Y b) s) = pp.cellColor (coverCell pp.δ (Y b) s) :=
  by rw [color, (h b s).1]

/-- Public dummy key of partition `c`, typed as an element of `colorFiber pp.color c`. -/
@[expose] def dummyKey (c : Fin P) : colorFiber pp.color c := pp.dummy c

/-- Exact ball-membership payload: key `k = (g, offset)` stores
`decide (∃ i, distLinf (cellBase δ g + offset) (X i) ≤ δ)` (never a raw center). -/
@[expose] def ballBitDB {N : ℕ} (X : Fin N → Fin d → ℤ) : K → Bool :=
  fun k => ballBit pp.δ X (pp.point k)

end UFPSIParams

section Partitioned

variable {d P : ℕ} {K : Type}

/-- Spatial-hash partitioned server database: `ballBitDB` split across `P` partitions along
`color = cellColor ∘ cell`. -/
@[expose] def spatialPartitionDB (pp : UFPSIParams d P K) {N : ℕ} (X : Fin N → Fin d → ℤ) :
    PartitionedDB P (colorFiber pp.color) Bool :=
  partitionDB pp.color (pp.ballBitDB X)

/-! ### 3. Round Schedule with Mandatory Dummy Padding -/

/-- Explicit enumeration of all `2 ^ d` Boolean selectors `Fin d → Bool`. -/
@[expose] def cubeList : (d : ℕ) → List (Fin d → Bool)
  | 0 => [Fin.elim0]
  | d + 1 => (cubeList d).flatMap fun s => [Fin.cons false s, Fin.cons true s]

private theorem mem_cubeList : ∀ {d : ℕ} (s : Fin d → Bool), s ∈ cubeList d
  | 0, s => by
    simp only [cubeList, List.mem_singleton]
    funext i
    exact i.elim0
  | d + 1, s => by
    simp only [cubeList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail s, mem_cubeList _, ?_⟩
    rw [← Fin.cons_self_tail s]
    cases s 0 <;> simp

private theorem length_cubeList : ∀ d : ℕ, (cubeList d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    rw [cubeList, List.length_flatMap, pow_succ, ← length_cubeList d]
    induction cubeList d with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.length_cons, List.length_nil, List.sum_cons] at ih ⊢
      omega

variable [DecidableEq K]

/-- Deduplicated PIR keys queried by the client: one key per client point and cover selector. -/
@[expose] def clientKeys (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) : List K :=
  ((List.finRange n).flatMap fun b => (cubeList d).map (pp.queryKey (Y b))).dedup

/-- Membership characterization for `clientKeys`. -/
theorem mem_clientKeys_iff (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) (k : K) :
    k ∈ clientKeys pp Y ↔ ∃ b s, pp.queryKey (Y b) s = k := by
  simp only [clientKeys, List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map]
  exact exists_congr fun b => ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, mem_cubeList s, h⟩⟩

/-- The client issues at most `n * 2 ^ d` distinct PIR keys. -/
theorem length_clientKeys_le (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) :
    (clientKeys pp Y).length ≤ n * 2 ^ d := by
  refine (List.dedup_sublist _).length_le.trans_eq ?_
  simp [List.length_flatMap, length_cubeList]

/-- Client keys falling into partition `c`, in schedule order. -/
@[expose] def keysOfColor (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) (c : Fin P) :
    List (colorFiber pp.color c) :=
  (clientKeys pp Y).filterMap fun k => if h : pp.color k = c then some ⟨k, h⟩ else none

/-- Membership characterization for `keysOfColor`. -/
theorem mem_keysOfColor_iff (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    {c : Fin P} (x : colorFiber pp.color c) :
    x ∈ keysOfColor pp Y c ↔ x.val ∈ clientKeys pp Y := by
  simp only [keysOfColor, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hx⟩
    split_ifs at hx with h
    cases hx
    exact hk
  · intro hx
    exact ⟨x.val, hx, by simp [x.property]⟩

/-- Every partition receives at most `n * 2 ^ d` real queries, so `R = n * 2 ^ d` rounds always
suffice. -/
theorem length_keysOfColor_le (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (c : Fin P) : (keysOfColor pp Y c).length ≤ n * 2 ^ d :=
  (List.length_filterMap_le _ _).trans (length_clientKeys_le pp Y)

end Partitioned

/-- Round index of batch slot `j : Fin (R * P)`. -/
@[expose] def slotRound {R P : ℕ} (j : Fin (R * P)) : Fin R := (finProdFinEquiv.symm j).1

/-- Partition index of batch slot `j : Fin (R * P)`. -/
@[expose] def slotColor {R P : ℕ} (j : Fin (R * P)) : Fin P := (finProdFinEquiv.symm j).2

/-- Summing a per-partition quantity over all `R * P` slots gives `R` copies of its sum. -/
theorem sum_slotColor {R P : ℕ} (f : Fin P → ℕ) :
    ∑ j : Fin (R * P), f (slotColor j) = R * ∑ c, f c := by
  rw [← finProdFinEquiv.sum_comp]
  simp [slotColor, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]

private theorem slotRound_slotColor_mk {R P : ℕ} (r : Fin R) (c : Fin P) :
    slotRound (finProdFinEquiv (r, c)) = r ∧ slotColor (finProdFinEquiv (r, c)) = c := by
  simp [slotRound, slotColor]

/-- `R`-round repetition of a partitioned cPIR scheme over `R * P` slots. -/
@[expose] def repeatCPIR {P : ℕ} {ι : Fin P → Type} {β : Type} (S : PartitionedCPIR P ι β)
    (R : ℕ) : PartitionedCPIR (R * P) (fun j => ι (slotColor j)) β :=
  ⟨fun j => S.proto (slotColor j)⟩

/-- `R`-round repetition of a partitioned database. -/
@[expose] def repeatDB {P : ℕ} {ι : Fin P → Type} {β : Type} (D : PartitionedDB P ι β) (R : ℕ) :
    PartitionedDB (R * P) (fun j => ι (slotColor j)) β :=
  fun j => D (slotColor j)

section Schedule

variable {d P : ℕ} {K : Type} [DecidableEq K]

/-- Batch index of slot `j`: the `slotRound j`-th real key of partition `slotColor j`, or the
public dummy key when that partition has fewer real keys (mandatory dummy padding). -/
@[expose] def scheduleIdx (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) :
    (j : Fin (pp.R * P)) → colorFiber pp.color (slotColor j) :=
  fun j =>
    ((keysOfColor pp Y (slotColor j))[(slotRound j : ℕ)]?).getD (pp.dummyKey (slotColor j))

/-- The real key (if any) carried by slot `j`; `none` marks a dummy slot. -/
@[expose] def slotKey (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (j : Fin (pp.R * P)) : Option K :=
  ((keysOfColor pp Y (slotColor j))[(slotRound j : ℕ)]?).map Subtype.val

/-- A real slot queries its assigned real key. -/
theorem scheduleIdx_val_of_slotKey (pp : UFPSIParams d P K) {n : ℕ} {Y : Fin n → Fin d → ℤ}
    {j : Fin (pp.R * P)} {k : K} (h : slotKey pp Y j = some k) : (scheduleIdx pp Y j).val = k := by
  simp only [slotKey, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  simp [scheduleIdx, hx]

/-- **Dummy padding**: a slot beyond the real load of its partition queries the dummy key. -/
theorem scheduleIdx_eq_dummy (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (j : Fin (pp.R * P)) (h : (keysOfColor pp Y (slotColor j)).length ≤ slotRound j) :
    scheduleIdx pp Y j = pp.dummyKey (slotColor j) := by
  simp [scheduleIdx, List.getElem?_eq_none h]

/-- Every scheduled slot is either a dummy slot or a real slot carrying a client key. -/
theorem scheduleIdx_cases (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (j : Fin (pp.R * P)) :
    scheduleIdx pp Y j = pp.dummyKey (slotColor j) ∨
      (scheduleIdx pp Y j).val ∈ clientKeys pp Y := by
  rcases h : (keysOfColor pp Y (slotColor j))[(slotRound j : ℕ)]? with _ | x
  · left
    simp [scheduleIdx, h]
  · right
    simp only [scheduleIdx, h]
    exact (mem_keysOfColor_iff pp Y x).mp (List.mem_of_getElem? h)

private theorem slotKey_mk (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) (r : Fin pp.R)
    (c : Fin P) :
    slotKey pp Y (finProdFinEquiv (r, c)) = ((keysOfColor pp Y c)[(r : ℕ)]?).map Subtype.val := by
  obtain ⟨h1, h2⟩ := slotRound_slotColor_mk r c
  unfold slotKey
  rw [h1, h2]

/-- If no partition is overloaded (`≤ R` real keys each), every client key occupies a slot. -/
theorem exists_slotKey_of_mem (pp : UFPSIParams d P K) {n : ℕ} {Y : Fin n → Fin d → ℤ}
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) {k : K} (hk : k ∈ clientKeys pp Y) :
    ∃ j, slotKey pp Y j = some k := by
  have hmem : (⟨k, rfl⟩ : colorFiber pp.color (pp.color k)) ∈ keysOfColor pp Y (pp.color k) :=
    (mem_keysOfColor_iff pp Y _).mpr hk
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  refine ⟨finProdFinEquiv (⟨r, hr.trans_le (hload _)⟩, pp.color k), ?_⟩
  rw [slotKey_mk, List.getElem?_eq_getElem hr, hget]
  rfl

end Schedule

/-! ### 4. Concrete Non-Vacuity Witness -/

private structure WKey where
  c0 : Fin 2
  c1 : Fin 2
  o0 : Fin 4
  o1 : Fin 4
  deriving DecidableEq

private def wCellColor (g : Fin 2 → ℤ) : Fin 4 :=
  ⟨(2 * g 0 + g 1).toNat % 4, Nat.mod_lt _ (by decide)⟩

private def wCell (k : WKey) : Fin 2 → ℤ := ![(k.c0 : ℤ), (k.c1 : ℤ)]

private def wDummyKey (c : Fin 4) : WKey where
  c0 := ⟨c.val / 2, by have := c.isLt; omega⟩
  c1 := ⟨c.val % 2, by have := c.isLt; omega⟩
  o0 := 3
  o1 := 3

private theorem wDummyKey_color : ∀ c, wCellColor (wCell (wDummyKey c)) = c := by decide

private def wParams : UFPSIParams 2 4 WKey where
  δ := 1
  R := 1
  key g o :=
    ⟨⟨(g 0).toNat % 2, Nat.mod_lt _ (by decide)⟩, ⟨(g 1).toNat % 2, Nat.mod_lt _ (by decide)⟩,
      ⟨(o 0 + 1).toNat % 4, Nat.mod_lt _ (by decide)⟩,
      ⟨(o 1 + 1).toNat % 4, Nat.mod_lt _ (by decide)⟩⟩
  cell := wCell
  offset k := ![(k.o0 : ℤ) - 1, (k.o1 : ℤ) - 1]
  cellColor := wCellColor
  dummy c := ⟨wDummyKey c, wDummyKey_color c⟩

/- Concrete witness (`d = 2, δ = 1, P = 4, R = 1`) on `2δ`-separated `X`:
checks `fuzzyMatch` for `(1,1)` (`{0}`) and `(2,2)` (`∅`), faithfulness on both, dummy padding on
partitions `1, 2, 3` for `(1,1)`, full 4-partition load for `(2,2)`, and direct slot assignment for
every key of `(2,2)`. -/
private example :
    let X : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![4, 4], ![0, 8], ![8, 0]]
    let yIn : Fin 1 → Fin 2 → ℤ := ![![1, 1]]
    let yOut : Fin 1 → Fin 2 → ℤ := ![![2, 2]]
    IsSeparated 1 X ∧ fuzzyMatch 1 X yIn = {0} ∧ fuzzyMatch 1 X yOut = ∅ ∧
      wParams.IsFaithfulOn yIn ∧ wParams.IsFaithfulOn yOut ∧
      (keysOfColor wParams yIn 0).length = 1 ∧
      (∀ j : Fin (wParams.R * 4), slotColor j ≠ 0 →
        scheduleIdx wParams yIn j = wParams.dummyKey (slotColor j)) ∧
      (∀ c, (keysOfColor wParams yOut c).length = 1) ∧
      (∀ k ∈ clientKeys wParams yOut, ∃ j, slotKey wParams yOut j = some k) := by
  intro X yIn yOut
  have hsep : IsSeparated 1 X := by
    unfold IsSeparated
    decide
  have hfaithIn : wParams.IsFaithfulOn yIn := by
    unfold UFPSIParams.IsFaithfulOn
    decide
  have hfaithOut : wParams.IsFaithfulOn yOut := by
    unfold UFPSIParams.IsFaithfulOn
    decide
  exact ⟨hsep, by decide, by decide, hfaithIn, hfaithOut, by decide, by decide, by decide,
    by decide⟩

end Cslib.Crypto.Protocols.UnbalancedFuzzyPSI
