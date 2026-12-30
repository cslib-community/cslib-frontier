/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace
public import CslibFrontier.DataStructure.Dictionary.DynamicMatching
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import CslibFrontier.DataStructure.Succinct.RelocCompile
public import CslibFrontier.DataStructure.Succinct.RelocOp
public import CslibFrontier.DataStructure.Succinct.TailedSpace
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Tactic.NormNum

/-!
# Tail-Free `B`-Way Resizable Address-Space Adapter

This module formalizes the state-transition refinement, zero-redundancy storage mapping, and
backing-space access and resize counts of the tail-free `B`-way adapter of Tianxiao Li, Jingxun
Liang, Huacheng Yu, and Renfei Zhou ([LiLiangYuZhou2024, Section 3.3, Lemma 3.6];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 10–11 / printed pp. 9–10).

Given `B` resizable branch address spaces of fixed cell width `c` and lengths `lens : Fin B → ℕ`
with total length `L := ∑ j, lens j ≤ Lm`, a predetermined dynamic-matching scheme
`sc : DynamicMatching.Scheme (B * Lm) Lm` maps the active branch coordinates `(i, j)` (encoded in
`Fin (B * Lm)` via `finProdFinEquiv`) injectively into the `L` slots `[0, L)` of a single resizable
backing `AddressSpace` of width `c`, with `lens` maintained externally at zero access and resize
charge (`ExtLenBackingSpec c B Lm`).

## Scope and formal-setting notes

This module covers the semantic simulation and `PFunctor.FreeM` backing-space operation-count part
of [LiLiangYuZhou2024, Lemma 3.6] as an intermediate step toward `#5349`. Pure Lean computation in
`MultiAdapter.methods` continuations is uncharged; Word-RAM lookup-table layout, machine-step
bounds, and table-precomputation space and time (the second and third sentences of Lemma 3.6
(its second paragraph)) are not proved here.

Compared with the paper's prose:

* Branches and cell indices are `0`-based, and cell width `c` is arbitrary (including `c = 0` and
  `c = 1`, with `Lm` unconstrained by `2 ^ c`).
* A finite total capacity `Lm` (`∑ j, lens j ≤ Lm`) is fixed up front for the simulation and
  access-count statements (matching Section 3.1's finite-universe setup; Lemma 3.6 introduces
  `L_max` in its second sentence).
* Single-cell accesses are masked read-modify-writes (`rmw`), subsuming reads (`mask = 0`,
  `BranchBankOp.read`) and full-cell writes (`mask = 2 ^ c - 1`, `BranchBankOp.write`).
* On `grow`, the backing space grows to `L + 1`, executes `emitRelocPure` at `n' = L + 1`
  (resolving relocation cycles with one temporary register), and zeroes the newly assigned slot.
  On `shrink`, `emitRelocPure` runs at `n' = L` *before* shrinking the backing space to `L - 1`,
  so slot `L - 1` is never read after release.
* Expected resize-access bounds use `Nat.clog 2 (max L 2)` so `L ∈ {0, 1}` is well-behaved, and
  exclude the single backing `grow` or `shrink` operation (counted separately by `resizeCharge`).
* `ExtLenBackingState` and `ExtLenBackingOp` use named fields and constructors rather than
  `Cslib.DataStructure.product` to keep metadata projections explicit.

## Main definitions

* `Cslib.DataStructure.Succinct.BranchBankOp`, `BranchBankOp.Result`, `BranchBankOp.read`,
  `BranchBankOp.write`, `branchBankStep`, `branchBankValid`, `BranchBankSpec`: `B`-branch
  resizable address-space specification of cell width `c` and total capacity `Lm`.
* `Cslib.DataStructure.Succinct.ExtLenBackingState`, `ExtLenBackingOp`, `ExtLenBackingOp.Result`,
  `extLenBackingStep`, `extLenBackingValid`, `ExtLenBackingSpec`: single resizable backing address
  space paired with externally stored branch lengths `Fin B → ℕ`.
* `Cslib.DataStructure.Succinct.MultiAdapter.accessCharge`, `MultiAdapter.resizeCharge`,
  `MultiAdapter.opAccesses`, `MultiAdapter.opResizes`: backing-space access and resize charges.
* `Cslib.DataStructure.Succinct.MultiAdapter.activeBalls`, `MultiAdapter.activeBins`,
  `MultiAdapter.slotOf`: active ball and bin sets and totalized canonical slot assignment.
* `Cslib.DataStructure.Succinct.MultiAdapter.relocTarget`, `MultiAdapter.growSchedule`,
  `MultiAdapter.shrinkSchedule`, `MultiAdapter.growAccesses`, `MultiAdapter.shrinkAccesses`:
  relocation target map, compiled `emitRelocPure` schedules, and exact resize access counts.
* `Cslib.DataStructure.Succinct.MultiAdapter.Inv`, `MultiAdapter.abs`, `MultiAdapter.methods`,
  `MultiAdapter.refinement`: representation invariant, abstraction function, method bodies, and
  `Refinement (BranchBankSpec c B Lm) (ExtLenBackingSpec c B Lm)`.

## Main results

* `MultiAdapter.card_activeBalls`, `MultiAdapter.card_activeBins`, `MultiAdapter.slotOf_lt`,
  `MultiAdapter.matchOptOn_eq_some_slotOf`, `MultiAdapter.slotOf_injective`: active-set
  cardinalities and canonical slot-map range and injectivity.
* `MultiAdapter.relocTarget_le`, `MultiAdapter.relocTarget_eq_of_surviving`,
  `MultiAdapter.relocTarget_eq_zero_of_forall_ne`, `MultiAdapter.card_relocTarget_ne_zero_le`,
  `MultiAdapter.evalRelocOps_relocTarget_surviving`: relocation target characterization, movement
  count bound, and surviving-cell preservation under `emitRelocPure`.
* `MultiAdapter.growSchedule_len_le`, `MultiAdapter.shrinkSchedule_len_le`,
  `MultiAdapter.growSchedule_code_lt`, `MultiAdapter.shrinkSchedule_code_lt`,
  `MultiAdapter.growSchedule_len_le_rounds`, `MultiAdapter.shrinkSchedule_len_le_rounds`,
  `MultiAdapter.growAccesses_le_rounds`, `MultiAdapter.shrinkAccesses_le_rounds`: deterministic
  worst-case, instruction-encoding, and round-count bounds on relocation schedules and accesses.
* `MultiAdapter.expect_grow_accesses_le`, `MultiAdapter.expect_shrink_accesses_le`: expected
  backing-space cell-access bounds `≤ 73 * ⌈log₂ (max L 2)⌉` on `grow` and
  `≤ 72 * ⌈log₂ (max L 2)⌉` on `shrink` under `schemePMF (B * Lm) Lm`, excluding the single resize.
* `MultiAdapter.inv_empty`, `MultiAdapter.abs_empty`, `MultiAdapter.abs_bounded`,
  `MultiAdapter.bitSpace_eq_sum`, `MultiAdapter.abs_grow_eq`, `MultiAdapter.abs_shrink_eq`,
  `MultiAdapter.abs_rmw_eq`: empty-state initialization, boundedness, zero-redundancy bit-space
  equality, and abstraction preservation across `grow`, `shrink`, and `rmw` operations.
* `MultiAdapter.totalCost_accessCharge`, `MultiAdapter.totalCost_resizeCharge`,
  `MultiAdapter.totalCost_calls`, `MultiAdapter.shrink_notMem_clientHistory_grow`,
  `MultiAdapter.grow_notMem_clientHistory_shrink`, `MultiAdapter.refinement_access_amortized`,
  `MultiAdapter.refinement_resize_amortized`, `MultiAdapter.refinement_calls_amortized`: exact
  operation counts, resize-direction guarantees, and zero-potential `Refinement.Amortized`
  certificates.

## Implementation notes

* `MultiAdapter.mem_activeBalls_iff`, `MultiAdapter.mem_activeBins_iff`,
  `MultiAdapter.finProdFinEquiv_mem_activeBalls_iff`, `MultiAdapter.activeBins_succ`,
  `MultiAdapter.activeBins_pred`: membership characterizations and step-wise insert/erase
  identities for `activeBalls` and `activeBins`.
* `MultiAdapter.slotOf_eq_of_matchOptOn`, `MultiAdapter.slotOf_eq_zero_of_not_lt`: totalized
  projection equations for `slotOf` on active and inactive offsets.
* `MultiAdapter.clientHistory_rmw`, `MultiAdapter.clientHistory_len`: exact backing-operation
  histories for single-cell `rmw` and branch `len` queries.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

open Cslib.WordRAM (AddressSpace AddressSpaceStore Fits fits_zero)
open Cslib.ForMathlib.Finset (sum_update_succ sum_update_pred)
open Cslib.DataStructure.Dictionary.DynamicMatching
  (Scheme schemePMF matchOptOn roundsOn relocDist matchOptOn_mem_bins matchOptOn_isSome_iff
   matchOptOn_injective relocDist_insert_pair_le relocDist_delete_pair_le
   expect_le_of_le_add_mul_roundsOn)
open scoped BigOperators

/-! ## Branch-bank and external-length backing specifications -/

/-- Operations on a bank of `B` resizable, tail-free branch address spaces. -/
inductive BranchBankOp (B : ℕ) : Type
  /-- Masked read-modify-write on cell `idx` of `branch`, returning the previous cell value. -/
  | rmw (branch : Fin B) (idx mask val : ℕ)
  /-- Query the current allocated length of `branch`. -/
  | len (branch : Fin B)
  /-- Append one zero-initialized cell to `branch`, returning its previous length. -/
  | grow (branch : Fin B)
  /-- Remove the last cell of `branch`, clearing the released slot to `0`. -/
  | shrink (branch : Fin B)
  deriving DecidableEq, Repr

/-- Observation type of each `BranchBankOp`: `Unit` for `shrink`, `ℕ` otherwise. -/
abbrev BranchBankOp.Result {B : ℕ} : BranchBankOp B → Type
  | .rmw _ _ _ _ | .len _ | .grow _ => ℕ
  | .shrink _ => Unit

/-- Read cell `idx` of `branch` as a masked read-modify-write with mask `0`. -/
abbrev BranchBankOp.read {B : ℕ} (branch : Fin B) (idx : ℕ) : BranchBankOp B :=
  .rmw branch idx 0 0

/-- Overwrite cell `idx` of `branch` with `val` at cell width `c` using full mask `2 ^ c - 1`. -/
abbrev BranchBankOp.write {B : ℕ} (c : ℕ) (branch : Fin B) (idx val : ℕ) : BranchBankOp B :=
  .rmw branch idx (2 ^ c - 1) val

/-- Total transition function for `BranchBankSpec`. Mutating operations delegate to
`AddressSpace.write?`, `AddressSpace.push?`, and `AddressSpace.pop?`, leaving the branch unchanged
if the partial operation returns `none` (never exercised on admissible steps from bounded
width-`c` branches). -/
@[expose] def branchBankStep {B : ℕ} (s : AddressSpaceStore (Fin B)) :
    (o : BranchBankOp B) → AddressSpaceStore (Fin B) × o.Result
  | .rmw i j mask val =>
    let old := (s i).mem j
    (Function.update s i (((s i).write? j (maskUpdate old mask val)).getD (s i)), old)
  | .len i => (s, (s i).frontier)
  | .grow i => (Function.update s i (((s i).push? 0).getD (s i)), (s i).frontier)
  | .shrink i => (Function.update s i ((s i).pop?.getD (s i)), ())

/-- Admissibility of a `BranchBankOp` at cell width `c` and total capacity `Lm`. -/
@[expose] def branchBankValid {B : ℕ} (c Lm : ℕ) (s : AddressSpaceStore (Fin B)) :
    BranchBankOp B → Prop
  | .rmw i j mask val => j < (s i).frontier ∧ Fits c mask ∧ Fits c val
  | .len _ => True
  | .grow _ => ∑ k, (s k).frontier < Lm
  | .shrink i => 1 ≤ (s i).frontier

/-- Deterministic state-transition specification of `B` resizable branch address spaces of cell
width `c` sharing a total allocated capacity `Lm`. Callers maintain `(s i).width = c` and
`s.Bounded` as a state invariant (guaranteed for `MultiAdapter.abs` under `MultiAdapter.Inv`). -/
abbrev BranchBankSpec (c B Lm : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := AddressSpaceStore (Fin B)) (Op := BranchBankOp B)
    (Result := BranchBankOp.Result) branchBankStep (branchBankValid c Lm)

/-- Single resizable backing address space paired with an externally maintained vector of `B`
branch lengths. -/
@[ext]
structure ExtLenBackingState (B : ℕ) where
  /-- Single resizable backing address space holding the concatenated branch cells. -/
  mem : AddressSpace
  /-- Externally maintained branch-length vector. -/
  lens : Fin B → ℕ

/-- Operations on `ExtLenBackingSpec`: cell-level `rmw`, single-cell `grow`/`shrink`, and free
external branch-length metadata access (`readLens`, `setLens`). -/
inductive ExtLenBackingOp (B : ℕ) : Type
  /-- Masked read-modify-write on backing slot `addr`, returning the previous cell value. -/
  | rmw (addr mask val : ℕ)
  /-- Append one zero-initialized cell to the backing space, returning its previous frontier. -/
  | grow
  /-- Remove the last cell of the backing space, clearing the released slot to `0`. -/
  | shrink
  /-- Read the externally maintained branch-length vector. -/
  | readLens
  /-- Replace the externally maintained branch-length vector. -/
  | setLens (lens : Fin B → ℕ)

/-- Observation type of each `ExtLenBackingOp`. -/
abbrev ExtLenBackingOp.Result {B : ℕ} : ExtLenBackingOp B → Type
  | .rmw _ _ _ | .grow => ℕ
  | .shrink | .setLens _ => Unit
  | .readLens => Fin B → ℕ

/-- Total transition function for `ExtLenBackingSpec`, delegating backing-space mutations to
`AddressSpace.write?`, `AddressSpace.push?`, and `AddressSpace.pop?` with an unchanged fallback
when the partial operation returns `none`. -/
@[expose] def extLenBackingStep {B : ℕ} (s : ExtLenBackingState B) :
    (o : ExtLenBackingOp B) → ExtLenBackingState B × o.Result
  | .rmw addr mask val =>
    let old := s.mem.mem addr
    (⟨(s.mem.write? addr (maskUpdate old mask val)).getD s.mem, s.lens⟩, old)
  | .grow => (⟨(s.mem.push? 0).getD s.mem, s.lens⟩, s.mem.frontier)
  | .shrink => (⟨s.mem.pop?.getD s.mem, s.lens⟩, ())
  | .readLens => (s, s.lens)
  | .setLens lens' => (⟨s.mem, lens'⟩, ())

/-- Admissibility of an `ExtLenBackingOp` at cell width `c` and total capacity `Lm`. -/
@[expose] def extLenBackingValid {B : ℕ} (c Lm : ℕ) (s : ExtLenBackingState B) :
    ExtLenBackingOp B → Prop
  | .rmw addr mask val => addr < s.mem.frontier ∧ Fits c mask ∧ Fits c val
  | .grow => s.mem.frontier < Lm
  | .shrink => 1 ≤ s.mem.frontier
  | .readLens => True
  | .setLens lens' => ∑ k, lens' k ≤ Lm

/-- Deterministic state-transition specification of a single resizable backing address space of
cell width `c` and capacity `Lm` together with externally stored branch lengths `Fin B → ℕ`. As
with `AddressSpace`, calling `rmw` on a state with `width ≠ c` or `¬ Bounded` leaves the state
unchanged via `.getD` (prevented by `Inv`). -/
abbrev ExtLenBackingSpec (c B Lm : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := ExtLenBackingState B) (Op := ExtLenBackingOp B)
    (Result := ExtLenBackingOp.Result) extLenBackingStep (extLenBackingValid c Lm)

namespace MultiAdapter

/-! ## Backing-space charges -/

/-- Charge counting backing-space cell accesses: `1` per `rmw`, `0` for resizes and external
branch-length metadata operations. -/
@[expose] def accessCharge {B : ℕ} (_ : ExtLenBackingState B) : ExtLenBackingOp B → ℕ
  | .rmw _ _ _ => 1
  | .grow | .shrink | .readLens | .setLens _ => 0

/-- Charge counting backing-space resizes: `1` per `grow` or `shrink`, `0` for cell accesses and
external branch-length metadata operations. -/
@[expose] def resizeCharge {B : ℕ} (_ : ExtLenBackingState B) : ExtLenBackingOp B → ℕ
  | .grow | .shrink => 1
  | .rmw _ _ _ | .readLens | .setLens _ => 0

/-! ## Active ball and bin sets and canonical slot map -/

/-- Active branch-cell coordinates in `Fin (B * Lm)` for length vector `lens`, where `a` encodes
branch `a.divNat` and offset `a.modNat` (matching `finProdFinEquiv`). -/
def activeBalls {B : ℕ} (Lm : ℕ) (lens : Fin B → ℕ) : Finset (Fin (B * Lm)) :=
  Finset.univ.filter fun a => a.modNat.val < lens a.divNat

/-- Active backing-slot indices `{b : Fin Lm | b.val < L}`. -/
def activeBins (Lm L : ℕ) : Finset (Fin Lm) :=
  Finset.univ.filter fun b => b.val < L

/-- Membership characterization for `activeBalls`. -/
@[simp] theorem mem_activeBalls_iff {B Lm : ℕ} (lens : Fin B → ℕ) (a : Fin (B * Lm)) :
    a ∈ activeBalls Lm lens ↔ a.modNat.val < lens a.divNat := by
  simp only [activeBalls, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `activeBins`. -/
@[simp] theorem mem_activeBins_iff (Lm L : ℕ) (b : Fin Lm) :
    b ∈ activeBins Lm L ↔ b.val < L := by
  simp only [activeBins, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Encoded coordinate `finProdFinEquiv (i, j)` is active iff `j.val < lens i`. -/
theorem finProdFinEquiv_mem_activeBalls_iff {B Lm : ℕ} (lens : Fin B → ℕ)
    (i : Fin B) (j : Fin Lm) :
    finProdFinEquiv (i, j) ∈ activeBalls Lm lens ↔ j.val < lens i := by
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  rw [finProdFinEquiv_symm_apply] at h
  obtain ⟨hi, hj⟩ := Prod.mk.inj h
  rw [mem_activeBalls_iff, hi, hj]

private theorem len_le_sum {B : ℕ} (lens : Fin B → ℕ) (i : Fin B) :
    lens i ≤ ∑ k, lens k :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem eq_finProdFinEquiv_iff {B Lm : ℕ} (a : Fin (B * Lm)) (i : Fin B) (j : Fin Lm) :
    a = finProdFinEquiv (i, j) ↔ a.divNat = i ∧ a.modNat.val = j.val := by
  rw [← finProdFinEquiv.symm.injective.eq_iff, finProdFinEquiv.symm_apply_apply,
    finProdFinEquiv_symm_apply, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]

/-- When every branch length is at most `Lm`, `activeBalls Lm lens` has cardinality
`∑ k, lens k`. -/
theorem card_activeBalls {B Lm : ℕ} {lens : Fin B → ℕ} (hle : ∀ i, lens i ≤ Lm) :
    (activeBalls Lm lens).card = ∑ k, lens k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.divNat) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (Finset.card_range (lens i))
  refine Finset.card_bij (fun a _ => a.modNat.val) (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ h => ?_)
    (fun j hj => ?_)
  · obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_range.mpr (ha₂ ▸ (mem_activeBalls_iff lens a).mp ha₁)
  · have hd₁ := (Finset.mem_filter.mp ha₁).2
    have hd₂ := (Finset.mem_filter.mp ha₂).2
    exact finProdFinEquiv.symm.injective (Prod.ext (hd₁.trans hd₂.symm) (Fin.ext h))
  · have hj' := Finset.mem_range.mp hj
    have hdiv := finProdFinEquiv.symm_apply_apply (i, ⟨j, hj'.trans_le (hle i)⟩)
    rw [finProdFinEquiv_symm_apply] at hdiv
    have hdiv' := Prod.mk.inj hdiv
    refine ⟨finProdFinEquiv (i, ⟨j, hj'.trans_le (hle i)⟩), Finset.mem_filter.mpr ⟨?_, hdiv'.1⟩, ?_⟩
    · exact (finProdFinEquiv_mem_activeBalls_iff lens i ⟨j, hj'.trans_le (hle i)⟩).mpr hj'
    · exact congrArg Fin.val hdiv'.2

/-- When `L ≤ Lm`, `activeBins Lm L` has cardinality `L`. -/
theorem card_activeBins {Lm L : ℕ} (hL : L ≤ Lm) : (activeBins Lm L).card = L := by
  refine Eq.trans ?_ (Finset.card_range L)
  exact Finset.card_bij (fun b _ => b.val)
    (fun b hb => Finset.mem_range.mpr ((mem_activeBins_iff Lm L b).mp hb))
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, (Finset.mem_range.mp hk).trans_le hL⟩,
      (mem_activeBins_iff Lm L _).mpr (Finset.mem_range.mp hk), rfl⟩)

private theorem card_activeBalls_eq_of_sum_le {B Lm : ℕ} {lens : Fin B → ℕ}
    (hsum : ∑ k, lens k ≤ Lm) :
    (activeBalls Lm lens).card = ∑ k, lens k :=
  card_activeBalls fun i => (len_le_sum lens i).trans hsum

private theorem activeBalls_card_le_activeBins {B Lm : ℕ} {lens : Fin B → ℕ}
    (hsum : ∑ k, lens k ≤ Lm) :
    (activeBalls Lm lens).card ≤ (activeBins Lm (∑ k, lens k)).card :=
  Nat.le_of_eq ((card_activeBalls_eq_of_sum_le hsum).trans (card_activeBins hsum).symm)

private theorem activeBalls_update_succ {B Lm : ℕ} {lens : Fin B → ℕ} (i : Fin B)
    (hi : lens i < Lm) :
    activeBalls Lm (Function.update lens i (lens i + 1)) =
      insert (finProdFinEquiv (i, ⟨lens i, hi⟩)) (activeBalls Lm lens) := by
  ext a
  rw [mem_activeBalls_iff, Finset.mem_insert, mem_activeBalls_iff, eq_finProdFinEquiv_iff]
  by_cases hd : a.divNat = i
  · rw [hd, Function.update_self]
    simp only [true_and]
    omega
  · rw [Function.update_of_ne hd]
    simp only [hd, false_and, false_or]

private theorem activeBalls_update_pred {B Lm : ℕ} {lens : Fin B → ℕ} (i : Fin B)
    (hpos : 1 ≤ lens i) (hi : lens i ≤ Lm) :
    activeBalls Lm (Function.update lens i (lens i - 1)) =
      (activeBalls Lm lens).erase (finProdFinEquiv (i, ⟨lens i - 1, by omega⟩)) := by
  ext a
  rw [mem_activeBalls_iff, Finset.mem_erase, ne_eq, mem_activeBalls_iff, eq_finProdFinEquiv_iff]
  by_cases hd : a.divNat = i
  · rw [hd, Function.update_self]
    simp only [true_and]
    omega
  · rw [Function.update_of_ne hd]
    simp only [hd, false_and, not_false_eq_true, true_and]

/-- Incrementing `L` inserts `⟨L, hL⟩` into `activeBins Lm L`. -/
theorem activeBins_succ {Lm L : ℕ} (hL : L < Lm) :
    activeBins Lm (L + 1) = insert ⟨L, hL⟩ (activeBins Lm L) := by
  ext b
  simp only [mem_activeBins_iff, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Decrementing positive `L` erases `⟨L - 1, _⟩` from `activeBins Lm L`. -/
theorem activeBins_pred {Lm L : ℕ} (hpos : 1 ≤ L) (hL : L ≤ Lm) :
    activeBins Lm (L - 1) = (activeBins Lm L).erase ⟨L - 1, by omega⟩ := by
  ext b
  simp only [mem_activeBins_iff, Finset.mem_erase, ne_eq, Fin.ext_iff]
  omega

/-- Totalized canonical backing slot assigned to branch `i`, offset `j` under scheme `sc` and
length vector `lens`, returning `0` when `j ≥ Lm` or the coordinate is unmatched. -/
def slotOf {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) (lens : Fin B → ℕ) (i : Fin B) (j : ℕ) : ℕ :=
  if hj : j < Lm then
    match matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k))
        (finProdFinEquiv (i, ⟨j, hj⟩)) with
    | some b => b.val
    | none => 0
  else 0

/-- If `matchOptOn` assigns `finProdFinEquiv (i, ⟨j, hj⟩)` to `b`, then `slotOf` returns `b.val`. -/
theorem slotOf_eq_of_matchOptOn {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) (lens : Fin B → ℕ)
    {i : Fin B} {j : ℕ} (hj : j < Lm) {b : Fin Lm}
    (hm : matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k))
      (finProdFinEquiv (i, ⟨j, hj⟩)) = some b) :
    slotOf sc lens i j = b.val := by
  simp only [slotOf, hj, ↓reduceDIte, hm]

/-- Inactive offsets `¬ j < lens i` map to the default slot `0`. -/
theorem slotOf_eq_zero_of_not_lt {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) (lens : Fin B → ℕ)
    {i : Fin B} {j : ℕ} (hj : ¬ j < lens i) :
    slotOf sc lens i j = 0 := by
  dsimp only [slotOf]
  split
  · next hjLm =>
    split
    · next _ hm =>
      exact absurd ((finProdFinEquiv_mem_activeBalls_iff lens i ⟨j, hjLm⟩).mp
        (matchOptOn_mem_bins sc _ _ hm).1) hj
    · rfl
  · rfl

/-- Every active offset `j < lens i` receives a backing slot strictly below `∑ k, lens k`. -/
theorem slotOf_lt {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {lens : Fin B → ℕ}
    {i : Fin B} {j : ℕ} (hj : j < lens i) :
    slotOf sc lens i j < ∑ k, lens k := by
  have hpos : 0 < ∑ k, lens k := (Nat.zero_lt_of_lt hj).trans_le (len_le_sum lens i)
  dsimp only [slotOf]
  split
  · split
    · next b hm =>
      exact (mem_activeBins_iff Lm (∑ k, lens k) b).mp (matchOptOn_mem_bins sc _ _ hm).2
    · exact hpos
  · exact hpos

/-- For `∑ k, lens k ≤ Lm` and `j < lens i`, `matchOptOn` matches `finProdFinEquiv (i, ⟨j, _⟩)` to
`slotOf sc lens i j`. -/
theorem matchOptOn_eq_some_slotOf {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {lens : Fin B → ℕ}
    (hsum : ∑ k, lens k ≤ Lm) {i : Fin B} {j : ℕ} (hj : j < lens i) :
    matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k))
      (finProdFinEquiv (i, ⟨j, hj.trans_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum)⟩)) =
      some ⟨slotOf sc lens i j, (slotOf_lt sc hj).trans_le hsum⟩ := by
  have hjLm : j < Lm := hj.trans_le ((len_le_sum lens i).trans hsum)
  have hmem : finProdFinEquiv (i, ⟨j, hjLm⟩) ∈ activeBalls Lm lens :=
    (finProdFinEquiv_mem_activeBalls_iff lens i ⟨j, hjLm⟩).mpr hj
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((matchOptOn_isSome_iff sc (activeBalls_card_le_activeBins hsum) _).mpr hmem)
  exact hb.trans (congrArg some (Fin.ext (slotOf_eq_of_matchOptOn sc lens hjLm hb).symm))

/-- `slotOf` is injective across all active branch coordinates when `∑ k, lens k ≤ Lm`. -/
theorem slotOf_injective {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {lens : Fin B → ℕ}
    (hsum : ∑ k, lens k ≤ Lm) {i₁ i₂ : Fin B} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < lens i₁) (hj₂ : j₂ < lens i₂)
    (heq : slotOf sc lens i₁ j₁ = slotOf sc lens i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h₁ := matchOptOn_eq_some_slotOf sc hsum hj₁
  have h₂ := matchOptOn_eq_some_slotOf sc hsum hj₂
  have hball := matchOptOn_injective sc _ _
    (b := ⟨slotOf sc lens i₂ j₂, (slotOf_lt sc hj₂).trans_le hsum⟩)
    (h₁.trans (congrArg some (Fin.ext heq))) h₂
  obtain ⟨hi, hj⟩ := Prod.mk.inj (finProdFinEquiv.injective hball)
  exact ⟨hi, congrArg Fin.val hj⟩

/-! ## Relocation target, compiled schedules, and expected access bounds -/

/-- Per-destination relocation target map for transitioning from `lens` to `lens'` under `sc`, in
`emitRelocPure`'s convention: `src + 1` when `dst` receives a surviving cell moved from
`src ≠ dst`, and `0` on fixed points, newly allocated slots, and slots unassigned under `lens'`
(including `L - 1` on `shrink`). -/
def relocTarget {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) (lens lens' : Fin B → ℕ) (dst : ℕ) : ℕ :=
  if hdst : dst < Lm then
    let σ := matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k))
    let σ' := matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k))
    match Fin.find? (fun a : Fin (B * Lm) => decide (σ' a = some ⟨dst, hdst⟩)) with
    | none => 0
    | some a =>
      match σ a with
      | none => 0
      | some src => if src.val = dst then 0 else src.val + 1
  else 0

private theorem exists_of_relocTarget_ne_zero {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {lens lens' : Fin B → ℕ} {dst : ℕ} (h : relocTarget sc lens lens' dst ≠ 0) :
    ∃ (hdst : dst < Lm) (a : Fin (B * Lm)) (src : Fin Lm),
      matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k)) a = some ⟨dst, hdst⟩ ∧
      matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) a = some src ∧
      src.val ≠ dst := by
  dsimp only [relocTarget] at h
  split at h
  · next hdst =>
    split at h
    · exact absurd rfl h
    · next a hfind =>
      split at h
      · exact absurd rfl h
      · next src hm =>
        have hσ' : matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k)) a =
            some ⟨dst, hdst⟩ :=
          of_decide_eq_true (Fin.eq_true_of_find?_eq_some hfind)
        refine ⟨hdst, a, src, hσ', hm, fun heq => h (ite_eq_left heq)⟩
  · exact absurd rfl h

/-- Every entry of `relocTarget sc lens lens'` is at most `∑ k, lens k`. -/
theorem relocTarget_le {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) (lens lens' : Fin B → ℕ) (dst : ℕ) :
    relocTarget sc lens lens' dst ≤ ∑ k, lens k := by
  dsimp only [relocTarget]
  split
  · split
    · exact Nat.zero_le _
    · next a _ =>
      cases hm : matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) a with
      | none => exact Nat.zero_le _
      | some src =>
        have hlt := (mem_activeBins_iff Lm (∑ k, lens k) src).mp
          (matchOptOn_mem_bins sc _ _ hm).2
        dsimp only
        split <;> omega
  · exact Nat.zero_le _

/-- On the new slot of any surviving cell `(i, j)`, `relocTarget` is `0` when the slot is unchanged
and `slotOf sc lens i j + 1` when it moved. -/
theorem relocTarget_eq_of_surviving {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {lens lens' : Fin B → ℕ} (hsum : ∑ k, lens k ≤ Lm) (hsum' : ∑ k, lens' k ≤ Lm)
    {i : Fin B} {j : ℕ} (hj : j < lens i) (hj' : j < lens' i) :
    relocTarget sc lens lens' (slotOf sc lens' i j) =
      if slotOf sc lens i j = slotOf sc lens' i j then 0 else slotOf sc lens i j + 1 := by
  have hdst : slotOf sc lens' i j < Lm := (slotOf_lt sc hj').trans_le hsum'
  have hjLm : j < Lm := hj'.trans_le ((len_le_sum lens' i).trans hsum')
  let a₀ : Fin (B * Lm) := finProdFinEquiv (i, ⟨j, hjLm⟩)
  have ha₀' : matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k)) a₀ =
      some ⟨slotOf sc lens' i j, hdst⟩ :=
    matchOptOn_eq_some_slotOf sc hsum' hj'
  obtain ⟨a, hfind⟩ := Option.isSome_iff_exists.mp
    (Fin.isSome_find?_of_eq_true (p := fun a : Fin (B * Lm) =>
      decide (matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k)) a =
        some ⟨slotOf sc lens' i j, hdst⟩)) (i := a₀) (decide_eq_true ha₀'))
  have ha' : matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k)) a =
      some ⟨slotOf sc lens' i j, hdst⟩ :=
    of_decide_eq_true (Fin.eq_true_of_find?_eq_some hfind)
  have ha_eq : a = a₀ := matchOptOn_injective sc _ _ ha' ha₀'
  subst ha_eq
  have ha₀ : matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) a₀ =
      some ⟨slotOf sc lens i j, (slotOf_lt sc hj).trans_le hsum⟩ :=
    matchOptOn_eq_some_slotOf sc hsum hj
  dsimp only [relocTarget]
  rw [dite_eq_left hdst, hfind]
  dsimp only
  rw [ha₀]

/-- Any destination slot not equal to the new slot of a surviving cell has `relocTarget = 0`. In
particular, this covers the newly allocated slot on `grow` and slot `L - 1` on `shrink`. -/
theorem relocTarget_eq_zero_of_forall_ne {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens lens' : Fin B → ℕ) {dst : ℕ}
    (hne : ∀ (i : Fin B) (j : ℕ), j < lens i → j < lens' i → slotOf sc lens' i j ≠ dst) :
    relocTarget sc lens lens' dst = 0 := by
  by_contra hnz
  obtain ⟨hdst, a, src, hσ', hσ, _⟩ := exists_of_relocTarget_ne_zero sc hnz
  have hj : a.modNat.val < lens a.divNat :=
    (mem_activeBalls_iff lens a).mp (matchOptOn_mem_bins sc _ _ hσ).1
  have hj' : a.modNat.val < lens' a.divNat :=
    (mem_activeBalls_iff lens' a).mp (matchOptOn_mem_bins sc _ _ hσ').1
  have ha_eq : finProdFinEquiv (a.divNat, ⟨a.modNat.val, a.modNat.isLt⟩) = a := by
    rw [Fin.eta, ← finProdFinEquiv_symm_apply, finProdFinEquiv.apply_symm_apply]
  have hslot := slotOf_eq_of_matchOptOn sc lens' a.modNat.isLt (ha_eq ▸ hσ')
  exact hne a.divNat a.modNat.val hj hj' hslot

/-- The number of active relocation destinations below `n'` is at most the ball-relocation distance
between the old and new matchings. -/
theorem card_relocTarget_ne_zero_le {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens lens' : Fin B → ℕ) (n' : ℕ) :
    ((Finset.range n').filter fun dst => relocTarget sc lens lens' dst ≠ 0).card ≤
      relocDist
        (matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)))
        (matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k))) := by
  let σ := matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k))
  let σ' := matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k))
  let f : Fin (B * Lm) → ℕ := fun a => match σ' a with | some b => b.val | none => 0
  have hsub : (Finset.range n').filter (fun dst => relocTarget sc lens lens' dst ≠ 0) ⊆
      (Finset.univ.filter fun a => σ a ≠ σ' a).image f := by
    intro dst hdst_mem
    obtain ⟨hdst, a, src, hσ', hσ, hne⟩ :=
      exists_of_relocTarget_ne_zero sc (Finset.mem_filter.mp hdst_mem).2
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun heq => ?_⟩, ?_⟩
    · have hopt : some src = some ⟨dst, hdst⟩ := hσ.symm.trans (heq.trans hσ')
      exact hne (congrArg Fin.val (Option.some.inj hopt))
    · dsimp only [f, σ']
      rw [hσ']
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Executing `emitRelocPure n' (relocTarget sc lens lens')` places every surviving cell's old
value at its new slot whenever `n'` bounds both total lengths. -/
theorem evalRelocOps_relocTarget_surviving {α : Type*} {B Lm n' : ℕ} (sc : Scheme (B * Lm) Lm)
    {lens lens' : Fin B → ℕ} (hsum : ∑ k, lens k ≤ Lm) (hsum' : ∑ k, lens' k ≤ Lm)
    (hn : ∑ k, lens k ≤ n') (hn' : ∑ k, lens' k ≤ n')
    (slots : ℕ → α) (initReg : α) {i : Fin B} {j : ℕ} (hj : j < lens i) (hj' : j < lens' i) :
    (evalRelocOps n' (emitRelocPure n' (relocTarget sc lens lens')).2
      (emitRelocPure n' (relocTarget sc lens lens')).1 0 (slots, initReg)).1
        (slotOf sc lens' i j) =
      slots (slotOf sc lens i j) := by
  have hdom : ∀ dst < n', relocTarget sc lens lens' dst ≤ n' :=
    fun dst _ => (relocTarget_le sc lens lens' dst).trans hn
  have htar := relocTarget_eq_of_surviving sc hsum hsum' hj hj'
  by_cases heq : slotOf sc lens i j = slotOf sc lens' i j
  · rw [ite_eq_left heq] at htar
    rw [emitRelocPure_spec_zero hdom slots initReg _ htar, heq]
  · rw [ite_eq_right heq] at htar
    have hdst : slotOf sc lens' i j < n' := (slotOf_lt sc hj').trans_le hn'
    have hpos : 0 < relocTarget sc lens lens' (slotOf sc lens' i j) := by
      rw [htar]
      exact Nat.succ_pos _
    rw [emitRelocPure_spec hdom slots initReg _ hdst hpos, htar, Nat.add_sub_cancel]

private theorem emitRelocPure_relocTarget_len_le {B Lm n' : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens lens' : Fin B → ℕ) :
    (emitRelocPure n' (relocTarget sc lens lens')).1 ≤
      2 * relocDist
        (matchOptOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)))
        (matchOptOn sc (activeBalls Lm lens') (activeBins Lm (∑ k, lens' k))) :=
  emitRelocPure_len_le_card.trans
    (Nat.mul_le_mul_left 2 (card_relocTarget_ne_zero_le sc lens lens' n'))

/-- Compiled relocation schedule `(numOps, code)` for growing branch `i`, emitted at slot count
`(∑ k, lens k) + 1`. -/
@[expose] def growSchedule {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) : ℕ × (ℕ → ℕ) :=
  emitRelocPure ((∑ k, lens k) + 1)
    (relocTarget sc lens (Function.update lens i (lens i + 1)))

/-- Compiled relocation schedule `(numOps, code)` for shrinking branch `i`, emitted at slot count
`∑ k, lens k` (executed before releasing the last slot). -/
@[expose] def shrinkSchedule {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) : ℕ × (ℕ → ℕ) :=
  emitRelocPure (∑ k, lens k)
    (relocTarget sc lens (Function.update lens i (lens i - 1)))

/-- Exact number of backing-space cell accesses issued when growing branch `i` (relocation accesses
plus one write zeroing the newly assigned slot), excluding the single backing `grow`. -/
@[expose] def growAccesses {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) : ℕ :=
  let sched := growSchedule sc lens i
  relocOpsAccesses sched.2 sched.1 0 + 1

/-- Exact number of backing-space cell accesses issued when shrinking branch `i`, excluding the
single backing `shrink`. -/
@[expose] def shrinkAccesses {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) : ℕ :=
  let sched := shrinkSchedule sc lens i
  relocOpsAccesses sched.2 sched.1 0

private theorem emitRelocPure_relocTarget_len_le_cap {B Lm n' : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens lens' : Fin B → ℕ) :
    (emitRelocPure n' (relocTarget sc lens lens')).1 ≤ 2 * Lm := by
  refine emitRelocPure_len_le_card.trans (Nat.mul_le_mul_left 2 ?_)
  refine (Finset.card_le_card fun dst hmem => ?_).trans_eq (Finset.card_range Lm)
  obtain ⟨hdst, _⟩ := exists_of_relocTarget_ne_zero sc (Finset.mem_filter.mp hmem).2
  exact Finset.mem_range.mpr hdst

/-- Growing branch `i` emits at most `2 * Lm` relocation micro-instructions. -/
theorem growSchedule_len_le {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) :
    (growSchedule sc lens i).1 ≤ 2 * Lm :=
  emitRelocPure_relocTarget_len_le_cap sc lens _

/-- Shrinking branch `i` emits at most `2 * Lm` relocation micro-instructions. -/
theorem shrinkSchedule_len_le {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) :
    (shrinkSchedule sc lens i).1 ≤ 2 * Lm :=
  emitRelocPure_relocTarget_len_le_cap sc lens _

/-- Every micro-instruction emitted by `growSchedule` is strictly below `4 * (L + 1) * (L + 1)`. -/
theorem growSchedule_code_lt {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) {t : ℕ} (ht : t < (growSchedule sc lens i).1) :
    (growSchedule sc lens i).2 t < 4 * ((∑ k, lens k) + 1) * ((∑ k, lens k) + 1) :=
  emitRelocPure_code_lt (fun dst _ => (relocTarget_le sc lens _ dst).trans (Nat.le_succ _)) ht

/-- Every micro-instruction emitted by `shrinkSchedule` lies strictly below `4 * L * L`. -/
theorem shrinkSchedule_code_lt {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) {t : ℕ} (ht : t < (shrinkSchedule sc lens i).1) :
    (shrinkSchedule sc lens i).2 t < 4 * (∑ k, lens k) * (∑ k, lens k) :=
  emitRelocPure_code_lt (fun dst _ => relocTarget_le sc lens _ dst) ht

/-- Deterministic round-count bound on the relocation schedule length when growing branch `i`. -/
theorem growSchedule_len_le_rounds {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) (hsum : ∑ k, lens k < Lm) :
    (growSchedule sc lens i).1 ≤
      8 * roundsOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) + 12 := by
  have hli : lens i < Lm := (len_le_sum lens i).trans_lt hsum
  have hsum' : ∑ k, Function.update lens i (lens i + 1) k ≤ Lm := by
    rw [sum_update_succ (Finset.mem_univ i) lens]
    exact Nat.succ_le_of_lt hsum
  have hA := activeBalls_update_succ i hli
  have hB : activeBins Lm (∑ k, Function.update lens i (lens i + 1) k) =
      insert ⟨∑ k, lens k, hsum⟩ (activeBins Lm (∑ k, lens k)) := by
    rw [sum_update_succ (Finset.mem_univ i) lens, activeBins_succ hsum]
  have hle' := activeBalls_card_le_activeBins hsum'
  rw [hA, hB] at hle'
  have hdist := relocDist_insert_pair_le sc _ _ (activeBalls_card_le_activeBins hsum.le) hle'
  have hlen := emitRelocPure_relocTarget_len_le (n' := (∑ k, lens k) + 1) sc lens
    (Function.update lens i (lens i + 1))
  rw [hA, hB] at hlen
  dsimp only [growSchedule]
  omega

/-- Deterministic round-count bound on the relocation schedule length when shrinking branch `i`. -/
theorem shrinkSchedule_len_le_rounds {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) (hsum : ∑ k, lens k ≤ Lm) (hpos : 1 ≤ lens i) :
    (shrinkSchedule sc lens i).1 ≤
      8 * roundsOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) + 12 := by
  have hli : lens i ≤ Lm := (len_le_sum lens i).trans hsum
  have hLpos : 1 ≤ ∑ k, lens k := hpos.trans (len_le_sum lens i)
  have hsum' : ∑ k, Function.update lens i (lens i - 1) k ≤ Lm := by
    rw [sum_update_pred (Finset.mem_univ i) lens hpos]
    exact (Nat.sub_le _ _).trans hsum
  have hA := activeBalls_update_pred i hpos hli
  have hB : activeBins Lm (∑ k, Function.update lens i (lens i - 1) k) =
      (activeBins Lm (∑ k, lens k)).erase ⟨(∑ k, lens k) - 1, by omega⟩ := by
    rw [sum_update_pred (Finset.mem_univ i) lens hpos, activeBins_pred hLpos hsum]
  have hle' := activeBalls_card_le_activeBins hsum'
  rw [hA, hB] at hle'
  have hdist := relocDist_delete_pair_le sc _ _ (activeBalls_card_le_activeBins hsum) hle'
  have hlen := emitRelocPure_relocTarget_len_le (n' := ∑ k, lens k) sc lens
    (Function.update lens i (lens i - 1))
  rw [hA, hB] at hlen
  dsimp only [shrinkSchedule]
  omega

/-- Deterministic round-count bound on `growAccesses` (excluding the single backing `grow`). -/
theorem growAccesses_le_rounds {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) (hsum : ∑ k, lens k < Lm) :
    growAccesses sc lens i ≤
      25 + 16 * roundsOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) := by
  have h1 := relocOpsAccesses_le (growSchedule sc lens i).2 (growSchedule sc lens i).1 0
  have h2 := growSchedule_len_le_rounds sc lens i hsum
  dsimp only [growAccesses]
  omega

/-- Deterministic round-count bound on `shrinkAccesses` (excluding the single backing `shrink`). -/
theorem shrinkAccesses_le_rounds {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (lens : Fin B → ℕ) (i : Fin B) (hsum : ∑ k, lens k ≤ Lm) (hpos : 1 ≤ lens i) :
    shrinkAccesses sc lens i ≤
      24 + 16 * roundsOn sc (activeBalls Lm lens) (activeBins Lm (∑ k, lens k)) := by
  have h1 := relocOpsAccesses_le (shrinkSchedule sc lens i).2 (shrinkSchedule sc lens i).1 0
  have h2 := shrinkSchedule_len_le_rounds sc lens i hsum hpos
  dsimp only [shrinkAccesses]
  omega

/-- Expected backing-space cell accesses on growing branch `i` (access-count part of
[LiLiangYuZhou2024, Section 3.3, Lemma 3.6]), excluding the single backing `grow`. -/
theorem expect_grow_accesses_le {B Lm : ℕ} (lens : Fin B → ℕ) (i : Fin B)
    (hsum : ∑ j, lens j < Lm) :
    (∑ sc : Scheme (B * Lm) Lm,
      (schemePMF (B * Lm) Lm sc).toReal * (growAccesses sc lens i : ℝ)) ≤
      73 * (Nat.clog 2 (max (∑ j, lens j) 2) : ℝ) := by
  have h := expect_le_of_le_add_mul_roundsOn (U' := B * Lm)
    (activeBalls_card_le_activeBins hsum.le) (fun sc => growAccesses sc lens i) 25 16
    (fun sc => growAccesses_le_rounds sc lens i hsum)
  rw [card_activeBalls_eq_of_sum_le hsum.le] at h
  exact h.trans_eq (by norm_num)

/-- Expected backing-space cell accesses on shrinking branch `i` (access-count part of
[LiLiangYuZhou2024, Section 3.3, Lemma 3.6]), excluding the single backing `shrink`. -/
theorem expect_shrink_accesses_le {B Lm : ℕ} (lens : Fin B → ℕ) (i : Fin B)
    (hsum : ∑ j, lens j ≤ Lm) (hpos : 1 ≤ lens i) :
    (∑ sc : Scheme (B * Lm) Lm,
      (schemePMF (B * Lm) Lm sc).toReal * (shrinkAccesses sc lens i : ℝ)) ≤
      72 * (Nat.clog 2 (max (∑ j, lens j) 2) : ℝ) := by
  have h := expect_le_of_le_add_mul_roundsOn (U' := B * Lm)
    (activeBalls_card_le_activeBins hsum) (fun sc => shrinkAccesses sc lens i) 24 16
    (fun sc => shrinkAccesses_le_rounds sc lens i hsum hpos)
  rw [card_activeBalls_eq_of_sum_le hsum] at h
  exact h.trans_eq (by norm_num)

/-! ## Representation invariant, abstraction, and refinement -/

/-- Representation invariant for a `B`-way adapter of cell width `c` and total capacity `Lm` over
an `ExtLenBackingState B`. -/
structure Inv (c B Lm : ℕ) (e : ExtLenBackingState B) : Prop where
  /-- The backing address space has cell width `c`. -/
  width_eq : e.mem.width = c
  /-- Every live backing cell fits in `c` bits and cells at or above the frontier are zero. -/
  bounded : e.mem.Bounded
  /-- The backing frontier equals the sum of the external branch lengths. -/
  frontier_eq : e.mem.frontier = ∑ k, e.lens k
  /-- The total length across all branches does not exceed `Lm`. -/
  sum_le : ∑ k, e.lens k ≤ Lm

/-- Abstraction function projecting a backing state `e` into `B` width-`c` branch address spaces
via `slotOf`, zero-filling each branch at and above `e.lens i`. -/
@[expose] def abs (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) : AddressSpaceStore (Fin B) :=
  fun i => ⟨c, e.lens i, fun j => if j < e.lens i then e.mem.mem (slotOf sc e.lens i j) else 0⟩

/-- The empty width-`c` backing space with all-zero branch lengths satisfies `Inv c B Lm`. -/
theorem inv_empty (c B Lm : ℕ) : Inv c B Lm ⟨AddressSpace.empty c, fun _ => 0⟩ where
  width_eq := rfl
  bounded := AddressSpace.bounded_empty c
  frontier_eq := Finset.sum_const_zero.symm
  sum_le := Finset.sum_const_zero.le.trans (Nat.zero_le Lm)

/-- The empty backing state abstracts to `B` empty width-`c` branch address spaces. -/
theorem abs_empty (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) :
    abs c sc ⟨AddressSpace.empty c, fun _ => 0⟩ = fun _ => AddressSpace.empty c := by
  funext i
  refine AddressSpace.ext rfl rfl (funext fun j => ?_)
  dsimp only [abs, AddressSpace.empty]
  exact ite_eq_right (Nat.not_lt_zero j)

/-- Under `Inv`, every abstracted branch address space satisfies `AddressSpace.Bounded`. -/
theorem abs_bounded {c B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {e : ExtLenBackingState B}
    (he : Inv c B Lm e) : (abs c sc e).Bounded := fun _ =>
  ⟨fun _ hj => by
    dsimp only [abs] at hj ⊢
    rw [ite_eq_left hj, ← he.width_eq]
    exact he.bounded.mem_fits _,
   fun _ hj => by
    dsimp only [abs] at hj ⊢
    exact ite_eq_right (Nat.not_lt_of_ge hj)⟩

/-- Zero space redundancy: under `Inv`, the backing address space uses the exact sum of the
abstracted branch bit spaces (excluding the externally stored length vector). -/
theorem bitSpace_eq_sum {c B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {e : ExtLenBackingState B}
    (he : Inv c B Lm e) :
    e.mem.bitSpace = ∑ i, (abs c sc e i).bitSpace := by
  dsimp only [AddressSpace.bitSpace, abs]
  rw [he.frontier_eq, he.width_eq, Finset.sum_mul]

/-- Per-operation backing-space cell-access charge of `methods` as a function of the abstract
branch-bank state. -/
@[expose] def opAccesses {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (s : AddressSpaceStore (Fin B)) : BranchBankOp B → ℕ
  | .rmw _ _ _ _ => 1
  | .len _ => 0
  | .grow i => growAccesses sc (fun k => (s k).frontier) i
  | .shrink i => shrinkAccesses sc (fun k => (s k).frontier) i

/-- Per-operation backing-space resize charge of `methods`. -/
@[expose] def opResizes {B : ℕ} (_ : AddressSpaceStore (Fin B)) : BranchBankOp B → ℕ
  | .grow _ | .shrink _ => 1
  | .rmw _ _ _ _ | .len _ => 0

private abbrev BackingProg (B : ℕ) (α : Type) : Type :=
  PFunctor.FreeM ⟨ExtLenBackingOp B, ExtLenBackingOp.Result⟩ α

private abbrev callBacking {B : ℕ} (o : ExtLenBackingOp B) : BackingProg B o.Result :=
  PFunctor.FreeM.lift (P := ⟨ExtLenBackingOp B, ExtLenBackingOp.Result⟩) o

private def runRelocStep (c : ℕ) {B : ℕ} (op src dst reg : ℕ) : BackingProg B ℕ :=
  if op = 0 then do
    let v ← callBacking (B := B) (.rmw src 0 0)
    let _ ← callBacking (B := B) (.rmw dst (2 ^ c - 1) v)
    pure reg
  else if op = 1 then
    callBacking (B := B) (.rmw src 0 0)
  else do
    let _ ← callBacking (B := B) (.rmw dst (2 ^ c - 1) reg)
    pure reg

private def runReloc (c : ℕ) {B : ℕ} (n' : ℕ) (code : ℕ → ℕ) :
    ℕ → ℕ → ℕ → BackingProg B ℕ
  | 0, _, reg => pure reg
  | fuel + 1, idx, reg => do
    let raw := code idx
    let reg' ← runRelocStep (B := B) c (raw % 4) ((raw / 4) % n') ((raw / 4) / n') reg
    runReloc (B := B) c n' code fuel (idx + 1) reg'

/-- Lower-interface method bodies implementing `BranchBankSpec c B Lm` over
`ExtLenBackingSpec c B Lm` under a fixed dynamic-matching scheme `sc`. -/
def methods (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) :
    Methods (BranchBankSpec c B Lm) (ExtLenBackingSpec c B Lm)
  | .rmw i j mask val => do
    let lens ← callBacking (B := B) .readLens
    callBacking (B := B) (.rmw (slotOf sc lens i j) mask val)
  | .len i => do
    let lens ← callBacking (B := B) .readLens
    pure (lens i)
  | .grow i => do
    let lens ← callBacking (B := B) .readLens
    let _ ← callBacking (B := B) .grow
    let lens' := Function.update lens i (lens i + 1)
    let sched := growSchedule sc lens i
    let _ ← runReloc (B := B) c ((∑ k, lens k) + 1) sched.2 sched.1 0 0
    let _ ← callBacking (B := B) (.rmw (slotOf sc lens' i (lens i)) (2 ^ c - 1) 0)
    let _ ← callBacking (B := B) (.setLens lens')
    pure (lens i)
  | .shrink i => do
    let lens ← callBacking (B := B) .readLens
    let lens' := Function.update lens i (lens i - 1)
    let sched := shrinkSchedule sc lens i
    let _ ← runReloc (B := B) c (∑ k, lens k) sched.2 sched.1 0 0
    let _ ← callBacking (B := B) .shrink
    callBacking (B := B) (.setLens lens')

private theorem step_rmw_eq {c B : ℕ} {e : ExtLenBackingState B} {addr mask val : ℕ}
    (hw : e.mem.width = c) (hb : e.mem.Bounded) (haddr : addr < e.mem.frontier)
    (hmask : Fits c mask) :
    let mem' : AddressSpace :=
      ⟨c, e.mem.frontier, Function.update e.mem.mem addr (maskUpdate (e.mem.mem addr) mask val)⟩
    extLenBackingStep e (.rmw addr mask val) = (⟨mem', e.lens⟩, e.mem.mem addr) ∧
      mem'.Bounded := by
  intro mem'
  have hfits : Fits e.mem.width (maskUpdate (e.mem.mem addr) mask val) :=
    hw ▸ maskUpdate_lt_two_pow val (hw ▸ hb.mem_fits addr) hmask
  have hwr : e.mem.write? addr (maskUpdate (e.mem.mem addr) mask val) = some mem' :=
    AddressSpace.write?_eq_some.mpr ⟨haddr, hfits, AddressSpace.ext hw rfl rfl⟩
  refine ⟨?_, hb.write? hwr⟩
  dsimp only [extLenBackingStep]
  rw [hwr, Option.getD_some]

private theorem clientHistory_callBacking {c B Lm : ℕ} (e : ExtLenBackingState B)
    (o : ExtLenBackingOp B) :
    (ExtLenBackingSpec c B Lm).clientHistory e (callBacking o) = [o] :=
  rfl

private theorem clientState_callBacking {c B Lm : ℕ} (e : ExtLenBackingState B)
    (o : ExtLenBackingOp B) :
    (ExtLenBackingSpec c B Lm).clientState e (callBacking o) = (extLenBackingStep e o).1 :=
  rfl

private theorem clientResult_callBacking {c B Lm : ℕ} (e : ExtLenBackingState B)
    (o : ExtLenBackingOp B) :
    (ExtLenBackingSpec c B Lm).clientResult e (callBacking o) = (extLenBackingStep e o).2 :=
  rfl

private def RunsTo {c B Lm : ℕ} {α : Type _} (e : ExtLenBackingState B)
    (p : BackingProg B α) (e' : ExtLenBackingState B) (a : α) : Prop :=
  (ExtLenBackingSpec c B Lm).ValidHistory e ((ExtLenBackingSpec c B Lm).clientHistory e p) ∧
    (ExtLenBackingSpec c B Lm).clientState e p = e' ∧
    (ExtLenBackingSpec c B Lm).clientResult e p = a

private theorem runsTo_pure {c B Lm : ℕ} {α : Type _} {e : ExtLenBackingState B} (a : α) :
    RunsTo (c := c) (B := B) (Lm := Lm) e (pure a) e a :=
  ⟨trivial, rfl, rfl⟩

private theorem runsTo_bind {c B Lm : ℕ} {α β : Type _} {e e₁ e₂ : ExtLenBackingState B}
    {p : BackingProg B α} {k : α → BackingProg B β} {a : α} {b : β}
    (hp : RunsTo (c := c) (B := B) (Lm := Lm) e p e₁ a)
    (hk : RunsTo (c := c) (B := B) (Lm := Lm) e₁ (k a) e₂ b) :
    RunsTo (c := c) (B := B) (Lm := Lm) e (p >>= k) e₂ b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.validHistory_append,
      StateTransitionSpec.run_runClient, hp.2.1, hp.2.2]
    exact ⟨hp.1, hk.1⟩
  · rw [StateTransitionSpec.clientState_bind, hp.2.1, hp.2.2, hk.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hp.2.1, hp.2.2, hk.2.2]

private theorem runsTo_callBacking {c B Lm : ℕ} {e : ExtLenBackingState B}
    (o : ExtLenBackingOp B) (hv : extLenBackingValid c Lm e o) :
    RunsTo (c := c) (B := B) (Lm := Lm) e (callBacking o)
      (extLenBackingStep e o).1 (extLenBackingStep e o).2 := by
  refine ⟨?_, rfl, rfl⟩
  rw [clientHistory_callBacking, StateTransitionSpec.validHistory_cons,
    StateTransitionSpec.validHistory_nil]
  exact ⟨hv, trivial⟩

private theorem runsTo_callBacking_eq {c B Lm : ℕ} {e e' : ExtLenBackingState B}
    (o : ExtLenBackingOp B) {a : o.Result} (hv : extLenBackingValid c Lm e o)
    (hstep : extLenBackingStep e o = (e', a)) :
    RunsTo (c := c) (B := B) (Lm := Lm) e (callBacking o) e' a :=
  ⟨(runsTo_callBacking o hv).1, congrArg Prod.fst hstep, congrArg Prod.snd hstep⟩

private theorem runsTo_readLens_bind {c B Lm : ℕ} {α : Type _} {e e' : ExtLenBackingState B}
    {k : (Fin B → ℕ) → BackingProg B α} {res : α}
    (hk : RunsTo (c := c) (B := B) (Lm := Lm) e (k e.lens) e' res) :
    RunsTo (c := c) (B := B) (Lm := Lm) e (callBacking .readLens >>= k) e' res :=
  runsTo_bind (runsTo_callBacking .readLens trivial) hk

private theorem runRelocStep_spec {c B Lm op src dst reg : ℕ} {e : ExtLenBackingState B}
    (hw : e.mem.width = c) (hb : e.mem.Bounded) (hreg : Fits c reg)
    (hsrc : src < e.mem.frontier) (hdst : dst < e.mem.frontier) :
    let p := runRelocStep (B := B) c op src dst reg
    let st' := evalRelocStep op src dst (e.mem.mem, reg)
    (ExtLenBackingSpec c B Lm).ValidHistory e
        ((ExtLenBackingSpec c B Lm).clientHistory e p) ∧
      (ExtLenBackingSpec c B Lm).clientResult e p = st'.2 ∧
      (ExtLenBackingSpec c B Lm).clientState e p = ⟨⟨c, e.mem.frontier, st'.1⟩, e.lens⟩ ∧
      ((ExtLenBackingSpec c B Lm).clientState e p).mem.Bounded ∧
      Fits c ((ExtLenBackingSpec c B Lm).clientResult e p) := by
  by_cases h0 : op = 0
  · have hread := step_rmw_eq hw hb hsrc (fits_zero c) (val := 0)
    rw [maskUpdate_zero, Function.update_eq_self] at hread
    let e₁ : ExtLenBackingState B := ⟨⟨c, e.mem.frontier, e.mem.mem⟩, e.lens⟩
    have hwrite := step_rmw_eq (e := e₁) rfl hread.2 hdst
      (Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos) (val := e.mem.mem src)
    rw [maskUpdate_two_pow_sub_one _ (hread.2.mem_fits dst),
      Nat.mod_eq_of_lt (hread.2.mem_fits src)] at hwrite
    have hr := runsTo_bind (Lm := Lm)
      (k := fun v => callBacking (.rmw dst (2 ^ c - 1) v) >>= fun _ => pure reg)
      (runsTo_callBacking_eq (.rmw src 0 0) ⟨hsrc, fits_zero c, fits_zero c⟩ hread.1)
      (runsTo_bind (k := fun _ => pure reg)
        (runsTo_callBacking_eq (e := e₁) (.rmw dst (2 ^ c - 1) (e.mem.mem src))
          ⟨hdst, Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos, hw ▸ hb.mem_fits src⟩ hwrite.1)
        (runsTo_pure reg))
    rw [runRelocStep, ite_eq_left h0]
    simp only [evalRelocStep, h0, ↓reduceIte]
    exact ⟨hr.1, hr.2.2, hr.2.1, hr.2.1 ▸ hwrite.2, hreg⟩
  · by_cases h1 : op = 1
    · have hread := step_rmw_eq hw hb hsrc (fits_zero c) (val := 0)
      rw [maskUpdate_zero, Function.update_eq_self] at hread
      have hr := runsTo_callBacking_eq (Lm := Lm) (.rmw src 0 0)
        ⟨hsrc, fits_zero c, fits_zero c⟩ hread.1
      rw [runRelocStep, ite_eq_right h0, ite_eq_left h1]
      simp only [evalRelocStep, h1, ↓reduceIte, Nat.one_ne_zero]
      exact ⟨hr.1, hr.2.2, hr.2.1, hr.2.1 ▸ hread.2, hw ▸ hb.mem_fits src⟩
    · have hwrite := step_rmw_eq hw hb hdst (Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos)
        (val := reg)
      rw [maskUpdate_two_pow_sub_one _ (hw ▸ hb.mem_fits dst), Nat.mod_eq_of_lt hreg] at hwrite
      have hr := runsTo_bind (Lm := Lm) (k := fun _ => pure reg)
        (runsTo_callBacking_eq (.rmw dst (2 ^ c - 1) reg)
          ⟨hdst, Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos, hreg⟩ hwrite.1)
        (runsTo_pure reg)
      rw [runRelocStep, ite_eq_right h0, ite_eq_right h1]
      simp only [evalRelocStep, h0, h1, ↓reduceIte]
      exact ⟨hr.1, hr.2.2, hr.2.1, hr.2.1 ▸ hwrite.2, hreg⟩

private theorem runReloc_spec {c B Lm n' : ℕ} (code : ℕ → ℕ) :
    ∀ (fuel idx reg : ℕ) {e : ExtLenBackingState B},
      e.mem.width = c → e.mem.Bounded → Fits c reg → n' ≤ e.mem.frontier →
      (∀ t < fuel, code (idx + t) < 4 * n' * n') →
      let p := runReloc (B := B) c n' code fuel idx reg
      let st' := evalRelocOps n' code fuel idx (e.mem.mem, reg)
      (ExtLenBackingSpec c B Lm).ValidHistory e
          ((ExtLenBackingSpec c B Lm).clientHistory e p) ∧
        (ExtLenBackingSpec c B Lm).clientResult e p = st'.2 ∧
        (ExtLenBackingSpec c B Lm).clientState e p = ⟨⟨c, e.mem.frontier, st'.1⟩, e.lens⟩ ∧
        ((ExtLenBackingSpec c B Lm).clientState e p).mem.Bounded ∧
        Fits c ((ExtLenBackingSpec c B Lm).clientResult e p)
  | 0, _, reg, e, hw, hb, hreg, _, _ => by
    refine ⟨trivial, rfl, ExtLenBackingState.ext (AddressSpace.ext hw rfl rfl) rfl, hb, hreg⟩
  | fuel + 1, idx, reg, e, hw, hb, hreg, hn', hcode => by
    have hlt := hcode 0 (Nat.zero_lt_succ fuel)
    rw [Nat.add_zero] at hlt
    have hbds := decodeRelocOp_bounds hlt
    let p₁ := runRelocStep (B := B) c (code idx % 4) ((code idx / 4) % n') ((code idx / 4) / n') reg
    obtain ⟨hv1, hr1, hs1, hb1, hf1⟩ :=
      runRelocStep_spec (Lm := Lm) hw hb hreg (hbds.1.trans_le hn') (hbds.2.trans_le hn')
    have hw1 : ((ExtLenBackingSpec c B Lm).clientState e p₁).mem.width = c := by rw [hs1]
    have hn1 : n' ≤ ((ExtLenBackingSpec c B Lm).clientState e p₁).mem.frontier := by
      rw [hs1]
      exact hn'
    obtain ⟨hv2, hr2, hs2, hb2, hf2⟩ :=
      runReloc_spec (c := c) (B := B) (Lm := Lm) (n' := n') code fuel (idx + 1)
        ((ExtLenBackingSpec c B Lm).clientResult e p₁) hw1 hb1 hf1 hn1
        (fun t ht => by
          have ht' := hcode (t + 1) (Nat.succ_lt_succ ht)
          rwa [show idx + (t + 1) = (idx + 1) + t by omega] at ht')
    dsimp only [runReloc, evalRelocOps, decodeRelocOp] at hr2 hs2 hb2 hf2 ⊢
    rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.validHistory_append,
      StateTransitionSpec.run_runClient, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientState_bind]
    rw [hs1, hr1] at hv2 hr2 hs2 hb2 hf2 ⊢
    exact ⟨⟨hv1, hv2⟩, hr2, hs2, hb2, hf2⟩

private theorem runRelocStep_history {c B Lm op src dst reg : ℕ} (e : ExtLenBackingState B) :
    let os := (ExtLenBackingSpec c B Lm).clientHistory e (runRelocStep (B := B) c op src dst reg)
    (ExtLenBackingSpec c B Lm).totalCost accessCharge e os = relocStepAccesses op ∧
      (ExtLenBackingSpec c B Lm).totalCost resizeCharge e os = 0 ∧
      (ExtLenBackingSpec c B Lm).totalCost (fun _ _ => 1) e os = relocStepAccesses op ∧
      ∀ o ∈ os, o ≠ .grow ∧ o ≠ .shrink := by
  by_cases h0 : op = 0
  · simp only [runRelocStep, h0, ↓reduceIte, relocStepAccesses,
      StateTransitionSpec.clientHistory_bind, StateTransitionSpec.clientHistory_pure]
    rw [clientHistory_callBacking _ (.rmw _ _ _), clientHistory_callBacking _ (.rmw _ _ _)]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, accessCharge,
      resizeCharge, List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨trivial, trivial, trivial, fun o ho => ?_⟩
    rcases ho with rfl | rfl <;> exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · by_cases h1 : op = 1
    · rw [runRelocStep, ite_eq_right h0, ite_eq_left h1, clientHistory_callBacking _ (.rmw _ _ _)]
      simp only [h1, relocStepAccesses, Nat.one_ne_zero, ↓reduceIte,
        StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
        accessCharge, resizeCharge, List.mem_singleton]
      refine ⟨trivial, trivial, trivial, fun o ho => ?_⟩
      subst ho
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · simp only [runRelocStep, h0, h1, ↓reduceIte, relocStepAccesses,
        StateTransitionSpec.clientHistory_bind, StateTransitionSpec.clientHistory_pure]
      rw [clientHistory_callBacking _ (.rmw _ _ _)]
      simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
        accessCharge, resizeCharge, List.append_nil, List.mem_singleton]
      refine ⟨trivial, trivial, trivial, fun o ho => ?_⟩
      subst ho
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem runReloc_history {c B Lm n' : ℕ} (code : ℕ → ℕ) :
    ∀ (fuel idx reg : ℕ) (e : ExtLenBackingState B),
      let os := (ExtLenBackingSpec c B Lm).clientHistory e
        (runReloc (B := B) c n' code fuel idx reg)
      (ExtLenBackingSpec c B Lm).totalCost accessCharge e os = relocOpsAccesses code fuel idx ∧
        (ExtLenBackingSpec c B Lm).totalCost resizeCharge e os = 0 ∧
        (ExtLenBackingSpec c B Lm).totalCost (fun _ _ => 1) e os = relocOpsAccesses code fuel idx ∧
        ∀ o ∈ os, o ≠ .grow ∧ o ≠ .shrink
  | 0, _, _, _ =>
    ⟨rfl, rfl, rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | fuel + 1, idx, reg, e => by
    dsimp only [runReloc, relocOpsAccesses]
    rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.run_runClient]
    let p₁ := runRelocStep (B := B) c (code idx % 4) ((code idx / 4) % n') ((code idx / 4) / n') reg
    obtain ⟨ha1, hr1, hc1, hm1⟩ := runRelocStep_history (c := c) (Lm := Lm)
      (op := code idx % 4) (src := (code idx / 4) % n') (dst := (code idx / 4) / n') (reg := reg) e
    obtain ⟨ha2, hr2, hc2, hm2⟩ := runReloc_history (c := c) (B := B) (Lm := Lm) (n' := n')
      code fuel (idx + 1) ((ExtLenBackingSpec c B Lm).clientResult e p₁)
      ((ExtLenBackingSpec c B Lm).clientState e p₁)
    refine ⟨?_, ?_, ?_, fun o ho => ?_⟩
    · rw [ha1, ha2]
    · rw [hr1, hr2]
    · rw [hc1, hc2]
    · rcases List.mem_append.mp ho with ho₁ | ho₂
      · exact hm1 o ho₁
      · exact hm2 o ho₂

/-- Growing branch `i` at `∑ k, e.lens k < Lm` and running `growSchedule` followed by zeroing
the new slot abstracts to pushing `0` onto branch `i`. -/
theorem abs_grow_eq (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {e : ExtLenBackingState B} (i : Fin B) (hsum : ∑ k, e.lens k < Lm) :
    let L := ∑ k, e.lens k
    let lens' := Function.update e.lens i (e.lens i + 1)
    let sched := growSchedule sc e.lens i
    let mem₁ := (evalRelocOps (L + 1) sched.2 sched.1 0 (Function.update e.mem.mem L 0, 0)).1
    let mem₂ := Function.update mem₁ (slotOf sc lens' i (e.lens i)) 0
    abs c sc ⟨⟨c, L + 1, mem₂⟩, lens'⟩ =
      Function.update (abs c sc e) i (((abs c sc e i).push? 0).getD (abs c sc e i)) := by
  intro L lens' sched mem₁ mem₂
  rw [AddressSpace.push_zero_getD]
  have hsum' : ∑ k, lens' k ≤ Lm := by
    dsimp only [lens']
    rw [sum_update_succ (Finset.mem_univ i) e.lens]
    exact Nat.succ_le_of_lt hsum
  have hnew_lt : e.lens i < lens' i := by
    simpa only [lens', Function.update_self] using Nat.lt_succ_self (e.lens i)
  have hsurv : ∀ (k : Fin B) (j : ℕ), j < e.lens k → j < lens' k →
      slotOf sc lens' k j ≠ slotOf sc lens' i (e.lens i) →
      mem₂ (slotOf sc lens' k j) = e.mem.mem (slotOf sc e.lens k j) := by
    intro k j hj hj' hne
    dsimp only [mem₂, mem₁, sched, growSchedule]
    rw [Function.update_of_ne hne, evalRelocOps_relocTarget_surviving sc hsum.le hsum'
      (Nat.le_succ L) (sum_update_succ (Finset.mem_univ i) e.lens).le _ 0 hj hj',
      Function.update_of_ne (Nat.ne_of_lt (slotOf_lt sc hj))]
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    refine AddressSpace.ext rfl (by
      dsimp only [abs, lens']
      exact Function.update_self k (e.lens k + 1) e.lens) (funext fun j => ?_)
    dsimp only [abs, lens']
    simp only [Function.update_self]
    by_cases hj : j < e.lens k
    · have hj' : j < Function.update e.lens k (e.lens k + 1) k := by
        rw [Function.update_self]
        omega
      have hj_ne : j ≠ e.lens k := Nat.ne_of_lt hj
      rw [ite_eq_left (by omega : j < e.lens k + 1), Function.update_of_ne hj_ne, ite_eq_left hj]
      have hne_slot : slotOf sc lens' k j ≠ slotOf sc lens' k (e.lens k) := fun heq =>
        hj_ne (slotOf_injective sc hsum' hj' hnew_lt heq).2
      exact hsurv k j hj hj' hne_slot
    · by_cases hjeq : j = e.lens k
      · subst hjeq
        rw [ite_eq_left (Nat.lt_succ_self _), Function.update_self]
        exact Function.update_self _ 0 mem₁
      · have hnot : ¬ j < e.lens k + 1 := by omega
        rw [ite_eq_right hnot, Function.update_of_ne hjeq, ite_eq_right hj]
  · rw [Function.update_of_ne hk]
    refine AddressSpace.ext rfl (by
      dsimp only [abs, lens']
      exact Function.update_of_ne hk (e.lens i + 1) e.lens) (funext fun j => ?_)
    dsimp only [abs, lens']
    simp only [Function.update_of_ne hk]
    by_cases hj : j < e.lens k
    · have hj' : j < Function.update e.lens i (e.lens i + 1) k := by
        rwa [Function.update_of_ne hk]
      rw [ite_eq_left hj, ite_eq_left hj]
      have hne_slot : slotOf sc lens' k j ≠ slotOf sc lens' i (e.lens i) := fun heq =>
        hk (slotOf_injective sc hsum' hj' hnew_lt heq).1
      exact hsurv k j hj hj' hne_slot
    · rw [ite_eq_right hj, ite_eq_right hj]

/-- Running `shrinkSchedule` on branch `i` (`1 ≤ e.lens i`) and clearing backing slot `L - 1`
abstracts to popping the last cell of branch `i`. -/
theorem abs_shrink_eq (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {e : ExtLenBackingState B} (i : Fin B) (hsum : ∑ k, e.lens k ≤ Lm) (hpos : 1 ≤ e.lens i) :
    let L := ∑ k, e.lens k
    let lens' := Function.update e.lens i (e.lens i - 1)
    let sched := shrinkSchedule sc e.lens i
    let mem₁ := (evalRelocOps L sched.2 sched.1 0 (e.mem.mem, 0)).1
    let mem₂ := Function.update mem₁ (L - 1) 0
    abs c sc ⟨⟨c, L - 1, mem₂⟩, lens'⟩ =
      Function.update (abs c sc e) i ((abs c sc e i).pop?.getD (abs c sc e i)) := by
  intro L lens' sched mem₁ mem₂
  have hpop : (abs c sc e i).pop? =
      some ⟨c, e.lens i - 1, Function.update (abs c sc e i).mem (e.lens i - 1) 0⟩ :=
    AddressSpace.pop?_eq_some.mpr ⟨hpos, rfl⟩
  rw [hpop, Option.getD_some]
  have hsum' : ∑ k, lens' k ≤ Lm := by
    dsimp only [lens']
    rw [sum_update_pred (Finset.mem_univ i) e.lens hpos]
    exact (Nat.sub_le L 1).trans hsum
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    refine AddressSpace.ext rfl (by
      dsimp only [abs, lens']
      exact Function.update_self k (e.lens k - 1) e.lens) (funext fun j => ?_)
    dsimp only [abs, lens']
    simp only [Function.update_self]
    by_cases hj' : j < e.lens k - 1
    · have hj : j < e.lens k := by omega
      have hj'_upd : j < lens' k := by
        dsimp only [lens']
        rwa [Function.update_self]
      have hj_ne : j ≠ e.lens k - 1 := Nat.ne_of_lt hj'
      rw [ite_eq_left hj', Function.update_of_ne hj_ne, ite_eq_left hj]
      have hne_last : slotOf sc lens' k j ≠ L - 1 := by
        have hlt := slotOf_lt sc hj'_upd
        dsimp only [lens'] at hlt
        rw [sum_update_pred (Finset.mem_univ k) e.lens hpos] at hlt
        exact Nat.ne_of_lt hlt
      dsimp only [mem₂, mem₁, sched, shrinkSchedule]
      rw [Function.update_of_ne hne_last, evalRelocOps_relocTarget_surviving sc hsum hsum'
        le_rfl ((sum_update_pred (Finset.mem_univ k) e.lens hpos).symm ▸ Nat.sub_le L 1)
        _ 0 hj hj'_upd]
    · rw [ite_eq_right hj']
      by_cases hjeq : j = e.lens k - 1
      · subst hjeq
        exact (Function.update_self (e.lens k - 1) 0 (abs c sc e k).mem).symm
      · rw [Function.update_of_ne hjeq, ite_eq_right (by omega)]
  · rw [Function.update_of_ne hk]
    refine AddressSpace.ext rfl (by
      dsimp only [abs, lens']
      exact Function.update_of_ne hk (e.lens i - 1) e.lens) (funext fun j => ?_)
    dsimp only [abs, lens']
    simp only [Function.update_of_ne hk]
    by_cases hj : j < e.lens k
    · have hj' : j < lens' k := by
        dsimp only [lens']
        rwa [Function.update_of_ne hk]
      rw [ite_eq_left hj, ite_eq_left hj]
      have hne_last : slotOf sc lens' k j ≠ L - 1 := by
        have hlt := slotOf_lt sc hj'
        dsimp only [lens'] at hlt
        rw [sum_update_pred (Finset.mem_univ i) e.lens hpos] at hlt
        exact Nat.ne_of_lt hlt
      dsimp only [mem₂, mem₁, sched, shrinkSchedule]
      rw [Function.update_of_ne hne_last, evalRelocOps_relocTarget_surviving sc hsum hsum'
        le_rfl ((sum_update_pred (Finset.mem_univ i) e.lens hpos).symm ▸ Nat.sub_le L 1)
        _ 0 hj hj']
    · rw [ite_eq_right hj, ite_eq_right hj]

/-- Masked read-modify-write on backing slot `slotOf sc lens i j` preserves `Inv` and abstracts
to `(branchBankStep (abs c sc ⟨mem, lens⟩) (.rmw i j mask val)).1`. -/
theorem abs_rmw_eq {c B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {mem : AddressSpace} {lens : Fin B → ℕ} {i : Fin B} {j mask val : ℕ}
    (hinv : Inv c B Lm ⟨mem, lens⟩) (hj : j < lens i) (hmask : Fits c mask) :
    let old := mem.mem (slotOf sc lens i j)
    let newVal := maskUpdate old mask val
    let mem' : AddressSpace :=
      ⟨c, mem.frontier, Function.update mem.mem (slotOf sc lens i j) newVal⟩
    Inv c B Lm ⟨mem', lens⟩ ∧
      abs c sc ⟨mem', lens⟩ = (branchBankStep (abs c sc ⟨mem, lens⟩) (.rmw i j mask val)).1 := by
  intro old newVal mem'
  have hfit_new : Fits c newVal :=
    maskUpdate_lt_two_pow val (hinv.width_eq ▸ hinv.bounded.mem_fits (slotOf sc lens i j)) hmask
  have hrmw := step_rmw_eq (e := ⟨mem, lens⟩) hinv.width_eq hinv.bounded
    (hinv.frontier_eq.symm ▸ slotOf_lt sc hj) hmask (val := val)
  have hwr : (abs c sc ⟨mem, lens⟩ i).write? j newVal =
      some ⟨c, lens i, Function.update (abs c sc ⟨mem, lens⟩ i).mem j newVal⟩ :=
    AddressSpace.write?_eq_some.mpr ⟨hj, hfit_new, rfl⟩
  refine ⟨⟨rfl, hrmw.2, hinv.frontier_eq, hinv.sum_le⟩, ?_⟩
  dsimp only [branchBankStep]
  rw [show (abs c sc ⟨mem, lens⟩ i).mem j = old from ite_eq_left hj, hwr, Option.getD_some]
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    refine AddressSpace.ext rfl rfl (funext fun j' => ?_)
    dsimp only [abs, mem']
    by_cases hj' : j' < lens k
    · by_cases hjeq : j' = j
      · subst hjeq
        rw [ite_eq_left hj', Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hjeq, ite_eq_left hj', ite_eq_left hj',
          Function.update_of_ne fun heq => hjeq (slotOf_injective sc hinv.sum_le hj' hj heq).2]
    · rw [Function.update_of_ne fun (h : j' = j) => hj' (h ▸ hj), ite_eq_right hj',
        ite_eq_right hj']
  · rw [Function.update_of_ne hk]
    refine AddressSpace.ext rfl rfl (funext fun j' => ?_)
    dsimp only [abs, mem']
    split_ifs with hj'
    · rw [Function.update_of_ne fun heq => hk (slotOf_injective sc hinv.sum_le hj' hj heq).1]
    · rfl

private theorem clientHistory_grow (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (i : Fin B) :
    let lens' := Function.update e.lens i (e.lens i + 1)
    let sched := growSchedule sc e.lens i
    let e₁ := ((ExtLenBackingSpec c B Lm).stepFn e .grow).1
    (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc (.grow i)) =
      [.readLens, .grow] ++
        (ExtLenBackingSpec c B Lm).clientHistory e₁
          (runReloc (B := B) c ((∑ k, e.lens k) + 1) sched.2 sched.1 0 0) ++
        [.rmw (slotOf sc lens' i (e.lens i)) (2 ^ c - 1) 0, .setLens lens'] := by
  have hstep_read : extLenBackingStep e .readLens = (e, e.lens) := rfl
  simp only [methods, StateTransitionSpec.clientHistory_bind,
    StateTransitionSpec.clientHistory_pure]
  rw [clientHistory_callBacking _ .readLens, clientState_callBacking _ .readLens,
    clientResult_callBacking _ .readLens, hstep_read]
  dsimp only
  rw [clientHistory_callBacking _ .grow, clientState_callBacking _ .grow,
    clientHistory_callBacking _ (.rmw _ _ _), clientState_callBacking _ (.rmw _ _ _),
    clientHistory_callBacking _ (.setLens _)]
  simp only [List.cons_append, List.nil_append, List.append_nil, StateTransitionSpec.stepFn]

private theorem clientHistory_shrink (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (i : Fin B) :
    let lens' := Function.update e.lens i (e.lens i - 1)
    let sched := shrinkSchedule sc e.lens i
    (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc (.shrink i)) =
      [.readLens] ++
        (ExtLenBackingSpec c B Lm).clientHistory e
          (runReloc (B := B) c (∑ k, e.lens k) sched.2 sched.1 0 0) ++
        [.shrink, .setLens lens'] := by
  have hstep_read : extLenBackingStep e .readLens = (e, e.lens) := rfl
  simp only [methods, StateTransitionSpec.clientHistory_bind]
  rw [clientHistory_callBacking _ .readLens, clientState_callBacking _ .readLens,
    clientResult_callBacking _ .readLens, hstep_read]
  dsimp only
  rw [clientHistory_callBacking _ .shrink, clientState_callBacking _ .shrink,
    clientHistory_callBacking _ (.setLens _)]
  simp only [List.cons_append, List.nil_append]

private def MethodOk (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (o : BranchBankOp B) : Prop :=
  let p := methods c sc o
  (ExtLenBackingSpec c B Lm).ValidHistory e
      ((ExtLenBackingSpec c B Lm).clientHistory e p) ∧
    branchBankStep (abs c sc e) o =
      (abs c sc ((ExtLenBackingSpec c B Lm).clientState e p),
        (ExtLenBackingSpec c B Lm).clientResult e p) ∧
    Inv c B Lm ((ExtLenBackingSpec c B Lm).clientState e p)

private theorem methodOk_of_runsTo {c B Lm : ℕ} {sc : Scheme (B * Lm) Lm}
    {e e' : ExtLenBackingState B} {o : BranchBankOp B} {res : o.Result}
    (hr : RunsTo (c := c) (B := B) (Lm := Lm) e (methods c sc o) e' res)
    (hstep : branchBankStep (abs c sc e) o = (abs c sc e', res))
    (hinv : Inv c B Lm e') : MethodOk c sc e o := by
  refine ⟨hr.1, ?_, ?_⟩
  · rw [hr.2.1, hr.2.2]
    exact hstep
  · rw [hr.2.1]
    exact hinv

private theorem methods_rmw_spec (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {e : ExtLenBackingState B} {i : Fin B} {j mask val : ℕ}
    (he : Inv c B Lm e) (hj : j < e.lens i) (hmask : Fits c mask) (hval : Fits c val) :
    MethodOk c sc e (.rmw i j mask val) := by
  let addr := slotOf sc e.lens i j
  have haddr : addr < e.mem.frontier := he.frontier_eq.symm ▸ slotOf_lt sc hj
  have hrmw := step_rmw_eq he.width_eq he.bounded haddr hmask (val := val)
  have habs := abs_rmw_eq sc he hj hmask (val := val)
  have habs_old : (abs c sc e i).mem j = e.mem.mem addr := ite_eq_left hj
  refine methodOk_of_runsTo ?_ (Prod.ext habs.2.symm habs_old) habs.1
  exact runsTo_readLens_bind
    (runsTo_callBacking_eq (.rmw addr mask val) ⟨haddr, hmask, hval⟩ hrmw.1)

private theorem methods_grow_spec (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {e : ExtLenBackingState B} {i : Fin B}
    (he : Inv c B Lm e) (hsum : ∑ k, e.lens k < Lm) :
    MethodOk c sc e (.grow i) := by
  let L := ∑ k, e.lens k
  let lens' := Function.update e.lens i (e.lens i + 1)
  let sched := growSchedule sc e.lens i
  let e₁ : ExtLenBackingState B := ⟨⟨c, L + 1, Function.update e.mem.mem L 0⟩, e.lens⟩
  have hpush : e.mem.push? 0 = some e₁.mem :=
    AddressSpace.push?_eq_some.mpr ⟨he.width_eq ▸ fits_zero c,
      AddressSpace.ext he.width_eq (by rw [he.frontier_eq]) (by rw [he.frontier_eq])⟩
  obtain ⟨hv_r, _, hs_r, hb_r, _⟩ := runReloc_spec (c := c) (B := B) (Lm := Lm) (n' := L + 1)
    sched.2 sched.1 0 0 (e := e₁) rfl (he.bounded.push? hpush) (fits_zero c) le_rfl
    (fun t ht => growSchedule_code_lt sc e.lens i (by simpa only [Nat.zero_add] using ht))
  rw [hs_r] at hb_r
  let newSlot := slotOf sc lens' i (e.lens i)
  have hnew_lt : newSlot < e₁.mem.frontier := by
    simpa only [lens', sum_update_succ (Finset.mem_univ i) e.lens] using
      slotOf_lt sc (lens := lens') (i := i)
        (j := e.lens i) (by simpa only [lens', Function.update_self] using Nat.lt_succ_self _)
  have hrmw := step_rmw_eq rfl hb_r hnew_lt (Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos) (val := 0)
  rw [maskUpdate_two_pow_sub_one _ (hb_r.mem_fits newSlot),
    Nat.mod_eq_of_lt (fits_zero c)] at hrmw
  have hstep_grow := congrArg (fun (x : Option AddressSpace) =>
    (ExtLenBackingState.mk (x.getD e.mem) e.lens, e.mem.frontier)) hpush
  have hsum' : ∑ k, lens' k ≤ Lm :=
    (sum_update_succ (Finset.mem_univ i) e.lens).symm ▸ Nat.succ_le_of_lt hsum
  refine methodOk_of_runsTo ?_ (Prod.ext (abs_grow_eq c sc i hsum).symm rfl)
    ⟨rfl, hrmw.2, (sum_update_succ (Finset.mem_univ i) e.lens).symm, hsum'⟩
  exact runsTo_readLens_bind
    (runsTo_bind (runsTo_callBacking_eq .grow (he.frontier_eq ▸ hsum : e.mem.frontier < Lm)
        hstep_grow)
      (runsTo_bind ⟨hv_r, hs_r, rfl⟩
        (runsTo_bind (runsTo_callBacking_eq (.rmw newSlot (2 ^ c - 1) 0)
            ⟨hnew_lt, Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos, fits_zero c⟩ hrmw.1)
          (runsTo_bind (runsTo_callBacking (.setLens lens') hsum') (runsTo_pure (e.lens i))))))

private theorem methods_shrink_spec (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {e : ExtLenBackingState B} {i : Fin B}
    (he : Inv c B Lm e) (hpos : 1 ≤ e.lens i) :
    MethodOk c sc e (.shrink i) := by
  let L := ∑ k, e.lens k
  let lens' := Function.update e.lens i (e.lens i - 1)
  let sched := shrinkSchedule sc e.lens i
  obtain ⟨hv_r, _, hs_r, hb_r, _⟩ := runReloc_spec (c := c) (B := B) (Lm := Lm) (n' := L)
    sched.2 sched.1 0 0 (e := e) he.width_eq he.bounded (fits_zero c) he.frontier_eq.symm.le
    (fun t ht => shrinkSchedule_code_lt sc e.lens i (by simpa only [Nat.zero_add] using ht))
  let mem₁ := (evalRelocOps L sched.2 sched.1 0 (e.mem.mem, 0)).1
  have he₁_eq : (ExtLenBackingSpec c B Lm).clientState e
      (runReloc (B := B) c L sched.2 sched.1 0 0) = ⟨⟨c, L, mem₁⟩, e.lens⟩ :=
    hs_r.trans (by rw [he.frontier_eq])
  rw [he₁_eq] at hb_r
  have hLpos : 1 ≤ L := hpos.trans (len_le_sum e.lens i)
  have hpop : (⟨c, L, mem₁⟩ : AddressSpace).pop? =
      some ⟨c, L - 1, Function.update mem₁ (L - 1) 0⟩ :=
    AddressSpace.pop?_eq_some.mpr ⟨hLpos, rfl⟩
  have hstep_shrink := congrArg (fun (x : Option AddressSpace) =>
    (ExtLenBackingState.mk (x.getD ⟨c, L, mem₁⟩) e.lens, ())) hpop
  have hsum' : ∑ k, lens' k ≤ Lm :=
    (sum_update_pred (Finset.mem_univ i) e.lens hpos).symm ▸ (Nat.sub_le L 1).trans he.sum_le
  refine methodOk_of_runsTo ?_ (Prod.ext (abs_shrink_eq c sc i he.sum_le hpos).symm rfl)
    ⟨rfl, hb_r.pop? hpop, (sum_update_pred (Finset.mem_univ i) e.lens hpos).symm, hsum'⟩
  exact runsTo_readLens_bind (runsTo_bind ⟨hv_r, he₁_eq, rfl⟩
    (runsTo_bind (runsTo_callBacking_eq .shrink hLpos hstep_shrink)
      (runsTo_callBacking (.setLens lens') hsum')))

private theorem methods_spec (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    {e : ExtLenBackingState B} (o : BranchBankOp B) (he : Inv c B Lm e)
    (hv : branchBankValid c Lm (abs c sc e) o) : MethodOk c sc e o := by
  cases o with
  | rmw _ _ _ _ =>
    obtain ⟨hj, hmask, hval⟩ := hv
    exact methods_rmw_spec c sc he hj hmask hval
  | len _ => exact ⟨⟨trivial, trivial⟩, rfl, he⟩
  | grow _ => exact methods_grow_spec c sc he hv
  | shrink _ => exact methods_shrink_spec c sc he hv

/-- The tail-free `B`-way adapter refines `BranchBankSpec c B Lm` over `ExtLenBackingSpec c B Lm`
for every fixed dynamic-matching scheme `sc` (semantic simulation part of
[LiLiangYuZhou2024, Section 3.3, Lemma 3.6]). -/
@[expose] def refinement (c B Lm : ℕ) (sc : Scheme (B * Lm) Lm) :
    Refinement (BranchBankSpec c B Lm) (ExtLenBackingSpec c B Lm) :=
  Refinement.ofFn (methods c sc) (Inv c B Lm) (abs c sc)
    (fun o he hv => by refine (methods_spec c sc o he hv).1)
    (fun o he hv => by refine (methods_spec c sc o he hv).2)

/-! ## Exact operation counts and amortized certificates -/

/-- A branch `rmw` reads the external lengths once and issues a single `rmw` at `slotOf`. -/
theorem clientHistory_rmw (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (i : Fin B) (j mask val : ℕ) :
    (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc (.rmw i j mask val)) =
      [.readLens, .rmw (slotOf sc e.lens i j) mask val] := by
  rfl

/-- A branch `len` query issues only a single external `readLens` call. -/
theorem clientHistory_len (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (i : Fin B) :
    (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc (.len i)) = [.readLens] := by
  rfl

private theorem methods_costs (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (o : BranchBankOp B) :
    let os := (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc o)
    (ExtLenBackingSpec c B Lm).totalCost accessCharge e os = opAccesses sc (abs c sc e) o ∧
      (ExtLenBackingSpec c B Lm).totalCost resizeCharge e os = opResizes (abs c sc e) o ∧
      (ExtLenBackingSpec c B Lm).totalCost (fun _ _ => 1) e os =
        opAccesses sc (abs c sc e) o + 2 * opResizes (abs c sc e) o + 1 := by
  cases o with
  | rmw i j mask val =>
    rw [clientHistory_rmw]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      accessCharge, resizeCharge, opAccesses, opResizes]
    exact ⟨trivial, trivial, trivial⟩
  | len i =>
    rw [clientHistory_len]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      accessCharge, resizeCharge, opAccesses, opResizes]
    exact ⟨trivial, trivial, trivial⟩
  | grow i =>
    dsimp only
    rw [clientHistory_grow, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append]
    have hrun : ((ExtLenBackingSpec c B Lm).run e [.readLens, .grow]).1 =
        ((ExtLenBackingSpec c B Lm).stepFn e .grow).1 := rfl
    obtain ⟨ha, hr, hc, _⟩ := runReloc_history (c := c) (Lm := Lm)
      (n' := (∑ k, e.lens k) + 1) (growSchedule sc e.lens i).2 (growSchedule sc e.lens i).1 0 0
      ((ExtLenBackingSpec c B Lm).stepFn e .grow).1
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      accessCharge, resizeCharge, opAccesses, opResizes, growAccesses, abs]
    have heta : (fun k => e.lens k) = e.lens := rfl
    rw [hrun, ha, hr, hc, heta]
    exact ⟨by omega, rfl, by omega⟩
  | shrink i =>
    dsimp only
    rw [clientHistory_shrink, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.totalCost_append]
    have hrun : ((ExtLenBackingSpec c B Lm).run e [.readLens]).1 = e := rfl
    obtain ⟨ha, hr, hc, _⟩ := runReloc_history (c := c) (Lm := Lm)
      (n' := ∑ k, e.lens k) (shrinkSchedule sc e.lens i).2 (shrinkSchedule sc e.lens i).1 0 0 e
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      accessCharge, resizeCharge, opAccesses, opResizes, shrinkAccesses, abs]
    have heta : (fun k => e.lens k) = e.lens := rfl
    rw [hrun, ha, hr, hc, heta]
    exact ⟨by omega, rfl, by omega⟩

/-- Exact backing-space cell-access count of every adapter method: `1` for `rmw`, `0` for `len`,
`growAccesses` for `grow`, and `shrinkAccesses` for `shrink`. -/
theorem totalCost_accessCharge (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (o : BranchBankOp B) :
    (ExtLenBackingSpec c B Lm).totalCost accessCharge e
      ((ExtLenBackingSpec c B Lm).clientHistory e (methods c sc o)) =
      opAccesses sc (abs c sc e) o :=
  let ⟨h, _, _⟩ := methods_costs c sc e o
  h

/-- Exact backing-space resize count of every adapter method: `1` for `grow` and `shrink`, and `0`
for `rmw` and `len`. -/
theorem totalCost_resizeCharge (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (o : BranchBankOp B) :
    (ExtLenBackingSpec c B Lm).totalCost resizeCharge e
      ((ExtLenBackingSpec c B Lm).clientHistory e (methods c sc o)) =
      opResizes (abs c sc e) o :=
  let ⟨_, h, _⟩ := methods_costs c sc e o
  h

/-- Exact total lower-interface call count of every adapter method (including external length
metadata calls), for composing with `Refinement.Amortized.glue`. -/
theorem totalCost_calls (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (o : BranchBankOp B) :
    (ExtLenBackingSpec c B Lm).totalCost (fun _ _ => 1) e
      ((ExtLenBackingSpec c B Lm).clientHistory e (methods c sc o)) =
      opAccesses sc (abs c sc e) o + 2 * opResizes (abs c sc e) o + 1 :=
  let ⟨_, _, h⟩ := methods_costs c sc e o
  h

/-- Growing a branch never issues a backing `shrink` (so its unique resize is a `grow`). -/
theorem shrink_notMem_clientHistory_grow (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (i : Fin B) :
    ExtLenBackingOp.shrink ∉
      (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc (.grow i)) := by
  rw [clientHistory_grow]
  obtain ⟨_, _, _, hmem⟩ := runReloc_history (c := c) (Lm := Lm)
    (n' := (∑ k, e.lens k) + 1) (growSchedule sc e.lens i).2 (growSchedule sc e.lens i).1 0 0
    ((ExtLenBackingSpec c B Lm).stepFn e .grow).1
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (((h | h) | h) | (h | h))
  · cases h
  · cases h
  · exact (hmem _ h).2 rfl
  · cases h
  · cases h

/-- Shrinking a branch never issues a backing `grow` (so its unique resize is a `shrink`). -/
theorem grow_notMem_clientHistory_shrink (c : ℕ) {B Lm : ℕ} (sc : Scheme (B * Lm) Lm)
    (e : ExtLenBackingState B) (i : Fin B) :
    ExtLenBackingOp.grow ∉
      (ExtLenBackingSpec c B Lm).clientHistory e (methods c sc (.shrink i)) := by
  rw [clientHistory_shrink]
  obtain ⟨_, _, _, hmem⟩ := runReloc_history (c := c) (Lm := Lm)
    (n' := ∑ k, e.lens k) (shrinkSchedule sc e.lens i).2 (shrinkSchedule sc e.lens i).1 0 0 e
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro ((h | h) | (h | h))
  · cases h
  · exact (hmem _ h).1 rfl
  · cases h
  · cases h

/-- Zero-potential `Refinement.Amortized` certificate for backing-space cell accesses. -/
theorem refinement_access_amortized (c B Lm : ℕ) (sc : Scheme (B * Lm) Lm) :
    (refinement c B Lm sc).Amortized accessCharge (opAccesses sc) (fun _ => 0) :=
  Refinement.Amortized.ofFn fun {e} o _ _ =>
    Nat.le_of_eq (congrArg (· + 0) (totalCost_accessCharge c sc e o))

/-- Zero-potential `Refinement.Amortized` certificate for backing-space resizes. -/
theorem refinement_resize_amortized (c B Lm : ℕ) (sc : Scheme (B * Lm) Lm) :
    (refinement c B Lm sc).Amortized resizeCharge opResizes (fun _ => 0) :=
  Refinement.Amortized.ofFn fun {e} o _ _ =>
    Nat.le_of_eq (congrArg (· + 0) (totalCost_resizeCharge c sc e o))

/-- Zero-potential `Refinement.Amortized` certificate for total lower-interface calls (including
weight-zero metadata calls), enabling `Refinement.Amortized.glue`. -/
theorem refinement_calls_amortized (c B Lm : ℕ) (sc : Scheme (B * Lm) Lm) :
    (refinement c B Lm sc).Amortized (fun _ _ => 1)
      (fun s o => opAccesses sc s o + 2 * opResizes s o + 1) (fun _ => 0) :=
  Refinement.Amortized.ofFn fun {e} o _ _ =>
    Nat.le_of_eq (congrArg (· + 0) (totalCost_calls c sc e o))

private example :
    let s₀ : AddressSpaceStore (Fin 1) := fun _ => AddressSpace.empty 0
    let s₁ : AddressSpaceStore (Fin 1) := fun _ => ⟨0, 1, fun _ => 0⟩
    Inv 0 0 0 ⟨AddressSpace.empty 0, fun _ => 0⟩ ∧
      ¬ Inv 0 1 2 ⟨AddressSpace.empty 0, fun _ => 1⟩ ∧
      branchBankValid 0 0 s₀ (.len 0) ∧
      ¬ branchBankValid 0 0 s₀ (.grow 0) ∧
      ¬ branchBankValid 0 0 s₀ (.shrink 0) ∧
      branchBankValid 0 2 s₀ (.grow 0) ∧
      branchBankValid 0 2 s₁ (BranchBankOp.read 0 0) ∧
      branchBankValid 0 2 s₁ (BranchBankOp.write 0 0 0 0) ∧
      ¬ branchBankValid 0 2 s₁ (BranchBankOp.write 0 0 0 1) := by
  intro s₀ _
  refine ⟨inv_empty 0 0 0, fun h => ?_, trivial, Nat.not_lt_zero _, Nat.not_succ_le_zero 0, ?_,
    ⟨Nat.zero_lt_one, fits_zero 0, fits_zero 0⟩,
    ⟨Nat.zero_lt_one, fits_zero 0, fits_zero 0⟩,
    fun ⟨_, _, hv⟩ => (show ¬ (1 < 2 ^ 0) by decide) hv⟩
  · have hf := h.frontier_eq
    dsimp only [AddressSpace.empty] at hf
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_one] at hf
    exact Nat.zero_ne_one hf
  · dsimp only [branchBankValid, s₀, AddressSpace.empty]
    rw [Finset.sum_const_zero]
    decide

private example {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {lens : Fin B → ℕ} (i : Fin B)
    (hsum : ∑ k, lens k < Lm) :
    let lens' := Function.update lens i (lens i + 1)
    relocTarget sc lens lens' (slotOf sc lens' i (lens i)) = 0 := by
  intro lens'
  have hsum' : ∑ k, lens' k ≤ Lm := by
    dsimp only [lens']
    rw [sum_update_succ (Finset.mem_univ i) lens]
    exact Nat.succ_le_of_lt hsum
  have hnew : lens i < lens' i := by
    dsimp only [lens']
    rw [Function.update_self]
    exact Nat.lt_succ_self _
  exact relocTarget_eq_zero_of_forall_ne sc lens lens' fun _ _ hj hj' heq => by
    obtain ⟨hi, hjeq⟩ := slotOf_injective sc hsum' hj' hnew heq
    subst hi
    rw [hjeq] at hj
    exact Nat.lt_irrefl _ hj

private example {B Lm : ℕ} (sc : Scheme (B * Lm) Lm) {lens : Fin B → ℕ} (i : Fin B)
    (hpos : 1 ≤ lens i) :
    relocTarget sc lens (Function.update lens i (lens i - 1)) ((∑ k, lens k) - 1) = 0 :=
  relocTarget_eq_zero_of_forall_ne sc lens _ fun _ _ _ hj' heq => by
    have hlt := slotOf_lt sc hj'
    rw [sum_update_pred (Finset.mem_univ i) lens hpos, heq] at hlt
    exact Nat.lt_irrefl _ hlt

private example (sc : Scheme (2 * 3) 3) :
    let e : ExtLenBackingState 2 := ⟨⟨1, 2, fun k => if k = 0 then 1 else 0⟩, fun _ => 1⟩
    Inv 1 2 3 e ∧
      e.mem.frontier * 1 = ∑ i : Fin 2, (abs 1 sc e i).frontier * 1 ∧
      branchBankValid 1 3 (abs 1 sc e) (.grow 1) ∧
      branchBankValid 1 3 (abs 1 sc e) (BranchBankOp.write 1 0 0 1) ∧
      ¬ branchBankValid 1 3 (abs 1 sc e) (BranchBankOp.write 1 0 0 2) := by
  intro e
  have he : Inv 1 2 3 e := by
    refine ⟨rfl, ⟨fun a ha => ?_, fun a ha => ?_⟩, by decide, by decide⟩
    · by_cases ha0 : a = 0
      · subst ha0
        decide
      · dsimp only [e]
        rw [ite_eq_right ha0]
        decide
    · dsimp only [e] at ha ⊢
      rw [ite_eq_right (by omega)]
  refine ⟨he, bitSpace_eq_sum sc he, ?_, ?_, fun ⟨_, _, hv⟩ => (show ¬ (2 < 2 ^ 1) by decide) hv⟩
  · dsimp only [branchBankValid, abs, e]
    decide
  · refine ⟨?_, Nat.sub_lt (Nat.two_pow_pos 1) Nat.one_pos, by decide⟩
    dsimp only [abs, e]
    decide

private example :
    let sc : Scheme (2 * 3) 3 := fun _ => Equiv.refl _
    let e₀ : ExtLenBackingState 2 := ⟨AddressSpace.empty 4, fun _ => 0⟩
    let p : (BranchBankSpec 4 2 3).Client ℕ := do
      let _ ← PFunctor.FreeM.lift (P := (BranchBankSpec 4 2 3).signature) (.grow 0)
      let _ ← PFunctor.FreeM.lift (P := (BranchBankSpec 4 2 3).signature)
        (BranchBankOp.write 4 0 0 9)
      let v ← PFunctor.FreeM.lift (P := (BranchBankSpec 4 2 3).signature) (BranchBankOp.read 0 0)
      let _ ← PFunctor.FreeM.lift (P := (BranchBankSpec 4 2 3).signature) (.grow 1)
      let _ ← PFunctor.FreeM.lift (P := (BranchBankSpec 4 2 3).signature) (.shrink 0)
      pure v
    (ExtLenBackingSpec 4 2 3).clientResult e₀ (Cslib.DataStructure.link (methods 4 sc) p) = 9 ∧
      Inv 4 2 3
        ((ExtLenBackingSpec 4 2 3).clientState e₀
          (Cslib.DataStructure.link (methods 4 sc) p)) := by
  intro sc e₀ p
  have h9 : Fits 4 9 := by decide
  have hm : maskUpdate 0 (2 ^ 4 - 1) 9 = 9 := by
    rw [maskUpdate_two_pow_sub_one 9 (fits_zero 4), Nat.mod_eq_of_lt h9]
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hsim := (refinement 4 2 3 sc).simulates_client p (inv_empty 4 2 3) (by
    dsimp only [refinement]
    rw [abs_empty]
    simp only [p, BranchBankSpec, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.runClient_pure',
      StateTransitionSpec.validHistory_cons, StateTransitionSpec.validHistory_nil,
      StateTransitionSpec.stepFn, branchBankValid, branchBankStep, AddressSpace.push?,
      AddressSpace.write?, AddressSpace.empty, Function.update_self,
      Function.update_of_ne hne01, Function.update_of_ne hne10, fits_zero,
      h9, hm, and_self, ↓reduceIte, Option.getD_some, Fin.sum_univ_two]
    decide)
  refine ⟨hsim.2.1.trans ?_, hsim.2.2.2⟩
  dsimp only [refinement]
  rw [abs_empty]
  simp only [p, BranchBankSpec, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.runClient_pure',
    StateTransitionSpec.stepFn, branchBankStep, AddressSpace.push?, AddressSpace.write?,
    AddressSpace.empty, Function.update_self, fits_zero, h9, hm, Nat.zero_lt_succ, and_self,
    ↓reduceIte, Option.getD_some]

end MultiAdapter

end Cslib.DataStructure.Succinct

end
