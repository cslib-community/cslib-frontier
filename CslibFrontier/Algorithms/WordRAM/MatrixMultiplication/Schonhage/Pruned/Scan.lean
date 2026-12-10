/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Bounds
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.ArrayAppend
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.FinsetCard

/-!
# Deduplicating timestamped query scans and parent-list accumulation

This module verifies the timestamped query-list memory view, the charged native query scan that
filters and deduplicates child suffixes, and the signed accumulation pass over distinct parent
lists.

## Main definitions

* `PrunedQuery.ScanMemory`: a distinct finite list and its timestamp membership directory.

## Main results

* `PrunedQuery.ScanMemory.insert_new`: the two actual stores preserve the invariant on insertion.
* `PrunedQuery.exec_emit`: one native membership test and optional unique suffix insertion.
* `PrunedQuery.exec_suffix`: one real quotient computation and timestamp insertion.
* `PrunedQuery.exec_selectDigit`, `PrunedQuery.exec_selectDigit_skip`: native child-digit tests.
* `PrunedQuery.exec_scanInsert`: the native filter and timestamp comparisons compute `scanSet`.
* `PrunedQuery.exec_scan`: the fixed native loop reads, filters and deduplicates its source list.
* `PrunedQuery.exec_addValue`: load both signed words, add and store the accumulated word.
* `PrunedQuery.exec_accumulateDispatch`: real digit comparisons select a child's addition.
* `PrunedQuery.exec_accumulateStep`: source indexing, load, digit dispatch and counter advance.
* `PrunedQuery.exec_accumulateLoop`: complete native accumulation over a distinct parent list.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.WordRAM Cslib.WordRAM.Signed Finset

/-! ### Memory invariant of a timestamped query list -/

/-- The occupied output prefix enumerates `S` once, and the timestamp table identifies exactly
its members. Older timestamps may remain elsewhere in the directory. -/
structure ScanMemory (mem : ℕ → ℕ) (out stamps epoch capacity : ℕ) (S : Finset ℕ) : Prop where
  /-- Each listed value is a valid directory index. -/
  bounded : ∀ q ∈ S, q < capacity
  /-- Every timestamp is at most the current epoch. -/
  stamp_le : ∀ q < capacity, mem (stamps + q) ≤ epoch
  /-- The current epoch is exactly the membership marker. -/
  marked : ∀ q < capacity, mem (stamps + q) = epoch ↔ q ∈ S
  /-- The actual occupied prefix is an injective enumeration of the set. -/
  listed : ∃ v : Fin S.card → ℕ, Function.Injective v ∧
    Set.range v = (S : Set ℕ) ∧ (Block.mk out S.card).Realizes mem v

/-- A realized distinct list cannot exceed its concrete directory capacity. -/
theorem ScanMemory.card_le {mem : ℕ → ℕ} {out stamps epoch capacity : ℕ} {S : Finset ℕ}
    (h : ScanMemory mem out stamps epoch capacity S) : S.card ≤ capacity := by
  simpa using Finset.card_le_card fun q hq => Finset.mem_range.mpr (h.bounded q hq)

/-- Agreement on the occupied list and timestamp directory preserves the scan invariant.
Unoccupied list cells have no specified meaning and need not agree. -/
theorem ScanMemory.congr {mem mem' : ℕ → ℕ} {out stamps epoch capacity : ℕ} {S : Finset ℕ}
    (h : ScanMemory mem out stamps epoch capacity S)
    (hlist : ∀ i < S.card, mem' (out + i) = mem (out + i))
    (hstamp : ∀ q < capacity, mem' (stamps + q) = mem (stamps + q)) :
    ScanMemory mem' out stamps epoch capacity S := by
  refine ⟨h.bounded, fun q hq => (hstamp q hq).symm ▸ h.stamp_le q hq, ?_, ?_⟩
  · intro q hq
    rw [hstamp q hq]
    exact h.marked q hq
  · obtain ⟨v, hv, hrange, hreal⟩ := h.listed
    exact ⟨v, hv, hrange, fun i => (hlist i i.isLt).trans (hreal i)⟩

/-- A frame on the occupied output and full timestamp directory retains the semantic view.
The list's dirty tail is deliberately outside the required read set. -/
theorem ScanMemory.keep {mem mem' : ℕ → ℕ} {out stamps epoch capacity : ℕ} {S : Finset ℕ}
    {reads : Set ℕ} (h : ScanMemory mem out stamps epoch capacity S)
    (hf : Set.EqOn mem' mem reads)
    (hlist : Set.Ico out (out + S.card) ⊆ reads)
    (hstamps : Set.Ico stamps (stamps + capacity) ⊆ reads) :
    ScanMemory mem' out stamps epoch capacity S :=
  h.congr (fun i hi => hf (hlist ⟨by omega, by omega⟩))
    (fun q hq => hf (hstamps ⟨by omega, by omega⟩))

/-- Reading the occupied native list gives exactly its represented finite set. -/
theorem ScanMemory.image_read {mem : ℕ → ℕ} {out stamps epoch capacity : ℕ} {S : Finset ℕ}
    (h : ScanMemory mem out stamps epoch capacity S) :
    (Finset.range S.card).image (fun i => mem (out + i)) = S := by
  obtain ⟨v, _, hrange, hreal⟩ := h.listed
  ext q
  simp only [Finset.mem_image, Finset.mem_range]
  rw [← Finset.mem_coe, ← hrange, Set.mem_range]
  exact ⟨fun ⟨i, hi, hq⟩ => ⟨⟨i, hi⟩, (hreal ⟨i, hi⟩).symm.trans hq⟩,
    fun ⟨i, hi⟩ => ⟨i.val, i.isLt, (hreal i).trans hi⟩⟩

/-- Occupied native list positions store different codes. -/
theorem ScanMemory.injOn_read {mem : ℕ → ℕ} {out stamps epoch capacity : ℕ} {S : Finset ℕ}
    (h : ScanMemory mem out stamps epoch capacity S) :
    Set.InjOn (fun i => mem (out + i)) {i | i < S.card} := by
  obtain ⟨v, hv, _, hreal⟩ := h.listed
  exact fun i hi j hj he =>
    congrArg Fin.val (hv ((hreal ⟨i, hi⟩).symm.trans (he.trans (hreal ⟨j, hj⟩))))

/-- An unseen valid code leaves a free output cell for its insertion. -/
theorem ScanMemory.card_lt_of_notMem {mem : ℕ → ℕ} {out stamps epoch capacity : ℕ}
    {S : Finset ℕ} (h : ScanMemory mem out stamps epoch capacity S) {q : ℕ}
    (hq : q < capacity) (hnew : q ∉ S) : S.card < capacity := by
  have hsub : S ⊆ Finset.range capacity := fun a ha => Finset.mem_range.mpr (h.bounded a ha)
  finset_card [Finset.mem_range.mpr hq, Finset.card_range capacity]

/-- A fresh epoch establishes the empty directory without clearing its cells. -/
theorem ScanMemory.empty {mem : ℕ → ℕ} {out stamps epoch capacity : ℕ}
    (h : ∀ q < capacity, mem (stamps + q) < epoch) :
    ScanMemory mem out stamps epoch capacity ∅ :=
  ⟨by simp, fun q hq => (h q hq).le, fun q hq => by simp [Nat.ne_of_lt (h q hq)],
    Fin.elim0, fun i => i.elim0, Set.ext fun _ => by simp, fun i => i.elim0⟩

/-- Append one previously unseen code, then mark its directory entry. Disjointness of the
two concrete blocks ensures that neither store corrupts the other representation. -/
theorem ScanMemory.insert_new {mem : ℕ → ℕ} {out stamps epoch capacity : ℕ} {S : Finset ℕ}
    (h : ScanMemory mem out stamps epoch capacity S) {q : ℕ} (hq : q < capacity)
    (hnew : q ∉ S) (hsep : out + capacity ≤ stamps ∨ stamps + capacity ≤ out) :
    ScanMemory
      (Function.update (Function.update mem (out + S.card) q) (stamps + q) epoch)
      out stamps epoch capacity (insert q S) := by
  have hcard := h.card_lt_of_notMem hq hnew
  have haway (a : ℕ) (ha : a < capacity) : stamps + a ≠ out + S.card := by
    rcases hsep with hs | hs <;> omega
  refine ⟨fun a ha => (Finset.mem_insert.mp ha).elim (· ▸ hq) (h.bounded a),
    fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rcases eq_or_ne a q with rfl | he
    · simp
    · simpa only [Function.update_of_ne (by omega : stamps + a ≠ stamps + q),
        Function.update_of_ne (haway a ha)] using h.stamp_le a ha
  · rcases eq_or_ne a q with rfl | he
    · simp
    · simpa only [Function.update_of_ne (by omega : stamps + a ≠ stamps + q),
        Function.update_of_ne (haway a ha), Finset.mem_insert, he, false_or] using h.marked a ha
  · obtain ⟨v, hv, hrange, hreal⟩ := h.listed
    have hown : ¬(Block.mk out (S.card + 1)).Owns (stamps + q) := by
      change ¬(out ≤ stamps + q ∧ stamps + q < out + (S.card + 1))
      rcases hsep with hs | hs <;> omega
    rw [Finset.card_insert_of_notMem hnew]
    refine ⟨Fin.snoc v q, Fin.snoc_injective_iff.mpr
      ⟨hv, by simpa only [hrange, Finset.mem_coe] using hnew⟩, ?_,
      (hreal.snoc q).update_of_not_owns hown epoch⟩
    simp [Fin.range_snoc, hrange]

/-! ### Charged timestamp insertion for native child queries -/

/-- Exactly the registers a timestamp insertion can modify. -/
def EmitLocal (i : Fin registers) : Prop :=
  i = address ∨ i = marker ∨ i = temporary ∨ i = childCount

instance (i : Fin registers) : Decidable (EmitLocal i) :=
  inferInstanceAs (Decidable (i = address ∨ i = marker ∨ i = temporary ∨ i = childCount))

/-- Timestamp insertion performs its real load, comparison, optional stores and increment.
The result states the exact memory update even before a caller supplies array separation. -/
theorem exec_emit {w : ℕ} (x : Data registers) (h1 : x.regs one = 1)
    (hs : Fits w (x.regs stamps + x.regs suffix))
    (hl : Fits w (x.regs childList + x.regs childCount))
    (hn : Fits w (x.regs childCount + 1)) :
    ∃ y, ExecWithin w emit x y 9 ∧
      y.regs childCount =
        (if x.mem (x.regs stamps + x.regs suffix) = x.regs epoch then
          x.regs childCount else x.regs childCount + 1) ∧
      y.mem =
        (if x.mem (x.regs stamps + x.regs suffix) = x.regs epoch then x.mem else
          Function.update
            (Function.update x.mem (x.regs childList + x.regs childCount) (x.regs suffix))
            (x.regs stamps + x.regs suffix) (x.regs epoch)) ∧
      (∀ i, ¬EmitLocal i → y.regs i = x.regs i) := by
  wram_exec [emit, h1, hs, hl, hn]
  all_goals
    refine ⟨by wram_simp; simp [hc], by wram_simp; simp [hc], fun i hi => ?_⟩
    simp only [EmitLocal, not_or] at hi
    rcases hi with ⟨h1', h2', h3', h4'⟩
    wram_simp

/-! ### Charged native suffix selection -/

/-- Registers changed by shortening a query and attempting its insertion. -/
def SuffixLocal (i : Fin registers) : Prop := EmitLocal i ∨ i = suffix

instance (i : Fin registers) : Decidable (SuffixLocal i) :=
  inferInstanceAs (Decidable (EmitLocal i ∨ i = suffix))

/-- The selected suffix is divided from the actual loaded query, then deduplicated by its
actual memory timestamp. No query-set computation is supplied as a hypothesis. -/
theorem exec_suffix {w : ℕ} (child : Bool) (x : Data registers) (q : ℕ)
    (hq : x.regs query = q) (h1 : x.regs one = 1) (h10 : x.regs ten = 10)
    (hs : Fits w (x.regs stamps + shortened child q))
    (hl : Fits w (x.regs childList + x.regs childCount))
    (hn : Fits w (x.regs childCount + 1)) :
    ∃ y, ExecWithin w (putSuffix child) x y 10 ∧ y.regs suffix = shortened child q ∧
      y.regs childCount =
        (if x.mem (x.regs stamps + shortened child q) = x.regs epoch then
          x.regs childCount else x.regs childCount + 1) ∧
      y.mem =
        (if x.mem (x.regs stamps + shortened child q) = x.regs epoch then x.mem else
          Function.update (Function.update x.mem
            (x.regs childList + x.regs childCount) (shortened child q))
            (x.regs stamps + shortened child q) (x.regs epoch)) ∧
      (∀ i, ¬SuffixLocal i → y.regs i = x.regs i) := by
  have hqfit : Fits w (shortened child q) := hs.of_le (by omega)
  cases child <;> (
    unfold putSuffix
    simp only [Bool.false_eq_true, ↓reduceIte]
    wram_exec [hq, h10, (by simpa [shortened] using hqfit : Fits w _)]
    wram_call (exec_emit _ (by wram_simp [h1]) (by wram_simp; simpa [shortened] using hs)
      (by wram_simp; exact hl) (by wram_simp; exact hn)) with y ⟨hc, hm, hf⟩
    wram_simp at hc hm
    refine ⟨by omega, ?_, by simpa [shortened] using hc, by simpa [shortened] using hm,
      fun i hi => ?_⟩
    · simp only [shortened, Bool.false_eq_true, ↓reduceIte]
      regs_frame
    · simp only [SuffixLocal, not_or] at hi
      rw [hf i hi.1]
      wram_simp)

/-- The native child-digit filter, shared by the scan and the accumulation: a selected query
passes the comparison with digit nine, or else the comparison with the current term, and
runs `C`. -/
theorem exec_selectDigit {w T q : ℕ} {C : Code .standard registers} {x y : Data registers}
    (hd : x.regs digit = q % 10) (h9 : x.regs nine = 9) (hsel : selected true (x.regs term) q)
    (hy : ExecWithin w C x y T) :
    ExecWithin w (ram[ if digit = nine then [ ⟪C⟫ ] else [
      if digit = term then [ ⟪C⟫ ] else [ temporary ← temporary ] ] ]) x y (T + 3) := by
  refine WP.execWithin ?_
  by_cases hfirst : q % 10 = 9
  · wram_exec [hd, h9, hfirst]
    wram_call hy
    exact ⟨by omega, trivial⟩
  · have hsecond : q % 10 = x.regs term := hsel.resolve_left hfirst
    wram_exec [hd, h9, hfirst, hsecond]
    wram_call hy
    exact ⟨by omega, trivial⟩

/-- An unselected query fails both comparisons of the child-digit filter and runs its no-op. -/
theorem exec_selectDigit_skip {w q : ℕ} {C : Code .standard registers} {x : Data registers}
    (hd : x.regs digit = q % 10) (h9 : x.regs nine = 9)
    (hsel : ¬selected true (x.regs term) q) :
    ExecWithin w (ram[ if digit = nine then [ ⟪C⟫ ] else [
      if digit = term then [ ⟪C⟫ ] else [ temporary ← temporary ] ] ])
      x (x.set temporary (x.regs temporary)) 5 := by
  have hfirst : q % 10 ≠ 9 := fun h => hsel (Or.inl h)
  have hsecond : q % 10 ≠ x.regs term := fun h => hsel (Or.inr h)
  wram_exec [hd, h9, hfirst, hsecond]

/-- Execute the actual query filter and unique insertion. The numerical selection is proved
from the two real digit comparisons; it is not a supplied child-set certificate. -/
theorem exec_scanDispatch {w : ℕ} (child : Bool) (x : Data registers) (q : ℕ)
    (hq : x.regs query = q) (hdigit : x.regs digit = q % 10)
    (h1 : x.regs one = 1) (h10 : x.regs ten = 10) (h9 : x.regs nine = 9)
    (hs : Fits w (x.regs stamps + shortened child q))
    (hl : Fits w (x.regs childList + x.regs childCount))
    (hn : Fits w (x.regs childCount + 1)) :
    ∃ y, ExecWithin w (scanDispatch child) x y 14 ∧
      y.regs childCount =
        (if selected child (x.regs term) q ∧
            x.mem (x.regs stamps + shortened child q) ≠ x.regs epoch then
          x.regs childCount + 1 else x.regs childCount) ∧
      y.mem =
        (if selected child (x.regs term) q ∧
            x.mem (x.regs stamps + shortened child q) ≠ x.regs epoch then
          Function.update (Function.update x.mem
            (x.regs childList + x.regs childCount) (shortened child q))
            (x.regs stamps + shortened child q) (x.regs epoch) else x.mem) ∧
      (∀ i, ¬SuffixLocal i → y.regs i = x.regs i) := by
  by_cases hsel : selected child (x.regs term) q
  · obtain ⟨y, hy, _, hc, hm, hyr⟩ := exec_suffix child x q hq h1 h10 hs hl hn
    refine ⟨y, ?_, ?_, ?_, hyr⟩
    · cases child
      · exact hy.mono (by decide)
      · exact (exec_selectDigit hdigit h9 hsel hy).mono (by decide)
    · by_cases hseen : x.mem (x.regs stamps + shortened child q) = x.regs epoch <;>
        simpa [hsel, hseen] using hc
    · by_cases hseen : x.mem (x.regs stamps + shortened child q) = x.regs epoch <;>
        simpa [hsel, hseen] using hm
  · obtain rfl : child = true := by cases child <;> simp_all [selected]
    refine ⟨x.set temporary (x.regs temporary),
      (exec_selectDigit_skip hdigit h9 hsel).mono (by decide), ?_, by simp [hsel],
      fun _ _ => by rw [Data.set_eq_self]⟩
    wram_simp
    simp [hsel]

/-- All scan-step scratch registers; caller pointers, counts and the current epoch are kept. -/
def ScanStepLocal (i : Fin registers) : Prop :=
  SuffixLocal i ∨ i = query ∨ i = digit ∨ i = index

instance (i : Fin registers) : Decidable (ScanStepLocal i) :=
  inferInstanceAs (Decidable (SuffixLocal i ∨ i = query ∨ i = digit ∨ i = index))

/-- One complete native scan step includes source indexing, the actual load and digit
computation, conditional deduplicated insertion, and the loop-counter increment. -/
theorem exec_scanStep {w : ℕ} (child : Bool) (x : Data registers) (q : ℕ)
    (hq : x.mem (x.regs listBase + x.regs index) = q)
    (h1 : x.regs one = 1) (h10 : x.regs ten = 10) (h9 : x.regs nine = 9)
    (h10fit : Fits w 10) (hread : Fits w (x.regs listBase + x.regs index))
    (hs : Fits w (x.regs stamps + shortened child q))
    (hl : Fits w (x.regs childList + x.regs childCount))
    (hn : Fits w (x.regs childCount + 1)) (hi : Fits w (x.regs index + 1)) :
    ∃ y, ExecWithin w (scanStep child) x y 18 ∧ y.regs index = x.regs index + 1 ∧
      y.regs childCount =
        (if selected child (x.regs term) q ∧
            x.mem (x.regs stamps + shortened child q) ≠ x.regs epoch then
          x.regs childCount + 1 else x.regs childCount) ∧
      y.mem =
        (if selected child (x.regs term) q ∧
            x.mem (x.regs stamps + shortened child q) ≠ x.regs epoch then
          Function.update (Function.update x.mem
            (x.regs childList + x.regs childCount) (shortened child q))
            (x.regs stamps + shortened child q) (x.regs epoch) else x.mem) ∧
      (∀ i, ¬ScanStepLocal i → y.regs i = x.regs i) := by
  have hmod : Fits w (q % 10) := h10fit.of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  wram_exec [scanStep, scanLoad, hq, h10, hread, hmod]
  wram_call (exec_scanDispatch child _ q (by wram_simp) (by wram_simp)
    (by wram_simp [h1]) (by wram_simp [h10]) (by wram_simp [h9])
    (by wram_simp; exact hs) (by wram_simp; exact hl) (by wram_simp; exact hn))
    with u ⟨hc, hm, hf⟩
  wram_simp at hc hm
  wram_exec * [hi]
  refine ⟨by wram_simp, by wram_simp [hc], hm, fun i h => ?_⟩
  rcases (by simpa only [ScanStepLocal, not_or] using h) with ⟨hsuf, hq', hd', hi'⟩
  wram_simp
  rw [hf i hsuf]
  have had : i ≠ address := fun h => hsuf (Or.inl (Or.inl h))
  wram_simp

/-! ### Query-set meaning of an actual native scan step -/

/-- One charged native step computes its set insertion from the loaded source word and the
actual timestamp. `S` describes the current memory, rather than supplying a decision oracle. -/
theorem exec_scanInsert {w capacity : ℕ} (child : Bool) (x : Data registers) (S : Finset ℕ)
    (q : ℕ) (hq : x.mem (x.regs listBase + x.regs index) = q)
    (hcount : x.regs childCount = S.card)
    (htable : ScanMemory x.mem (x.regs childList) (x.regs stamps) (x.regs epoch) capacity S)
    (hcode : shortened child q < capacity)
    (hsep : x.regs childList + capacity ≤ x.regs stamps ∨
      x.regs stamps + capacity ≤ x.regs childList)
    (h1 : x.regs one = 1) (h10 : x.regs ten = 10) (h9 : x.regs nine = 9)
    (h10fit : Fits w 10) (hread : Fits w (x.regs listBase + x.regs index))
    (hs : Fits w (x.regs stamps + shortened child q))
    (hl : Fits w (x.regs childList + x.regs childCount))
    (hn : Fits w (x.regs childCount + 1)) (hi : Fits w (x.regs index + 1)) :
    ∃ y, ExecWithin w (scanStep child) x y 18 ∧ y.regs index = x.regs index + 1 ∧
      y.regs childCount = (if selected child (x.regs term) q then
        insert (shortened child q) S else S).card ∧
      ScanMemory y.mem (x.regs childList) (x.regs stamps) (x.regs epoch) capacity
        (if selected child (x.regs term) q then insert (shortened child q) S else S) ∧
      (∀ a, ¬(Block.mk (x.regs childList) capacity).Owns a →
        ¬(Block.mk (x.regs stamps) capacity).Owns a → y.mem a = x.mem a) ∧
      (∀ i, ¬ScanStepLocal i → y.regs i = x.regs i) := by
  obtain ⟨y, he, hindex, hc, hm, hf⟩ := exec_scanStep child x q hq h1 h10 h9
    h10fit hread hs hl hn hi
  have hseen := htable.marked (shortened child q) hcode
  refine ⟨y, he, hindex, ?_, ?_, ?_, hf⟩
  · by_cases hsel : selected child (x.regs term) q
    · by_cases hmem : shortened child q ∈ S
      · simpa [hsel, hmem, hseen.mpr hmem, hcount] using hc
      · have hmark : x.mem (x.regs stamps + shortened child q) ≠ x.regs epoch :=
          fun h => hmem (hseen.mp h)
        simpa [hsel, hmem, hmark, hcount] using hc
    · simpa [hsel, hcount] using hc
  · by_cases hsel : selected child (x.regs term) q
    · by_cases hmem : shortened child q ∈ S
      · simpa [hm, hsel, hmem, hseen.mpr hmem] using htable
      · have hmark : x.mem (x.regs stamps + shortened child q) ≠ x.regs epoch :=
          fun h => hmem (hseen.mp h)
        simpa [hm, hsel, hmark, hcount] using htable.insert_new hcode hmem hsep
    · simpa [hm, hsel] using htable
  · intro a hout hstamp
    rw [hm]
    split_ifs with hnew
    · have hcapa := htable.card_lt_of_notMem hcode fun h => hnew.2 (hseen.mpr h)
      have hao : a ≠ x.regs childList + x.regs childCount := fun ha =>
        hout (by
          rw [ha, hcount]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hcapa _⟩)
      have has : a ≠ x.regs stamps + shortened child q := fun ha =>
        hstamp (by
          rw [ha]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hcode _⟩)
      simp only [Function.update_of_ne has, Function.update_of_ne hao]
    · rfl

/-! ### Complete charged native query scans -/

/-- Registers changed by the whole scan, including its fresh-epoch initialization. -/
def ScanLocal (i : Fin registers) : Prop := ScanStepLocal i ∨ i = epoch

instance (i : Fin registers) : Decidable (ScanLocal i) :=
  inferInstanceAs (Decidable (ScanStepLocal i ∨ i = epoch))

/-- The actual native scan constructs a distinct query list and its membership timestamps.
All width premises concern ordinary addresses, lengths and the incoming epoch. Source/output/
directory separation is checked on concrete intervals. No child list is supplied in advance. -/
theorem exec_scan {w N capacity : ℕ} (child : Bool) (x : Data registers) (input : ℕ → ℕ)
    (hN : x.regs count = N)
    (hinput : ∀ i < N, x.mem (x.regs listBase + i) = input i)
    (hcodes : ∀ i < N, shortened child (input i) < capacity)
    (hsep : x.regs childList + capacity ≤ x.regs stamps ∨
      x.regs stamps + capacity ≤ x.regs childList)
    (hsrcOut : x.regs listBase + N ≤ x.regs childList ∨
      x.regs childList + capacity ≤ x.regs listBase)
    (hsrcStamp : x.regs listBase + N ≤ x.regs stamps ∨
      x.regs stamps + capacity ≤ x.regs listBase)
    (hmarks : ∀ q < capacity, x.mem (x.regs stamps + q) ≤ x.regs epoch)
    (h1 : x.regs one = 1) (h10 : x.regs ten = 10) (h9 : x.regs nine = 9)
    (hwidth : Fits w (x.regs listBase + N + x.regs childList + capacity +
      x.regs stamps + capacity + N + capacity + x.regs epoch + 12)) :
    ∃ y, ExecWithin w (scan child) x y (20 * N + 5) ∧ y.regs index = N ∧
      y.regs epoch = x.regs epoch + 1 ∧
      y.regs childCount = (scanSet child (x.regs term) input N).card ∧
      ScanMemory y.mem (x.regs childList) (x.regs stamps) (x.regs epoch + 1) capacity
        (scanSet child (x.regs term) input N) ∧
      (∀ i < N, y.mem (x.regs listBase + i) = input i) ∧
      (∀ a, ¬(Block.mk (x.regs childList) capacity).Owns a →
        ¬(Block.mk (x.regs stamps) capacity).Owns a → y.mem a = x.mem a) ∧
      (∀ i, ¬ScanLocal i → y.regs i = x.regs i) := by
  let E := x.regs epoch + 1
  let P (j : ℕ) (y : Data registers) : Prop :=
    y.regs epoch = E ∧
    y.regs childCount = (scanSet child (x.regs term) input j).card ∧
    ScanMemory y.mem (x.regs childList) (x.regs stamps) E capacity
      (scanSet child (x.regs term) input j) ∧
    (∀ i < N, y.mem (x.regs listBase + i) = input i) ∧
    (∀ a, ¬(Block.mk (x.regs childList) capacity).Owns a →
      ¬(Block.mk (x.regs stamps) capacity).Owns a → y.mem a = x.mem a) ∧
    (∀ i, ¬ScanLocal i → y.regs i = x.regs i)
  have hstep (y : Data registers) (hy : P (y.regs index) y) (hk : y.regs index < N) :
      ∃ z, ExecWithin w (scanStep child) y z 18 ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1 := by
    obtain ⟨hye, hcount, htable, hread, hframe, hfrozen⟩ := hy
    have hyb := hfrozen listBase (by decide)
    have hyo := hfrozen childList (by decide)
    have hys := hfrozen stamps (by decide)
    have hyt := hfrozen term (by decide)
    have hq := hcodes (y.regs index) hk
    have hcap := htable.card_le
    obtain ⟨z, hz, hidx, hcz, htz, hmf, hrf⟩ := exec_scanInsert (w := w) child y
      (scanSet child (x.regs term) input (y.regs index)) (input (y.regs index))
      (by rw [hyb]; exact hread _ hk) hcount
      (by simpa only [hyo, hys, hye] using htable) hq
      (by simpa only [hyo, hys] using hsep)
      (by regs_frame) (by regs_frame) (by regs_frame)
      (by fits) (by rw [hyb]; fits) (by rw [hys]; fits) (by rw [hyo, hcount]; fits)
      (by rw [hcount]; fits) (by fits)
    have hsource (i : ℕ) (hi : i < N) : z.mem (x.regs listBase + i) = input i := by
      rw [hmf _ (by simp only [hyo, Block.Owns]; omega) (by simp only [hys, Block.Owns]; omega)]
      exact hread i hi
    refine ⟨z, hz, ⟨(hrf epoch (by decide)).trans hye, ?_, ?_, hsource, ?_, ?_⟩, hidx⟩
    · simpa only [hyt, ← scanSet_succ] using hcz
    · simpa only [hyo, hys, hye, hyt, ← scanSet_succ] using htz
    · exact fun a hao has => (hmf a (by simpa only [hyo] using hao)
        (by simpa only [hys] using has)).trans (hframe a hao has)
    · exact fun i hi => (hrf i (fun h => hi (Or.inl h))).trans (hfrozen i hi)
  wram_exec (disch := first | fits | omega) [scan, scanSetup, h1]
  wram_call (ExecWithin.loop_count P (fun _ hy => (hy.2.2.2.2.2 count (by decide)).trans hN)
    hstep (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp; rfl, by wram_simp; simp [scanSet_zero],
      by wram_simp; simpa only [scanSet_zero] using
        ScanMemory.empty (out := x.regs childList) (epoch := E)
          (fun q hq => Nat.lt_succ_of_le (hmarks q hq)),
      hinput, fun _ _ _ => rfl, fun i hi => by
        have h1' : i ≠ epoch := fun h => hi (Or.inr h)
        have h2' : i ≠ childCount := fun h => by subst h; exact hi (by decide)
        have h3' : i ≠ index := fun h => by subst h; exact hi (by decide)
        wram_simp [h1', h2', h3']⟩)
    with y ⟨⟨hye, hcount, htable, hread, hframe, hfrozen⟩, hindex⟩
  exact ⟨by wram_simp; omega, hindex, hye, hcount, htable, hread, hframe, hfrozen⟩

/-! ### Charged consumption of a returned child value -/

/-- The signed workspace and two address-calculation registers used by one accumulation. -/
def AddValueLocal (i : Fin registers) : Prop := i.val < 9 ∨ i = address ∨ i = suffix

instance (i : Fin registers) : Decidable (AddValueLocal i) :=
  inferInstanceAs (Decidable (i.val < 9 ∨ i = address ∨ i = suffix))

/-- All twenty-two instructions are native standard-basis operations. Both operands must fit
the source signed width; their sum is computed exactly by the existing two-extra-bit kernel. -/
theorem exec_addValue {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (x : Data registers) (q : ℕ)
    (hq : x.regs query = q) (h10 : x.regs ten = 10)
    (hleft : x.mem (x.regs valueBase + q) = encode a)
    (hright : x.mem (x.regs childValues + q / 10) = encode b)
    (hp : Fits (w + 2) (x.regs valueBase + q))
    (hc : Fits (w + 2) (x.regs childValues + q / 10)) :
    ∃ y, ExecWithin (w + 2) addValue x y 22 ∧
      y.mem = Function.update x.mem (x.regs valueBase + q) (encode (a + b)) ∧
      (∀ i, ¬AddValueLocal i → y.regs i = x.regs i) := by
  have hdiv : Fits (w + 2) (q / 10) := hc.of_le (by omega)
  unfold addValue addValueLoad addValueStore
  wram_exec [hq, h10, hleft, hright, hp, hc, hdiv]
  wram_call (Signed.exec_add (r := 87) ha hb _ (by wram_simp) (by wram_simp))
    with u ⟨hsum, hmem, hreg⟩
  have huv : u.regs valueBase = x.regs valueBase := by
    rw [hreg valueBase (Or.inr (by decide))]
    wram_simp
  have huq : u.regs query = q := by
    rw [hreg query (Or.inr (by decide))]
    wram_simp [hq]
  wram_exec [huv, huq, show u.regs result = encode (a + b) from hsum, hp]
  refine ⟨by wram_simp [hmem], fun i hi => ?_⟩
  simp only [AddValueLocal, not_or, not_lt] at hi
  rcases hi with ⟨hi9, had, hsuf⟩
  wram_simp [hreg i (Or.inr hi9)]

/-! ### Actual native selection and accumulation of one query -/

/-- Registers changed by selected signed accumulation or its unselected no-op. -/
def AccumulateDispatchLocal (i : Fin registers) : Prop := AddValueLocal i ∨ i = temporary

instance (i : Fin registers) : Decidable (AccumulateDispatchLocal i) :=
  inferInstanceAs (Decidable (AddValueLocal i ∨ i = temporary))

/-- Exactly the contributing parent queries load and add a child value. Selection is proved
from the actual comparisons with digit nine and the current term register. -/
theorem exec_accumulateDispatch {w : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (x : Data registers) (q : ℕ) (hq : x.regs query = q) (hd : x.regs digit = q % 10)
    (h9 : x.regs nine = 9) (h10 : x.regs ten = 10)
    (hleft : selected true (x.regs term) q → x.mem (x.regs valueBase + q) = encode a)
    (hright : selected true (x.regs term) q →
      x.mem (x.regs childValues + q / 10) = encode b)
    (hp : Fits (w + 2) (x.regs valueBase + q))
    (hc : Fits (w + 2) (x.regs childValues + q / 10)) :
    ∃ y, ExecWithin (w + 2) accumulateDispatch x y 25 ∧
      y.mem = (if selected true (x.regs term) q then
        Function.update x.mem (x.regs valueBase + q) (encode (a + b)) else x.mem) ∧
      (∀ i, ¬AccumulateDispatchLocal i → y.regs i = x.regs i) := by
  by_cases hsel : selected true (x.regs term) q
  · obtain ⟨y, hy, hmem, hyr⟩ := exec_addValue ha hb x q hq h10 (hleft hsel) (hright hsel) hp hc
    exact ⟨y, (exec_selectDigit hd h9 hsel hy).mono (by decide),
      by simpa only [hsel, ↓reduceIte] using hmem, fun i hi => hyr i (fun h => hi (Or.inl h))⟩
  · exact ⟨x.set temporary (x.regs temporary),
      (exec_selectDigit_skip hd h9 hsel).mono (by decide), by simp [hsel],
      fun i _ => by rw [Data.set_eq_self]⟩

/-- Registers changed by loading, dispatching and advancing one parent query. -/
def AccumulateStepLocal (i : Fin registers) : Prop :=
  AccumulateDispatchLocal i ∨ i = query ∨ i = digit ∨ i = index

instance (i : Fin registers) : Decidable (AccumulateStepLocal i) :=
  inferInstanceAs (Decidable
    (AccumulateDispatchLocal i ∨ i = query ∨ i = digit ∨ i = index))

/-- One complete native parent-query iteration, including every index/digit/control operation.
The conditional memory hypotheses reflect only which child words are actually requested. -/
theorem exec_accumulateStep {w : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (x : Data registers) (q : ℕ)
    (hq : x.mem (x.regs listBase + x.regs index) = q)
    (h1 : x.regs one = 1) (h9 : x.regs nine = 9) (h10 : x.regs ten = 10)
    (hleft : selected true (x.regs term) q → x.mem (x.regs valueBase + q) = encode a)
    (hright : selected true (x.regs term) q →
      x.mem (x.regs childValues + q / 10) = encode b)
    (h10fit : Fits (w + 2) 10)
    (hr : Fits (w + 2) (x.regs listBase + x.regs index))
    (hp : Fits (w + 2) (x.regs valueBase + q))
    (hc : Fits (w + 2) (x.regs childValues + q / 10))
    (hi : Fits (w + 2) (x.regs index + 1)) :
    ∃ y, ExecWithin (w + 2) accumulateStep x y 29 ∧ y.regs index = x.regs index + 1 ∧
      y.mem = (if selected true (x.regs term) q then
        Function.update x.mem (x.regs valueBase + q) (encode (a + b)) else x.mem) ∧
      (∀ i, ¬AccumulateStepLocal i → y.regs i = x.regs i) := by
  have hmod : Fits (w + 2) (q % 10) :=
    h10fit.of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  wram_exec [accumulateStep, scanLoad, hq, h10, hr, hmod]
  wram_call (exec_accumulateDispatch ha hb _ q (by wram_simp) (by wram_simp)
    (by wram_simp [h9]) (by wram_simp [h10]) (by wram_simp; exact hleft)
    (by wram_simp; exact hright) (by wram_simp; exact hp) (by wram_simp; exact hc))
    with u ⟨hm, hf⟩
  wram_simp at hm
  wram_exec * [hi]
  refine ⟨by wram_simp, hm, fun i h => ?_⟩
  simp only [AccumulateStepLocal, not_or] at h
  rcases h with ⟨hd, hq', hdig, hind⟩
  wram_simp
  rw [hf i hd]
  simp only [AccumulateDispatchLocal, AddValueLocal, not_or] at hd
  rcases hd with ⟨⟨-, had, -⟩, -⟩
  wram_simp

/-! ### Complete native accumulation over a distinct parent list -/

/-- This is the real indexed signed-add loop. The list's distinctness is its ordinary memory
property, established by the preceding native timestamp scan, not a query-decision oracle. -/
theorem exec_accumulateLoop {w N capacity : ℕ} (x : Data registers) (input : ℕ → ℕ)
    (V B : ℕ → ℤ) (hN : x.regs count = N)
    (hinput : ∀ i < N, x.mem (x.regs listBase + i) = input i)
    (hcode : ∀ i < N, input i < capacity)
    (hinj : Set.InjOn input {i | i < N})
    (hparent : ∀ i < N, x.mem (x.regs valueBase + input i) = encode (V (input i)))
    (hchild : ∀ i < N, selected true (x.regs term) (input i) →
      x.mem (x.regs childValues + input i / 10) = encode (B (input i / 10)))
    (hV : ∀ i < N, GenericRAM.Signed.Fits w (V (input i)))
    (hB : ∀ i < N, GenericRAM.Signed.Fits w (B (input i / 10)))
    (hsepSource : x.regs listBase + N ≤ x.regs valueBase ∨
      x.regs valueBase + capacity ≤ x.regs listBase)
    (hsepChild : x.regs valueBase + capacity ≤ x.regs childValues ∨
      x.regs childValues + capacity ≤ x.regs valueBase)
    (h1 : x.regs one = 1) (h9 : x.regs nine = 9) (h10 : x.regs ten = 10)
    (hw : Fits (w + 2) (x.regs listBase + N + x.regs valueBase + capacity +
      x.regs childValues + capacity + N + 16)) :
    ∃ y, ExecWithin (w + 2) accumulateLoop x y (31 * N + 3) ∧ y.regs index = N ∧
      y.mem = (((range N).filter fun i => selected true (x.regs term) (input i)).image
        fun i => x.regs valueBase + input i).piecewise
          (fun a => encode (V (a - x.regs valueBase) + B ((a - x.regs valueBase) / 10))) x.mem ∧
      Modifies (Block.mk (x.regs valueBase) capacity).footprint x.mem y.mem ∧
      (∀ i < N, y.mem (x.regs listBase + i) = input i) ∧
      (∀ i, ¬AccumulateStepLocal i → y.regs i = x.regs i) := by
  let written (k : ℕ) := (((range k).filter fun i =>
    selected true (x.regs term) (input i)).image fun i => x.regs valueBase + input i)
  let newValue (a : ℕ) :=
    encode (V (a - x.regs valueBase) + B ((a - x.regs valueBase) / 10))
  have houtside (j : ℕ) (m : ℕ → ℕ) (hj : j ≤ N)
      (hm : m = (written j).piecewise newValue x.mem) (a : ℕ)
      (ha : ¬(Block.mk (x.regs valueBase) capacity).Owns a) : m a = x.mem a := by
    have hnot : a ∉ written j := by
      rintro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hcode i ((mem_range.mp (mem_filter.mp hi).1).trans_le hj)
      exact ha (show x.regs valueBase ≤ _ ∧ _ < x.regs valueBase + capacity by omega)
    simp only [hm, Finset.piecewise, hnot, ↓reduceIte]
  have hread (j : ℕ) (m : ℕ → ℕ) (hj : j ≤ N)
      (hm : m = (written j).piecewise newValue x.mem) (i : ℕ) (hi : i < N) :
      m (x.regs listBase + i) = input i := by
    refine (houtside j m hj hm _ fun h => ?_).trans (hinput i hi)
    dsimp only [Block.Owns] at h
    rcases hsepSource with hs | hs <;> omega
  wram_exec [accumulateLoop]
  wram_loop_count (fun j y => y.mem = (written j).piecewise newValue x.mem)
    limit N cost 29 [hN]
  · funext a; simp [written, Finset.piecewise]
  · intro k hk v m hidx hmem
    have hq := hcode k hk
    have hquot : input k / 10 < capacity := (Nat.div_le_self _ _).trans_lt hq
    have hnot : x.regs valueBase + input k ∉ written k := by
      rintro h
      obtain ⟨j, hj, he⟩ := mem_image.mp h
      have hjk := mem_range.mp (mem_filter.mp hj).1
      exact absurd (hinj (hjk.trans_le hk.le) hk (Nat.add_left_cancel he)) (by omega)
    have hleft : m (x.regs valueBase + input k) = encode (V (input k)) := by
      simp only [hmem, Finset.piecewise, hnot, ↓reduceIte, hparent _ hk]
    have hright (hs : selected true (x.regs term) (input k)) :
        m (x.regs childValues + input k / 10) = encode (B (input k / 10)) := by
      rw [houtside k m hk.le hmem]
      · exact hchild _ hk hs
      · intro h
        dsimp only [Block.Owns] at h
        rcases hsepChild with hc | hc <;> omega
    refine WP.of_spec (exec_accumulateStep (hV _ hk) (hB _ hk) _ (input k)
      (by wram_simp [hidx]; exact hread k m hk.le hmem _ hk)
      (by wram_simp [h1]) (by wram_simp [h9]) (by wram_simp [h10])
      (fun _ => by wram_simp [hleft]) (fun hs => by wram_simp at hs ⊢; exact hright hs)
      (by fits) (by wram_simp [hidx]; fits)
      (by wram_simp; fits) (by wram_simp; fits)
      (by wram_simp [hidx]; fits)) ?_
    rintro z ⟨hi, hm, -⟩
    have hnext : written (k + 1) =
        if selected true (x.regs term) (input k) then
          insert (x.regs valueBase + input k) (written k)
        else written k := by
      by_cases hs : selected true (x.regs term) (input k) <;>
        simp [written, range_add_one, filter_insert, hs]
    refine ⟨le_rfl, by wram_simp [hi, hidx], ?_⟩
    wram_simp at hm
    rw [hm, hmem, hnext]
    funext a
    by_cases hs : selected true (x.regs term) (input k) <;>
      by_cases he : a = x.regs valueBase + input k <;>
      simp [hs, he, Finset.piecewise, newValue]
  · rintro v m hidx hm
    refine ⟨by omega, hidx, hm,
      fun a ha => houtside N m le_rfl hm a (by simpa only [Block.mem_footprint] using ha),
      hread N m le_rfl hm, fun i hi => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    have hne : i ≠ index := fun h => by subst h; exact hi (by decide)
    wram_simp [hne]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
