/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Bounds
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.LoopPrefix
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.Power.Rename
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.LRATTauto

/-!
# Primitive charged Word-RAM transitions for pruned evaluation

This module verifies the leaf-level Word-RAM subroutines used by the pruned-query controller and
kernel: control/return transitions, stack-frame loading, sparse accumulator clearing, leaf
multiplication and return, child-frame pushing, power initialization and ordered reporting.

## Main results

* `PrunedQuery.exec_pop`, `PrunedQuery.exec_advance`: return and term-advance transitions.
* `PrunedQuery.exec_locate`, `PrunedQuery.exec_loadFrame`: workspace partition and frame loading.
* `PrunedQuery.exec_clearValues`: sparse zero initialization of requested accumulators.
* `PrunedQuery.exec_leafProduct`, `PrunedQuery.exec_leaf`: native leaf multiplication and return.
* `PrunedQuery.exec_leafStep`, `PrunedQuery.exec_controller_leaf`: terminal controller step.
* `PrunedQuery.exec_push`: computed child-frame writes.
* `PrunedQuery.exec_powers`: compute `10^L` by renaming `Power.program` after constant setup.
* `PrunedQuery.exec_report`: return queried values in the original input order.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.WordRAM Cslib.WordRAM.Signed Finset

/-! ### Charged native return and term-advance transitions -/

/-- Registers changed by a return transition. -/
def PopLocal (i : Fin registers) : Prop := i = active ∨ i = level ∨ i = mode

instance (i : Fin registers) : Decidable (PopLocal i) :=
  inferInstanceAs (Decidable (i = active ∨ i = level ∨ i = mode))

/-- The return decision is the program's real comparison with zero. Both branches preserve
memory and all registers outside the three controller fields. -/
theorem exec_pop {w : ℕ} (x : Data registers) (h0 : x.regs nil = 0)
    (h1 : x.regs one = 1) (hw : Fits w (x.regs level + 2)) :
    ∃ y, ExecWithin w pop x y 4 ∧ y.mem = x.mem ∧
      y.regs level = (if x.regs level = 0 then 0 else x.regs level - 1) ∧
      y.regs mode = (if x.regs level = 0 then x.regs mode else 2) ∧
      y.regs active = (if x.regs level = 0 then 0 else x.regs active) ∧
      (∀ i, ¬PopLocal i → y.regs i = x.regs i) := by
  wram_exec [pop, h0, h1]
  all_goals
    refine ⟨rfl, by wram_simp; simp [hc], by wram_simp; simp [hc], by wram_simp; simp [hc],
      fun i hi => ?_⟩
    simp only [PopLocal, not_or] at hi
    rcases hi with ⟨h1', h2', h3'⟩
    wram_simp

/-- Registers changed by advancing and storing a term counter. -/
def AdvanceLocal (i : Fin registers) : Prop := i = term ∨ i = address ∨ i = mode

instance (i : Fin registers) : Decidable (AdvanceLocal i) :=
  inferInstanceAs (Decidable (i = term ∨ i = address ∨ i = mode))

/-- Store a term already in its register and switch to dispatch, charging all four operations. -/
theorem exec_storeTerm {w : ℕ} (x : Data registers) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4) (hf : Fits w (x.regs frame + 4)) :
    ∃ y, ExecWithin w storeTerm x y 4 ∧ y.regs mode = 1 ∧
      y.mem = Function.update x.mem (x.regs frame + 3) (x.regs term) ∧
      (∀ i, i ≠ address → i ≠ mode → y.regs i = x.regs i) := by
  have hsub : x.regs frame + 4 - 1 = x.regs frame + 3 := by omega
  wram_exec [storeTerm, h1, h4, hf, hsub]
  exact ⟨by wram_simp, by wram_simp, fun i ha hm => by wram_simp⟩

/-- The term increment, frame-word address computation, store and phase assignment take five
instructions. Only the fourth frame word changes in memory. -/
theorem exec_advance {w : ℕ} (x : Data registers) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4) (ht : Fits w (x.regs term + 1))
    (hf : Fits w (x.regs frame + 4)) :
    ∃ y, ExecWithin w advance x y 5 ∧ y.regs term = x.regs term + 1 ∧
      y.regs mode = 1 ∧
      y.mem = Function.update x.mem (x.regs frame + 3) (x.regs term + 1) ∧
      (∀ i, ¬AdvanceLocal i → y.regs i = x.regs i) := by
  wram_exec [advance, h1, ht]
  wram_call (exec_storeTerm _ (by wram_simp [h1]) (by wram_simp [h4]) (by wram_simp; exact hf))
    with y ⟨hmode, hmem, hregs⟩
  wram_simp at hmem
  refine ⟨by omega, by rw [hregs term (by decide) (by decide)]; wram_simp, hmode, hmem,
    fun i hi => ?_⟩
  simp only [AdvanceLocal, not_or] at hi
  rcases hi with ⟨h1', h2', h3'⟩
  rw [hregs i h2' h3']
  wram_simp

/-- Initialization uses the same actual frame store as advancement, with a zero term counter. -/
theorem exec_clearValuesFinish {w : ℕ} (x : Data registers) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4) (hf : Fits w (x.regs frame + 4)) :
    ∃ y, ExecWithin w clearValuesFinish x y 5 ∧ y.regs term = 0 ∧ y.regs mode = 1 ∧
      y.mem = Function.update x.mem (x.regs frame + 3) 0 ∧
      (∀ i, ¬AdvanceLocal i → y.regs i = x.regs i) := by
  wram_exec [clearValuesFinish]
  wram_call (exec_storeTerm _ (by wram_simp [h1]) (by wram_simp [h4]) (by wram_simp; exact hf))
    with y ⟨hmode, hmem, hregs⟩
  wram_simp at hmem
  refine ⟨by omega, by rw [hregs term (by decide) (by decide)]; wram_simp, hmode, hmem,
    fun i hi => ?_⟩
  simp only [AdvanceLocal, not_or] at hi
  rcases hi with ⟨h1', h2', h3'⟩
  rw [hregs i h2' h3']
  wram_simp

/-! ### Native stack layout and frame loading -/

/-- Target field registers of `loadFrame`. -/
private abbrev frameFields : Fin 4 → Fin registers := ![count, leafPrefix, stride, term]

/-- Exactly the registers used to locate the concrete workspace regions. -/
def LocateLocal (i : Fin registers) : Prop :=
  i = frames ∨ i = temporary ∨ i = temporary₂ ∨ i = lists ∨ i = values ∨ i = stamps

instance (i : Fin registers) : Decidable (LocateLocal i) :=
  inferInstanceAs (Decidable
    (i = frames ∨ i = temporary ∨ i = temporary₂ ∨ i = lists ∨ i = values ∨ i = stamps))

private theorem locate_preserves (i : Fin registers) :
    ¬LocateLocal i → locate.Preserves i := by decide +kernel +revert

/-- The seven actual instructions compute the workspace partition from depth and array size. -/
theorem exec_locate {w : ℕ} (x : Data registers) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4)
    (hw : Fits w (x.regs scratch + 4 * (x.regs inputDepth + 1) +
      2 * (x.regs inputDepth + 1) * x.regs span + x.regs inputDepth + 8)) :
    ∃ y, ExecWithin w locate x y 7 ∧ y.mem = x.mem ∧
      y.regs frames = x.regs scratch ∧
      y.regs lists = x.regs scratch + 4 * (x.regs inputDepth + 1) ∧
      y.regs values = x.regs scratch + 4 * (x.regs inputDepth + 1) +
        (x.regs inputDepth + 1) * x.regs span ∧
      y.regs stamps = x.regs scratch + 4 * (x.regs inputDepth + 1) +
        2 * (x.regs inputDepth + 1) * x.regs span ∧
      (∀ i, ¬LocateLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin_preserves locate_preserves ?_
  wram_exec * [locate]
  intro hregs
  wram_simp
  exact ⟨by ring, by ring, by ring, hregs⟩

/-- Registers written while loading one stack frame and computing the two depth rows. -/
def LoadFrameLocal (i : Fin registers) : Prop :=
  i = frame ∨ i = address ∨ i = count ∨ i = leafPrefix ∨ i = stride ∨ i = term ∨
    i = temporary ∨ i = listBase ∨ i = valueBase ∨ i = nextLevel ∨ i = childList ∨
    i = childValues

instance (i : Fin registers) : Decidable (LoadFrameLocal i) :=
  inferInstanceAs (Decidable
    (i = frame ∨ i = address ∨ i = count ∨ i = leafPrefix ∨ i = stride ∨ i = term ∨
      i = temporary ∨ i = listBase ∨ i = valueBase ∨ i = nextLevel ∨ i = childList ∨
      i = childValues))

private theorem loadFrame_preserves (i : Fin registers) :
    ¬LoadFrameLocal i → loadFrame.Preserves i := by decide +kernel +revert

/-- Seventeen native instructions load the four words at the computed frame address and
locate the current and child rows. The memory words are read, not supplied as frame arguments. -/
theorem exec_loadFrame {w : ℕ} (x : Data registers) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4)
    (hw : Fits w (x.regs frames + 4 * (x.regs level + 1) + x.regs lists +
      x.regs values + (x.regs level + 1) * x.regs span + x.regs level + 8)) :
    ∃ y, ExecWithin w loadFrame x y 17 ∧ y.mem = x.mem ∧
      y.regs frame = x.regs frames + 4 * x.regs level ∧
      y.regs count = x.mem (x.regs frames + 4 * x.regs level) ∧
      y.regs leafPrefix = x.mem (x.regs frames + 4 * x.regs level + 1) ∧
      y.regs stride = x.mem (x.regs frames + 4 * x.regs level + 2) ∧
      y.regs term = x.mem (x.regs frames + 4 * x.regs level + 3) ∧
      y.regs listBase = x.regs lists + x.regs level * x.regs span ∧
      y.regs valueBase = x.regs values + x.regs level * x.regs span ∧
      y.regs nextLevel = x.regs level + 1 ∧
      y.regs childList = x.regs lists + (x.regs level + 1) * x.regs span ∧
      y.regs childValues = x.regs values + (x.regs level + 1) * x.regs span ∧
      (∀ i, ¬LoadFrameLocal i → y.regs i = x.regs i) := by
  have hcode : loadFrame = ram[
      frame ← level * frameWidth; frame ← frames + frame;
      ⟪appendCode (loadRecord frame address one frameFields) (ram[
        temporary ← level * span; listBase ← lists + temporary;
        valueBase ← values + temporary;
        nextLevel ← level + one; temporary ← nextLevel * span;
        childList ← lists + temporary; childValues ← values + temporary ])⟫ ] := rfl
  refine WP.exists_execWithin_preserves loadFrame_preserves ?_
  rw [hcode]
  wram_exec *
  refine WP.of_append_exec (loadRecord_exec frame address one frameFields _ (by decide) (by decide)
    (by decide) (by decide) (by wram_simp; exact h1) (by wram_simp; fits)) ?_
  rintro u ⟨humem, hufields, _, huregs⟩
  wram_simp at humem hufields
  have u1 : u.regs one = 1 := (huregs one (by decide)).trans (by wram_simp; exact h1)
  have ulev : u.regs level = x.regs level := (huregs level (by decide)).trans (by wram_simp)
  have uspan : u.regs span = x.regs span := (huregs span (by decide)).trans (by wram_simp)
  have ulists : u.regs lists = x.regs lists := (huregs lists (by decide)).trans (by wram_simp)
  have uvals : u.regs values = x.regs values := (huregs values (by decide)).trans (by wram_simp)
  have uframe : u.regs frame = x.regs frames + 4 * x.regs level :=
    (huregs frame (by decide)).trans (by wram_simp; ring)
  have hf0 : x.regs frames + x.regs level * 4 = x.regs frames + 4 * x.regs level := by ring
  wram_exec *
  intro hregs
  wram_simp [uframe, humem]
  exact ⟨by simpa [frameFields, hf0] using hufields 0,
    by simpa [frameFields, hf0] using hufields 1,
    by simpa [frameFields, hf0] using hufields 2,
    by simpa [frameFields, hf0] using hufields 3, hregs⟩

/-! ### Sparse initialization of requested accumulators -/

/-- Clear precisely the addresses named in the processed prefix of an explicit query list. -/
def zeroQueryPrefix (mem : ℕ → ℕ) (base : ℕ) (input : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  ((range k).image (fun i => base + input i)).piecewise (fun _ => 0) mem

/-- Clearing no requests leaves memory unchanged. -/
@[simp]
theorem zeroQueryPrefix_zero (mem : ℕ → ℕ) (base : ℕ) (input : ℕ → ℕ) :
    zeroQueryPrefix mem base input 0 = mem := by
  funext a
  simp only [zeroQueryPrefix, Finset.range_zero, Finset.image_empty, Finset.piecewise,
    Finset.notMem_empty, ↓reduceIte]

/-- One additional listed request is exactly one memory store, including repeated requests. -/
theorem zeroQueryPrefix_succ (mem : ℕ → ℕ) (base : ℕ) (input : ℕ → ℕ) (k : ℕ) :
    zeroQueryPrefix mem base input (k + 1) =
      Function.update (zeroQueryPrefix mem base input k) (base + input k) 0 := by
  unfold zeroQueryPrefix
  rw [Finset.range_add_one, Finset.image_insert, Finset.piecewise_insert]

/-- Every cell outside the concrete value directory is preserved by a bounded prefix. -/
theorem zeroQueryPrefix_outside {mem : ℕ → ℕ} {base capacity k : ℕ} {input : ℕ → ℕ}
    (hcode : ∀ i < k, input i < capacity) {a : ℕ}
    (ha : ¬(Block.mk base capacity).Owns a) : zeroQueryPrefix mem base input k a = mem a := by
  simp only [zeroQueryPrefix, piecewise, mem_image, mem_range, ite_eq_right_iff,
    forall_exists_index, and_imp]
  rintro i hi rfl
  exact absurd (show (Block.mk base capacity).Owns (base + input i) from
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hcode i hi) _⟩) ha

/-- Every requested value in the processed prefix is actually zero in the resulting memory. -/
theorem zeroQueryPrefix_at {mem : ℕ → ℕ} {base k i : ℕ} {input : ℕ → ℕ} (hi : i < k) :
    zeroQueryPrefix mem base input k (base + input i) = 0 := by
  have hmem : base + input i ∈ (range k).image (fun j => base + input j) :=
    mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  simp only [zeroQueryPrefix, piecewise, hmem, ↓reduceIte]

/-- Registers modified by sparse clearing. -/
def ClearLocal (i : Fin registers) : Prop := i = address ∨ i = query ∨ i = index

instance (i : Fin registers) : Decidable (ClearLocal i) :=
  inferInstanceAs (Decidable (i = address ∨ i = query ∨ i = index))

/-- Each requested word costs an indexed source load, indexed zero store and increment. -/
theorem exec_clearValueStep {w : ℕ} (x : Data registers) (q : ℕ)
    (hq : x.mem (x.regs listBase + x.regs index) = q)
    (h0 : x.regs nil = 0) (h1 : x.regs one = 1)
    (hr : Fits w (x.regs listBase + x.regs index))
    (hv : Fits w (x.regs valueBase + q)) (hi : Fits w (x.regs index + 1)) :
    ∃ y, ExecWithin w clearValueStep x y 5 ∧ y.regs index = x.regs index + 1 ∧
      y.mem = Function.update x.mem (x.regs valueBase + q) 0 ∧
      (∀ i, ¬ClearLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  wram_exec [clearValueStep, hq, h0, h1, hr, hv, hi]
  refine ⟨by wram_simp, by wram_simp, fun i h => ?_⟩
  simp only [ClearLocal, not_or] at h
  rcases h with ⟨h1', h2', h3'⟩
  wram_simp

/-- The fixed native clearing loop visits only explicit requests. Width follows from concrete
source/destination endpoints and lengths, and source preservation follows from their separation. -/
theorem exec_clearRequested {w N capacity : ℕ} (x : Data registers) (input : ℕ → ℕ)
    (hN : x.regs count = N)
    (hinput : ∀ i < N, x.mem (x.regs listBase + i) = input i)
    (hcode : ∀ i < N, input i < capacity)
    (hsep : x.regs listBase + N ≤ x.regs valueBase ∨
      x.regs valueBase + capacity ≤ x.regs listBase)
    (h0 : x.regs nil = 0) (h1 : x.regs one = 1)
    (hw : Fits w (x.regs listBase + N + x.regs valueBase + capacity + N + 2)) :
    ∃ y, ExecWithin w clearRequested x y (7 * N + 3) ∧ y.regs index = N ∧
      y.mem = zeroQueryPrefix x.mem (x.regs valueBase) input N ∧
      (∀ i < N, y.mem (x.regs listBase + i) = input i) ∧
      (∀ i, ¬ClearLocal i → y.regs i = x.regs i) := by
  have hread (j : ℕ) (m : ℕ → ℕ) (hj : j ≤ N)
      (hm : m = zeroQueryPrefix x.mem (x.regs valueBase) input j) (i : ℕ) (hi : i < N) :
      m (x.regs listBase + i) = input i := by
    rw [hm, zeroQueryPrefix_outside (fun j hj => hcode j (by omega))]
    · exact hinput i hi
    · change ¬(x.regs valueBase ≤ x.regs listBase + i ∧
        x.regs listBase + i < x.regs valueBase + capacity)
      rcases hsep with h | h <;> omega
  wram_exec [clearRequested]
  wram_loop_count (fun j y => y.mem = zeroQueryPrefix x.mem (x.regs valueBase) input j)
    limit N cost 5 [hN]
  · exact (zeroQueryPrefix_zero _ _ _).symm
  · intro k hk v m hidx hm
    have hq := hcode k hk
    wram_call (exec_clearValueStep _ (input k)
      (by wram_simp [hidx]; exact hread k m hk.le hm _ hk)
      (by wram_simp [h0]) (by wram_simp [h1])
      (by wram_simp [hidx]; fits) (by wram_simp; fits)
      (by wram_simp [hidx]; fits)) with z ⟨hi, hmem, -⟩
    exact ⟨le_rfl, by wram_simp [hi, hidx], by wram_simp [hmem, hm, zeroQueryPrefix_succ]⟩
  · rintro v m hidx hm
    refine ⟨by omega, hidx, hm, hread N m le_rfl hm, fun i hi => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    simp only [ClearLocal, not_or] at hi; rcases hi with ⟨_, _, h3⟩; wram_simp [h3]

/-- Registers changed by a complete internal-node initialization. -/
def ClearValuesLocal (i : Fin registers) : Prop := ClearLocal i ∨ AdvanceLocal i

instance (i : Fin registers) : Decidable (ClearValuesLocal i) :=
  inferInstanceAs (Decidable (ClearLocal i ∨ AdvanceLocal i))

/-- Sparse clearing and actual stored-frame initialization together cost `7 N + 8` instructions.
The source list is preserved; the only additional memory write is its frame's fourth word. -/
theorem exec_clearValues {w N capacity : ℕ} (x : Data registers) (input : ℕ → ℕ)
    (hN : x.regs count = N)
    (hinput : ∀ i < N, x.mem (x.regs listBase + i) = input i)
    (hcode : ∀ i < N, input i < capacity)
    (hsep : x.regs listBase + N ≤ x.regs valueBase ∨
      x.regs valueBase + capacity ≤ x.regs listBase)
    (hframeSep : x.regs frame + 4 ≤ x.regs listBase ∨
      x.regs listBase + N ≤ x.regs frame)
    (h0 : x.regs nil = 0) (h1 : x.regs one = 1) (h4 : x.regs frameWidth = 4)
    (hw : Fits w (x.regs listBase + N + x.regs valueBase + capacity + N + 2))
    (hf : Fits w (x.regs frame + 4)) :
    ∃ y, ExecWithin w clearValues x y (7 * N + 8) ∧ y.regs index = N ∧
      y.regs term = 0 ∧ y.regs mode = 1 ∧
      y.mem = Function.update (zeroQueryPrefix x.mem (x.regs valueBase) input N)
        (x.regs frame + 3) 0 ∧
      (∀ i < N, y.mem (x.regs listBase + i) = input i) ∧
      (∀ i, ¬ClearValuesLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold clearValues
  wram_call (exec_clearRequested x input hN hinput hcode hsep h0 h1 hw)
    with z ⟨hindex, hmem, hread, hregs⟩
  have hframe := hregs frame (by decide)
  wram_call (exec_clearValuesFinish z (by regs_frame) (by regs_frame) (by rwa [hframe]))
    with y ⟨hterm, hmode, hmem', hregs'⟩
  have hm : y.mem = Function.update z.mem (x.regs frame + 3) 0 := by simpa only [hframe] using hmem'
  refine ⟨by omega, by regs_frame, hterm, hmode, by rw [hm, hmem], ?_, fun i hi => ?_⟩
  · intro i hi
    have hne : x.regs listBase + i ≠ x.regs frame + 3 := by
      rcases hframeSep with h | h <;> omega
    rw [hm, Function.update_of_ne hne]
    exact hread i hi
  · simp only [ClearValuesLocal, not_or] at hi
    exact (hregs' i hi.2).trans (hregs i hi.1)

/-! ### Actual native leaf multiplication -/

/-- The existing signed workspace and the indexed-load address register. -/
def LeafLocal (i : Fin registers) : Prop := i.val < 9 ∨ i = address

instance (i : Fin registers) : Decidable (LeafLocal i) :=
  inferInstanceAs (Decidable (i.val < 9 ∨ i = address))

/-- Both loads, the existing fourteen-instruction signed multiplication kernel and the store
are charged. The ordinary mathematical product must fit the source signed width. -/
theorem exec_leafProduct {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (hab : GenericRAM.Signed.Fits w (a * b))
    (x : Data registers)
    (hleft : x.mem (x.regs arrayA + x.regs leafPrefix) = encode a)
    (hright : x.mem (x.regs arrayB + x.regs leafPrefix) = encode b)
    (hp : Fits (w + 2) (x.regs arrayA + x.regs leafPrefix))
    (hq : Fits (w + 2) (x.regs arrayB + x.regs leafPrefix)) :
    ∃ y, ExecWithin (w + 2) leafProduct x y 19 ∧
      y.mem = Function.update x.mem (x.regs valueBase) (encode (a * b)) ∧
      (∀ i, ¬LeafLocal i → y.regs i = x.regs i) := by
  wram_exec [leafProduct, leafLoad, hleft, hright, hp, hq]
  wram_call (Signed.exec_multiply (r := 87) ha hb hab _ (by wram_simp) (by wram_simp))
    with u ⟨hproduct, hmem, hreg⟩
  have hv : u.regs valueBase = x.regs valueBase := by
    rw [hreg valueBase (Or.inr (by decide))]
    wram_simp
  have hproduct' : u.regs result = encode (a * b) := hproduct
  wram_exec [hv, hproduct']
  refine ⟨?_, fun i hi => ?_⟩
  · wram_simp
    rw [hmem]
    rfl
  · simp only [LeafLocal, not_or, not_lt] at hi
    rcases hi with ⟨hi9, had⟩
    wram_simp
    rw [hreg i (Or.inr hi9)]
    wram_simp

/-- Registers used by the full leaf phase, including its actual parent-return decision. -/
def LeafReturnLocal (i : Fin registers) : Prop :=
  LeafLocal i ∨ PopLocal i ∨ i = temporary

instance (i : Fin registers) : Decidable (LeafReturnLocal i) :=
  inferInstanceAs (Decidable (LeafLocal i ∨ PopLocal i ∨ i = temporary))

/-- The empty leaf performs no operand loads or multiplication. A requested leaf computes
its signed product. Both execute the real return branch; root termination and parent
accumulation are decided by the stored depth register, not by an external call rule. -/
theorem exec_leaf {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (hab : GenericRAM.Signed.Fits w (a * b))
    (x : Data registers) (h0 : x.regs nil = 0) (h1 : x.regs one = 1)
    (hleft : x.mem (x.regs arrayA + x.regs leafPrefix) = encode a)
    (hright : x.mem (x.regs arrayB + x.regs leafPrefix) = encode b)
    (hp : Fits (w + 2) (x.regs arrayA + x.regs leafPrefix))
    (hq : Fits (w + 2) (x.regs arrayB + x.regs leafPrefix))
    (hd : Fits (w + 2) (x.regs level + 2)) :
    ∃ y, ExecWithin (w + 2) leaf x y 24 ∧
      y.mem = (if x.regs count = 0 then x.mem else
        Function.update x.mem (x.regs valueBase) (encode (a * b))) ∧
      y.regs level = (if x.regs level = 0 then 0 else x.regs level - 1) ∧
      y.regs mode = (if x.regs level = 0 then x.regs mode else 2) ∧
      y.regs active = (if x.regs level = 0 then 0 else x.regs active) ∧
      (∀ i, ¬LeafReturnLocal i → y.regs i = x.regs i) := by
  wram_exec [leaf, h0]
  · have hne : x.regs count ≠ 0 := Nat.ne_of_gt hc
    wram_call (exec_leafProduct ha hb hab x hleft hright hp hq) with v ⟨hmem, hreg⟩
    have hvd : v.regs level = x.regs level := hreg level (by decide)
    have hvm : v.regs mode = x.regs mode := hreg mode (by decide)
    have hva : v.regs active = x.regs active := hreg active (by decide)
    wram_call (exec_pop v (by regs_frame) (by regs_frame) (by rwa [hvd]))
      with y ⟨hymem, hyl, hym, hya, hyr⟩
    refine ⟨by omega, ?_, by rwa [hvd] at hyl, by rwa [hvd, hvm] at hym, by rwa [hvd, hva] at hya,
      fun i hi => ?_⟩
    · simp only [hne, ↓reduceIte]
      exact hymem.trans hmem
    · simp only [LeafReturnLocal, not_or] at hi
      exact (hyr i hi.2.1).trans (hreg i hi.1)
  · have heq : x.regs count = 0 := Nat.eq_zero_of_not_pos hc
    wram_call (exec_pop _ (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp; exact hd))
      with y ⟨hymem, hyl, hym, hya, hyr⟩
    wram_simp at hymem hyl hym hya
    refine ⟨by omega, by simp only [heq, ↓reduceIte]; exact hymem, hyl, hym, hya, fun i hi => ?_⟩
    simp only [LeafReturnLocal, not_or] at hi
    rcases hi with ⟨_, hip, hit⟩
    rw [hyr i hip]
    wram_simp

/-! ### Terminal case of the actual pruned-query controller -/

/-- Registers written by frame loading and a terminal controller phase. -/
def LeafStepLocal (i : Fin registers) : Prop := LoadFrameLocal i ∨ LeafReturnLocal i

instance (i : Fin registers) : Decidable (LeafStepLocal i) :=
  inferInstanceAs (Decidable (LoadFrameLocal i ∨ LeafReturnLocal i))

/-- The actual controller reads its frame and takes both real entry/leaf comparisons.
The only possible store is the requested product at this depth's value-row base. -/
theorem exec_leafStep {w p : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (hab : GenericRAM.Signed.Fits w (a * b))
    (x : Data registers) (h0 : x.regs nil = 0) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4) (hm : x.regs mode = 0)
    (hd : x.regs level = x.regs inputDepth)
    (hpref : x.mem (x.regs frames + 4 * x.regs level + 1) = p)
    (hleft : x.mem (x.regs arrayA + p) = encode a)
    (hright : x.mem (x.regs arrayB + p) = encode b)
    (hw : Fits (w + 2) (x.regs frames + 4 * (x.regs level + 1) + x.regs lists +
      x.regs values + (x.regs level + 1) * x.regs span + x.regs level +
      x.regs arrayA + p + x.regs arrayB + p + 12)) :
    ∃ y, ExecWithin (w + 2) step x y 43 ∧
      y.mem = (if x.mem (x.regs frames + 4 * x.regs level) = 0 then x.mem else
        Function.update x.mem (x.regs values + x.regs level * x.regs span)
          (encode (a * b))) ∧
      y.regs level = (if x.regs level = 0 then 0 else x.regs level - 1) ∧
      y.regs mode = (if x.regs level = 0 then 0 else 2) ∧
      y.regs active = (if x.regs level = 0 then 0 else x.regs active) ∧
      (∀ i, ¬LeafStepLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold step
  wram_call (exec_loadFrame x ..) with u ⟨humem, _, huc, hup, _, _, _, huv, _, _, _, hureg⟩
  have hud : u.regs level = x.regs level := by regs_frame
  have hup' : u.regs leafPrefix = p := hup.trans hpref
  refine WP.branch_eq (by regs_frame : u.regs mode = 0) (by regs_frame : u.regs nil = 0)
    (fun _ => ?_) (fun h => by omega)
  unfold enter
  refine WP.branch_eq (by regs_frame : u.regs level = x.regs level)
    (by regs_frame : u.regs inputDepth = x.regs inputDepth) (fun _ => ?_) (fun h => absurd hd h)
  wram_call (exec_leaf ha hb hab u ..) [humem, hup', hud, hleft, hright]
    with y ⟨hymem, hyl, hym, hya, hyreg⟩
  exact ⟨by omega, by simpa only [huc, huv, humem] using hymem,
    by simpa only [hud] using hyl, by simpa only [hud, hureg mode (by decide), hm] using hym,
    by simpa only [hud, hureg active (by decide)] using hya,
    fun i hi => (hyreg i (mt Or.inr hi)).trans (hureg i (mt Or.inl hi))⟩

/-- A terminal node is one actual iteration of the existing native loop. Its 43 body
instructions plus the two loop instructions are charged before any continuation. -/
theorem exec_controller_leaf {w p : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (hab : GenericRAM.Signed.Fits w (a * b))
    (x : Data registers) (h0 : x.regs nil = 0) (h1 : x.regs one = 1)
    (h4 : x.regs frameWidth = 4) (hm : x.regs mode = 0)
    (hd : x.regs level = x.regs inputDepth) (hactive : x.regs active = 1)
    (hpref : x.mem (x.regs frames + 4 * x.regs level + 1) = p)
    (hleft : x.mem (x.regs arrayA + p) = encode a)
    (hright : x.mem (x.regs arrayB + p) = encode b)
    (hw : Fits (w + 2) (x.regs frames + 4 * (x.regs level + 1) + x.regs lists +
      x.regs values + (x.regs level + 1) * x.regs span + x.regs level +
      x.regs arrayA + p + x.regs arrayB + p + 12)) :
    ∃ y, y.mem = (if x.mem (x.regs frames + 4 * x.regs level) = 0 then x.mem else
        Function.update x.mem (x.regs values + x.regs level * x.regs span)
          (encode (a * b))) ∧
      y.regs level = (if x.regs level = 0 then 0 else x.regs level - 1) ∧
      y.regs mode = (if x.regs level = 0 then 0 else 2) ∧
      y.regs active = (if x.regs level = 0 then 0 else 1) ∧
      (∀ i, ¬LeafStepLocal i → y.regs i = x.regs i) ∧
      LoopPrefix (w + 2) (.lt nil active) step x y 45 := by
  obtain ⟨y, hy, hmem, hyl, hym, hya, hreg⟩ :=
    exec_leafStep ha hb hab x h0 h1 h4 hm hd hpref hleft hright hw
  refine ⟨y, hmem, hyl, hym, by simpa only [hactive] using hya, hreg, ?_⟩
  exact .single (by simp only [Cond.holds_lt, h0, hactive]; decide) hy

/-! ### Computed child-frame writes -/

/-- Registers changed while constructing and entering one child frame. -/
def PushLocal (i : Fin registers) : Prop :=
  i = childFrame ∨ i = temporary₂ ∨ i = childPrefix ∨ i = childStride ∨ i = address ∨
    i = level ∨ i = mode

instance (i : Fin registers) : Decidable (PushLocal i) :=
  inferInstanceAs (Decidable
    (i = childFrame ∨ i = temporary₂ ∨ i = childPrefix ∨ i = childStride ∨ i = address ∨
      i = level ∨ i = mode))

private theorem push_preserves (i : Fin registers) : ¬PushLocal i → push.Preserves i := by
  decide +kernel +revert

/-- Source field registers of `push`. -/
private abbrev pushFields : Fin 4 → Fin registers :=
  ![childCount, childPrefix, childStride, nil]

/-- The child list's actual count is written to the computed frame, followed by the new leaf
prefix, stride and zero term counter. All scalar fit premises follow from the displayed budget. -/
theorem exec_push {w : ℕ} (x : Data registers) (h0 : x.regs nil = 0)
    (h1 : x.regs one = 1) (h4 : x.regs frameWidth = 4) (h10 : x.regs ten = 10)
    (hw : Fits w (x.regs frames + x.regs nextLevel * 4 + x.regs leafPrefix +
      x.regs term * x.regs stride + x.regs stride * 10 + 8)) :
    ∃ y, ExecWithin w push x y 15 ∧ y.regs level = x.regs nextLevel ∧ y.regs mode = 0 ∧
      y.regs childFrame = x.regs frames + x.regs nextLevel * 4 ∧
      y.regs childPrefix = x.regs leafPrefix + x.regs term * x.regs stride ∧
      y.regs childStride = x.regs stride * 10 ∧
      y.mem = writeWords x.mem (x.regs frames + x.regs nextLevel * 4)
        ![x.regs childCount, x.regs leafPrefix + x.regs term * x.regs stride,
          x.regs stride * 10, 0] ∧
      Modifies (Block.mk (x.regs frames + x.regs nextLevel * 4) 4).footprint x.mem y.mem ∧
      (∀ i, ¬PushLocal i → y.regs i = x.regs i) := by
  have hcode : push = ram[
      childFrame ← nextLevel * frameWidth; childFrame ← frames + childFrame;
      temporary₂ ← term * stride; childPrefix ← leafPrefix + temporary₂;
      childStride ← stride * ten;
      ⟪appendCode (storeRecord childFrame address one pushFields)
        (ram[ level ← nextLevel; mode ← #0 ])⟫ ] := rfl
  refine WP.exists_execWithin_preserves push_preserves ?_
  rw [hcode]
  wram_exec *
  refine WP.of_append_exec (storeRecord_exec childFrame address one pushFields _ (by decide)
    (by decide) (by wram_simp; exact h1) (by wram_simp; fits)) ?_
  rintro u ⟨humem, humod, _, huregs⟩
  wram_simp at humem humod
  have humem' : u.mem = writeWords x.mem (x.regs frames + x.regs nextLevel * 4)
      ![x.regs childCount, x.regs leafPrefix + x.regs term * x.regs stride,
        x.regs stride * 10, 0] := by
    rw [humem]
    congr 1
    funext i
    match i with
    | 0 | 1 => wram_simp
    | 2 => wram_simp; rfl
    | 3 => wram_simp; exact h0
  have unext : u.regs nextLevel = x.regs nextLevel :=
    (huregs nextLevel (by decide)).trans (by wram_simp)
  wram_exec *
  intro hregs
  wram_simp [huregs childFrame (by decide), huregs childPrefix (by decide),
    huregs childStride (by decide)]
  exact ⟨humem', humod, hregs⟩

/-! ### Charged initialization and encoding-array size -/

/-- The scalar registers initialized or advanced by the power routine. -/
def PowersLocal (i : Fin registers) : Prop :=
  i = nil ∨ i = one ∨ i = two ∨ i = ten ∨ i = nine ∨ i = frameWidth ∨ i = span ∨ i = index

instance (i : Fin registers) : Decidable (PowersLocal i) :=
  inferInstanceAs (Decidable
    (i = nil ∨ i = one ∨ i = two ∨ i = ten ∨ i = nine ∨ i = frameWidth ∨ i = span ∨ i = index))

/-- The five-register power assignment is injective. -/
theorem powerRegisters_injective : Function.Injective powerRegisters := by decide

/-- The power routine charges its five constant initializations and the renamed `4*L+5`
`Power.program` execution. The only width premise is a bound on ordinary input-derived
natural numbers. -/
theorem exec_powers {w L Q : ℕ} (x : Data registers) (hL : x.regs inputDepth = L)
    (hbound : Fits w (addressBound L Q)) :
    ∃ y, ExecWithin w powers x y (4 * L + 10) ∧ y.mem = x.mem ∧
      y.regs inputDepth = L ∧ y.regs span = 10 ^ L ∧ y.regs index = L ∧
      y.regs nil = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs ten = 10 ∧
      y.regs nine = 9 ∧ y.regs frameWidth = 4 ∧
      (∀ i, ¬PowersLocal i → y.regs i = x.regs i) := by
  have hspan : 1 ≤ (10 : ℕ) ^ L := Nat.one_le_pow L _ (by decide)
  have hscalar : L + 128 + 128 * 10 ^ L ≤ addressBound L Q := by
    have hm := Nat.mul_le_mul_left L hspan
    unfold addressBound
    nlinarith
  have hbase := hbound.of_le hscalar
  have h10 : Fits w 10 := hbase.of_le (by omega)
  have hfit_pow : Fits w (10 ^ L + L + 2) := hbase.of_le (by omega)
  wram_exec [powers, powerSetup, h10]
  wram_call (Power.exec_rename powerRegisters powerRegisters_injective 10 L (by decide) _
    (by change Data.regs _ ten = 10; wram_simp)
    (by change Data.regs _ inputDepth = L; wram_simp [hL]) hfit_pow)
    with y ⟨hv, hc, ho, hm, hb', hd', hframe⟩
  refine ⟨by omega, hm, hd', hv, hc, by regs_frame, ho, by regs_frame, hb', by regs_frame,
    by regs_frame, fun i hi => ?_⟩
  by_cases hid : i = inputDepth
  · subst hid
    exact (hd' : y.regs inputDepth = L).trans hL.symm
  · simp only [PowersLocal, not_or] at hi
    rcases hi with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hframe i fun j => by
      fin_cases j <;>
        simp only [powerRegisters, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq] <;> lrat_tauto]
    wram_simp

/-! ### Returning queried values in the actual input order -/

/-- Registers used while reporting the explicitly supplied query list. -/
def ReportLocal (i : Fin registers) : Prop :=
  i = index ∨ i = address ∨ i = query ∨ i = temporary

instance (i : Fin registers) : Decidable (ReportLocal i) :=
  inferInstanceAs (Decidable (i = index ∨ i = address ∨ i = query ∨ i = temporary))

/-- The finite native loop reads the original requests, including duplicates. Its only writes
are the `N` output cells; the value directory and original requests remain unchanged. -/
theorem exec_report {w N capacity : ℕ} (x : Data registers) (codes : ℕ → ℕ)
    (hN : x.regs queryCount = N)
    (hinput : ∀ i < N, x.mem (x.regs queries + i) = codes i)
    (hcodes : ∀ i < N, codes i < capacity)
    (hsrc : x.regs queries + N ≤ x.regs output ∨
      x.regs output + N ≤ x.regs queries)
    (hvals : x.regs values + capacity ≤ x.regs output ∨
      x.regs output + N ≤ x.regs values)
    (h1 : x.regs one = 1)
    (hw : Fits w (x.regs queries + N + x.regs values + capacity +
      x.regs output + N + N + 12)) :
    ∃ y, ExecWithin w report x y (9 * N + 3) ∧ y.regs index = N ∧
      (∀ i < N, y.mem (x.regs output + i) = x.mem (x.regs values + codes i)) ∧
      Modifies (Block.mk (x.regs output) N).footprint x.mem y.mem ∧
      (∀ i, ¬ReportLocal i → y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data registers) : Prop :=
    (∀ i < j, y.mem (x.regs output + i) = x.mem (x.regs values + codes i)) ∧
    (∀ i < N, y.mem (x.regs queries + i) = codes i) ∧
    (∀ q < capacity, y.mem (x.regs values + q) = x.mem (x.regs values + q)) ∧
    Modifies (Block.mk (x.regs output) N).footprint x.mem y.mem
  wram_exec [report]
  wram_loop_count P limit N cost 7 [hN]
  · exact ⟨hinput, Modifies.refl _ _⟩
  · intro k hk v m hidx ⟨hdone, hread, hvalue, hframe⟩
    have hread' : m (x.regs queries + k) = codes k := hread k hk
    have hcode_lt := hcodes k hk
    have hval' : m (x.regs values + codes k) = x.mem (x.regs values + codes k) :=
      hvalue (codes k) hcode_lt
    have hawaySrc (i : ℕ) (hi : i < N) : x.regs queries + i ≠ x.regs output + k := by
      rcases hsrc with h | h <;> omega
    have hawayVal (q : ℕ) (hq' : q < capacity) : x.regs values + q ≠ x.regs output + k := by
      rcases hvals with h | h <;> omega
    wram_exec * [reportStep, h1, hidx, hread', hval']
    refine ⟨by wram_simp [hidx], fun i hi => ?_, fun i hi => ?_, fun q hq' => ?_, fun a ha => ?_⟩
    · by_cases he : i = k
      · subst he
        wram_simp
      · wram_simp
        exact hdone i (by omega)
    · have hne := hawaySrc i hi
      wram_simp [hne]
      exact hread i hi
    · have hne := hawayVal q hq'
      wram_simp [hne]
      exact hvalue q hq'
    · have hnot : a ≠ x.regs output + k := by
        intro he
        apply ha
        rw [Block.mem_footprint]
        change x.regs output ≤ a ∧ a < x.regs output + N
        omega
      wram_simp [hnot]
      exact hframe a ha
  · rintro v m hidx ⟨hdone, -, -, hframe⟩
    refine ⟨by omega, hidx, hdone, hframe, fun i hi => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    simp only [ReportLocal, not_or] at hi
    rcases hi with ⟨h1', _, _, _⟩
    wram_simp [h1']

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
