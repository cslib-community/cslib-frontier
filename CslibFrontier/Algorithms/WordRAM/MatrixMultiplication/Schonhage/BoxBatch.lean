/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Kernel
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Prepare
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Resources
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Log

/-!
# Native batches sharing a sparse box table

One fixed 64-register standard WordRAM program reads original signed leaf arrays and
an ordinary wanted-code list, builds the shared geometry and retained values once,
and computes each wanted sparse query. Answers are stored in order, including repeated
requests. No intermediate table, layout, execution or timing oracle is an input.

## Main definitions

* `BoxBatch.queryProgram`: reusable native batch over actual table readback.
* `BoxBatch.program`: original-input preparation followed by the complete batch.
* `BoxBatch.input`: original headers, signed arrays and wanted codes.
* `BoxBatch.admissionWidth`: sufficient physical width derived from original parameters.

## Main results

* `BoxBatch.exec_queryProgram`: charged batch execution, exact answers and memory frames.
* `BoxBatch.runs_wide`: initialized prefix and charged halt sharing the same answer memory.
* `BoxBatch.runs_bilinear`: canonical encodings compute all original bilinear-product coordinates.
* `BoxBatch.queryTime_eq_alpha`: sparse query work plus linear batch overhead.
* `BoxBatch.preparationTime_le`: one separate geometry and retained-table charge.
* `BoxBatch.prefix_bounded`: original-input bounds at every wider execution prefix.

This original native controller reuses the finite query semantics of `BoxQuery`; it
introduces no further source theorem. It consumes the wanted list as original data.
Constructing that list from matrix entries, scheduling all tiles with shared geometry,
and the improved complete thin-product/Exact Triangle bound remain separate work toward
the ordinary-3SUM exponent 1.9992. No end-to-end exponent is claimed here.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Batch query loop program -/

/-- The same fixed register bank as the actual table and query kernels. -/
abbrev registers : ℕ := BoxQuery.registers

namespace Reg

/-- Address of the next wanted output code. -/
abbrev next : Fin registers := 43
/-- Exclusive end of the original wanted-code array. -/
abbrev stop : Fin registers := 44
/-- Address of the next signed result. -/
abbrev output : Fin registers := 45

end Reg

/-- Load exactly one original wanted code. -/
@[expose] def loadQuery : Code .standard registers := ram[
  BoxQuery.Reg.query ← *Reg.next ]

/-- Store one actual signed result and advance both physical cursors. -/
@[expose] def finishQuery : Code .standard registers := ram[
  *Reg.output ← BoxQuery.Reg.answer;
  Reg.next ← Reg.next + BoxTable.Reg.one;
  Reg.output ← Reg.output + BoxTable.Reg.one ]

/-- One wanted query, with no repeated preparation. -/
@[expose] def body : Code .standard registers :=
  .seq loadQuery (.seq BoxQuery.queryProgram finishQuery)

/-- Reuse one real table for every wanted code in its original order. -/
@[expose] def queryProgram : Code .standard registers :=
  .loop (.lt Reg.next Reg.stop) body

/-- Every query preserves the batch cursors until the explicit finish instructions. -/
theorem query_preserves :
    BoxQuery.queryProgram.Preserves Reg.next ∧
      BoxQuery.queryProgram.Preserves Reg.stop ∧
      BoxQuery.queryProgram.Preserves Reg.output := by decide

/-- The reusable batch has a fixed code size, independently of the batch length. -/
theorem queryProgram_size_le : queryProgram.size + 1 ≤ 2048 := by decide

/-- Neither the batch loop nor its sparse query kernel reads physical width. -/
theorem not_readsWidth : ¬queryProgram.ReadsWidth := by decide

/-! ### Correctness and charged execution of a sparse-query batch -/

/-- Persistent ordinary arguments of the reused tile; no execution or resource fields. -/
structure Arguments (L t AA BB D V K : ℕ) (x : Data registers) : Prop where
  /-- Original encoding depth. -/
  levels : x.regs BoxTable.Reg.levels = L
  /-- Original sparse threshold. -/
  threshold : x.regs BoxTable.Reg.threshold = t
  /-- Actual encoding-array length. -/
  span : x.regs BoxTable.Reg.span = 10 ^ L
  /-- Actual left array base. -/
  arrayA : x.regs BoxTable.Reg.arrayA = AA
  /-- Actual right array base. -/
  arrayB : x.regs BoxTable.Reg.arrayB = BB
  /-- Shared directory base. -/
  directory : x.regs BoxTable.Reg.directory = D
  /-- Retained signed value-table base. -/
  values : x.regs BoxTable.Reg.values = V
  /-- Actual compact box count. -/
  count : x.regs BoxTable.Reg.count = K

/-- The actual native batch charge, including every load, store, cursor increment and loop test. -/
@[expose] def queryTime {L : ℕ} (m t : ℕ) (qs : List (OutStr L)) : ℕ :=
  (qs.map fun η => BoxQuery.queryTime m t η + 6).sum + 2

/-- Original addresses cover the reused kernel, batch cursors and their one-past-end values. -/
@[expose] def addressBound (L t AA BB D V K Q O N : ℕ) : ℕ :=
  BoxQuery.queryAddressBound L t AA BB D V K + Q + O + 2 * N + 1

/-- Execute all wanted codes against one actual retained table. The input list may be
empty or contain duplicates. The same final memory stores every answer in order and
preserves source/table readback and all words outside the stack and output intervals. -/
theorem exec_queryProgram {w L m t AA BB D V K A B Q O : ℕ}
    (qs : List (OutStr L)) (x : Data registers) (hx : Arguments L t AA BB D V K x)
    (hnext : x.regs Reg.next = Q) (hstop : x.regs Reg.stop = Q + qs.length)
    (hout : x.regs Reg.output = O)
    (a b : Leaf L → ℤ) (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hη : ∀ η ∈ qs, (innerSetO η).card = m)
    (hcodes : ∀ i : Fin qs.length, x.mem (Q + i.val) = (PrunedQuery.queryIndex (qs.get i)).val)
    (hK : K = (boxes L m t).card)
    (hAA : AA + 10 ^ L ≤ V + K) (hBB : BB + 10 ^ L ≤ V + K)
    (hDir : D + (m - t + 1) * 10 ^ L ≤ V + K)
    (hQ : Q + qs.length ≤ V + K)
    (hO : V + K + 5 * BoxQuery.stackCapacity L ≤ O)
    (hread : BoxQuery.Readback m t D V AA BB a b x.mem)
    (hfit : Fits (w + 2) (addressBound L t AA BB D V K Q O qs.length))
    (hmag : GenericRAM.Signed.Fits w (BoxQuery.magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) queryProgram x y (queryTime m t qs) ∧
      Arguments L t AA BB D V K y ∧ y.regs Reg.next = Q + qs.length ∧
      y.regs Reg.stop = Q + qs.length ∧ y.regs Reg.output = O + qs.length ∧
      (∀ i : Fin qs.length, y.mem (O + i.val) =
        Signed.encode (BoxQuery.queryValue m t (qs.get i) a b)) ∧
      BoxQuery.Readback m t D V AA BB a b y.mem ∧
      (∀ p, ¬((V + K ≤ p ∧ p < V + K + 5 * BoxQuery.stackCapacity L) ∨
        (O ≤ p ∧ p < O + qs.length)) → y.mem p = x.mem p) := by
  unfold addressBound at hfit
  unfold queryProgram
  wram_fold (fun rest z => ∃ pref, pref ++ rest = qs ∧
      Arguments L t AA BB D V K z ∧ z.regs Reg.next = Q + pref.length ∧
      z.regs Reg.stop = Q + qs.length ∧ z.regs Reg.output = O + pref.length ∧
      (∀ i : Fin pref.length, z.mem (O + i.val) =
        Signed.encode (BoxQuery.queryValue m t (pref.get i) a b)) ∧
      BoxQuery.Readback m t D V AA BB a b z.mem ∧
      (∀ p, ¬((V + K ≤ p ∧ p < V + K + 5 * BoxQuery.stackCapacity L) ∨
        (O ≤ p ∧ p < O + pref.length)) → z.mem p = x.mem p))
    over qs cost (fun η => BoxQuery.queryTime m t η + 4)
  case init =>
    exact ⟨[], rfl, hx, by simpa using hnext, hstop, by simpa using hout,
      fun i => Fin.elim0 i, hread, fun _ _ => rfl⟩
  case exit =>
    rintro v mem ⟨pref, hsp, -, hn, hs, -⟩
    simp only [List.append_nil] at hsp
    subst hsp
    omega
  case step =>
    rintro η rest v mem ⟨pref, hsp, zx, zn, zs, zo, zans, zr, zframe⟩
    have hlen : pref.length + (rest.length + 1) = qs.length := by
      simpa using congrArg List.length hsp
    refine ⟨by omega, ?_⟩
    have hload : mem (Q + pref.length) = (PrunedQuery.queryIndex η).val := by
      rw [zframe _ (by omega)]
      have hidx : qs[pref.length]'(by omega) = η := by
        simp [← hsp]
      simpa [hidx] using hcodes ⟨pref.length, by omega⟩
    unfold body loadQuery finishQuery
    wram_exec * [zn, hload]
    wram_call (BoxQuery.exec_queryProgram _ η (hη η (by rw [← hsp]; simp)) a b ha hb ..)
      [hK, hAA, hBB, hDir, zr, hmag] with u ⟨up, _, ua, ur, uf⟩
    simp only [Data.set_mem, Data.havoc_mem] at uf
    have vn : u.regs Reg.next = Q + pref.length :=
      (‹ExecWithin _ _ _ u _›.regs_eq query_preserves.1).trans (by wram_simp [zn])
    have vo : u.regs Reg.output = O + pref.length :=
      (‹ExecWithin _ _ _ u _›.regs_eq query_preserves.2.2).trans (by wram_simp [zo])
    have vs : u.regs Reg.stop = Q + qs.length :=
      (‹ExecWithin _ _ _ u _›.regs_eq query_preserves.2.1).trans (by wram_simp [zs])
    wram_exec * [vn, vo, ua, up.one]
    refine ⟨pref ++ [η], by simpa using hsp, by regs_frame,
      by wram_simp [vn, List.length_append, List.length_singleton, Nat.add_assoc],
      by wram_simp [vs],
      by wram_simp [vo, List.length_append, List.length_singleton, Nat.add_assoc], fun i => ?_,
      ur.transport hAA hBB hDir (by rw [hK]) fun p hp => by wram_simp, fun p hp => ?_⟩
    · by_cases hi : i.val < pref.length
      · have hne : O + i.val ≠ O + pref.length := by omega
        wram_simp [hne, uf (O + i.val) (by omega)]
        simpa [List.get_eq_getElem, List.getElem_append_left hi] using zans ⟨i.val, hi⟩
      · have hilt : i.val < pref.length + 1 := by simpa using i.isLt
        have hieq : i.val = pref.length := by omega
        wram_simp [hieq]
        simp [List.get_eq_getElem, hieq]
    · simp only [List.length_append, List.length_singleton] at hp
      wram_simp
      exact (uf p (by omega)).trans (zframe p (by omega))
  case post =>
    rintro v mem ⟨pref, hsp, yx, yn, ys, yo, yans, yr, yf⟩
    simp only [List.append_nil] at hsp
    subst hsp
    exact ⟨by simp only [queryTime, Nat.add_assoc, Nat.reduceAdd]; omega,
      yx, yn, ys, yo, yans, yr, yf⟩

/-! ### Original input layout and scalar bounds -/

section InputLayout

attribute [local wram_arith] BoxQuery.magnitudeBound BoxQuery.queryAddressBound
  BoxQuery.stackCapacity

/-- Original headers, signed leaf arrays, and ordinary wanted output codes. -/
@[expose] def input {L : ℕ} (m t : ℕ) (qs : List (OutStr L))
    (a b : Fin (10 ^ L) → ℤ) : List ℕ :=
  [L, m, t, qs.length] ++ List.ofFn (fun i => Signed.encode (a i)) ++
    List.ofFn (fun i => Signed.encode (b i)) ++
    qs.map (fun η => (PrunedQuery.queryIndex η).val)

/-- First wanted code, immediately after both original arrays. -/
@[expose, local wram_arith] def queryBase (L : ℕ) : ℕ := 5 + 2 * 10 ^ L

/-- Shared geometry follows the entire wanted array. -/
@[expose, local wram_arith] def directoryBase (L N : ℕ) : ℕ := queryBase L + N

/-- Compact descriptors follow the shared directory. -/
@[expose, local wram_arith] def recordBase (L m t N : ℕ) : ℕ :=
  directoryBase L N + (m - t + 1) * 10 ^ L

/-- Retained signed values follow the compact descriptors. -/
@[expose, local wram_arith] def valueBase (L m t N : ℕ) : ℕ :=
  recordBase L m t N + 3 * (boxes L m t).card

/-- The work stack starts beyond all retained table words. -/
@[expose, local wram_arith] def stackBase (L m t N : ℕ) : ℕ :=
  valueBase L m t N + (boxes L m t).card

/-- Results follow the entire uncleared work-stack allocation. -/
@[expose, local wram_arith] def outputBase (L m t N : ℕ) : ℕ :=
  stackBase L m t N + 5 * BoxQuery.stackCapacity L

/-- End of every potentially written word, including the result array. -/
@[expose] def memoryEnd (L m t N : ℕ) : ℕ := outputBase L m t N + N

/-- One original-input scalar bound covers adaptation, construction and batch execution. -/
@[expose, local wram_arith] def originalAddressBound (L m t N : ℕ) : ℕ :=
  100000 * (L + m + t + N + (L + 1) * 10 ^ L + 64)

/-- Shared construction is paid once; the final twelve instructions adapt the batch layout. -/
@[expose] def preparationTime (L m t : ℕ) : ℕ :=
  BoxQuery.preparationTime L m t + 12

@[simp] theorem length_input {L : ℕ} (m t : ℕ) (qs : List (OutStr L))
    (a b : Fin (10 ^ L) → ℤ) :
    (input m t qs a b).length = 4 + 2 * 10 ^ L + qs.length := by
  simp only [input, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn, List.length_map]
  omega

/-- Actual initialized scalar headers, source arrays and wanted codes. -/
theorem input_readback {L : ℕ} (m t : ℕ) (qs : List (OutStr L))
    (a b : Fin (10 ^ L) → ℤ) :
    let x : Data registers := (State.init (input m t qs a b)).data
    x.mem 1 = L ∧ x.mem 2 = m ∧ x.mem 3 = t ∧ x.mem 4 = qs.length ∧
      (∀ i : Fin (10 ^ L), x.mem (5 + i.val) = Signed.encode (a i)) ∧
      (∀ i : Fin (10 ^ L), x.mem (5 + 10 ^ L + i.val) = Signed.encode (b i)) ∧
      (∀ i : Fin qs.length, x.mem (queryBase L + i.val) =
        (PrunedQuery.queryIndex (qs[i.val])).val) := by
  dsimp only
  have hfive (n : ℕ) : 1 + (1 + (1 + (1 + (1 + n)))) = 5 + n := by omega
  refine ⟨by simp [State.init, Data.init, input], by simp [State.init, Data.init, input],
    by simp [State.init, Data.init, input], by simp [State.init, Data.init, input],
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simpa [State.init, input, Block.read, List.append_assoc] using
      Data.init_realizes_append (r := registers) [L, m, t, qs.length]
        (List.ofFn fun j => Signed.encode (a j))
        (List.ofFn (fun j => Signed.encode (b j)) ++
          qs.map fun η => (PrunedQuery.queryIndex η).val) ⟨i.val, by simp⟩
  · simpa [State.init, input, Block.read, List.append_assoc, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, hfive] using
      Data.init_realizes_append (r := registers)
        ([L, m, t, qs.length] ++ List.ofFn fun j => Signed.encode (a j))
        (List.ofFn fun j => Signed.encode (b j))
        (qs.map fun η => (PrunedQuery.queryIndex η).val) ⟨i.val, by simp⟩
  · simpa [State.init, input, Block.read, queryBase, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm, two_mul, hfive] using
      Data.init_realizes_append (r := registers)
        ([L, m, t, qs.length] ++ List.ofFn (fun j => Signed.encode (a j)) ++
          List.ofFn fun j => Signed.encode (b j))
        (qs.map fun η => (PrunedQuery.queryIndex η).val) [] ⟨i.val, by simp⟩

/-- Original scalar and source envelopes admit the complete physical input. -/
theorem input_fits {w L m t A B : ℕ} (qs : List (OutStr L))
    (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (haddr : Fits (w + 2) (originalAddressBound L m t qs.length))
    (hmag : GenericRAM.Signed.Fits w (BoxQuery.magnitudeBound L A B : ℕ)) :
    InputFits (w + 2) (input m t qs a b) := by
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · rw [length_input]
    exact haddr.of_le (by wram_omega)
  · intro v hv
    simp only [input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((hv | hv) | hv) | hv
    · rcases hv with rfl | rfl | rfl | rfl <;> exact haddr.of_le (by wram_omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (Signed.encode_fits (hmag.of_natAbs_le ((ha i).trans (by wram_omega)))).mono (by omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (Signed.encode_fits (hmag.of_natAbs_le ((hb i).trans (by wram_omega)))).mono (by omega)
    · obtain ⟨η, _, rfl⟩ := List.mem_map.mp hv
      have := (PrunedQuery.queryIndex η).isLt
      exact haddr.of_le (by wram_omega)

/-- Original bounds cover the unchanged complete shared-table constructor. -/
theorem constructor_address_le (L m t N : ℕ) (hm : m ≤ L) :
    100 * (directoryBase L N + 5 + (5 + 10 ^ L) + L + m + t +
      (m - t + 1) * 10 ^ L + 10) ≤ originalAddressBound L m t N := by
  have := Nat.mul_le_mul_right (10 ^ L) (by omega : m - t + 1 ≤ L + 1)
  have := Nat.le_mul_of_pos_left (10 ^ L) (by omega : 0 < L + 1)
  wram_omega

/-- Original bounds also cover the batch kernel, including every cursor increment. -/
theorem query_address_le (L m t N : ℕ) (hm : m ≤ L) :
    BoxQuery.queryAddressBound L t 5 (5 + 10 ^ L) (directoryBase L N)
      (valueBase L m t N) (boxes L m t).card + queryBase L + outputBase L m t N + 2 * N + 1 ≤
      originalAddressBound L m t N := by
  have hK := Nat.count_le (BoxTable.Eligible L (m - t)) (n := (m - t + 1) * 10 ^ L)
  rw [BoxTable.count_eligible_eq_card_boxes] at hK
  have hS := Nat.mul_le_mul_right (10 ^ L) (by omega : m - t + 1 ≤ L + 1)
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  wram_omega

end InputLayout

/-! ### Original-input logarithmic admission -/

/-- Positive physical admission determined by original header and signed-array bounds. -/
@[expose] def admissionWidth (L m t N A B : ℕ) : ℕ :=
  Nat.clog 2 (BoxQuery.magnitudeBound L A B + originalAddressBound L m t N + 1) + 3

theorem admissionWidth_pos (L m t N A B : ℕ) : 0 < admissionWidth L m t N A B := by
  unfold admissionWidth
  omega

/-- Every sufficiently wide physical machine admits all original signed and scalar bounds. -/
theorem admission_bounds {W L m t N A B : ℕ} (hW : admissionWidth L m t N A B ≤ W) :
    0 < W - 2 ∧ Fits W (originalAddressBound L m t N) ∧
      GenericRAM.Signed.Fits (W - 2) (BoxQuery.magnitudeBound L A B : ℕ) := by
  unfold admissionWidth at hW
  have hw : 0 < W - 2 := by omega
  set B0 := BoxQuery.magnitudeBound L A B + originalAddressBound L m t N + 1 with hB0
  refine ⟨hw, fits_of_lt_clog_le (by omega : _ < B0)
      (by omega), hw,
    (neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _), ?_⟩
  exact_mod_cast fits_of_lt_clog_le (by omega : _ < B0)
    (by omega)

/-- A fixed original-input word/support envelope, independent of larger physical widths. -/
@[expose] def wordBound (L m t N A B : ℕ) : ℕ :=
  16 * (BoxQuery.magnitudeBound L A B + originalAddressBound L m t N + 1)

/-- Minimum-width data are strictly below the same original polynomial envelope. -/
theorem pow_admissionWidth_lt_wordBound (L m t N A B : ℕ) :
    2 ^ admissionWidth L m t N A B < wordBound L m t N A B := by
  let budget : ℕ := BoxQuery.magnitudeBound L A B + originalAddressBound L m t N + 1
  have h : 2 ^ Nat.clog 2 budget < 2 * budget :=
    Nat.pow_clog_lt_mul Nat.one_lt_two (Nat.succ_ne_zero _)
  change 2 ^ (Nat.clog 2 budget + 3) < 16 * budget
  rw [pow_add]
  omega

/-! ### Shared table preparation before the query batch -/

section Prepare

attribute [local wram_arith] originalAddressBound valueBase recordBase directoryBase queryBase
  BoxQuery.directoryBase preparationTime BoxQuery.preparationTime outputBase stackBase
  BoxQuery.stackCapacity

/-- Keep every original wanted code before the shared geometry allocation. -/
@[expose] def relocateDirectory : Code .standard registers := ram[
  BoxTable.Reg.directory ← BoxTable.Reg.directory + BoxQuery.Reg.query ]

/-- Compute actual cursors and reserve the same uncleared stack as the reusable kernel. -/
@[expose] def initializeCursors : Code .standard registers := ram[
  Reg.next ← BoxTable.Reg.arrayB + BoxTable.Reg.span;
  Reg.stop ← Reg.next + BoxQuery.Reg.query;
  BoxTable.Reg.temporary ← #1;
  Reg.output ← BoxTable.Reg.levels + BoxTable.Reg.temporary;
  Reg.output ← Reg.output * BoxTable.Reg.span;
  BoxTable.Reg.temporary ← #10;
  Reg.output ← Reg.output + BoxTable.Reg.temporary;
  BoxTable.Reg.temporary ← #5;
  Reg.output ← Reg.output * BoxTable.Reg.temporary;
  Reg.output ← Reg.output + BoxTable.Reg.values;
  Reg.output ← Reg.output + BoxTable.Reg.count ]

/-- Adapt original words, construct one real table, and initialize the actual batch. -/
@[expose] def prepare : Code .standard registers :=
  .seq BoxQuery.loadInput (.seq relocateDirectory
    (.seq (.seq BoxTable.geometry BoxTable.tile) initializeCursors))

/-- Complete ordinary-input program: shared preparation followed by all wanted queries. -/
@[expose] def program : Code .standard registers := .seq prepare queryProgram

/-- The actual batch adapter constructs the retained table and initializes all batch cursors. -/
theorem exec_prepare {w L m t N A B : ℕ} (hmL : m ≤ L) (x : Data registers)
    (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (hL : x.mem 1 = L) (hm : x.mem 2 = m) (ht : x.mem 3 = t) (hN : x.mem 4 = N)
    (hleft : ∀ i : Fin (10 ^ L), x.mem (5 + i.val) = Signed.encode (a i))
    (hright : ∀ i : Fin (10 ^ L), x.mem (5 + 10 ^ L + i.val) = Signed.encode (b i))
    (haddr : Fits (w + 2) (originalAddressBound L m t N))
    (hmag : GenericRAM.Signed.Fits w (BoxQuery.magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) prepare x y (preparationTime L m t) ∧
      y.regs BoxTable.Reg.levels = L ∧ y.regs BoxTable.Reg.threshold = t ∧
      y.regs BoxTable.Reg.span = 10 ^ L ∧
      y.regs BoxTable.Reg.arrayA = 5 ∧ y.regs BoxTable.Reg.arrayB = 5 + 10 ^ L ∧
      y.regs BoxTable.Reg.directory = directoryBase L N ∧
      y.regs BoxTable.Reg.values = valueBase L m t N ∧
      y.regs BoxTable.Reg.count = (boxes L m t).card ∧
      y.regs Reg.next = queryBase L ∧ y.regs Reg.stop = queryBase L + N ∧
      y.regs Reg.output = outputBase L m t N ∧
      BoxQuery.Readback m t (directoryBase L N) (valueBase L m t N) 5 (5 + 10 ^ L)
        (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ)) y.mem ∧
      (∀ p, ¬(directoryBase L N ≤ p ∧ p < stackBase L m t N) → y.mem p = x.mem p) := by
  have hp : 0 < 10 ^ L := Nat.pow_pos (by decide)
  have hT0 : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  have hK := Nat.count_le (BoxTable.Eligible L (m - t)) (n := (m - t + 1) * 10 ^ L)
  rw [BoxTable.count_eligible_eq_card_boxes] at hK
  have hS := Nat.mul_le_mul_right (10 ^ L) (by omega : m - t + 1 ≤ L + 1)
  have hcurFit : Fits (w + 2)
      (100 * (L + N + valueBase L m t N + (boxes L m t).card + (L + 1) * 10 ^ L + 64)) :=
    haddr.of_le (by wram_omega)
  have hfReloc : Fits (w + 2) (BoxQuery.directoryBase L + N) := haddr.of_le (by wram_omega)
  have htable : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ) :=
    hmag.of_natAbs_le (by
      simpa only [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_pow,
        Int.natAbs_natCast] using BoxQuery.table_magnitudeBound_le L A B)
  refine WP.exists_execWithin ?_
  unfold prepare
  wram_call (BoxQuery.exec_loadInput (L := L) (m := m) (t := t) (Q := N) x hL hm ht hN
    (haddr.of_le (by wram_omega)))
    with u ⟨uL, um, ut, uN, uA, uB, uD, uμ⟩
  have hreloc : ∃ v, ExecWithin (w + 2) relocateDirectory u v 1 ∧
      v = u.set BoxTable.Reg.directory (BoxQuery.directoryBase L + N) := by
    wram_exec [relocateDirectory, *]; rfl
  wram_call hreloc with v rfl
  wram_call (BoxTable.exec_constructor (L := L) (m := m) (t := t) (D := directoryBase L N)
    (AA := 5) (BB := 5 + 10 ^ L) _
    (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ))
    (fun τ => ha _) (fun τ => hb _)
    (by wram_simp [uL]) (by wram_simp [um]) (by wram_simp [ut])
    (by wram_simp; wram_omega) (by wram_simp [uA]) (by wram_simp [uB])
    (by wram_omega) (by wram_omega)
    (fun i => by simpa only [Data.set_mem, uμ, BoxTable.leafIndex_leafAt] using hleft i)
    (fun i => by simpa only [Data.set_mem, uμ, BoxTable.leafIndex_leafAt] using hright i)
    (haddr.of_le (constructor_address_le L m t N hmL)) htable)
    with z ⟨zL, zm, zt, zH, zT, zD, zR, zV, zK, zA, zB, zdir, zvalues, zframe⟩
  have zN : z.regs BoxQuery.Reg.query = N := by regs_frame
  have zV' : z.regs BoxTable.Reg.values = valueBase L m t N := zV
  wram_exec [initializeCursors, zB, zT, zN, zL, zV', zK]
  refine ⟨by wram_omega,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by wram_simp; wram_omega, by wram_simp; wram_omega, by wram_simp; wram_omega, ?_, ?_⟩
  · constructor
    · intro i
      wram_simp
      rw [zframe _ (by wram_omega [i.isLt])]
      simpa only [Data.set_mem, uμ, BoxTable.leafIndex_leafAt] using hleft i
    · intro i
      wram_simp
      rw [zframe _ (by wram_omega [i.isLt])]
      simpa only [Data.set_mem, uμ, BoxTable.leafIndex_leafAt] using hright i
    · intro s hs; wram_simp; exact zdir s hs
    · intro s hs hv; wram_simp; exact zvalues s hs hv
  · intro p hp'
    wram_simp
    rw [zframe p (by wram_omega)]
    exact congrFun uμ p

end Prepare

/-! ### Initialized batch execution and width/bilinear clients -/

section Initialized

attribute [local wram_arith] memoryEnd outputBase stackBase valueBase recordBase directoryBase
  queryBase

/-- Construct one retained table from original input and execute every wanted query,
with separately charged shared preparation and complete native batch execution. -/
theorem exec_input {w L m t A B : ℕ} (hmL : m ≤ L) (qs : List (OutStr L))
    (hη : ∀ η ∈ qs, (innerSetO η).card = m)
    (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (haddr : Fits (w + 2) (originalAddressBound L m t qs.length))
    (hmag : GenericRAM.Signed.Fits w (BoxQuery.magnitudeBound L A B : ℕ)) :
    InputFits (w + 2) (input m t qs a b) ∧
    ∃ y, ExecWithin (w + 2) program (State.init (input m t qs a b)).data y
        (preparationTime L m t + queryTime m t qs) ∧
      y.Bounded (w + 2) ∧
      Arguments L t 5 (5 + 10 ^ L) (directoryBase L qs.length)
        (valueBase L m t qs.length) (boxes L m t).card y ∧
      y.regs Reg.next = queryBase L + qs.length ∧
      y.regs Reg.stop = queryBase L + qs.length ∧
      y.regs Reg.output = memoryEnd L m t qs.length ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m t qs.length + i.val) =
        Signed.encode (BoxQuery.queryValue m t (qs.get i)
          (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ)))) ∧
      BoxQuery.Readback m t (directoryBase L qs.length) (valueBase L m t qs.length)
        5 (5 + 10 ^ L) (fun τ => a (Encoding.leafIndex τ))
          (fun τ => b (Encoding.leafIndex τ)) y.mem ∧
      (∀ p, ¬(directoryBase L qs.length ≤ p ∧ p < memoryEnd L m t qs.length) →
        y.mem p = (State.init (input m t qs a b) : State registers).data.mem p) := by
  have hi := input_fits qs a b ha hb haddr hmag
  obtain ⟨hL, hm, ht, hN, hleft, hright, hcodes⟩ := input_readback m t qs a b
  obtain ⟨u, hu, uL, ut, uT, uA, uB, uD, uV, uK, uQ, uN, uO, uread, uframe⟩ :=
    exec_prepare hmL (State.init (input m t qs a b)).data a b ha hb
      hL hm ht hN hleft hright haddr hmag
  have ucodes (i : Fin qs.length) :
      u.mem (queryBase L + i.val) = (PrunedQuery.queryIndex (qs.get i)).val := by
    rw [uframe _ (by wram_omega [i.isLt])]
    exact hcodes i
  obtain ⟨y, hy, ya, yQ, yN, yO, yvalues, yread, yframe⟩ :=
    exec_queryProgram qs u ⟨uL, ut, uT, uA, uB, uD, uV, uK⟩ uQ uN uO
      (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ))
      (fun τ => ha _) (fun τ => hb _) hη ucodes rfl
      (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) uread
      (haddr.of_le (query_address_le L m t qs.length hmL)) hmag
  have he : ExecWithin (w + 2) program (State.init (input m t qs a b)).data y
      (preparationTime L m t + queryTime m t qs) := hu.seq hy
  refine ⟨hi, y, he, he.bounded (Data.Bounded.init hi), ya, yQ, yN, yO,
    yvalues, yread, ?_⟩
  intro p hp
  rw [yframe p (by wram_omega), uframe p (by wram_omega)]

end Initialized

/-- One shared preparation, all sparse queries and one charged halt. -/
@[expose] def timeBound {L : ℕ} (m t : ℕ) (qs : List (OutStr L)) : ℕ :=
  preparationTime L m t + queryTime m t qs + 1

/-- The complete fixed native code has at most this many slots, including its final halt. -/
theorem program_size_le : program.size + 1 ≤ 4096 := by decide

/-- The original-input batch is independent of physical width. -/
theorem program_not_readsWidth : ¬program.ReadsWidth := by decide

/-- Original-input execution, ordered answer memory and charged halt at every admitted width.
The returned scalar is the exclusive answer-array end, while signed answers remain in memory. -/
theorem runs_wide {W L m t A B : ℕ} (hmL : m ≤ L) (qs : List (OutStr L))
    (hη : ∀ η ∈ qs, (innerSetO η).card = m)
    (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (hW : admissionWidth L m t qs.length A B ≤ W) :
    InputFits W (input m t qs a b) ∧
    ∃ y n, n + 1 ≤ timeBound m t qs ∧
      Runs W (program.program Reg.output) (State.init (input m t qs a b))
        ⟨program.size, y⟩ n ∧
      Executes W (program.program Reg.output) (State.init (input m t qs a b))
        (memoryEnd L m t qs.length) (n + 1) ∧
      y.Bounded W ∧ y.regs Reg.output = memoryEnd L m t qs.length ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m t qs.length + i.val) =
        Signed.encode (BoxQuery.queryValue m t (qs.get i)
          (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ)))) ∧
      BoxQuery.Readback m t (directoryBase L qs.length) (valueBase L m t qs.length)
        5 (5 + 10 ^ L) (fun τ => a (Encoding.leafIndex τ))
          (fun τ => b (Encoding.leafIndex τ)) y.mem ∧
      (∀ p, ¬(directoryBase L qs.length ≤ p ∧ p < memoryEnd L m t qs.length) →
        y.mem p = (State.init (input m t qs a b) : State registers).data.mem p) := by
  obtain ⟨_, haddr, hmag⟩ := admission_bounds hW
  have hwidth : W - 2 + 2 = W := by unfold admissionWidth at hW; omega
  obtain ⟨hi, y, ⟨n, hn, he⟩, hy, _, _, _, ho, hvalues, hr, hf⟩ :=
    exec_input hmL qs hη a b ha hb (by simpa only [hwidth] using haddr) hmag
  refine ⟨by simpa only [hwidth] using hi, y, n, ?_, ?_, ?_,
    by simpa only [hwidth] using hy, ho, hvalues, hr, hf⟩
  · unfold timeBound
    omega
  · simpa only [hwidth, Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := program.program Reg.output) (Program.Contains.self _).append_left
  · simpa only [hwidth, ho, State.init] using he.executes Reg.output

/-- Every actual wider prefix has bounded original-input words and zero memory above
the same support bound, independently of the larger physical width. -/
theorem prefix_bounded {W L m t A B : ℕ} (hmL : m ≤ L) (qs : List (OutStr L))
    (hη : ∀ η ∈ qs, (innerSetO η).card = m)
    (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (hW : admissionWidth L m t qs.length A B ≤ W) (s : State registers) (steps : ℕ)
    (hr : Runs W (program.program Reg.output) (State.init (input m t qs a b)) s steps) :
    (∀ i, s.data.regs i < wordBound L m t qs.length A B) ∧
      (∀ p, s.data.mem p < wordBound L m t qs.length A B) ∧
      ∀ p, wordBound L m t qs.length A B ≤ p → s.data.mem p = 0 := by
  obtain ⟨hi, _, _, _, _, halt, _⟩ := runs_wide hmL qs hη a b ha hb le_rfl
  exact hr.prefix_bounds_init (Code.not_readsWidth_program program_not_readsWidth Reg.output)
    hW hi halt (pow_admissionWidth_lt_wordBound L m t qs.length A B).le

/-- One actual initialized batch computes all original bilinear-product coordinates,
with no repeated table preparation. Canonical encoding and threshold hypotheses are explicit. -/
theorem runs_bilinear {W L m t A B : ℕ} (hmL : m ≤ L) (ht : t ≤ m)
    (qs : List (OutStr L)) (hη : ∀ η ∈ qs, (innerSetO η).card = m)
    (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (left right : Fin (10 ^ L) → ℤ)
    (hleft : ∀ τ, left (Encoding.leafIndex τ) = encodingL a τ)
    (hright : ∀ τ, right (Encoding.leafIndex τ) = encodingR b τ)
    (ha : ∀ i, (left i).natAbs ≤ A) (hb : ∀ i, (right i).natAbs ≤ B)
    (hW : admissionWidth L m t qs.length A B ≤ W) :
    InputFits W (input m t qs left right) ∧
    ∃ y n, n + 1 ≤ timeBound m t qs ∧
      Runs W (program.program Reg.output) (State.init (input m t qs left right))
        ⟨program.size, y⟩ n ∧
      Executes W (program.program Reg.output) (State.init (input m t qs left right))
        (memoryEnd L m t qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m t qs.length + i.val) =
        Signed.encode (bilinearProduct a b (qs.get i))) ∧
      (∀ p, ¬(directoryBase L qs.length ≤ p ∧ p < memoryEnd L m t qs.length) →
        y.mem p = (State.init (input m t qs left right) : State registers).data.mem p) := by
  have hl : (fun τ => left (Encoding.leafIndex τ)) = encodingL a := funext hleft
  have hr : (fun τ => right (Encoding.leafIndex τ)) = encodingR b := funext hright
  obtain ⟨hi, y, n, hn, hp, he, hy, _, hv, _, hf⟩ :=
    runs_wide hmL qs hη left right ha hb hW
  refine ⟨hi, y, n, hn, hp, he, hy, ?_, hf⟩
  intro i
  rw [hv i, hl, hr, BoxQuery.queryValue_encoding ht _ (hη _ (List.get_mem qs i))]

/-! ### Sparse work summed over a native query batch -/

/-- The native batch allowance scales with the number of wanted outputs, including duplicates,
and sparse alpha counts. There is no dense encoding-span scan per wanted query. -/
theorem queryTime_eq_alpha {L m t : ℕ} (qs : List (OutStr L))
    (hη : ∀ η ∈ qs, (innerSetO η).card = m) :
    queryTime m t qs = qs.length *
      (258 * (L + 1) * (∑ d ∈ Finset.range (t + 1), alpha m d) + 34) + 2 := by
  induction qs with
  | nil => simp [queryTime]
  | cons η qs ih =>
    have hhead := BoxQuery.queryTime_eq_alpha t η (hη η (by simp))
    have htail := ih (by intro η h; exact hη η (by simp [h]))
    simp only [queryTime, List.map_cons, List.sum_cons] at htail ⊢
    rw [hhead]
    simp only [List.length_cons]
    nlinarith

/-- Shared construction is charged once for the entire wanted batch. Its table term
retains the existing beta bound, separately from every sparse query charge. -/
theorem preparationTime_le (L m t : ℕ) (hm : m ≤ L) (ht : t ≤ m) :
    preparationTime L m t ≤ 4 * L + 21 + 64 * (L + 1) ^ 2 * 10 ^ L +
      328 * (m + 1) * (∑ d ∈ Finset.Icc t m, beta L m d) + 20 := by
  have h := BoxQuery.preparationTime_le L m t hm ht
  unfold preparationTime
  omega

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch
