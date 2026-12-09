/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

/-!
# Correctness and charged execution of a native sparse-query batch

The original wanted codes lie below the retained table's end, and answers lie above
the query stack. Each query preserves both the original codes and all earlier answers.
The bound sums actual sparse query allowances and charges six further instructions per
wanted code, plus two for final loop exit. Empty lists execute only that exit.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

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

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch
