/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.Internal
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hopcroft–Karp queue-based breadth-first layering on the word RAM

Implements the `O(m + r + |E|)` word-RAM breadth-first layering subroutine `Internal.bfsCode`
used by `CslibFrontier.Algorithms.WordRAM.HopcroftKarp`, matching the pure specification
`Cslib.Algorithms.Lean.MaxFlow.hkBfs` ([HopcroftKarp1973]; [CLRS2009], Problem 26-6).

## Main definitions

* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.bfsCode`: marks matched left vertices, seeds
  layer `0` into the FIFO queue, and expands alternating layers until a free right vertex is
  reached or the queue empties.

## Main results

* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.exec_bfsCode`: `O(m + r + |E|)` instruction
  bound and exact agreement with `hkBfs`.

## References

* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.HopcroftKarp.Internal

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.HopcroftKarp.Reg

private def QueueSlice (inst : SparseInstance) (bOff start : ℕ) (xs : List (Fin inst.m))
    (mem : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < xs.length) →
    mem (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + start + i) = (xs[i]'hi).val

private theorem QueueSlice.snoc {inst : SparseInstance} {bOff start : ℕ}
    {xs : List (Fin inst.m)} {mem mem' : ℕ → ℕ} (h : QueueSlice inst bOff start xs mem)
    (u : Fin inst.m)
    (hpre : ∀ i < xs.length,
      mem' (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + start + i) =
        mem (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + start + i))
    (hlast :
      mem' (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + start + xs.length) = u.val) :
    QueueSlice inst bOff start (xs ++ [u]) mem' := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt, hpre i hlt]
    exact h i hlt
  · obtain rfl : i = xs.length := by omega
    simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using hlast

/-- Addresses outside the BFS distance and queue buffers `[bDist, bQueue + m)` are preserved. -/
private abbrev BfsWorkFrame (inst : SparseInstance) (bOff : ℕ) (mem mem₀ : ℕ → ℕ) : Prop :=
  ∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + inst.m ≤ a ∧
      a < bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m) → mem a = mem₀ a

/-- Shared memory update for discovering an unvisited left vertex `u` at distance `d` and appending
it to `queue[start + xs.length]`. -/
private theorem distQueue_discover {inst : SparseInstance} {bOff start d : ℕ}
    {dist : Vector (Option ℕ) inst.m} {xs : List (Fin inst.m)} {mem : ℕ → ℕ}
    (hdM : DistMem inst bOff dist mem) (hqM : QueueSlice inst bOff start xs mem)
    (u : Fin inst.m) (hdu : vget dist u = none)
    (hbound : start + vecPotential (· = none) (fun _ => 1) dist + xs.length ≤ inst.m) :
    let mem' := Function.update
      (Function.update mem (bOff + inst.m + 1 + inst.numEdges + inst.r + inst.m + u.val) (d + 1))
      (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + (start + xs.length)) u.val
    DistMem inst bOff (vset dist u (some d)) mem' ∧
    QueueSlice inst bOff start (xs ++ [u]) mem' ∧
    start + vecPotential (· = none) (fun _ => 1) (vset dist u (some d)) +
      (xs ++ [u]).length ≤ inst.m ∧
    BfsWorkFrame inst bOff mem' mem := by
  have hpot := vecPotential_vset_add (c := fun _ => 1) (p := (· = none))
    (t := dist) (x := some d) hdu (by simp)
  have hlt_m : start + xs.length < inst.m := by omega
  have hu_lt := u.isLt
  refine ⟨hdM.vset u (some d) (by
        rw [Function.update_of_ne (by omega), Function.update_self]; rfl)
      fun w₀ hne => by
        have := w₀.isLt
        have := Fin.val_ne_of_ne hne
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
    hqM.snoc u
      (fun i hi => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
      (by simp only [Nat.add_assoc, Function.update_self]),
    by simp only [List.length_append, List.length_singleton]; omega,
    fun a ha => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩

private def markMLBody : Code .standard 34 := ram[
  addr ← bColMateReg + idx; val ← *addr;
  if val < rm then [ addr ← bMLReg + val; *addr ← one ] else [ tmp ← zero ];
  idx ← idx + one ]

private def markMLCode : Code .standard 34 :=
  .seq (clearAt bMLReg rm) (.seq (ram[ idx ← #0 ]) (.loop (.lt idx rr) markMLBody))

private theorem markMLBody_preserves : ∀ i : Fin 34, i.val < 28 → markMLBody.Preserves i := by
  decide +kernel

private theorem exec_markMLCode {w bOff : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} (x : Data 34)
    (hb : BaseRegs inst bOff x) (hmate : MateMem inst bOff mate x.mem)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ y, ExecWithin w markMLCode x y (4 * inst.m + 8 * inst.r + 7) ∧
      (∀ i : Fin 34, i.val < 28 → y.regs i = x.regs i) ∧
      (∀ u : Fin inst.m, y.mem (bOff + inst.m + 1 + inst.numEdges + inst.r + u.val) =
        if vget (hkMatchedLeft mate) u = true then 1 else 0) ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + inst.r + inst.m) → y.mem a = x.mem a) := by
  refine WP.exists_execWithin ?_
  unfold markMLCode
  wram_call (exec_clearAt bMLReg rm (by decide) (by decide) x
      hb.hzero hb.hone hb.hbML hb.hrm (hfit.of_le (by omega))) with y₁ ⟨hr₁, hzero₁, hkeep₁⟩
  have hb₁ : BaseRegs inst bOff y₁ := hb.of_eq fun i hi => hr₁ i (by omega)
  wram_exec
  let P (k : ℕ) (y : Data 34) : Prop :=
    (∀ u : Fin inst.m, y.mem (bOff + inst.m + 1 + inst.numEdges + inst.r + u.val) =
      if vget (((List.finRange inst.r).take k).foldl (hkMarkStep mate)
          (Vector.replicate inst.m false)) u = true then 1 else 0) ∧
    (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r ≤ a ∧
        a < bOff + inst.m + 1 + inst.numEdges + inst.r + inst.m) → y.mem a = x.mem a)
  refine WP.loop_count (N := inst.r) (T := 6) P (by decide) (by wram_simp [hb₁.hrr])
    (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · refine ⟨fun u => ?_, hkeep₁⟩
    wram_simp
    simpa only [List.take_zero, List.foldl_nil, vget_replicate, Bool.false_eq_true,
      ↓reduceIte] using hzero₁ u.val u.isLt
  · intro k hlt v m hidx ⟨hm, hf⟩
    rw [Data.havoc_mem] at hm hf
    let rv : Fin inst.r := ⟨k, hlt⟩
    have hcol : m (bOff + inst.m + 1 + inst.numEdges + k) = encodeOptFin (vget mate rv) :=
      (hf _ (by omega)).trans (hmate rv)
    have htk : (List.finRange inst.r).take (k + 1) = (List.finRange inst.r).take k ++ [rv] :=
      List.take_succ_finRange hlt
    wram_simp at hidx
    wram_exec -split [markMLBody, hb₁.hbColMate, hidx, hcol]
    cases hmv : vget mate rv with
    | none =>
      wram_exec [encodeOptFin, hb₁.hrm, hb₁.hzero, hb₁.hone]
      refine ⟨by wram_simp [hidx], fun u => ?_,
        by simpa only [Data.set_mem, Data.havoc_mem] using hf⟩
      simpa only [Data.set_mem, Data.havoc_mem, htk, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hkMarkStep, hmv] using hm u
    | some w₀ =>
      have hwlt := w₀.isLt
      wram_exec [encodeOptFin, hb₁.hrm, hwlt, hb₁.hbML, hb₁.hone]
      refine ⟨by wram_simp [hidx], fun u => ?_, fun a ha => by wram_simp [hf a ha]⟩
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hkMarkStep, hmv]
      rcases eq_or_ne u w₀ with rfl | hne
      · wram_simp
        simp
      · have := Fin.val_ne_of_ne hne
        wram_simp
        rw [vget_vset_ne _ _ hne.symm]
        exact hm u
  · intro v m _ ⟨hm, hf⟩
    refine ⟨by wram_simp; omega, fun i hi => ?_, fun u => ?_, hf⟩
    · rw [Data.havoc_regs_of_preserves (markMLBody_preserves i hi)]
      wram_simp [hr₁ i (by omega)]
    · have hu := hm u
      rwa [List.take_of_length_le List.length_finRange.le] at hu

private def seedBfsBody : Code .standard 34 := ram[
  addr ← bMLReg + idx; val ← *addr;
  if val = zero then [
    addr ← bDistReg + idx; *addr ← one;
    addr ← bQueueReg + qTail; *addr ← idx;
    qTail ← qTail + one
  ] else [ tmp ← zero ];
  idx ← idx + one ]

private def seedBfsCode : Code .standard 34 :=
  .seq (clearAt bDistReg rm)
    (.seq (ram[ qHead ← #0; qTail ← #0; rk ← #0; rfound ← #0; idx ← #0 ])
      (.seq (.loop (.lt idx rm) seedBfsBody)
        (ram[ if qHead < qTail then [ active ← one ] else [ active ← zero ] ])))

private theorem seedBfsBody_preserves : ∀ i : Fin 34, i.val < 20 → seedBfsBody.Preserves i := by
  decide +kernel

private theorem exec_seedBfsCode {w bOff : ℕ} {inst : SparseInstance}
    {ml : Vector Bool inst.m} (x : Data 34) (hb : BaseRegs inst bOff x)
    (hml : ∀ u : Fin inst.m, x.mem (bOff + inst.m + 1 + inst.numEdges + inst.r + u.val) =
      if vget ml u = true then 1 else 0)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    let p := (List.finRange inst.m).foldl (hkBfsInitStep ml) (Vector.replicate inst.m none, [])
    ∃ y, ExecWithin w seedBfsCode x y (15 * inst.m + 14) ∧
      (∀ i : Fin 34, i.val < 20 → y.regs i = x.regs i) ∧
      DistMem inst bOff p.1 y.mem ∧
      QueueSlice inst bOff 0 p.2 y.mem ∧
      y.regs qHead = 0 ∧
      y.regs qTail = p.2.length ∧
      y.regs rk = 0 ∧
      y.regs rfound = 0 ∧
      y.regs active = (if p.2 = [] then 0 else 1) ∧
      p.2.length + vecPotential (· = none) (fun _ => 1) p.1 ≤ inst.m ∧
      BfsWorkFrame inst bOff y.mem x.mem := by
  intro p
  refine WP.exists_execWithin ?_
  unfold seedBfsCode
  wram_call (exec_clearAt bDistReg rm (by decide) (by decide) x
      hb.hzero hb.hone hb.hbDist hb.hrm (hfit.of_le (by omega))) with y₁ ⟨hr₁, hzero₁, hkeep₁⟩
  have hb₁ : BaseRegs inst bOff y₁ := hb.of_eq fun i hi => hr₁ i (by omega)
  wram_exec
  let pk (k : ℕ) :=
    ((List.finRange inst.m).take k).foldl (hkBfsInitStep ml) (Vector.replicate inst.m none, [])
  let P (k : ℕ) (y : Data 34) : Prop :=
    DistMem inst bOff (pk k).1 y.mem ∧
    QueueSlice inst bOff 0 (pk k).2 y.mem ∧
    y.regs qTail = (pk k).2.length ∧
    (pk k).2.length + vecPotential (· = none) (fun _ => 1) (pk k).1 ≤ inst.m ∧
    (∀ u : Fin inst.m, k ≤ u.val → vget (pk k).1 u = none) ∧
    BfsWorkFrame inst bOff y.mem x.mem
  refine WP.loop_count (N := inst.m) (T := 9) P (by decide) (by wram_simp [hb₁.hrm])
    (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · refine ⟨fun u => ?_,
      fun _ hi => by wram_simp; simp [pk] at hi, by wram_simp; simp [pk], ?_,
      fun _ _ => by wram_simp; simp [pk, vget_replicate], fun a ha => hkeep₁ a (by omega)⟩
    · wram_simp
      simpa only [pk, List.take_zero, List.foldl_nil, vget_replicate, encodeDist] using
        hzero₁ u.val u.isLt
    · wram_simp
      have hle := vecPotential_le_sum (p := fun o : Option ℕ => o = none) (fun _ : Fin inst.m => 1)
        (Vector.replicate inst.m (none : Option ℕ))
      simpa [pk] using hle
  · intro k hlt v m hidx ⟨hdM, hqM, hqt, hbound, hunvis, hf⟩
    rw [Data.havoc_mem] at hdM hqM hf
    let u : Fin inst.m := ⟨k, hlt⟩
    have hml_u : m (bOff + inst.m + 1 + inst.numEdges + inst.r + k) =
        if vget ml u = true then 1 else 0 := (hf _ (by omega)).trans (hml u)
    have htk : pk (k + 1) = hkBfsInitStep ml (pk k) u := by
      simp only [pk, List.take_succ_finRange hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rfl
    wram_simp at hidx hqt
    wram_exec -split [seedBfsBody, hb₁.hbML, hidx, hml_u]
    by_cases hmu : vget ml u = true
    · have hpk1 : pk (k + 1) = pk k := by rw [htk, hkBfsInitStep, ite_eq_left hmu]
      wram_exec [hmu, hb₁.hzero, hb₁.hone]
      exact ⟨by wram_simp [hidx],
        by simpa only [hpk1, Data.set_mem, Data.havoc_mem] using hdM,
        by simpa only [hpk1, Data.set_mem, Data.havoc_mem] using hqM,
        by wram_simp [hqt, hpk1], by rw [hpk1]; exact hbound,
        fun w₀ hw => by rw [hpk1]; exact hunvis w₀ (by omega),
        by simpa only [Data.set_mem, Data.havoc_mem] using hf⟩
    · have hdu : vget (pk k).1 u = none := hunvis u le_rfl
      have hpot := vecPotential_vset_add (c := fun _ => 1) (p := (· = none))
        (t := (pk k).1) (x := some 0) hdu (by simp)
      have hlen_lt : (pk k).2.length < inst.m := by omega
      have hpk0 : pk (k + 1) = (vset (pk k).1 u (some 0), (pk k).2 ++ [u]) := by
        rw [htk, hkBfsInitStep, ite_eq_right hmu]
      wram_exec [hmu, hb₁.hzero, hb₁.hbDist, hb₁.hbQueue, hb₁.hone, hidx, hqt]
      obtain ⟨hdM', hqM', hbound', hout⟩ :=
        distQueue_discover (start := 0) (d := 0) hdM hqM u hdu (by omega)
      refine ⟨by wram_simp [hidx], ?_, ?_, by wram_simp [hpk0, hqt]; simp,
        by simpa only [hpk0, Nat.zero_add, Nat.add_comm] using hbound',
        fun w₀ hw => ?_, fun a ha => ?_⟩
      · simpa only [hpk0, Data.set_mem, Data.write_mem, Data.havoc_mem, Nat.zero_add] using hdM'
      · simpa only [hpk0, Data.set_mem, Data.write_mem, Data.havoc_mem, Nat.zero_add] using hqM'
      · rw [hpk0, vget_vset_ne _ _ (fun h => by subst h; simp [u] at hw)]
        exact hunvis w₀ (by omega)
      · exact Eq.trans (by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem,
          Nat.zero_add] using hout a ha) (hf a ha)
  · intro v m _ ⟨hdM, hqM, hqt, hbound, _, hf⟩
    have hfull : pk inst.m = p := by
      dsimp only [pk, p]
      rw [List.take_of_length_le (by simp)]
    rw [hfull] at hdM hqM hqt hbound
    wram_simp at hqt
    have hregs (i : Fin 34) (hi : i.val < 20) :
        (Data.havoc seedBfsBody
          (((((y₁.set qHead 0).set qTail 0).set rk 0).set rfound 0).set idx 0) v m).regs i =
          x.regs i := by
      rw [Data.havoc_regs_of_preserves (seedBfsBody_preserves i hi)]
      wram_simp [hr₁ i (by omega)]
    by_cases hne : 0 < p.2.length
    · wram_exec [hb₁.hone, hb₁.hzero, hqt, hne]
      exact ⟨fun i hi => by wram_simp [hregs i hi], hdM, hqM, by wram_simp, by wram_simp [hqt],
        by wram_simp, by wram_simp, by wram_simp [List.ne_nil_of_length_pos hne], hbound, hf⟩
    · wram_exec [hb₁.hone, hb₁.hzero, hqt, hne]
      exact ⟨fun i hi => by wram_simp [hregs i hi], hdM, hqM, by wram_simp, by wram_simp [hqt],
        by wram_simp, by wram_simp,
        by wram_simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hne)], hbound, hf⟩

private def bfsEdgeBody : Code .standard 34 := ram[
  addr ← bEdgesReg + idx; val ← *addr;
  addr ← bColMateReg + val; val2 ← *addr;
  if val2 = rm then [ rfound ← one ] else [
    addr ← bDistReg + val2; tmp ← *addr;
    if tmp = zero then [
      tmp ← rk + two;
      addr ← bDistReg + val2; *addr ← tmp;
      addr ← bQueueReg + qTail; *addr ← val2;
      qTail ← qTail + one
    ] else [ tmp ← zero ]
  ];
  idx ← idx + one ]

private def bfsVertexBody : Code .standard 34 :=
  .seq (ram[
    addr ← bQueueReg + qHead; val ← *addr;
    qHead ← qHead + one;
    addr ← bOffReg + val; idx ← *addr;
    addr ← addr + one; limit ← *addr ])
  (.loop (.lt idx limit) bfsEdgeBody)

private def bfsLayerBody : Code .standard 34 :=
  .seq (ram[ layerEnd ← qTail ])
    (.seq (.loop (.lt qHead layerEnd) bfsVertexBody)
      (ram[
        if rfound = one then [ active ← zero ] else [
          if qHead = qTail then [ active ← zero ] else [ rk ← rk + one ]
        ] ]))

/-- Queue-based breadth-first layering (`O(m + r + |E|)` instructions per round). -/
def bfsCode : Code .standard 34 :=
  .seq markMLCode (.seq seedBfsCode (.loop (.eq active one) bfsLayerBody))

private def bfsVertWeight (inst : SparseInstance) (u : Fin inst.m) : ℕ :=
  18 * (inst.adj u).length + 11

private theorem sum_bfsVertWeight (inst : SparseInstance) :
    ∑ u, bfsVertWeight inst u = 18 * inst.numEdges + 11 * inst.m := by
  simp [bfsVertWeight, SparseInstance.numEdges, bipAdjSteps, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Nat.mul_comm]

/-- Bundled state invariant shared across BFS edge, frontier, and layer loops. -/
private structure BfsInv (inst : SparseInstance) (bOff : ℕ)
    (mate : Vector (Option (Fin inst.m)) inst.r) (j qh le : ℕ)
    (queued : List (Fin inst.m)) (s : HKBfsState inst.m) (x : Data 34) : Prop where
  hb : BaseRegs inst bOff x
  hcsr : CSRMem inst bOff x.mem
  hmate : MateMem inst bOff mate x.mem
  hdM : DistMem inst bOff s.dist x.mem
  hq_pre : QueueSlice inst bOff qh queued x.mem
  hq_next : QueueSlice inst bOff le s.next x.mem
  hle_eq : qh + queued.length = le
  hrk : x.regs rk = j
  hrf : x.regs rfound = if s.found then 1 else 0
  hqh : x.regs qHead = qh
  hqt : x.regs qTail = le + s.next.length
  hqt_bound : le + vecPotential (· = none) (fun _ => 1) s.dist + s.next.length ≤ inst.m

private theorem BfsInv.of_no_alloc {inst : SparseInstance} {bOff : ℕ}
    {mate : Vector (Option (Fin inst.m)) inst.r} {j qh le : ℕ}
    {queued : List (Fin inst.m)} {s s' : HKBfsState inst.m} {y z : Data 34}
    (h : BfsInv inst bOff mate j qh le queued s y)
    (hdist : s'.dist = s.dist) (hnext : s'.next = s.next) (hmem : z.mem = y.mem)
    (hregs : ∀ i : Fin 34, i.val < 24 → i ≠ rfound → z.regs i = y.regs i)
    (hrf : z.regs rfound = if s'.found then 1 else 0) :
    BfsInv inst bOff mate j qh le queued s' z where
  hb := h.hb.of_eq fun i hi => hregs i (by omega) (by rintro rfl; simp at hi)
  hcsr := hmem ▸ h.hcsr
  hmate := hmem ▸ h.hmate
  hdM := hdist ▸ hmem ▸ h.hdM
  hq_pre := hmem ▸ h.hq_pre
  hq_next := hnext ▸ hmem ▸ h.hq_next
  hle_eq := h.hle_eq
  hrk := (hregs rk (by decide) (by decide)).trans h.hrk
  hrf := hrf
  hqh := (hregs qHead (by decide) (by decide)).trans h.hqh
  hqt := hnext ▸ (hregs qTail (by decide) (by decide)).trans h.hqt
  hqt_bound := hdist ▸ hnext ▸ h.hqt_bound

private theorem BfsInv.of_discover {inst : SparseInstance} {bOff : ℕ}
    {mate : Vector (Option (Fin inst.m)) inst.r} {j qh le : ℕ}
    {queued : List (Fin inst.m)} {s : HKBfsState inst.m} {y z : Data 34}
    (h : BfsInv inst bOff mate j qh le queued s y)
    (w₀ : Fin inst.m) (hdw : vget s.dist w₀ = none)
    (hregs : ∀ i : Fin 34, i.val < 24 → i ≠ qTail → z.regs i = y.regs i)
    (hqt : z.regs qTail = le + s.next.length + 1)
    (hmem : z.mem = Function.update
      (Function.update y.mem (bOff + inst.m + 1 + inst.numEdges + inst.r + inst.m + w₀.val)
        (j + 2))
      (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + (le + s.next.length)) w₀.val) :
    BfsInv inst bOff mate j qh le queued
        ⟨vset s.dist w₀ (some (j + 1)), s.next ++ [w₀], s.found⟩ z ∧
      BfsWorkFrame inst bOff z.mem y.mem := by
  obtain ⟨hdM', hq_next', hbound', hout⟩ :=
    distQueue_discover (d := j + 1) h.hdM h.hq_next w₀ hdw h.hqt_bound
  rw [← hmem] at hdM' hq_next' hout
  have hqt_lt_m : le + s.next.length < inst.m := by
    have := h.hqt_bound
    have := vecPotential_vset_add (c := fun _ => 1) (p := (· = none)) (x := some (j + 1)) hdw
      (by simp)
    omega
  have hw_lt := w₀.isLt
  have hle_eq := h.hle_eq
  refine ⟨{ hb := h.hb.of_eq fun i hi => hregs i (by omega) (by rintro rfl; simp at hi)
            hcsr := h.hcsr.of_outside fun a ha => hout a (by omega)
            hmate := h.hmate.of_outside fun a ha => hout a (by omega)
            hdM := hdM', hq_next := hq_next', hle_eq := h.hle_eq, hqt_bound := hbound'
            hq_pre := fun i hi => by
              rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact h.hq_pre i hi
            hrk := (hregs rk (by decide) (by decide)).trans h.hrk
            hrf := (hregs rfound (by decide) (by decide)).trans h.hrf
            hqh := (hregs qHead (by decide) (by decide)).trans h.hqh
            hqt := by simp only [List.length_append, List.length_singleton]; omega }, hout⟩

private theorem exec_bfsEdgeLoop {w bOff : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {j qh le : ℕ}
    (u : Fin inst.m) {s : HKBfsState inst.m} {queued : List (Fin inst.m)} {x : Data 34}
    (hinv : BfsInv inst bOff mate j qh le queued s x)
    (hidx : x.regs idx = inst.offset u.val)
    (hlim : x.regs limit = inst.offset (u.val + 1))
    (hj_le : j ≤ inst.m + 1)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    let sF := (inst.adj u).foldl (hkBfsStep inst.graph mate j u) s
    ∃ y, ExecWithin w (.loop (.lt idx limit) bfsEdgeBody) x y (18 * (inst.adj u).length + 2) ∧
      BfsInv inst bOff mate j qh le queued sF y ∧
      BfsWorkFrame inst bOff y.mem x.mem := by
  intro sF
  have hoff_succ : inst.offset (u.val + 1) = inst.offset u.val + (inst.adj u).length :=
    inst.offset_succ u.isLt
  refine WP.exists_execWithin ?_
  wram_fold (fun rest y => ∃ i s', i + rest.length = (inst.adj u).length ∧
      rest = (inst.adj u).drop i ∧ rest.foldl (hkBfsStep inst.graph mate j u) s' = sF ∧
      y.regs idx = inst.offset u.val + i ∧ BfsInv inst bOff mate j qh le queued s' y ∧
      BfsWorkFrame inst bOff y.mem x.mem)
    over (inst.adj u) cost (fun _ => 16)
  case init => exact ⟨0, s, by simp, by simp, rfl, by simpa using hidx, hinv, fun _ _ => rfl⟩
  case exit =>
    rintro v m ⟨i, _, hi, -, -, hidx_y, -, -⟩
    rw [hlim, hoff_succ]
    omega
  case step =>
    rintro rv rs v m ⟨i, s', hi, hdrop, hfold, hidx_y, hy, hwf⟩
    have hi_lt : i < (inst.adj u).length := by omega
    have hdrop' := List.drop_eq_getElem_cons hi_lt
    rw [hdrop'] at hdrop
    obtain ⟨hget, hdrop_rs⟩ := List.cons.inj hdrop
    have hGu : inst.graph (u, rv) = true := decide_eq_true (hget ▸ List.getElem_mem hi_lt)
    have hv_lt := rv.isLt
    have hlt_E := inst.offset_add_lt_numEdges u hi_lt
    have hoff_u1_le := inst.offset_le_numEdges (u.val + 1)
    have hle_eq := hy.hle_eq
    have hedge_y : m (bOff + inst.m + 1 + (inst.offset u.val + i)) = rv.val := by
      rw [← Data.havoc_mem bfsEdgeBody x v m, hget]
      exact hy.hcsr.hedge u hi_lt
    have hmate_v :
        m (bOff + inst.m + 1 + inst.numEdges + rv.val) = encodeOptFin (vget mate rv) := by
      rw [← Data.havoc_mem bfsEdgeBody x v m]
      exact hy.hmate rv
    refine ⟨by rw [hlim, hoff_succ]; omega, ?_⟩
    wram_exec -split [bfsEdgeBody, hinv.hb.hbEdges, hinv.hb.hbColMate, hidx_y, hedge_y, hmate_v]
    cases hmv : vget mate rv with
    | none =>
      wram_exec [encodeOptFin, hinv.hb.hrm, hinv.hb.hone]
      exact ⟨i + 1, hkBfsStep inst.graph mate j u s' rv, by omega, hdrop_rs, hfold,
        by wram_simp [hidx_y]; omega,
        hy.of_no_alloc (by simp [hkBfsStep, hGu, hmv]) (by simp [hkBfsStep, hGu, hmv]) rfl
          (fun k hk hne => by wram_simp)
          (by wram_simp [hinv.hb.hone]; simp [hkBfsStep, hGu, hmv]),
        by simpa only [Data.set_mem, Data.havoc_mem] using hwf⟩
    | some w₀ =>
      have hw_lt := w₀.isLt
      have hdist_w : m (bOff + inst.m + 1 + inst.numEdges + inst.r + inst.m + w₀.val) =
          encodeDist (vget s'.dist w₀) := by
        rw [← Data.havoc_mem bfsEdgeBody x v m]
        exact hy.hdM w₀
      wram_exec -split [encodeOptFin, hinv.hb.hrm, ne_of_lt hw_lt, hinv.hb.hbDist, hdist_w]
      cases hdw : vget s'.dist w₀ with
      | none =>
        have hpot := vecPotential_vset_add (c := fun _ => 1) (p := (· = none))
          (t := s'.dist) (x := some (j + 1)) hdw (by simp)
        have hqt_lt_m : le + s'.next.length < inst.m := by have := hy.hqt_bound; omega
        have hqt_v := hy.hqt
        wram_simp at hqt_v
        wram_exec [encodeOptFin, encodeDist, hinv.hb.hzero, hinv.hb.hbDist, hinv.hb.hbQueue,
          hinv.hb.hone, hinv.hb.htwo, hinv.hrk, hqt_v]
        refine ⟨i + 1, hkBfsStep inst.graph mate j u s' rv, by omega, hdrop_rs, hfold,
          by wram_simp [hidx_y]; omega, ?_⟩
        simp only [hkBfsStep, hGu, hmv, hdw, ↓reduceIte]
        exact (hy.of_discover w₀ hdw (fun k hk hne => by wram_simp) (by wram_simp [hqt_v])
          (by simp only [Data.set_mem, Data.write_mem])).imp_right
          fun hwf' a ha => (hwf' a ha).trans
            (by simpa only [Data.havoc_mem] using hwf a ha)
      | some d₀ =>
        wram_exec [encodeDist, hinv.hb.hzero, hinv.hb.hone]
        exact ⟨i + 1, hkBfsStep inst.graph mate j u s' rv, by omega, hdrop_rs, hfold,
          by wram_simp [hidx_y]; omega,
          hy.of_no_alloc (by simp [hkBfsStep, hGu, hmv, hdw])
            (by simp [hkBfsStep, hGu, hmv, hdw]) rfl
            (fun k hk hne => by wram_simp)
            (by wram_simp [hy.hrf]; simp [hkBfsStep, hGu, hmv, hdw]),
          by simpa only [Data.set_mem, Data.havoc_mem] using hwf⟩
  case post =>
    rintro v m ⟨_, s', _, _, rfl, _, hy, hwf⟩
    exact ⟨by simp; omega, hy, hwf⟩

private theorem exec_bfsFrontierLoop {w bOff : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {j qh le : ℕ}
    (frontier : List (Fin inst.m)) {s : HKBfsState inst.m} {x : Data 34}
    (hinv : BfsInv inst bOff mate j qh le frontier s x)
    (hle : x.regs layerEnd = le) (hj_le : j ≤ inst.m + 1)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    let sF := hkBfsLayer inst.graph inst.adj mate j frontier s
    ∃ y, ExecWithin w (.loop (.lt qHead layerEnd) bfsVertexBody) x y
        ((frontier.map (bfsVertWeight inst)).sum + 2) ∧
      BfsInv inst bOff mate j le le [] sF y ∧
      BfsWorkFrame inst bOff y.mem x.mem := by
  intro sF
  refine WP.exists_execWithin ?_
  wram_fold (fun rest y => ∃ qh' s', BfsInv inst bOff mate j qh' le rest s' y ∧
      hkBfsLayer inst.graph inst.adj mate j rest s' = sF ∧ BfsWorkFrame inst bOff y.mem x.mem)
    over frontier cost (fun u => 18 * (inst.adj u).length + 9)
  case init => exact ⟨qh, s, hinv, rfl, fun _ _ => rfl⟩
  case exit =>
    rintro v m ⟨qh', _, hy, -, -⟩
    have h1 := hy.hqh
    have h3 := hy.hle_eq
    wram_simp at h1
    simp only [List.length_nil] at h3
    rw [hle]
    omega
  case step =>
    rintro u us v m ⟨qh', s', hy, hfold, hwf⟩
    have hle_cons : qh' + (us.length + 1) = le := by simpa only [List.length_cons] using hy.hle_eq
    have hqh_v := hy.hqh
    wram_simp at hqh_v
    refine ⟨by rw [hle]; omega, ?_⟩
    have hu_lt := u.isLt
    have hq_u : m (bOff + inst.m + 1 + inst.numEdges + inst.r + 2 * inst.m + qh') = u.val := by
      rw [← Data.havoc_mem bfsVertexBody x v m]
      simpa using hy.hq_pre 0 (Nat.zero_lt_succ _)
    have hoff_u : m (bOff + u.val) = inst.offset u.val := by
      rw [← Data.havoc_mem bfsVertexBody x v m]
      exact hy.hcsr.hoff hu_lt.le
    have hoff_u1 : m (bOff + u.val + 1) = inst.offset (u.val + 1) := by
      rw [← Data.havoc_mem bfsVertexBody x v m]
      simpa [Nat.add_assoc] using hy.hcsr.hoff hu_lt
    have hq_us : QueueSlice inst bOff (qh' + 1) us (Data.havoc bfsVertexBody x v m).mem :=
      fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hy.hq_pre (i + 1) (Nat.succ_lt_succ hi)
    have hqt_lt := hy.hqt_bound
    have hoff_le := inst.offset_le_numEdges u.val
    have hoff1_le := inst.offset_le_numEdges (u.val + 1)
    wram_exec [bfsVertexBody, hinv.hb.hbQueue, hinv.hb.hbOff, hinv.hb.hone, hqh_v, hq_u, hoff_u,
      hoff_u1]
    wram_call (exec_bfsEdgeLoop u (s := s') (queued := us) ..) framed
      with v₂ m₂ ⟨hinv₂, hwf₂⟩
    · exact ⟨by omega, qh' + 1, _, hinv₂, by simpa only [hkBfsLayer, List.foldl_cons] using hfold,
        fun a ha => (hwf₂ a ha).trans (hwf a ha)⟩
    · struct_frame hy
      · exact hq_us _
      · omega
  case post =>
    rintro v m ⟨qh', s', hy, hfold, hwf⟩
    obtain rfl : qh' = le := by have := hy.hle_eq; simp only [List.length_nil] at this; omega
    obtain rfl : s' = sF := hfold
    refine ⟨?_, hy, hwf⟩
    unfold bfsVertWeight
    simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    omega

private theorem exec_bfsLayersLoop {w bOff : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r}
    (fuel j qh : ℕ) (dist : Vector (Option ℕ) inst.m) (frontier : List (Fin inst.m))
    {x : Data 34}
    (hinv : BfsInv inst bOff mate j qh (qh + frontier.length) frontier ⟨dist, [], false⟩ x)
    (hact : x.regs active = if frontier = [] then 0 else 1)
    (hfuel : inst.m + 1 ≤ fuel + qh) (hj_le : j + fuel ≤ inst.m + 1)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    let res := hkBfsLoop inst.graph inst.adj mate fuel j dist frontier
    ∃ y, ExecWithin w (.loop (.eq active one) bfsLayerBody) x y
        (10 * fuel + (frontier.map (bfsVertWeight inst)).sum +
          vecPotential (· = none) (bfsVertWeight inst) dist + 2) ∧
      DistMem inst bOff res.dist y.mem ∧
      y.regs rk = res.k ∧
      y.regs rfound = (if res.found then 1 else 0) ∧
      BfsWorkFrame inst bOff y.mem x.mem := by
  induction fuel generalizing j qh dist frontier x with
  | zero =>
    have hbd := hinv.hqt_bound
    obtain rfl : frontier = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hc : ¬(Cond.eq active one).Holds x := by
      simpa [Cond.holds_eq, hact] using ne_of_ne_of_eq Nat.zero_ne_one hinv.hb.hone.symm
    exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hinv.hdM, hinv.hrk, hinv.hrf,
      fun _ _ => rfl⟩
  | succ fuel ih =>
    by_cases hnil : frontier = []
    · subst hnil
      have hc : ¬(Cond.eq active one).Holds x := by
        simpa [Cond.holds_eq, hact] using ne_of_ne_of_eq Nat.zero_ne_one hinv.hb.hone.symm
      exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hinv.hdM, hinv.hrk, hinv.hrf,
        fun _ _ => rfl⟩
    · refine WP.exists_execWithin ?_
      refine WP.loop_iter (by simpa [Cond.holds_eq, hact, hnil] using hinv.hb.hone.symm) ?_
      let le := qh + frontier.length
      have hpos_f : 0 < frontier.length := List.length_pos_iff.mpr hnil
      have hqt_x : x.regs qTail = le := by simpa [le] using hinv.hqt
      wram_exec [bfsLayerBody, hqt_x]
      have hinv₁ := hinv.of_no_alloc (z := x.set layerEnd le) rfl rfl rfl
        (fun i hi _ => by wram_simp) (by wram_simp [hinv.hrf])
      wram_call (exec_bfsFrontierLoop frontier hinv₁ (Data.set_regs_self _ _ _) (by omega) hfit)
        framed with v₂ m₂ ⟨hinv₂, hwf₂⟩
      set s := hkBfsLayer inst.graph inst.adj mate j frontier ⟨dist, [], false⟩ with hs_def
      have hpot := layerFold_potential inst.graph inst.adj mate (bfsVertWeight inst) j frontier
        ⟨dist, [], false⟩
      simp only [List.map_nil, List.sum_nil, Nat.add_zero, ← hs_def] at hpot
      have hrf₂ := hinv₂.hrf
      wram_simp at hrf₂
      by_cases hsf : s.found = true
      · have hrf_one : v₂ rfound = 1 := by simpa [hsf] using hrf₂
        wram_exec [hrf_one, hinv.hb.hone, hinv.hb.hzero]
        refine WP.loop_exit (by wram_simp [Cond.holds_eq, hinv.hb.hone]) ?_
        have hres : hkBfsLoop inst.graph inst.adj mate (fuel + 1) j dist frontier =
            ⟨s.dist, j, s.found⟩ := by simp [hkBfsLoop, ← hs_def, hsf]
        exact ⟨by omega, by simpa [hres] using hinv₂.hdM, by wram_simp [hres, hinv.hrk],
          by wram_simp [hres, hinv₂.hrf],
          by simpa only [Data.set_mem, Data.havoc_mem] using hwf₂⟩
      · have hrf_zero : v₂ rfound = 0 := by simpa [hsf] using hrf₂
        have hqh₂ := hinv₂.hqh
        have hqt₂ := hinv₂.hqt
        wram_simp at hqh₂ hqt₂
        by_cases hs_nil : s.next = []
        · have hqt_le : v₂ qTail = le := by simpa [hs_nil] using hqt₂
          wram_exec [hrf_zero, hinv.hb.hone, hinv.hb.hzero, hqh₂, hqt_le]
          refine WP.loop_exit (by wram_simp [Cond.holds_eq, hinv.hb.hone]) ?_
          have hres : hkBfsLoop inst.graph inst.adj mate (fuel + 1) j dist frontier =
              ⟨s.dist, j, s.found⟩ := by simp [hkBfsLoop, ← hs_def, hsf, hs_nil]
          exact ⟨by omega, by simpa [hres] using hinv₂.hdM, by wram_simp [hres, hinv.hrk],
            by wram_simp [hres, hinv₂.hrf],
            by simpa only [Data.set_mem, Data.havoc_mem] using hwf₂⟩
        · have hne : le ≠ le + s.next.length := fun h =>
            hs_nil (List.eq_nil_of_length_eq_zero (by omega))
          have hbd₂ := hinv₂.hqt_bound
          wram_exec [hrf_zero, hinv.hb.hone, hinv.hrk, hqh₂, hqt₂, hne]
          wram_call (ih (j + 1) le s.dist s.next
              { hb := hinv₂.hb.of_eq fun i hi => by wram_simp
                hcsr := hinv₂.hcsr, hmate := hinv₂.hmate, hdM := hinv₂.hdM
                hq_pre := hinv₂.hq_next, hq_next := (fun _ hi => nomatch hi), hle_eq := rfl
                hrk := by wram_simp
                hrf := by wram_simp [hrf_zero, Bool.false_eq_true]
                hqh := by wram_simp [hqh₂, le]
                hqt := by wram_simp [hqt₂, le, List.length_nil]
                hqt_bound := by
                  simp only [List.length_nil]
                  omega }
              (by wram_simp [hact, hnil, hs_nil]) (by omega) (by omega))
            with y ⟨hdM₄, hrk₄, hrf₄, hwf₄⟩
          have hloop : hkBfsLoop inst.graph inst.adj mate (fuel + 1) j dist frontier =
              hkBfsLoop inst.graph inst.adj mate fuel (j + 1) s.dist s.next := by
            simp [hkBfsLoop, ← hs_def, hsf, hs_nil]
          rw [hloop]
          exact ⟨by omega, hdM₄, hrk₄, hrf₄, fun a ha =>
            (hwf₄ a ha).trans (by simpa only [Data.set_mem, Data.havoc_mem] using hwf₂ a ha)⟩

private theorem bfsLayerBody_preserves : ∀ i : Fin 34, i.val < 20 → bfsLayerBody.Preserves i := by
  decide +kernel

/-- `O(m + r + |E|)` execution of `bfsCode`, agreeing with `hkBfs`. -/
theorem exec_bfsCode {w bOff : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r}
    (x : Data 34) (hb : BaseRegs inst bOff x) (hcsr : CSRMem inst bOff x.mem)
    (hmate : MateMem inst bOff mate x.mem)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    let b := hkBfs inst.graph inst.adj mate
    ∃ y, ExecWithin w bfsCode x y (51 * inst.m + 8 * inst.r + 36 * inst.numEdges + 33) ∧
      (∀ i : Fin 34, i.val < 20 → y.regs i = x.regs i) ∧
      DistMem inst bOff b.dist y.mem ∧
      y.regs rk = b.k ∧
      y.regs rfound = (if b.found then 1 else 0) ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m) → y.mem a = x.mem a) := by
  intro b
  obtain ⟨y₁, he₁, hr₁, hml₁, hf₁⟩ := exec_markMLCode x hb hmate hfit
  have hb₁ : BaseRegs inst bOff y₁ := hb.of_eq fun i hi => hr₁ i (by omega)
  obtain ⟨y₂, he₂, hr₂, hdM₂, hqM₂, hqh₂, hqt₂, hrk₂, hrf₂, hact₂, hbound₂, hf₂⟩ :=
    exec_seedBfsCode y₁ hb₁ hml₁ hfit
  set p := (List.finRange inst.m).foldl (hkBfsInitStep (hkMatchedLeft mate))
    (Vector.replicate inst.m none, []) with hp_def
  have hinv : BfsInv inst bOff mate 0 0 (0 + p.2.length) p.2 ⟨p.1, [], false⟩ y₂ :=
    { hb := hb₁.of_eq fun i hi => hr₂ i (by omega)
      hcsr := hcsr.of_outside fun a ha => (hf₂ a (by omega)).trans (hf₁ a (by omega))
      hmate := hmate.of_outside fun a ha => (hf₂ a (by omega)).trans (hf₁ a (by omega))
      hdM := hdM₂, hq_pre := hqM₂, hq_next := (fun _ hi => nomatch hi), hle_eq := rfl
      hrk := hrk₂, hrf := hrf₂, hqh := hqh₂, hqt := by simpa using hqt₂
      hqt_bound := by simpa using hbound₂ }
  obtain ⟨y₃, he₃, hdM₃, hrk₃, hrf₃, hf₃⟩ :=
    exec_bfsLayersLoop (inst.m + 1) 0 0 p.1 p.2 hinv hact₂ (by omega) (by omega) hfit
  have hinit_pot := bfsInit_potential (hkMatchedLeft mate) (bfsVertWeight inst)
    (List.finRange inst.m) (Vector.replicate inst.m (none : Option ℕ), [])
  simp only [← hp_def, List.map_nil, List.sum_nil, Nat.add_zero] at hinit_pot
  have hrep_le := (vecPotential_le_sum (p := fun x : Option ℕ => x = none) (bfsVertWeight inst)
    (Vector.replicate inst.m (none : Option ℕ))).trans_eq (sum_bfsVertWeight inst)
  have hfin_sum : ((List.finRange inst.m).map (bfsVertWeight inst)).sum = _ :=
    (Fin.sum_univ_def _).symm.trans (sum_bfsVertWeight inst)
  exact ⟨y₃, (he₁.seq (he₂.seq he₃)).mono (by omega),
    fun i hi =>
      (he₃.regs_eq (bfsLayerBody_preserves i hi)).trans ((hr₂ i hi).trans (hr₁ i (by omega))),
    hdM₃, hrk₃, hrf₃,
    fun a ha => (hf₃ a (by omega)).trans ((hf₂ a (by omega)).trans (hf₁ a (by omega)))⟩

end Cslib.Algorithms.WordRAM.HopcroftKarp.Internal
