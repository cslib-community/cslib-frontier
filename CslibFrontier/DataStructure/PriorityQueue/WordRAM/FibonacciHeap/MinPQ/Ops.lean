/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Program
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.Cut
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.Consolidate
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.UpdateSimp

/-!
# Fibonacci Heap with Handles: Initialization and Operation Specifications

This file proves the exact-Word-RAM specifications for initialization (`allocSpan`, `initSetup`),
all five priority-queue operations (`isEmptyCode`, `getCode`, `insertCode`, `decreaseKeyCode`,
`extractMinCode`), and the unified dispatcher (`dispatchCode`) of the key–value Fibonacci heap
with handles defined in
`CslibFrontier/DataStructure/PriorityQueue/WordRAM/FibonacciHeap/MinPQ/Program.lean`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.allocSpan_exec`,
  `initSetup_exec`: `O(1)` span allocation and zeroed-memory initialization.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.isEmptyCode_exec`,
  `getCode_exec`, `insertCode_exec`, `decreaseKeyCode_exec`, `extractMinCode_exec`:
  per-operation correctness, memory framing, and amortized instruction bounds against `AllocRep`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.dispatchCode_exec_raw`,
  `dispatchCode_exec`: unified dispatcher specifications over `Rep` within `charge n_max e o`
  amortized instructions.

## Implementation notes

* Each operation executes the inner `FibonacciHeap` subprogram via `wram_call ... canonical
  f42_injective`, framing the outer `val` and `freeStack` regions (`base + FibonacciHeap.space
  n_max ≤ a`) against the inner heap's `[base, base + FibonacciHeap.space n_max)` footprint.
* Handle allocation (`allocHandleBranch_exec`) packages its postcondition in `AllocHandlePost`,
  avoiding multi-conjunct projection chains in `insertCode_exec`.

## References

* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
  algorithms*][FredmanTarjan1987]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 19][CLRS2009]
-/

public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ## Local framing and register-numeral helpers -/

private theorem potential_extend (y_fib : Data rFib) (x : Data rMinPQ) :
    potential (y_fib.extend f42 x) = FibonacciHeap.potential y_fib := by
  unfold potential
  rw [Data.comap_extend f42_injective]

private theorem regs_set_of_inputReg {x : Data rMinPQ} {r : Fin rMinPQ}
    (hr : inputReg r = true) (v : ℕ) :
    ∀ i : Fin rMinPQ, inputReg i = false → (x.set r v).regs i = x.regs i :=
  fun i hi => Data.set_regs_of_ne (by
    rintro rfl
    cases hr.symm.trans hi) v

private theorem fibBaseRegs {n K_max w base : ℕ} {s : IndexedMinPQ.State n} {x : Data rFib}
    (hinv : FibonacciHeap.FibInv n K_max w base s x) :
    FibonacciHeap.BaseRegs n base x := by
  obtain ⟨_, hbase, _⟩ := hinv
  exact hbase

private theorem freeStack_idx_cons {α : Type*} (a : α) (l : List α) (j : ℕ) :
    (a :: l).length - 1 - (j + 1) = l.length - 1 - j := by
  simp only [List.length_cons]
  omega

@[local wram_simps] private theorem fib_reg_numerals :
    (0 : Fin rFib) = FibonacciHeap.nReg ∧
    (1 : Fin rFib) = FibonacciHeap.frontierReg ∧
    (2 : Fin rFib) = FibonacciHeap.baseReg ∧
    (11 : Fin rFib) = FibonacciHeap.zeroP ∧
    (12 : Fin rFib) = FibonacciHeap.oneP ∧
    (20 : Fin rFib) = FibonacciHeap.argV ∧
    (21 : Fin rFib) = FibonacciHeap.argK ∧
    (22 : Fin rFib) = FibonacciHeap.outFlag ∧
    (23 : Fin rFib) = FibonacciHeap.outV ∧
    (24 : Fin rFib) = FibonacciHeap.outK ∧
    f42 FibonacciHeap.nReg = nReg ∧
    f42 FibonacciHeap.frontierReg = valBaseReg ∧
    f42 FibonacciHeap.baseReg = baseReg ∧
    f42 FibonacciHeap.argV = argV ∧
    f42 FibonacciHeap.argK = argK := by
  decide

private theorem f42_ne_scratch (j : Fin rFib) (hj : FibonacciHeap.inputReg j = false) :
    f42 j ≠ argV ∧ f42 j ≠ freshReg ∧ f42 j ≠ freeTopReg ∧ f42 j ≠ s0 ∧ f42 j ≠ outValReg := by
  have hj_in := inputReg_f42_of_false j hj
  exact ⟨fun e => Bool.noConfusion (e ▸ hj_in),
    fun e => freshReg_notMem_range ⟨j, e⟩,
    fun e => freeTopReg_notMem_range ⟨j, e⟩,
    fun e => Bool.noConfusion (e ▸ hj_in),
    fun e => outValReg_notMem_range ⟨j, e⟩⟩

/-! ## Initialization: `allocSpan_exec`, `initSetup_exec` -/

section Ops

variable {n_max U V w base : ℕ}

/-- `allocSpan` computes the `base` and `base + space n_max` frontier registers in at most
`15` `Basis.exact` instructions without modifying memory. -/
theorem allocSpan_exec (hS : Fits w (base + space n_max))
    {x : Data rMinPQ} (hx : x.Bounded w) (hfr : x.regs outerFrontierReg = base)
    (hpar : ∀ j : Fin 1, x.regs (![nReg] j) = ![n_max] j) :
    ∃ x₁, ExecWithin w allocSpan x x₁ 15 ∧ x₁.mem = x.mem ∧
      x₁.regs baseReg = base ∧ x₁.regs outerFrontierReg = base + space n_max ∧
      (∀ j : Fin 1, x₁.regs (![nReg] j) = ![n_max] j) := by
  have hn : x.regs nReg = n_max := hpar 0
  have hsp := space_eq_fib_add n_max
  wram_exec * [allocSpan]
  have hx_val : (x.set valBaseReg base).Bounded w := hx.set (by fits)
  wram_call (FibonacciHeap.allocSpan_exec (n := n_max) (base := base) (by fits)
      (hx_val.comap f42)
      (by wram_simp)
      (fun j => by
        rw [Subsingleton.elim j 0]
        wram_simp [hn]))
    canonical f42_injective with y_fib ⟨hm_fib, hb_fib, hfr_fib, hpar_fib⟩
  have hn_fib : y_fib.regs FibonacciHeap.nReg = n_max := hpar_fib 0
  wram_exec *
  refine ⟨hm_fib, by wram_simp [hb_fib], ?_, ?_⟩
  · wram_simp [hsp]
    omega
  · intro j
    rw [Subsingleton.elim j 0]
    wram_simp [hn_fib]

/-- `initSetup` initializes an empty `MinPQ` representation from zeroed memory in at most
`18` `Basis.exact` instructions with non-positive potential. -/
theorem initSetup_exec {x₁ : Data rMinPQ}
    (hx₁ : x₁.Bounded w) (hb₁ : x₁.regs baseReg = base)
    (hfr₁ : x₁.regs outerFrontierReg = base + space n_max)
    (hpar₁ : ∀ j : Fin 1, x₁.regs (![nReg] j) = ![n_max] j)
    (hz : ∀ a ∈ (Block.mk base (space n_max)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w initSetup x₁ y 18 ∧ y.regs outerFrontierReg = base + space n_max ∧
      Rep n_max U V w base (PriorityQueue.MinPQ.empty n_max) y ∧ potential y ≤ 0 ∧
      Modifies (Block.mk base (space n_max)).footprint x₁.mem y.mem := by
  have hn : x₁.regs nReg = n_max := hpar₁ 0
  have hS : Fits w (base + space n_max) := hfr₁ ▸ hx₁.1 outerFrontierReg
  have hsp := space_eq_fib_add n_max
  refine WP.exists_execWithin (WP.bounded hx₁ ?_)
  -- Set outer base pointers and watermark registers before initializing the inner Fibonacci heap.
  wram_exec * [initSetup, hsp]
  wram_call (FibonacciHeap.initSetup_exec (K_max := U)
      ((by wram_bounded <;> fits : Data.Bounded w _).comap f42)
      (by wram_simp [hb₁])
      (by
        wram_simp
        omega)
      (fun j => by
        rw [Subsingleton.elim j 0]
        wram_simp [hn])
      (fun a ha => hz a (fib_footprint_subset ha)))
    canonical f42_injective with y_fib ⟨_, hinv_fib, hpot_fib, hmod_fib⟩
  intro hby
  -- Assemble the empty `AllocRep` invariant and potential bound.
  refine ⟨by omega, by wram_simp [hfr₁],
    ⟨PriorityQueue.MinPQ.AllocState.empty n_max, rfl, ?_⟩, ?_, modifies_of_fib hmod_fib⟩
  · refine
      { bounded := hby
        fibInv := by
          rw [Data.comap_extend f42_injective]
          exact hinv_fib
        wellFormed := PriorityQueue.MinPQ.AllocState.wellFormed_empty n_max
        regs_outerFrontier := by wram_simp [hfr₁]
        regs_freeBase := by
          wram_simp
          omega
        regs_fresh := by wram_simp [PriorityQueue.MinPQ.AllocState.empty]
        regs_freeTop := by wram_simp [PriorityQueue.MinPQ.AllocState.empty, List.length_nil]
        entry_ok := by rintro _ _ _ ⟨⟩
        mem_free := fun _ hi => absurd hi (Nat.not_lt_zero _) }
  · rw [potential_extend]
    exact hpot_fib

/-! ## Operation specifications: `isEmptyCode`, `getCode`, `insertCode`, `decreaseKeyCode` -/

private theorem AllocRep.of_extend
    {s' : PriorityQueue.MinPQ.AllocState n_max} {x₀ : Data rMinPQ} {y_fib : Data rFib}
    (hby : (y_fib.extend f42 x₀).Bounded w)
    (hinv : FibonacciHeap.FibInv n_max U w base (PriorityQueue.MinPQ.toIndexed s'.entries) y_fib)
    (hwf : s'.WellFormed)
    (hfr : x₀.regs outerFrontierReg = base + space n_max)
    (hfb : x₀.regs freeBaseReg = base + FibonacciHeap.space n_max + n_max)
    (hfresh : x₀.regs freshReg = s'.fresh)
    (htop : x₀.regs freeTopReg = s'.freeList.length)
    (hmod : Modifies (Block.mk base (FibonacciHeap.space n_max)).footprint x₀.mem y_fib.mem)
    (hok : ∀ {h u v}, s'.entries h = some (u, v) → EntryInv n_max U V base x₀ h u v)
    (hfree : ∀ (i : ℕ) (hi : i < s'.freeList.length),
      x₀.mem (base + FibonacciHeap.space n_max + n_max + (s'.freeList.length - 1 - i)) =
        (s'.freeList[i]).val) :
    AllocRep n_max U V w base s' (y_fib.extend f42 x₀) where
  bounded := hby
  fibInv := (Data.comap_extend f42_injective y_fib x₀).symm ▸ hinv
  wellFormed := hwf
  regs_outerFrontier := by wram_simp [hfr]
  regs_freeBase := by wram_simp [hfb]
  regs_fresh := by wram_simp [hfresh]
  regs_freeTop := by wram_simp [htop]
  entry_ok hsh := (hok hsh).of_mem_eq (hmod _ (notMem_fib_footprint_of_ge (Nat.le_add_right _ _)))
  mem_free i hi := (hmod _ (notMem_fib_footprint_of_ge (by omega))).trans (hfree i hi)

private theorem AllocRep.extend_unchanged
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ} {y_fib : Data rFib}
    (hrep : AllocRep n_max U V w base s x) (hby : (y_fib.extend f42 x).Bounded w)
    (hinv : FibonacciHeap.FibInv n_max U w base (PriorityQueue.MinPQ.toIndexed s.entries) y_fib)
    (hmod : Modifies (Block.mk base (FibonacciHeap.space n_max)).footprint x.mem y_fib.mem) :
    AllocRep n_max U V w base s (y_fib.extend f42 x) :=
  AllocRep.of_extend hby hinv hrep.wellFormed hrep.regs_outerFrontier hrep.regs_freeBase
    hrep.regs_fresh hrep.regs_freeTop hmod hrep.entry_ok hrep.mem_free

/-- `isEmptyCode` tests whether the priority queue is empty in at most `3` amortized
instructions, preserving `AllocRep` and memory framing. -/
theorem isEmptyCode_exec
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) :
    ∃ y t, ExecWithin w isEmptyCode x y t ∧
      decode (n_max := n_max) (U := U) (V := V) .isEmpty y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s .isEmpty).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s .isEmpty).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      t + potential y ≤ 3 + potential x := by
  obtain ⟨y_fib, t, he_fib, hdec_fib, hinv_fib, hmod_fib, hpot_fib⟩ :=
    FibonacciHeap.isEmptyCode_exec hrep.fibInv
  have he := he_fib.rename f42_injective
  simp only [PQCode.decode, FibonacciHeap.code, PriorityQueue.MinPQ.dom_toIndexed,
    indexedMinPQSpec] at hdec_fib hinv_fib
  refine ⟨y_fib.extend f42 x, t, he, ?_,
    hrep.extend_unchanged (he.bounded hrep.bounded) hinv_fib hmod_fib,
    modifies_of_fib hmod_fib, ?_⟩
  · wram_simp [decode, PriorityQueue.MinPQ.stepAlloc]
    exact hdec_fib
  · rw [potential_extend]
    exact hpot_fib

/-- `getCode` looks up handle `h` and its satellite value in at most `11` amortized
instructions, preserving `AllocRep` and memory framing. -/
theorem getCode_exec
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (h : Fin n_max) (hrep : AllocRep n_max U V w base s x) (hv_reg : x.regs argV = h.val) :
    ∃ y t, ExecWithin w getCode x y t ∧
      decode (n_max := n_max) (U := U) (V := V) (.get h) y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s (.get h)).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s (.get h)).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      t + potential y ≤ 11 + potential x := by
  have hS := hrep.fits_stop
  have hsp := space_eq_fib_add n_max
  obtain ⟨y_fib, t1, he_fib, hdec_fib, hinv_fib, hmod_fib, hpot_fib⟩ :=
    FibonacciHeap.getKeyCode_exec h hrep.fibInv hv_reg
  simp only [PQCode.decode, FibonacciHeap.code, PriorityQueue.MinPQ.toIndexed_apply,
    indexedMinPQSpec] at hdec_fib hinv_fib
  have hbase_fib := fibBaseRegs hinv_fib
  have hrep1 := hrep.extend_unchanged ((he_fib.rename f42_injective).bounded hrep.bounded)
    hinv_fib hmod_fib
  have hy_v : y_fib.regs FibonacciHeap.argV = h.val := (he_fib.regs_eq (by decide)).trans hv_reg
  have hfinish {y : Data rMinPQ} {t₂ : ℕ} (ht : t₂ ≤ 4) (hby : y.Bounded w)
      (hreg_y : ∀ i : Fin rMinPQ, inputReg i = false → y.regs i = (y_fib.extend f42 x).regs i)
      (hmem_y : y.mem = (y_fib.extend f42 x).mem) :
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s (.get h)).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      (t₂ + t1) + potential y ≤ 11 + potential x :=
    ⟨hrep1.supported hreg_y (fun a _ => congrFun hmem_y a) hby,
      hmem_y ▸ modifies_of_fib hmod_fib, by
        rw [potential_supported hreg_y, potential_extend]
        change t1 + FibonacciHeap.potential y_fib ≤ 7 + potential x at hpot_fib
        omega⟩
  change WP w getCode x fun y t => _
  unfold getCode
  wram_call he_fib canonical f42_injective
  refine WP.bounded hrep1.bounded ?_
  cases hsh : s.entries h with
  | none =>
    simp only [hsh, Option.map_none] at hdec_fib
    by_cases hfl0 : y_fib.regs FibonacciHeap.outFlag = 0
    · wram_exec * [hbase_fib.regs_zeroP, hfl0]
      intro hby
      refine ⟨?_, hfinish (by omega) hby (regs_set_of_inputReg (by decide) _) rfl⟩
      wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hsh, hfl0]
      rfl
    · simp [hfl0] at hdec_fib
  | some uv =>
    rcases uv with ⟨u, v⟩
    simp only [hsh, Option.map_some] at hdec_fib
    by_cases hfl0 : y_fib.regs FibonacciHeap.outFlag = 0
    · simp [hfl0] at hdec_fib
    · simp only [hfl0, ↓reduceIte, Option.some.injEq] at hdec_fib
      have hm_v : y_fib.mem (base + FibonacciHeap.space n_max + h.val) = v :=
        (hrep1.entry_ok hsh).mem_val
      wram_exec * [hbase_fib.regs_zeroP, hbase_fib.regs_frontierReg, hm_v, hfl0]
      intro hby
      refine ⟨?_, hfinish (by omega) hby
        (fun i hi => (regs_set_of_inputReg (r := outValReg) (by decide) _ i hi).trans
          (regs_set_of_inputReg (r := s0) (by decide) _ i hi)) rfl⟩
      wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hsh, hfl0, hdec_fib]
      rfl

/-- Postcondition of `allocHandleBranch` capturing the allocated handle `h`, updated free-list
`freeList'`, bump watermark `fresh'`, and resulting machine state `x1`. -/
private structure AllocHandlePost (n_max w base u v : ℕ)
    (s : PriorityQueue.MinPQ.AllocState n_max) (x : Data rMinPQ)
    (h : Fin n_max) (freeList' : List (Fin n_max)) (fresh' : ℕ) (x1 : Data rMinPQ) : Prop where
  alloc_eq : PriorityQueue.MinPQ.allocHandle s = some (h, freeList', fresh')
  entry_none : s.entries h = none
  wellFormed : (PriorityQueue.MinPQ.AllocState.mk
    (Function.update s.entries h (some (u, v))) freeList' fresh').WellFormed
  bounded : x1.Bounded w
  mem_eq : x1.mem = x.mem
  regs_argV : x1.regs argV = h.val
  regs_fresh : x1.regs freshReg = fresh'
  regs_freeTop : x1.regs freeTopReg = freeList'.length
  regs_other : ∀ i : Fin rMinPQ,
    i ≠ argV → i ≠ freshReg → i ≠ freeTopReg → i ≠ s0 → x1.regs i = x.regs i
  mem_free : ∀ (i : ℕ) (hi : i < freeList'.length),
    x.mem (base + FibonacciHeap.space n_max + n_max + (freeList'.length - 1 - i)) =
      (freeList'[i]).val

private theorem allocHandleBranch_exec {u v : ℕ}
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x)
    (hsz : PriorityQueue.MinPQ.size s.entries < n_max) :
    ∃ h freeList' fresh' x1, ExecWithin w allocHandleBranch x x1 5 ∧
      AllocHandlePost n_max w base u v s x h freeList' fresh' x1 := by
  have hfit_stop := hrep.fits_stop
  have hz0 := hrep.zeroP_eq
  have ho1 := hrep.oneP_eq
  have hfb := hrep.regs_freeBase
  have hfresh := hrep.regs_fresh
  have htop := hrep.regs_freeTop
  obtain ⟨hwf_le, _, _, _, hwf_sum⟩ := hrep.wellFormed
  obtain ⟨h, freeList', fresh', halloc, hh_none, hwf'⟩ :=
    PriorityQueue.MinPQ.allocHandle_spec hrep.wellFormed hsz u v
  have hsp := space_eq_fib_add n_max
  refine ⟨h, freeList', fresh', WP.exists_execWithin (WP.bounded hrep.bounded ?_)⟩
  -- Split on whether `s.freeList` is empty (bump `freshReg`) or nonempty (pop `freeStack`).
  rcases hfl : s.freeList with _ | ⟨hd, tl⟩
  · have hfr_lt : s.fresh < n_max := by
      rw [hfl, List.length_nil, Nat.add_zero] at hwf_sum
      omega
    have halloc_eq := halloc
    simp only [PriorityQueue.MinPQ.allocHandle, hfl, hfr_lt, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    wram_exec * [allocHandleBranch, hfl, List.length_nil]
    intro hb1
    exact ⟨by omega, halloc_eq, hh_none, hwf', hb1, rfl, by wram_simp, by wram_simp,
      by wram_simp [htop, hfl], fun i h1 h2 _ _ => by wram_simp [h1, h2],
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · have halloc_eq := halloc
    simp only [PriorityQueue.MinPQ.allocHandle, hfl, Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    have htop_eq : x.regs freeTopReg = tl.length + 1 := by rw [htop, hfl, List.length_cons]
    have htl_lt : tl.length < n_max := by
      rw [hfl, List.length_cons] at hwf_sum
      omega
    have hm_top : x.mem (base + FibonacciHeap.space n_max + n_max + tl.length) = hd.val := by
      simpa only [hfl, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
        List.getElem_cons_zero] using hrep.mem_free 0 (by simp [hfl])
    wram_exec * [allocHandleBranch, hm_top]
    intro hb1
    refine ⟨by omega, halloc_eq, hh_none, hwf', hb1, rfl, by wram_simp, by wram_simp [hfresh],
      by wram_simp, fun i h1 _ h3 h4 => by wram_simp [h1, h3, h4], fun i hi => ?_⟩
    have hfree_i := hrep.mem_free (i + 1) (by
      simp only [hfl, List.length_cons]
      omega)
    simpa only [hfl, freeStack_idx_cons, List.getElem_cons_succ] using hfree_i

/-- `insertCode` allocates a fresh or recycled handle, stores satellite value `v`, and inserts
key `u` into the inner Fibonacci heap in at most `129` amortized instructions. -/
theorem insertCode_exec {u v : ℕ}
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x)
    (hv : (minPQSpec n_max U V).valid s.entries (.insert u v))
    (hk_reg : x.regs argK = u) (hval_reg : x.regs inValReg = v) :
    ∃ y t, ExecWithin w insertCode x y t ∧
      decode (n_max := n_max) (U := U) (V := V) (.insert u v) y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s (.insert u v)).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s (.insert u v)).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      t + potential y ≤ 129 + potential x := by
  have hfit_stop := hrep.fits_stop
  have hsp := space_eq_fib_add n_max
  obtain ⟨hsz, hu_lt, hv_lt⟩ := hv
  -- Step 1: allocate handle `h` and write `val[h] ← v` into intermediate state `x2`.
  obtain ⟨h, freeList', fresh', x1, hexec1, hpost⟩ :=
    allocHandleBranch_exec (u := u) (v := v) hrep hsz
  have hh_lt := h.isLt
  have hvb := hrep.valBase_eq
  have hx1_regs := hpost.regs_other
  have hx1_vb : x1.regs valBaseReg = base + FibonacciHeap.space n_max := by regs_frame
  have hx1_inVal : x1.regs inValReg = v := by regs_frame
  have hx1_k : x1.regs argK = u := by regs_frame
  change WP w insertCode x fun y t => _
  unfold insertCode
  wram_call hexec1
  wram_exec *
  set va := base + FibonacciHeap.space n_max + h.val
  let x2 := (x1.set s0 va).write va v
  have hb2 : x2.Bounded w :=
    (hpost.bounded.set (by fits)).write (hval_reg ▸ hrep.bounded.1 inValReg)
  -- Step 2: lift `FibInv` to `x2.comap f42` and execute inner `FibonacciHeap.insertCode`.
  have hreg2 : ∀ j : Fin rFib, FibonacciHeap.inputReg j = false →
      (x2.comap f42).regs j = (x.comap f42).regs j := fun j hj => by
    obtain ⟨h1, h2, h3, h4, _⟩ := f42_ne_scratch j hj
    wram_simp [x2, h4, hx1_regs (f42 j) h1 h2 h3 h4]
  have hm1 := hpost.mem_eq
  have hmem2_fib : ∀ a ∈ (Block.mk base (FibonacciHeap.space n_max)).footprint,
      (x2.comap f42).mem a = (x.comap f42).mem a := fun a ha => by
    have hne : a ≠ va := fun e => notMem_fib_footprint_of_ge (Nat.le_add_right _ _) (e ▸ ha)
    simp only [x2, Data.comap_mem, Data.write_mem, Data.set_mem, Function.update_of_ne hne, hm1]
  obtain ⟨y_fib, t_fib, he_fib, hinv_fib, hmod_fib, hpot_fib⟩ :=
    FibonacciHeap.insertCode_exec h u
      (FibonacciHeap.FibInv.supported hreg2 hmem2_fib (hb2.comap f42) hrep.fibInv)
      ⟨by simp only [PriorityQueue.MinPQ.toIndexed_apply, hpost.entry_none, Option.map_none],
        hu_lt.le⟩ (by wram_simp [x2, hpost.regs_argV]) (by wram_simp [x2, hx1_k])
  wram_call he_fib canonical f42_injective
  have hy_v : y_fib.regs FibonacciHeap.argV = h.val :=
    (he_fib.regs_eq (by decide)).trans (by wram_simp [x2, hpost.regs_argV])
  -- Step 3: output `outV ← argV` and reconstruct `AllocRep` via `AllocRep.of_extend`.
  refine WP.bounded ((he_fib.rename f42_injective).bounded hb2) ?_
  wram_exec *
  intro hby
  have hreg_y3 := regs_set_of_inputReg (x := y_fib.extend f42 x2) (r := outV) (by decide) h.val
  refine ⟨?_, ?_,
    FibonacciHeap.modifies_block_trans (hm1 ▸ Modifies.write_of_owns (owns_val_addr hh_lt) v)
      (modifies_of_fib hmod_fib), ?_⟩
  · wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hpost.alloc_eq, hh_lt, Fin.eta]
    rfl
  · simp only [PriorityQueue.MinPQ.stepAlloc, hpost.alloc_eq]
    refine AllocRep.supported hreg_y3 (fun _ _ => rfl) hby (AllocRep.of_extend
      ((he_fib.rename f42_injective).bounded hb2)
      (by simpa only [PriorityQueue.MinPQ.toIndexed_update_some] using hinv_fib)
      hpost.wellFormed
      (by wram_simp [x2, hx1_regs outerFrontierReg (by decide) (by decide) (by decide) (by decide),
        hrep.regs_outerFrontier])
      (by wram_simp [x2, hx1_regs freeBaseReg (by decide) (by decide) (by decide) (by decide),
        hrep.regs_freeBase])
      (by wram_simp [x2, hpost.regs_fresh]) (by wram_simp [x2, hpost.regs_freeTop]) hmod_fib
      (fun {h' u' v'} hsh' => by
        rcases eq_or_ne h' h with rfl | hne
        · obtain ⟨rfl, rfl⟩ := Option.some.inj (by simpa only [Function.update_self] using hsh')
          exact ⟨hu_lt, hv_lt,
            by simp only [x2, va, Data.write_mem, Data.set_mem, Function.update_self]⟩
        · refine (hrep.entry_ok (by simpa only [Function.update_of_ne hne] using hsh')).of_mem_eq ?_
          update_simp [x2, va] using congrFun hm1 _)
      (fun i hi => by
        update_simp [x2, va] using (congrFun hm1 _).trans (hpost.mem_free i hi)))
  · rw [potential_supported hreg_y3, potential_extend]
    have hpot2 : potential x2 = potential x := FibonacciHeap.potential_supported hreg2
    change t_fib + FibonacciHeap.potential y_fib ≤ 121 + potential x2 at hpot_fib
    omega

/-- `decreaseKeyCode` lowers handle `h`'s key to `u'` in at most `330` amortized instructions,
preserving satellite values, `AllocRep`, and memory framing. -/
theorem decreaseKeyCode_exec
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (h : Fin n_max) (u' : ℕ) (hrep : AllocRep n_max U V w base s x)
    (hv : (minPQSpec n_max U V).valid s.entries (.decreaseKey h u'))
    (hv_reg : x.regs argV = h.val) (hk_reg : x.regs argK = u') :
    ∃ y t, ExecWithin w decreaseKeyCode x y t ∧
      decode (n_max := n_max) (U := U) (V := V) (.decreaseKey h u') y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s (.decreaseKey h u')).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s (.decreaseKey h u')).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      t + potential y ≤ 330 + potential x := by
  obtain ⟨u, v, hsh, hu'_le⟩ := hv
  have he_old := hrep.entry_ok hsh
  have hu'_lt : u' < U := Nat.lt_of_le_of_lt hu'_le he_old.key_lt
  obtain ⟨y_fib, t, he_fib, hinv_fib, hmod_fib, hpot_fib⟩ :=
    FibonacciHeap.decreaseKeyCode_exec h u' hrep.fibInv
      ⟨⟨u, by simp only [PriorityQueue.MinPQ.toIndexed_apply, hsh, Option.map_some], hu'_le⟩,
        hu'_lt.le⟩ hv_reg hk_reg
  have he := he_fib.rename f42_injective
  have hwf' :=
    (PriorityQueue.MinPQ.stepAlloc_refines_spec (U := U) (V := V) hrep.wellFormed
      (.decreaseKey h u') ⟨u, v, hsh, hu'_le⟩).2
  refine ⟨y_fib.extend f42 x, t, he, rfl, ?_, modifies_of_fib hmod_fib, ?_⟩
  · simp only [PriorityQueue.MinPQ.stepAlloc, hsh] at hwf' ⊢
    refine AllocRep.of_extend (he.bounded hrep.bounded)
      (by simpa only [PriorityQueue.MinPQ.toIndexed_update_some] using hinv_fib) hwf'
      hrep.regs_outerFrontier hrep.regs_freeBase hrep.regs_fresh hrep.regs_freeTop hmod_fib
      (fun {h' u₁ v₁} hsh' => by
        rcases eq_or_ne h' h with rfl | hne
        · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hsh'
          obtain ⟨rfl, rfl⟩ := hsh'
          exact ⟨hu'_lt, he_old.val_lt, he_old.mem_val⟩
        · simp only [Function.update_of_ne hne] at hsh'
          exact hrep.entry_ok hsh')
      hrep.mem_free
  · rw [potential_extend]
    exact hpot_fib

/-! ## Minimum extraction and handle recycling (`extractMinCode_exec`) -/

private theorem extractMin_pushFree_wp
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ} {y_fib : Data rFib}
    {h : Fin n_max} {u v : ℕ}
    (hrep : AllocRep n_max U V w base s x)
    (hinv_fib : FibonacciHeap.FibInv n_max U w base
      (Function.update (PriorityQueue.MinPQ.toIndexed s.entries) h none) y_fib)
    (hmod_fib : Modifies (Block.mk base (FibonacciHeap.space n_max)).footprint x.mem y_fib.mem)
    (hsh : s.entries h = some (u, v))
    (hfm' : PriorityQueue.MinPQ.findMin s.entries = some (u, v, h))
    (hfl_ne : y_fib.regs FibonacciHeap.outFlag ≠ 0)
    (hov_eq : y_fib.regs FibonacciHeap.outV = h.val) (hok_eq : y_fib.regs FibonacciHeap.outK = u)
    (hb1 : (y_fib.extend f42 x).Bounded w) :
    WP w (ram_exact[
        if outFlag = zeroP then [
          s0 ← zeroP
        ] else [
          s0 ← valBaseReg + outV;
          outValReg ← *s0;
          s0 ← freeBaseReg + freeTopReg;
          *s0 ← outV;
          freeTopReg ← freeTopReg + oneP
        ]])
      (y_fib.extend f42 x) fun y t =>
      t ≤ 8 ∧ decode (n_max := n_max) (U := U) (V := V) .extractMin y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s .extractMin).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s .extractMin).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint (y_fib.extend f42 x).mem y.mem ∧
      potential y = FibonacciHeap.potential y_fib := by
  have hfit_stop := hrep.fits_stop
  have hsp := space_eq_fib_add n_max
  obtain ⟨_, _, _, _, hwf_sum⟩ := hrep.wellFormed
  have hsz_pos : 1 ≤ PriorityQueue.MinPQ.size s.entries :=
    Finset.card_pos.mpr ⟨h, PriorityQueue.MinPQ.mem_dom_iff.mpr ⟨u, v, hsh⟩⟩
  have hfl_lt : s.freeList.length < n_max := by omega
  have hmem_ge a (ha : base + FibonacciHeap.space n_max ≤ a) : y_fib.mem a = x.mem a :=
    hmod_fib a (notMem_fib_footprint_of_ge ha)
  have hm_v : y_fib.mem (base + FibonacciHeap.space n_max + h.val) = v :=
    (hmem_ge _ (Nat.le_add_right _ _)).trans (hrep.entry_ok hsh).mem_val
  have hwf' := (PriorityQueue.MinPQ.stepAlloc_refines_spec (U := U) (V := V)
    hrep.wellFormed .extractMin trivial).2
  have hbase_fib := fibBaseRegs hinv_fib
  -- Execute the non-empty branch reading `val[h]` and pushing `h` onto `freeStack`.
  refine WP.bounded hb1 ?_
  wram_exec * [hrep.regs_freeBase, hrep.regs_freeTop, hbase_fib.regs_zeroP, hbase_fib.regs_oneP,
    hbase_fib.regs_frontierReg, hm_v, hfl_ne]
  intro hby
  set x1 := y_fib.extend f42 x
  set fa := base + FibonacciHeap.space n_max + n_max + s.freeList.length
  let y1 := ((((x1.set s0 (base + FibonacciHeap.space n_max + h.val)).set outValReg v).set s0
    fa).write fa h.val).set freeTopReg (s.freeList.length + 1)
  have hreg_fib : ∀ j : Fin rFib, FibonacciHeap.inputReg j = false →
      (y1.comap f42).regs j = (x1.comap f42).regs j := fun j hj => by
    obtain ⟨_, _, h1, h2, h3⟩ := f42_ne_scratch j hj
    wram_simp [y1, x1, h1, h2, h3]
  have hmem_fib : ∀ a ∈ (Block.mk base (FibonacciHeap.space n_max)).footprint,
      Function.update y_fib.mem fa h.val a = y_fib.mem a := by mem_frame
  -- Reconstruct `AllocRep` after removing `h` and pushing it onto `freeList`.
  simp only [PriorityQueue.MinPQ.stepAlloc, hfm'] at hwf' ⊢
  refine ⟨by omega, ?_, ?_,
    Modifies.write_of_owns (owns_free_addr (base := base) hfl_lt) h.val,
    by simpa only [x1, potential, Data.comap_extend f42_injective]
      using FibonacciHeap.potential_supported hreg_fib⟩
  · wram_simp [x1, decode, hfl_ne, hov_eq, hok_eq, h.isLt, Fin.eta]
    rfl
  · exact {
      bounded := hby
      fibInv := FibonacciHeap.FibInv.supported hreg_fib hmem_fib (hby.comap f42)
        (by simpa only [x1, Data.comap_extend f42_injective,
          PriorityQueue.MinPQ.toIndexed_update_none] using hinv_fib)
      wellFormed := hwf'
      regs_outerFrontier := by wram_simp [x1, hrep.regs_outerFrontier]
      regs_freeBase := by wram_simp [x1, hrep.regs_freeBase]
      regs_fresh := by wram_simp [x1, hrep.regs_fresh]
      regs_freeTop := by wram_simp [List.length_cons]
      entry_ok := fun {h' u' v'} hsh' => by
        rcases eq_or_ne h' h with rfl | hne
        · simp only [Function.update_self, reduceCtorEq] at hsh'
        · refine (hrep.entry_ok (by simpa only [Function.update_of_ne hne] using hsh')).of_mem_eq ?_
          update_simp [x1, fa] using hmem_ge _ (Nat.le_add_right _ _)
      mem_free := by
        rintro (_ | j) hi
        · wram_simp [fa, List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero]
        · have hj := Nat.lt_of_succ_lt_succ hi
          rw [freeStack_idx_cons, List.getElem_cons_succ]
          update_simp [x1, fa] using (hmem_ge _ (by omega)).trans (hrep.mem_free j hj) }

/-- `extractMinCode` extracts the minimum entry (returning `(u, v, h)` and recycling `h` onto
`freeStack` when non-empty) in at most `418 * (Nat.log 2 (size s.entries) + 1)` amortized
instructions. -/
theorem extractMinCode_exec
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) :
    ∃ y t, ExecWithin w extractMinCode x y t ∧
      decode (n_max := n_max) (U := U) (V := V) .extractMin y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s .extractMin).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s .extractMin).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      t + potential y ≤
        418 * (Nat.log 2 (PriorityQueue.MinPQ.size s.entries) + 1) + potential x := by
  obtain ⟨y_fib, t1, he_fib, hdec_fib, hinv_fib, hmod_fib, hpot_fib⟩ :=
    FibonacciHeap.extractMinCode_exec hrep.fibInv
  rw [PriorityQueue.MinPQ.dom_toIndexed] at hpot_fib
  change t1 + FibonacciHeap.potential y_fib ≤
    410 * (Nat.log 2 (PriorityQueue.MinPQ.size s.entries) + 1) + potential x at hpot_fib
  have hb1 : (y_fib.extend f42 x).Bounded w := (he_fib.rename f42_injective).bounded hrep.bounded
  change WP w extractMinCode x fun y t => _
  unfold extractMinCode
  wram_call he_fib canonical f42_injective
  -- Split on whether the heap was empty or returned a minimum handle `(h, u)`.
  rcases hfm : IndexedMinPQ.findMin (PriorityQueue.MinPQ.toIndexed s.entries) with _ | ⟨h, u⟩
  · simp only [PQCode.decode, FibonacciHeap.code, indexedMinPQSpec, IndexedMinPQ.step,
      StateTransitionSpec.stepFn, hfm] at hdec_fib hinv_fib
    by_cases hfl0 : y_fib.regs FibonacciHeap.outFlag = 0
    · refine WP.bounded hb1 ?_
      wram_exec * [(fibBaseRegs hinv_fib).regs_zeroP, hfl0]
      intro hby
      have hreg_y := regs_set_of_inputReg (x := y_fib.extend f42 x) (r := s0) (by decide) 0
      have hfm' : PriorityQueue.MinPQ.findMin s.entries = none :=
        by simp only [PriorityQueue.MinPQ.findMin, hfm]
      refine ⟨?_, ?_, modifies_of_fib hmod_fib, ?_⟩
      · wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hfm', hfl0]
        rfl
      · simp only [PriorityQueue.MinPQ.stepAlloc, hfm']
        exact (hrep.extend_unchanged hb1 hinv_fib hmod_fib).supported hreg_y (fun _ _ => rfl) hby
      · rw [potential_supported hreg_y, potential_extend]
        omega
    · by_cases hlt : y_fib.regs FibonacciHeap.outV < n_max <;> simp [hfl0, hlt] at hdec_fib
  · obtain ⟨v, hsh, hfm', _⟩ := PriorityQueue.MinPQ.findMin_eq_some_of_indexed hfm
    simp only [PQCode.decode, FibonacciHeap.code, indexedMinPQSpec, IndexedMinPQ.step,
      StateTransitionSpec.stepFn, hfm] at hdec_fib hinv_fib
    by_cases hfl0 : y_fib.regs FibonacciHeap.outFlag = 0
    · simp [hfl0] at hdec_fib
    · by_cases hlt : y_fib.regs FibonacciHeap.outV < n_max
      · simp only [hfl0, hlt, ↓reduceIte, ↓reduceDIte, Option.some.injEq,
          Prod.mk.injEq, Fin.ext_iff] at hdec_fib
        wram_call (extractMin_pushFree_wp hrep hinv_fib hmod_fib hsh hfm' hfl0 hdec_fib.1
          hdec_fib.2 hb1) with y t2 ⟨ht2, hdec_y, hrep_y, hmod2, hpot_y⟩
        exact ⟨hdec_y, hrep_y, FibonacciHeap.modifies_block_trans (modifies_of_fib hmod_fib) hmod2,
          by omega⟩
      · simp [hfl0, hlt] at hdec_fib

/-! ## Unified dispatcher (`dispatchCode_exec_raw`, `dispatchCode_exec`) -/

/-- Unified dispatcher `dispatchCode` implements all five `MinPQ` operations within
`charge n_max e o` amortized instructions over `Basis.exact`. -/
theorem dispatchCode_exec_raw
    {e : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    (o : PriorityQueue.MinPQ.Op n_max) (hr : Rep n_max U V w base e x)
    (hv : (minPQSpec n_max U V).valid e o)
    (harg : rawArgMatch o x.regs) :
    ∃ y s' a m, Exec w dispatchCode x y m ∧
      (minPQSpec n_max U V).step e o s' a ∧
      decode (n_max := n_max) (U := U) (V := V) o y.regs = some a ∧
      Rep n_max U V w base s' y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      m + potential y ≤ charge n_max e o + potential x := by
  obtain ⟨s, rfl, hrep⟩ := hr
  have hz0 : x.regs zeroP = 0 := hrep.zeroP_eq
  have hstep_s :=
    (PriorityQueue.MinPQ.stepAlloc_refines_spec (U := U) (V := V) hrep.wellFormed o hv).1
  have heq {r : Fin rMinPQ} (h : x.regs r = 0) : (Cond.eq r zeroP).Holds x := h.trans hz0.symm
  have hne {r : Fin rMinPQ} (h : x.regs r ≠ 0) : ¬(Cond.eq r zeroP).Holds x :=
    fun e => h (e.trans hz0)
  cases o with
  | isEmpty =>
    obtain ⟨ht2, ht1, ht0⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hrep_y, hmod, hpot⟩ := isEmptyCode_exec hrep
    refine ⟨y, _, _, m + 1 + 1 + 1,
      .branch_pos (heq ht2) (.branch_pos (heq ht1) (.branch_pos (heq ht0) he)),
      hstep_s, hdec, ⟨_, rfl, hrep_y⟩, hmod, ?_⟩
    simp only [charge, tEmpty]
    omega
  | get h =>
    obtain ⟨ht2, ht1, ht0, hv_reg⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hrep_y, hmod, hpot⟩ := getCode_exec h hrep hv_reg
    refine ⟨y, _, _, m + 2 + 1 + 1,
      .branch_pos (heq ht2) (.branch_pos (heq ht1) (.branch_neg (hne ht0) he)),
      hstep_s, hdec, ⟨_, rfl, hrep_y⟩, hmod, ?_⟩
    simp only [charge, tGet]
    omega
  | insert u v =>
    obtain ⟨ht2, ht1, ht0, hk_reg, hval_reg⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hrep_y, hmod, hpot⟩ :=
      insertCode_exec hrep hv hk_reg hval_reg
    refine ⟨y, _, _, m + 1 + 2 + 1,
      .branch_pos (heq ht2) (.branch_neg (hne ht1) (.branch_pos (heq ht0) he)),
      hstep_s, hdec, ⟨_, rfl, hrep_y⟩, hmod, ?_⟩
    simp only [charge, tIns]
    omega
  | decreaseKey h u' =>
    obtain ⟨ht2, ht1, ht0, hv_reg, hk_reg⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hrep_y, hmod, hpot⟩ :=
      decreaseKeyCode_exec h u' hrep hv hv_reg hk_reg
    refine ⟨y, _, _, m + 2 + 2 + 1,
      .branch_pos (heq ht2) (.branch_neg (hne ht1) (.branch_neg (hne ht0) he)),
      hstep_s, hdec, ⟨_, rfl, hrep_y⟩, hmod, ?_⟩
    simp only [charge, tDec]
    omega
  | extractMin =>
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hrep_y, hmod, hpot⟩ := extractMinCode_exec hrep
    refine ⟨y, _, _, m + 2, .branch_neg (hne harg) he, hstep_s, hdec, ⟨_, rfl, hrep_y⟩, hmod, ?_⟩
    simp only [charge, tExt]
    omega

/-- Unified dispatcher `dispatchCode` implements all five `MinPQ` operations under the
clamped `argMatch` convention within `charge n_max e o` amortized instructions. -/
theorem dispatchCode_exec
    {e : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    (o : PriorityQueue.MinPQ.Op n_max) (hr : Rep n_max U V w base e x)
    (hv : (minPQSpec n_max U V).valid e o)
    (harg : argMatch U o x.regs) :
    ∃ y s' a m, Exec w dispatchCode x y m ∧
      (minPQSpec n_max U V).step e o s' a ∧
      decode (n_max := n_max) (U := U) (V := V) o y.regs = some a ∧
      Rep n_max U V w base s' y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      m + potential y ≤ charge n_max e o + potential x := by
  obtain ⟨s, rfl, hrep⟩ := hr
  exact dispatchCode_exec_raw o ⟨s, rfl, hrep⟩ hv (rawArgMatch_of_argMatch hrep hv harg)

end Ops

end Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ
