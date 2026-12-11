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

/-!
# Fibonacci Heap with Handles: Initialization and Operation Specifications

This file proves the exact-Word-RAM specifications for initialization (`allocSpan`, `initSetup`,
`incCur`), all five priority-queue operations (`isEmptyCode`, `getCode`, `insertCode`,
`decreaseKeyCode`, `extractMinCode`), and the unified dispatcher (`dispatchCode`) of the key–value
Fibonacci heap with handles defined in
`CslibFrontier/DataStructure/PriorityQueue/WordRAM/FibonacciHeap/MinPQ/Program.lean`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.allocSpan_exec`,
  `initSetup_exec`, `incCur_eval`: `O(1)` span allocation and zeroed-memory initialization.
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

/-! ## Initialization: `incCur_eval`, `allocSpan_exec`, `initSetup_exec` -/

theorem incCur_eval {w : ℕ} {x : Data rMinPQ} (h1 : x.regs oneReg = 1)
    (hfit : Fits w (x.regs curReg + 1)) :
    (Op.exactBin .add curReg curReg oneReg).eval w x =
      some (x.set curReg (x.regs curReg + 1)) := by
  rw [Op.eval_exactBin]
  simp only [BinOp.evalExact, h1, Option.bind_some]
  exact Data.put_of_fits hfit

section Ops

variable {n_max U V w base : ℕ}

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

private theorem AllocRep.extend_unchanged
    {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ} {y_fib : Data rFib}
    (hrep : AllocRep n_max U V w base s x) (hby : (y_fib.extend f42 x).Bounded w)
    (hinv : FibonacciHeap.FibInv n_max U w base (PriorityQueue.MinPQ.toIndexed s.entries) y_fib)
    (hmod : Modifies (Block.mk base (FibonacciHeap.space n_max)).footprint x.mem y_fib.mem) :
    AllocRep n_max U V w base s (y_fib.extend f42 x) where
  bounded := hby
  fibInv := by
    rw [Data.comap_extend f42_injective]
    exact hinv
  wellFormed := hrep.wellFormed
  regs_outerFrontier := by wram_simp [hrep.regs_outerFrontier]
  regs_freeBase := by wram_simp [hrep.regs_freeBase]
  regs_fresh := by wram_simp [hrep.regs_fresh]
  regs_freeTop := by wram_simp [hrep.regs_freeTop]
  entry_ok hsh :=
    (hrep.entry_ok hsh).of_mem_eq (hmod _ (notMem_fib_footprint_of_ge (Nat.le_add_right _ _)))
  mem_free i hi :=
    (hmod _ (notMem_fib_footprint_of_ge (by omega))).trans (hrep.mem_free i hi)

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
  -- Run the inner `getKeyCode` and lift its result into the extended state.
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
      (hmem_y : y.mem = (y_fib.extend f42 x).mem)
      (hdec_y : decode (n_max := n_max) (U := U) (V := V) (.get h) y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s (.get h)).2) :
      decode (n_max := n_max) (U := U) (V := V) (.get h) y.regs =
        some (PriorityQueue.MinPQ.stepAlloc s (.get h)).2 ∧
      AllocRep n_max U V w base (PriorityQueue.MinPQ.stepAlloc s (.get h)).1 y ∧
      Modifies (Block.mk base (space n_max)).footprint x.mem y.mem ∧
      (t₂ + t1) + potential y ≤ 11 + potential x :=
    ⟨hdec_y, hrep1.supported hreg_y (fun a _ => congrFun hmem_y a) hby,
      hmem_y ▸ modifies_of_fib hmod_fib, by
        rw [potential_supported hreg_y, potential_extend]
        change t1 + FibonacciHeap.potential y_fib ≤ 7 + potential x at hpot_fib
        omega⟩
  change WP w getCode x fun y t => _
  unfold getCode
  wram_call he_fib canonical f42_injective
  refine WP.bounded hrep1.bounded ?_
  -- Branch on whether handle `h` is present in `s.entries`.
  cases hsh : s.entries h with
  | none =>
    simp only [hsh, Option.map_none] at hdec_fib
    have hfl0 : y_fib.regs FibonacciHeap.outFlag = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hdec_fib
      nomatch hdec_fib
    wram_exec * [hbase_fib.regs_zeroP, hfl0]
    intro hby
    refine hfinish (by omega) hby (regs_set_of_inputReg (by decide) _) rfl ?_
    wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hsh, hfl0]
    rfl
  | some uv =>
    rcases uv with ⟨u, v⟩
    simp only [hsh, Option.map_some] at hdec_fib
    have hfl_ne : y_fib.regs FibonacciHeap.outFlag ≠ 0 := by
      intro h0
      simp only [h0, ↓reduceIte] at hdec_fib
      nomatch hdec_fib
    have hok_eq : y_fib.regs FibonacciHeap.outK = u := by
      simp only [hfl_ne, ↓reduceIte] at hdec_fib
      exact Option.some.inj (Option.some.inj hdec_fib)
    have hm_v : y_fib.mem (base + FibonacciHeap.space n_max + h.val) = v :=
      (hrep1.entry_ok hsh).mem_val
    wram_exec * [hbase_fib.regs_zeroP, hbase_fib.regs_frontierReg, hm_v, hfl_ne]
    intro hby
    refine hfinish (by omega) hby
      (fun i hi => (regs_set_of_inputReg (r := outValReg) (by decide) _ i hi).trans
        (regs_set_of_inputReg (r := s0) (by decide) _ i hi))
      rfl ?_
    wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hsh, hfl_ne, hok_eq]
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
  exec : ExecWithin w allocHandleBranch x x1 5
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
    ∃ h freeList' fresh' x1, AllocHandlePost n_max w base u v s x h freeList' fresh' x1 := by
  have hfit_stop := hrep.fits_stop
  have hz0 := hrep.zeroP_eq
  have ho1 := hrep.oneP_eq
  have hfb := hrep.regs_freeBase
  have hfresh := hrep.regs_fresh
  have htop := hrep.regs_freeTop
  obtain ⟨hwf_le, _, _, _, hwf_sum⟩ := hrep.wellFormed
  obtain ⟨h, freeList', fresh', halloc, hh_none, hwf'⟩ :=
    PriorityQueue.MinPQ.allocHandle_spec hrep.wellFormed hsz u v
  refine ⟨h, freeList', fresh', ?_⟩
  -- Split on whether `s.freeList` is empty (bump `freshReg`) or nonempty (pop `freeStack`).
  rcases hfl : s.freeList with _ | ⟨hd, tl⟩
  · have hfr_lt : s.fresh < n_max := by
      rw [hfl, List.length_nil, Nat.add_zero] at hwf_sum
      omega
    have halloc_eq := halloc
    simp only [PriorityQueue.MinPQ.allocHandle, hfl, hfr_lt, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    have hsp := space_lower n_max
    obtain ⟨x1, he, hb1, hm1, hv1, hfr1, htop1, hregs1⟩ :
        ∃ x1, ExecWithin w allocHandleBranch x x1 5 ∧
          x1.Bounded w ∧ x1.mem = x.mem ∧ x1.regs argV = s.fresh ∧
          x1.regs freshReg = s.fresh + 1 ∧ x1.regs freeTopReg = 0 ∧
          (∀ i : Fin rMinPQ, i ≠ argV → i ≠ freshReg → i ≠ freeTopReg → i ≠ s0 →
            x1.regs i = x.regs i) := by
      refine WP.exists_execWithin (WP.bounded hrep.bounded ?_)
      wram_exec * [allocHandleBranch, hfl, List.length_nil]
      intro hb1
      refine ⟨by omega, hb1, rfl, by wram_simp, by wram_simp, ?_,
        fun i h1 h2 _ _ => by wram_simp [h1, h2]⟩
      wram_simp [htop, hfl]
      rfl
    exact ⟨x1, halloc_eq, hh_none, hwf', he, hb1, hm1, hv1, hfr1, htop1, hregs1,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · have halloc_eq := halloc
    simp only [PriorityQueue.MinPQ.allocHandle, hfl, Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    have htop_eq : x.regs freeTopReg = tl.length + 1 := by
      rw [htop, hfl, List.length_cons]
    have htl_lt : tl.length < n_max := by
      rw [hfl, List.length_cons] at hwf_sum
      omega
    have hm_top : x.mem (base + FibonacciHeap.space n_max + n_max + tl.length) = hd.val := by
      have h0 : 0 < s.freeList.length := by
        simp only [hfl, List.length_cons]
        omega
      simpa only [hfl, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
        List.getElem_cons_zero] using hrep.mem_free 0 h0
    have hsp := space_eq_fib_add n_max
    obtain ⟨x1, he, hb1, hm1, hv1, hfr1, htop1, hregs1⟩ :
        ∃ x1, ExecWithin w allocHandleBranch x x1 5 ∧
          x1.Bounded w ∧ x1.mem = x.mem ∧ x1.regs argV = hd.val ∧
          x1.regs freshReg = s.fresh ∧ x1.regs freeTopReg = tl.length ∧
          (∀ i : Fin rMinPQ, i ≠ argV → i ≠ freshReg → i ≠ freeTopReg → i ≠ s0 →
            x1.regs i = x.regs i) := by
      refine WP.exists_execWithin (WP.bounded hrep.bounded ?_)
      wram_exec * [allocHandleBranch, hm_top]
      intro hb1
      exact ⟨by omega, hb1, rfl, by wram_simp, by wram_simp [hfresh], by wram_simp,
        fun i h1 _ h3 h4 => by wram_simp [h1, h3, h4]⟩
    refine ⟨x1, halloc_eq, hh_none, hwf', he, hb1, hm1, hv1, hfr1, htop1, hregs1, fun i hi => ?_⟩
    have hi' : i + 1 < s.freeList.length := by
      simp only [hfl, List.length_cons]
      omega
    have hfree_i := hrep.mem_free (i + 1) hi'
    simp only [hfl, freeStack_idx_cons, List.getElem_cons_succ] at hfree_i
    exact hfree_i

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
  -- Step 1: allocate a fresh or recycled handle `h` and frame unchanged input registers.
  obtain ⟨h, freeList', fresh', x1, hpost⟩ := allocHandleBranch_exec (u := u) (v := v) hrep hsz
  have hh_lt := h.isLt
  have hvb := hrep.valBase_eq
  have hfr := hrep.regs_outerFrontier
  have hfb := hrep.regs_freeBase
  have hx1_regs := hpost.regs_other
  have hx1_vb : x1.regs valBaseReg = base + FibonacciHeap.space n_max := by regs_frame
  have hx1_inVal : x1.regs inValReg = v := by regs_frame
  have hx1_k : x1.regs argK = u := by regs_frame
  -- Step 2: execute `allocHandleBranch` and write `val[h] ← v` into state `x2`.
  change WP w insertCode x fun y t => _
  unfold insertCode
  wram_call hpost.exec
  wram_exec *
  let x2 := (x1.set s0 (base + FibonacciHeap.space n_max + h.val)).write
    (base + FibonacciHeap.space n_max + h.val) v
  have hb1 := hpost.bounded
  have hb2 : x2.Bounded w := by
    dsimp only [x2]
    have : Fits w v := hval_reg ▸ hrep.bounded.1 inValReg
    wram_bounded
    fits
  -- Step 3: re-establish `FibInv` on `x2.comap f42` and execute inner `FibonacciHeap.insertCode`.
  have hreg2 : ∀ j : Fin rFib, FibonacciHeap.inputReg j = false →
      (x2.comap f42).regs j = (x.comap f42).regs j := fun j hj => by
    have hj_in := inputReg_f42_of_false j hj
    have h1 : f42 j ≠ argV := fun e => Bool.noConfusion (e ▸ hj_in)
    have h2 : f42 j ≠ freshReg := fun e => freshReg_notMem_range ⟨j, e⟩
    have h3 : f42 j ≠ freeTopReg := fun e => freeTopReg_notMem_range ⟨j, e⟩
    have h4 : f42 j ≠ s0 := fun e => Bool.noConfusion (e ▸ hj_in)
    wram_simp [x2, h4, hx1_regs (f42 j) h1 h2 h3 h4]
  have hm1 := hpost.mem_eq
  have hmem2_fib : ∀ a ∈ (Block.mk base (FibonacciHeap.space n_max)).footprint,
      (x2.comap f42).mem a = (x.comap f42).mem a := by
    dsimp only [x2]
    mem_frame
  have hinv2 := FibonacciHeap.FibInv.supported hreg2 hmem2_fib (hb2.comap f42) hrep.fibInv
  obtain ⟨y_fib, t_fib, he_fib, hinv_fib, hmod_fib, hpot_fib⟩ :=
    FibonacciHeap.insertCode_exec h u hinv2
      ⟨by simp only [PriorityQueue.MinPQ.toIndexed_apply, hpost.entry_none, Option.map_none],
        hu_lt.le⟩
      (by wram_simp [x2, hpost.regs_argV]) (by wram_simp [x2, hx1_k])
  wram_call he_fib canonical f42_injective
  have hy_v : y_fib.regs FibonacciHeap.argV = h.val :=
    (he_fib.regs_eq (by decide)).trans (by wram_simp [x2, hpost.regs_argV])
  -- Step 4: output `outV ← argV` and reconstruct `AllocRep` and potential bound.
  refine WP.bounded ((he_fib.rename f42_injective).bounded hb2) ?_
  wram_exec *
  intro hby
  have hreg_y3 := regs_set_of_inputReg (x := y_fib.extend f42 x2) (r := outV) (by decide) h.val
  have hmod_x2 : Modifies (Block.mk base (space n_max)).footprint x.mem x2.mem :=
    hm1 ▸ Modifies.write_of_owns (owns_val_addr hh_lt) v
  refine ⟨?_, ?_, FibonacciHeap.modifies_block_trans hmod_x2 (modifies_of_fib hmod_fib), ?_⟩
  · wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hpost.alloc_eq, hh_lt, Fin.eta]
    rfl
  · simp only [PriorityQueue.MinPQ.stepAlloc, hpost.alloc_eq]
    refine AllocRep.supported hreg_y3 (fun _ _ => rfl) hby
      { bounded := (he_fib.rename f42_injective).bounded hb2
        fibInv := by
          dsimp only
          rw [Data.comap_extend f42_injective,
            PriorityQueue.MinPQ.toIndexed_update_some s.entries h u v]
          exact hinv_fib
        wellFormed := hpost.wellFormed
        regs_outerFrontier := by
          wram_simp [x2]
          regs_frame
        regs_freeBase := by
          wram_simp [x2]
          regs_frame
        regs_fresh := by wram_simp [x2, hpost.regs_fresh]
        regs_freeTop := by wram_simp [x2, hpost.regs_freeTop]
        entry_ok := fun {h' u' v'} hsh' => by
          rcases eq_or_ne h' h with rfl | hne
          · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hsh'
            obtain ⟨rfl, rfl⟩ := hsh'
            refine ⟨hu_lt, hv_lt, ?_⟩
            dsimp only [x2]
            mem_frame
          · simp only [Function.update_of_ne hne] at hsh'
            have := Fin.val_ne_of_ne hne
            refine (hrep.entry_ok hsh').of_mem_eq ?_
            dsimp only [x2]
            mem_frame
        mem_free := fun i hi => by
          have := hpost.mem_free i hi
          dsimp only [x2]
          mem_frame }
  · rw [potential_supported hreg_y3, potential_extend]
    have hpot2 : potential x2 = potential x := FibonacciHeap.potential_supported hreg2
    change t_fib + FibonacciHeap.potential y_fib ≤ 121 + potential x2 at hpot_fib
    omega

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
  have hmem_ge a (ha : base + FibonacciHeap.space n_max ≤ a) :
      (y_fib.extend f42 x).mem a = x.mem a :=
    hmod_fib a (notMem_fib_footprint_of_ge ha)
  have hwf' :=
    (PriorityQueue.MinPQ.stepAlloc_refines_spec (U := U) (V := V) hrep.wellFormed
      (.decreaseKey h u') ⟨u, v, hsh, hu'_le⟩).2
  refine ⟨y_fib.extend f42 x, t, he, rfl, ?_, modifies_of_fib hmod_fib, ?_⟩
  · simp only [PriorityQueue.MinPQ.stepAlloc, hsh] at hwf' ⊢
    exact
      { bounded := he.bounded hrep.bounded
        fibInv := by
          rw [Data.comap_extend f42_injective, PriorityQueue.MinPQ.toIndexed_update_some]
          exact hinv_fib
        wellFormed := hwf'
        regs_outerFrontier := by wram_simp [hrep.regs_outerFrontier]
        regs_freeBase := by wram_simp [hrep.regs_freeBase]
        regs_fresh := by wram_simp [hrep.regs_fresh]
        regs_freeTop := by wram_simp [hrep.regs_freeTop]
        entry_ok := fun {h' u₁ v₁} hsh' => by
          rcases eq_or_ne h' h with rfl | hne
          · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hsh'
            obtain ⟨rfl, rfl⟩ := hsh'
            exact ⟨hu'_lt, he_old.val_lt, (hmem_ge _ (Nat.le_add_right _ _)).trans he_old.mem_val⟩
          · simp only [Function.update_of_ne hne] at hsh'
            exact (hrep.entry_ok hsh').of_mem_eq (hmem_ge _ (Nat.le_add_right _ _))
        mem_free := fun i hi => (hmem_ge _ (by omega)).trans (hrep.mem_free i hi) }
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
  have hfr := hrep.regs_outerFrontier
  have hfb := hrep.regs_freeBase
  have hfresh := hrep.regs_fresh
  have htop := hrep.regs_freeTop
  obtain ⟨hwf_le, _, _, _, hwf_sum⟩ := hrep.wellFormed
  have hh_lt := h.isLt
  have hsz_pos : 1 ≤ PriorityQueue.MinPQ.size s.entries :=
    Finset.card_pos.mpr ⟨h, PriorityQueue.MinPQ.mem_dom_iff.mpr ⟨u, v, hsh⟩⟩
  have hfl_lt : s.freeList.length < n_max := by omega
  have hmem1_ge a (ha : base + FibonacciHeap.space n_max ≤ a) : y_fib.mem a = x.mem a :=
    hmod_fib a (notMem_fib_footprint_of_ge ha)
  have hm_v : y_fib.mem (base + FibonacciHeap.space n_max + h.val) = v :=
    (hmem1_ge _ (Nat.le_add_right _ _)).trans (hrep.entry_ok hsh).mem_val
  have hwf' :=
    (PriorityQueue.MinPQ.stepAlloc_refines_spec (U := U) (V := V)
      hrep.wellFormed .extractMin trivial).2
  have hbase_fib := fibBaseRegs hinv_fib
  -- Execute the non-empty branch reading `val[h]` and pushing `h` onto `freeStack`.
  refine WP.bounded hb1 ?_
  wram_exec * [hbase_fib.regs_zeroP, hbase_fib.regs_oneP,
    hbase_fib.regs_frontierReg, hm_v, hfl_ne]
  intro hby
  set x1 := y_fib.extend f42 x
  have hreg_fib : ∀ j : Fin rFib, FibonacciHeap.inputReg j = false →
      (((((x1.set s0 (base + FibonacciHeap.space n_max + h.val)).set outValReg v).set s0
        (base + FibonacciHeap.space n_max + n_max + s.freeList.length)).write
        (base + FibonacciHeap.space n_max + n_max + s.freeList.length) h.val).set
        freeTopReg (s.freeList.length + 1)).regs (f42 j) = (x1.comap f42).regs j := fun j hj => by
    have hj_in := inputReg_f42_of_false j hj
    have h1 : f42 j ≠ freeTopReg := fun e => freeTopReg_notMem_range ⟨j, e⟩
    have h2 : f42 j ≠ s0 := fun e => Bool.noConfusion (e ▸ hj_in)
    have h3 : f42 j ≠ outValReg := fun e => outValReg_notMem_range ⟨j, e⟩
    wram_simp [x1, h1, h2, h3]
  have hmem_fib : ∀ a ∈ (Block.mk base (FibonacciHeap.space n_max)).footprint,
      Function.update y_fib.mem (base + FibonacciHeap.space n_max + n_max + s.freeList.length)
        h.val a = y_fib.mem a := by
    mem_frame
  -- Reconstruct `AllocRep` after removing `h` and pushing it onto `freeList`.
  simp only [PriorityQueue.MinPQ.stepAlloc, hfm'] at hwf' ⊢
  refine ⟨by omega, ?_, ?_,
    Modifies.write_of_owns (owns_free_addr (base := base) hfl_lt) h.val, ?_⟩
  · wram_simp [x1, decode, hfl_ne, hov_eq, hok_eq, hh_lt, Fin.eta]
    rfl
  · exact
      { bounded := hby
        fibInv := FibonacciHeap.FibInv.supported hreg_fib hmem_fib (hby.comap f42) (by
          dsimp only
          rw [Data.comap_extend f42_injective, PriorityQueue.MinPQ.toIndexed_update_none]
          exact hinv_fib)
        wellFormed := hwf'
        regs_outerFrontier := by wram_simp [x1, hfr]
        regs_freeBase := by wram_simp [x1, hfb]
        regs_fresh := by wram_simp [x1, hfresh]
        regs_freeTop := by wram_simp [List.length_cons]
        entry_ok := fun {h' u' v'} hsh' => by
          rcases eq_or_ne h' h with rfl | hne
          · simp only [Function.update_self, reduceCtorEq] at hsh'
          · simp only [Function.update_of_ne hne] at hsh'
            have := h'.isLt
            refine (hrep.entry_ok hsh').of_mem_eq ?_
            dsimp only [x1]
            mem_frame
        mem_free := by
          rintro (_ | j) hi
          · wram_simp [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
          · simp only [List.length_cons] at hi
            have hm' := hrep.mem_free j (by omega)
            rw [freeStack_idx_cons, List.getElem_cons_succ]
            dsimp only [x1]
            mem_frame }
  · unfold potential
    rw [FibonacciHeap.potential_supported hreg_fib, Data.comap_extend f42_injective]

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
    have hfl0 : y_fib.regs FibonacciHeap.outFlag = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hdec_fib
      by_cases hlt : y_fib.regs FibonacciHeap.outV < n_max <;>
        simp only [hlt, ↓reduceDIte] at hdec_fib <;> nomatch hdec_fib
    have hbase_fib := fibBaseRegs hinv_fib
    refine WP.bounded hb1 ?_
    wram_exec * [hbase_fib.regs_zeroP, hfl0]
    intro hby
    have hreg_y := regs_set_of_inputReg (x := y_fib.extend f42 x) (r := s0) (by decide) 0
    have hfm' : PriorityQueue.MinPQ.findMin s.entries = none := by
      simp only [PriorityQueue.MinPQ.findMin, hfm]
    refine ⟨?_, ?_, modifies_of_fib hmod_fib, ?_⟩
    · wram_simp [decode, PriorityQueue.MinPQ.stepAlloc, hfm', hfl0]
      rfl
    · simp only [PriorityQueue.MinPQ.stepAlloc, hfm']
      exact (hrep.extend_unchanged hb1 hinv_fib hmod_fib).supported hreg_y (fun _ _ => rfl) hby
    · rw [potential_supported hreg_y, potential_extend]
      omega
  · obtain ⟨v, hsh, hfm', _⟩ := PriorityQueue.MinPQ.findMin_eq_some_of_indexed hfm
    simp only [PQCode.decode, FibonacciHeap.code, indexedMinPQSpec, IndexedMinPQ.step,
      StateTransitionSpec.stepFn, hfm] at hdec_fib hinv_fib
    have hfl_ne : y_fib.regs FibonacciHeap.outFlag ≠ 0 := by
      intro h0
      simp only [h0, ↓reduceIte] at hdec_fib
      nomatch hdec_fib
    simp only [hfl_ne, ↓reduceIte] at hdec_fib
    have hlt_ov : y_fib.regs FibonacciHeap.outV < n_max := by
      by_contra hge
      simp only [hge, ↓reduceDIte] at hdec_fib
      nomatch hdec_fib
    simp only [hlt_ov, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hdec_fib
    wram_call (extractMin_pushFree_wp hrep hinv_fib hmod_fib hsh hfm' hfl_ne hdec_fib.1
        hdec_fib.2 hb1)
      with y t2 ⟨ht2, hdec_y, hrep_y, hmod2, hpot_y⟩
    exact ⟨hdec_y, hrep_y, FibonacciHeap.modifies_block_trans (modifies_of_fib hmod_fib) hmod2,
      by omega⟩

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
