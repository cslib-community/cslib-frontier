/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.IdealCache
public import CslibFrontier.Computability.WordRAM.Trace

/-!
# Connecting Word-RAM memory transcripts to the external-memory and ideal-cache models

Every structured word-RAM execution `Cslib.WordRAM.TraceExec w c x y n ts` simultaneously records
the exact instruction count `n` (via `TraceExec.exec`, matching compiled flat-program execution)
and the exact sequence of memory probes `ts : List WordRAM.Probe` (`Probe.read` / `Probe.write`).

This module interprets `ts` in the `(M, B)` external-memory and ideal-cache models of
`CslibFrontier.Computability.ExternalMemory.Defs` and `IdealCache`:

* `probeAddr` extracts the accessed word address of a read or write probe.
* `traceBlocks B ts` maps each memory probe in `ts` to its block index `addr / B`.
* Every `TraceExec` simultaneously bounds external-memory I/Os by instruction count
  (`idealIOCost_traceBlocks_le_steps`, `lruIOCost_traceBlocks_le_steps`), composes subadditively
  across sequential traces (`idealIOCost_traceBlocks_append_le`), and obeys the
  Frigo–Leiserson–Prokop–Ramachandran `2×` ideal-cache bound
  (`lruIOCost_doubleMem_traceBlocks_empty_le`).
* `traceExec_loop_count` provides a reusable counting-loop rule for `TraceExec` tracking exact
  instruction counts and exact concatenated memory transcripts across iterations.

## Main definitions

* `Cslib.ExternalMemory.probeAddr`: accessed word address of a `WordRAM.Probe`.
* `Cslib.ExternalMemory.traceBlocks`: sequence of block indices `addr / B` accessed by a
  `WordRAM` memory transcript.

## Main results

* `Cslib.ExternalMemory.idealIOCost_traceBlocks_le_steps`,
  `Cslib.ExternalMemory.lruIOCost_traceBlocks_le_steps`: external-memory I/Os of a `TraceExec` run
  never exceed its Word-RAM instruction count.
* `Cslib.ExternalMemory.idealIOCost_traceBlocks_append_le`: subadditive I/O composition across
  concatenated transcripts.
* `Cslib.ExternalMemory.lruIOCost_doubleMem_traceBlocks_empty_le`: FLPR ideal-cache bound on any
  Word-RAM memory transcript.
* `Cslib.ExternalMemory.traceExec_loop_count`: exact-time and exact-transcript counting-loop rule
  for `WordRAM.TraceExec`.

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988]
* [M. Frigo, C. E. Leiserson, H. Prokop, and S. Ramachandran, *Cache-Oblivious
  Algorithms*][FrigoLeisersonProkopRamachandran1999]
-/

public section

namespace Cslib.ExternalMemory

open Cslib.DataStructure.Paging Cslib.WordRAM

/-- Word address accessed by a `WordRAM.Probe` (whether a load or a store). -/
@[expose] def probeAddr : Probe → ℕ
  | .read a _ => a
  | .write a _ => a

@[simp] theorem probeAddr_read (a v : ℕ) : probeAddr (.read a v) = a := rfl
@[simp] theorem probeAddr_write (a v : ℕ) : probeAddr (.write a v) = a := rfl

/-- Sequence of block indices (`addr / blockSize`) accessed by a `WordRAM` memory transcript. -/
@[expose] def traceBlocks (blockSize : ℕ) (ts : List Probe) : List ℕ :=
  ts.map fun p => blockOf blockSize (probeAddr p)

@[simp] theorem traceBlocks_nil (blockSize : ℕ) : traceBlocks blockSize [] = [] := rfl

@[simp] theorem traceBlocks_cons (blockSize : ℕ) (p : Probe) (ts : List Probe) :
    traceBlocks blockSize (p :: ts) =
      blockOf blockSize (probeAddr p) :: traceBlocks blockSize ts := rfl

@[simp] theorem traceBlocks_append (blockSize : ℕ) (ts us : List Probe) :
    traceBlocks blockSize (ts ++ us) =
      traceBlocks blockSize ts ++ traceBlocks blockSize us :=
  List.map_append

@[simp] theorem length_traceBlocks (blockSize : ℕ) (ts : List Probe) :
    (traceBlocks blockSize ts).length = ts.length :=
  List.length_map _

/-- Ideal-cache I/O cost of a Word-RAM execution transcript never exceeds its instruction count. -/
theorem idealIOCost_traceBlocks_le_steps {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts) (P : Params) {s₀ : Finset ℕ}
    (hs₀ : ValidCache P.cacheBlocks s₀) :
    idealIOCost P s₀ (traceBlocks P.blockSize ts) ≤ n :=
  (idealIOCost_le_length P hs₀ _).trans ((length_traceBlocks P.blockSize ts).le.trans h.length_le)

/-- LRU I/O cost of a Word-RAM execution transcript never exceeds its instruction count. -/
theorem lruIOCost_traceBlocks_le_steps {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts) (P : Params) (s₀ : Finset ℕ) :
    lruIOCost P s₀ (traceBlocks P.blockSize ts) ≤ n :=
  (lruIOCost_le_length P s₀ _).trans ((length_traceBlocks P.blockSize ts).le.trans h.length_le)

/-- Sequential Word-RAM transcripts compose subadditively in the ideal-cache model. -/
theorem idealIOCost_traceBlocks_append_le (P : Params) {s₀ : Finset ℕ}
    (hs₀ : ValidCache P.cacheBlocks s₀) (ts us : List Probe) :
    idealIOCost P s₀ (traceBlocks P.blockSize (ts ++ us)) ≤
      idealIOCost P s₀ (traceBlocks P.blockSize ts) +
        idealIOCost P ∅ (traceBlocks P.blockSize us) := by
  rw [traceBlocks_append]
  exact idealIOCost_append_le P hs₀ _ _

/-- Frigo–Leiserson–Prokop–Ramachandran ideal-cache bound applied to any Word-RAM memory
transcript: LRU with doubled fast memory `(2 * M, B)` incurs at most twice the ideal-cache I/Os
at `(M, B)`. -/
theorem lruIOCost_doubleMem_traceBlocks_empty_le (P : Params) (ts : List Probe) :
    lruIOCost P.doubleMem ∅ (traceBlocks P.blockSize ts) ≤
      2 * idealIOCost P ∅ (traceBlocks P.blockSize ts) :=
  lruIOCost_doubleMem_empty_le P (traceBlocks P.blockSize ts)

/-! ### Exact-transcript counting-loop rule for `WordRAM.TraceExec` -/

private theorem traceExec_loop_count_aux {B : Basis} {r w N T : ℕ} {index limit : Fin r}
    {body : Code B r} (I : ℕ → Data r → Prop) (traceAt : ℕ → List Probe)
    (hlimit : ∀ y, I (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, I (y.regs index) y → y.regs index < N →
      ∃ z, TraceExec w body y z T (traceAt (y.regs index)) ∧
        I (y.regs index + 1) z ∧ z.regs index = y.regs index + 1) :
    ∀ (m : ℕ) {x : Data r}, x.regs index ≤ N → N - x.regs index = m → I (x.regs index) x →
      ∃ y, TraceExec w (.loop (.lt index limit) body) x y (m * (T + 2) + 2)
          ((List.range m).flatMap fun d => traceAt (x.regs index + d)) ∧
        I N y ∧ y.regs index = N
  | 0, x, hle, hdiff, hx => by
    have heq : x.regs index = N := by omega
    have hnot : ¬ (Cond.lt index limit).Holds x := by
      simp only [Cond.holds_lt, hlimit x hx, heq, lt_irrefl, not_false_eq_true]
    exact ⟨x, by simpa only [Nat.zero_mul, Nat.zero_add, List.range_zero, List.flatMap_nil] using
      TraceExec.loop_exit (w := w) (body := body) hnot, heq ▸ hx, heq⟩
  | m + 1, x, hle, hdiff, hx => by
    have hlt : x.regs index < N := by omega
    have hcond : (Cond.lt index limit).Holds x := by
      simp only [Cond.holds_lt, hlimit x hx, hlt]
    obtain ⟨z, hzb, hIz, hzidx⟩ := hbody x hx hlt
    have hIz' : I (z.regs index) z := hzidx ▸ hIz
    obtain ⟨y, hy, hIy, hyidx⟩ :=
      traceExec_loop_count_aux I traceAt hlimit hbody m (by omega) (by omega) hIz'
    refine ⟨y, ?_, hIy, hyidx⟩
    have hstep := TraceExec.loop_iter hcond hzb hy
    have htime : T + (m * (T + 2) + 2) + 2 = (m + 1) * (T + 2) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have htrace : traceAt (x.regs index) ++
        ((List.range m).flatMap fun d => traceAt (z.regs index + d)) =
        (List.range (m + 1)).flatMap fun d => traceAt (x.regs index + d) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
      congr 1
      refine List.flatMap_congr fun d _ => ?_
      simp only [hzidx, Nat.add_assoc, Nat.add_comm 1 d]
    rw [htime, htrace] at hstep
    exact hstep

/-- Execute a counting loop `while index < limit do body` under `TraceExec`, certifying both the
exact instruction count `(N - x.regs index) * (T + 2) + 2` and the exact concatenated memory
transcript across iterations `j = x.regs index, …, N - 1`. -/
theorem traceExec_loop_count {B : Basis} {r w N T : ℕ} {index limit : Fin r}
    {body : Code B r} (I : ℕ → Data r → Prop) (traceAt : ℕ → List Probe)
    (hlimit : ∀ y, I (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, I (y.regs index) y → y.regs index < N →
      ∃ z, TraceExec w body y z T (traceAt (y.regs index)) ∧
        I (y.regs index + 1) z ∧ z.regs index = y.regs index + 1)
    {x : Data r} (hle : x.regs index ≤ N) (hx : I (x.regs index) x) :
    ∃ y, TraceExec w (.loop (.lt index limit) body) x y
        ((N - x.regs index) * (T + 2) + 2)
        ((List.range (N - x.regs index)).flatMap fun d => traceAt (x.regs index + d)) ∧
      I N y ∧ y.regs index = N :=
  traceExec_loop_count_aux I traceAt hlimit hbody (N - x.regs index) hle rfl hx

end Cslib.ExternalMemory
