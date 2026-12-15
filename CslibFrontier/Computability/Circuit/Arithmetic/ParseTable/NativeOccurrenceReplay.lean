/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorExponentCheck
public import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Replay a physical tape of heterogeneous compressor occurrences

One fixed row actor reads a tagged register frame and adds its selected
scalar labels to the common bank. The supervisor combines the native verdicts,
charges every loaded word and preserves the protected image on every visit.

## Main definitions

* `Actor` and `Row` describe one visit. `Runs` specifies the actor at a `Layout`.
* `initial` and `code` implement the supervisor. `count` and `ticks` summarize the tape.

## Main results

* `exec` combines the row verdicts, counter updates and protected memory guarantee.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

open Cslib.WordRAM

/-- The fixed native row code and register that reports its acceptance. -/
structure Actor (r : ℕ) where
  /-- The static row interpreter, including its runtime dispatch if needed. -/
  code : Code .exact r
  /-- The one-bit admission output of that interpreter. -/
  verdict : Fin r

/-- The packed arguments of one occurrence and its exact selected labels. -/
structure Row (r k : ℕ) where
  /-- The literal words to be loaded into the row actor's registers. -/
  words : Fin r → ℕ
  /-- Runtime cost charged for this actual row. -/
  clock : ℕ
  /-- Number of copies for an admitted row. -/
  copies : ℕ
  /-- The actual list of globally numbered accepted parameters. -/
  selected : Option (Fin copies → Fin k)

variable {r k : ℕ}

/-- Exact increment of one shared counter on the given row. -/
@[expose] def Row.count (row : Row r k) (j : Fin k) : ℕ :=
  row.selected.elim 0 (fun labels => Cslib.Circuits.Frontier.SixPartyLayout.exponent labels j)

/-- A coordinate count is at most the row's number of copies. -/
theorem Row.count_le (row : Row r k) (j : Fin k) : row.count j ≤ row.copies := by
  unfold Row.count
  cases row.selected with
  | none => exact Nat.zero_le _
  | some labels => exact Cslib.Circuits.Frontier.SixPartyLayout.exponent_le labels j

/-- Start of the register tape, end of the immutable prefix and shared counter base. -/
structure Layout where
  /-- First address of the physical register frames. -/
  frames : ℕ
  /-- Exclusive end of all protected inputs. -/
  inputsEnd : ℕ
  /-- First global counter address. -/
  counters : ℕ

/-- A concrete row uses its loaded registers and current protected memory. -/
@[expose] def Runs (A : Actor r) (L : Layout) (w : ℕ) (row : Row r k) (mem : ℕ → ℕ) : Prop :=
  ∃ y, ExecWithin w A.code ⟨row.words, mem⟩ y row.clock ∧
    y.regs A.verdict = row.selected.isSome.toNat ∧
    (∀ j : Fin k, y.mem (L.counters + j.val) = mem (L.counters + j.val) + row.count j) ∧
    ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a

/-- Exact total scalar multiplicity over the scheduled occurrences. -/
@[expose] def count (xs : List (Row r k)) (j : Fin k) : ℕ :=
  (xs.map fun o => o.count j).sum

/-- Clock for the entire runtime scan, including the frame load and loop control. -/
def ticks (xs : List (Row r k)) : ℕ :=
  (xs.map fun o => o.clock + (2 * r + 5)).sum + 2

/-- Each visit pays for the actor, the register load and loop control. -/
theorem ticks_eq (xs : List (Row r k)) :
    ticks xs = (xs.map fun o => o.clock + (2 * r + 5)).sum + 2 := by rfl

private abbrev bank : Fin r → Fin (r + 5) := Fin.castAdd 5
private abbrev cursor : Fin (r + 5) := Fin.natAdd r (0 : Fin 5)
private abbrev remaining : Fin (r + 5) := Fin.natAdd r (1 : Fin 5)

/-- The running conjunction of the visited rows' literal admission bits. -/
abbrev verdict : Fin (r + 5) := Fin.natAdd r (2 : Fin 5)

private abbrev zero : Fin (r + 5) := Fin.natAdd r (3 : Fin 5)
private abbrev one : Fin (r + 5) := Fin.natAdd r (4 : Fin 5)

private def close (A : Actor r) : Code .exact (r + 5) :=
  .seq (.op (.exactBin .mul verdict verdict (bank A.verdict)))
    (.op (.exactBin .sub remaining remaining one))

private def step (A : Actor r) : Code .exact (r + 5) :=
  .seq (RegisterLoad.code cursor one bank) (.seq (A.code.rename bank) (close A))

/-- The same machine visits the physical frames of all admitted row types. -/
def code (A : Actor r) : Code .exact (r + 5) := .loop (.lt zero remaining) (step A)

/-- The row arguments are loaded from memory at runtime, one frame per iteration. -/
@[expose] def initial (frames length : ℕ) (mem : ℕ → ℕ) : Data (r + 5) :=
  ⟨fun j => Fin.addCases (fun _ : Fin r => 0) ![frames, length, 1, 0, 1] j, mem⟩

private theorem bank_separate (i : Fin r) (j : Fin (r + 5)) (hj : r ≤ j.val) : bank i ≠ j := by
  intro h
  have hv : i.val = j.val := congrArg Fin.val h
  have := i.isLt
  omega

private def closed (A : Actor r) (x : Data (r + 5)) : Data (r + 5) :=
  (x.set verdict (x.regs verdict * x.regs (bank A.verdict))).set
    remaining (x.regs remaining - 1)

private theorem close_exec {w : ℕ} (A : Actor r) (x : Data (r + 5)) (hone : x.regs one = 1)
    (hPos : 0 < x.regs remaining) (hFits : Fits w (x.regs remaining - 1))
    (hProduct : Fits w (x.regs verdict * x.regs (bank A.verdict))) :
    ExecWithin w (close A) x (closed A x) 2 := by
  refine WP.execWithin ?_
  wram_exec [close, closed, hone, hPos, hFits, hProduct]
  rfl

private theorem step_exec {w k : ℕ} (A : Actor r) (L : Layout) (row : Row r k)
    (x : Data (r + 5)) (run : Runs A L w row x.mem)
    (hRow : ∀ i : Fin r, x.mem (x.regs cursor + i.val) = row.words i)
    (hRoom : Fits w (x.regs cursor + r)) (hone : x.regs one = 1)
    (hPos : 0 < x.regs remaining) (hRem : Fits w (x.regs remaining))
    (hBit : x.regs verdict ≤ 1) :
    ∃ y, ExecWithin w (step A) x y (row.clock + (2 * r + 3)) ∧
      y.regs cursor = x.regs cursor + r ∧ y.regs remaining = x.regs remaining - 1 ∧
      y.regs one = 1 ∧ y.regs zero = x.regs zero ∧
      y.regs verdict = x.regs verdict * row.selected.isSome.toNat ∧
      (∀ j : Fin k, y.mem (L.counters + j.val) =
        x.mem (L.counters + j.val) + row.count j) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = x.mem a := by
  have inj := Fin.castAdd_injective r 5
  obtain ⟨a, ha, hm, hPointer, hLoaded, hKeeps⟩ := RegisterLoad.exec cursor one bank x inj
    (fun i => bank_separate i cursor (by exact Nat.le_add_right ..))
    (fun i => bank_separate i one (by exact Nat.le_add_right ..))
    (by simp [cursor, one]) hone hRoom
  have hView : a.comap bank = ⟨row.words, x.mem⟩ := by
    apply Data.ext
    · funext i
      exact (hLoaded i).trans (hRow i)
    · exact hm
  obtain ⟨b, hb, hAdmit, hTally, hFrame⟩ := run
  have hb' : ExecWithin w A.code (a.comap bank) b (row.clock) := by
    rw [hView]
    exact hb
  let z := b.extend bank a
  let y := closed A z
  have hRun : ExecWithin w (A.code.rename bank) a z (row.clock) :=
    ExecWithin.rename inj hb'
  have hExitBit : z.regs (bank A.verdict) = row.selected.isSome.toNat := by
    exact (Data.extend_regs_of_eq inj b a _ _ rfl).trans hAdmit
  have hKeep (j : Fin (r + 5)) (hj : r ≤ j.val) (hne : j ≠ cursor) :
      z.regs j = x.regs j :=
    (Data.extend_regs_of_forall_ne b a j (fun i => bank_separate i j hj)).trans
      (hKeeps j hne (fun i => bank_separate i j hj))
  have hPtr : z.regs cursor = x.regs cursor + r :=
    (Data.extend_regs_of_forall_ne b a _ (fun i =>
      bank_separate i cursor (by exact Nat.le_add_right ..))).trans hPointer
  have keep (j : Fin 5) (h : j ≠ 0) : z.regs (Fin.natAdd r j) = x.regs (Fin.natAdd r j) :=
    hKeep _ (Nat.le_add_right ..) (fun eq => h ((Fin.natAdd_injective 5 r) eq))
  have hRemaining := keep 1 (by decide)
  have hOne := keep 4 (by decide)
  have hZero := keep 3 (by decide)
  have hVerdict := keep 2 (by decide)
  have hFitProduct : Fits w (z.regs verdict * z.regs (bank A.verdict)) := by
    have hLe : row.selected.isSome.toNat ≤ 1 := by cases row.selected.isSome <;> decide
    have hfit : Fits w 1 := hRoom.of_le (A.verdict.pos.trans_le (Nat.le_add_left ..))
    rw [hVerdict, hExitBit]
    exact hfit.of_le (Nat.mul_le_mul hBit hLe)
  have hClose := close_exec A z (hOne.trans hone) (by rwa [hRemaining])
    (by rw [hRemaining]; exact hRem.of_le (Nat.sub_le _ _)) hFitProduct
  refine ⟨y, (ha.seq (hRun.seq hClose)).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by wram_simp [y, closed, hPtr])
  · exact (by wram_simp [y, closed, hRemaining])
  · exact (by wram_simp [y, closed, hOne, hone])
  · exact (by wram_simp [y, closed, hZero])
  · exact (by wram_simp [y, closed, hVerdict, hExitBit])
  · exact hTally
  · exact hFrame

private theorem run {w k : ℕ} (A : Actor r) (L : Layout) (xs : List (Row r k))
    (x : Data (r + 5)) (hPointer : x.regs cursor = L.frames)
    (hCount : x.regs remaining = xs.length) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hBit : x.regs verdict ≤ 1) (hOrder : L.inputsEnd ≤ L.counters)
    (hEnd : Fits w (L.counters + k)) (hFrames : L.frames + r * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, ∀ m, (∀ a < L.inputsEnd, m a = x.mem a) →
      (∀ j : Fin k, Fits w (m (L.counters + j.val) + o.copies)) → Runs A L w o m)
    (hWords : ∀ (i : Fin xs.length) (j : Fin r),
      x.mem (L.frames + r * i.val + j.val) = xs[i.val].words j)
    (hCap : ∀ e : Fin k,
      Fits w (x.mem (L.counters + e.val) + (xs.map Row.copies).sum)) :
    ∃ y, ExecWithin w (code A) x y (ticks xs) ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ x.regs verdict = 1 ∧ ∀ o ∈ xs, o.selected.isSome) ∧
      (∀ e : Fin k, y.mem (L.counters + e.val) =
        x.mem (L.counters + e.val) + count xs e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = x.mem a := by
  induction xs generalizing L x with
  | nil =>
    have hStop : ¬(Cond.lt zero remaining).Holds x := by
      change ¬x.regs zero < x.regs remaining
      simp only [hCount, hzero, List.length_nil, Nat.lt_irrefl, not_false_eq_true]
    exact ⟨x, ExecWithin.loop_exit hStop, hBit, by simp, by simp [count], fun _ _ => rfl⟩
  | cons o xs ih =>
    have hSize := List.length_cons (a := o) (as := xs)
    have hp : 0 < x.regs remaining := by rw [hCount, hSize]; omega
    have hGo : (Cond.lt zero remaining).Holds x := by
      change x.regs zero < x.regs remaining
      rwa [hzero]
    have hRead (j : Fin r) :
        x.mem (x.regs cursor + j.val) = o.words j := by
      rw [hPointer]
      exact hWords 0 j
    have hRoom : Fits w (x.regs cursor + r) := by
      have hMul : r ≤ r * (o :: xs).length := by
        rw [hSize, Nat.mul_succ]
        exact Nat.le_add_left ..
      rw [hPointer]
      exact hEnd.of_le (((Nat.add_le_add_left hMul _).trans hFrames).trans
        (hOrder.trans (Nat.le_add_right ..)))
    have hLeft : Fits w (x.regs remaining) := by
      have hMul : (o :: xs).length ≤ r * (o :: xs).length :=
        Nat.le_mul_of_pos_left _ A.verdict.pos
      rw [hCount]
      exact hEnd.of_le (hMul.trans ((Nat.le_add_left ..).trans
        (hFrames.trans (hOrder.trans (Nat.le_add_right ..)))))
    have hLocalCap (e : Fin k) :
        Fits w (x.mem (L.counters + e.val) + o.copies) := by
      apply (hCap e).of_le
      simp only [List.map_cons, List.sum_cons]
      omega
    obtain ⟨z, hz, hNext, hRem, hOne, hZero, hVerdict, hAdd, hFrame⟩ :=
      step_exec A L o x (hReady o List.mem_cons_self x.mem (fun _ _ => rfl) hLocalCap)
        hRead hRoom hone hp hLeft hBit
    let L' := { L with frames := L.frames + r }
    have hStart : z.regs cursor = L'.frames := hNext.trans (by rw [hPointer])
    have hLength : z.regs remaining = xs.length := by omega
    have hBit' : z.regs verdict ≤ 1 := by
      have hLocal : o.selected.isSome.toNat ≤ 1 := by
        cases o.selected.isSome <;> decide
      rw [hVerdict]
      exact Nat.mul_le_mul hBit hLocal
    have hTailFit : L'.frames + r * xs.length ≤ L'.inputsEnd := by
      dsimp only [L']
      rw [hSize, Nat.mul_succ] at hFrames
      omega
    have hTailReady (o' : Row r k) (h : o' ∈ xs) (m : ℕ → ℕ)
        (hm : ∀ a < L'.inputsEnd, m a = z.mem a)
        (cap : ∀ j : Fin k, Fits w (m (L'.counters + j.val) + o'.copies)) :
        Runs A L' w o' m :=
      hReady o' (List.mem_cons_of_mem _ h) m
        (fun a ha => (hm a ha).trans (hFrame a (Or.inl ha))) cap
    have hTailWord (i : Fin xs.length) (j : Fin r) :
        z.mem (L'.frames + r * i.val + j.val) = xs[i.val].words j := by
      have hi := i.isLt
      have hr := j.isLt
      have hSafe : L'.frames + r * i.val + j.val < L.inputsEnd := by
        dsimp only [L'] at *
        rw [hSize, Nat.mul_succ] at hFrames
        have width := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at width
        omega
      rw [hFrame _ (Or.inl hSafe)]
      have hh := hWords ⟨i.val + 1, by omega⟩ j
      rw [List.getElem_cons_succ] at hh
      have he : L'.frames + r * i.val + j.val = L.frames + r * (i.val + 1) + j.val := by
        dsimp only [L']
        rw [Nat.mul_succ]
        ac_rfl
      exact (congrArg x.mem he).trans hh
    have hTailCap (e : Fin k) :
        Fits w (z.mem (L'.counters + e.val) + (xs.map Row.copies).sum) := by
      change Fits w (z.mem (L.counters + e.val) + (xs.map Row.copies).sum)
      rw [hAdd]
      have hLocal := o.count_le e
      apply (hCap e).of_le
      simp only [List.map_cons, List.sum_cons]
      omega
    obtain ⟨y, hy, hB, hAccept, hTotals, hOutside⟩ := ih L' z hStart hLength hOne
      (hZero.trans hzero) hBit' hOrder hEnd hTailFit hTailReady hTailWord hTailCap
    have hRun : ExecWithin w (code A) x y (ticks (o :: xs)) :=
      (ExecWithin.loop_iter hGo hz hy).mono (by
        simp only [ticks, List.map_cons, List.sum_cons]
        omega)
    refine ⟨y, hRun, hB, ?_, ?_, fun a ha => (hOutside a ha).trans (hFrame a ha)⟩
    · rw [hAccept, hVerdict]
      cases h : o.selected.isSome <;> simp [h]
    · intro e
      have hh := hTotals e
      change y.mem (L.counters + e.val) =
        z.mem (L.counters + e.val) + count xs e at hh
      rw [hh, hAdd]
      simp only [count, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Run the fixed supervisor over rows with different actual table shapes.
Every row shares the common bank and the protected input prefix. -/
theorem exec {w k : ℕ} (A : Actor r) (L : Layout) (xs : List (Row r k))
    (mem : ℕ → ℕ) (hOrder : L.inputsEnd ≤ L.counters)
    (hEnd : Fits w (L.counters + k)) (hFrames : L.frames + r * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, ∀ m, (∀ a < L.inputsEnd, m a = mem a) →
      (∀ j : Fin k, Fits w (m (L.counters + j.val) + o.copies)) → Runs A L w o m)
    (hWords : ∀ (i : Fin xs.length) (j : Fin r),
      mem (L.frames + r * i.val + j.val) = xs[i.val].words j)
    (hCap : ∀ e : Fin k, Fits w (mem (L.counters + e.val) + (xs.map Row.copies).sum)) :
    ∃ y, ExecWithin w (code A) (initial L.frames xs.length mem) y (ticks xs) ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o ∈ xs, o.selected.isSome) ∧
      (∀ e : Fin k, y.mem (L.counters + e.val) =
        mem (L.counters + e.val) + count xs e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  let x : Data (r + 5) := initial L.frames xs.length mem
  have hPtr : x.regs cursor = L.frames := by simp [x, initial, cursor]
  have hLength : x.regs remaining = xs.length := by simp [x, initial, remaining]
  have hOne : x.regs one = 1 := by simp [x, initial, one]
  have hZero : x.regs zero = 0 := by simp [x, initial, zero]
  have hBit : x.regs verdict = 1 := by simp [x, initial, verdict]
  obtain ⟨y, hy, hb, hv, hc, hm⟩ := run A L xs x hPtr hLength hOne hZero
    (hBit.symm ▸ le_rfl) hOrder hEnd hFrames hReady hWords hCap
  refine ⟨y, hy, hb, ?_, hc, hm⟩
  exact hv.trans (by rw [hBit]; simp)

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay
