/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Footprint
public import CslibFrontier.Computability.WordRAM.NondetTuring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.MapOp
import CslibFrontier.Computability.WordRAM.OfTuring.Space
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.WramOmega
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Time and Space on the Word RAM (`RAMTISP`), Snapshots, and `RAMBlockLang`

Formalizes supporting definitions and intermediate complexity infrastructure for simultaneous
deterministic time and write-footprint space on the canonical word RAM (`Cslib.WordRAM.RAMTISP`),
including sparse memory snapshots and their quasilinear verified decoder, the `TISP ⊆ RAMTISP`
embedding, the `PALINDROME` constant-space linear-time witness, and the guarded single-block
transition language `RAMBlockLang` with its complement in `RAMTISP` (imported by downstream
probabilistic and quantum time–space modules such as `TimeSpace.Quantum.Basic`,
`ArithmeticNepomnjascii.CRT`, and `TimeSpace.Quantum.VMWSimulation`).

## Main definitions

* `Cslib.WordRAM.RAMWriteEntry`, `Cslib.WordRAM.RAMSparseSnapshot`: sparse memory snapshots over a
  read-only input array, with canonical `enc_structure` encodings `encRAMWriteEntry` and
  `encRAMSparseSnapshot`.
* `Cslib.WordRAM.RunsInWriteSet`, `Cslib.WordRAM.ExecutesInWriteSpace`,
  `Cslib.WordRAM.Program.AnswersInTimeAndSpace`, `Cslib.WordRAM.RAMTISP`: simultaneous time and
  write-footprint space classes on the word RAM.
* `Cslib.WordRAM.palindromeLang`: binary palindrome language witnessing constant write space and
  linear time on `Basis.additive`.
* `Cslib.WordRAM.RAMBlockQuery`, `Cslib.WordRAM.RAMBlockLang`: guarded single-block transition
  language for additive word-RAM programs.

## Main results

* `Cslib.WordRAM.RAMTISP_subset_RAMTIME`, `Cslib.WordRAM.RAMTISP_mono`,
  `Cslib.WordRAM.RAMTISP_self_eq_RAMTIME`, `Cslib.WordRAM.compl_mem_RAMTISP`: structural closure
  properties of `RAMTISP`.
* `Cslib.WordRAM.TISP_subset_RAMTISP_additive`: every polynomial-space deterministic multi-tape TM
  decider embeds into `RAMTISP .additive` with the same asymptotic time and write-footprint space.
* `Cslib.WordRAM.palindrome_mem_RAMTISP_additive_linear_const`:
  `palindromeLang ∈ RAMTISP .additive encBits id (fun _ => 1)`.
* `Cslib.WordRAM.RAMTISP_polylog_subset_rpow`: polylogarithmic write space embeds into `n ^ δ`.
* `Cslib.WordRAM.runs_of_mem_RAMBlockLang`, `Cslib.WordRAM.mem_RAMBlockLang_of_honest`,
  `Cslib.WordRAM.ramBlockLang_compl_mem_RAMTISP`: soundness, completeness, and `RAMTISP` upper
  bound for `(RAMBlockLang p A_pow B_pow K_w)ᶜ`.
-/

public section

namespace Cslib.WordRAM

open Turing Turing.MultiTapeTM Cslib.Complexity

variable {B : Basis} {r : ℕ} {α : Type} {enc : α ↪ List Bool}

/-! ### 1. Sparse memory snapshots and encodings -/

/-- A single overwritten memory cell `(addr, val)` in a sparse word-RAM memory snapshot. -/
structure RAMWriteEntry where
  /-- Memory address written during execution. -/
  addr : ℕ
  /-- Word value stored at `addr`. -/
  val : ℕ
  deriving DecidableEq, Repr

/-- Framed binary pair encoding of `RAMWriteEntry`. -/
enc_structure encRAMWriteEntry : RAMWriteEntry where
  addr : encNat, val : encNat

/-- Sparse execution snapshot of a word-RAM program with `r` registers: program counter, register
file, and an explicit list of modified memory cells relative to the read-only input. -/
structure RAMSparseSnapshot (r : ℕ) where
  /-- Current program counter. -/
  pc : ℕ
  /-- Current register contents. -/
  regs : Fin r → ℕ
  /-- Overwritten memory entries relative to the initial input memory. -/
  writes : List RAMWriteEntry
  deriving DecidableEq

/-- Framed tuple encoding of `RAMSparseSnapshot r`. -/
enc_structure encRAMSparseSnapshot (r : ℕ) : RAMSparseSnapshot r where
  pc : encNat, regs : (encFinFn r encNat), writes : (encList encRAMWriteEntry)

namespace RAMSparseSnapshot

/-- Apply a list of memory write entries sequentially to a base memory function. -/
@[expose] def applyWrites (mem : ℕ → ℕ) : List RAMWriteEntry → ℕ → ℕ
  | [] => mem
  | e :: rest => applyWrites (Function.update mem e.addr e.val) rest

/-- Initial word-RAM memory for an input of total length `totalLen` whose nonzero prefix is `pref`
(with `mem[0] = totalLen`, `mem[j + 1] = pref.getD j 0`). -/
@[expose] def initMemOfPrefix (totalLen : ℕ) (pref : List ℕ) (a : ℕ) : ℕ :=
  match a with
  | 0 => totalLen
  | j + 1 => pref.getD j 0

/-- Reconstruct a full flat `State r` from a sparse snapshot over an input prefix and total
length. -/
@[expose] def toStatePref (totalLen : ℕ) (pref : List ℕ) (snap : RAMSparseSnapshot r) :
    State r :=
  ⟨snap.pc, ⟨snap.regs, applyWrites (initMemOfPrefix totalLen pref) snap.writes⟩⟩

/-- Reconstruct a full flat `State r` from a sparse snapshot over an explicit `input : List ℕ`. -/
@[expose] def toState (input : List ℕ) (snap : RAMSparseSnapshot r) : State r :=
  snap.toStatePref input.length input

/-- Finite set of addresses listed in a sparse snapshot. -/
@[expose] def addrSet (snap : RAMSparseSnapshot r) : Finset ℕ :=
  (snap.writes.map RAMWriteEntry.addr).toFinset

/-- Boolean check that write entries have strictly increasing addresses. -/
@[expose] def writesStrictlySorted : List RAMWriteEntry → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => decide (e₁.addr < e₂.addr) && writesStrictlySorted (e₂ :: rest)

/-- Well-formedness of a sparse snapshot at word width `w`: all register values, written addresses,
and written values fit in `w` bits, and write addresses are strictly increasing. -/
@[expose] def WellFormed (w : ℕ) (snap : RAMSparseSnapshot r) : Prop :=
  (∀ i : Fin r, Fits w (snap.regs i)) ∧
    writesStrictlySorted snap.writes = true ∧
    ∀ e ∈ snap.writes, Fits w e.addr ∧ Fits w e.val

/-- The canonical initial sparse snapshot (`pc = 0`, all registers `0`, empty write list). -/
@[expose] def init (r : ℕ) : RAMSparseSnapshot r :=
  ⟨0, fun _ => 0, []⟩

end RAMSparseSnapshot

/-! ### 2. Write-footprint space semantics and `RAMTISP` -/

/-- `RunsInWriteSet w p W s t n`: running `p` at word size `w` leads from `s` to `t` in `n`
continuing steps, and every memory store along the run writes to an address in `W`. -/
inductive RunsInWriteSet (w : ℕ) (p : Program B r) (W : Finset ℕ) :
    State r → State r → ℕ → Prop where
  /-- Zero continuing steps write no memory cells. -/
  | refl (s : State r) : RunsInWriteSet w p W s s 0
  /-- Appending one continuing step whose write footprint lies in `W`. -/
  | tail {s u t : State r} {n : ℕ} :
      RunsInWriteSet w p W s u n → Next w p u t → Probe.writes (probes p u) ⊆ W →
      RunsInWriteSet w p W s t (n + 1)

/-- `ExecutesInWriteSpace w p W s v n`: running `p` at word size `w` from `s` halts with output
`v` after `n` instructions (including the final `halt`), and every store along the run targets an
address in `W`. -/
@[expose] def ExecutesInWriteSpace (w : ℕ) (p : Program B r) (W : Finset ℕ) (s : State r)
    (v n : ℕ) : Prop :=
  ∃ t m, RunsInWriteSet w p W s t m ∧ step w p t = .halt v ∧ n = m + 1

/-- `p.AnswersInTimeAndSpace w input b time space`: run at word size `w` on `input`, the program
`p` halts after at most `time` instructions with output `1` iff `b` holds (`0` otherwise), writing
to at most `space` distinct memory addresses. -/
@[expose] def Program.AnswersInTimeAndSpace (p : Program B r) (w : ℕ) (input : List ℕ)
    (b : Prop) (time space : ℕ) : Prop :=
  ∃ v n W, ExecutesInWriteSpace w p W (.init input) v n ∧ n ≤ time ∧ W.card ≤ space ∧
    v ≤ 1 ∧ (v = 1 ↔ b)

/-- One fixed program decides `A` simultaneously within `time` instructions and `space` written
memory words at every admitted fitting word width. -/
@[expose] def Program.DecidesInTimeAndSpace (p : Program B r) (encode : ℕ → α → List ℕ)
    (A : Set α) (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a w, allowed a w → InputFits w (encode w a) →
    p.AnswersInTimeAndSpace w (encode w a) (a ∈ A) (time a w) (space a w)

/-- Uniform simultaneous time-and-space decision by one fixed program over basis `B`. -/
@[expose] def UniformDecidableInTimeAndSpace (B : Basis) (A : Set α) (encode : ℕ → α → List ℕ)
    (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∃ r, ∃ p : Program B r,
    p.DecidesInTimeAndSpace encode A time space allowed ∧ InputAdmissible encode allowed

/-- Uniform simultaneous time-and-space decision under the logarithmic word-size threshold
`w ≥ logWidth k (size a)` for a constant `k > 0`. -/
@[expose] def UniformDecidableInTimeAndSpaceLogWord (B : Basis) (A : Set α)
    (encode : ℕ → α → List ℕ) (size : α → ℕ) (time space : α → ℕ → ℕ) : Prop :=
  ∃ k, 0 < k ∧
    UniformDecidableInTimeAndSpace B A encode time space (fun a w => logWidth k (size a) ≤ w)

/-- **Simultaneous deterministic time and write-footprint space on the word RAM.** The problems
decided by one fixed program over basis `B` within `c * t n + c` instructions and writing to at
most `c * s n + c` distinct memory words, on instances whose encoding under `enc` has length `n`,
at every word size `w ≥ logWidth k n` for some `k > 0`. -/
@[expose] def RAMTISP (B : Basis) (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c, UniformDecidableInTimeAndSpaceLogWord B A (fun _ a => (enc a).map Bool.toNat)
    (fun a => (enc a).length) (fun a _ => c * t (enc a).length + c)
    (fun a _ => c * s (enc a).length + c)}

/-! ### 3. Structural properties, `TISP` embedding, and `PALINDROME` witness -/

section StructuralHelpers

/-- A run inside write set `W` is a canonical `WordRAM.Runs`. -/
theorem RunsInWriteSet.runs {w n : ℕ} {p : Program B r} {W : Finset ℕ} {s t : State r}
    (h : RunsInWriteSet w p W s t n) : Runs w p s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep _ ih => exact ih.tail _ _ _ _ hstep

/-- Monotonicity of `RunsInWriteSet` in the write set `W`. -/
theorem RunsInWriteSet.mono {w n : ℕ} {p : Program B r} {W W' : Finset ℕ}
    {s t : State r} (hW : W ⊆ W') (h : RunsInWriteSet w p W s t n) :
    RunsInWriteSet w p W' s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep hw ih => exact .tail ih hstep (hw.trans hW)

/-- Transitivity of `RunsInWriteSet` across consecutive segments. -/
theorem RunsInWriteSet.trans {w m n : ℕ} {p : Program B r} {W : Finset ℕ}
    {s u t : State r} (h₁ : RunsInWriteSet w p W s u m) (h₂ : RunsInWriteSet w p W u t n) :
    RunsInWriteSet w p W s t (m + n) := by
  induction h₂ with
  | refl => simpa using h₁
  | tail _ hstep hw ih => exact .tail ih hstep hw

/-- Prepend a single write-set-respecting step to `RunsInWriteSet`. -/
theorem RunsInWriteSet.head {w n : ℕ} {p : Program B r} {W : Finset ℕ}
    {s u t : State r} (hstep : Next w p s u) (hw : Probe.writes (probes p s) ⊆ W)
    (hrest : RunsInWriteSet w p W u t n) : RunsInWriteSet w p W s t (n + 1) := by
  have h1 : RunsInWriteSet w p W s u 1 := .tail (.refl s) hstep hw
  simpa only [Nat.one_add] using h1.trans hrest

private theorem card_probe_writes_le (p : Program B r) (s : State r) :
    (Probe.writes (probes p s)).card ≤ 1 := by
  unfold probes
  split
  · rename_i o _
    cases o <;> simp [Op.probes, Probe.writes]
  · simp [Probe.writes]

private theorem RunsInWriteSet.of_runs {w n : ℕ} {p : Program B r} {s t : State r}
    (h : Runs w p s t n) : ∃ W : Finset ℕ, W.card ≤ n ∧ RunsInWriteSet w p W s t n := by
  induction h with
  | refl => exact ⟨∅, by simp, .refl s⟩
  | @tail u t n _ hstep ih =>
    obtain ⟨W, hW, hr⟩ := ih
    refine ⟨W ∪ Probe.writes (probes p u),
      (Finset.card_union_le _ _).trans (Nat.add_le_add hW (card_probe_writes_le p u)),
      .tail (hr.mono Finset.subset_union_left) hstep Finset.subset_union_right⟩

/-- A run inside `W` only modifies memory addresses in `W`. -/
theorem RunsInWriteSet.modifies {w n : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} (h : RunsInWriteSet w p W s t n) : Modifies W s.data.mem t.data.mem := by
  induction h with
  | refl => exact Modifies.refl W _
  | tail _ hstep hw ih =>
    simpa only [Finset.union_self] using
      ih.trans (fun a ha => hstep.modifies a fun hmem => ha (hw hmem))

/-- Determinism of canonical `WordRAM.Runs` of fixed length. -/
theorem Runs.det {w n : ℕ} {p : Program B r} {s t₁ t₂ : State r}
    (h₁ : Runs w p s t₁ n) (h₂ : Runs w p s t₂ n) : t₁ = t₂ := by
  induction n generalizing t₁ t₂ with
  | zero => cases h₁; cases h₂; rfl
  | succ n ih =>
    cases h₁ with
    | tail _ _ _ hp₁ hs₁ =>
      cases h₂ with
      | tail _ _ _ hp₂ hs₂ =>
        cases ih hp₁ hp₂
        exact Outcome.next.inj (hs₁.symm.trans hs₂)

/-- Intersection of two valid write sets for the same run. -/
theorem RunsInWriteSet.inter {w n : ℕ} {p : Program B r} {W₁ W₂ : Finset ℕ}
    {s t : State r} (h₁ : RunsInWriteSet w p W₁ s t n) (h₂ : RunsInWriteSet w p W₂ s t n) :
    RunsInWriteSet w p (W₁ ∩ W₂) s t n := by
  induction n generalizing t with
  | zero =>
    cases h₁
    exact .refl s
  | succ n ih =>
    cases h₁ with
    | tail hp₁ hs₁ hw₁ =>
      cases h₂ with
      | tail hp₂ _ hw₂ =>
        cases hp₁.runs.det hp₂.runs
        exact .tail (ih hp₁ hp₂) hs₁ (Finset.subset_inter hw₁ hw₂)

/-- Split an `(m₁ + m₂)`-step run in write set `W` at step `m₁`. -/
theorem RunsInWriteSet.split {w m₁ m₂ : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} (h : RunsInWriteSet w p W s t (m₁ + m₂)) :
    ∃ u, RunsInWriteSet w p W s u m₁ ∧ RunsInWriteSet w p W u t m₂ := by
  induction m₂ generalizing t with
  | zero => exact ⟨t, h, .refl t⟩
  | succ m₂ ih =>
    rw [Nat.add_succ] at h
    cases h with
    | tail hp hs hw =>
      obtain ⟨u, h1, h2⟩ := ih hp
      exact ⟨u, h1, .tail h2 hs hw⟩

/-- Forget the write-set witness of `ExecutesInWriteSpace`. -/
theorem ExecutesInWriteSpace.executes {w v n : ℕ} {p : Program B r} {W : Finset ℕ}
    {s : State r} (h : ExecutesInWriteSpace w p W s v n) : Executes w p s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.runs, hh, hn⟩

/-- Monotonicity of `ExecutesInWriteSpace` in `W`. -/
theorem ExecutesInWriteSpace.mono {w v n : ℕ} {p : Program B r} {W W' : Finset ℕ}
    {s : State r} (hW : W ⊆ W') (h : ExecutesInWriteSpace w p W s v n) :
    ExecutesInWriteSpace w p W' s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.mono hW, hh, hn⟩

private theorem ExecutesInWriteSpace.of_executes {w v n : ℕ} {p : Program B r} {s : State r}
    (h : Executes w p s v n) :
    ∃ W : Finset ℕ, W.card ≤ n ∧ ExecutesInWriteSpace w p W s v n := by
  obtain ⟨t, m, hr, hh, rfl⟩ := h
  obtain ⟨W, hW, hrW⟩ := RunsInWriteSet.of_runs hr
  exact ⟨W, hW.trans (Nat.le_succ m), t, m, hrW, hh, rfl⟩

private theorem probes_mapOp {B B' : Basis} (φ : B.Hom B') (p : Program B r) (s : State r) :
    Probe.writes (probes (p.mapOp φ) s) = Probe.writes (probes p s) := by
  unfold probes Program.mapOp
  rw [List.getElem?_map]
  cases hp : p[s.pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | op o => cases o <;> rfl
    | _ => rfl

private theorem RunsInWriteSet.mapOp {B B' : Basis} (φ : B.Hom B') {w n : ℕ} {p : Program B r}
    {W : Finset ℕ} {s t : State r} (h : RunsInWriteSet w p W s t n) :
    RunsInWriteSet w (p.mapOp φ) W s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep hw ih =>
    refine .tail ih ?_ (by rwa [probes_mapOp])
    unfold Next at hstep ⊢
    rwa [step_mapOp]

private theorem ExecutesInWriteSpace.mapOp {B B' : Basis} (φ : B.Hom B') {w v n : ℕ}
    {p : Program B r} {W : Finset ℕ} {s : State r} (h : ExecutesInWriteSpace w p W s v n) :
    ExecutesInWriteSpace w (p.mapOp φ) W s v n := by
  obtain ⟨t, m, hr, hh, hn⟩ := h
  exact ⟨t, m, hr.mapOp φ, by rwa [step_mapOp], hn⟩

private def liftOp (o : Op B r) : Op B (r + 1) :=
  match o with
  | .const d v => .const d.castSucc v
  | .copy d s => .copy d.castSucc s.castSucc
  | .alu f d args => .alu f d.castSucc (fun k => (args k).castSucc)
  | .load d a => .load d.castSucc a.castSucc
  | .store a s => .store a.castSucc s.castSucc

private def liftCond (c : Cond r) : Cond (r + 1) :=
  match c with
  | .eq i j => .eq i.castSucc j.castSucc
  | .lt i j => .lt i.castSucc j.castSucc

private def negOutReg (r : ℕ) : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩

private def negateInstr (base : ℕ) : Instr B r → Instr B (r + 1)
  | .op o => .op (liftOp o)
  | .jump k => .jump k
  | .branch c k => .branch (liftCond c) k
  | .halt i => .jump (base + 5 * i.val)
  | .rand d s => .rand d.castSucc s.castSucc

private def negGadget (base : ℕ) (i : Fin r) : Program B (r + 1) :=
  [ .op (.const (negOutReg r) 0),
    .branch (.eq i.castSucc (negOutReg r)) (base + 5 * i.val + 3),
    .halt (negOutReg r),
    .op (.const (negOutReg r) 1),
    .halt (negOutReg r) ]

private def negateProgram (p : Program B r) : Program B (r + 1) :=
  p.map (negateInstr p.length) ++ (List.finRange r).flatMap (negGadget p.length)

private def liftRegs (regs : Fin r → ℕ) (extra : ℕ) : Fin (r + 1) → ℕ :=
  fun i => if h : i.val < r then regs ⟨i.val, h⟩ else extra

private def liftData (d : Data r) (extra : ℕ) : Data (r + 1) :=
  ⟨liftRegs d.regs extra, d.mem⟩

private def liftState (s : State r) (extra : ℕ) : State (r + 1) :=
  ⟨s.pc, liftData s.data extra⟩

private theorem liftRegs_castSucc (regs : Fin r → ℕ) (extra : ℕ) (i : Fin r) :
    liftRegs regs extra i.castSucc = regs i := by
  simp [liftRegs, i.isLt]

private theorem liftRegs_update_castSucc (regs : Fin r → ℕ) (extra : ℕ) (d : Fin r) (v : ℕ) :
    Function.update (liftRegs regs extra) d.castSucc v =
      liftRegs (Function.update regs d v) extra := by
  funext i
  by_cases hi : i.val < r
  · have hcast : i = (⟨i.val, hi⟩ : Fin r).castSucc := Fin.ext rfl
    by_cases hid : i = d.castSucc
    · subst hid
      simp [liftRegs, d.isLt]
    · have hne : (⟨i.val, hi⟩ : Fin r) ≠ d := fun h => hid (by rw [hcast, h])
      simp [Function.update_of_ne hid, Function.update_of_ne hne, liftRegs, hi]
  · have hid : i ≠ d.castSucc := fun h => hi (h ▸ d.isLt)
    simp [Function.update_of_ne hid, liftRegs, hi]

private theorem eval_liftOp {w : ℕ} {o : Op B r} {x y : Data r} {extra : ℕ}
    (h : o.eval w x = some y) : (liftOp o).eval w (liftData x extra) = some (liftData y extra) := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    simp [liftOp, Op.eval, Data.put_of_fits hv, Data.set, liftData, liftRegs_update_castSucc]
  | copy d s =>
    cases h
    simp [liftOp, Op.eval, Data.set, liftData, liftRegs_castSucc, liftRegs_update_castSucc]
  | alu f d args =>
    obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp h
    refine Op.eval_alu_eq_some.mpr ⟨v, ?_, hfit, ?_⟩
    · convert hv using 1
      congr 1
      funext k
      simp [liftData, liftRegs_castSucc]
    · simp [Data.set, liftData, liftRegs_update_castSucc]
  | load d a =>
    cases h
    simp [liftOp, Op.eval, Data.set, liftData, liftRegs_castSucc, liftRegs_update_castSucc]
  | store a s =>
    cases h
    simp [liftOp, Op.eval, Data.write, liftData, liftRegs_castSucc]

private theorem holds_liftCond {c : Cond r} {x : Data r} {extra : ℕ} :
    (liftCond c).Holds (liftData x extra) ↔ c.Holds x := by
  cases c <;> simp [liftCond, Cond.Holds, liftData, liftRegs_castSucc]

private theorem negateProgram_getElem?_lt (p : Program B r) {pc : ℕ} (hpc : pc < p.length) :
    (negateProgram p)[pc]? = (p[pc]?).map (negateInstr p.length) := by
  unfold negateProgram
  rw [List.getElem?_append_left (by simp [hpc]), List.getElem?_map]

private theorem flatMap_negGadget_getElem? (B : Basis) (base : ℕ) :
    ∀ (L : List (Fin r)) (idx : ℕ) (i : Fin r) (off : ℕ),
      L[idx]? = some i → off < 5 →
      (L.flatMap (negGadget (B := B) base))[5 * idx + off]? =
        (negGadget (B := B) base i)[off]?
  | [], _, _, _, h, _ => by simp at h
  | a :: rest, 0, i, off, h, hoff => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by simp [negGadget, hoff])]
  | a :: rest, idx + 1, i, off, h, hoff => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.flatMap_cons, List.getElem?_append_right (by simp [negGadget]; omega)]
    have hsub : 5 * (idx + 1) + off - (negGadget (B := B) base a).length = 5 * idx + off := by
      simp [negGadget]; omega
    rw [hsub]
    exact flatMap_negGadget_getElem? B base rest idx i off h hoff

private theorem negateProgram_gadget (p : Program B r) (i : Fin r) {off : ℕ} (hoff : off < 5) :
    (negateProgram p)[p.length + 5 * i.val + off]? = (negGadget p.length i)[off]? := by
  unfold negateProgram
  rw [List.getElem?_append_right (by simp; omega)]
  have hsub : p.length + 5 * i.val + off - (p.map (negateInstr p.length)).length =
      5 * i.val + off := by
    simp; omega
  rw [hsub]
  exact flatMap_negGadget_getElem? B p.length (List.finRange r) i.val i off
    (by simp [i.isLt]) hoff

private theorem runsInWriteSet_negateProgram {w n : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} {extra : ℕ} (h : RunsInWriteSet w p W s t n) :
    RunsInWriteSet w (negateProgram p) W (liftState s extra) (liftState t extra) n := by
  induction h with
  | refl => exact .refl _
  | @tail u t k _ hstep hw ih =>
    have hpc_lt : u.pc < p.length := by
      unfold Next step at hstep
      cases hp : p[u.pc]? with
      | none => simp [hp] at hstep
      | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
    have hneg_at := negateProgram_getElem?_lt p hpc_lt
    unfold Next step at hstep
    cases hp : p[u.pc]? with
    | none => simp [hp] at hstep
    | some ins =>
      rw [hp] at hstep hneg_at
      cases ins with
      | op o =>
        cases ho : o.eval w u.data with
        | none => simp [ho] at hstep
        | some d =>
          simp only [ho, Outcome.next.injEq] at hstep
          subst hstep
          refine .tail ih ?_ ?_
          · unfold Next step
            dsimp only [liftState]
            rw [hneg_at]
            simp only [Option.map_some, negateInstr, eval_liftOp ho]
          · have hpr : Probe.writes (probes (negateProgram p) (liftState u extra)) =
                Probe.writes (probes p u) := by
              unfold probes
              dsimp only [liftState]
              rw [hneg_at, hp]
              simp only [Option.map_some, negateInstr]
              cases o <;> simp [liftOp, Op.probes, Probe.writes, liftData, liftRegs_castSucc]
            rwa [hpr]
      | jump target =>
        simp only [Outcome.next.injEq] at hstep
        subst hstep
        refine .tail ih ?_ ?_
        · unfold Next step
          dsimp only [liftState]
          rw [hneg_at]
          rfl
        · simp [probes, liftState, hneg_at, negateInstr, Probe.writes]
      | branch c target =>
        simp only [Outcome.next.injEq] at hstep
        subst hstep
        refine .tail ih ?_ ?_
        · unfold Next step
          dsimp only [liftState]
          rw [hneg_at]
          simp only [Option.map_some, negateInstr, holds_liftCond]
        · simp [probes, liftState, hneg_at, negateInstr, Probe.writes]
      | halt _ | rand _ _ => simp at hstep

private theorem executesInWriteSpace_negateProgram {w v n : ℕ} {p : Program B r} {W : Finset ℕ}
    {input : List ℕ} (hw1 : Fits w 1) (hv : v ≤ 1)
    (h : ExecutesInWriteSpace w p W (.init input) v n) :
    ∃ n' ≤ n + 4, ExecutesInWriteSpace w (negateProgram p) W (.init input) (1 - v) n' := by
  obtain ⟨t, m, hr, hh, rfl⟩ := h
  have hinit_eq : liftState (State.init input : State r) 0 = State.init input := by
    ext j
    · rfl
    · simp only [liftState, liftData, liftRegs, State.init, Data.init]
      split <;> rfl
    · rfl
  have hr' : RunsInWriteSet w (negateProgram p) W (.init input) (liftState t 0) m :=
    hinit_eq ▸ runsInWriteSet_negateProgram hr
  unfold step at hh
  cases hp : p[t.pc]? with
  | none => simp [hp] at hh
  | some ins =>
    rw [hp] at hh
    cases ins with
    | halt i =>
      simp only [Outcome.halt.injEq] at hh
      subst hh
      have hpc_lt : t.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
      have hjump_at : (negateProgram p)[t.pc]? = some (.jump (p.length + 5 * i.val)) := by
        rw [negateProgram_getElem?_lt p hpc_lt, hp]; rfl
      let base := p.length + 5 * i.val
      have hg0 : (negateProgram p)[base]? = some (.op (.const (negOutReg r) 0)) := by
        have h := negateProgram_gadget p i (off := 0) (by omega)
        simp only [Nat.add_zero, negGadget, List.getElem?_cons_zero] at h
        exact h
      have hg1 : (negateProgram p)[base + 1]? =
          some (.branch (.eq i.castSucc (negOutReg r)) (base + 3)) :=
        negateProgram_gadget p i (off := 1) (by omega)
      have hg2 : (negateProgram p)[base + 2]? = some (.halt (negOutReg r)) :=
        negateProgram_gadget p i (off := 2) (by omega)
      have hg3 : (negateProgram p)[base + 3]? = some (.op (.const (negOutReg r) 1)) :=
        negateProgram_gadget p i (off := 3) (by omega)
      have hg4 : (negateProgram p)[base + 4]? = some (.halt (negOutReg r)) :=
        negateProgram_gadget p i (off := 4) (by omega)
      let s₁ : State (r + 1) := ⟨base, liftData t.data 0⟩
      have hstep1 : Next w (negateProgram p) (liftState t 0) s₁ := by
        unfold Next step
        dsimp only [liftState]
        rw [hjump_at]
      have hr₁ : RunsInWriteSet w (negateProgram p) W (.init input) s₁ (m + 1) :=
        .tail hr' hstep1 (by simp [probes, liftState, hjump_at, Probe.writes])
      let d₂ : Data (r + 1) := (liftData t.data 0).set (negOutReg r) 0
      let s₂ : State (r + 1) := ⟨base + 1, d₂⟩
      have hstep2 : Next w (negateProgram p) s₁ s₂ := by
        unfold Next step
        dsimp only [s₁]
        rw [hg0]
        simp [Op.eval, Data.put_of_fits (fits_zero w), s₂, d₂]
      have hr₂ : RunsInWriteSet w (negateProgram p) W (.init input) s₂ (m + 2) :=
        .tail hr₁ hstep2 (by simp [probes, s₁, hg0, Op.probes, Probe.writes])
      have hi_reg : d₂.regs i.castSucc = t.data.regs i := by
        have hne : i.castSucc ≠ negOutReg r := fun h => by
          have := congrArg Fin.val h
          simp [negOutReg] at this
          omega
        simp [d₂, Data.set, Function.update_of_ne hne, liftData, liftRegs_castSucc]
      have hout_reg : d₂.regs (negOutReg r) = 0 := by simp [d₂, Data.set]
      by_cases hv0 : t.data.regs i = 0
      · have hbr : Next w (negateProgram p) s₂ ⟨base + 3, d₂⟩ := by
          unfold Next step
          dsimp only [s₂]
          rw [hg1]
          simp [Cond.Holds, hi_reg, hout_reg, hv0]
        have hr₃ : RunsInWriteSet w (negateProgram p) W (.init input) ⟨base + 3, d₂⟩ (m + 3) :=
          .tail hr₂ hbr (by simp [probes, s₂, hg1, Probe.writes])
        let d₄ : Data (r + 1) := d₂.set (negOutReg r) 1
        have hstep4 : Next w (negateProgram p) ⟨base + 3, d₂⟩ ⟨base + 4, d₄⟩ := by
          unfold Next step
          rw [hg3]
          simp [Op.eval, Data.put_of_fits hw1, d₄]
        have hr₄ : RunsInWriteSet w (negateProgram p) W (.init input) ⟨base + 4, d₄⟩ (m + 4) :=
          .tail hr₃ hstep4 (by simp [probes, hg3, Op.probes, Probe.writes])
        have hhalt4 : step w (negateProgram p) ⟨base + 4, d₄⟩ = .halt (1 - t.data.regs i) := by
          unfold step
          rw [hg4]
          simp [d₄, Data.set, hv0]
        exact ⟨m + 5, by omega, ⟨base + 4, d₄⟩, m + 4, hr₄, hhalt4, rfl⟩
      · have hv1 : t.data.regs i = 1 := by omega
        have hbr : Next w (negateProgram p) s₂ ⟨base + 2, d₂⟩ := by
          unfold Next step
          dsimp only [s₂]
          rw [hg1]
          simp [Cond.Holds, hi_reg, hout_reg, hv1]
        have hr₃ : RunsInWriteSet w (negateProgram p) W (.init input) ⟨base + 2, d₂⟩ (m + 3) :=
          .tail hr₂ hbr (by simp [probes, s₂, hg1, Probe.writes])
        have hhalt3 : step w (negateProgram p) ⟨base + 2, d₂⟩ = .halt (1 - t.data.regs i) := by
          unfold step
          rw [hg2]
          simp [hout_reg, hv1]
        exact ⟨m + 4, by omega, ⟨base + 2, d₂⟩, m + 3, hr₃, hhalt3, rfl⟩
    | op o => cases ho : o.eval w t.data <;> simp [ho] at hh
    | _ => simp at hh

private theorem RunsInWriteSet.head_branch {w pc tgt pc' n : ℕ} {p : Program B r}
    {W : Finset ℕ} {cond : Cond r} {x : Data r} {e : State r}
    (hget : p[pc]? = some (.branch cond tgt))
    (hnext : pc' = if cond.Holds x then tgt else pc + 1)
    (hr : RunsInWriteSet w p W ⟨pc', x⟩ e n) :
    RunsInWriteSet w p W ⟨pc, x⟩ e (n + 1) :=
  hr.head (by unfold Next step; rw [hget, hnext]) (by simp [probes, hget, Probe.writes])

private theorem RunsInWriteSet.tail_jump {w pc tgt tgt' n : ℕ} {p : Program B r}
    {W : Finset ℕ} {s : State r} {y : Data r}
    (hr : RunsInWriteSet w p W s ⟨pc, y⟩ n)
    (hget : p[pc]? = some (.jump tgt)) (heq : tgt' = tgt) :
    RunsInWriteSet w p W s ⟨tgt', y⟩ (n + 1) :=
  hr.tail (by unfold Next step; rw [hget, heq]) (by simp [probes, hget, Probe.writes])

private theorem TraceExec.runsInWriteSet {w n pc : ℕ} {c : Code B r} {p : Program B r}
    {W : Finset ℕ} {x y : Data r} {ts : List Probe}
    (h : TraceExec w c x y n ts) (hW : Probe.writes ts ⊆ W)
    (hp : p.Contains pc (c.assemble pc)) :
    RunsInWriteSet w p W ⟨pc, x⟩ ⟨pc + c.size, y⟩ n := by
  induction h generalizing pc with
  | @skip x =>
    simpa only [Code.size, Cslib.Program.Code.size, Nat.add_zero] using
      RunsInWriteSet.refl (w := w) (p := p) (W := W) ⟨pc, x⟩
  | @op o x y ho =>
    have hget : p[pc]? = some (.op o) := hp.head
    exact .tail (.refl _) (step_op hget ho) (by simpa [probes, hget] using hW)
  | @seq c₁ c₂ x y z m n ts us _ _ ih₁ ih₂ =>
    rw [Probe.writes_append, Finset.union_subset_iff] at hW
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    have h₂_in : p.Contains (pc + c₁.size) (c₂.assemble (pc + c₁.size)) := by
      have h := hp.append_right
      rwa [Cslib.Program.Code.length_assemble] at h
    simpa only [Code.size, Cslib.Program.Code.size, Nat.add_assoc] using
      (ih₁ hW.1 hp.append_left).trans (ih₂ hW.2 h₂_in)
  | @branch_pos cond pos neg x y n ts hc _ ih =>
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    have hpos_in : p.Contains (pc + neg.size + 2) (pos.assemble (pc + neg.size + 2)) := by
      have h1 := hp.cons_tail.append_right
      rw [Cslib.Program.Code.length_assemble] at h1
      have h2 := h1.cons_tail
      rwa [show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at h2
    rw [Code.size, Cslib.Program.Code.size,
      show pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size by omega]
    exact (ih hW hpos_in).head_branch hp.head (by simp [hc])
  | @branch_neg cond pos neg x y n ts hnc _ ih =>
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    have hjmp_in : p.Contains (pc + 1 + neg.size)
        (.jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) := by
      have h1 := hp.cons_tail.append_right
      rwa [Cslib.Program.Code.length_assemble] at h1
    rw [Code.size, Cslib.Program.Code.size]
    exact ((ih hW hp.cons_tail.append_left).head_branch hp.head (by simp [hnc])).tail_jump
      hjmp_in.head (by simp only [Code.size]; omega)
  | @loop_exit cond body x hnc =>
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    rw [Code.size, Cslib.Program.Code.size]
    exact ((RunsInWriteSet.refl _).head_branch hp.head (by simp [hnc])).tail_jump
      hp.cons_tail.head (by omega)
  | @loop_iter cond body x y z m n ts us hc _ _ ihb ihl =>
    rw [Probe.writes_append, Finset.union_subset_iff] at hW
    have hp_orig := hp
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    have hbody_in : p.Contains (pc + 2) (body.assemble (pc + 2)) := by
      have h1 := hp.cons_tail.cons_tail.append_left
      rwa [show pc + 1 + 1 = pc + 2 by omega] at h1
    have hback_in : p.Contains (pc + 2 + body.size) [.jump pc] := by
      have h1 := hp.cons_tail.cons_tail.append_right
      rw [Cslib.Program.Code.length_assemble] at h1
      rwa [show pc + 1 + 1 + body.size = pc + 2 + body.size by omega] at h1
    have htot := (((ihb hW.1 hbody_in).head_branch hp.head (by simp [hc])).tail_jump
      hback_in.head rfl).trans (ihl hW.2 hp_orig)
    rwa [show m + 1 + 1 + n = m + n + 2 by omega] at htot
  | @loopUntil_exit cond body x hc =>
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    simpa only [Code.size, Cslib.Program.Code.size] using
      (RunsInWriteSet.refl _).head_branch hp.head (by simp [hc]; omega)
  | @loopUntil_iter cond body x y z m n ts us hnc _ _ ihb ihl =>
    rw [Probe.writes_append, Finset.union_subset_iff] at hW
    have hp_orig := hp
    rw [Code.assemble, Cslib.Program.Code.assemble] at hp
    have hback_in : p.Contains (pc + 1 + body.size) [.jump pc] := by
      have h1 := hp.cons_tail.append_right
      rwa [Cslib.Program.Code.length_assemble] at h1
    have htot := (((ihb hW.1 hp.cons_tail.append_left).head_branch hp.head
      (by simp [hnc])).tail_jump hback_in.head rfl).trans (ihl hW.2 hp_orig)
    rwa [show m + 1 + 1 + n = m + n + 2 by omega] at htot

private theorem TraceExec.executesInWriteSpace {w n : ℕ} {c : Code B r} {W : Finset ℕ}
    {x y : Data r} {ts : List Probe} (h : TraceExec w c x y n ts) (hW : Probe.writes ts ⊆ W)
    (out : Fin r) :
    ExecutesInWriteSpace w (c.program out) W ⟨0, x⟩ (y.regs out) (n + 1) := by
  have hr := h.runsInWriteSet hW (pc := 0) (p := c.program out)
    (Program.Contains.self _).append_left
  have hh : step w (c.program out) ⟨0 + c.size, y⟩ = .halt (y.regs out) :=
    step_halt (by simp [Code.program])
  exact ⟨⟨0 + c.size, y⟩, n, hr, hh, rfl⟩

/-- Syntactic predicate that a structured program contains no `Op.store` instructions. -/
private def Code.NoStore : Code B r → Prop
  | .skip => True
  | .op (.store _ _) => False
  | .op _ => True
  | .seq c₁ c₂ => c₁.NoStore ∧ c₂.NoStore
  | .branch _ pos neg => pos.NoStore ∧ neg.NoStore
  | .loop _ body => body.NoStore
  | .loopUntil _ body => body.NoStore
  | .rand _ _ => True

private theorem TraceExec.writes_eq_empty_of_noStore {w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (hno : c.NoStore) (h : TraceExec w c x y n ts) : Probe.writes ts = ∅ := by
  induction h with
  | skip => rfl
  | @op o x y _ =>
    cases o with
    | store _ _ => exact False.elim hno
    | _ => simp [Op.probes, Probe.writes]
  | seq _ _ ih₁ ih₂ =>
    rw [Probe.writes_append, ih₁ hno.1, ih₂ hno.2, Finset.empty_union]
  | branch_pos _ _ ih => exact ih hno.1
  | branch_neg _ _ ih => exact ih hno.2
  | loop_exit => rfl
  | loop_iter _ _ _ ihb ihl =>
    rw [Probe.writes_append, ihb hno, ihl hno, Finset.empty_union]
  | loopUntil_exit => rfl
  | loopUntil_iter _ _ _ ihb ihl =>
    rw [Probe.writes_append, ihb hno, ihl hno, Finset.empty_union]

end StructuralHelpers

/-- Forgetting the write-space bound embeds `RAMTISP` into `RAMTIME`. -/
theorem RAMTISP_subset_RAMTIME {B : Basis} {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ RAMTIME B enc t := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, W, hex, hn, -, hv, hiff⟩ := hp a w hw hfit
  exact ⟨v, n, hex.executes, hn, hv, hiff⟩

/-- `RAMTISP` depends on both bounds only up to a constant factor and an additive constant. -/
theorem RAMTISP_mono_of_le_mul_add {B : Basis} {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    RAMTISP B enc t₁ s₁ ⊆ RAMTISP B enc t₂ s₂ := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c * C + c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, W, hex, hn, hW, hv, hiff⟩ := hp a w hw hfit
  dsimp only at hn hW ⊢
  refine ⟨v, n, W, hex, hn.trans ?_, hW.trans ?_, hv, hiff⟩
  · have h1 := Nat.mul_le_mul_left c (ht (enc a).length)
    have h2 : (c * C + c) * t₂ (enc a).length + (c * C + c) =
        c * (C * t₂ (enc a).length + C) + c * t₂ (enc a).length + c := by ring
    omega
  · have h1 := Nat.mul_le_mul_left c (hs (enc a).length)
    have h2 : (c * C + c) * s₂ (enc a).length + (c * C + c) =
        c * (C * s₂ (enc a).length + C) + c * s₂ (enc a).length + c := by ring
    omega

/-- `RAMTISP` is monotone in both time and space bounds. -/
theorem RAMTISP_mono {B : Basis} {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    RAMTISP B enc t₁ s₁ ⊆ RAMTISP B enc t₂ s₂ :=
  RAMTISP_mono_of_le_mul_add (C := 1) (fun n => by have := ht n; omega)
    (fun n => by have := hs n; omega)

/-- `RAMTISP` grows with the basis along any basis homomorphism. -/
theorem RAMTISP_subset_of_hom {B B' : Basis} (φ : B.Hom B') {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ RAMTISP B' enc t s := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c, k, hk, r, p.mapOp φ, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, W, hex, hn, hW, hv, hiff⟩ := hp a w hw hfit
  exact ⟨v, n, W, hex.mapOp φ, hn, hW, hv, hiff⟩

/-- With equal time and space bounds, `RAMTISP` coincides with `RAMTIME`. -/
theorem RAMTISP_self_eq_RAMTIME {B : Basis} {t : ℕ → ℕ} :
    RAMTISP B enc t t = RAMTIME B enc t := by
  refine Set.Subset.antisymm RAMTISP_subset_RAMTIME ?_
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, hex, hn, hv, hiff⟩ := hp a w hw hfit
  obtain ⟨W, hW, hexW⟩ := ExecutesInWriteSpace.of_executes hex
  exact ⟨v, n, W, hexW, hn, hW.trans hn, hv, hiff⟩

/-- `RAMTISP` is closed under complement over every basis `B`. -/
theorem compl_mem_RAMTISP {B : Basis} {t s : ℕ → ℕ} {A : Set α} (hA : A ∈ RAMTISP B enc t s) :
    Aᶜ ∈ RAMTISP B enc t s := by
  obtain ⟨c, k, hk, r, p, hp, hadm⟩ := hA
  refine ⟨c + 4, k, hk, r + 1, negateProgram p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, W, hex, hn, hW, hv, hiff⟩ := hp a w hw hfit
  dsimp only at hw hn hW ⊢
  have hw_pos : 0 < w := by
    have hlw : 1 ≤ logWidth k (enc a).length := by
      unfold logWidth
      exact Nat.mul_pos hk (Nat.succ_pos _)
    omega
  obtain ⟨n', hn', hex'⟩ := executesInWriteSpace_negateProgram (fits_one hw_pos.ne') hv hex
  refine ⟨1 - v, n', W, hex', ?_, ?_, by omega, ?_⟩
  · have h1 : (c + 4) * t (enc a).length + (c + 4) =
        c * t (enc a).length + c + 4 * t (enc a).length + 4 := by ring
    omega
  · have h1 : (c + 4) * s (enc a).length + (c + 4) =
        c * s (enc a).length + c + 4 * s (enc a).length + 4 := by ring
    omega
  · rw [Set.mem_compl_iff, ← hiff]
    omega

section OfTuringWriteSpace

open OfTuring

private theorem noStore_setupTapes {k : ℕ} : ∀ L : List (Fin k), (setupTapes L).NoStore
  | [] => trivial
  | _ :: L => ⟨trivial, trivial, noStore_setupTapes L⟩

private theorem noStore_setupCode {k m : ℕ} {Q : Type} (q₀ : Q) (e : Q ≃ Fin m) :
    (setupCode (k := k) q₀ e).NoStore :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    noStore_setupTapes _⟩

private theorem noStore_moveCode {k : ℕ} (i : Fin k) (d : SignType) : (moveCode i d).NoStore := by
  cases d <;> simp [moveCode, moveLeft, moveRight, addC, subC, Op.addAdditive, Code.NoStore]

private theorem noStore_headCode {k : ℕ} (d : SignType) : (headCode (k := k) d).NoStore := by
  cases d <;> simp [headCode, addC, subC, Op.addAdditive, Code.NoStore]

private theorem noStore_outCode {k : ℕ} (o : Option Bool) : (outCode (k := k) o).NoStore := by
  cases o with
  | none => trivial
  | some b => cases b <;> simp [outCode, addC, Op.addAdditive, Code.NoStore]

private theorem preserves_moveCode_other {k : ℕ} (i j : Fin k) (hij : j ≠ i) (d : SignType) :
    (moveCode i d).Preserves (rAdr j) := by
  have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h).symm
  cases d <;>
    simp [moveCode, moveLeft, moveRight, addC, subC, Op.addAdditive, Code.Preserves, Op.dest,
      rAdr, rSgn, rZero, Fin.ext_iff] <;>
    omega

private theorem preserves_writeCode_adr {k : ℕ} (i j : Fin k) (wr : Option (Option Bool)) :
    (writeCode i wr).Preserves (rAdr j) := by
  cases wr <;> simp [writeCode, Code.Preserves, Op.dest, rAdr, rTmp, rZero, Fin.ext_iff] <;> omega

private theorem traceExec_writeCode_writes {k w n : ℕ} {i : Fin k} {wr : Option (Option Bool)}
    {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : x.regs (rAdr i) ∈ W) (h : TraceExec w (writeCode i wr) x y n ts) :
    Probe.writes ts ⊆ W := by
  cases wr with
  | none =>
    cases h with
    | op _ => simp [Op.probes, Probe.writes]
  | some s =>
    cases h with
    | seq h₁ h₂ =>
      cases h₁ with
      | op hconst =>
        obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hconst
        cases h₂ with
        | op _ =>
          have hne : rAdr i ≠ rTmp := by fin_index
          simp [Op.probes, Probe.writes, Data.set, Function.update_of_ne hne, hx]

private theorem traceExec_tapesCode_writes {k : ℕ} {Q : Type} (act : Action k Bool Q)
    {w : ℕ} {W : Finset ℕ} :
    ∀ (L : List (Fin k)), L.Nodup → ∀ {x y : Data (regs k)} {n : ℕ} {ts : List Probe},
      (∀ i ∈ L, x.regs (rAdr i) ∈ W) → TraceExec w (tapesCode act L) x y n ts →
      Probe.writes ts ⊆ W
  | [], _, _, _, _, _, _, h => by
    cases h with
    | op _ => simp [Op.probes, Probe.writes]
  | i :: rest, hnod, x, y, n, ts, hx, h => by
    obtain ⟨hi_not, hrest_nod⟩ := List.nodup_cons.mp hnod
    cases h with
    | @seq _ _ _ y₁ _ _ _ _ _ h1 h2 =>
      cases h1 with
      | @seq _ _ _ _ _ _ _ ts_wr ts_mv hwr hmv =>
        rw [Probe.writes_append, Probe.writes_append]
        have hw1 := traceExec_writeCode_writes (hx i List.mem_cons_self) hwr
        have hw2 : Probe.writes ts_mv = ∅ :=
          TraceExec.writes_eq_empty_of_noStore (noStore_moveCode i _) hmv
        have hkeep : ∀ j ∈ rest, y₁.regs (rAdr j) ∈ W := by
          intro j hj
          have hji : j ≠ i := fun h => hi_not (h ▸ hj)
          have hreg1 := hwr.exec.regs_eq (preserves_writeCode_adr i j _)
          have hreg2 := hmv.exec.regs_eq (preserves_moveCode_other i j hji _)
          rw [hreg2, hreg1]
          exact hx j (List.mem_cons_of_mem i hj)
        have hw3 := traceExec_tapesCode_writes act rest hrest_nod hkeep h2
        rw [hw2, Finset.union_empty]
        exact Finset.union_subset hw1 hw3

private theorem traceExec_actionCode_writes {k m w n : ℕ} {Q : Type} (e : Q ≃ Fin m)
    (act : Action k Bool Q) {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W) (h : TraceExec w (actionCode e act) x y n ts) :
    Probe.writes ts ⊆ W := by
  cases h with
  | seq htapes hrest =>
    cases hrest with
    | seq hhead hrest2 =>
      cases hrest2 with
      | @seq _ _ _ _ _ _ _ ts_out ts_st hout hst =>
        have hw1 := traceExec_tapesCode_writes act (List.finRange k) (List.nodup_finRange k)
          (fun i _ => hx i) htapes
        have hw2 := TraceExec.writes_eq_empty_of_noStore (noStore_headCode _) hhead
        have hw3 := TraceExec.writes_eq_empty_of_noStore (noStore_outCode _) hout
        have hw4 : Probe.writes ts_st = ∅ := by
          cases hst with | op _ => simp [Op.probes, Probe.writes]
        simp [Probe.writes_append, hw2, hw3, hw4, hw1]

private theorem traceExec_tapesTree_writes {k w : ℕ}
    {next : (Fin k → Option Bool) → Code .additive (regs k)} {W : Finset ℕ}
    (hnext : ∀ acc x y n ts, (∀ i : Fin k, x.regs (rAdr i) ∈ W) →
      TraceExec w (next acc) x y n ts → Probe.writes ts ⊆ W) :
    ∀ rem acc {x y : Data (regs k)} {n : ℕ} {ts : List Probe},
      (∀ i : Fin k, x.regs (rAdr i) ∈ W) → TraceExec w (tapesTree next rem acc) x y n ts →
      Probe.writes ts ⊆ W
  | 0, acc, _, _, _, _, hx, h => hnext acc _ _ _ _ hx h
  | rem + 1, acc, x, y, n, ts, hx, h => by
    unfold tapesTree at h
    split_ifs at h with hlt
    · cases h with
      | seq hld hbr =>
        cases hld with
        | op hld_eval =>
          cases hld_eval
          have hx' : ∀ i : Fin k,
              (x.set rCur (x.mem (x.regs (rAdr ⟨rem, hlt⟩)))).regs (rAdr i) ∈ W := by
            intro i
            have hne : rAdr i ≠ rCur := by fin_index
            simpa [Data.set, Function.update_of_ne hne] using hx i
          have hsub :
              Probe.writes (Op.probes (B := .additive) (.load rCur (rAdr ⟨rem, hlt⟩)) x) = ∅ := by
            simp [Op.probes, Probe.writes]
          rw [Probe.writes_append, hsub, Finset.empty_union]
          cases hbr with
          | branch_pos _ ht => exact traceExec_tapesTree_writes hnext rem _ hx' ht
          | branch_neg _ hbr2 =>
            cases hbr2 with
            | branch_pos _ ht => exact traceExec_tapesTree_writes hnext rem _ hx' ht
            | branch_neg _ ht => exact traceExec_tapesTree_writes hnext rem _ hx' ht
    · cases h with | op _ => simp [Op.probes, Probe.writes]

private theorem traceExec_inputTree_writes {k w : ℕ}
    {next : Option Bool → Code .additive (regs k)} {W : Finset ℕ}
    (hnext : ∀ a x y n ts, (∀ i : Fin k, x.regs (rAdr i) ∈ W) →
      TraceExec w (next a) x y n ts → Probe.writes ts ⊆ W)
    {x y : Data (regs k)} {n : ℕ} {ts : List Probe}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W) (h : TraceExec w (inputTree next) x y n ts) :
    Probe.writes ts ⊆ W := by
  cases h with
  | branch_pos _ ht => exact hnext none _ _ _ _ hx ht
  | branch_neg _ h2 =>
    cases h2 with
    | branch_pos _ ht => exact hnext none _ _ _ _ hx ht
    | branch_neg _ h3 =>
      cases h3 with
      | seq hld hbr =>
        cases hld with
        | op hld_eval =>
          cases hld_eval
          have hx' : ∀ i : Fin k, (x.set rCur (x.mem (x.regs rHead))).regs (rAdr i) ∈ W := by
            intro i
            have hne : rAdr i ≠ rCur := by fin_index
            simpa [Data.set, Function.update_of_ne hne] using hx i
          have hsub : Probe.writes (Op.probes (B := .additive) (.load rCur rHead) x) = ∅ := by
            simp [Op.probes, Probe.writes]
          rw [Probe.writes_append, hsub, Finset.empty_union]
          cases hbr with
          | branch_pos _ ht => exact hnext (some false) _ _ _ _ hx' ht
          | branch_neg _ ht => exact hnext (some true) _ _ _ _ hx' ht

private theorem traceExec_dispatch_writes {k w : ℕ} {reg : Fin (regs k)}
    {body : ℕ → Code .additive (regs k)} {W : Finset ℕ}
    (hbody : ∀ j x y n ts, (∀ i : Fin k, x.regs (rAdr i) ∈ W) →
      TraceExec w (body j) x y n ts → Probe.writes ts ⊆ W) :
    ∀ N {x y : Data (regs k)} {n : ℕ} {ts : List Probe},
      (∀ i : Fin k, x.regs (rAdr i) ∈ W) → TraceExec w (dispatch reg body N) x y n ts →
      Probe.writes ts ⊆ W
  | 0, _, _, _, _, _, h => by cases h with | op _ => simp [Op.probes, Probe.writes]
  | N + 1, x, y, n, ts, hx, h => by
    cases h with
    | seq hconst hbr =>
      cases hconst with
      | op hc =>
        obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hc
        have hx' : ∀ i : Fin k, (x.set rTmp N).regs (rAdr i) ∈ W := by
          intro i
          have hne : rAdr i ≠ rTmp := by fin_index
          simpa [Data.set, Function.update_of_ne hne] using hx i
        have hsub : Probe.writes (Op.probes (B := .additive) (.const rTmp N) x) = ∅ := by
          simp [Op.probes, Probe.writes]
        rw [Probe.writes_append, hsub, Finset.empty_union]
        cases hbr with
        | branch_pos _ ht => exact hbody N _ _ _ _ hx' ht
        | branch_neg _ ht => exact traceExec_dispatch_writes hbody N hx' ht

private theorem traceExec_stepCode_writes {k m w n : ℕ} {Q : Type}
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q) (e : Q ≃ Fin m)
    {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W) (h : TraceExec w (stepCode δ e) x y n ts) :
    Probe.writes ts ⊆ W := by
  refine traceExec_dispatch_writes (fun j x y n ts hx hj => ?_) m hx h
  split_ifs at hj with hjm
  · exact traceExec_inputTree_writes (fun a x y n ts hx ha =>
      traceExec_tapesTree_writes (fun acc x y n ts hx hacc =>
        traceExec_actionCode_writes e _ hx hacc) k _ hx ha) hx hj
  · cases hj with | op _ => simp [Op.probes, Probe.writes]

private theorem executesInWriteSpace_simProgram_of_runsInSpace {k m : ℕ} {Q : Type}
    {tm : MultiTapeTM k Bool Q} {inp : List Bool}
    {δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q}
    (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {t s : ℕ}
    (ht : (tm.runFrom (tm.initCfg inp) t).state = none) (hs : tm.RunsInSpace inp s) {w : ℕ}
    (hw : simBound k m inp.length s < 2 ^ w)
    (hout : (tm.runFrom (tm.initCfg inp) t).output.length < w) :
    ∃ n ≤ simTime k m t,
      ExecutesInWriteSpace w (simProgram δ tm.q₀ e)
        (Finset.Ico (inp.length + 1) (inp.length + 1 + 2 * k * (s + 1)))
        (State.init (inp.map Bool.toNat))
        (BitString.lsbValue (tm.runFrom (tm.initCfg inp) t).output) n := by
  set W := Finset.Ico (inp.length + 1) (inp.length + 1 + 2 * k * (s + 1))
  obtain ⟨t₀, ht₀, hhalts⟩ := MultiTapeTM.exists_haltsAt ht
  have hk : 2 * k ≤ 2 * k * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound : inp.length + 2 * k + m + 2 < 2 ^ w := by wram_omega [hw]
  have hmemW : ∀ j i, tapeAddr k inp.length i ((tm.runFrom (tm.initCfg inp) j).workTapePos i) ∈
      W := fun j i => by
    rw [Finset.mem_Ico]
    exact ⟨lt_tapeAddr k inp.length i _,
      tapeAddr_lt i (MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hs j i)⟩
  have hfit : ∀ j ≤ t₀, ∀ i,
      Fits w (tapeAddr k inp.length i ((tm.runFrom (tm.initCfg inp) j).workTapePos i)) :=
    fun j _ i => by
      have h1 := tapeAddr_lt (n := inp.length) i
        (MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hs j i)
      wram_omega [hw]
  obtain ⟨x, ⟨n₁, hn₁, hx₁⟩, hsx⟩ := setupCode_spec (e := e) (w := w) tm.q₀ inp hbound
  obtain ⟨ts₁, hts₁⟩ := hx₁.exists_trace
  have hts₁W : Probe.writes ts₁ ⊆ W := by
    rw [TraceExec.writes_eq_empty_of_noStore (noStore_setupCode tm.q₀ e) hts₁]
    exact Finset.empty_subset W
  have hloop : ∀ d j (x' : Data (regs k)), j + d = t₀ → Sim e x' (tm.runFrom (tm.initCfg inp) j) →
      ∃ y n₂ ts₂, n₂ ≤ d * (stepCost k m + 2) + 2 ∧
        TraceExec w (.loop (.lt rState rStates) (stepCode δ e)) x' y n₂ ts₂ ∧
        Probe.writes ts₂ ⊆ W ∧ Sim e y (tm.runFrom (tm.initCfg inp) t₀) := by
    intro d
    induction d with
    | zero =>
      intro j x' hj hx'
      simp only [Nat.add_zero] at hj
      subst hj
      refine ⟨x', 2, [], by omega, .loop_exit ?_, by simp [Probe.writes], hx'⟩
      simp only [Cond.holds_lt, hx'.state, hx'.consts.states, hhalts.halted, stateCode]; omega
    | succ d ih =>
      intro j x' hj hx'
      have hjt : j < t₀ := by omega
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (hhalts.not_halted hjt)
      have hstep : tm.runFrom (tm.initCfg inp) (j + 1) =
          (δ q (tm.runFrom (tm.initCfg inp) j).inputSymbol
            (tm.runFrom (tm.initCfg inp) j).workTapeSymbols).apply
            (tm.runFrom (tm.initCfg inp) j) := by
        rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq, hδ]
      obtain ⟨y₁, ⟨ns, hns, hst⟩, hy₁⟩ := stepCode_spec δ hq hx'
        (by rw [← hstep]; exact hfit (j + 1) (by omega)) hbound
        (by
          rw [← hstep]
          exact lt_of_le_of_lt (length_output_runFrom_mono _ (by omega : j + 1 ≤ t)) hout)
      rw [← hstep] at hy₁
      obtain ⟨tss, htss⟩ := hst.exists_trace
      have htssW : Probe.writes tss ⊆ W :=
        traceExec_stepCode_writes δ e (fun i => by rw [hx'.tapes.adr i]; exact hmemW j i) htss
      obtain ⟨y, n₂, ts₂, hn₂, htr₂, hW₂, hsy⟩ := ih (j + 1) y₁ (by omega) hy₁
      refine ⟨y, ns + n₂ + 2, tss ++ ts₂, by rw [Nat.succ_mul]; omega,
        .loop_iter ?_ htss htr₂, by rw [Probe.writes_append]; exact Finset.union_subset htssW hW₂,
        hsy⟩
      simp only [Cond.holds_lt, hx'.state, hx'.consts.states, hq, stateCode]
      exact (e q).isLt
  obtain ⟨y, n₂, ts₂, hn₂, htr₂, hW₂, hsy⟩ := hloop t₀ 0 x (Nat.zero_add t₀) hsx
  have htr : TraceExec w (simCode δ tm.q₀ e) (Data.init (inp.map Bool.toNat)) y (n₁ + n₂)
      (ts₁ ++ ts₂) := .seq hts₁ htr₂
  have htrW : Probe.writes (ts₁ ++ ts₂) ⊆ W := by
    rw [Probe.writes_append]
    exact Finset.union_subset hts₁W hW₂
  have hex := htr.executesInWriteSpace htrW rVal
  rw [hsy.val, ← hhalts.runFrom_eq ht₀] at hex
  refine ⟨n₁ + n₂ + 1, ?_, hex⟩
  unfold simTime
  have := Nat.mul_le_mul_right (stepCost k m + 2) ht₀
  omega

end OfTuringWriteSpace

/-- Sequential multi-tape `TISP` with polynomially bounded work space embeds into
`RAMTISP .additive` with the same time and space bounds. -/
theorem TISP_subset_RAMTISP_additive {t s : ℕ → ℕ} (hs : Cslib.PolynomiallyBounded s) :
    TISP enc t s ⊆ RAMTISP .additive enc t s := by
  open OfTuring in
  intro A hA
  obtain ⟨c₁, ⟨K, Q, hfin, tm, htm⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have := Fintype.ofFinite Q
  set M := Fintype.card Q
  obtain ⟨Ds, es, hDs⟩ := Cslib.polynomiallyBounded_iff_le.1 hs
  set D := c₁ * Ds + c₁
  set D' := 2 * K * D + 2 * K + M + 3
  set C := (c₁ + c₁) * (stepCost K M + 2) + 2 * K * (c₁ + c₁ + 1) + 13
  refine ⟨C, D' + (es + 1) + 2, by omega, regs K,
    simProgram tm.tr tm.q₀ (Fintype.equivFin Q), fun a w hw _ => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  dsimp only at hw ⊢
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le le_rfl
  set n := (enc a).length
  have hs_poly : c₁ * (s n + 1) ≤ D * (n + 1) ^ es := by
    have h1 : 1 ≤ (n + 1) ^ es := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left c₁ (hDs n)
    have h3 : D * (n + 1) ^ es = c₁ * (Ds * (n + 1) ^ es) + c₁ * (n + 1) ^ es := by
      dsimp only [D]
      ring
    nlinarith
  have hpoly : simBound K M n (c₁ * (s n + 1)) ≤ D' * (n + 1) ^ (es + 1) := by
    have h1 : 1 ≤ (n + 1) ^ es := Nat.one_le_pow _ _ (by omega)
    have h3 : (n + 1) ^ es ≤ (n + 1) ^ (es + 1) :=
      pow_succ (n + 1) es ▸ Nat.le_mul_of_pos_right _ (by omega)
    have h4 : n + 1 ≤ (n + 1) ^ (es + 1) := pow_succ (n + 1) es ▸ Nat.le_mul_of_pos_left _ h1
    have h5 : 2 * K * (c₁ * (s n + 1)) ≤ 2 * K * D * (n + 1) ^ (es + 1) := by
      rw [Nat.mul_assoc (2 * K)]
      exact Nat.mul_le_mul_left _ (hs_poly.trans (Nat.mul_le_mul_left _ h3))
    have h6 := Nat.mul_le_mul_left (2 * K + M + 2) (h1.trans h3)
    unfold simBound
    dsimp only [D']
    nlinarith
  have hb : simBound K M n (c₁ * (s n + 1)) < 2 ^ w :=
    calc _ ≤ D' * (n + 1) ^ (es + 1) := hpoly
      _ < 2 ^ logWidth (D' + (es + 1)) n := OfTuring.lt_two_pow_logWidth D' (es + 1) n
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num)
        ((logWidth_mono (by omega) le_rfl).trans hw)
  have hw2 : 2 ≤ w := le_trans (by
    unfold logWidth
    nlinarith) hw
  obtain ⟨steps, hsteps, hex⟩ := executesInWriteSpace_simProgram_of_runsInSpace
    (fun _ _ _ => rfl) (Fintype.equivFin Q) hhalt (htm a).2.2 hb
    (by
      rw [hout]
      simp only [encBool_apply, List.length_singleton]
      omega)
  rw [hout, encBool_apply, BitString.lsbValue_singleton] at hex
  refine ⟨(indicator A a).toNat, steps, Finset.Ico (n + 1) (n + 1 + 2 * K * (c₁ * (s n + 1) + 1)),
    hex, hsteps.trans ?_, ?_, Bool.toNat_le _, ?_⟩
  · unfold simTime
    dsimp only [C]
    nlinarith [Nat.zero_le (c₁ * (stepCost K M + 2) * t n),
      Nat.zero_le (c₁ * (stepCost K M + 2)),
      Nat.zero_le ((2 * K * (c₁ + c₁ + 1) + 13) * t n)]
  · rw [Nat.card_Ico]
    have hsub : n + 1 + 2 * K * (c₁ * (s n + 1) + 1) - (n + 1) =
        2 * K * c₁ * s n + 2 * K * (c₁ + 1) := by
      ring_nf
      omega
    rw [hsub]
    dsimp only [C]
    nlinarith [Nat.zero_le ((c₁ + c₁) * (stepCost K M + 2) * s n),
      Nat.zero_le (2 * K * (c₁ + 1) * s n), Nat.zero_le (2 * K * c₁)]
  · by_cases ha : a ∈ A <;> simp [indicator, ha]

/-- The binary palindrome language `{x : List Bool | x.reverse = x}`. -/
@[expose] def palindromeLang : Set (List Bool) :=
  {x | x.reverse = x}

section PalindromeProgram

private abbrev palR0 : Fin 7 := ⟨0, by decide⟩
private abbrev palROne : Fin 7 := ⟨1, by decide⟩
private abbrev palRLeft : Fin 7 := ⟨2, by decide⟩
private abbrev palRRight : Fin 7 := ⟨3, by decide⟩
private abbrev palRA : Fin 7 := ⟨4, by decide⟩
private abbrev palRB : Fin 7 := ⟨5, by decide⟩
private abbrev palRAns : Fin 7 := ⟨6, by decide⟩

private abbrev palAdd (d i j : Fin 7) : Code .additive 7 := .op (Op.addAdditive d i j)
private abbrev palSub (d i j : Fin 7) : Code .additive 7 :=
  .op (.alu ⟨.bin .sub, by decide⟩ d ![i, j])

private def palindromeBody : Code .additive 7 :=
  .seq (.op (.load palRA palRLeft)) <|
  .seq (.op (.load palRB palRRight)) <|
  .seq (.branch (.eq palRA palRB) (.op (.copy palR0 palR0)) (.op (.const palRAns 0))) <|
  .seq (palAdd palRLeft palRLeft palROne) (palSub palRRight palRRight palROne)

private def palindromeCode : Code .additive 7 :=
  .seq (.op (.const palROne 1)) <|
  .seq (.op (.const palRAns 1)) <|
  .seq (.op (.load palRRight palR0)) <|
  .seq (.op (.const palRLeft 1)) (.loop (.lt palRLeft palRRight) palindromeBody)

private theorem noStore_palindromeCode : palindromeCode.NoStore := by
  simp [palindromeCode, palindromeBody, palAdd, palSub, Op.addAdditive, Code.NoStore]

private theorem palindrome_prefix_iff_reverse {x : List Bool} {l r : ℕ}
    (hl1 : 1 ≤ l) (hsum : l + r = x.length + 1) (hge : ¬ l < r) :
    (∀ j < l - 1, x.getD j false = x.getD (x.length - 1 - j) false) ↔ x.reverse = x := by
  rw [List.ext_getElem?_iff]
  constructor
  · intro hall j
    by_cases hj : j < x.length
    · have hj' : x.length - 1 - j < x.length := by omega
      rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj']
      congr 1
      by_cases hjl : j < l - 1
      · exact (hall j hjl).symm |> fun heq => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            List.getElem?_eq_getElem hj'] using heq
      · by_cases hmir : x.length - 1 - j < l - 1
        · have hsym := hall (x.length - 1 - j) hmir
          have hidx : x.length - 1 - (x.length - 1 - j) = j := by omega
          simpa [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            List.getElem?_eq_getElem hj'] using hsym
        · have heq : x.length - 1 - j = j := by omega
          simp [heq]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · intro hrev j hj
    have hjx : j < x.length := by omega
    have hmirx : x.length - 1 - j < x.length := by omega
    have hget := hrev j
    rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem hjx,
      List.getElem?_eq_getElem hmirx, Option.some.injEq] at hget
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx,
      List.getElem?_eq_getElem hmirx] using hget.symm

private theorem palindrome_body_spec {w l r : ℕ} {x : List Bool} {d0 : Data 7}
    (hfit : InputFits w (x.map Bool.toNat)) (hl1 : 1 ≤ l) (hlt : l < r) (hrn : r ≤ x.length)
    (hmem : d0.mem = (Data.init (x.map Bool.toNat) : Data 7).mem)
    (hr0 : d0.regs palR0 = 0) (hr1 : d0.regs palROne = 1)
    (hl : d0.regs palRLeft = l) (hr : d0.regs palRRight = r) (hans : d0.regs palRAns ≤ 1) :
    ∃ d1, ExecWithin w palindromeBody d0 d1 8 ∧
      d1.mem = d0.mem ∧ d1.regs palR0 = 0 ∧ d1.regs palROne = 1 ∧
      d1.regs palRLeft = l + 1 ∧ d1.regs palRRight = r - 1 ∧ d1.regs palRAns ≤ 1 ∧
      (d1.regs palRAns = 1 ↔
        d0.regs palRAns = 1 ∧ x[l - 1]'(by omega) = x[r - 1]'(by omega)) := by
  have hl_lt_x : l - 1 < x.length := by omega
  have hr_lt_x : r - 1 < x.length := by omega
  have hlen : x.length < 2 ^ w := by simpa only [Fits, List.length_map] using hfit.1
  have hfit_l1 : Fits w (l + 1) := by
    unfold Fits
    omega
  have hfit_r1 : Fits w (r - 1) := by
    unfold Fits
    omega
  have hmem_at : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ x.length),
      d0.mem k = (x[k - 1]'(by omega)).toNat := fun {k} hk1 hkn => by
    conv_lhs => rw [hmem, show k = (k - 1) + 1 by omega]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    rfl
  let d_a := d0.set palRA (d0.mem l)
  let d_b := d_a.set palRB (d0.mem r)
  have h1 : ExecWithin (B := .additive) w (.op (.load palRA palRLeft)) d0 d_a 1 := by
    simpa only [d_a, hl] using
      ExecWithin.load (B := .additive) (w := w) (x := d0) (d := palRA) (a := palRLeft)
  have h2 : ExecWithin (B := .additive) w (.op (.load palRB palRRight)) d_a d_b 1 := by
    have hval : d_a.mem (d_a.regs palRRight) = d0.mem r := by simp [d_a, Data.set, hr]
    simpa only [d_b, hval] using
      ExecWithin.load (B := .additive) (w := w) (x := d_a) (d := palRB) (a := palRRight)
  have hba : d_b.regs palRA = x[l - 1].toNat := by simp [d_b, d_a, Data.set, hmem_at hl1 (by omega)]
  have hbb : d_b.regs palRB = x[r - 1].toNat := by simp [d_b, Data.set, hmem_at (by omega) hrn]
  let d_c := if x[l - 1] = x[r - 1] then d_b else d_b.set palRAns 0
  have hbr : ExecWithin (B := .additive) w
      (.branch (.eq palRA palRB) (.op (.copy palR0 palR0)) (.op (.const palRAns 0))) d_b d_c 4 := by
    by_cases heq : x[l - 1] = x[r - 1]
    · have hhold : (Cond.eq palRA palRB).Holds d_b := by simp [Cond.Holds, hba, hbb, heq]
      have hcp : ExecWithin (B := .additive) w (.op (.copy palR0 palR0)) d_b d_b 1 := by
        simpa only [show d_b.set palR0 (d_b.regs palR0) = d_b by ext <;> simp [Data.set]] using
          ExecWithin.copy (B := .additive) (w := w) (x := d_b) (d := palR0) (s := palR0)
      simpa only [d_c, heq, ↓reduceIte] using (ExecWithin.branch_pos hhold hcp).mono (by omega)
    · have hnhold : ¬ (Cond.eq palRA palRB).Holds d_b := by
        simp only [Cond.holds_eq, hba, hbb]
        intro h
        exact heq (by cases hx1 : x[l - 1] <;> cases hx2 : x[r - 1] <;> simp_all)
      simpa only [d_c, heq, ↓reduceIte] using
        (ExecWithin.branch_neg hnhold (ExecWithin.const (fits_zero w))).mono (by omega)
  have hmc : d_c.mem = d0.mem := by by_cases heq : x[l - 1] = x[r - 1] <;> simp [d_c, d_b, d_a, heq]
  have hc0 : d_c.regs palR0 = 0 := by
    by_cases heq : x[l - 1] = x[r - 1] <;> simpa [d_c, d_b, d_a, heq, Data.set] using hr0
  have hc1 : d_c.regs palROne = 1 := by
    by_cases heq : x[l - 1] = x[r - 1] <;> simpa [d_c, d_b, d_a, heq, Data.set] using hr1
  have hcl : d_c.regs palRLeft = l := by
    by_cases heq : x[l - 1] = x[r - 1] <;> simp [d_c, d_b, d_a, heq, Data.set, hl]
  have hcr : d_c.regs palRRight = r := by
    by_cases heq : x[l - 1] = x[r - 1] <;> simp [d_c, d_b, d_a, heq, Data.set, hr]
  let d_l := d_c.set palRLeft (l + 1)
  let d_r := d_l.set palRRight (r - 1)
  have ha : ExecWithin w (palAdd palRLeft palRLeft palROne) d_c d_l 1 :=
    ExecWithin.alu
      (by change some (d_c.regs palRLeft + d_c.regs palROne) = _; rw [hcl, hc1]) hfit_l1
  have hs : ExecWithin w (palSub palRRight palRRight palROne) d_l d_r 1 :=
    ExecWithin.alu (by
      change some (d_l.regs palRRight - d_l.regs palROne) = _
      have hrl : d_l.regs palRRight = r := by simpa [d_l, Data.set] using hcr
      have h1l : d_l.regs palROne = 1 := by simpa [d_l, Data.set] using hc1
      rw [hrl, h1l]) hfit_r1
  refine ⟨d_r, (h1.seq (h2.seq (hbr.seq (ha.seq hs)))).mono (by omega),
    by simp [d_r, d_l, hmc],
    by simpa [d_r, d_l, Data.set] using hc0,
    by simpa [d_r, d_l, Data.set] using hc1,
    by simp [d_r, d_l, Data.set],
    by simp [d_r, Data.set], ?_, ?_⟩
  · by_cases heq : x[l - 1] = x[r - 1] <;>
      simp [d_r, d_l, d_c, d_b, d_a, Data.set, heq, hans]
  · by_cases heq : x[l - 1] = x[r - 1] <;>
      simp [d_r, d_l, d_c, d_b, d_a, Data.set, heq]

private theorem palindrome_loop_spec {w : ℕ} {x : List Bool}
    (hfit : InputFits w (x.map Bool.toNat)) :
    ∀ (d : ℕ) (l r : ℕ) (d0 : Data 7),
      r - l ≤ d → 1 ≤ l → r ≤ x.length → l + r = x.length + 1 →
      d0.mem = (Data.init (x.map Bool.toNat) : Data 7).mem →
      d0.regs palR0 = 0 → d0.regs palROne = 1 →
      d0.regs palRLeft = l → d0.regs palRRight = r → d0.regs palRAns ≤ 1 →
      (d0.regs palRAns = 1 ↔ ∀ j < l - 1, x.getD j false = x.getD (x.length - 1 - j) false) →
      ∃ y, ExecWithin w (.loop (.lt palRLeft palRRight) palindromeBody) d0 y (10 * d + 2) ∧
        y.regs palRAns ≤ 1 ∧ (y.regs palRAns = 1 ↔ x.reverse = x) := by
  intro d
  induction d with
  | zero =>
    intro l r d0 hdiff hl1 hrn hsum hmem _ _ hl hr hans hiff
    have hnotlt : ¬ (Cond.lt palRLeft palRRight).Holds d0 := by
      simp only [Cond.holds_lt, hl, hr]
      omega
    exact ⟨d0, (ExecWithin.loop_exit hnotlt).mono (by omega), hans,
      hiff.trans (palindrome_prefix_iff_reverse hl1 hsum (by omega))⟩
  | succ d ih =>
    intro l r d0 hdiff hl1 hrn hsum hmem hr0 hr1 hl hr hans hiff
    by_cases hlt : l < r
    · have hl_lt_x : l - 1 < x.length := by omega
      have hr_lt_x : r - 1 < x.length := by omega
      obtain ⟨d1, hb_ex, hm1, h01, h11, hl1', hr1', hans1, hiff1⟩ :=
        palindrome_body_spec hfit hl1 hlt hrn hmem hr0 hr1 hl hr hans
      have hiff_next : d1.regs palRAns = 1 ↔
          ∀ j < (l + 1) - 1, x.getD j false = x.getD (x.length - 1 - j) false := by
        rw [hiff1, hiff]
        have hidx : x.length - 1 - (l - 1) = r - 1 := by omega
        constructor
        · rintro ⟨hall, hcur⟩ j hj
          rcases Nat.lt_or_eq_of_le (by omega : j ≤ l - 1) with hjl | rfl
          · exact hall j hjl
          · simpa [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_lt_x,
              List.getElem?_eq_getElem hr_lt_x] using hcur
        · intro hall
          refine ⟨fun j hj => hall j (by omega), ?_⟩
          simpa [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_lt_x,
            List.getElem?_eq_getElem hr_lt_x] using hall (l - 1) (by omega)
      obtain ⟨y, hloop_y, hy_le, hy_iff⟩ := ih (l + 1) (r - 1) d1 (by omega) (by omega) (by omega)
        (by omega) (hm1.trans hmem) h01 h11 hl1' hr1' hans1 hiff_next
      have hcond : (Cond.lt palRLeft palRRight).Holds d0 := by
        simp only [Cond.holds_lt, hl, hr]
        exact hlt
      exact ⟨y, (ExecWithin.loop_iter hcond hb_ex hloop_y).mono (by omega), hy_le, hy_iff⟩
    · have hnotlt : ¬ (Cond.lt palRLeft palRRight).Holds d0 := by
        simp only [Cond.holds_lt, hl, hr]
        exact hlt
      exact ⟨d0, (ExecWithin.loop_exit hnotlt).mono (by omega), hans,
        hiff.trans (palindrome_prefix_iff_reverse hl1 hsum hlt)⟩

end PalindromeProgram

/-- Binary palindromes are decided on an additive word RAM in linear time and constant write space
(performing zero memory writes). -/
theorem palindrome_mem_RAMTISP_additive_linear_const :
    palindromeLang ∈ RAMTISP .additive encBits id (fun _ => 1) := by
  refine ⟨10, 1, by omega, 7, palindromeCode.program palRAns, fun x w hw hfit => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  dsimp only [encBits_apply, id_eq] at hw hfit ⊢
  have hw1 : Fits w 1 := by
    have hlw : 1 ≤ logWidth 1 x.length := by unfold logWidth; omega
    exact fits_one (by omega)
  let d0 : Data 7 := Data.init (x.map Bool.toNat)
  let d1 := d0.set palROne 1
  let d2 := d1.set palRAns 1
  let d3 := d2.set palRRight x.length
  let d4 := d3.set palRLeft 1
  have h1 : ExecWithin (B := .additive) w (.op (.const palROne 1)) d0 d1 1 := ExecWithin.const hw1
  have h2 : ExecWithin (B := .additive) w (.op (.const palRAns 1)) d1 d2 1 := ExecWithin.const hw1
  have h3 : ExecWithin (B := .additive) w (.op (.load palRRight palR0)) d2 d3 1 := by
    have hr0 : d2.regs palR0 = 0 := by simp [d2, d1, d0, Data.set, Data.init]
    have hm0 : d2.mem (d2.regs palR0) = x.length := by
      rw [hr0]; simp [d2, d1, d0, Data.set, Data.init]
    simpa only [d3, hm0] using
      (ExecWithin.load (B := .additive) (w := w) (x := d2) (d := palRRight) (a := palR0))
  have h4 : ExecWithin (B := .additive) w (.op (.const palRLeft 1)) d3 d4 1 := ExecWithin.const hw1
  obtain ⟨y, hloop, hy_le, hy_iff⟩ := palindrome_loop_spec hfit x.length 1 x.length d4
    (by omega) le_rfl le_rfl (by omega) (by simp [d4, d3, d2, d1, d0, Data.set])
    (by simp [d4, d3, d2, d1, d0, Data.set, Data.init])
    (by simp [d4, d3, d2, d1, Data.set])
    (by simp [d4, Data.set])
    (by simp [d4, d3, Data.set])
    (by simp [d4, d3, d2, Data.set])
    (by simp [d4, d3, d2, Data.set])
  obtain ⟨n, hn, hex⟩ := h1.seq (h2.seq (h3.seq (h4.seq hloop)))
  obtain ⟨ts, hts⟩ := hex.exists_trace
  have htsW : Probe.writes ts ⊆ ∅ := by
    rw [TraceExec.writes_eq_empty_of_noStore noStore_palindromeCode hts]
  exact ⟨y.regs palRAns, n + 1, ∅, hts.executesInWriteSpace htsW palRAns,
    by omega, by simp, hy_le, hy_iff⟩

/-- Polylogarithmic space `(⌊log₂ n⌋ + 1) ^ d` lies inside `⌊n ^ δ⌋₊` space for every `δ > 0`. -/
theorem RAMTISP_polylog_subset_rpow {B : Basis} {t : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    RAMTISP B enc t (fun n => (Nat.log2 n + 1) ^ d) ⊆
      RAMTISP B enc t (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨K, _, hK⟩ := Nat.exists_size_add_one_pow_le_mul_rpow d hδ
  set C : ℕ := ⌈K * (2 : ℝ) ^ δ⌉₊ + 1
  refine RAMTISP_mono_of_le_mul_add (C := C)
    (fun n => (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log2_zero, Nat.zero_add, one_pow, C]
    omega
  · have hlog : Nat.log2 n ≤ Nat.size n := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_lt_of_lt_pow hn.ne' (Nat.size_le.mp le_rfl)).le
    have hpow : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤ (K * (2 : ℝ) ^ δ) * (n : ℝ) ^ δ := by
      have h1 : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤ ((Nat.size n + 1 : ℕ) : ℝ) ^ d := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) d
      have h2 : ((n : ℝ) + 1) ^ δ ≤ (2 : ℝ) ^ δ * (n : ℝ) ^ δ := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by norm_cast; omega) hδ.le
      calc _ ≤ K * ((n : ℝ) + 1) ^ δ := h1.trans (hK n)
        _ ≤ K * ((2 : ℝ) ^ δ * (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (K * (2 : ℝ) ^ δ) * (n : ℝ) ^ δ := by ring
    have hfl : (n : ℝ) ^ δ < (⌊(n : ℝ) ^ δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hC : K * (2 : ℝ) ^ δ ≤ C :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hfin : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤ (C : ℝ) * (⌊(n : ℝ) ^ δ⌋₊ : ℝ) + (C : ℝ) := by
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) δ]
    exact_mod_cast hfin


/-! ### 4. Flat additive instruction encodings, frame prefilter, and sparse snapshot decoder -/

section FlatWordRAMPrimitives

open _root_.Turing _root_.Turing.MultiTapeTM

/-- Universal 4-word representation of an additive word-RAM instruction, independent of the
register count `r`:
`0`: `const`, `1`: `copy`, `2`: `add`, `3`: `sub`, `4`: `load`, `5`: `store`, `6`: `jump`,
`7`: `branch eq`, `8`: `branch lt`, `9`: `halt`, `10`: `fault`/`rand`. -/
structure FlatAddInstr where
  /-- Instruction opcode tag (`0`..`10`). -/
  tag : ℕ
  /-- First operand (destination register, address register, or jump target). -/
  a : ℕ
  /-- Second operand (immediate value, source register, or comparison register). -/
  b : ℕ
  /-- Third operand (second ALU source register or branch target PC). -/
  c : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `FlatAddInstr`. -/
enc_structure encFlatAddInstr : FlatAddInstr where
  tag : encNat, a : encNat, b : encNat, c : encNat

/-- Sentinel faulting `FlatAddInstr` (tag `10`). -/
@[expose] def faultFlatInstr : FlatAddInstr := ⟨10, 0, 0, 0⟩

/-- Encode an additive Word RAM instruction as a `FlatAddInstr`. -/
@[expose] def instrToFlat {r : ℕ} : Instr .additive r → FlatAddInstr
  | .op (.const d v) => ⟨0, d.val, v, 0⟩
  | .op (.copy d s) => ⟨1, d.val, s.val, 0⟩
  | .op (.alu f d args) =>
    let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
    let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
    if f.val = .bin .add then ⟨2, d.val, (args i0).val, (args i1).val⟩
    else ⟨3, d.val, (args i0).val, (args i1).val⟩
  | .op (.load d a) => ⟨4, d.val, a.val, 0⟩
  | .op (.store a s) => ⟨5, a.val, s.val, 0⟩
  | .jump t => ⟨6, t, 0, 0⟩
  | .branch (.eq i j) t => ⟨7, i.val, j.val, t⟩
  | .branch (.lt i j) t => ⟨8, i.val, j.val, t⟩
  | .halt i => ⟨9, i.val, 0, 0⟩
  | .rand _ _ => faultFlatInstr

/-- Encode an additive Word RAM program as a list of `FlatAddInstr`. -/
@[expose] def progToFlat {r : ℕ} (p : Program .additive r) : List FlatAddInstr :=
  p.map instrToFlat

/-- Register-and-PC snapshot with register values stored as a list (independent of `r`). -/
structure FlatSnap where
  /-- Program counter. -/
  pc : ℕ
  /-- Register file stored as a list of words. -/
  regs : List ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `FlatSnap`. -/
enc_structure encFlatSnap : FlatSnap where
  pc : encNat, regs : (encList encNat)

/-- Sparse memory snapshot with register values stored as a list (independent of `r`). -/
structure FlatSparseSnap where
  /-- Program counter. -/
  pc : ℕ
  /-- Register file stored as a list of words. -/
  regs : List ℕ
  /-- Strictly sorted list of written `(addr, val)` memory entries. -/
  writes : List RAMWriteEntry
  deriving DecidableEq

/-- Framed tuple encoding of `FlatSparseSnap`. -/
enc_structure encFlatSparseSnap : FlatSparseSnap where
  pc : encNat, regs : (encList encNat), writes : (encList encRAMWriteEntry)


/-- Initial flat sparse snapshot for an `r`-register program. -/
@[expose] def flatInitSparseSnap (r : ℕ) : FlatSparseSnap := ⟨0, List.replicate r 0, []⟩

/-- Convert a `FlatSparseSnap` to a `RAMSparseSnapshot r`. -/
@[expose] def FlatSparseSnap.toRAMSparse (r : ℕ) (s : FlatSparseSnap) : RAMSparseSnapshot r :=
  ⟨s.pc, fun i => s.regs.getD i.val 0, s.writes⟩

/-- Convert a `RAMSparseSnapshot r` to a `FlatSparseSnap`. -/
@[expose] def FlatSparseSnap.ofRAMSparse {r : ℕ} (s : RAMSparseSnapshot r) : FlatSparseSnap :=
  ⟨s.pc, List.ofFn s.regs, s.writes⟩

/-- `toRAMSparse` is left inverse to `ofRAMSparse`. -/
theorem toRAMSparse_ofRAMSparse {r : ℕ} (s : RAMSparseSnapshot r) :
    (FlatSparseSnap.ofRAMSparse s).toRAMSparse r = s := by
  rcases s with ⟨pc, regs, writes⟩
  simp only [FlatSparseSnap.ofRAMSparse, FlatSparseSnap.toRAMSparse, RAMSparseSnapshot.mk.injEq,
    true_and, and_true]
  funext i
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- `ofRAMSparse` is left inverse to `toRAMSparse` on length-`r` lists. -/
theorem ofRAMSparse_toRAMSparse {r : ℕ} {s : FlatSparseSnap} (h : s.regs.length = r) :
    FlatSparseSnap.ofRAMSparse (s.toRAMSparse r) = s := by
  rcases s with ⟨pc, regs, writes⟩
  simp only [FlatSparseSnap.ofRAMSparse, FlatSparseSnap.toRAMSparse, FlatSparseSnap.mk.injEq,
    true_and, and_true]
  apply List.ext_getElem (by simp [h])
  intro j hj _
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < regs.length)]

/-- Maximum jump/branch target PC referenced by a `FlatAddInstr`. -/
@[expose] def instrMaxPC (ins : FlatAddInstr) : ℕ :=
  if ins.tag == 6 then ins.a else if ins.tag == 7 || ins.tag == 8 then ins.c else 0

/-- Upper bound on all reachable PCs of a flat additive program. -/
@[expose] def maxProgPC (prog : List FlatAddInstr) : ℕ :=
  prog.length + listMax instrMaxPC prog

/-- Any continuing step lands at a PC at most `maxProgPC`. -/
theorem next_pc_le_maxProgPC {r w : ℕ} {p : Program .additive r} {u t : State r}
    (h : Next w p u t) : t.pc ≤ maxProgPC (progToFlat p) := by
  unfold Next step at h
  cases hp : p[u.pc]? with
  | none => simp [hp] at h
  | some ins =>
    rw [hp] at h
    have hlt : u.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
    have hmem : instrToFlat ins ∈ progToFlat p :=
      List.mem_map.mpr ⟨ins, List.mem_of_getElem? hp, rfl⟩
    have hlen : (progToFlat p).length = p.length := List.length_map _
    have hle_max : instrMaxPC (instrToFlat ins) ≤ listMax instrMaxPC (progToFlat p) :=
      le_listMax hmem
    unfold maxProgPC; rw [hlen]
    cases ins with
    | op o =>
      cases ho : o.eval w u.data with
      | none => simp [ho] at h
      | some d => dsimp only at h; rw [ho] at h; cases h; dsimp only; omega
    | jump target =>
      cases h
      simp only [instrToFlat, instrMaxPC, beq_self_eq_true, ↓reduceIte] at hle_max
      dsimp only; omega
    | branch c target =>
      cases h
      have hmc : instrMaxPC (instrToFlat (.branch c target)) = target := by
        cases c <;> simp [instrToFlat, instrMaxPC]
      rw [hmc] at hle_max
      dsimp only; split_ifs <;> omega
    | halt _ | rand _ _ => simp at h

/-- Encoded `FlatSnap` length is at most `additiveTraceSnapBound`. -/
theorem length_encFlatSnap_le {maxPC r w : ℕ} (snap : FlatSnap)
    (hpc : snap.pc ≤ maxPC) (hlen : snap.regs.length = r) (hregs : ∀ v ∈ snap.regs, v < 2 ^ w) :
    (encFlatSnap snap).length ≤ additiveTraceSnapBound maxPC r w := by
  have hpc_len : (encNat snap.pc).length ≤ Nat.size maxPC := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hpc
  have hregs_len : (encList encNat snap.regs).length ≤ r * (2 * w + 1) := by
    rw [← hlen]
    exact length_encList_le encNat snap.regs fun v hv => length_encNat_le_of_lt_two_pow (hregs v hv)
  rw [encFlatSnap_apply, encFlatSnapFields, length_encProd]
  dsimp only [additiveTraceSnapBound]
  omega


/-- Tail and strict-ordering properties of `writesStrictlySorted`. -/
theorem writesStrictlySorted_tail {e : RAMWriteEntry} {rest : List RAMWriteEntry}
    (h : RAMSparseSnapshot.writesStrictlySorted (e :: rest) = true) :
    RAMSparseSnapshot.writesStrictlySorted rest = true ∧
      ∀ e' ∈ rest, e.addr < e'.addr := by
  induction rest generalizing e with
  | nil => exact ⟨rfl, fun _ hmem => by simp at hmem⟩
  | cons e2 t ih =>
    simp only [RAMSparseSnapshot.writesStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsort, hlt⟩ := ih h.2
    refine ⟨h.2, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | ht
    · exact h.1
    · exact h.1.trans (hlt e' ht)

/-- `applyWrites` lookup formula for strictly sorted writes. -/
theorem applyWrites_eq_of_strictlySorted (base : ℕ → ℕ) :
    ∀ (ws : List RAMWriteEntry), RAMSparseSnapshot.writesStrictlySorted ws = true →
      ∀ a : ℕ,
        RAMSparseSnapshot.applyWrites base ws a =
          match ws.find? (fun e => decide (e.addr = a)) with
          | some e => e.val
          | none => base a
  | [], _, _ => rfl
  | e :: rest, hsort, a => by
    obtain ⟨hrest_sort, hlt⟩ := writesStrictlySorted_tail hsort
    rw [RAMSparseSnapshot.applyWrites, applyWrites_eq_of_strictlySorted _ rest hrest_sort a,
      List.find?_cons]
    by_cases hea : e.addr = a
    · subst hea
      have hnone : rest.find? (fun x => decide (x.addr = e.addr)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have := hlt x hx
        simp [show x.addr ≠ e.addr by omega]
      simp [hnone]
    · simp only [hea, decide_false, Function.update_of_ne (Ne.symm hea)]


private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInO f encA encB T S
private abbrev TMPoly {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-- `List.set` on `List ℕ` at a binary index is computable in polynomial time. -/
theorem listSet_polyTime :
    MultiTapeTM.ComputableInPolyTime (fun (xs, idx, val) => xs.set idx val)
      (encProd (encList encNat) (encProd encNat encNat)) (encList encNat) := by
  open MultiTapeTM.ComputableInPolyTime in
  let encIn := encProd (encList encNat) (encProd encNat encNat)
  have hxs := fst (encList encNat) (encProd encNat encNat)
  have hidx := (fst encNat encNat).comp (snd (encList encNat) (encProd encNat encNat))
  have hval := (snd encNat encNat).comp (snd (encList encNat) (encProd encNat encNat))
  have hzip : TMPoly (fun q : List ℕ × (ℕ × ℕ) => q.1.zipIdx 0) encIn
      (encList (encProd encNat encUnary)) :=
    (zipIdx encNat).comp hxs
  have hbody : TMPoly
      (fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        if r.2.2 == r.1.2.1 then r.1.2.2 else r.2.1)
      (encProd encIn (encProd encNat encUnary)) encNat := by
    have hq := fst encIn (encProd encNat encUnary)
    have hp := snd encIn (encProd encNat encUnary)
    exact (beq (unary_to_binary.comp ((snd encNat encUnary).comp hp)) (hidx.comp hq)).ite'
      (hval.comp hq) ((fst encNat encUnary).comp hp)
  have hset : TMPoly (fun q : List ℕ × (ℕ × ℕ) =>
      (q.1.zipIdx 0).map fun p => if p.2 == q.2.1 then q.2.2 else p.1) encIn (encList encNat) :=
    mapWithInput hzip hbody
  refine hset.of_enc_eq fun ⟨xs, idx, val⟩ => congrArg (encList encNat) ?_
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_set]
  by_cases hji : j = idx
  · subst hji; simp
  · simp [hji, Ne.symm hji]

/-- Extract both conjuncts from `(if b then x else false) = true`. -/
private theorem ite_false_eq_true {b x : Bool} (h : (if b = true then x else false) = true) :
    b = true ∧ x = true := by
  cases b <;> simp_all

end FlatWordRAMPrimitives

section SparseSnapDecoder

open _root_.Turing _root_.Turing.MultiTapeTM

private def decodeRAMWriteEntry (u : List Bool) : RAMWriteEntry :=
  ⟨ofBits (undelimit u), ofBits (dropDelimited u)⟩

private theorem decodeRAMWriteEntry_enc (e : RAMWriteEntry) :
    decodeRAMWriteEntry (encRAMWriteEntry e) = e := by
  rcases e with ⟨a, v⟩
  unfold decodeRAMWriteEntry
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]
  simp only [encNat_apply]
  exact congrArg₂ RAMWriteEntry.mk (Nat.foldr_bit_bits a) (Nat.foldr_bit_bits v)

/-- Encoded `RAMWriteEntry` length is at most `3 * w + 1`. -/
theorem length_encRAMWriteEntry_le (w : ℕ) (e : RAMWriteEntry)
    (ha : Fits w e.addr) (hv : Fits w e.val) :
    (encRAMWriteEntry e).length ≤ 3 * w + 1 := by
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd]
  dsimp only
  have h1 : (encNat e.addr).length ≤ w := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr ha
  have h2 : (encNat e.val).length ≤ w := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hv
  omega

private theorem length_encRAMWriteEntry_decode_le (u : List Bool) :
    (encRAMWriteEntry (decodeRAMWriteEntry u)).length ≤ 3 * u.length + 1 := by
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd]
  dsimp only [decodeRAMWriteEntry]
  have h1 : (encNat (ofBits (undelimit u))).length ≤ u.length :=
    (MultiTapeTM.length_encNat_ofBits_le _).trans (length_undelimit_le u)
  have h2 : (encNat (ofBits (dropDelimited u))).length ≤ u.length :=
    (MultiTapeTM.length_encNat_ofBits_le _).trans (length_dropDelimited_le u)
  omega

private theorem decodeRAMWriteEntry_polyTime :
    TMPoly decodeRAMWriteEntry encBits encRAMWriteEntry := by
  open MultiTapeTM.ComputableInPolyTime in
  have ha := bitsToNat.comp (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime
  have hv := bitsToNat.comp (ComputableInDegree.of_dropDelimited
    (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime
  exact encRAMWriteEntry_mk_polyTime ha hv

/-- Single-element fold step checking strict sorting and `Fits w`. -/
private def writesWFStep (st : Bool × Bool × ℕ × ℕ) (e : RAMWriteEntry) :
    Bool × Bool × ℕ × ℕ :=
  let (ok, hasPrev, prevAddr, w) := st
  let ok' := ok && (!hasPrev || decide (prevAddr < e.addr)) &&
    decide (Fits w e.addr) && decide (Fits w e.val)
  (ok', (true, (e.addr, w)))

/-- Boolean checker for `writesStrictlySorted` and `Fits w` bounds. -/
private def checkWritesWF (w : ℕ) (ws : List RAMWriteEntry) : Bool :=
  (ws.foldl writesWFStep (true, (false, (0, w)))).1

/-- Exact specification of `checkWritesWF`. -/
private theorem checkWritesWF_iff (w : ℕ) (ws : List RAMWriteEntry) :
    checkWritesWF w ws = true ↔
      RAMSparseSnapshot.writesStrictlySorted ws = true ∧
      ∀ e ∈ ws, Fits w e.addr ∧ Fits w e.val := by
  have haux : ∀ (l : List RAMWriteEntry) (ok hasPrev : Bool) (prevAddr : ℕ),
      (l.foldl writesWFStep (ok, (hasPrev, (prevAddr, w)))).1 = true ↔
        ok = true ∧
        (hasPrev = true → ∀ e ∈ l, prevAddr < e.addr) ∧
        RAMSparseSnapshot.writesStrictlySorted l = true ∧
        ∀ e ∈ l, Fits w e.addr ∧ Fits w e.val := by
    intro l
    induction l with
    | nil =>
      intro ok hasPrev prevAddr
      simp [RAMSparseSnapshot.writesStrictlySorted]
    | cons a rest ih =>
      intro ok hasPrev prevAddr
      rw [List.foldl_cons, writesWFStep, ih]
      constructor
      · rintro ⟨hok', hlt_rest, hsort_rest, hfit_rest⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hok'
        obtain ⟨⟨⟨hok, hprev⟩, ha_fit⟩, hv_fit⟩ := hok'
        refine ⟨hok, fun hp e he => ?_, ?_, fun e he => ?_⟩
        · rcases List.mem_cons.mp he with rfl | hmem
          · rcases hprev with hne | hlt
            · simp [hp] at hne
            · exact hlt
          · have ha_lt : prevAddr < a.addr := by
              rcases hprev with hne | hlt
              · simp [hp] at hne
              · exact hlt
            exact ha_lt.trans (hlt_rest rfl e hmem)
        · cases rest with
          | nil => rfl
          | cons b t =>
            simp only [RAMSparseSnapshot.writesStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hlt_rest rfl b List.mem_cons_self, hsort_rest⟩
        · rcases List.mem_cons.mp he with rfl | hmem
          · exact ⟨ha_fit, hv_fit⟩
          · exact hfit_rest e hmem
      · rintro ⟨hok, hprev, hsort, hfit⟩
        have ha_f := hfit a List.mem_cons_self
        have hprev_b : (!hasPrev || decide (prevAddr < a.addr)) = true := by
          cases hasPrev
          · rfl
          · simp [hprev rfl a List.mem_cons_self]
        have hsort_tail : RAMSparseSnapshot.writesStrictlySorted rest = true ∧
            ∀ e ∈ rest, a.addr < e.addr := writesStrictlySorted_tail hsort
        refine ⟨by simp [hok, hprev_b, ha_f.1, ha_f.2],
          fun _ e he => hsort_tail.2 e he, hsort_tail.1,
          fun e he => hfit e (List.mem_cons_of_mem a he)⟩
  simpa only [checkWritesWF, Bool.false_eq_true, false_implies, true_and] using
    haux ws true false 0

/-- Total verified decoder from raw bits to `Option FlatSparseSnap`. -/
def decodeFlatSparseSnap (maxPC r w : ℕ) (raw : List Bool) : Option FlatSparseSnap :=
  let pcRaw := undelimit raw
  let rest1 := dropDelimited raw
  let regsRaw := undelimit rest1
  let writesRaw := dropDelimited rest1
  if decide (pcRaw.length ≤ maxPC.size) && decide (regsRaw.length ≤ r * (2 * w + 1) + 4) then
    let pc := ofBits pcRaw
    let regs := (frames regsRaw).map ofBits
    let hdrOk := decide (pc ≤ maxPC) && decide (regs.length = r) &&
      regs.all (fun v => decide (Fits w v))
    if hdrOk && prefilterFrames (3 * w + 2) raw.length writesRaw then
      let writes := (frames writesRaw).map decodeRAMWriteEntry
      if checkWritesWF w writes then some ⟨pc, regs, writes⟩ else none
    else none
  else none

/-- Soundness of `decodeFlatSparseSnap`. -/
theorem decodeFlatSparseSnap_sound {maxPC r w : ℕ} {raw : List Bool} {s : FlatSparseSnap}
    (h : decodeFlatSparseSnap maxPC r w raw = some s) :
    s.pc ≤ maxPC ∧ s.regs.length = r ∧ (s.toRAMSparse r).WellFormed w ∧
    s.writes.length ≤ raw.length ∧
    (∀ e ∈ s.writes, (encRAMWriteEntry e).length ≤ 3 * w + 1) ∧
    (encFlatSnap ⟨s.pc, s.regs⟩).length ≤ additiveTraceSnapBound maxPC r w := by
  unfold decodeFlatSparseSnap at h
  dsimp only at h
  split_ifs at h with hlen hpre hwf
  simp only [Option.some.injEq] at h; subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
  obtain ⟨⟨⟨hpc, hrlen⟩, hregs_fit⟩, hpf⟩ := hpre
  obtain ⟨hsort, hws_fit⟩ := (checkWritesWF_iff w _).mp hwf
  have hwf_ram : (FlatSparseSnap.toRAMSparse r ⟨ofBits (undelimit raw),
      (frames (undelimit (dropDelimited raw))).map ofBits,
      (frames (dropDelimited (dropDelimited raw))).map decodeRAMWriteEntry⟩).WellFormed w := by
    refine ⟨fun i => ?_, hsort, hws_fit⟩
    dsimp only [FlatSparseSnap.toRAMSparse]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hregs_fit _ (List.getElem_mem _)
  refine ⟨hpc, hrlen, hwf_ram, ?_, fun e he => ?_, ?_⟩
  · rw [List.length_map]; exact (prefilterFrames_sound hpf).1
  · exact length_encRAMWriteEntry_le w e (hws_fit e he).1 (hws_fit e he).2
  · exact length_encFlatSnap_le _ hpc hrlen hregs_fit

/-- Completeness of `decodeFlatSparseSnap` on valid encodings. -/
theorem decodeFlatSparseSnap_enc {maxPC r w : ℕ} (s : FlatSparseSnap)
    (hpc : s.pc ≤ maxPC) (hrlen : s.regs.length = r)
    (hwf : (s.toRAMSparse r).WellFormed w) :
    decodeFlatSparseSnap maxPC r w (encFlatSparseSnap s) = some s := by
  unfold decodeFlatSparseSnap
  have henc : encFlatSparseSnap s =
      delimit (encNat s.pc) ++ (delimit (encList encNat s.regs) ++
        encList encRAMWriteEntry s.writes) := by
    rw [encFlatSparseSnap_apply, encFlatSparseSnapFields, encProd_apply, encProd_apply]
  have h1 : undelimit (encFlatSparseSnap s) = encNat s.pc := by
    rw [henc, undelimit_delimit_append]
  have h2 : dropDelimited (encFlatSparseSnap s) =
      delimit (encList encNat s.regs) ++ encList encRAMWriteEntry s.writes := by
    rw [henc, dropDelimited_delimit_append]
  have h3 : undelimit (dropDelimited (encFlatSparseSnap s)) = encList encNat s.regs := by
    rw [h2, undelimit_delimit_append]
  have h4 :
      dropDelimited (dropDelimited (encFlatSparseSnap s)) = encList encRAMWriteEntry s.writes := by
    rw [h2, dropDelimited_delimit_append]
  have hpc_len : (encNat s.pc).length ≤ maxPC.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hpc
  have hregs_fit : ∀ v ∈ s.regs, Fits w v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hi := hwf.1 ⟨j, by omega⟩
    simpa only [FlatSparseSnap.toRAMSparse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some] using hi
  have hregs_len : (encList encNat s.regs).length ≤ r * (2 * w + 1) + 4 := by
    have hle := length_encList_le encNat s.regs (b := w) fun v hv => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (hregs_fit v hv)
    rw [hrlen] at hle
    omega
  have hpc_dec : ofBits (encNat s.pc) = s.pc := Nat.foldr_bit_bits s.pc
  have hregs_dec : (frames (encList encNat s.regs)).map ofBits = s.regs := by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id s.regs]
    exact List.map_congr_left fun v _ => Nat.foldr_bit_bits v
  have hws_dec : (frames (encList encRAMWriteEntry s.writes)).map decodeRAMWriteEntry = s.writes :=
      by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id s.writes]
    exact List.map_congr_left fun e _ => decodeRAMWriteEntry_enc e
  have hws_len_le : s.writes.length ≤ (encFlatSparseSnap s).length := by
    have hsub : ∀ l : List RAMWriteEntry, l.length ≤ (encList encRAMWriteEntry l).length := by
      intro l
      induction l with
      | nil => simp
      | cons _ _ ih =>
        rw [encList_cons, List.length_append, length_delimit]
        simp
        omega
    have hle := hsub s.writes
    rw [henc, List.length_append, List.length_append]
    omega
  have hpf : prefilterFrames (3 * w + 2) (encFlatSparseSnap s).length
      (encList encRAMWriteEntry s.writes) = true := by
    rw [MultiTapeTM.encList_eq_encList_bits_map encRAMWriteEntry s.writes]
    refine prefilterFrames_encList (s.writes.map encRAMWriteEntry)
      (by rw [List.length_map]; exact hws_len_le) fun u hu => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact (length_encRAMWriteEntry_le w e (hwf.2.2 e he).1 (hwf.2.2 e he).2).trans (by omega)
  have hall_fit : s.regs.all (fun v => decide (Fits w v)) = true :=
    List.all_eq_true.mpr fun v hv => decide_eq_true (hregs_fit v hv)
  have hwf_b : checkWritesWF w s.writes = true := (checkWritesWF_iff w s.writes).mpr hwf.2
  dsimp only
  rw [h1, h3, h4, decide_eq_true hpc_len, decide_eq_true hregs_len]
  simp only [Bool.and_self, ↓reduceIte, hpc_dec, hregs_dec, hws_dec, hpc, hrlen,
    decide_true, hall_fit, hpf, hwf_b]

/-- Input encoding for `decodeFlatSparseSnap`. -/
abbrev encDecSnapIn : ((ℕ × ℕ) × (ℕ × List Bool)) ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encNat encBits)

/-- Width parameter for `decodeFlatSparseSnap` complexity bounds. -/
@[expose] def decSnapW (q : (ℕ × ℕ) × (ℕ × List Bool)) : ℕ :=
  let ((maxPC, r), (w, raw)) := q
  maxPC.size + r + w + Nat.size (raw.length + w + 1) + 1

/-- Time/space bound function for `decodeFlatSparseSnap`. -/
@[expose] def decSnapT (d : ℕ) (q : (ℕ × ℕ) × (ℕ × List Bool)) : ℕ :=
  let (_, (_, raw)) := q
  (encDecSnapIn q).length + (raw.length + 1) * (decSnapW q) ^ d

private theorem decSnapW_eq (q : (ℕ × ℕ) × (ℕ × List Bool)) :
    decSnapW q = q.1.1.size + q.1.2 + q.2.1 + Nat.size (q.2.2.length + q.2.1 + 1) + 1 := by
  rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem decSnapT_eq (d : ℕ) (q : (ℕ × ℕ) × (ℕ × List Bool)) :
    decSnapT d q = (encDecSnapIn q).length + (q.2.2.length + 1) * (decSnapW q) ^ d := by
  rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem decSnapW_pos (q : (ℕ × ℕ) × (ℕ × List Bool)) : 1 ≤ decSnapW q := by
  rw [decSnapW_eq]; omega

private theorem decSnapT_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (q : (ℕ × ℕ) × (ℕ × List Bool)) :
    decSnapT d₁ q ≤ decSnapT d₂ q :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (decSnapW_pos q) h)) _

/-- Shorthand for `MultiTapeTM.ComputableInO` under `encDecSnapIn` and `decSnapT`. -/
abbrev DecComp {β : Type} (f : (ℕ × ℕ) × (ℕ × List Bool) → β)
    (encB : β ↪ List Bool) (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInO f encDecSnapIn encB (decSnapT D) (decSnapT D)

private theorem dec_lift {β : Type} {encB : β ↪ List Bool}
    {f : (ℕ × ℕ) × (ℕ × List Bool) → β} {d D : ℕ} (h : d ≤ D) (hf : DecComp f encB d) :
    DecComp f encB D :=
  weaken_same hf 1 fun q => by have := decSnapT_mono h q; omega

private theorem dec_of_lin {β : Type} {encB : β ↪ List Bool}
    {f : (ℕ × ℕ) × (ℕ × List Bool) → β} {D : ℕ}
    (hf : TMCompO f encDecSnapIn encB (fun q => (encDecSnapIn q).length)
      (fun q => (encDecSnapIn q).length)) : DecComp f encB D :=
  weaken_same hf 1 fun q => by rw [decSnapT_eq]; omega

private theorem dec_prod {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : (ℕ × ℕ) × (ℕ × List Bool) → β} {g : (ℕ × ℕ) × (ℕ × List Bool) → γ} {D : ℕ}
    (hf : DecComp f encB D) (hg : DecComp g encC D) :
    DecComp (fun q => (f q, g q)) (encProd encB encC) D :=
  weaken_same (hf.prod hg) 4 fun _ => by omega

private theorem dec_const {β : Type} {encB : β ↪ List Bool} (b : β) (D : ℕ) :
    DecComp (fun _ => b) encB D :=
  dec_of_lin (MultiTapeTM.ComputableInO.const b)

private theorem dec_poly_of_W {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : (ℕ × ℕ) × (ℕ × List Bool) → α} {h : α → β} {D K k : ℕ}
    (hg : DecComp g encA D) (hbd : ∀ q, (encA (g q)).length + 1 ≤ K * (decSnapW q) ^ k)
    (hh : TMPoly h encA encB) :
    ∃ d, DecComp (fun q => h (g q)) encB (max D (k * d)) := by
  obtain ⟨d, _, hdeg⟩ := hh.exists_degree
  refine ⟨d, weaken_same (hdeg.inO.comp hg) (K ^ d + 4) fun q => ?_⟩
  have h1 : ((encA (g q)).length + 1) ^ d ≤ K ^ d * (decSnapW q) ^ (k * d) := by
    calc ((encA (g q)).length + 1) ^ d
        ≤ (K * (decSnapW q) ^ k) ^ d := Nat.pow_le_pow_left (hbd q) d
      _ = K ^ d * (decSnapW q) ^ (k * d) := by rw [mul_pow, ← pow_mul]
  have h2 : (decSnapW q) ^ (k * d) ≤ decSnapT (max D (k * d)) q := by
    have hpow := Nat.pow_le_pow_right (decSnapW_pos q) (le_max_right D (k * d))
    exact (hpow.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
  have h3 := decSnapT_mono (le_max_left D (k * d)) q
  have h4 := Nat.mul_le_mul_left (K ^ d) h2
  have hsp : (K ^ d + 4) * (decSnapT (max D (k * d)) q + 1) =
      K ^ d * decSnapT (max D (k * d)) q + 4 * decSnapT (max D (k * d)) q + K ^ d + 4 := by ring
  omega

private theorem dec_hdr_poly :
    TMPoly (fun p : (ℕ × ℕ) × (ℕ × (List Bool × List Bool)) =>
      let maxPC := p.1.1; let r := p.1.2; let w := p.2.1
      let pc := ofBits p.2.2.1
      let regs := (frames p.2.2.2).map ofBits
      (decide (pc ≤ maxPC) && decide (regs.length = r) && regs.all (fun v => decide (Fits w v)),
        (pc, regs)))
      (encProd (encProd encNat encNat) (encProd encNat (encProd encBits encBits)))
      (encProd encBool (encProd encNat (encList encNat))) := by
  open MultiTapeTM.ComputableInPolyTime in
  let encA := encProd encNat encNat
  let encB := encProd encNat (encProd encBits encBits)
  have hmaxPC := (fst encNat encNat).comp (fst encA encB)
  have hr := (snd encNat encNat).comp (fst encA encB)
  have hw := (fst encNat (encProd encBits encBits)).comp (snd encA encB)
  have hpair := (snd encNat (encProd encBits encBits)).comp (snd encA encB)
  have hpc := bitsToNat.comp ((fst encBits encBits).comp hpair)
  have hregs := (map bitsToNat).comp (computableInPolyTime_frames.comp
    ((snd encBits encBits).comp hpair))
  have hlen := unary_to_binary.comp ((length_list encNat).comp hregs)
  have hfit_all : TMPoly (fun p : (ℕ × ℕ) × (ℕ × (List Bool × List Bool)) =>
      ((frames p.2.2.2).map ofBits).all fun v => decide (Fits p.2.1 v))
      (encProd encA encB) encBool := by
    have hnot := anyWithEncoding (encA := encNat) (encL := encList encNat)
      (htest := bool_not.comp (nat_fits_polyTime (fst encNat encNat) (snd encNat encNat)))
      hw hregs
    exact (bool_not.comp hnot).of_enc_eq fun p => congrArg encBool (by
      have hall_any : ∀ (l : List ℕ) (f : ℕ → Bool), l.all f = !l.any fun x => !f x := by
        intro l f; induction l with
        | nil => rfl
        | cons x t ih => cases f x <;> simp [ih]
      simpa only [Function.comp_apply] using hall_any _ _)
  have hok := bool_and' (bool_and' (binary_le' hpc hmaxPC) (decide_eq' hlen hr)) hfit_all
  exact (hok.prod (hpc.prod hregs)).of_enc_eq fun _ => rfl

/-- `writesWFStep` is computable in polynomial time. -/
private theorem writesWFStep_polyTime :
    MultiTapeTM.ComputableInPolyTime
      (fun p : (Bool × Bool × ℕ × ℕ) × RAMWriteEntry => writesWFStep p.1 p.2)
      (encProd (encProd encBool (encProd encBool (encProd encNat encNat))) encRAMWriteEntry)
      (encProd encBool (encProd encBool (encProd encNat encNat))) := by
  open MultiTapeTM.ComputableInPolyTime in
  let encS := encProd encBool (encProd encBool (encProd encNat encNat))
  have hst := fst encS encRAMWriteEntry
  have he := snd encS encRAMWriteEntry
  have hok := (fst encBool _).comp hst
  have h1 := (snd encBool _).comp hst
  have hhp := (fst encBool (encProd encNat encNat)).comp h1
  have h2 := (snd encBool (encProd encNat encNat)).comp h1
  have hpa := (fst encNat encNat).comp h2
  have hw := (snd encNat encNat).comp h2
  have hea := encRAMWriteEntry_addr_polyTime he
  have hev := encRAMWriteEntry_val_polyTime he
  have hok' := bool_and' (bool_and' (bool_and' hok (bool_or' (bool_not.comp hhp)
    (binary_lt' hpa hea))) (nat_fits_polyTime hw hea)) (nat_fits_polyTime hw hev)
  exact (hok'.prod ((const true).prod (hea.prod hw))).of_enc_eq fun _ => rfl

private theorem listMax_enc_le_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    listMax (fun a => (encA a).length) xs ≤ (encList encA xs).length := by
  refine listMax_le fun a ha => ?_
  induction xs with
  | nil => simp at ha
  | cons b t ih =>
    rw [encList_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have := ih ht
      omega

private instance : Inhabited RAMWriteEntry := ⟨⟨0, 0⟩⟩

/-- Shared single-pass `List.foldl` complexity wrapper parameterized by a per-element/state width
bound `W q` and linear state-encoding factor `C_st`. -/
private theorem listFoldl_inO_of_width {γ α σ : Type} [Inhabited α] [Inhabited σ]
    {encG : γ ↪ List Bool} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    (init : γ → σ) (xs : γ → List α) (step : σ × α → σ) (W : γ → ℕ)
    (hinit : TMCompO init encG encS
      (fun q => (encG q).length + (W q) ^ 2) (fun q => (encG q).length + (W q) ^ 2))
    (hxs : TMCompO xs encG (encList encA) (fun q => (encG q).length) (fun q => (encG q).length))
    (hstep : TMPoly step (encProd encS encA) encS)
    (C_st : ℕ) (hW_pos : ∀ q, 1 ≤ W q)
    (hM_le : ∀ q, listMax (fun a => (encA a).length) (xs q) ≤ W q)
    (hxs_le : ∀ q, (encList encA (xs q)).length ≤ (encG q).length)
    (hst_bd : ∀ q (l : List α), l.length ≤ (xs q).length →
      (∀ a ∈ l, (encA a).length ≤ listMax (fun a => (encA a).length) (xs q)) →
      (encS (l.foldl (fun s a => step (s, a)) (init q))).length ≤ C_st * W q) :
    ∃ d : ℕ, 2 ≤ d ∧ TMCompO (fun q => (xs q).foldl (fun s a => step (s, a)) (init q)) encG encS
      (fun q => (encG q).length + ((xs q).length + 1) * (W q) ^ d)
      (fun q => (encG q).length + ((xs q).length + 1) * (W q) ^ d) := by
  obtain ⟨df, hf⟩ := computableInO_listFoldl (encA := encA) (encS := encS) step hstep
  let D := df + 2
  let K := C_st + 2
  refine ⟨D, by omega, weaken_same (hf.comp (hinit.prod hxs)) (32 * K ^ D + 32 * C_st + 64)
    fun q => ?_⟩
  dsimp only [Function.comp_apply]
  have hW1 := hW_pos q
  have hM := hM_le q
  have hmax_st : listMax (fun j =>
      (encS (((xs q).take j).foldl (fun s a => step (s, a)) (init q))).length)
      (List.range ((xs q).length + 1)) ≤ C_st * W q :=
    listMax_le fun j _ => hst_bd q _ (by simp) fun a ha =>
      le_listMax (f := fun a => (encA a).length) (List.mem_of_mem_take ha)
  have hpow : (listMax (fun j =>
      (encS (((xs q).take j).foldl (fun s a => step (s, a)) (init q))).length)
      (List.range ((xs q).length + 1)) + listMax (fun a => (encA a).length) (xs q) + 1) ^ df ≤
      K ^ D * (W q) ^ D :=
    pow_scale_le_of_pos (by dsimp only [K]; omega) hW1 (by dsimp only [D]; omega)
      (by dsimp only [K]; nlinarith)
  have hinit_len : (encS (init q)).length ≤ C_st * W q := by
    simpa only [List.foldl_nil] using hst_bd q [] (Nat.zero_le _) (fun _ h => by cases h)
  have hpair_len : (encProd encS (encList encA) (init q, xs q)).length ≤
      2 * (C_st * W q) + 1 + (encG q).length := by
    rw [length_encProd]
    dsimp only
    have := hxs_le q
    omega
  have hW_le : W q ≤ (W q) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) (W q)
  have hW2_le : (W q) ^ 2 ≤ (W q) ^ D := Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)
  have hW_N : W q ≤ ((xs q).length + 1) * (W q) ^ D :=
    hW_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hW2_N : (W q) ^ 2 ≤ ((xs q).length + 1) * (W q) ^ D :=
    hW2_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hterm : ((xs q).length + 1) * (listMax (fun j =>
      (encS (((xs q).take j).foldl (fun s a => step (s, a)) (init q))).length)
      (List.range ((xs q).length + 1)) + listMax (fun a => (encA a).length) (xs q) + 1) ^ df ≤
      K ^ D * (((xs q).length + 1) * (W q) ^ D) :=
    (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)
  set RHS := (encG q).length + ((xs q).length + 1) * (W q) ^ D
  have h1 : (32 * K ^ D + 32 * C_st + 64) * (RHS + 1) =
      32 * (K ^ D * RHS) + 32 * (C_st * RHS) + 64 * RHS + 32 * K ^ D + 32 * C_st + 64 := by ring
  have h2 : K ^ D * (((xs q).length + 1) * (W q) ^ D) ≤ K ^ D * RHS :=
    Nat.mul_le_mul_left _ (by dsimp only [RHS]; omega)
  have h3 : C_st * W q ≤ C_st * RHS :=
    Nat.mul_le_mul_left _ (hW_N.trans (by dsimp only [RHS]; omega))
  dsimp only [RHS] at h1 h2 h3 ⊢
  omega

/-- Linear-times-polylog `checkWritesWF` on `(w, ws)`. -/
private theorem computableInO_checkWritesWF :
    ∃ d : ℕ, TMCompO (fun q : ℕ × List RAMWriteEntry => checkWritesWF q.1 q.2)
      (encProd encNat (encList encRAMWriteEntry)) encBool
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1) ^ d)
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e =>
          (encRAMWriteEntry e).length) q.2 + 1) ^ d) := by
  let encSt := encProd encBool (encProd encBool (encProd encNat encNat))
  let encIn := encProd encNat (encList encRAMWriteEntry)
  let W (q : ℕ × List RAMWriteEntry) : ℕ :=
    q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1
  have hinit0 : TMCompO (fun q : ℕ × List RAMWriteEntry => (true, (false, (0, q.1))))
      encIn encSt (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    weaken_same (T' := fun q => (encIn q).length)
      ((MultiTapeTM.ComputableInO.const true).prod ((MultiTapeTM.ComputableInO.const false).prod
        ((MultiTapeTM.ComputableInO.const 0).prod (MultiTapeTM.ComputableInO.fst encNat _))))
      16 fun _ => by dsimp only [encIn]; omega
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encIn) (encA := encRAMWriteEntry)
    (encS := encSt) (fun q => (true, (false, (0, q.1)))) Prod.snd
    (fun p => writesWFStep p.1 p.2) W
    (weaken_same hinit0 1 fun _ => by omega) (MultiTapeTM.ComputableInO.snd encNat _)
    writesWFStep_polyTime 24 (fun q => by dsimp only [W]; omega) (fun q => by dsimp only [W]; omega)
    (fun q => by dsimp only [encIn]; rw [length_encProd]; omega) fun q l _ hl => by
    set M := listMax (fun e => (encRAMWriteEntry e).length) q.2
    have hinv : ∀ (xs : List RAMWriteEntry) (ok hp : Bool) (pa : ℕ),
        (encNat pa).length ≤ M → (∀ e ∈ xs, (encRAMWriteEntry e).length ≤ M) →
        (encNat (xs.foldl writesWFStep (ok, (hp, (pa, q.1)))).2.2.1).length ≤ M ∧
        (xs.foldl writesWFStep (ok, (hp, (pa, q.1)))).2.2.2 = q.1 := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hpa _; exact ⟨hpa, rfl⟩
      | cons e t ih =>
        intro ok hp pa _ hxs
        rw [List.foldl_cons, writesWFStep]
        have he : (encNat e.addr).length ≤ M := by
          have := hxs e List.mem_cons_self
          rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd] at this
          dsimp only at this
          omega
        exact ih _ true e.addr he fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    obtain ⟨hpa, hwq⟩ := hinv l true false 0 (by simp [encNat_apply]) hl
    set sf := l.foldl writesWFStep (true, (false, (0, q.1)))
    dsimp only [encSt]
    rw [length_encProd, length_encProd, length_encProd]
    have h1 := encBool_length_le_two sf.1
    have h2 := encBool_length_le_two sf.2.1
    have h3 : (encNat sf.2.2.2).length = q.1.size := by
      rw [hwq, encNat_apply, Nat.size_eq_bits_len]
    dsimp only [W]
    omega
  exact ⟨d, ((MultiTapeTM.ComputableInO.fst encBool _).comp_linear hfold).of_enc_eq fun _ => rfl⟩

private def decHdrLenOk (q : (ℕ × ℕ) × (ℕ × List Bool)) : Bool :=
  decide ((undelimit q.2.2).length ≤ q.1.1.size) &&
    decide ((undelimit (dropDelimited q.2.2)).length ≤ q.1.2 * (2 * q.2.1 + 1) + 4)

private def decSafeWrites (q : (ℕ × ℕ) × (ℕ × List Bool)) : List RAMWriteEntry :=
  if prefilterFrames (3 * q.2.1 + 2) q.2.2.length (dropDelimited (dropDelimited q.2.2)) then
    (frames (dropDelimited (dropDelimited q.2.2))).map decodeRAMWriteEntry
  else []

private theorem dec_hdr_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        if decHdrLenOk q then
          (decide (ofBits (undelimit q.2.2) ≤ q.1.1) &&
            decide (((frames (undelimit (dropDelimited q.2.2))).map ofBits).length = q.1.2) &&
            ((frames (undelimit (dropDelimited q.2.2))).map ofBits).all
              (fun v => decide (Fits q.2.1 v)),
            (ofBits (undelimit q.2.2), (frames (undelimit (dropDelimited q.2.2))).map ofBits))
        else (false, (0, [])))
        (encProd encBool (encProd encNat (encList encNat))) D := by
  have hq1 := MultiTapeTM.ComputableInO.fst (encProd encNat encNat) (encProd encNat encBits)
  have hq2 := MultiTapeTM.ComputableInO.snd (encProd encNat encNat) (encProd encNat encBits)
  have hmaxPC : DecComp (fun q => q.1.1) encNat 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.fst encNat encNat).comp_linear hq1)
  have hr : DecComp (fun q => q.1.2) encNat 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.snd encNat encNat).comp_linear hq1)
  have hw : DecComp (fun q => q.2.1) encNat 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.fst encNat encBits).comp_linear hq2)
  have hraw : DecComp (fun q => q.2.2) encBits 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.snd encNat encBits).comp_linear hq2)
  have hpcRaw : DecComp (fun q => undelimit q.2.2) encBits 2 :=
    (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear hraw
  have hregsRaw : DecComp (fun q => undelimit (dropDelimited q.2.2)) encBits 2 :=
    (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear
      ((ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
        fun _ => rfl).inO_one.comp_linear hraw)
  have hmaxPC_sz : DecComp (fun q => q.1.1.size) encNat 2 :=
    (MultiTapeTM.ComputableInO.lengthNat.comp_linear
      ((MultiTapeTM.ComputableInO.of_eq (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hmaxPC)).of_enc_eq fun q =>
      congrArg encNat (Nat.size_eq_bits_len q.1.1).symm
  have hlenOk_poly : TMPoly (fun p : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) =>
      decide (p.1.1 ≤ p.1.2) && decide (p.2.1 ≤ p.2.2.1 * (2 * p.2.2.2 + 1) + 4))
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat))) encBool := by
    open MultiTapeTM.ComputableInPolyTime in
    have h1 := fst (encProd encNat encNat) (encProd encNat (encProd encNat encNat))
    have h2 := snd (encProd encNat encNat) (encProd encNat (encProd encNat encNat))
    have hrr := (snd encNat (encProd encNat encNat)).comp h2
    exact bool_and' (binary_le' ((fst encNat encNat).comp h1) ((snd encNat encNat).comp h1))
      (binary_le' ((fst encNat _).comp h2) (binary_add' (binary_mul' ((fst encNat encNat).comp hrr)
        (binary_add' (binary_mul' (const 2) ((snd encNat encNat).comp hrr)) (const 1))) (const 4)))
  obtain ⟨dlen, hhdrLenOk⟩ := dec_poly_of_W (k := 1) (K := 32)
    (dec_prod (dec_prod (MultiTapeTM.ComputableInO.lengthNat.comp_linear hpcRaw) hmaxPC_sz)
      (dec_prod (MultiTapeTM.ComputableInO.lengthNat.comp_linear hregsRaw) (dec_prod hr hw)))
    (fun q => by
      rw [length_encProd, length_encProd, length_encProd, length_encProd]
      dsimp only [Function.comp_apply]
      have hW := decSnapW_eq q
      have h1 : (encNat (undelimit q.2.2).length).length ≤ (q.2.2.length + q.2.1 + 1).size := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size ((length_undelimit_le q.2.2).trans (by omega))
      have h3 : (encNat (undelimit (dropDelimited q.2.2)).length).length ≤
          (q.2.2.length + q.2.1 + 1).size := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size
          (((length_undelimit_le _).trans (length_dropDelimited_le q.2.2)).trans (by omega))
      have := length_encNat_le_self q.1.1.size
      have := length_encNat_le_self q.1.2
      have := length_encNat_le_self q.2.1
      simp only [pow_one]
      omega) hlenOk_poly
  let D1 := max 2 dlen
  have h2_D1 : 2 ≤ D1 := le_max_left _ _
  have hhdrLenOk1 : DecComp decHdrLenOk encBool D1 :=
    (dec_lift (d := max 2 (1 * dlen)) (D := D1) (by rw [one_mul]) hhdrLenOk).of_enc_eq
      fun _ => rfl
  have hsafeHdrIn : DecComp (fun q =>
      if decHdrLenOk q then
        ((q.1.1, q.1.2), (q.2.1, (undelimit q.2.2, undelimit (dropDelimited q.2.2))))
      else ((0, 0), (0, ([], []))))
      (encProd (encProd encNat encNat) (encProd encNat (encProd encBits encBits))) D1 :=
    weaken_same (hhdrLenOk1.ite
      (dec_prod (dec_prod (dec_lift h2_D1 hmaxPC) (dec_lift h2_D1 hr))
        (dec_prod (dec_lift h2_D1 hw) (dec_prod (dec_lift h2_D1 hpcRaw) (dec_lift h2_D1 hregsRaw))))
      (dec_const ((0, 0), (0, ([], []))) D1)) 8 fun q => by
      have h0 : (encDecSnapIn q).length ≤ decSnapT D1 q := Nat.le_add_right _ _
      split_ifs <;> omega
  obtain ⟨dhdr, hhdrRes0⟩ := dec_poly_of_W (k := 2) (K := 64) hsafeHdrIn (fun q => by
    have hW := decSnapW_eq q
    have hWsq : decSnapW q ≤ (decSnapW q) ^ 2 := Nat.le_self_pow two_ne_zero _
    rw [length_encProd, length_encProd, length_encProd, length_encProd]
    split_ifs with h
    · simp only [decHdrLenOk, Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only
      have h1 : (encNat q.1.1).length = q.1.1.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      have := length_encNat_le_self q.1.2
      have := length_encNat_le_self q.2.1
      have hrw : q.1.2 * (2 * q.2.1 + 1) ≤ 3 * (decSnapW q) ^ 2 := by
        nlinarith [decSnapW_pos q]
      simp only [encBits_apply]
      nlinarith [decSnapW_pos q]
    · simp only [encNat_apply, encBits_apply, Nat.zero_bits, List.length_nil]
      nlinarith [decSnapW_pos q]) dec_hdr_poly
  let D2 := max D1 (2 * dhdr)
  refine ⟨D2, h2_D1.trans (le_max_left _ _),
    (weaken_same ((dec_lift (D := D2) (le_max_left _ _) hhdrLenOk1).ite hhdrRes0
      (dec_const (false, (0, [])) D2)) 8 fun q => by
        have h0 : (encDecSnapIn q).length ≤ decSnapT D2 q := Nat.le_add_right _ _
        dsimp only [D2]
        split_ifs <;> omega).of_enc_eq fun q => congrArg _ (by
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl)⟩

private theorem dec_prefilter_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        prefilterFrames (3 * q.2.1 + 2) q.2.2.length (dropDelimited (dropDelimited q.2.2)))
        encBool D := by
  have hq2 := MultiTapeTM.ComputableInO.snd (encProd encNat encNat) (encProd encNat encBits)
  have hw : DecComp (fun q => q.2.1) encNat 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.fst encNat encBits).comp_linear hq2)
  have hraw : DecComp (fun q => q.2.2) encBits 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.snd encNat encBits).comp_linear hq2)
  have hrawLen : DecComp (fun q => q.2.2.length) encNat 2 :=
    MultiTapeTM.ComputableInO.lengthNat.comp_linear hraw
  have hwritesRaw : DecComp (fun q => dropDelimited (dropDelimited q.2.2)) encBits 2 :=
    (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear
      ((ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
        fun _ => rfl).inO_one.comp_linear hraw)
  obtain ⟨dw3, hw3⟩ := dec_poly_of_W (k := 1) (K := 4) hw
    (fun q => by
      have := (length_encNat_le_self q.2.1).trans (by rw [decSnapW_eq]; omega : q.2.1 ≤ decSnapW q)
      have := decSnapW_pos q
      simp only [pow_one]
      omega)
    (MultiTapeTM.ComputableInPolyTime.binary_add'
      (MultiTapeTM.ComputableInPolyTime.binary_mul' (MultiTapeTM.ComputableInPolyTime.const 3)
        MultiTapeTM.ComputableInPolyTime.id')
      (MultiTapeTM.ComputableInPolyTime.const 2))
  obtain ⟨dpf, hpf0⟩ := computableInO_prefilterFrames
  let D3 := max (max 2 dw3) dpf
  have h2_D3 : 2 ≤ D3 := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨D3, h2_D3, weaken_same (hpf0.comp (dec_prod (dec_prod
    (dec_lift (d := max 2 (1 * dw3)) (D := D3) (by dsimp only [D3]; omega) hw3)
    (dec_lift h2_D3 hrawLen)) (dec_lift h2_D3 hwritesRaw))) (8 ^ D3 * 2 + 128) fun q => ?_⟩
  dsimp only [Function.comp_apply]
  have hW1 := decSnapW_pos q
  have hwl := (length_dropDelimited_le (dropDelimited q.2.2)).trans (length_dropDelimited_le q.2.2)
  have hsz1 : (3 * q.2.1 + 2).size ≤ 4 * decSnapW q := by
    have := Nat.size_le_self (3 * q.2.1 + 2)
    have : q.2.1 + 1 ≤ decSnapW q := by rw [decSnapW_eq]; omega
    omega
  have hsz2 : q.2.2.length.size ≤ decSnapW q :=
    (Nat.size_le_size (by omega : q.2.2.length ≤ q.2.2.length + q.2.1 + 1)).trans
      (by rw [decSnapW_eq]; omega)
  have hpow : ((3 * q.2.1 + 2).size + q.2.2.length.size + 1) ^ dpf ≤ 8 ^ D3 * (decSnapW q) ^ D3 :=
    pow_scale_le_of_pos (by decide) hW1 (le_max_right _ _) (by omega)
  have hmul : ((dropDelimited (dropDelimited q.2.2)).length + 1) *
      ((3 * q.2.1 + 2).size + q.2.2.length.size + 1) ^ dpf ≤ 8 ^ D3 * decSnapT D3 q := by
    calc _ ≤ (q.2.2.length + 1) * (8 ^ D3 * (decSnapW q) ^ D3) :=
          Nat.mul_le_mul (by omega) hpow
      _ = 8 ^ D3 * ((q.2.2.length + 1) * (decSnapW q) ^ D3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hpair : (encProd (encProd encNat encNat) encBits
      ((3 * q.2.1 + 2, q.2.2.length), dropDelimited (dropDelimited q.2.2))).length ≤
      32 * decSnapT D3 q + 16 := by
    rw [length_encProd, length_encProd]
    dsimp only
    rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len, encBits_apply]
    have hWT : decSnapW q ≤ decSnapT D3 q :=
      ((Nat.le_self_pow (by omega : D3 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
    have hqT : q.2.2.length + 1 ≤ decSnapT D3 q :=
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hW1)).trans (Nat.le_add_left _ _)
    omega
  have hsp : (8 ^ D3 * 2 + 128) * (decSnapT D3 q + 1) =
      2 * (8 ^ D3 * decSnapT D3 q) + 128 * decSnapT D3 q + 8 ^ D3 * 2 + 128 := by ring
  omega

private theorem dec_safeWrites_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        prefilterFrames (3 * q.2.1 + 2) q.2.2.length (dropDelimited (dropDelimited q.2.2)))
        encBool D ∧
      DecComp decSafeWrites (encList encRAMWriteEntry) D := by
  obtain ⟨D3, h2_D3, hpreW⟩ := dec_prefilter_inO
  have hq2 := MultiTapeTM.ComputableInO.snd (encProd encNat encNat) (encProd encNat encBits)
  have hraw : DecComp (fun q => q.2.2) encBits 2 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.snd encNat encBits).comp_linear hq2)
  have hwritesRaw : DecComp (fun q => dropDelimited (dropDelimited q.2.2)) encBits 2 :=
    (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
      fun _ => rfl).inO_one.comp_linear
      ((ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
        fun _ => rfl).inO_one.comp_linear hraw)
  obtain ⟨dmap, hmapW⟩ := ComputableInO.streamMap decodeRAMWriteEntry_polyTime
  let D4 := max D3 dmap
  have hD3_D4 : D3 ≤ D4 := le_max_left _ _
  have hsafeWsW : DecComp decSafeWrites (encList encRAMWriteEntry) D4 := by
    refine weaken_same (hpreW.ite
      (hmapW.comp (computableInDegree_frames.inO_one.comp_linear (dec_lift h2_D3 hwritesRaw)))
      (dec_const [] D3)) (8 ^ D4 * 2 + 128) fun q => ?_
    have hTD := decSnapT_mono hD3_D4 q
    have h0 : (encDecSnapIn q).length ≤ decSnapT D4 q := Nat.le_add_right _ _
    have hW1 := decSnapW_pos q
    have hsp : (8 ^ D4 * 2 + 128) * (decSnapT D4 q + 1) =
        2 * (8 ^ D4 * decSnapT D4 q) + 128 * decSnapT D4 q + 8 ^ D4 * 2 + 128 := by ring
    split_ifs with h
    · obtain ⟨hflen, hfel⟩ := prefilterFrames_sound h
      have hw_le_W : q.2.1 + 1 ≤ decSnapW q := by rw [decSnapW_eq]; omega
      have hmx : listMax (fun a : List Bool => (encBits a).length)
          (frames (dropDelimited (dropDelimited q.2.2))) + 1 ≤ 8 * decSnapW q := by
        have := listMax_le (f := fun a : List Bool => (encBits a).length) fun u hu => by
          have := hfel u hu
          simp only [encBits_apply]
          omega
        omega
      have hpow := pow_scale_le_of_pos (c := 8) (D := D4) (d := dmap) (by decide) hW1
        (le_max_right _ _) hmx
      have hmul : ((frames (dropDelimited (dropDelimited q.2.2))).length + 1) *
          (listMax (fun a : List Bool => (encBits a).length)
            (frames (dropDelimited (dropDelimited q.2.2))) + 1) ^ dmap ≤
            8 ^ D4 * decSnapT D4 q := by
        calc _ ≤ (q.2.2.length + 1) * (8 ^ D4 * (decSnapW q) ^ D4) :=
              Nat.mul_le_mul (by omega) hpow
          _ = 8 ^ D4 * ((q.2.2.length + 1) * (decSnapW q) ^ D4) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      have hfr_enc : (encList encBits (frames (dropDelimited (dropDelimited q.2.2)))).length ≤
          16 * decSnapT D4 q := by
        have hl := (length_encList_le encBits (frames (dropDelimited (dropDelimited q.2.2)))
          (b := 6 * decSnapW q) fun u hu => by
            have := hfel u hu
            simp only [encBits_apply]
            omega).trans
          (Nat.mul_le_mul hflen (by omega : 2 * (6 * decSnapW q) + 1 ≤ 16 * decSnapW q))
        have hWT : (q.2.2.length + 1) * decSnapW q ≤ decSnapT D4 q :=
          (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : D4 ≠ 0) _)).trans
            (Nat.le_add_left _ _)
        exact (hl.trans (by nlinarith)).trans (Nat.mul_le_mul_left 16 hWT)
      omega
    · omega
  exact ⟨D4, h2_D3.trans hD3_D4, dec_lift hD3_D4 hpreW, hsafeWsW⟩

/-- Quasilinear time/space bound for `decodeFlatSparseSnap`. -/
theorem computableInO_decodeFlatSparseSnap :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun ((maxPC, r), (w, raw)) =>
        decodeFlatSparseSnap maxPC r w raw) (encOption encFlatSparseSnap) D := by
  obtain ⟨D2, h2_D2, hhdr⟩ := dec_hdr_inO
  obtain ⟨D4, h2_D4, hpreW, hsafeWsW⟩ := dec_safeWrites_inO
  obtain ⟨dwf, hwf0⟩ := computableInO_checkWritesWF
  let D5 := max (max D2 D4) dwf
  have hD2_D5 : D2 ≤ D5 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD4_D5 : D4 ≤ D5 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2_D5 : 2 ≤ D5 := h2_D2.trans hD2_D5
  have hq2 := MultiTapeTM.ComputableInO.snd (encProd encNat encNat) (encProd encNat encBits)
  have hw : DecComp (fun q => q.2.1) encNat D5 :=
    dec_of_lin ((MultiTapeTM.ComputableInO.fst encNat encBits).comp_linear hq2)
  have hwfW : DecComp (fun q => checkWritesWF q.2.1 (decSafeWrites q)) encBool D5 := by
    refine weaken_same (hwf0.comp (dec_prod hw (dec_lift hD4_D5 hsafeWsW)))
      (20 ^ D5 * 2 + 128) fun q => ?_
    dsimp only [Function.comp_apply]
    have hW1 := decSnapW_pos q
    have hel : ∀ e ∈ decSafeWrites q, (encRAMWriteEntry e).length ≤ 16 * decSnapW q := by
      intro e he
      dsimp only [decSafeWrites] at he
      split_ifs at he with h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
        have h1 := (prefilterFrames_sound h).2 u hu
        have h2 := length_encRAMWriteEntry_decode_le u
        have : q.2.1 + 1 ≤ decSnapW q := by rw [decSnapW_eq]; omega
        omega
      · simp at he
    have hlen : (decSafeWrites q).length ≤ q.2.2.length := by
      dsimp only [decSafeWrites]
      split_ifs with h
      · rw [List.length_map]
        exact (prefilterFrames_sound h).1
      · exact Nat.zero_le _
    have hmx : q.2.1.size + listMax (fun e => (encRAMWriteEntry e).length) (decSafeWrites q) + 1 ≤
        20 * decSnapW q := by
      have := listMax_le hel
      have hws : q.2.1.size ≤ decSnapW q := (Nat.size_le_self _).trans (by rw [decSnapW_eq]; omega)
      omega
    have hpow := pow_scale_le_of_pos (c := 20) (D := D5) (d := dwf) (by decide) hW1
      (le_max_right _ _) hmx
    have hmul : ((decSafeWrites q).length + 1) *
        (q.2.1.size + listMax (fun e => (encRAMWriteEntry e).length) (decSafeWrites q) + 1) ^ dwf ≤
        20 ^ D5 * decSnapT D5 q := by
      calc _ ≤ (q.2.2.length + 1) * (20 ^ D5 * (decSnapW q) ^ D5) :=
            Nat.mul_le_mul (by omega) hpow
        _ = 20 ^ D5 * ((q.2.2.length + 1) * (decSnapW q) ^ D5) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hpair : (encProd encNat (encList encRAMWriteEntry) (q.2.1, decSafeWrites q)).length ≤
        35 * decSnapT D5 q + 4 := by
      rw [length_encProd]
      dsimp only
      have hl := (length_encList_le encRAMWriteEntry (decSafeWrites q) hel).trans
        (Nat.mul_le_mul hlen (by omega : 2 * (16 * decSnapW q) + 1 ≤ 33 * decSnapW q))
      have hWT : (q.2.2.length + 1) * decSnapW q ≤ decSnapT D5 q :=
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : D5 ≠ 0) _)).trans (Nat.le_add_left _ _)
      have hwl : (encNat q.2.1).length ≤ decSnapT D5 q :=
        ((length_encNat_le_self _).trans (by rw [decSnapW_eq]; omega)).trans
          ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hWT)
      have := (hl.trans (by nlinarith)).trans (Nat.mul_le_mul_left 33 hWT)
      omega
    have hsp : (20 ^ D5 * 2 + 128) * (decSnapT D5 q + 1) =
        2 * (20 ^ D5 * decSnapT D5 q) + 128 * decSnapT D5 q + 20 ^ D5 * 2 + 128 := by ring
    omega
  have hhdr5 := dec_lift hD2_D5 hhdr
  have hhdrPairW := (MultiTapeTM.ComputableInO.snd encBool _).comp_linear hhdr5
  have hsnapW := weaken_same (T' := decSnapT D5)
    (encFlatSparseSnap_mk_inO ((MultiTapeTM.ComputableInO.fst encNat _).comp_linear hhdrPairW)
      ((MultiTapeTM.ComputableInO.snd encNat _).comp_linear hhdrPairW)
      (dec_lift hD4_D5 hsafeWsW)) 8 fun _ => by omega
  have hboolAnd := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun p : Bool × Bool => p.1 && p.2).inO_one
  have hallOk := hboolAnd.comp_linear (dec_prod (hboolAnd.comp_linear (dec_prod
    ((MultiTapeTM.ComputableInO.fst encBool _).comp_linear hhdr5) (dec_lift hD4_D5 hpreW))) hwfW)
  have hfin := weaken_same (T' := decSnapT D5)
    (hallOk.ite ((ComputableInDegree.optionSome (enc₁ := encFlatSparseSnap)
      (enc := encOption encFlatSparseSnap)).inO_one.comp_linear hsnapW) (dec_const none D5))
    8 fun q => by
      have : (encDecSnapIn q).length ≤ decSnapT D5 q := Nat.le_add_right _ _
      split_ifs <;> omega
  refine ⟨D5, h2_D5, hfin.of_enc_eq (g := fun q => decodeFlatSparseSnap q.1.1 q.1.2 q.2.1 q.2.2)
    fun q => congrArg (encOption encFlatSparseSnap) ?_⟩
  simp only [decodeFlatSparseSnap, Function.comp_apply, decSafeWrites]
  have h1_def : (decide ((undelimit q.2.2).length ≤ q.1.1.size) &&
      decide ((undelimit (dropDelimited q.2.2)).length ≤ q.1.2 * (2 * q.2.1 + 1) + 4)) =
      decHdrLenOk q := rfl
  rw [h1_def]
  by_cases h1 : decHdrLenOk q = true
  · simp only [h1, ↓reduceIte]
    by_cases h3 : prefilterFrames (3 * q.2.1 + 2) q.2.2.length
        (dropDelimited (dropDelimited q.2.2)) = true
    · simp only [h3, ↓reduceIte]
      by_cases hwf : checkWritesWF q.2.1
          ((frames (dropDelimited (dropDelimited q.2.2))).map decodeRAMWriteEntry) = true <;>
        simp [hwf]
    · simp [h3]
  · simp [h1]

end SparseSnapDecoder

/-! ### 5. Guarded single-block transition language `RAMBlockLang` -/

/-- Query record for a guarded single-block transition of a fixed additive word-RAM program. -/
structure RAMBlockQuery (r : ℕ) where
  /-- Word width `w`. -/
  w : ℕ
  /-- Total logical input length placed at `mem[0]`. -/
  inputTotalLen : ℕ
  /-- Explicit nonzero prefix of input words placed at `mem[1..inputPrefix.length]`. -/
  inputPrefix : List ℕ
  /-- Starting sparse snapshot. -/
  startSnap : RAMSparseSnapshot r
  /-- Claimed ending sparse snapshot. -/
  endSnap : RAMSparseSnapshot r
  /-- Number of continuing steps to simulate. -/
  steps : ℕ
  /-- Auxiliary padding word controlling the encoded query length `N`. -/
  pad : List Bool
  deriving DecidableEq

/-- Framed tuple encoding of `RAMBlockQuery r`. -/
enc_structure encRAMBlockQuery (r : ℕ) : RAMBlockQuery r where
  w : encNat, inputTotalLen : encNat, inputPrefix : (encList encNat),
  startSnap : (encRAMSparseSnapshot r), endSnap : (encRAMSparseSnapshot r),
  steps : encNat, pad : encBits

/-- Guarded single-block transition language `RAMBlockLang p A_pow B_pow K_w`: `q` belongs to the
language iff its step budget obeys `q.steps ^ A_pow ≤ (N + 1) ^ B_pow`, its word width obeys
`q.w ≤ K_w * (N.size + 1)`, its input and snapshots are well-formed at width `q.w`,
`q.startSnap.addrSet ⊆ q.endSnap.addrSet`, and `p` transitions from `q.startSnap` to `q.endSnap`
in `q.steps` steps with all stores inside `q.endSnap.addrSet`. -/
@[expose] def RAMBlockLang {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ) :
    Set (RAMBlockQuery r) :=
  {q |
    let N := (encRAMBlockQuery r q).length
    q.steps ^ A_pow ≤ (N + 1) ^ B_pow ∧
    q.w ≤ K_w * (N.size + 1) ∧
    Fits q.w q.inputTotalLen ∧
    q.inputPrefix.length ≤ q.inputTotalLen ∧
    (∀ v ∈ q.inputPrefix, Fits q.w v) ∧
    q.startSnap.WellFormed q.w ∧
    q.endSnap.WellFormed q.w ∧
    q.startSnap.addrSet ⊆ q.endSnap.addrSet ∧
    RunsInWriteSet q.w p q.endSnap.addrSet
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix)
      (q.endSnap.toStatePref q.inputTotalLen q.inputPrefix) q.steps}

/-- Soundness of `RAMBlockLang`: membership implies an exact `q.steps`-step run between the
reconstructed states. -/
theorem runs_of_mem_RAMBlockLang {r : ℕ} {p : Program .additive r} {A_pow B_pow K_w : ℕ}
    {q : RAMBlockQuery r} (hq : q ∈ RAMBlockLang p A_pow B_pow K_w) :
    Runs q.w p (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix)
      (q.endSnap.toStatePref q.inputTotalLen q.inputPrefix) q.steps := by
  rcases hq with ⟨_, _, _, _, _, _, _, _, hrun⟩
  exact hrun.runs

/-- Completeness of `RAMBlockLang`: an honest `q.steps`-step run between well-formed snapshots
satisfying the step, width, and write-set guards lies in `RAMBlockLang`. -/
theorem mem_RAMBlockLang_of_honest {r : ℕ} {p : Program .additive r} {A_pow B_pow K_w : ℕ}
    {q : RAMBlockQuery r}
    (hsteps : q.steps ^ A_pow ≤ ((encRAMBlockQuery r q).length + 1) ^ B_pow)
    (hw : q.w ≤ K_w * ((encRAMBlockQuery r q).length.size + 1))
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hprefFit : ∀ v ∈ q.inputPrefix, Fits q.w v)
    (hstart : q.startSnap.WellFormed q.w)
    (hend : q.endSnap.WellFormed q.w)
    (hsub : q.startSnap.addrSet ⊆ q.endSnap.addrSet)
    (hrun : RunsInWriteSet q.w p q.endSnap.addrSet
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix)
      (q.endSnap.toStatePref q.inputTotalLen q.inputPrefix) q.steps) :
    q ∈ RAMBlockLang p A_pow B_pow K_w :=
  ⟨hsteps, hw, hfitLen, hprefLen, hprefFit, hstart, hend, hsub, hrun⟩

section RAMBlockComplexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

private theorem prefilterFrames_encList_iff {α : Type} (encA : α ↪ List Bool)
    {maxBits maxCount : ℕ} (L : List α) (hlen : L.length ≤ maxCount) :
    prefilterFrames maxBits maxCount (encList encA L) = true ↔
      ∀ a ∈ L, (encA a).length ≤ maxBits := by
  constructor
  · intro h a ha
    obtain ⟨_, h2⟩ := prefilterFrames_sound h
    rw [frames_encList] at h2
    exact h2 (encA a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro hall
    rw [MultiTapeTM.encList_eq_encList_bits_map encA L]
    exact prefilterFrames_encList (L.map encA) (by simpa using hlen) fun u hu => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact hall a ha

/-- Linear-time `List.all id` on `List Bool`. -/
private theorem computableInO_listAllTrue :
    TMCompO (fun l : List Bool => l.all id) (encList encBool) encBool
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
  have hstep : TMPoly (fun p : Bool × Bool => p.1 && p.2) (encProd encBool encBool) encBool :=
    MultiTapeTM.ComputableInPolyTime.of_finite _
  obtain ⟨df, hf⟩ := computableInO_listFoldl (encA := encBool) (encS := encBool) _ hstep
  have hfold_eq : ∀ (b : Bool) (l : List Bool),
      l.foldl (fun s a => s && a) b = (b && l.all id) := by
    intro b l
    induction l generalizing b with
    | nil => simp
    | cons a t ih =>
      rw [List.foldl_cons, List.all_cons, ih]
      cases b <;> cases a <;> simp
  have hfull := hf.comp ((MultiTapeTM.ComputableInO.const true).prod
    (MultiTapeTM.ComputableInO.of_eq fun _ => rfl))
  refine weaken_same (hfull.of_enc_eq fun l => congrArg encBool (by
    dsimp only [Function.comp_apply]
    rw [hfold_eq]
    simp)) (8 * 5 ^ df + 8) fun l => ?_
  dsimp only [Function.comp_apply]
  have hlen : l.length ≤ (encList encBool l).length := length_le_length_encList encBool l
  have hm1 : listMax (fun j => (encBool ((l.take j).foldl (fun s a => s && a) true)).length)
      (List.range (l.length + 1)) ≤ 2 := listMax_le fun _ _ => encBool_length_le_two _
  have hm2 : listMax (fun a => (encBool a).length) l ≤ 2 :=
    listMax_le fun _ _ => encBool_length_le_two _
  have hpow : (listMax (fun j => (encBool ((l.take j).foldl (fun s a => s && a) true)).length)
      (List.range (l.length + 1)) + listMax (fun a => (encBool a).length) l + 1) ^ df ≤ 5 ^ df :=
    Nat.pow_le_pow_left (by omega) df
  have hpair : (encProd encBool (encList encBool) (true, l)).length ≤
      (encList encBool l).length + 5 := by
    rw [length_encProd]
    dsimp only
    have := encBool_length_le_two true
    omega
  have hterm : (l.length + 1) *
      (listMax (fun j => (encBool ((l.take j).foldl (fun s a => s && a) true)).length)
        (List.range (l.length + 1)) + listMax (fun a => (encBool a).length) l + 1) ^ df ≤
      5 ^ df * ((encList encBool l).length + 1) :=
    (Nat.mul_le_mul (by omega) hpow).trans_eq (Nat.mul_comm _ _)
  have h1_5 : 1 ≤ 5 ^ df := Nat.one_le_pow _ _ (by decide)
  have hmul : (8 * 5 ^ df + 8) * ((encList encBool l).length + 1) =
      8 * (5 ^ df * ((encList encBool l).length + 1)) + 8 * (encList encBool l).length + 8 := by
    ring
  omega

private def memTableLookup (target : ℕ) (ws : List RAMWriteEntry) : Option ℕ :=
  (ws.foldl (fun (st : ℕ × Option ℕ) (e : RAMWriteEntry) =>
    if e.addr == st.1 then (st.1, some e.val) else st) (target, none)).2

private theorem memTableLookup_eq_of_strictlySorted (target : ℕ) (ws : List RAMWriteEntry)
    (hsort : RAMSparseSnapshot.writesStrictlySorted ws = true) :
    memTableLookup target ws =
      (ws.find? fun e => decide (e.addr = target)).map RAMWriteEntry.val := by
  have haux : ∀ (l : List RAMWriteEntry) (acc : Option ℕ),
      RAMSparseSnapshot.writesStrictlySorted l = true →
      (l.foldl (fun (st : ℕ × Option ℕ) (e : RAMWriteEntry) =>
        if e.addr == st.1 then (st.1, some e.val) else st) (target, acc)).2 =
      ((l.find? fun e => decide (e.addr = target)).map RAMWriteEntry.val).or acc := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons e t ih =>
      intro acc hso
      obtain ⟨ht_sort, hlt⟩ := writesStrictlySorted_tail hso
      rw [List.foldl_cons, List.find?_cons]
      by_cases hea : e.addr = target
      · subst hea
        have hbeq : (e.addr == e.addr) = true := beq_self_eq_true _
        have hnone : t.find? (fun x => decide (x.addr = e.addr)) = none := by
          rw [List.find?_eq_none]
          intro x hx
          have := hlt x hx
          simp [show x.addr ≠ e.addr by omega]
        simp only [hbeq, ↓reduceIte, decide_true, Option.map_some, Option.some_or]
        rw [ih (some e.val) ht_sort, hnone]
        rfl
      · have hbeq : (e.addr == target) = false := beq_eq_false_iff_ne.2 hea
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_false hea]
        exact ih acc ht_sort
  simpa only [memTableLookup, Option.or_none] using haux ws none hsort

private theorem computableInO_memTableLookup :
    ∃ d : ℕ, TMCompO (fun q : ℕ × List RAMWriteEntry => memTableLookup q.1 q.2)
      (encProd encNat (encList encRAMWriteEntry)) (encOption encNat)
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1) ^ d)
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e =>
          (encRAMWriteEntry e).length) q.2 + 1) ^ d) := by
  let encSt := encProd encNat (encOption encNat)
  let step : (ℕ × Option ℕ) × RAMWriteEntry → ℕ × Option ℕ :=
    fun p => if p.2.addr == p.1.1 then (p.1.1, some p.2.val) else p.1
  have hstep : TMPoly step (encProd encSt encRAMWriteEntry) encSt := by
    open MultiTapeTM.ComputableInPolyTime in
    have hs := fst encSt encRAMWriteEntry
    have he := snd encSt encRAMWriteEntry
    have ht := (fst encNat (encOption encNat)).comp hs
    have ha := encRAMWriteEntry_addr_polyTime he
    have hv := encRAMWriteEntry_val_polyTime he
    exact ((beq ha ht).ite' (ht.prod ((optionSome encNat).comp hv)) hs).of_enc_eq fun _ => rfl
  let encIn := encProd encNat (encList encRAMWriteEntry)
  let W (q : ℕ × List RAMWriteEntry) : ℕ :=
    q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1
  have hinit0 : TMCompO (fun q : ℕ × List RAMWriteEntry => (q.1, (none : Option ℕ)))
      encIn encSt (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    weaken_same (T' := fun q => (encIn q).length)
      ((MultiTapeTM.ComputableInO.fst encNat _).prod (MultiTapeTM.ComputableInO.const none))
      8 fun _ => by dsimp only [encIn]; omega
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encIn) (encA := encRAMWriteEntry)
    (encS := encSt) (fun q => (q.1, none)) Prod.snd step W
    (weaken_same hinit0 1 fun _ => by omega) (MultiTapeTM.ComputableInO.snd encNat _)
    hstep 8 (fun q => by dsimp only [W]; omega) (fun q => by dsimp only [W]; omega)
    (fun q => by dsimp only [encIn]; rw [length_encProd]; omega) fun q l _ hl => by
    set M := listMax (fun e => (encRAMWriteEntry e).length) q.2
    have hinv : ∀ (xs : List RAMWriteEntry) (acc : Option ℕ),
        (encOption encNat acc).length ≤ M + 1 → (∀ e ∈ xs, (encRAMWriteEntry e).length ≤ M) →
        (xs.foldl (fun s e => step (s, e)) (q.1, acc)).1 = q.1 ∧
        (encOption encNat (xs.foldl (fun s e => step (s, e)) (q.1, acc)).2).length ≤ M + 1 := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact ⟨rfl, hacc⟩
      | cons e t ih =>
        intro acc hacc hxs
        rw [List.foldl_cons]
        dsimp only [step]
        split_ifs
        · have hv : (encOption encNat (some e.val)).length ≤ M + 1 := by
            have := hxs e List.mem_cons_self
            rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd] at this
            dsimp only at this
            rw [encOption_some, List.length_cons]
            omega
          exact ih (some e.val) hv fun x hx => hxs x (List.mem_cons_of_mem _ hx)
        · exact ih acc hacc fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := hinv l none (by simp [encOption_none]) hl
    dsimp only [encSt]
    rw [length_encProd, h1, encNat_apply, Nat.size_eq_bits_len]
    dsimp only [W]
    omega
  exact ⟨d, ((MultiTapeTM.ComputableInO.snd encNat (encOption encNat)).comp_linear
    hfold).of_enc_eq fun _ => rfl⟩

private def prefixLookup (totalLen : ℕ) (pref : List ℕ) (addr : ℕ) : ℕ :=
  if addr == 0 then totalLen
  else (pref.foldl (fun (st : ℕ × (ℕ × ℕ)) (x : ℕ) =>
    (st.1 + 1, (st.2.1, if st.1 == st.2.1 then x else st.2.2))) (0, (addr - 1, 0))).2.2

private theorem prefixLookup_eq (totalLen : ℕ) (pref : List ℕ) (addr : ℕ) :
    prefixLookup totalLen pref addr = RAMSparseSnapshot.initMemOfPrefix totalLen pref addr := by
  have haux : ∀ (l : List ℕ) (i t v : ℕ),
      (l.foldl (fun (st : ℕ × (ℕ × ℕ)) (x : ℕ) =>
        (st.1 + 1, (st.2.1, if st.1 == st.2.1 then x else st.2.2))) (i, (t, v))).2.2 =
      if i ≤ t then l.getD (t - i) v else v := by
    intro l
    induction l with
    | nil => intro i t v; split_ifs <;> simp
    | cons x rest ih =>
      intro i t v
      rw [List.foldl_cons, ih]
      by_cases hit : i = t
      · subst hit
        have hnot : ¬ (i + 1 ≤ i) := by omega
        simp [hnot]
      · have hbeq : (i == t) = false := beq_eq_false_iff_ne.2 hit
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : i ≤ t
        · have hle' : i + 1 ≤ t := by omega
          have hsub : t - i = (t - (i + 1)) + 1 := by omega
          simp [hle, hle', hsub]
        · have hnot : ¬ (i + 1 ≤ t) := by omega
          simp [hle, hnot]
  cases addr with
  | zero => simp [prefixLookup, RAMSparseSnapshot.initMemOfPrefix]
  | succ j =>
    have hne : (j + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero j)
    simp only [prefixLookup, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
      RAMSparseSnapshot.initMemOfPrefix]
    rw [haux pref 0 j 0]
    simp

private def prefixLookupStep (p : (ℕ × (ℕ × ℕ)) × ℕ) : ℕ × (ℕ × ℕ) :=
  (p.1.1 + 1, (p.1.2.1, if p.1.1 == p.1.2.1 then p.2 else p.1.2.2))

private theorem computableInO_prefixLookup :
    ∃ d : ℕ, TMCompO (fun q : (ℕ × ℕ) × List ℕ => prefixLookup q.1.1 q.2 q.1.2)
      (encProd (encProd encNat encNat) (encList encNat)) encNat
      (fun q => (encProd (encProd encNat encNat) (encList encNat) q).length +
        (q.2.length + 1) *
          (q.1.1.size + q.1.2.size + q.2.length.size + listMax (fun v => (encNat v).length) q.2 +
            1) ^ d)
      (fun q => (encProd (encProd encNat encNat) (encList encNat) q).length +
        (q.2.length + 1) *
          (q.1.1.size + q.1.2.size + q.2.length.size + listMax (fun v => (encNat v).length) q.2 +
            1) ^ d) := by
  let encSt := encProd encNat (encProd encNat encNat)
  have hstep : TMPoly prefixLookupStep (encProd encSt encNat) encSt := by
    open MultiTapeTM.ComputableInPolyTime in
    have hs := fst encSt encNat
    have hx := snd encSt encNat
    have hi := (fst encNat (encProd encNat encNat)).comp hs
    have htv := (snd encNat (encProd encNat encNat)).comp hs
    have ht := (fst encNat encNat).comp htv
    have hv := (snd encNat encNat).comp htv
    exact ((binary_add' hi (const 1)).prod (ht.prod ((beq hi ht).ite' hx hv))).of_enc_eq fun _ =>
      congrArg encSt rfl
  let encIn := encProd (encProd encNat encNat) (encList encNat)
  let W (q : (ℕ × ℕ) × List ℕ) : ℕ :=
    q.1.1.size + q.1.2.size + q.2.length.size + listMax (fun v => (encNat v).length) q.2 + 1
  have h1 := MultiTapeTM.ComputableInO.fst (encProd encNat encNat) (encList encNat)
  have htot := (MultiTapeTM.ComputableInO.fst encNat encNat).comp_linear h1
  have hadr := (MultiTapeTM.ComputableInO.snd encNat encNat).comp_linear h1
  have hisZero : TMCompO (fun q : (ℕ × ℕ) × List ℕ => q.1.2 == 0) encIn encBool
      (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    (MultiTapeTM.ComputableInO.natIsZero.comp_linear hadr).of_enc_eq fun q => congrArg encBool (by
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]
      simp)
  have hzero : TMCompO (fun _ : (ℕ × ℕ) × List ℕ => (0 : ℕ)) encIn encNat
      (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    MultiTapeTM.ComputableInO.const 0
  have hpred0 := MultiTapeTM.ComputableInO.natPred.mono_le (fun _ => le_rfl)
    fun _ => Nat.le_self_pow two_ne_zero _
  have hinit : TMCompO (fun q : (ℕ × ℕ) × List ℕ => (0, (q.1.2 - 1, 0))) encIn encSt
      (fun q => (encIn q).length + (W q) ^ 2) (fun q => (encIn q).length + (W q) ^ 2) :=
    (weaken_same (T' := fun q => (encIn q).length + (W q) ^ 2)
      (hzero.prod ((hpred0.comp hadr).prod hzero)) 16 fun q => by
        dsimp only [Function.comp_apply, encIn]
        have hpred : ((encNat q.1.2).length + 1) ^ 2 ≤ 4 * (W q) ^ 2 := by
          have hle : (encNat q.1.2).length + 1 ≤ 2 * W q := by
            rw [encNat_apply, Nat.size_eq_bits_len]
            dsimp only [W]
            omega
          exact (Nat.pow_le_pow_left hle 2).trans_eq (mul_pow 2 (W q) 2)
        omega).of_enc_eq fun _ => rfl
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encIn) (encA := encNat) (encS := encSt)
    (fun q => (0, (q.1.2 - 1, 0))) Prod.snd prefixLookupStep W hinit
    (MultiTapeTM.ComputableInO.snd (encProd encNat encNat) _) hstep 16
    (fun q => by dsimp only [W]; omega) (fun q => by dsimp only [W]; omega)
    (fun q => by dsimp only [encIn]; rw [length_encProd]; omega) fun q l hl_len hl => by
    set M := listMax (fun v => (encNat v).length) q.2
    have hinv : ∀ (xs : List ℕ) (i v : ℕ), (encNat v).length ≤ M →
        (∀ x ∈ xs, (encNat x).length ≤ M) →
        (xs.foldl (fun s x => prefixLookupStep (s, x)) (i, (q.1.2 - 1, v))).1 = i + xs.length ∧
        (xs.foldl (fun s x => prefixLookupStep (s, x)) (i, (q.1.2 - 1, v))).2.1 = q.1.2 - 1 ∧
        (encNat (xs.foldl (fun s x => prefixLookupStep (s, x)) (i, (q.1.2 - 1, v))).2.2).length ≤
          M := by
      intro xs
      induction xs with
      | nil => intro i v hv _; exact ⟨by simp, rfl, hv⟩
      | cons x t ih =>
        intro i v hv hxs
        rw [List.foldl_cons, prefixLookupStep]
        have hv' : (encNat (if (i == q.1.2 - 1) = true then x else v)).length ≤ M := by
          split_ifs
          · exact hxs x List.mem_cons_self
          · exact hv
        obtain ⟨a1, a2, a3⟩ := ih (i + 1) (if (i == q.1.2 - 1) = true then x else v) hv'
          fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        exact ⟨by simp only [List.length_cons]; omega, a2, a3⟩
    obtain ⟨h1, h2, h3⟩ := hinv l 0 0 (by simp [encNat_apply]) hl
    dsimp only [encSt]
    rw [length_encProd, length_encProd, h1, h2, Nat.zero_add]
    have hi_sz : (encNat l.length).length ≤ q.2.length.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size hl_len
    have ht_sz : (encNat (q.1.2 - 1)).length ≤ q.1.2.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (Nat.sub_le _ _)
    dsimp only [W]
    omega
  have hval := (MultiTapeTM.ComputableInO.snd encNat encNat).comp_linear
    ((MultiTapeTM.ComputableInO.snd encNat (encProd encNat encNat)).comp_linear hfold)
  refine ⟨d, (weaken_same (T' := fun q => (encIn q).length + (q.2.length + 1) * (W q) ^ d)
    (hisZero.ite htot hval) 8 fun q => by
      dsimp only [Function.comp_apply, encIn]
      split_ifs <;> omega).of_enc_eq fun _ => rfl⟩

/-- State maintained across single-step simulation of `RAMBlockLang`. -/
private structure BlockSimState where
  ok : Bool
  w : ℕ
  inputTotalLen : ℕ
  inputPrefix : List ℕ
  pc : ℕ
  regs : List ℕ
  memTable : List RAMWriteEntry
  deriving DecidableEq

private instance : Inhabited BlockSimState := ⟨⟨false, 0, 0, [], 0, [], []⟩⟩

private enc_structure encBlockSimState : BlockSimState where
  ok : encBool, w : encNat, inputTotalLen : encNat, inputPrefix : (encList encNat),
  pc : encNat, regs : (encList encNat), memTable : (encList encRAMWriteEntry)

private def blockSimCore (prog : List FlatAddInstr) (st : BlockSimState)
    (lookVal : ℕ) (hasStore : Bool) : Bool × (ℕ × List ℕ) :=
  if !st.ok then (false, (st.pc, st.regs))
  else
    let ins := prog.getD st.pc faultFlatInstr
    let va := st.regs.getD ins.a 0
    let vb := st.regs.getD ins.b 0
    let vc := st.regs.getD ins.c 0
    if ins.tag == 0 then
      if decide (Fits st.w ins.b) then (true, (st.pc + 1, st.regs.set ins.a ins.b))
      else (false, (st.pc, st.regs))
    else if ins.tag == 1 then
      (true, (st.pc + 1, st.regs.set ins.a vb))
    else if ins.tag == 2 then
      if decide (Fits st.w (vb + vc)) then
        (true, (st.pc + 1, st.regs.set ins.a (vb + vc)))
      else (false, (st.pc, st.regs))
    else if ins.tag == 3 then
      (true, (st.pc + 1, st.regs.set ins.a (vb - vc)))
    else if ins.tag == 4 then
      (true, (st.pc + 1, st.regs.set ins.a lookVal))
    else if ins.tag == 5 then
      if hasStore then (true, (st.pc + 1, st.regs))
      else (false, (st.pc, st.regs))
    else if ins.tag == 6 then
      (true, (ins.a, st.regs))
    else if ins.tag == 7 then
      (true, (if va == vb then ins.c else st.pc + 1, st.regs))
    else if ins.tag == 8 then
      (true, (if decide (va < vb) then ins.c else st.pc + 1, st.regs))
    else
      (false, (st.pc, st.regs))

private def blockSimStep (prog : List FlatAddInstr) (st : BlockSimState) : BlockSimState :=
  let ins := prog.getD st.pc faultFlatInstr
  let va := st.regs.getD ins.a 0
  let vb := st.regs.getD ins.b 0
  let lookVal :=
      (memTableLookup vb st.memTable).getD (prefixLookup st.inputTotalLen st.inputPrefix vb)
  let hasStore := (memTableLookup va st.memTable).isSome
  let core := blockSimCore prog st lookVal hasStore
  let updMem :=
    if st.ok && (ins.tag == 5) && hasStore then
      st.memTable.map fun e => if e.addr == va then ⟨e.addr, vb⟩ else e
    else st.memTable
  ⟨core.1, st.w, st.inputTotalLen, st.inputPrefix, core.2.1, core.2.2, updMem⟩

private theorem progGetD_polyTime (prog : List FlatAddInstr) :
    TMPoly (fun pc : ℕ => prog.getD pc faultFlatInstr) encNat encFlatAddInstr := by
  open MultiTapeTM.ComputableInPolyTime in
  exact listGetD_binary (encA := encFlatAddInstr) (encL := encList encFlatAddInstr)
    faultFlatInstr (const prog) id'

private theorem blockSimCore_polyTime (prog : List FlatAddInstr) :
    TMPoly (fun q : (Bool × (ℕ × (ℕ × List ℕ))) × (ℕ × Bool) =>
      blockSimCore prog ⟨q.1.1, q.1.2.1, 0, [], q.1.2.2.1, q.1.2.2.2, []⟩ q.2.1 q.2.2)
      (encProd (encProd encBool (encProd encNat (encProd encNat (encList encNat))))
        (encProd encNat encBool))
      (encProd encBool (encProd encNat (encList encNat))) := by
  open MultiTapeTM.ComputableInPolyTime in
  let encL := encProd encBool (encProd encNat (encProd encNat (encList encNat)))
  let encR := encProd encNat encBool
  have hL := fst encL encR
  have hR := snd encL encR
  have hok := (fst encBool _).comp hL
  have hL1 := (snd encBool _).comp hL
  have hw := (fst encNat _).comp hL1
  have hL2 := (snd encNat _).comp hL1
  have hpc := (fst encNat (encList encNat)).comp hL2
  have hregs := (snd encNat (encList encNat)).comp hL2
  have hlook := (fst encNat encBool).comp hR
  have hhas := (snd encNat encBool).comp hR
  have hins := (progGetD_polyTime prog).comp hpc
  have htag := encFlatAddInstr_tag_polyTime hins
  have ha := encFlatAddInstr_a_polyTime hins
  have hb := encFlatAddInstr_b_polyTime hins
  have hc := encFlatAddInstr_c_polyTime hins
  have hva := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hregs ha
  have hvb := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hregs hb
  have hvc := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hregs hc
  have hpc1 := binary_add' hpc (const 1)
  have hF : TMPoly (fun _ : (Bool × (ℕ × (ℕ × List ℕ))) × (ℕ × Bool) => false)
      (encProd encL encR) encBool := const false
  have hT : TMPoly (fun _ : (Bool × (ℕ × (ℕ × List ℕ))) × (ℕ × Bool) => true)
      (encProd encL encR) encBool := const true
  have hfail := hF.prod (hpc.prod hregs)
  have h0 := (nat_fits_polyTime hw hb).ite'
    (hT.prod (hpc1.prod (listSet_polyTime.comp (hregs.prod (ha.prod hb))))) hfail
  have h1 := hT.prod (hpc1.prod (listSet_polyTime.comp (hregs.prod (ha.prod hvb))))
  have hadd := binary_add' hvb hvc
  have h2 := (nat_fits_polyTime hw hadd).ite'
    (hT.prod (hpc1.prod (listSet_polyTime.comp (hregs.prod (ha.prod hadd))))) hfail
  have hsub := binary_sub' hvb hvc
  have h3 := hT.prod (hpc1.prod (listSet_polyTime.comp (hregs.prod (ha.prod hsub))))
  have h4 := hT.prod (hpc1.prod (listSet_polyTime.comp (hregs.prod (ha.prod hlook))))
  have h5 := hhas.ite' (hT.prod (hpc1.prod hregs)) hfail
  have h6 := hT.prod (ha.prod hregs)
  have h7 := hT.prod (((beq hva hvb).ite' hc hpc1).prod hregs)
  have h8 := hT.prod (((binary_lt' hva hvb).ite' hc hpc1).prod hregs)
  have hbody := (beq htag (const 0)).ite' h0 <|
    (beq htag (const 1)).ite' h1 <|
    (beq htag (const 2)).ite' h2 <|
    (beq htag (const 3)).ite' h3 <|
    (beq htag (const 4)).ite' h4 <|
    (beq htag (const 5)).ite' h5 <|
    (beq htag (const 6)).ite' h6 <|
    (beq htag (const 7)).ite' h7 <|
    (beq htag (const 8)).ite' h8 hfail
  exact ((bool_not.comp hok).ite' hfail hbody).of_enc_eq fun _ => rfl

/-- Single-step width measure for `BlockSimState` (independent of list lengths `inputPrefix` /
`memTable`). -/
private def simWidth (st : BlockSimState) : ℕ :=
  st.w.size + st.inputTotalLen.size + st.pc.size + (encList encNat st.regs).length +
    st.inputPrefix.length.size + listMax (fun v => (encNat v).length) st.inputPrefix +
    listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1

private abbrev SimComp {β : Type} (f : BlockSimState → β) (encB : β ↪ List Bool) (D : ℕ) : Prop :=
  TMCompO f encBlockSimState encB
    (fun st => (encBlockSimState st).length +
      (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ D)
    (fun st => (encBlockSimState st).length +
      (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ D)

private theorem simWidth_pos (st : BlockSimState) : 1 ≤ simWidth st := by
  unfold simWidth
  omega

private theorem sim_of_lin {β : Type} {encB : β ↪ List Bool} {f : BlockSimState → β} {D : ℕ}
    (hf : TMCompO f encBlockSimState encB
      (fun st => (encBlockSimState st).length) (fun st => (encBlockSimState st).length)) :
    SimComp f encB D :=
  weaken_same hf 1 fun _ => by omega

private theorem sim_lift {β : Type} {encB : β ↪ List Bool} {f : BlockSimState → β} {d D : ℕ}
    (h : d ≤ D) (hf : SimComp f encB d) : SimComp f encB D :=
  weaken_same hf 1 fun st => by
    have := Nat.pow_le_pow_right (simWidth_pos st) h
    have := Nat.mul_le_mul_left (st.inputPrefix.length + st.memTable.length + 1) this
    omega

private theorem sim_prod {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : BlockSimState → β} {g : BlockSimState → γ} {D : ℕ}
    (hf : SimComp f encB D) (hg : SimComp g encC D) :
    SimComp (fun st => (f st, g st)) (encProd encB encC) D :=
  weaken_same (hf.prod hg) 4 fun _ => by omega

private theorem sim_poly_of_W {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : BlockSimState → α} {h : α → β} {D K : ℕ}
    (hg : SimComp g encA D) (hK : 1 ≤ K) (hbd : ∀ st, (encA (g st)).length + 1 ≤ K * simWidth st)
    (hh : TMPoly h encA encB) :
    ∃ d, SimComp (fun st => h (g st)) encB (max D d) := by
  obtain ⟨d, _, hdeg⟩ := hh.exists_degree
  let M := max D d
  refine ⟨d, weaken_same (hdeg.inO.comp hg) (K ^ M + 4) fun st => ?_⟩
  have hW1 := simWidth_pos st
  have hpow : ((encA (g st)).length + 1) ^ d ≤ K ^ M * (simWidth st) ^ M :=
    pow_scale_le_of_pos hK hW1 (le_max_right D d) (hbd st)
  have hle : (simWidth st) ^ M ≤
      (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ M :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hD : (simWidth st) ^ D ≤ (simWidth st) ^ M := Nat.pow_le_pow_right hW1 (le_max_left D d)
  have hTD : (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ D ≤
      (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ M :=
    Nat.mul_le_mul_left _ hD
  set RHS := (encBlockSimState st).length +
    (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ M
  have h1 : K ^ M * (simWidth st) ^ M ≤ K ^ M * RHS :=
    Nat.mul_le_mul_left _ (hle.trans (by dsimp only [RHS]; omega))
  have h2 : (K ^ M + 4) * (RHS + 1) = K ^ M * RHS + 4 * RHS + K ^ M + 4 := by ring
  dsimp only [RHS] at h1 h2 ⊢
  omega

private theorem blockSim_small_inO (prog : List FlatAddInstr) :
    ∃ D K : ℕ, 2 ≤ D ∧ 1 ≤ K ∧
      SimComp (fun st =>
        let ins := prog.getD st.pc faultFlatInstr
        (ins.tag, (st.regs.getD ins.a 0, st.regs.getD ins.b 0)))
        (encProd encNat (encProd encNat encNat)) D ∧
      ∀ st : BlockSimState,
        let ins := prog.getD st.pc faultFlatInstr
        (encNat ins.tag).length + (encNat (st.regs.getD ins.a 0)).length +
          (encNat (st.regs.getD ins.b 0)).length ≤ K * simWidth st := by
  have hsmall_poly : TMPoly (fun p : ℕ × List ℕ =>
      let ins := prog.getD p.1 faultFlatInstr
      (ins.tag, (p.2.getD ins.a 0, p.2.getD ins.b 0)))
      (encProd encNat (encList encNat)) (encProd encNat (encProd encNat encNat)) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hp := fst encNat (encList encNat)
    have hr := snd encNat (encList encNat)
    have hins := (progGetD_polyTime prog).comp hp
    exact (encFlatAddInstr_tag_polyTime hins).prod
      ((listGetD_binary (encA := encNat) (encL := encList encNat) 0 hr
        (encFlatAddInstr_a_polyTime hins)).prod
       (listGetD_binary (encA := encNat) (encL := encList encNat) 0 hr
        (encFlatAddInstr_b_polyTime hins)))
  obtain ⟨d, hsm⟩ := sim_poly_of_W (D := 2) (K := 4)
    (sim_prod (sim_of_lin encBlockSimState_pc_inO) (sim_of_lin encBlockSimState_regs_inO))
    (by decide) (fun st => by
      rw [length_encProd, encNat_apply, Nat.size_eq_bits_len]
      dsimp only [simWidth]
      omega) hsmall_poly
  let K_prog := max (listMax (fun ins => (encNat ins.tag).length) prog) 8 + 4
  refine ⟨max 2 d, K_prog + 4, le_max_left _ _, by omega, hsm, fun st => ?_⟩
  set ins := prog.getD st.pc faultFlatInstr
  have ht_l : (encNat ins.tag).length ≤ K_prog := by
    dsimp only [ins]
    rw [List.getD_eq_getElem?_getD]
    cases hget : prog[st.pc]? with
    | none =>
      simp only [Option.getD_none, faultFlatInstr]
      have : (encNat 10).length = 4 := by decide
      dsimp only [K_prog]
      omega
    | some e =>
      simp only [Option.getD_some]
      have h1 := le_listMax (f := fun ins => (encNat ins.tag).length) (List.mem_of_getElem? hget)
      dsimp only [K_prog]
      omega
  have hget_le : ∀ idx : ℕ, (encNat (st.regs.getD idx 0)).length ≤
      (encList encNat st.regs).length := fun idx => by
    rw [List.getD_eq_getElem?_getD]
    cases hg : st.regs[idx]? with
    | none => simp [encNat_apply]
    | some v =>
      simp only [Option.getD_some]
      exact (le_listMax (f := fun v => (encNat v).length) (List.mem_of_getElem? hg)).trans
        (listMax_enc_le_encList encNat st.regs)
  have h1 := hget_le ins.a
  have h2 := hget_le ins.b
  have hW_reg : (encList encNat st.regs).length ≤ simWidth st := by unfold simWidth; omega
  have hKP : K_prog ≤ K_prog * simWidth st := Nat.le_mul_of_pos_right _ (simWidth_pos st)
  have hexp : (K_prog + 4) * simWidth st = K_prog * simWidth st + 4 * simWidth st := by ring
  omega

private theorem blockSim_memLookup_inO {D K : ℕ} (hD : 2 ≤ D) {key : BlockSimState → ℕ}
    (hkey : SimComp key encNat D) (hbd : ∀ st, (encNat (key st)).length ≤ K * simWidth st) :
    ∃ D', D ≤ D' ∧
      SimComp (fun st => memTableLookup (key st) st.memTable) (encOption encNat) D' := by
  obtain ⟨d_ml, hml⟩ := computableInO_memTableLookup
  let D' := max D d_ml
  let C := K + 2
  refine ⟨D', le_max_left _ _, weaken_same
    (hml.comp (sim_prod (sim_lift (le_max_left D d_ml) hkey)
      (sim_of_lin encBlockSimState_memTable_inO))) (4 * C ^ D' + 4 * K + 16) fun st => ?_⟩
  dsimp only [Function.comp_apply]
  have hW1 := simWidth_pos st
  have hkey_sz : (key st).size ≤ K * simWidth st := by
    rw [← Nat.size_eq_bits_len, ← encNat_apply]
    exact hbd st
  have hlm : listMax (fun e => (encRAMWriteEntry e).length) st.memTable ≤ simWidth st := by
    unfold simWidth
    omega
  have hpow :
      ((key st).size + listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1) ^ d_ml ≤
        C ^ D' * (simWidth st) ^ D' :=
    pow_scale_le_of_pos (by dsimp only [C]; omega) hW1 (le_max_right D d_ml)
      (by dsimp only [C]; nlinarith)
  have hpair : (encProd encNat (encList encRAMWriteEntry) (key st, st.memTable)).length ≤
      2 * (K * simWidth st) + (encBlockSimState st).length + 1 := by
    rw [length_encProd]
    dsimp only
    have := encBlockSimState_memTable_length_le st
    have := hbd st
    omega
  set N := st.inputPrefix.length + st.memTable.length
  set RHS := (encBlockSimState st).length + (N + 1) * (simWidth st) ^ D'
  have hmul : (st.memTable.length + 1) *
      ((key st).size + listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1) ^ d_ml ≤
      C ^ D' * ((N + 1) * (simWidth st) ^ D') :=
    (Nat.mul_le_mul (by dsimp only [N]; omega : st.memTable.length + 1 ≤ N + 1) hpow).trans_eq
      (by ring)
  have hW_N : simWidth st ≤ (N + 1) * (simWidth st) ^ D' :=
    (Nat.le_self_pow (by omega : D' ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h1 : C ^ D' * ((N + 1) * (simWidth st) ^ D') ≤ C ^ D' * RHS :=
    Nat.mul_le_mul_left _ (by dsimp only [RHS]; omega)
  have h2 : K * simWidth st ≤ K * RHS :=
    Nat.mul_le_mul_left _ (hW_N.trans (by dsimp only [RHS]; omega))
  have h3 : (4 * C ^ D' + 4 * K + 16) * (RHS + 1) =
      4 * (C ^ D' * RHS) + 4 * (K * RHS) + 16 * RHS + 4 * C ^ D' + 4 * K + 16 := by ring
  dsimp only [RHS, N] at hmul hW_N h1 h2 h3 ⊢
  omega

private theorem blockSim_prefixLookup_inO {D K : ℕ} (hD : 2 ≤ D) {key : BlockSimState → ℕ}
    (hkey : SimComp key encNat D) (hbd : ∀ st, (encNat (key st)).length ≤ K * simWidth st) :
    ∃ D', D ≤ D' ∧
      SimComp (fun st => prefixLookup st.inputTotalLen st.inputPrefix (key st)) encNat D' := by
  obtain ⟨d_pl, hpl⟩ := computableInO_prefixLookup
  let D' := max D d_pl
  let C := K + 2
  refine ⟨D', le_max_left _ _, weaken_same
    (hpl.comp (sim_prod (sim_prod (sim_of_lin encBlockSimState_inputTotalLen_inO)
      (sim_lift (le_max_left D d_pl) hkey)) (sim_of_lin encBlockSimState_inputPrefix_inO)))
    (4 * C ^ D' + 4 * K + 32) fun st => ?_⟩
  dsimp only [Function.comp_apply]
  have hW1 := simWidth_pos st
  have hkey_sz : (key st).size ≤ K * simWidth st := by
    rw [← Nat.size_eq_bits_len, ← encNat_apply]
    exact hbd st
  have hrest : st.inputTotalLen.size + st.inputPrefix.length.size +
      listMax (fun v => (encNat v).length) st.inputPrefix + 1 ≤ simWidth st := by
    unfold simWidth
    omega
  have hpow : (st.inputTotalLen.size + (key st).size + st.inputPrefix.length.size +
      listMax (fun v => (encNat v).length) st.inputPrefix + 1) ^ d_pl ≤
      C ^ D' * (simWidth st) ^ D' :=
    pow_scale_le_of_pos (by dsimp only [C]; omega) hW1 (le_max_right D d_pl)
      (by dsimp only [C]; nlinarith)
  have hpair : (encProd (encProd encNat encNat) (encList encNat)
      ((st.inputTotalLen, key st), st.inputPrefix)).length ≤
      4 * simWidth st + 2 * (K * simWidth st) + (encBlockSimState st).length + 4 := by
    rw [length_encProd, length_encProd]
    dsimp only
    rw [encNat_apply, Nat.size_eq_bits_len]
    have := encBlockSimState_inputPrefix_length_le st
    have := hbd st
    omega
  set N := st.inputPrefix.length + st.memTable.length
  set RHS := (encBlockSimState st).length + (N + 1) * (simWidth st) ^ D'
  have hmul : (st.inputPrefix.length + 1) *
      (st.inputTotalLen.size + (key st).size + st.inputPrefix.length.size +
        listMax (fun v => (encNat v).length) st.inputPrefix + 1) ^ d_pl ≤
      C ^ D' * ((N + 1) * (simWidth st) ^ D') :=
    (Nat.mul_le_mul (by dsimp only [N]; omega : st.inputPrefix.length + 1 ≤ N + 1) hpow).trans_eq
      (by ring)
  have hW_N : simWidth st ≤ (N + 1) * (simWidth st) ^ D' :=
    (Nat.le_self_pow (by omega : D' ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h1 : C ^ D' * ((N + 1) * (simWidth st) ^ D') ≤ C ^ D' * RHS :=
    Nat.mul_le_mul_left _ (by dsimp only [RHS]; omega)
  have h2 : K * simWidth st ≤ K * RHS :=
    Nat.mul_le_mul_left _ (hW_N.trans (by dsimp only [RHS]; omega))
  have h3 : (4 * C ^ D' + 4 * K + 32) * (RHS + 1) =
      4 * (C ^ D' * RHS) + 4 * (K * RHS) + 32 * RHS + 4 * C ^ D' + 4 * K + 32 := by ring
  dsimp only [RHS, N] at hmul hW_N h1 h2 h3 ⊢
  omega

private theorem blockSim_memTableLookup_len_le (st : BlockSimState) (key : ℕ) :
    (encOption encNat (memTableLookup key st.memTable)).length ≤ simWidth st := by
  have hinv : ∀ (l : List RAMWriteEntry) (acc : Option ℕ),
      (encOption encNat acc).length ≤
        listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1 →
      (∀ e ∈ l, (encRAMWriteEntry e).length ≤
        listMax (fun e => (encRAMWriteEntry e).length) st.memTable) →
      (encOption encNat (l.foldl (fun (s : ℕ × Option ℕ) (e : RAMWriteEntry) =>
        if e.addr == s.1 then (s.1, some e.val) else s) (key, acc)).2).length ≤
        listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1 := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons e t ih =>
      intro acc hacc hl
      rw [List.foldl_cons]
      split_ifs
      · have hv : (encOption encNat (some e.val)).length ≤
            listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1 := by
          have := hl e List.mem_cons_self
          rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd] at this
          dsimp only at this
          rw [encOption_some, List.length_cons]
          omega
        exact ih (some e.val) hv fun x hx => hl x (List.mem_cons_of_mem _ hx)
      · exact ih acc hacc fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact (hinv st.memTable none (by simp [encOption_none]) fun e he =>
    le_listMax (f := fun e => (encRAMWriteEntry e).length) he).trans
    (by unfold simWidth; omega)

private theorem blockSim_updMem_inO (prog : List FlatAddInstr) {D0 K_sm : ℕ}
    (h2_D0 : 2 ≤ D0) (hK1 : 1 ≤ K_sm)
    (hvab : SimComp (fun st =>
      let ins := prog.getD st.pc faultFlatInstr
      (st.regs.getD ins.a 0, st.regs.getD ins.b 0)) (encProd encNat encNat) D0)
    (hKsm : ∀ st : BlockSimState,
      let ins := prog.getD st.pc faultFlatInstr
      (encNat ins.tag).length + (encNat (st.regs.getD ins.a 0)).length +
        (encNat (st.regs.getD ins.b 0)).length ≤ K_sm * simWidth st) :
    ∃ D, D0 ≤ D ∧ SimComp (fun st =>
      let ins := prog.getD st.pc faultFlatInstr
      st.memTable.map fun e =>
        if e.addr == st.regs.getD ins.a 0 then ⟨e.addr, st.regs.getD ins.b 0⟩ else e)
      (encList encRAMWriteEntry) D := by
  have hupdStep : TMPoly (fun p : (ℕ × ℕ) × RAMWriteEntry =>
      if p.2.addr == p.1.1 then ⟨p.2.addr, p.1.2⟩ else p.2)
      (encProd (encProd encNat encNat) encRAMWriteEntry) encRAMWriteEntry := by
    open MultiTapeTM.ComputableInPolyTime in
    have hkv := fst (encProd encNat encNat) encRAMWriteEntry
    have he := snd (encProd encNat encNat) encRAMWriteEntry
    have ha := encRAMWriteEntry_addr_polyTime he
    exact (beq ha ((fst encNat encNat).comp hkv)).ite'
      (encRAMWriteEntry_mk_polyTime ha ((snd encNat encNat).comp hkv)) he
  obtain ⟨d_upd, hupdMap⟩ := computableInO_streamMapWith _ hupdStep
  let D := max D0 d_upd
  let C := 4 * K_sm + 4
  refine ⟨D, le_max_left _ _, weaken_same
    (hupdMap.comp (sim_prod (sim_lift (le_max_left D0 d_upd) hvab)
      (sim_of_lin encBlockSimState_memTable_inO))) (4 * C ^ D + 8 * K_sm + 32) fun st => ?_⟩
  dsimp only [Function.comp_apply]
  have hW1 := simWidth_pos st
  have hkv : (encProd encNat encNat (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0,
      st.regs.getD (prog.getD st.pc faultFlatInstr).b 0)).length ≤
      2 * (K_sm * simWidth st) + 1 := by
    rw [length_encProd]
    dsimp only
    have := hKsm st
    omega
  have hlm : listMax (fun e => (encRAMWriteEntry e).length) st.memTable ≤ simWidth st := by
    unfold simWidth
    omega
  have hpow : ((encProd encNat encNat (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0,
      st.regs.getD (prog.getD st.pc faultFlatInstr).b 0)).length +
      listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1) ^ d_upd ≤
      C ^ D * (simWidth st) ^ D :=
    pow_scale_le_of_pos (by dsimp only [C]; omega) hW1 (le_max_right D0 d_upd)
      (by dsimp only [C]; nlinarith)
  have hpair : (encProd (encProd encNat encNat) (encList encRAMWriteEntry)
      ((st.regs.getD (prog.getD st.pc faultFlatInstr).a 0,
        st.regs.getD (prog.getD st.pc faultFlatInstr).b 0), st.memTable)).length ≤
      4 * (K_sm * simWidth st) + (encBlockSimState st).length + 4 := by
    rw [length_encProd]
    dsimp only
    have := encBlockSimState_memTable_length_le st
    omega
  set N := st.inputPrefix.length + st.memTable.length
  set RHS := (encBlockSimState st).length + (N + 1) * (simWidth st) ^ D
  have hmul := (Nat.mul_le_mul (by dsimp only [N]; omega : st.memTable.length + 1 ≤ N + 1)
    hpow).trans_eq (by ring : (N + 1) * (C ^ D * (simWidth st) ^ D) =
      C ^ D * ((N + 1) * (simWidth st) ^ D))
  have hW_N : simWidth st ≤ (N + 1) * (simWidth st) ^ D :=
    (Nat.le_self_pow (by omega : D ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h1 : C ^ D * ((N + 1) * (simWidth st) ^ D) ≤ C ^ D * RHS :=
    Nat.mul_le_mul_left _ (by dsimp only [RHS]; omega)
  have h2 : K_sm * simWidth st ≤ K_sm * RHS :=
    Nat.mul_le_mul_left _ (hW_N.trans (by dsimp only [RHS]; omega))
  have h3 : (4 * C ^ D + 8 * K_sm + 32) * (RHS + 1) =
      4 * (C ^ D * RHS) + 8 * (K_sm * RHS) + 32 * RHS + 4 * C ^ D + 8 * K_sm + 32 := by ring
  dsimp only [RHS, N] at hmul hW_N h1 h2 h3 ⊢
  omega

private theorem blockSim_lookVal_len_le (st : BlockSimState) (key : ℕ) :
    (encNat ((memTableLookup key st.memTable).getD
      (prefixLookup st.inputTotalLen st.inputPrefix key))).length ≤ simWidth st := by
  have hml := blockSim_memTableLookup_len_le st key
  cases hopt : memTableLookup key st.memTable with
  | some v =>
    simp only [Option.getD_some]
    rw [hopt, encOption_some, List.length_cons] at hml
    omega
  | none =>
    simp only [Option.getD_none, prefixLookup_eq]
    cases key with
    | zero =>
      simp only [RAMSparseSnapshot.initMemOfPrefix, encNat_apply, Nat.size_eq_bits_len]
      unfold simWidth
      omega
    | succ j =>
      simp only [RAMSparseSnapshot.initMemOfPrefix, List.getD_eq_getElem?_getD]
      cases hg : st.inputPrefix[j]? with
      | none => simp [encNat_apply]
      | some v =>
        simp only [Option.getD_some]
        exact (le_listMax (f := fun v => (encNat v).length) (List.mem_of_getElem? hg)).trans
          (by unfold simWidth; omega)

private theorem computableInO_blockSimStep (prog : List FlatAddInstr) :
    ∃ d : ℕ, SimComp (blockSimStep prog) encBlockSimState d := by
  obtain ⟨D0, K_sm, h2_D0, hK1, hsm, hKsm⟩ := blockSim_small_inO prog
  have htag := (MultiTapeTM.ComputableInO.fst encNat _).comp_linear hsm
  have hvab := (MultiTapeTM.ComputableInO.snd encNat _).comp_linear hsm
  have hva := (MultiTapeTM.ComputableInO.fst encNat encNat).comp_linear hvab
  have hvb := (MultiTapeTM.ComputableInO.snd encNat encNat).comp_linear hvab
  obtain ⟨D1, hD01, hlookMem⟩ := blockSim_memLookup_inO (K := K_sm) h2_D0 hvb
    fun st => by
      dsimp only [Function.comp_apply]
      have := hKsm st
      omega
  obtain ⟨D2, hD02, hlookPref⟩ := blockSim_prefixLookup_inO (K := K_sm) h2_D0 hvb
    fun st => by
      dsimp only [Function.comp_apply]
      have := hKsm st
      omega
  obtain ⟨D3, hD03, hstoreLook⟩ := blockSim_memLookup_inO (K := K_sm) h2_D0 hva
    fun st => by
      dsimp only [Function.comp_apply]
      have := hKsm st
      omega
  let D4 := max (max D1 D2) D3
  have hlookMem4 : SimComp _ (encOption encNat) D4 :=
    sim_lift (le_trans (le_max_left _ _) (le_max_left _ _)) hlookMem
  have hlookPref4 : SimComp _ encNat D4 :=
    sim_lift (le_trans (le_max_right _ _) (le_max_left _ _)) hlookPref
  have hlookVal : SimComp (fun st =>
      (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0) st.memTable).getD
        (prefixLookup st.inputTotalLen st.inputPrefix
          (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0))) encNat D4 :=
    (weaken_same (((ComputableInDegree.isSome encNat).inO_one.comp_linear hlookMem4).ite
      ((ComputableInDegree.getD (enc₁ := encNat) (enc := encOption encNat) 0).inO_one.comp_linear
        hlookMem4) hlookPref4) 8 fun st => by split_ifs <;> omega).of_enc_eq fun st =>
      congrArg encNat (by
        dsimp only [Function.comp_apply]
        have hopt (o : Option ℕ) (d : ℕ) : o.getD d = if o.isSome = true then o.getD 0 else d := by
          cases o <;> rfl
        exact hopt _ _)
  have hhasStore := (ComputableInDegree.isSome encNat).inO_one.comp_linear
    (sim_lift (D := D4) (le_max_right _ _) hstoreLook)
  obtain ⟨d_core, hcore⟩ := sim_poly_of_W (K := 32)
    (sim_prod (sim_prod (sim_of_lin encBlockSimState_ok_inO)
      (sim_prod (sim_of_lin encBlockSimState_w_inO)
        (sim_prod (sim_of_lin encBlockSimState_pc_inO) (sim_of_lin encBlockSimState_regs_inO))))
      (sim_prod hlookVal hhasStore)) (by decide) (fun st => by
      rw [length_encProd, length_encProd, length_encProd, length_encProd, length_encProd]
      dsimp only [Function.comp_apply]
      have := encBool_length_le_two st.ok
      have := encBool_length_le_two
        (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome
      have := blockSim_lookVal_len_le st (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0)
      rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      unfold simWidth at *
      omega) (blockSimCore_polyTime prog)
  obtain ⟨D_upd, _, hupdCall0⟩ := blockSim_updMem_inO prog h2_D0 hK1
    (hvab.of_enc_eq fun _ => rfl) hKsm
  obtain ⟨d_t5, ht5⟩ := sim_poly_of_W (K := K_sm + 1) htag (by omega)
    (fun st => by
      dsimp only [Function.comp_apply]
      have := hKsm st
      have := simWidth_pos st
      nlinarith)
    (MultiTapeTM.ComputableInPolyTime.beq MultiTapeTM.ComputableInPolyTime.id'
      (MultiTapeTM.ComputableInPolyTime.const 5))
  let D := max (max D4 d_core) (max D_upd (max D0 d_t5))
  have hD4_D : D4 ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcore_D : SimComp _ _ D := sim_lift (D := D) (le_max_left _ _) hcore
  have hAnd := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun p : Bool × Bool => p.1 && p.2).inO_one
  have hcondUpd : SimComp _ encBool D := hAnd.comp_linear (sim_prod
    (hAnd.comp_linear (sim_prod (sim_of_lin encBlockSimState_ok_inO)
      (sim_lift (D := D) (le_trans (le_max_right _ _) (le_max_right _ _)) ht5)))
    (sim_lift (D := D) hD4_D hhasStore))
  have hupdMem : SimComp _ (encList encRAMWriteEntry) D :=
    weaken_same (hcondUpd.ite
      (sim_lift (D := D) (le_trans (le_max_left _ _) (le_max_right _ _)) hupdCall0)
      (sim_of_lin (D := D) encBlockSimState_memTable_inO)) 8 fun st => by split_ifs <;> omega
  have hres := encBlockSimState_mk_inO
    ((MultiTapeTM.ComputableInO.fst encBool _).comp_linear hcore_D)
    (sim_of_lin (D := D) encBlockSimState_w_inO)
    (sim_of_lin (D := D) encBlockSimState_inputTotalLen_inO)
    (sim_of_lin (D := D) encBlockSimState_inputPrefix_inO)
    ((MultiTapeTM.ComputableInO.fst encNat _).comp_linear
      ((MultiTapeTM.ComputableInO.snd encBool _).comp_linear hcore_D))
    ((MultiTapeTM.ComputableInO.snd encNat _).comp_linear
      ((MultiTapeTM.ComputableInO.snd encBool _).comp_linear hcore_D)) hupdMem
  exact ⟨D, (weaken_same hres 16 fun _ => by omega).of_enc_eq fun st =>
    congrArg encBlockSimState (by dsimp only [Function.comp_apply, blockSimStep, blockSimCore])⟩

/-- Correctness invariant linking `BlockSimState` to a concrete `WordRAM.State r`. -/
private def BlockSimInv {r : ℕ} (q : RAMBlockQuery r) (st : BlockSimState) (cur : State r) : Prop :=
  st.ok = true ∧
  st.w = q.w ∧
  st.inputTotalLen = q.inputTotalLen ∧
  st.inputPrefix = q.inputPrefix ∧
  st.pc = cur.pc ∧
  st.regs = List.ofFn cur.data.regs ∧
  st.memTable.map RAMWriteEntry.addr = q.endSnap.writes.map RAMWriteEntry.addr ∧
  (∀ e ∈ st.memTable, e.val = cur.data.mem e.addr) ∧
  cur.data.Bounded q.w ∧
  (∀ addr, addr ∉ q.endSnap.addrSet →
    cur.data.mem addr = RAMSparseSnapshot.initMemOfPrefix q.inputTotalLen q.inputPrefix addr)

private theorem writesStrictlySorted_of_map_addr_eq {ws₁ ws₂ : List RAMWriteEntry}
    (heq : ws₁.map RAMWriteEntry.addr = ws₂.map RAMWriteEntry.addr)
    (hsort : RAMSparseSnapshot.writesStrictlySorted ws₂ = true) :
    RAMSparseSnapshot.writesStrictlySorted ws₁ = true := by
  induction ws₁ generalizing ws₂ with
  | nil => rfl
  | cons a t ih =>
    cases ws₂ with
    | nil => simp at heq
    | cons a' t' =>
      simp only [List.map_cons, List.cons.injEq] at heq
      cases t with
      | nil => rfl
      | cons b rest =>
        cases t' with
        | nil => simp at heq
        | cons b' rest' =>
          simp only [List.map_cons, List.cons.injEq] at heq hsort
          simp only [RAMSparseSnapshot.writesStrictlySorted, Bool.and_eq_true,
            decide_eq_true_eq] at hsort ⊢
          exact ⟨heq.1.symm ▸ heq.2.1.symm ▸ hsort.1, ih (by simp [heq.2.1, heq.2.2]) hsort.2⟩

private theorem blockSimInv_memLookup {r : ℕ} {q : RAMBlockQuery r} {st : BlockSimState}
    {cur : State r} (hinv : BlockSimInv q st cur)
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true) (addr : ℕ) :
    (memTableLookup addr st.memTable).getD (prefixLookup st.inputTotalLen st.inputPrefix addr) =
      cur.data.mem addr := by
  have hsort : RAMSparseSnapshot.writesStrictlySorted st.memTable = true :=
    writesStrictlySorted_of_map_addr_eq hinv.2.2.2.2.2.2.1 hend_sort
  rw [memTableLookup_eq_of_strictlySorted addr st.memTable hsort, prefixLookup_eq,
    hinv.2.2.1, hinv.2.2.2.1]
  cases hf : st.memTable.find? (fun e => decide (e.addr = addr)) with
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    have hmem := List.mem_of_find?_eq_some hf
    have heq : e.addr = addr := by have := List.find?_some hf; simpa using this
    rw [hinv.2.2.2.2.2.2.2.1 e hmem, heq]
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have hnot : addr ∉ q.endSnap.addrSet := by
      simp only [RAMSparseSnapshot.addrSet, List.mem_toFinset]
      rw [← hinv.2.2.2.2.2.2.1, List.mem_map]
      rintro ⟨e, he, hea⟩
      have := List.find?_eq_none.mp hf e he
      simp [hea] at this
    exact (hinv.2.2.2.2.2.2.2.2.2 addr hnot).symm

private theorem blockSimInv_hasStore_iff {r : ℕ} {q : RAMBlockQuery r} {st : BlockSimState}
    {cur : State r} (hinv : BlockSimInv q st cur)
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true) (addr : ℕ) :
    (memTableLookup addr st.memTable).isSome = true ↔ addr ∈ q.endSnap.addrSet := by
  have hsort : RAMSparseSnapshot.writesStrictlySorted st.memTable = true :=
    writesStrictlySorted_of_map_addr_eq hinv.2.2.2.2.2.2.1 hend_sort
  rw [memTableLookup_eq_of_strictlySorted addr st.memTable hsort]
  simp only [Option.isSome_map, Option.isSome_iff_exists, RAMSparseSnapshot.addrSet,
    List.mem_toFinset, ← hinv.2.2.2.2.2.2.1, List.mem_map]
  constructor
  · rintro ⟨e, hf⟩
    exact ⟨e, List.mem_of_find?_eq_some hf, by have := List.find?_some hf; simpa using this⟩
  · rintro ⟨e, he, hea⟩
    cases hf : st.memTable.find? (fun x => decide (x.addr = addr)) with
    | some x => exact ⟨x, rfl⟩
    | none => have := List.find?_eq_none.mp hf e he; simp [hea] at this

private theorem blockSimStep_iff_of_fail {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    {st : BlockSimState} {cur : State r}
    (hfail : (blockSimStep (progToFlat p) st).ok = false)
    (hno : ∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet → False) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) :=
  ⟨fun h => (by rw [hfail] at h; cases h), fun nxt hn hw => False.elim (hno nxt hn hw)⟩

private theorem blockSimStep_iff_of_pure_next {r : ℕ} {p : Program .additive r}
    {q : RAMBlockQuery r} {st : BlockSimState} {cur : State r} (nxt : State r)
    (hinv : BlockSimInv q st cur) (hstep : WordRAM.step q.w p cur = .next nxt)
    (hmem : nxt.data.mem = cur.data.mem) (hwr : Probe.writes (probes p cur) = ∅)
    (hsim : blockSimStep (progToFlat p) st =
      { st with pc := nxt.pc, regs := List.ofFn nxt.data.regs }) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt', Next q.w p cur nxt' ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt') ∧
    (∀ nxt', Next q.w p cur nxt' → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt') := by
  have hinv' : BlockSimInv q (blockSimStep (progToFlat p) st) nxt := by
    rw [hsim]
    exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, rfl, rfl, hinv.2.2.2.2.2.2.1,
      fun e he => (hinv.2.2.2.2.2.2.2.1 e he).trans (congrFun hmem.symm e.addr),
      Next.bounded hstep hinv.2.2.2.2.2.2.2.2.1,
      fun a ha => (congrFun hmem a).trans (hinv.2.2.2.2.2.2.2.2.2 a ha)⟩
  refine ⟨fun _ => ⟨nxt, hstep, by simp [hwr], hinv'⟩, fun nxt' hn _ => ?_⟩
  rw [show Next q.w p cur nxt' ↔ WordRAM.step q.w p cur = .next nxt' from Iff.rfl, hstep] at hn
  cases hn
  exact hinv'

private theorem blockSimStep_iff_alu {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    {st : BlockSimState} {cur : State r} (hinv : BlockSimInv q st cur)
    {f : Basis.additive.Op} {d : Fin r} {args : Fin (Basis.additive.Arity f) → Fin r}
    (hpc_ins : p[cur.pc]? = some (.op (.alu f d args)))
    (hins_eq : (progToFlat p).getD st.pc faultFlatInstr = instrToFlat (.op (.alu f d args))) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  have ⟨hok, hw, _, _, hpc, hregs, _, _, hbd, _⟩ := hinv
  have hgetD_reg : ∀ i : Fin r, st.regs.getD i.val 0 = cur.data.regs i := fun i => by
    rw [hregs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn,
      Option.getD_some]
  have hofFn_getD : ∀ i : Fin r, (List.ofFn cur.data.regs).getD i.val 0 = cur.data.regs i :=
    fun i => hregs ▸ hgetD_reg i
  let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
  let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · let res := cur.data.regs (args i0) + cur.data.regs (args i1)
    have hfl : instrToFlat (Instr.op (Op.alu ⟨.bin .add, hop⟩ d args)) =
        ⟨2, d.val, (args i0).val, (args i1).val⟩ := by simp [instrToFlat, i0, i1]
    have hinterp : Basis.additive.interp q.w ⟨.bin .add, by simp⟩ (cur.data.regs ∘ args) =
        some res := by
      simpa [additiveOpEval, res, i0, i1] using
        additiveOp_interp_eq q.w ⟨.bin .add, by simp⟩ args cur.data.regs
    by_cases hfr : Fits q.w res
    · refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d res⟩ hinv
        (by unfold WordRAM.step; simp [hpc_ins, Op.eval, hinterp, Data.put, hfr]) rfl
        (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq, hfl]
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq,
        beq_self_eq_true, hw, hregs, hofFn_getD,
        show cur.data.regs (args i0) + cur.data.regs (args i1) = res from rfl,
        decide_eq_true hfr, hpc, List.set_ofFn, Data.set, Bool.and_false, Bool.false_and]
    · refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        unfold Next WordRAM.step at hn
        simp [hpc_ins, Op.eval, hinterp, Data.put, hfr] at hn
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq, hfl]
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq,
        beq_self_eq_true, hw, hgetD_reg,
        show cur.data.regs (args i0) + cur.data.regs (args i1) = res from rfl,
        decide_eq_false hfr]
  · let res := cur.data.regs (args i0) - cur.data.regs (args i1)
    have hfl : instrToFlat (Instr.op (Op.alu ⟨.bin .sub, hop⟩ d args)) =
        ⟨3, d.val, (args i0).val, (args i1).val⟩ := by simp [instrToFlat, i0, i1]
    have hfr : Fits q.w res := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hbd.1 (args i0))
    have hinterp : Basis.additive.interp q.w ⟨.bin .sub, by simp⟩ (cur.data.regs ∘ args) =
        some res := by
      simpa [additiveOpEval, res, i0, i1] using
        additiveOp_interp_eq q.w ⟨.bin .sub, by simp⟩ args cur.data.regs
    refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d res⟩ hinv
      (by unfold WordRAM.step; simp [hpc_ins, Op.eval, hinterp, Data.put, hfr]) rfl
      (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
    dsimp only [blockSimStep, blockSimCore]
    rw [hins_eq, hfl]
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, beq_self_eq_true,
      hregs, hofFn_getD, show cur.data.regs (args i0) - cur.data.regs (args i1) = res from rfl, hpc,
      List.set_ofFn, Data.set, Bool.and_false, Bool.false_and]

private theorem blockSimStep_iff_store {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    {st : BlockSimState} {cur : State r}
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    (hinv : BlockSimInv q st cur) {addrReg valReg : Fin r}
    (hpc_ins : p[cur.pc]? = some (.op (.store addrReg valReg)))
    (hins_eq : (progToFlat p).getD st.pc faultFlatInstr =
      instrToFlat (.op (.store addrReg valReg))) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  have ⟨hok, hw, hitl, hpref, hpc, hregs, haddrs, hvals, hbd, hout⟩ := hinv
  have hgetD_reg : ∀ i : Fin r, st.regs.getD i.val 0 = cur.data.regs i := fun i => by
    rw [hregs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn,
      Option.getD_some]
  let addr := cur.data.regs addrReg
  let val := cur.data.regs valReg
  have hstep_eq : WordRAM.step q.w p cur = .next ⟨cur.pc + 1, cur.data.write addr val⟩ := by
    unfold WordRAM.step
    simp [hpc_ins, Op.eval, addr, val]
  have hpw : Probe.writes (probes p cur) = {addr} := by
    simp [probes, hpc_ins, Op.probes, Probe.writes, addr]
  have hhas := blockSimInv_hasStore_iff hinv hend_sort addr
  by_cases ha : addr ∈ q.endSnap.addrSet
  · have hhas_t : (memTableLookup addr st.memTable).isSome = true := hhas.mpr ha
    have hsim : blockSimStep (progToFlat p) st =
        { st with pc := cur.pc + 1, memTable :=
            st.memTable.map fun e => if e.addr == addr then ⟨e.addr, val⟩ else e } := by
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, instrToFlat, Nat.reduceBEq,
        beq_self_eq_true, hgetD_reg, show cur.data.regs addrReg = addr from rfl,
        show cur.data.regs valReg = val from rfl, hhas_t, hpc, Bool.and_self]
    have hinv' : BlockSimInv q (blockSimStep (progToFlat p) st)
        ⟨cur.pc + 1, cur.data.write addr val⟩ := by
      rw [hsim]
      refine ⟨hok, hw, hitl, hpref, rfl, hregs, ?_, ?_, Next.bounded hstep_eq hbd, fun a ha' => by
        have hne : a ≠ addr := fun h => ha' (h ▸ ha)
        simp only [Data.write, Function.update_of_ne hne]
        exact hout a ha'⟩
      · simp only [List.map_map]
        rw [← haddrs]
        congr 1
        funext e
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl
      · intro e he
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        by_cases hmatch : e₀.addr = addr
        · simp [hmatch, Data.write]
        · simp only [beq_eq_false_iff_ne.2 hmatch, Bool.false_eq_true, ↓reduceIte, Data.write,
            Function.update_of_ne hmatch]
          exact hvals e₀ he₀
    refine ⟨fun _ => ⟨_, hstep_eq, by rw [hpw]; exact Finset.singleton_subset_iff.mpr ha, hinv'⟩,
      fun nxt hn _ => ?_⟩
    rw [show Next q.w p cur nxt ↔ WordRAM.step q.w p cur = .next nxt from Iff.rfl, hstep_eq] at hn
    cases hn
    exact hinv'
  · refine blockSimStep_iff_of_fail ?_ fun _ _ hsub =>
      absurd (Finset.singleton_subset_iff.mp (hpw ▸ hsub)) ha
    have hhas_f : (memTableLookup addr st.memTable).isSome = false :=
      Bool.eq_false_iff.mpr fun h => ha (hhas.mp h)
    dsimp only [blockSimStep, blockSimCore]
    rw [hins_eq]
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, instrToFlat, Nat.reduceBEq,
      beq_self_eq_true, hgetD_reg, show cur.data.regs addrReg = addr from rfl, hhas_f,
      Bool.false_eq_true]

private theorem blockSimStep_step_iff {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    {st : BlockSimState} {cur : State r}
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    (hinv : BlockSimInv q st cur) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  have ⟨hok, hw, _, _, hpc, hregs, _, _, _, _⟩ := hinv
  have hgetD_reg : ∀ i : Fin r, st.regs.getD i.val 0 = cur.data.regs i := fun i => by
    rw [hregs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn,
      Option.getD_some]
  have hofFn_getD : ∀ i : Fin r, (List.ofFn cur.data.regs).getD i.val 0 = cur.data.regs i :=
    fun i => hregs ▸ hgetD_reg i
  have hprog_get : (progToFlat p).getD st.pc faultFlatInstr =
      match p[cur.pc]? with | some ins => instrToFlat ins | none => faultFlatInstr := by
    rw [hpc, List.getD_eq_getElem?_getD, progToFlat, List.getElem?_map]
    cases p[cur.pc]? <;> rfl
  cases hpc_ins : p[cur.pc]? with
  | none =>
    refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
      simp [Next, WordRAM.step, hpc_ins] at hn
    dsimp only [blockSimStep, blockSimCore]
    rw [hprog_get, hpc_ins]
    simp [hok, faultFlatInstr]
  | some ins =>
    have hins_eq : (progToFlat p).getD st.pc faultFlatInstr = instrToFlat ins := by
      rw [hprog_get, hpc_ins]
    cases ins with
    | halt reg =>
      refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        simp [Next, WordRAM.step, hpc_ins] at hn
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp [hok, instrToFlat]
    | rand d b =>
      refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        simp [Next, WordRAM.step, hpc_ins] at hn
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp [hok, instrToFlat, faultFlatInstr]
    | jump t =>
      refine blockSimStep_iff_of_pure_next ⟨t, cur.data⟩ hinv
        (by simp [WordRAM.step, hpc_ins]) rfl (by simp [probes, hpc_ins, Probe.writes]) ?_
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp [hok, instrToFlat, hregs]
    | branch c t =>
      let tpc := if c.Holds cur.data then t else cur.pc + 1
      refine blockSimStep_iff_of_pure_next ⟨tpc, cur.data⟩ hinv
        (by simp [WordRAM.step, hpc_ins, tpc]) rfl (by simp [probes, hpc_ins, Probe.writes]) ?_
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      cases c with
      | eq a b =>
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, instrToFlat, Nat.reduceBEq,
          beq_self_eq_true, hpc, hregs, hofFn_getD, tpc, Cond.Holds, beq_iff_eq, Bool.and_false,
          Bool.false_and]
        by_cases h : cur.data.regs a = cur.data.regs b <;> simp [h]
      | lt a b =>
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, instrToFlat, Nat.reduceBEq,
          beq_self_eq_true, hpc, hregs, hofFn_getD, tpc, Cond.Holds, decide_eq_true_eq,
          Bool.and_false, Bool.false_and]
        by_cases h : cur.data.regs a < cur.data.regs b <;> simp [h]
    | op o =>
      cases o with
      | const d v =>
        by_cases hfv : Fits q.w v
        · refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d v⟩ hinv
            (by simp [WordRAM.step, hpc_ins, Op.eval, Data.put, hfv]) rfl
            (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
          dsimp only [blockSimStep, blockSimCore]
          rw [hins_eq]
          simp [hok, instrToFlat, hw, hfv, hpc, hregs, List.set_ofFn, Data.set]
        · refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
            simp [Next, WordRAM.step, hpc_ins, Op.eval, Data.put, hfv] at hn
          dsimp only [blockSimStep, blockSimCore]
          rw [hins_eq]
          simp [hok, instrToFlat, hw, hfv]
      | copy d s =>
        refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d (cur.data.regs s)⟩ hinv
          (by simp [WordRAM.step, hpc_ins, Op.eval]) rfl
          (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
        dsimp only [blockSimStep, blockSimCore]
        rw [hins_eq]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, instrToFlat, Nat.reduceBEq,
          beq_self_eq_true, hpc, hregs, hofFn_getD, List.set_ofFn, Data.set, Bool.and_false,
          Bool.false_and]
      | alu f d args => exact blockSimStep_iff_alu hinv hpc_ins hins_eq
      | load d addrReg =>
        have hlv := blockSimInv_memLookup hinv hend_sort (cur.data.regs addrReg)
        refine blockSimStep_iff_of_pure_next
          ⟨cur.pc + 1, cur.data.set d (cur.data.mem (cur.data.regs addrReg))⟩ hinv
          (by simp [WordRAM.step, hpc_ins, Op.eval]) rfl
          (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
        dsimp only [blockSimStep, blockSimCore]
        rw [hins_eq]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, instrToFlat, Nat.reduceBEq,
          beq_self_eq_true, hpc, hregs, hofFn_getD, hlv, List.set_ofFn, Data.set, Bool.and_false,
          Bool.false_and]
      | store addrReg valReg => exact blockSimStep_iff_store hend_sort hinv hpc_ins hins_eq

private theorem blockSimStep_of_not_ok (prog : List FlatAddInstr) (st : BlockSimState)
    (h : st.ok = false) : blockSimStep prog st = st := by
  cases st; dsimp only at h; subst h; simp [blockSimStep, blockSimCore]

private theorem blockSimStep_iter_iff {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    (st₀ : BlockSimState) (s₀ : State r) (hinv₀ : BlockSimInv q st₀ s₀) (k : ℕ) :
    (((blockSimStep (progToFlat p))^[k] st₀).ok = true →
      ∃ s_k, RunsInWriteSet q.w p q.endSnap.addrSet s₀ s_k k ∧
        BlockSimInv q ((blockSimStep (progToFlat p))^[k] st₀) s_k) ∧
    (∀ s_k, RunsInWriteSet q.w p q.endSnap.addrSet s₀ s_k k →
      BlockSimInv q ((blockSimStep (progToFlat p))^[k] st₀) s_k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨s₀, .refl s₀, hinv₀⟩, fun s_k hr => ?_⟩
    cases hr; exact hinv₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro hok
      have hprev_ok : ((blockSimStep (progToFlat p))^[k] st₀).ok = true := by
        cases h0 : ((blockSimStep (progToFlat p))^[k] st₀).ok
        · rw [blockSimStep_of_not_ok _ _ h0] at hok; rw [h0] at hok; cases hok
        · rfl
      obtain ⟨s_k, hrun_k, hinv_k⟩ := ih.1 hprev_ok
      obtain ⟨nxt, hnext, hwr, hinv_nxt⟩ := (blockSimStep_step_iff hend_sort hinv_k).1 hok
      exact ⟨nxt, hrun_k.tail hnext hwr, hinv_nxt⟩
    · intro s_k hr
      cases hr with
      | tail hrun_prev hnext hwr =>
        exact (blockSimStep_step_iff hend_sort (ih.2 _ hrun_prev)).2 _ hnext hwr

private theorem blockSimStep_fields_of_fail (prog : List FlatAddInstr) (st : BlockSimState)
    (hfail : (blockSimStep prog st).ok = false) :
    (blockSimStep prog st).w = st.w ∧
    (blockSimStep prog st).inputTotalLen = st.inputTotalLen ∧
    (blockSimStep prog st).inputPrefix = st.inputPrefix ∧
    (blockSimStep prog st).pc = st.pc ∧
    (blockSimStep prog st).regs = st.regs ∧
    (blockSimStep prog st).memTable = st.memTable := by
  have hcore_eq : (blockSimCore prog st
      ((memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0) st.memTable).getD
        (prefixLookup st.inputTotalLen st.inputPrefix
          (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0)))
      (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome) =
      (false, (st.pc, st.regs)) := by
    dsimp only [blockSimStep] at hfail
    unfold blockSimCore at hfail ⊢
    cases hok : st.ok
    · simp
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfail ⊢
      match htag : (prog.getD st.pc faultFlatInstr).tag with
      | 0 =>
        simp only [htag, beq_self_eq_true, ↓reduceIte] at hfail ⊢
        by_cases hf : Fits st.w (prog.getD st.pc faultFlatInstr).b
        · simp only [decide_eq_true hf, ↓reduceIte] at hfail; cases hfail
        · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
      | 1 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail
        cases hfail
      | 2 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail ⊢
        by_cases hf : Fits st.w (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0 +
            st.regs.getD (prog.getD st.pc faultFlatInstr).c 0)
        · simp only [decide_eq_true hf, ↓reduceIte] at hfail; cases hfail
        · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
      | 3 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail
        cases hfail
      | 4 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail
        cases hfail
      | 5 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail ⊢
        cases hhas : (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0)
            st.memTable).isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [hhas, ↓reduceIte] at hfail; cases hfail
      | 6 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail
        cases hfail
      | 7 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail
        cases hfail
      | 8 =>
        simp only [htag, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hfail
        cases hfail
      | n + 9 =>
        have hne : ∀ k ≤ 8, (n + 9 == k) = false := fun k hk => beq_eq_false_iff_ne.2 (by omega)
        simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
          hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
          hne 8 (by decide), Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [blockSimStep]; rw [hcore_eq]
  · dsimp only [blockSimStep]; rw [hcore_eq]
  · dsimp only [blockSimStep]
    by_cases hc : (st.ok && ((prog.getD st.pc faultFlatInstr).tag == 5) &&
        (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome) =
        true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hok, htag⟩, hhas⟩ := hc
      dsimp only [blockSimStep, blockSimCore] at hfail
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htag, Nat.reduceBEq,
        beq_self_eq_true, hhas] at hfail
      cases hfail
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem blockSimInv_bounds {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    (hend_wf : q.endSnap.WellFormed q.w) {st : BlockSimState} {s : State r}
    (hinv : BlockSimInv q st s) (hpc : s.pc ≤ maxProgPC (progToFlat p)) :
    st.w = q.w ∧ st.inputTotalLen = q.inputTotalLen ∧ st.inputPrefix = q.inputPrefix ∧
    st.pc ≤ maxProgPC (progToFlat p) ∧
    st.regs.length = r ∧ (∀ v ∈ st.regs, Fits q.w v) ∧
    st.memTable.length = q.endSnap.writes.length ∧
    (∀ e ∈ st.memTable, Fits q.w e.addr ∧ Fits q.w e.val) := by
  rcases hinv with ⟨_, hw, hitl, hpref, hst_pc, hregs, haddrs, hvals, hbd, _⟩
  have hlen_m : st.memTable.length = q.endSnap.writes.length := by
    have := congrArg List.length haddrs; simpa using this
  refine ⟨hw, hitl, hpref, hst_pc ▸ hpc, by rw [hregs, List.length_ofFn], fun v hv => by
      rw [hregs] at hv; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; exact hbd.1 i,
    hlen_m, fun e he => ?_⟩
  have ha_in : e.addr ∈ q.endSnap.writes.map RAMWriteEntry.addr :=
    haddrs ▸ List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨e', he', hea⟩ := List.mem_map.mp ha_in
  exact ⟨hea ▸ (hend_wf.2.2 e' he').1, hvals e he ▸ hbd.2 e.addr⟩

private theorem blockSimStep_iter_bounds {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}
    (hend_wf : q.endSnap.WellFormed q.w)
    (st₀ : BlockSimState) (s₀ : State r) (hinv₀ : BlockSimInv q st₀ s₀)
    (hpc₀ : s₀.pc ≤ maxProgPC (progToFlat p)) (k : ℕ) :
    let st := (blockSimStep (progToFlat p))^[k] st₀
    st.w = q.w ∧ st.inputTotalLen = q.inputTotalLen ∧ st.inputPrefix = q.inputPrefix ∧
    st.pc ≤ maxProgPC (progToFlat p) ∧
    st.regs.length = r ∧ (∀ v ∈ st.regs, Fits q.w v) ∧
    st.memTable.length = q.endSnap.writes.length ∧
    (∀ e ∈ st.memTable, Fits q.w e.addr ∧ Fits q.w e.val) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    exact blockSimInv_bounds hend_wf hinv₀ hpc₀
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    cases hok' : (blockSimStep (progToFlat p) ((blockSimStep (progToFlat p))^[k] st₀)).ok with
    | false =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := blockSimStep_fields_of_fail _ _ hok'
      rw [h1, h2, h3, h4, h5, h6]; exact ih
    | true =>
      have hiter_ok : ((blockSimStep (progToFlat p))^[k + 1] st₀).ok = true := by
        rw [Function.iterate_succ_apply']; exact hok'
      obtain ⟨s_k1, hrun_k1, hinv_k1⟩ := (blockSimStep_iter_iff hend_wf.2.1 st₀ s₀ hinv₀ (k + 1)).1
        hiter_ok
      rw [Function.iterate_succ_apply'] at hinv_k1
      have hpc_k1 : s_k1.pc ≤ maxProgPC (progToFlat p) := by
        cases hrun_k1 with
        | tail _ hnext _ => exact next_pc_le_maxProgPC hnext
      exact blockSimInv_bounds hend_wf hinv_k1 hpc_k1

private theorem nodup_map_addr_of_strictlySorted (ws : List RAMWriteEntry)
    (hsort : RAMSparseSnapshot.writesStrictlySorted ws = true) :
    (ws.map RAMWriteEntry.addr).Nodup := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ht, hlt⟩ := writesStrictlySorted_tail hsort
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    rw [List.mem_map]
    rintro ⟨e, he, hea⟩
    have := hlt e he; omega

private def ramBlockInitTable {r : ℕ} (q : RAMBlockQuery r) : List RAMWriteEntry :=
  let endAddrs := q.endSnap.writes.map RAMWriteEntry.addr
  let baseVals := gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix) endAddrs
  let startVals := gatherByKey q.w (none : Option ℕ)
    (q.startSnap.writes.map fun e => (e.addr, some e.val)) endAddrs
  let initVals := List.zipWith (fun iv sv => sv.getD iv) baseVals startVals
  List.zipWith (fun a v => ⟨a, v⟩) endAddrs initVals

private theorem ramBlockInitTable_spec {r : ℕ} (q : RAMBlockQuery r)
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hstart : q.startSnap.WellFormed q.w) (hend : q.endSnap.WellFormed q.w) :
    (ramBlockInitTable q).map RAMWriteEntry.addr = q.endSnap.writes.map RAMWriteEntry.addr ∧
    ∀ e ∈ ramBlockInitTable q,
      e.val = (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix).data.mem e.addr := by
  unfold ramBlockInitTable
  dsimp only
  have htab_len : (q.inputTotalLen :: q.inputPrefix).length ≤ 2 ^ q.w := by
    simp only [List.length_cons]
    unfold Fits at hfitLen
    omega
  have hend_lt : ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (hend.2.2 e he).1
  have hst_nodup : ((q.startSnap.writes.map fun e => (e.addr, some e.val)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact nodup_map_addr_of_strictlySorted _ hstart.2.1
  have hst_lt : ∀ p ∈ q.startSnap.writes.map (fun e => (e.addr, some e.val)), p.1 < 2 ^ q.w := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact (hstart.2.2 e he).1
  rw [gatherByIndex_eq q.w 0 (q.inputTotalLen :: q.inputPrefix) _ htab_len hend_lt,
    gatherByKey_eq q.w (none : Option ℕ) _ _ hst_nodup hst_lt hend_lt]
  have hbase_eq : ∀ a : ℕ, (q.inputTotalLen :: q.inputPrefix).getD a 0 =
      RAMSparseSnapshot.initMemOfPrefix q.inputTotalLen q.inputPrefix a := fun a => by
    cases a <;> rfl
  have hstart_eq : ∀ a : ℕ,
      ((q.startSnap.writes.map fun e => (e.addr, some e.val)).find? fun p => p.1 == a).elim
        (none : Option ℕ) Prod.snd =
      (q.startSnap.writes.find? fun e => decide (e.addr = a)).map RAMWriteEntry.val := fun a => by
    induction q.startSnap.writes with
    | nil => rfl
    | cons e t ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      by_cases h : e.addr = a
      · simp [h]
      · simp only [beq_eq_false_iff_ne.2 h, decide_eq_false h]
        exact ih
  have hzip_eq : ∀ (xs : List ℕ) (f : ℕ → ℕ) (g : ℕ → Option ℕ),
      List.zipWith (fun a v => (⟨a, v⟩ : RAMWriteEntry)) xs
        (List.zipWith (fun iv sv => sv.getD iv) (xs.map f) (xs.map g)) =
      xs.map fun a => ⟨a, (g a).getD (f a)⟩ := by
    intro xs f g
    induction xs with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  rw [hzip_eq]
  refine ⟨by rw [List.map_map]; exact List.map_id _, fun e he => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
  dsimp only [RAMSparseSnapshot.toStatePref]
  rw [applyWrites_eq_of_strictlySorted _ _ hstart.2.1 a, hbase_eq a, hstart_eq a]
  cases q.startSnap.writes.find? (fun x => decide (x.addr = a)) <;> rfl

private def ramBlockStaticGuard {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  let N := (encRAMBlockQuery r q).length
  let gSteps := decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow)
  let gWidth := decide (q.w ≤ K_w * (N.size + 1))
  let gFitsLen := decide (q.inputTotalLen.size ≤ q.w)
  let gPrefLen := decide (q.inputPrefix.length ≤ q.inputTotalLen)
  let gPrefFits := prefilterFrames q.w N (encList encNat q.inputPrefix)
  let gStartRegs := prefilterFrames q.w N (encFinFn r encNat q.startSnap.regs)
  let gEndRegs := prefilterFrames q.w N (encFinFn r encNat q.endSnap.regs)
  let gStartWrPre :=
      prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes)
  let gEndWrPre := prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes)
  if gSteps && gWidth && gFitsLen && gPrefLen && gPrefFits && gStartRegs && gEndRegs &&
      gStartWrPre && gEndWrPre then
    if checkWritesWF q.w q.startSnap.writes && checkWritesWF q.w q.endSnap.writes then
      (gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
        (q.startSnap.writes.map RAMWriteEntry.addr)).all id
    else false
  else false

private theorem ramBlock_addrSet_subset_iff {r : ℕ} (q : RAMBlockQuery r)
    (hsw : q.startSnap.WellFormed q.w) (hew : q.endSnap.WellFormed q.w) :
    (gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
      (q.startSnap.writes.map RAMWriteEntry.addr)).all id = true ↔
      q.startSnap.addrSet ⊆ q.endSnap.addrSet := by
  have hnd : ((q.endSnap.writes.map fun e => (e.addr, true)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact nodup_map_addr_of_strictlySorted _ hew.2.1
  have hd : ∀ p ∈ q.endSnap.writes.map (fun e => (e.addr, true)), p.1 < 2 ^ q.w := fun p hp => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact (hew.2.2 e he).1
  have hq : ∀ a ∈ q.startSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (hsw.2.2 e he).1
  rw [gatherByKey_eq q.w false _ _ hnd hd hq, List.all_map]
  simp only [List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro hall a ha
    simp only [RAMSparseSnapshot.addrSet, List.mem_toFinset] at ha ⊢
    have h1 := hall a ha
    cases hf : (q.endSnap.writes.map fun e => (e.addr, true)).find? (fun p => p.1 == a) with
    | none => simp [hf] at h1
    | some p =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      have hea : e.addr = a := by
        have := List.find?_some hf
        simpa using this
      exact List.mem_map.mpr ⟨e, he, hea⟩
  · intro hsub a ha
    have ha_end : a ∈ q.endSnap.writes.map RAMWriteEntry.addr :=
      List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr ha))
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha_end
    cases hf : (q.endSnap.writes.map fun x => (x.addr, true)).find? (fun p => p.1 == e.addr) with
    | none =>
      have := List.find?_eq_none.mp hf (e.addr, true) (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp at this
    | some p =>
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      simp

private theorem ramBlockStaticGuard_iff {r : ℕ} {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) :
    ramBlockStaticGuard A_pow B_pow K_w q = true ↔
      let N := (encRAMBlockQuery r q).length
      q.steps ^ A_pow ≤ (N + 1) ^ B_pow ∧
      q.w ≤ K_w * (N.size + 1) ∧
      Fits q.w q.inputTotalLen ∧
      q.inputPrefix.length ≤ q.inputTotalLen ∧
      (∀ v ∈ q.inputPrefix, Fits q.w v) ∧
      q.startSnap.WellFormed q.w ∧
      q.endSnap.WellFormed q.w ∧
      q.startSnap.addrSet ⊆ q.endSnap.addrSet := by
  set N := (encRAMBlockQuery r q).length
  have hlen_pref : q.inputPrefix.length ≤ N :=
    (length_le_length_encList encNat _).trans (encRAMBlockQuery_inputPrefix_length_le r q)
  have hlen_sregs : (List.ofFn q.startSnap.regs).length ≤ N :=
    (length_le_length_encList encNat _).trans
      ((encRAMSparseSnapshot_regs_length_le r q.startSnap).trans
        (encRAMBlockQuery_startSnap_length_le r q))
  have hlen_eregs : (List.ofFn q.endSnap.regs).length ≤ N :=
    (length_le_length_encList encNat _).trans
      ((encRAMSparseSnapshot_regs_length_le r q.endSnap).trans
        (encRAMBlockQuery_endSnap_length_le r q))
  have hlen_swr : q.startSnap.writes.length ≤ N :=
    (length_le_length_encList encRAMWriteEntry _).trans
      ((encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
        (encRAMBlockQuery_startSnap_length_le r q))
  have hlen_ewr : q.endSnap.writes.length ≤ N :=
    (length_le_length_encList encRAMWriteEntry _).trans
      ((encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
        (encRAMBlockQuery_endSnap_length_le r q))
  have hpref_iff : prefilterFrames q.w N (encList encNat q.inputPrefix) = true ↔
      ∀ v ∈ q.inputPrefix, Fits q.w v := by
    rw [prefilterFrames_encList_iff encNat q.inputPrefix hlen_pref]
    refine forall₂_congr fun v _ => ?_
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    rfl
  have hregs_iff : ∀ (regs : Fin r → ℕ), (List.ofFn regs).length ≤ N →
      (prefilterFrames q.w N (encFinFn r encNat regs) = true ↔
        ∀ i : Fin r, Fits q.w (regs i)) := fun regs hlen => by
    change prefilterFrames q.w N (encList encNat (List.ofFn regs)) = true ↔ _
    rw [prefilterFrames_encList_iff encNat _ hlen]
    constructor
    · intro h i
      have := h (regs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le] at this
      exact this
    · intro h v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact h i
  have hsregs_iff := hregs_iff q.startSnap.regs hlen_sregs
  have heregs_iff := hregs_iff q.endSnap.regs hlen_eregs
  unfold ramBlockStaticGuard
  dsimp only
  constructor
  · intro h
    obtain ⟨h1, h⟩ := ite_false_eq_true h
    obtain ⟨h2, h3⟩ := ite_false_eq_true h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, _⟩, _⟩ := h1
    have hsw : q.startSnap.WellFormed q.w :=
      ⟨hsregs_iff.mp hs6, (checkWritesWF_iff q.w _).mp h2.1⟩
    have hew : q.endSnap.WellFormed q.w :=
      ⟨heregs_iff.mp hs7, (checkWritesWF_iff q.w _).mp h2.2⟩
    exact ⟨hs1, hs2, Nat.size_le.mp hs3, hs4, hpref_iff.mp hs5, hsw, hew,
      (ramBlock_addrSet_subset_iff q hsw hew).mp h3⟩
  · rintro ⟨hs1, hs2, hs3, hs4, hs5, hsw, hew, hsub⟩
    have hp1 : decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow) = true := decide_eq_true hs1
    have hp2 : decide (q.w ≤ K_w * (N.size + 1)) = true := decide_eq_true hs2
    have hp3 : decide (q.inputTotalLen.size ≤ q.w) = true := decide_eq_true (Nat.size_le.mpr hs3)
    have hp4 : decide (q.inputPrefix.length ≤ q.inputTotalLen) = true := decide_eq_true hs4
    have hp5 := hpref_iff.mpr hs5
    have hp6 := hsregs_iff.mpr hsw.1
    have hp7 := heregs_iff.mpr hew.1
    have hp8 : prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes) =
        true := (prefilterFrames_encList_iff encRAMWriteEntry _ hlen_swr).mpr fun e he =>
      length_encRAMWriteEntry_le q.w e (hsw.2.2 e he).1 (hsw.2.2 e he).2
    have hp9 : prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes) =
        true := (prefilterFrames_encList_iff encRAMWriteEntry _ hlen_ewr).mpr fun e he =>
      length_encRAMWriteEntry_le q.w e (hew.2.2 e he).1 (hew.2.2 e he).2
    have hwf1 : checkWritesWF q.w q.startSnap.writes = true :=
      (checkWritesWF_iff q.w _).mpr hsw.2
    have hwf2 : checkWritesWF q.w q.endSnap.writes = true :=
      (checkWritesWF_iff q.w _).mpr hew.2
    dsimp only [N] at hp1 hp2 hp5 hp6 hp7 hp8 hp9
    simp only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, Bool.and_self, ↓reduceIte, hwf1, hwf2]
    exact (ramBlock_addrSet_subset_iff q hsw hew).mpr hsub

private def ramBlockDecider {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : Bool :=
  if ramBlockStaticGuard A_pow B_pow K_w q then
    let initMem := ramBlockInitTable q
    if q.steps == 0 then
      (q.startSnap.pc == q.endSnap.pc) &&
      (List.ofFn q.startSnap.regs == List.ofFn q.endSnap.regs) &&
      (initMem == q.endSnap.writes)
    else if decide (q.startSnap.pc < p.length) then
      let st₀ : BlockSimState :=
        ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
          List.ofFn q.startSnap.regs, initMem⟩
      let fin := (blockSimStep (progToFlat p))^[q.steps] st₀
      fin.ok && (fin.pc == q.endSnap.pc) &&
      (fin.regs == List.ofFn q.endSnap.regs) &&
      (fin.memTable == q.endSnap.writes)
    else false
  else false

private theorem blockSimInv_match_iff {r : ℕ} {q : RAMBlockQuery r}
    (hew : q.endSnap.WellFormed q.w) {st : BlockSimState} {s : State r}
    (hinv : BlockSimInv q st s) :
    ((st.pc == q.endSnap.pc) && (st.regs == List.ofFn q.endSnap.regs) &&
      (st.memTable == q.endSnap.writes)) = true ↔
      s = q.endSnap.toStatePref q.inputTotalLen q.inputPrefix := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hpc, hregs⟩, hmem⟩
    ext
    · rw [← hinv.2.2.2.2.1, hpc]
      rfl
    · rename_i i
      have h1 : (List.ofFn s.data.regs)[i.val]? = (List.ofFn q.endSnap.regs)[i.val]? := by
        rw [← hinv.2.2.2.2.2.1, hregs]
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)] at h1
      dsimp only [RAMSparseSnapshot.toStatePref]
      simpa using h1
    · rename_i addr
      dsimp only [RAMSparseSnapshot.toStatePref]
      rw [applyWrites_eq_of_strictlySorted _ _ hew.2.1 addr]
      cases hf : q.endSnap.writes.find? (fun e => decide (e.addr = addr)) with
      | some e =>
        have hmem_e : e ∈ st.memTable := hmem ▸ List.mem_of_find?_eq_some hf
        have hea : e.addr = addr := by
          have := List.find?_some hf
          simpa using this
        rw [← hea, ← hinv.2.2.2.2.2.2.2.1 e hmem_e]
      | none =>
        have hnot : addr ∉ q.endSnap.addrSet := by
          simp only [RAMSparseSnapshot.addrSet, List.mem_toFinset, List.mem_map, not_exists,
            not_and]
          intro e he hea
          have := List.find?_eq_none.mp hf e he
          simp [hea] at this
        exact hinv.2.2.2.2.2.2.2.2.2 addr hnot
  · rintro rfl
    refine ⟨⟨hinv.2.2.2.2.1, hinv.2.2.2.2.2.1⟩, ?_⟩
    apply List.ext_getElem (by
      have := congrArg List.length hinv.2.2.2.2.2.2.1
      simpa using this)
    intro j hj1 hj2
    have ha_eq : st.memTable[j].addr = q.endSnap.writes[j].addr := by
      have := congrArg (fun l => l[j]?) hinv.2.2.2.2.2.2.1
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2] at this
      simpa using this
    have hv_eq : st.memTable[j].val = q.endSnap.writes[j].val := by
      rw [hinv.2.2.2.2.2.2.2.1 _ (List.getElem_mem hj1), ha_eq]
      dsimp only [RAMSparseSnapshot.toStatePref]
      rw [applyWrites_eq_of_strictlySorted _ _ hew.2.1 q.endSnap.writes[j].addr]
      have hmem_j : q.endSnap.writes[j] ∈ q.endSnap.writes := List.getElem_mem hj2
      cases hf : q.endSnap.writes.find? (fun e => decide (e.addr = q.endSnap.writes[j].addr)) with
      | none =>
        have := List.find?_eq_none.mp hf _ hmem_j
        simp at this
      | some e =>
        have hea : e.addr = q.endSnap.writes[j].addr := by
          have := List.find?_some hf
          simpa using this
        have hnd := nodup_map_addr_of_strictlySorted _ hew.2.1
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
        have hkj : k = j := by
          have hidx : (⟨k, by simp [hk]⟩ :
              Fin (q.endSnap.writes.map RAMWriteEntry.addr).length) = ⟨j, by simp [hj2]⟩ :=
            List.nodup_iff_injective_getElem.mp hnd (by simpa using hea)
          exact congrArg Fin.val hidx
        subst hkj
        rfl
    cases hm1 : st.memTable[j]
    cases hm2 : q.endSnap.writes[j]
    rw [hm1, hm2] at ha_eq hv_eq
    dsimp only at ha_eq hv_eq
    subst ha_eq hv_eq
    rfl

private theorem ramBlockInitState_inv {r : ℕ} (q : RAMBlockQuery r)
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hprefFit : ∀ v ∈ q.inputPrefix, Fits q.w v)
    (hsw : q.startSnap.WellFormed q.w) (hew : q.endSnap.WellFormed q.w)
    (hsub : q.startSnap.addrSet ⊆ q.endSnap.addrSet) :
    BlockSimInv q ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
      List.ofFn q.startSnap.regs, ramBlockInitTable q⟩
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix) := by
  obtain ⟨haddrs, hvals⟩ := ramBlockInitTable_spec q hfitLen hprefLen hsw hew
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, haddrs, hvals, ⟨hsw.1, fun addr => ?_⟩, fun addr ha => ?_⟩
  · dsimp only [RAMSparseSnapshot.toStatePref]
    rw [applyWrites_eq_of_strictlySorted _ _ hsw.2.1 addr]
    cases hf : q.startSnap.writes.find? (fun e => decide (e.addr = addr)) with
    | some e => exact (hsw.2.2 e (List.mem_of_find?_eq_some hf)).2
    | none =>
      cases addr with
      | zero => exact hfitLen
      | succ j =>
        dsimp only [RAMSparseSnapshot.initMemOfPrefix]
        rw [List.getD_eq_getElem?_getD]
        cases hg : q.inputPrefix[j]? with
        | none => exact Nat.two_pow_pos q.w
        | some v => exact hprefFit v (List.mem_of_getElem? hg)
  · dsimp only [RAMSparseSnapshot.toStatePref]
    rw [applyWrites_eq_of_strictlySorted _ _ hsw.2.1 addr]
    have hnone : q.startSnap.writes.find? (fun e => decide (e.addr = addr)) = none := by
      rw [List.find?_eq_none]
      intro e he
      simp only [decide_eq_true_eq]
      intro hea
      exact ha (hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, hea⟩)))
    rw [hnone]

private theorem ramBlockDecider_iff {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) :
    ramBlockDecider p A_pow B_pow K_w q = true ↔ q ∈ RAMBlockLang p A_pow B_pow K_w := by
  unfold ramBlockDecider RAMBlockLang
  simp only [Set.mem_ofPred_eq]
  by_cases hg : ramBlockStaticGuard A_pow B_pow K_w q = true
  · rw [ite_eq_left hg]
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hsw, hew, hsub⟩ := (ramBlockStaticGuard_iff q).mp hg
    have hinv₀ := ramBlockInitState_inv q hs3 hs4 hs5 hsw hew hsub
    cases hst : q.steps with
    | zero =>
      rw [hst] at hs1
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [blockSimInv_match_iff hew hinv₀]
      constructor
      · intro heq
        exact ⟨hs1, hs2, hs3, hs4, hs5, hsw, hew, hsub, heq ▸ .refl _⟩
      · rintro ⟨_, _, _, _, _, _, _, _, hr⟩
        exact Runs.det (.refl _) hr.runs
    | succ m =>
      rw [hst] at hs1
      have hne : (m + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero m)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hpc_lt : q.startSnap.pc < p.length
      · rw [decide_eq_true hpc_lt, ite_eq_left rfl]
        constructor
        · intro hfin
          simp only [Bool.and_eq_true] at hfin
          have hiter := blockSimStep_iter_iff (p := p) hew.2.1 _ _ hinv₀ (m + 1)
          obtain ⟨s_fin, hrun, hinv_fin⟩ := hiter.1 hfin.1.1.1
          have heq := (blockSimInv_match_iff hew hinv_fin).mp (by
            simp only [Bool.and_eq_true]
            exact ⟨⟨hfin.1.1.2, hfin.1.2⟩, hfin.2⟩)
          exact ⟨hs1, hs2, hs3, hs4, hs5, hsw, hew, hsub, heq ▸ hrun⟩
        · rintro ⟨_, _, _, _, _, _, _, _, hrun⟩
          have hinv_fin := (blockSimStep_iter_iff (p := p) hew.2.1 _ _ hinv₀ (m + 1)).2 _ hrun
          have hm_ok := (blockSimInv_match_iff hew hinv_fin).mpr rfl
          simp only [Bool.and_eq_true] at hm_ok ⊢
          exact ⟨⟨⟨hinv_fin.1, hm_ok.1.1⟩, hm_ok.1.2⟩, hm_ok.2⟩
      · rw [decide_eq_false hpc_lt, ite_eq_right (by decide)]
        constructor
        · intro h
          cases h
        · rintro ⟨_, _, _, _, _, _, _, _, hrun⟩
          obtain ⟨mid, h1, _⟩ := RunsInWriteSet.split (m₁ := 1) (m₂ := m)
            (by simpa [Nat.add_comm] using hrun)
          cases h1 with
          | tail h0 hnext _ =>
            cases h0
            unfold Next WordRAM.step at hnext
            have hnone : p[q.startSnap.pc]? = none := List.getElem?_eq_none (by omega)
            simp [RAMSparseSnapshot.toStatePref, hnone] at hnext
  · rw [ite_eq_right hg]
    constructor
    · intro h
      cases h
    · intro hmem
      exact absurd ((ramBlockStaticGuard_iff q).mpr ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
        hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.1⟩) hg

private theorem list_eq_iff_zipWith_beq (u v : List Bool) :
    u = v ↔ u.length = v.length ∧
      (List.zipWith (fun a b : ℕ => a == b) (u.map Bool.toNat) (v.map Bool.toNat)).all id =
        true := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a t ih =>
    cases v with
    | nil => simp
    | cons b s =>
      simp only [List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.map_cons,
        List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true, beq_iff_eq]
      have hab : a = b ↔ a.toNat = b.toNat := by cases a <;> cases b <;> decide
      rw [hab, ih s]
      tauto

private theorem log2_two_mul_add_one_le_size_succ (N : ℕ) : Nat.log2 (2 * N + 1) ≤ N.size + 1 := by
  have h1 : Nat.log2 (2 * N + 1) ≤ (2 * N + 1).size := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self _)).le
  exact h1.trans (Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self N; omega))

/-- Quasi-linear equality test for any encoded type via bit-stream zip (`O((N + 1) * polylog N)`).
-/
private theorem computableInO_fastEq {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ∃ d : ℕ, TMCompO (fun p : α × α => decide (p.1 = p.2)) (encProd encA encA) encBool
      (fun p => ((encProd encA encA p).length + 1) * ((encProd encA encA p).length.size + 1) ^ d)
      (fun p =>
        ((encProd encA encA p).length + 1) * ((encProd encA encA p).length.size + 1) ^ d) := by
  let encIn := encProd encA encA
  have h1b := ((MultiTapeTM.ComputableInO.of_eq (encIn := encA) (encMid := encBits)
    fun _ => rfl).comp_linear (MultiTapeTM.ComputableInO.fst encA encA)).of_enc_eq
      (g := fun p : α × α => encA p.1) fun _ => rfl
  have h2b := ((MultiTapeTM.ComputableInO.of_eq (encIn := encA) (encMid := encBits)
    fun _ => rfl).comp_linear (MultiTapeTM.ComputableInO.snd encA encA)).of_enc_eq
      (g := fun p : α × α => encA p.2) fun _ => rfl
  have hbeq_poly : MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
      (encProd encNat encNat) encBool := by polytime
  obtain ⟨d_eq, _, heq_deg⟩ := hbeq_poly.exists_degree
  have hlenEq := heq_deg.inO.comp ((MultiTapeTM.ComputableInO.lengthNat.comp_linear h1b).prod
    (MultiTapeTM.ComputableInO.lengthNat.comp_linear h2b))
  obtain ⟨d_z, hz0⟩ := computableInO_listZipWith (encA := encNat) (encB := encNat) (encC := encBool)
    (fun p : ℕ × ℕ => p.1 == p.2) hbeq_poly
  have hall := computableInO_listAllTrue.comp
    ((hz0.of_enc_eq (g := fun p : List ℕ × List ℕ => List.zipWith (fun a b : ℕ => a == b) p.1 p.2)
      fun _ => rfl).comp ((computableInO_bitsToNats.comp_linear h1b).prod
        (computableInO_bitsToNats.comp_linear h2b)))
  have hAnd := (ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 && p.2).inO_one
  let D := max d_eq d_z + 2
  refine ⟨D, weaken_same ((hAnd.comp (hlenEq.prod hall)).of_enc_eq fun p => congrArg encBool (by
    dsimp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, ← encA.injective.eq_iff]
    exact list_eq_iff_zipWith_beq (encA p.1) (encA p.2))) (64 * 8 ^ D + 64) fun p => ?_⟩
  dsimp only [Function.comp_apply, encIn]
  set N := (encProd encA encA p).length
  set S := N.size + 1
  set b1 := (encA p.1).map Bool.toNat
  set b2 := (encA p.2).map Bool.toNat
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hSD1 : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS1
  have hp12 : (encA p.1).length ≤ N ∧ (encA p.2).length ≤ N := by
    have := length_encProd encA encA p; omega
  have hpow_eq : ((encProd encNat encNat ((encA p.1).length, (encA p.2).length)).length + 1) ^
      d_eq ≤ 8 ^ D * S ^ D :=
    pow_scale_le_of_pos (by decide) hS1 (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) (by
      rw [length_encProd, encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      have := Nat.size_le_size hp12.1
      have := Nat.size_le_size hp12.2
      dsimp only [S]
      omega)
  have hbit : ∀ u : List Bool, listMax (fun v => (encNat v).length) (u.map Bool.toNat) ≤ 1 ∧
      (encList encNat (u.map Bool.toNat)).length ≤ 3 * u.length := fun u => by
    have hm : listMax (fun v => (encNat v).length) (u.map Bool.toNat) ≤ 1 :=
      listMax_le fun v hv => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; cases b <;> decide
    have hl := length_encList_le encNat (u.map Bool.toNat) (b := 1) fun v hv =>
      (le_listMax (f := fun v => (encNat v).length) hv).trans hm
    rw [List.length_map] at hl
    exact ⟨hm, by omega⟩
  have hz_term : (b1.length + b2.length + 1) * (Nat.log2 (b1.length + b2.length + 1) +
      listMax (fun v => (encNat v).length) b1 + listMax (fun v => (encNat v).length) b2 + 1) ^ d_z ≤
      2 * (8 ^ D * ((N + 1) * S ^ D)) := by
    have hlog : Nat.log2 (b1.length + b2.length + 1) ≤ S := by
      have h1 : Nat.log2 (b1.length + b2.length + 1) ≤ Nat.log2 (2 * N + 1) := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact Nat.log_mono_right (by simp only [b1, b2, List.length_map]; omega)
      exact h1.trans (log2_two_mul_add_one_le_size_succ N)
    have hpow_z : (Nat.log2 (b1.length + b2.length + 1) +
        listMax (fun v => (encNat v).length) b1 +
        listMax (fun v => (encNat v).length) b2 + 1) ^ d_z ≤ 8 ^ D * S ^ D :=
      pow_scale_le_of_pos (by decide) hS1 (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) (by
        have := (hbit (encA p.1)).1
        have := (hbit (encA p.2)).1
        dsimp only [b1, b2] at hlog ⊢
        omega)
    have hlen : b1.length + b2.length + 1 ≤ 2 * (N + 1) := by
      simp only [b1, b2, List.length_map]
      omega
    exact (Nat.mul_le_mul hlen hpow_z).trans_eq (by ring)
  have hpair_n : (encProd (encList encNat) (encList encNat) (b1, b2)).length ≤ 10 * N + 2 := by
    rw [length_encProd]
    dsimp only [b1, b2]
    linarith [(hbit (encA p.1)).2, (hbit (encA p.2)).2]
  have hzip_len :
      (encList encBool (List.zipWith (fun a b => a == b) b1 b2)).length ≤ 5 * N := by
    have hl := length_encList_le encBool (List.zipWith (fun a b => a == b) b1 b2) (b := 2)
      fun b _ => encBool_length_le_two b
    have hzl : (List.zipWith (fun a b => a == b) b1 b2).length ≤ N := by
      simp only [List.length_zipWith, b1, b2, List.length_map]; omega
    exact hl.trans ((Nat.mul_le_mul_right 5 hzl).trans_eq (Nat.mul_comm _ _))
  have hpair_b : (encProd encBool encBool ((encA p.1).length == (encA p.2).length,
      (List.zipWith (fun a b : ℕ => a == b) b1 b2).all id)).length ≤ 7 := by
    rw [length_encProd]
    linarith [encBool_length_le_two ((encA p.1).length == (encA p.2).length),
      encBool_length_le_two ((List.zipWith (fun a b : ℕ => a == b) b1 b2).all id)]
  have hN_NS : N ≤ (N + 1) * S ^ D := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hSD1)
  have h8_eq : 8 ^ D * S ^ D ≤ 8 ^ D * ((N + 1) * S ^ D) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
  have hmul : (64 * 8 ^ D + 64) * ((N + 1) * S ^ D + 1) =
      64 * (8 ^ D * ((N + 1) * S ^ D)) + 64 * 8 ^ D + 64 * ((N + 1) * S ^ D) + 64 := by ring
  omega

private def ramBlockG1 {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  let N := (encRAMBlockQuery r q).length
  decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow) &&
  decide (q.w ≤ K_w * (N.size + 1)) &&
  decide (q.inputTotalLen.size ≤ q.w) &&
  decide (q.inputPrefix.length ≤ q.inputTotalLen) &&
  prefilterFrames q.w N (encList encNat q.inputPrefix) &&
  prefilterFrames q.w N (encFinFn r encNat q.startSnap.regs) &&
  prefilterFrames q.w N (encFinFn r encNat q.endSnap.regs) &&
  prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes) &&
  prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes)

private def ramBlockG2 {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  if ramBlockG1 A_pow B_pow K_w q then
    checkWritesWF q.w q.startSnap.writes && checkWritesWF q.w q.endSnap.writes
  else false

private theorem size_le_of_pow_le_pow {a b A B : ℕ} (hA : 0 < A) (h : a ^ A ≤ (b + 1) ^ B) :
    a.size ≤ B * (b + 1).size + 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp
  · have h1 : 2 ^ (a.size - 1) ≤ a :=
      Nat.lt_size.mp (by have := Nat.size_pos.mpr hpos; omega)
    have h2 : 2 ^ ((a.size - 1) * A) ≤ a ^ A := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h1 A
    have h3 : (b + 1) ^ B < 2 ^ (B * (b + 1).size + 1) := by
      have hpow : (b + 1) ^ B ≤ 2 ^ (B * (b + 1).size) := by
        rw [Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_size_self (b + 1)).le B
      exact hpow.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hexp : (a.size - 1) * A < B * (b + 1).size + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp ((h2.trans h).trans_lt h3)
    have hle : a.size - 1 ≤ (a.size - 1) * A := Nat.le_mul_of_pos_right _ hA
    omega

private theorem size_le_mul_of_le_mul {x K S : ℕ} (hS : 1 ≤ S) (h : x ≤ K * S) :
    x.size ≤ (K + 2) * S := by
  have h1 := (Nat.size_le_size h).trans (Nat.size_mul_le K S)
  have h2 := Nat.size_le_self K
  have h3 := Nat.size_le_self S
  have h4 : K ≤ K * S := Nat.le_mul_of_pos_right K hS
  nlinarith

private abbrev QN {r : ℕ} (q : RAMBlockQuery r) : ℕ := (encRAMBlockQuery r q).length
private abbrev QS {r : ℕ} (q : RAMBlockQuery r) : ℕ := (QN q).size + 1
private abbrev QT {r : ℕ} (D : ℕ) (q : RAMBlockQuery r) : ℕ := (QN q + 1) * (QS q) ^ D

private abbrev QLin {r : ℕ} {β : Type} (f : RAMBlockQuery r → β) (encB : β ↪ List Bool) : Prop :=
  TMCompO f (encRAMBlockQuery r) encB QN QN

private abbrev QComp {r : ℕ} {β : Type} (f : RAMBlockQuery r → β) (encB : β ↪ List Bool)
    (D : ℕ) : Prop :=
  TMCompO f (encRAMBlockQuery r) encB (QT D) (QT D)

private theorem qcomp_lift {r d D : ℕ} {β : Type} {encB : β ↪ List Bool}
    {f : RAMBlockQuery r → β} (hd : d ≤ D) (hf : QComp f encB d) : QComp f encB D :=
  weaken_same (T' := QT D) hf 1 fun q => by
    dsimp only [QT, QS]
    have := Nat.mul_le_mul_left (QN q + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ (QN q).size + 1) hd)
    omega

private theorem qcomp_of_lin {r D : ℕ} {β : Type} {encB : β ↪ List Bool}
    {f : RAMBlockQuery r → β} (hf : QLin f encB) : QComp f encB D :=
  weaken_same (T' := QT D) hf 1 fun q => by
    have h1 : QN q ≤ QT D q :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ (Nat.succ_pos _)))
    dsimp only [QT] at h1 ⊢
    omega

private theorem qcomp_const {r : ℕ} {β : Type} {encB : β ↪ List Bool} (c : β) (D : ℕ) :
    QComp (fun _ : RAMBlockQuery r => c) encB D :=
  weaken_same (T' := QT D) (MultiTapeTM.ComputableInO.const c) 1 fun q => by
    have h1 : QN q ≤ QT D q :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ (Nat.succ_pos _)))
    dsimp only [QT, QN] at h1 ⊢
    omega

private theorem qcomp_prod {r D : ℕ} {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : RAMBlockQuery r → β} {g : RAMBlockQuery r → γ}
    (hf : QComp f encB D) (hg : QComp g encC D) :
    QComp (fun q => (f q, g q)) (encProd encB encC) D :=
  weaken_same (T' := QT D) (hf.prod hg) 2 fun _ => by omega

private theorem qcomp_and {r D : ℕ} {f g : RAMBlockQuery r → Bool}
    (hf : QComp f encBool D) (hg : QComp g encBool D) :
    QComp (fun q => f q && g q) encBool D :=
  weaken_same (T' := QT D) (hf.and' hg) 4 fun _ => by omega

private theorem qcomp_and_max {r d1 d2 : ℕ} {f g : RAMBlockQuery r → Bool}
    (hf : QComp f encBool d1) (hg : QComp g encBool d2) :
    QComp (fun q => f q && g q) encBool (max d1 d2) :=
  qcomp_and (qcomp_lift (le_max_left _ _) hf) (qcomp_lift (le_max_right _ _) hg)

private theorem qcomp_ite {r D : ℕ} {β : Type} {encB : β ↪ List Bool}
    {c : RAMBlockQuery r → Bool} {f g : RAMBlockQuery r → β}
    (hc : QComp c encBool D) (hf : QComp f encB D) (hg : QComp g encB D) :
    QComp (fun q => if c q then f q else g q) encB D :=
  weaken_same (T' := QT D) (hc.ite hf hg) 4 fun q => by split_ifs <;> omega

private theorem qlin_toBits {r : ℕ} {β : Type} {encB : β ↪ List Bool}
    {f : RAMBlockQuery r → β} (hf : QLin f encB) : QLin (fun q => encB (f q)) encBits :=
  ((MultiTapeTM.ComputableInO.of_eq (encIn := encB) (encMid := encBits)
    fun _ => rfl).comp_linear hf).of_enc_eq fun _ => rfl

private theorem qlin_natSize {r : ℕ} {f : RAMBlockQuery r → ℕ} (hf : QLin f encNat) :
    QLin (fun q => (f q).size) encNat :=
  (MultiTapeTM.ComputableInO.lengthNat.comp_linear (qlin_toBits hf)).of_enc_eq fun q =>
    congrArg encNat (Nat.size_eq_bits_len (f q)).symm

private theorem qlin_N (r : ℕ) : QLin (fun q : RAMBlockQuery r => QN q) encNat :=
  (MultiTapeTM.ComputableInO.lengthNat.comp_linear
    (MultiTapeTM.ComputableInO.of_eq (encIn := encRAMBlockQuery r) (encMid := encBits)
      fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem qlin_stepsIsZero (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => q.steps == 0) encBool :=
  (MultiTapeTM.ComputableInO.natIsZero.comp_linear (encRAMBlockQuery_steps_inO r)).of_enc_eq
    fun q => congrArg encBool (by dsimp only [Function.comp_apply]; rw [Bool.eq_iff_iff]; simp)

private theorem qlin_startWrites (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => q.startSnap.writes) (encList encRAMWriteEntry) :=
  ((encRAMSparseSnapshot_writes_inO r).comp_linear (encRAMBlockQuery_startSnap_inO r)).of_enc_eq
    fun _ => rfl

private theorem qlin_endWrites (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => q.endSnap.writes) (encList encRAMWriteEntry) :=
  ((encRAMSparseSnapshot_writes_inO r).comp_linear (encRAMBlockQuery_endSnap_inO r)).of_enc_eq
    fun _ => rfl

private theorem qlin_startPC (r : ℕ) : QLin (fun q : RAMBlockQuery r => q.startSnap.pc) encNat :=
  ((encRAMSparseSnapshot_pc_inO r).comp_linear (encRAMBlockQuery_startSnap_inO r)).of_enc_eq
    fun _ => rfl

private theorem qlin_endPC (r : ℕ) : QLin (fun q : RAMBlockQuery r => q.endSnap.pc) encNat :=
  ((encRAMSparseSnapshot_pc_inO r).comp_linear (encRAMBlockQuery_endSnap_inO r)).of_enc_eq
    fun _ => rfl

private theorem qlin_startRegs (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => List.ofFn q.startSnap.regs) (encList encNat) :=
  ((MultiTapeTM.ComputableInO.of_eq (encIn := encFinFn r encNat) (encMid := encList encNat)
    fun _ => rfl).comp_linear
      ((encRAMSparseSnapshot_regs_inO r).comp_linear (encRAMBlockQuery_startSnap_inO r))).of_enc_eq
    fun _ => rfl

private theorem qlin_endRegs (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => List.ofFn q.endSnap.regs) (encList encNat) :=
  ((MultiTapeTM.ComputableInO.of_eq (encIn := encFinFn r encNat) (encMid := encList encNat)
    fun _ => rfl).comp_linear
      ((encRAMSparseSnapshot_regs_inO r).comp_linear (encRAMBlockQuery_endSnap_inO r))).of_enc_eq
    fun _ => rfl

private theorem q_startWrites_enc_le {r : ℕ} (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry q.startSnap.writes).length ≤ QN q :=
  (encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
    (encRAMBlockQuery_startSnap_length_le r q)

private theorem q_endWrites_enc_le {r : ℕ} (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry q.endSnap.writes).length ≤ QN q :=
  (encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
    (encRAMBlockQuery_endSnap_length_le r q)

private theorem q_inputPrefix_len_le {r : ℕ} (q : RAMBlockQuery r) :
    q.inputPrefix.length ≤ QN q :=
  (length_le_length_encList encNat _).trans (encRAMBlockQuery_inputPrefix_length_le r q)

private theorem q_endWrites_len_le {r : ℕ} (q : RAMBlockQuery r) :
    q.endSnap.writes.length ≤ QN q :=
  (length_le_length_encList encRAMWriteEntry _).trans (q_endWrites_enc_le q)

private theorem q_startWrites_len_le {r : ℕ} (q : RAMBlockQuery r) :
    q.startSnap.writes.length ≤ QN q :=
  (length_le_length_encList encRAMWriteEntry _).trans (q_startWrites_enc_le q)

private theorem size_qn_succ_le_qs {r : ℕ} (q : RAMBlockQuery r) : (QN q + 1).size ≤ QS q := by
  refine Nat.size_le.mpr ?_
  dsimp only [QS]
  rw [pow_succ]
  have := Nat.lt_size_self (QN q)
  omega

private theorem qt_gather_bound {r D d D' C : ℕ} (q : RAMBlockQuery r)
    (hC1 : 1 ≤ C) (hDD : D ≤ D') (hd : d ≤ D' - 1) (hD' : 1 ≤ D')
    (w sz len m : ℕ) (hw : w + sz + 1 ≤ C * QS q) (hlen : len + 1 ≤ 3 * (QN q + 1))
    (hm : m ≤ C * QS q) :
    (QN q + QT D q + QT D q + QT D q + (w + sz + 1) * ((len + 1) * m ^ d + 1) ≤
      (32 * C ^ D' + 32) * (QT D' q + 1)) ∧
    (QN q + QT D q + QT D q + QT D q + (len + 1) * m ^ d ≤ (32 * C ^ D' + 32) * (QT D' q + 1)) := by
  dsimp only [QT]
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  have hN_le : QN q ≤ (QN q + 1) * (QS q) ^ D' :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1))
  have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 hDD)
  have hpow : m ^ d ≤ C ^ (D' - 1) * (QS q) ^ (D' - 1) := pow_scale_le_of_pos hC1 hS1 hd hm
  have hC_succ : C * C ^ (D' - 1) = C ^ D' := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hD']
  have hS_succ : QS q * (QS q) ^ (D' - 1) = (QS q) ^ D' := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hD']
  have hCD_le : C ^ (D' - 1) * (QS q) ^ (D' - 1) ≤ C ^ D' * (QS q) ^ D' :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hC1 (by omega)) (Nat.pow_le_pow_right hS1 (by omega))
  have h1pos : 1 ≤ C ^ (D' - 1) * ((QN q + 1) * (QS q) ^ (D' - 1)) :=
    Nat.mul_pos (Nat.one_le_pow _ _ hC1) (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ hS1))
  have hsp : (len + 1) * m ^ d ≤ 3 * (C ^ (D' - 1) * ((QN q + 1) * (QS q) ^ (D' - 1))) :=
    (Nat.mul_le_mul hlen hpow).trans_eq (by ring)
  have hsp' : (len + 1) * m ^ d ≤ 3 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) :=
    (Nat.mul_le_mul hlen (hpow.trans hCD_le)).trans_eq (by ring)
  have htm : (w + sz + 1) * ((len + 1) * m ^ d + 1) ≤
      4 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) :=
    calc _ ≤ (C * QS q) * (4 * (C ^ (D' - 1) * ((QN q + 1) * (QS q) ^ (D' - 1)))) :=
          Nat.mul_le_mul hw (by omega)
      _ = 4 * ((C * C ^ (D' - 1)) * ((QN q + 1) * (QS q * (QS q) ^ (D' - 1)))) := by ring
      _ = 4 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) := by rw [hC_succ, hS_succ]
  have hmul : (32 * C ^ D' + 32) * ((QN q + 1) * (QS q) ^ D' + 1) =
      32 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 32 * ((QN q + 1) * (QS q) ^ D') +
      32 * C ^ D' + 32 := by ring
  exact ⟨by omega, by omega⟩

private theorem qcomp_poly_of_log {r D K : ℕ} {β γ : Type} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {g : RAMBlockQuery r → β} {h : β → γ}
    (hg : QComp g encB D) (hbd : ∀ q, (encB (g q)).length ≤ K * QS q)
    (hh : TMPoly h encB encC) :
    ∃ D', D ≤ D' ∧ QComp (fun q => h (g q)) encC D' := by
  obtain ⟨d, _, hd⟩ := hh.exists_degree
  let D' := max (max D d) 1
  let C := K + 1
  refine ⟨D', le_trans (le_max_left _ _) (le_max_left _ _), weaken_same (T' := QT D')
    (hd.inO.comp hg) (4 * C ^ D' + 4 * K + 8) fun q => ?_⟩
  dsimp only [Function.comp_apply, QT]
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  have h1 : (encB (g q)).length + 1 ≤ C * QS q := by
    have := hbd q
    dsimp only [C]
    nlinarith
  have hpow : ((encB (g q)).length + 1) ^ d ≤ C ^ D' * (QS q) ^ D' :=
    pow_scale_le_of_pos (by dsimp only [C]; omega) hS1
      (le_trans (le_max_right D d) (le_max_left _ _)) h1
  have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hpow_T : C ^ D' * (QS q) ^ D' ≤ C ^ D' * ((QN q + 1) * (QS q) ^ D') :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hS_T : QS q ≤ (QN q + 1) * (QS q) ^ D' :=
    (Nat.le_self_pow (by omega : D' ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hKS_T : K * QS q ≤ K * ((QN q + 1) * (QS q) ^ D') := Nat.mul_le_mul_left K hS_T
  have hlen : (encB (g q)).length ≤ K * ((QN q + 1) * (QS q) ^ D') := (hbd q).trans hKS_T
  have hmul : (4 * C ^ D' + 4 * K + 8) * ((QN q + 1) * (QS q) ^ D' + 1) =
      4 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 4 * (K * ((QN q + 1) * (QS q) ^ D')) +
      8 * ((QN q + 1) * (QS q) ^ D') + 4 * C ^ D' + 4 * K + 8 := by ring
  omega

private theorem qcomp_size_screen {r K : ℕ} {f : RAMBlockQuery r → ℕ} {scr pred : ℕ × ℕ → Bool}
    (hf : QLin f encNat) (hflen : ∀ q, (encNat (f q)).length ≤ QN q)
    (hscr : TMPoly scr (encProd encNat encNat) encBool)
    (hpred : TMPoly pred (encProd encNat encNat) encBool)
    (himp : ∀ q, pred (f q, QN q) = true → scr ((f q).size, QN q) = true)
    (hbd : ∀ q, scr ((f q).size, QN q) = true → (f q).size ≤ K * QS q) :
    ∃ D, QComp (fun q => pred (f q, QN q)) encBool D := by
  obtain ⟨d1, _, hsc⟩ := qcomp_poly_of_log (D := 1) (K := 6)
    (qcomp_prod (qcomp_of_lin (qlin_natSize hf)) (qcomp_of_lin (qlin_N r)))
    (fun q => by
      rw [length_encProd]
      dsimp only
      rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      have h1 : (f q).size ≤ QN q := by
        rw [← Nat.size_eq_bits_len, ← encNat_apply]
        exact hflen q
      have := Nat.size_le_size h1
      dsimp only [QS]
      omega) hscr
  have hsafe : QComp (fun q => if scr ((f q).size, QN q) then f q else 0) encNat d1 :=
    qcomp_ite hsc (qcomp_of_lin hf) (qcomp_const 0 d1)
  obtain ⟨D, hle, hpr⟩ := qcomp_poly_of_log (K := 2 * K + 8)
    (qcomp_prod hsafe (qcomp_of_lin (qlin_N r)))
    (fun q => by
      rw [length_encProd]
      dsimp only
      have hN : (encNat (QN q)).length ≤ QS q := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        dsimp only [QS]
        omega
      have hS1 : 1 ≤ QS q := Nat.succ_pos _
      split_ifs with hs
      · rw [encNat_apply, Nat.size_eq_bits_len]
        have := hbd q hs
        nlinarith
      · have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
        rw [h0]
        nlinarith) hpred
  exact ⟨D, (qcomp_and (qcomp_lift hle hsc) hpr).of_enc_eq fun q => congrArg encBool (by
    by_cases hp : pred (f q, QN q) = true
    · simp [hp, himp q hp]
    · simp only [Bool.not_eq_true] at hp
      by_cases hs : scr ((f q).size, QN q) = true <;> simp [hp, hs])⟩

private theorem qcomp_prefilter {r D K : ℕ} {b : RAMBlockQuery r → ℕ}
    {raw : RAMBlockQuery r → List Bool}
    (hb : QComp b encNat D) (hb_le : ∀ q, b q ≤ K * QS q)
    (hraw : QLin raw encBits) (hraw_le : ∀ q, (raw q).length ≤ QN q) :
    ∃ D', D ≤ D' ∧ QComp (fun q => prefilterFrames (b q) (QN q) (raw q)) encBool D' := by
  obtain ⟨d_pf, hpf⟩ := computableInO_prefilterFrames
  let D' := max (max D d_pf) 1
  let C := K + 6
  refine ⟨D', le_trans (le_max_left _ _) (le_max_left _ _), weaken_same (T' := QT D')
    (hpf.comp (qcomp_prod (qcomp_prod hb (qcomp_of_lin (qlin_N r))) (qcomp_of_lin hraw)))
    (4 * C ^ D' + 16 * K + 64) fun q => ?_⟩
  dsimp only [Function.comp_apply, QT]
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  have hb_sz : (b q).size ≤ (K + 2) * QS q := size_le_mul_of_le_mul hS1 (hb_le q)
  have hpow : ((b q).size + (QN q).size + 1) ^ d_pf ≤ C ^ D' * (QS q) ^ D' :=
    pow_scale_le_of_pos (by dsimp only [C]; omega) hS1
      (le_trans (le_max_right D d_pf) (le_max_left _ _)) (by dsimp only [C, QS]; nlinarith)
  have hterm : ((raw q).length + 1) * ((b q).size + (QN q).size + 1) ^ d_pf ≤
      C ^ D' * ((QN q + 1) * (QS q) ^ D') :=
    (Nat.mul_le_mul (Nat.add_le_add_right (hraw_le q) 1) hpow).trans_eq (by ring)
  have hpair : (encProd (encProd encNat encNat) encBits ((b q, QN q), raw q)).length ≤
      4 * ((K + 2) * QS q) + 2 * QS q + QN q + 4 := by
    rw [length_encProd, length_encProd]
    dsimp only
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, encBits_apply]
    have := hraw_le q
    dsimp only [QS] at hb_sz ⊢
    omega
  have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hS_T : QS q ≤ (QN q + 1) * (QS q) ^ D' :=
    (Nat.le_self_pow (by omega : D' ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hN_T : QN q ≤ (QN q + 1) * (QS q) ^ D' :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1))
  have hKS_T : (K + 2) * QS q ≤ (K + 2) * ((QN q + 1) * (QS q) ^ D') :=
    Nat.mul_le_mul_left _ hS_T
  have hK2 : (K + 2) * ((QN q + 1) * (QS q) ^ D') =
      K * ((QN q + 1) * (QS q) ^ D') + 2 * ((QN q + 1) * (QS q) ^ D') := by ring
  have hmul : (4 * C ^ D' + 16 * K + 64) * ((QN q + 1) * (QS q) ^ D' + 1) =
      4 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 16 * (K * ((QN q + 1) * (QS q) ^ D')) +
      64 * ((QN q + 1) * (QS q) ^ D') + 4 * C ^ D' + 16 * K + 64 := by ring
  omega

private theorem qcomp_checkWritesWF {r D K_w : ℕ} {g : RAMBlockQuery r → Bool}
    {ws : RAMBlockQuery r → List RAMWriteEntry}
    (hg : QComp g encBool D) (hws : QLin ws (encList encRAMWriteEntry))
    (hws_le : ∀ q, (encList encRAMWriteEntry (ws q)).length ≤ QN q)
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (hg_max : ∀ q, g q = true →
      listMax (fun e => (encRAMWriteEntry e).length) (ws q) ≤ 3 * q.w + 1) :
    ∃ D', D ≤ D' ∧ QComp (fun q => if g q then checkWritesWF q.w (ws q) else false) encBool D' := by
  obtain ⟨d_wf, hwf⟩ := computableInO_checkWritesWF
  have hw_g := qcomp_ite hg (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 D)
  have hws_g := qcomp_ite hg (qcomp_of_lin hws) (qcomp_const [] D)
  let D' := max (max D d_wf) 1
  let C := 4 * K_w + 16
  refine ⟨D', le_trans (le_max_left _ _) (le_max_left _ _), weaken_same (T' := QT D')
    ((hg.ite (hwf.comp (qcomp_prod hw_g hws_g)) (qcomp_const false D)).of_enc_eq fun q =>
      congrArg encBool (by dsimp only [Function.comp_apply]; split_ifs <;> rfl))
    (32 * C ^ D' + 32) fun q => ?_⟩
  dsimp only [Function.comp_apply, QT]
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hN_T : QN q ≤ (QN q + 1) * (QS q) ^ D' :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1))
  have hmul : (32 * C ^ D' + 32) * ((QN q + 1) * (QS q) ^ D' + 1) =
      32 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 32 * ((QN q + 1) * (QS q) ^ D') +
      32 * C ^ D' + 32 := by ring
  by_cases hgq : g q = true
  · simp only [hgq, ↓reduceIte]
    have hw_le := hg_w q hgq
    have hw_sz := size_le_mul_of_le_mul hS1 hw_le
    have hmax := hg_max q hgq
    have hlen : (ws q).length ≤ QN q :=
      (length_le_length_encList encRAMWriteEntry _).trans (hws_le q)
    have hpow : (q.w.size + listMax (fun e => (encRAMWriteEntry e).length) (ws q) + 1) ^ d_wf ≤
        C ^ D' * (QS q) ^ D' :=
      pow_scale_le_of_pos (by dsimp only [C]; omega) hS1
        (le_trans (le_max_right D d_wf) (le_max_left _ _)) (by dsimp only [C]; nlinarith)
    have hterm : ((ws q).length + 1) *
        (q.w.size + listMax (fun e => (encRAMWriteEntry e).length) (ws q) + 1) ^ d_wf ≤
        C ^ D' * ((QN q + 1) * (QS q) ^ D') :=
      (Nat.mul_le_mul (Nat.add_le_add_right hlen 1) hpow).trans_eq (by ring)
    have hpair : (encProd encNat (encList encRAMWriteEntry) (q.w, ws q)).length ≤ 3 * QN q + 1 := by
      rw [length_encProd]
      dsimp only
      have := encRAMBlockQuery_w_length_le r q
      have := hws_le q
      dsimp only [QN] at *
      omega
    omega
  · simp only [Bool.not_eq_true] at hgq
    simp only [hgq, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem qcomp_streamMap_writes {r D K_w : ℕ} {β : Type} {encB : β ↪ List Bool}
    {g : RAMBlockQuery r → Bool} {ws : RAMBlockQuery r → List RAMWriteEntry}
    (hg : QComp g encBool D) (hws : QLin ws (encList encRAMWriteEntry))
    (hws_le : ∀ q, (encList encRAMWriteEntry (ws q)).length ≤ QN q)
    {f : RAMWriteEntry → β} (hf : TMPoly f encRAMWriteEntry encB)
    (hg_bd : ∀ q, g q = true →
      listMax (fun e => (encRAMWriteEntry e).length) (ws q) ≤ 3 * (K_w * QS q) + 1) :
    ∃ D', D ≤ D' ∧ QComp (fun q => if g q then (ws q).map f else []) (encList encB) D' := by
  obtain ⟨d_m, hm⟩ := ComputableInO.streamMap hf
  have hws_g := qcomp_ite hg (qcomp_of_lin hws) (qcomp_const [] D)
  let D' := max (max D d_m) 1
  let C := 4 * K_w + 16
  refine ⟨D', le_trans (le_max_left _ _) (le_max_left _ _), weaken_same (T' := QT D')
    ((hm.comp hws_g).of_enc_eq fun q => congrArg (encList encB) (by
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl)) (16 * C ^ D' + 16) fun q => ?_⟩
  dsimp only [Function.comp_apply, QT]
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hN_T : QN q ≤ (QN q + 1) * (QS q) ^ D' :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1))
  have hmul : (16 * C ^ D' + 16) * ((QN q + 1) * (QS q) ^ D' + 1) =
      16 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 16 * ((QN q + 1) * (QS q) ^ D') +
      16 * C ^ D' + 16 := by ring
  by_cases hgq : g q = true
  · simp only [hgq, ↓reduceIte]
    have hlen : (ws q).length ≤ QN q :=
      (length_le_length_encList encRAMWriteEntry _).trans (hws_le q)
    have hmax := hg_bd q hgq
    have hpow : (listMax (fun e => (encRAMWriteEntry e).length) (ws q) + 1) ^ d_m ≤
        C ^ D' * (QS q) ^ D' :=
      pow_scale_le_of_pos (by dsimp only [C]; omega) hS1
        (le_trans (le_max_right D d_m) (le_max_left _ _)) (by dsimp only [C]; nlinarith)
    have hterm : ((ws q).length + 1) *
        (listMax (fun e => (encRAMWriteEntry e).length) (ws q) + 1) ^ d_m ≤
        C ^ D' * ((QN q + 1) * (QS q) ^ D') :=
      (Nat.mul_le_mul (Nat.add_le_add_right hlen 1) hpow).trans_eq (by ring)
    have := hws_le q
    omega
  · simp only [Bool.not_eq_true] at hgq
    simp only [hgq, Bool.false_eq_true, ↓reduceIte, List.length_nil, listMax, List.map_nil,
      List.foldr_nil, encList_nil, Nat.zero_add, one_pow, mul_one]
    omega

private theorem qcomp_gatherByKey {r D K_w : ℕ} {α : Type} {encα : α ↪ List Bool}
    (defaultVal : α) {g : RAMBlockQuery r → Bool}
    {dict : RAMBlockQuery r → List (ℕ × α)} {qs : RAMBlockQuery r → List ℕ}
    (hg : QComp g encBool D)
    (hdict : QComp (fun q => if g q then dict q else []) (encList (encProd encNat encα)) D)
    (hqs : QComp (fun q => if g q then qs q else []) (encList encNat) D)
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (hdict_len : ∀ q, g q = true → (dict q).length ≤ QN q)
    (hqs_len : ∀ q, g q = true → (qs q).length ≤ QN q)
    (hdict_bd : ∀ q, g q = true → ∀ p ∈ dict q,
      (encNat p.1).length ≤ (K_w + 2) * QS q ∧ (encα p.2).length ≤ (K_w + 2) * QS q)
    (hqs_bd : ∀ q, g q = true → ∀ a ∈ qs q, (encNat a).length ≤ (K_w + 2) * QS q) :
    ∃ D', D ≤ D' ∧
      QComp (fun q => if g q then gatherByKey q.w defaultVal (dict q) (qs q) else [])
        (encList encα) D' := by
  have hw_g := qcomp_ite hg (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 D)
  obtain ⟨d_gbk, hgbk⟩ := computableInO_gatherByKey (encα := encα) (encIn := encRAMBlockQuery r)
    defaultVal hw_g hdict hqs (M := fun q => (K_w + 2) * QS q)
    (fun q p hp => by
      by_cases hgq : g q = true
      · simp only [hgq, ↓reduceIte] at hp
        exact hdict_bd q hgq p hp
      · simp only [Bool.not_eq_true] at hgq
        simp only [hgq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp)
    (fun q a ha => by
      by_cases hgq : g q = true
      · simp only [hgq, ↓reduceIte] at ha
        exact hqs_bd q hgq a ha
      · simp only [Bool.not_eq_true] at hgq
        simp only [hgq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at ha)
  let D' := max D d_gbk + 2
  let C := 4 * K_w + 16
  have hbd := fun q : RAMBlockQuery r => show _ ∧ _ from by
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hw_eff : (if g q then q.w else 0) ≤ K_w * QS q := by
      split_ifs with hgq
      · exact hg_w q hgq
      · exact Nat.zero_le _
    have hdl : (if g q then dict q else []).length ≤ QN q := by
      split_ifs with hgq
      · exact hdict_len q hgq
      · simp
    have hql : (if g q then qs q else []).length ≤ QN q := by
      split_ifs with hgq
      · exact hqs_len q hgq
      · simp
    have hqsz : (if g q then qs q else []).length.size ≤ QS q :=
      (Nat.size_le_size hql).trans (Nat.le_succ _)
    have hwl : (encNat (if g q then q.w else 0)).length ≤ (K_w + 2) * QS q := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact size_le_mul_of_le_mul hS1 hw_eff
    exact qt_gather_bound q (C := C) (D := D) (d := d_gbk) (D' := D')
      (by dsimp only [C]; omega) (by dsimp only [D']; omega) (by dsimp only [D']; omega)
      (by dsimp only [D']; omega) (if g q then q.w else 0)
      (if g q then qs q else []).length.size
      ((if g q then dict q else []).length + (if g q then qs q else []).length)
      ((encNat (if g q then q.w else 0)).length + (if g q then qs q else []).length.size +
        (K_w + 2) * QS q + 1)
      (by dsimp only [C]; nlinarith) (by omega) (by dsimp only [C]; nlinarith)
  refine ⟨D', by dsimp only [D']; omega, (qcomp_ite (qcomp_lift (by dsimp only [D']; omega) hg)
    (hgbk.mono (32 * C ^ D' + 32) (fun q => (hbd q).1) (fun q => (hbd q).2))
    (qcomp_const [] D')).of_enc_eq fun q => congrArg (encList encα) (by split_ifs <;> rfl)⟩

private theorem qcomp_gatherByIndex {r D K_w : ℕ} {α : Type} {encα : α ↪ List Bool}
    (defaultVal : α) {g : RAMBlockQuery r → Bool}
    {tab : RAMBlockQuery r → List α} {qs : RAMBlockQuery r → List ℕ}
    (hg : QComp g encBool D)
    (htab : QComp (fun q => if g q then tab q else []) (encList encα) D)
    (hqs : QComp (fun q => if g q then qs q else []) (encList encNat) D)
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (htab_len : ∀ q, g q = true → (tab q).length ≤ QN q + 1)
    (hqs_len : ∀ q, g q = true → (qs q).length ≤ QN q)
    (htab_bd : ∀ q, g q = true → ∀ v ∈ tab q, (encα v).length ≤ (K_w + 2) * QS q)
    (hqs_bd : ∀ q, g q = true → ∀ a ∈ qs q, (encNat a).length ≤ (K_w + 2) * QS q) :
    ∃ D', D ≤ D' ∧
      QComp (fun q => if g q then gatherByIndex q.w defaultVal (tab q) (qs q) else [])
        (encList encα) D' := by
  have hw_g := qcomp_ite hg (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 D)
  obtain ⟨d_gbi, hgbi⟩ := computableInO_gatherByIndex (encα := encα) (encIn := encRAMBlockQuery r)
    defaultVal hw_g htab hqs (M := fun q => (K_w + 2) * QS q)
    (fun q v hv => by
      by_cases hgq : g q = true
      · simp only [hgq, ↓reduceIte] at hv
        exact htab_bd q hgq v hv
      · simp only [Bool.not_eq_true] at hgq
        simp only [hgq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hv)
    (fun q a ha => by
      by_cases hgq : g q = true
      · simp only [hgq, ↓reduceIte] at ha
        exact hqs_bd q hgq a ha
      · simp only [Bool.not_eq_true] at hgq
        simp only [hgq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at ha)
  let D' := max D d_gbi + 2
  let C := 8 * K_w + 32
  have hbd := fun q : RAMBlockQuery r => show _ ∧ _ from by
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hw_eff : (if g q then q.w else 0) ≤ K_w * QS q := by
      split_ifs with hgq
      · exact hg_w q hgq
      · exact Nat.zero_le _
    have hsum : (if g q then tab q else []).length + (if g q then qs q else []).length ≤
        2 * QN q + 1 := by
      split_ifs with hgq
      · have := htab_len q hgq
        have := hqs_len q hgq
        omega
      · simp
    have hsz : ((if g q then tab q else []).length + (if g q then qs q else []).length).size ≤
        QS q + 1 := (Nat.size_le_size hsum).trans (Nat.size_le.mpr (by
      dsimp only [QS]; rw [pow_succ, pow_succ]; have := Nat.lt_size_self (QN q); omega))
    have hwl : (encNat (if g q then q.w else 0)).length ≤ (K_w + 2) * QS q := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact size_le_mul_of_le_mul hS1 hw_eff
    exact qt_gather_bound q (C := C) (D := D) (d := d_gbi) (D' := D')
      (by dsimp only [C]; omega) (by dsimp only [D']; omega) (by dsimp only [D']; omega)
      (by dsimp only [D']; omega) (if g q then q.w else 0)
      ((if g q then tab q else []).length + (if g q then qs q else []).length).size
      ((if g q then tab q else []).length + (if g q then qs q else []).length)
      ((encNat (if g q then q.w else 0)).length +
        ((if g q then tab q else []).length + (if g q then qs q else []).length).size +
        (K_w + 2) * QS q + 1)
      (by dsimp only [C]; nlinarith) (by omega) (by dsimp only [C]; nlinarith)
  refine ⟨D', by dsimp only [D']; omega, (qcomp_ite (qcomp_lift (by dsimp only [D']; omega) hg)
    (hgbi.mono (32 * C ^ D' + 32) (fun q => (hbd q).1) (fun q => (hbd q).2))
    (qcomp_const [] D')).of_enc_eq fun q => congrArg (encList encα) (by split_ifs <;> rfl)⟩

private theorem qcomp_zipWith {r D K : ℕ} {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : TMPoly f (encProd encA encB) encC)
    {g : RAMBlockQuery r → Bool} {xs : RAMBlockQuery r → List α} {ys : RAMBlockQuery r → List β}
    (hxs : QComp (fun q => if g q then xs q else []) (encList encA) D)
    (hys : QComp (fun q => if g q then ys q else []) (encList encB) D)
    (hxl : ∀ q, g q = true → (xs q).length ≤ QN q)
    (hyl : ∀ q, g q = true → (ys q).length ≤ QN q)
    (hxM : ∀ q, g q = true → listMax (fun a => (encA a).length) (xs q) ≤ K * QS q)
    (hyM : ∀ q, g q = true → listMax (fun b => (encB b).length) (ys q) ≤ K * QS q) :
    ∃ D', D ≤ D' ∧
      QComp (fun q => if g q then List.zipWith (fun a b => f (a, b)) (xs q) (ys q) else [])
        (encList encC) D' := by
  obtain ⟨d_z, hz0⟩ := computableInO_listZipWith f hf
  let D' := max (max D d_z) 1
  let C := 8 * K + 16
  refine ⟨D', le_trans (le_max_left _ _) (le_max_left _ _), weaken_same (T' := QT D')
    ((hz0.comp (qcomp_prod hxs hys)).of_enc_eq fun q => congrArg (encList encC) (by
      dsimp only [Function.comp_apply, Function.curry]
      split_ifs <;> rfl)) (32 * C ^ D' + 32) fun q => ?_⟩
  dsimp only [Function.comp_apply, QT]
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hmul : (32 * C ^ D' + 32) * ((QN q + 1) * (QS q) ^ D' + 1) =
      32 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 32 * ((QN q + 1) * (QS q) ^ D') +
      32 * C ^ D' + 32 := by ring
  have hxl' : (if g q then xs q else []).length ≤ QN q := by
    split_ifs with hgq
    · exact hxl q hgq
    · simp
  have hyl' : (if g q then ys q else []).length ≤ QN q := by
    split_ifs with hgq
    · exact hyl q hgq
    · simp
  have hxM' : listMax (fun a => (encA a).length) (if g q then xs q else []) ≤ K * QS q := by
    split_ifs with hgq
    · exact hxM q hgq
    · simp [listMax]
  have hyM' : listMax (fun b => (encB b).length) (if g q then ys q else []) ≤ K * QS q := by
    split_ifs with hgq
    · exact hyM q hgq
    · simp [listMax]
  have hlog : Nat.log2 ((if g q then xs q else []).length +
      (if g q then ys q else []).length + 1) ≤ QS q := by
    have h1 : Nat.log2 ((if g q then xs q else []).length +
        (if g q then ys q else []).length + 1) ≤ Nat.log2 (2 * QN q + 1) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    exact h1.trans (log2_two_mul_add_one_le_size_succ (QN q))
  have hpow : (Nat.log2 ((if g q then xs q else []).length +
      (if g q then ys q else []).length + 1) +
      listMax (fun a => (encA a).length) (if g q then xs q else []) +
      listMax (fun b => (encB b).length) (if g q then ys q else []) + 1) ^ d_z ≤
      C ^ D' * (QS q) ^ D' :=
    pow_scale_le_of_pos (by dsimp only [C]; omega) hS1
      (le_trans (le_max_right D d_z) (le_max_left _ _)) (by dsimp only [C]; nlinarith)
  have hterm : ((if g q then xs q else []).length + (if g q then ys q else []).length + 1) *
      (Nat.log2 ((if g q then xs q else []).length + (if g q then ys q else []).length + 1) +
        listMax (fun a => (encA a).length) (if g q then xs q else []) +
        listMax (fun b => (encB b).length) (if g q then ys q else []) + 1) ^ d_z ≤
      2 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) :=
    (Nat.mul_le_mul (by omega : _ ≤ 2 * (QN q + 1)) hpow).trans_eq (by ring)
  have hCS_T : C * ((QN q + 1) * QS q) ≤ C ^ D' * ((QN q + 1) * (QS q) ^ D') :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega : D' ≠ 0) C)
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : D' ≠ 0) (QS q)))
  have hex : (encList encA (if g q then xs q else [])).length ≤ C * ((QN q + 1) * QS q) := by
    have hl := length_encList_le encA (if g q then xs q else []) (b := K * QS q) fun a ha =>
      (le_listMax (f := fun a => (encA a).length) ha).trans hxM'
    exact hl.trans (by dsimp only [C]; nlinarith)
  have hey : (encList encB (if g q then ys q else [])).length ≤ C * ((QN q + 1) * QS q) := by
    have hl := length_encList_le encB (if g q then ys q else []) (b := K * QS q) fun b hb =>
      (le_listMax (f := fun b => (encB b).length) hb).trans hyM'
    exact hl.trans (by dsimp only [C]; nlinarith)
  have hpair : (encProd (encList encA) (encList encB)
      (if g q then xs q else [], if g q then ys q else [])).length ≤
      3 * (C ^ D' * ((QN q + 1) * (QS q) ^ D')) + 1 := by
    rw [length_encProd]
    dsimp only
    omega
  omega

private theorem qcomp_fastEq {r D K : ℕ} {α : Type} [DecidableEq α] {encA : α ↪ List Bool}
    {f g : RAMBlockQuery r → α} {F : RAMBlockQuery r → ℕ}
    (hF : ∀ q, 1 ≤ F q) (hK : 4 ≤ K)
    (hf : TMCompO f (encRAMBlockQuery r) encA (fun q => QT D q * F q) (QT D))
    (hg : QComp g encA D)
    (hflen : ∀ q, (encA (f q)).length ≤ K * ((QN q + 1) * QS q))
    (hglen : ∀ q, (encA (g q)).length ≤ K * ((QN q + 1) * QS q)) :
    ∃ D', D ≤ D' ∧ TMCompO (fun q => decide (f q = g q)) (encRAMBlockQuery r) encBool
      (fun q => QT D' q * F q) (QT D') := by
  obtain ⟨d_eq, heq⟩ := computableInO_fastEq encA
  let D' := max D d_eq + 2
  let M := K + 16
  have hbd : ∀ q,
      (QT D q * F q + QT D q +
        ((encProd encA encA (f q, g q)).length + 1) *
          ((encProd encA encA (f q, g q)).length.size + 1) ^ d_eq ≤
        (16 * M ^ (D' + 2) + 16) * (QT D' q * F q + 1)) ∧
      (QT D q + QT D q +
        ((encProd encA encA (f q, g q)).length + 1) *
          ((encProd encA encA (f q, g q)).length.size + 1) ^ d_eq ≤
        (16 * M ^ (D' + 2) + 16) * (QT D' q + 1)) := by
    intro q
    dsimp only [QT]
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hF1 := hF q
    have hplen : (encProd encA encA (f q, g q)).length + 1 ≤ 4 * K * ((QN q + 1) * QS q) := by
      rw [length_encProd]
      dsimp only
      have h1 : 4 ≤ K * ((QN q + 1) * QS q) :=
        hK.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hS1))
      have := hflen q
      have := hglen q
      nlinarith
    have hpsz : (encProd encA encA (f q, g q)).length.size + 1 ≤ M * QS q := by
      have h1 := (Nat.size_le_size (by omega : (encProd encA encA (f q, g q)).length ≤
        (4 * K) * ((QN q + 1) * QS q))).trans (Nat.size_mul_le (4 * K) ((QN q + 1) * QS q))
      have h2 := Nat.size_mul_le (QN q + 1) (QS q)
      have h3 := Nat.size_mul_le 4 K
      have h4 : Nat.size 4 = 3 := by decide
      have h5 : (QN q + 1).size ≤ QS q := Nat.size_le.mpr (by
        dsimp only [QS]; rw [pow_succ]; have := Nat.lt_size_self (QN q); omega)
      have h6 := Nat.size_le_self K
      have h7 := Nat.size_le_self (QS q)
      have h8 : K + 3 ≤ (K + 3) * QS q := Nat.le_mul_of_pos_right _ hS1
      dsimp only [M]
      nlinarith
    have hpow := pow_scale_le_of_pos hM1 hS1 (by dsimp only [D']; omega : d_eq ≤ D' - 2) hpsz
    have h4KM : 4 * K ≤ M ^ 2 := by dsimp only [M]; nlinarith
    have hS_add : QS q * (QS q) ^ (D' - 2) ≤ (QS q) ^ D' := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hS1 (by dsimp only [D']; omega)
    have hM_add : M ^ 2 * M ^ (D' - 2) ≤ M ^ (D' + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hM1 (by dsimp only [D']; omega)
    have hmain : ((encProd encA encA (f q, g q)).length + 1) *
        ((encProd encA encA (f q, g q)).length.size + 1) ^ d_eq ≤
        M ^ (D' + 2) * ((QN q + 1) * (QS q) ^ D') :=
      calc _ ≤ (4 * K * ((QN q + 1) * QS q)) * (M ^ (D' - 2) * (QS q) ^ (D' - 2)) :=
            Nat.mul_le_mul hplen hpow
        _ ≤ (M ^ 2 * ((QN q + 1) * QS q)) * (M ^ (D' - 2) * (QS q) ^ (D' - 2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4KM)
        _ = (M ^ 2 * M ^ (D' - 2)) * ((QN q + 1) * (QS q * (QS q) ^ (D' - 2))) := by ring
        _ ≤ M ^ (D' + 2) * ((QN q + 1) * (QS q) ^ D') :=
            Nat.mul_le_mul hM_add (Nat.mul_le_mul_left _ hS_add)
    have hD_le : (QN q + 1) * (QS q) ^ D ≤ (QN q + 1) * (QS q) ^ D' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (by dsimp only [D']; omega))
    have hDF_le : (QN q + 1) * (QS q) ^ D * F q ≤ (QN q + 1) * (QS q) ^ D' * F q :=
      Nat.mul_le_mul_right _ hD_le
    have hTF : (QN q + 1) * (QS q) ^ D' ≤ (QN q + 1) * (QS q) ^ D' * F q :=
      Nat.le_mul_of_pos_right _ hF1
    have hMF : M ^ (D' + 2) * ((QN q + 1) * (QS q) ^ D') ≤
        M ^ (D' + 2) * ((QN q + 1) * (QS q) ^ D' * F q) := Nat.mul_le_mul_left _ hTF
    have hm1 : (16 * M ^ (D' + 2) + 16) * ((QN q + 1) * (QS q) ^ D' * F q + 1) =
        16 * (M ^ (D' + 2) * ((QN q + 1) * (QS q) ^ D' * F q)) +
        16 * ((QN q + 1) * (QS q) ^ D' * F q) + 16 * M ^ (D' + 2) + 16 := by ring
    have hm2 : (16 * M ^ (D' + 2) + 16) * ((QN q + 1) * (QS q) ^ D' + 1) =
        16 * (M ^ (D' + 2) * ((QN q + 1) * (QS q) ^ D')) +
        16 * ((QN q + 1) * (QS q) ^ D') + 16 * M ^ (D' + 2) + 16 := by ring
    exact ⟨by omega, by omega⟩
  exact ⟨D', by dsimp only [D']; omega, (heq.comp (hf.prod hg)).mono (16 * M ^ (D' + 2) + 16)
    (fun q => (hbd q).1) (fun q => (hbd q).2)⟩

open MultiTapeTM.ComputableInPolyTime in
private theorem ramBlockG1_scalar_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ,
      QComp (fun q : RAMBlockQuery r => decide (q.w ≤ K_w * QS q)) encBool D ∧
      QComp (fun q : RAMBlockQuery r =>
        decide (q.steps ^ A_pow ≤ (QN q + 1) ^ B_pow) &&
        decide (q.w ≤ K_w * QS q) &&
        decide (q.inputTotalLen.size ≤ q.w) &&
        decide (q.inputPrefix.length ≤ q.inputTotalLen)) encBool D := by
  have hw := encRAMBlockQuery_w_inO r
  have hitl := encRAMBlockQuery_inputTotalLen_inO r
  have hpref_len : QLin (fun q : RAMBlockQuery r => q.inputPrefix.length) encNat :=
    (weaken_same (MultiTapeTM.ComputableInO.unaryToNat.comp
      (MultiTapeTM.ComputableInO.listLengthUnary encNat)) 2 fun l => by
      have := length_le_length_encList encNat l
      omega).comp_linear (encRAMBlockQuery_inputPrefix_inO r)
  obtain ⟨d_st, hgSteps⟩ := qcomp_size_screen (K := B_pow + 2)
    (scr := fun p => decide (p.1 ≤ B_pow * (p.2 + 1).size + 2))
    (pred := fun p => decide (p.1 ^ A_pow ≤ (p.2 + 1) ^ B_pow))
    (encRAMBlockQuery_steps_inO r) (encRAMBlockQuery_steps_length_le r)
    ((binary_le' (fst encNat encNat) (binary_add' (binary_mul' (const B_pow)
      (unary_to_binary.comp (binary_size.comp (binary_add' (snd encNat encNat) (const 1)))))
      (const 2))).of_enc_eq fun _ => rfl)
    ((binary_le' (binary_pow' (fst encNat encNat) (const A_pow))
      (binary_pow' (binary_add' (snd encNat encNat) (const 1)) (const B_pow))).of_enc_eq
      fun _ => rfl)
    (fun q h => decide_eq_true (size_le_of_pow_le_pow hA (of_decide_eq_true h)))
    (fun q h => by
      have hs := of_decide_eq_true h
      have hN1 := size_qn_succ_le_qs q
      nlinarith [Nat.succ_pos (QN q).size])
  obtain ⟨d_w, hgWidth⟩ := qcomp_size_screen (K := K_w + 3)
    (scr := fun p => decide (p.1 ≤ K_w + p.2.size + 2))
    (pred := fun p => decide (p.1 ≤ K_w * (p.2.size + 1)))
    hw (encRAMBlockQuery_w_length_le r)
    ((binary_le' (fst encNat encNat) (binary_add' (binary_add' (const K_w)
      (unary_to_binary.comp (binary_size.comp (snd encNat encNat)))) (const 2))).of_enc_eq
      fun _ => rfl)
    ((binary_le' (fst encNat encNat) (binary_mul' (const K_w)
      (binary_add' (unary_to_binary.comp (binary_size.comp (snd encNat encNat)))
        (const 1)))).of_enc_eq fun _ => rfl)
    (fun q h => by
      have h1 := (Nat.size_le_size (of_decide_eq_true h)).trans (Nat.size_mul_le K_w (QS q))
      have := Nat.size_le_self K_w
      have := Nat.size_le_self (QS q)
      dsimp only [QS] at *
      exact decide_eq_true (by omega))
    (fun q h => by
      have hs := of_decide_eq_true h
      have hS1 : 1 ≤ QS q := Nat.succ_pos _
      dsimp only [QS] at *
      nlinarith)
  have hwSafe := qcomp_ite hgWidth (qcomp_of_lin hw) (qcomp_const 0 d_w)
  have hle_poly : TMPoly (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encProd encNat encNat) encBool :=
    binary_le' (fst _ _) (snd _ _)
  obtain ⟨d_fit, hdw_fit, hgFitsLen⟩ := qcomp_poly_of_log (K := 2 * K_w + 8)
    (qcomp_prod (qcomp_of_lin (qlin_natSize hitl)) hwSafe)
    (fun q => by
      rw [length_encProd]
      dsimp only
      rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      have h1 : q.inputTotalLen.size.size ≤ QS q := (Nat.size_le_size (by
        rw [← Nat.size_eq_bits_len, ← encNat_apply]
        exact encRAMBlockQuery_inputTotalLen_length_le r q)).trans (Nat.le_succ _)
      have hw_s : (if decide (q.w ≤ K_w * QS q) then q.w else 0) ≤ K_w * QS q := by
        split_ifs with h
        · exact of_decide_eq_true h
        · exact Nat.zero_le _
      have h2 := size_le_mul_of_le_mul (Nat.succ_pos _ : 1 ≤ QS q) hw_s
      nlinarith [Nat.succ_pos (QN q).size]) hle_poly
  have hitlSafe := qcomp_ite (qcomp_and (qcomp_lift hdw_fit hgWidth) hgFitsLen)
    (qcomp_of_lin hitl) (qcomp_const 0 d_fit)
  obtain ⟨d_pl, _, hgPrefLen⟩ := qcomp_poly_of_log (K := K_w + 6)
    (qcomp_prod (qcomp_of_lin hpref_len) hitlSafe)
    (fun q => by
      rw [length_encProd]
      dsimp only
      have h1 : (encNat q.inputPrefix.length).length ≤ QS q := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size ((length_le_length_encList encNat _).trans
          (encRAMBlockQuery_inputPrefix_length_le r q))).trans (Nat.le_succ _)
      have h2 : (encNat (if (decide (q.w ≤ K_w * QS q) &&
          decide (q.inputTotalLen.size ≤ if decide (q.w ≤ K_w * QS q) then q.w else 0)) then
            q.inputTotalLen else 0)).length ≤ K_w * QS q := by
        by_cases hgw : q.w ≤ K_w * QS q
        · simp only [decide_eq_true hgw, Bool.true_and, ↓reduceIte]
          split_ifs with hf
          · rw [encNat_apply, Nat.size_eq_bits_len]
            exact (of_decide_eq_true hf).trans hgw
          · simp [encNat_apply]
        · simp [decide_eq_false hgw, encNat_apply]
      nlinarith [Nat.succ_pos (QN q).size]) hle_poly
  have hcomb := qcomp_and_max (qcomp_and_max (qcomp_and_max hgSteps hgWidth) hgFitsLen) hgPrefLen
  refine ⟨_, qcomp_lift (by omega) hgWidth, hcomb.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply]
    by_cases hgw : decide (q.w ≤ K_w * QS q) = true
    · simp only [hgw, ↓reduceIte, Bool.and_true]
      by_cases hgf : decide (q.inputTotalLen.size ≤ q.w) = true
      · simp only [hgf, ↓reduceIte, Bool.true_and]
      · simp only [Bool.not_eq_true] at hgf
        simp only [hgf, Bool.and_false, Bool.false_and]
    · simp only [Bool.not_eq_true] at hgw
      simp only [hgw, Bool.and_false, Bool.false_and])⟩

private theorem ramBlockG1_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (ramBlockG1 (r := r) A_pow B_pow K_w) encBool D := by
  obtain ⟨Ds, hgWidth, hscalar⟩ := ramBlockG1_scalar_inO (r := r) A_pow B_pow K_w hA
  have hwSafe := qcomp_ite hgWidth (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 Ds)
  have hwSafe_le : ∀ q : RAMBlockQuery r,
      (if decide (q.w ≤ K_w * QS q) then q.w else 0) ≤ K_w * QS q := fun q => by
    split_ifs with h
    · exact of_decide_eq_true h
    · exact Nat.zero_le _
  obtain ⟨d_3w, _, hw3Safe⟩ := qcomp_poly_of_log (K := K_w + 2) hwSafe
    (fun q => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact size_le_mul_of_le_mul (Nat.succ_pos (QN q).size) (hwSafe_le q))
    (MultiTapeTM.ComputableInPolyTime.binary_add'
      (MultiTapeTM.ComputableInPolyTime.binary_mul' (MultiTapeTM.ComputableInPolyTime.const 3)
        MultiTapeTM.ComputableInPolyTime.id') (MultiTapeTM.ComputableInPolyTime.const 1))
  have hw3_le : ∀ q : RAMBlockQuery r,
      3 * (if decide (q.w ≤ K_w * QS q) then q.w else 0) + 1 ≤ (3 * K_w + 1) * QS q := fun q => by
    have := hwSafe_le q
    nlinarith [Nat.succ_pos (QN q).size]
  obtain ⟨_, _, hp1⟩ := qcomp_prefilter hwSafe hwSafe_le
    (qlin_toBits (encRAMBlockQuery_inputPrefix_inO r)) (encRAMBlockQuery_inputPrefix_length_le r)
  obtain ⟨_, _, hp2⟩ := qcomp_prefilter hwSafe hwSafe_le
    (qlin_toBits (((encRAMSparseSnapshot_regs_inO r).comp_linear
      (encRAMBlockQuery_startSnap_inO r)).of_enc_eq fun _ => rfl))
    fun q => (encRAMSparseSnapshot_regs_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q)
  obtain ⟨_, _, hp3⟩ := qcomp_prefilter hwSafe hwSafe_le
    (qlin_toBits (((encRAMSparseSnapshot_regs_inO r).comp_linear
      (encRAMBlockQuery_endSnap_inO r)).of_enc_eq fun _ => rfl))
    fun q => (encRAMSparseSnapshot_regs_length_le r q.endSnap).trans
      (encRAMBlockQuery_endSnap_length_le r q)
  obtain ⟨_, _, hp4⟩ := qcomp_prefilter hw3Safe hw3_le
    (qlin_toBits (qlin_startWrites r))
    fun q => (encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q)
  obtain ⟨_, _, hp5⟩ := qcomp_prefilter hw3Safe hw3_le
    (qlin_toBits (qlin_endWrites r))
    fun q => (encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
      (encRAMBlockQuery_endSnap_length_le r q)
  have hcomb := qcomp_and_max (qcomp_and_max (qcomp_and_max (qcomp_and_max
    (qcomp_and_max hscalar hp1) hp2) hp3) hp4) hp5
  exact ⟨_, hcomb.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply, ramBlockG1, QN, QS]
    by_cases hgw : decide (q.w ≤ K_w * ((encRAMBlockQuery r q).length.size + 1)) = true
    · simp only [hgw, ↓reduceIte, Bool.and_true]
    · simp only [Bool.not_eq_true] at hgw
      simp only [hgw, Bool.and_false, Bool.false_and])⟩

private theorem ramBlockG2_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (ramBlockG2 (r := r) A_pow B_pow K_w) encBool D := by
  obtain ⟨D1, hg1⟩ := ramBlockG1_inO (r := r) A_pow B_pow K_w hA
  have hg1_w : ∀ q : RAMBlockQuery r, ramBlockG1 A_pow B_pow K_w q = true → q.w ≤ K_w * QS q :=
    fun q h => by
      dsimp only [ramBlockG1] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.2
  have hsw_len : ∀ q : RAMBlockQuery r,
      (encList encRAMWriteEntry q.startSnap.writes).length ≤ QN q := fun q =>
    (encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q)
  have hew_len : ∀ q : RAMBlockQuery r,
      (encList encRAMWriteEntry q.endSnap.writes).length ≤ QN q := fun q =>
    (encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
      (encRAMBlockQuery_endSnap_length_le r q)
  obtain ⟨Ds, hD1s, hwf1⟩ := qcomp_checkWritesWF hg1 (qlin_startWrites r) hsw_len hg1_w
    fun q h => by
      dsimp only [ramBlockG1] at h
      simp only [Bool.and_eq_true] at h
      exact listMax_le ((prefilterFrames_encList_iff encRAMWriteEntry _
        ((length_le_length_encList encRAMWriteEntry _).trans (hsw_len q))).mp h.1.2)
  obtain ⟨De, hD1e, hwf2⟩ := qcomp_checkWritesWF hg1 (qlin_endWrites r) hew_len hg1_w
    fun q h => by
      dsimp only [ramBlockG1] at h
      simp only [Bool.and_eq_true] at h
      exact listMax_le ((prefilterFrames_encList_iff encRAMWriteEntry _
        ((length_le_length_encList encRAMWriteEntry _).trans (hew_len q))).mp h.2)
  let D := max Ds De
  exact ⟨D, (qcomp_ite (qcomp_lift (le_trans hD1s (le_max_left _ _)) hg1)
    (qcomp_and (qcomp_lift (le_max_left _ _) hwf1) (qcomp_lift (le_max_right _ _) hwf2))
    (qcomp_const false D)).of_enc_eq fun q => congrArg encBool (by
      dsimp only [ramBlockG2]
      split_ifs <;> rfl)⟩

private theorem ramBlockStaticGuard_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (ramBlockStaticGuard (r := r) A_pow B_pow K_w) encBool D := by
  obtain ⟨D2, hg2⟩ := ramBlockG2_inO (r := r) A_pow B_pow K_w hA
  have hsw_len : ∀ q : RAMBlockQuery r,
      (encList encRAMWriteEntry q.startSnap.writes).length ≤ QN q := fun q =>
    (encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q)
  have hew_len : ∀ q : RAMBlockQuery r,
      (encList encRAMWriteEntry q.endSnap.writes).length ≤ QN q := fun q =>
    (encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
      (encRAMBlockQuery_endSnap_length_le r q)
  have hg2_info : ∀ q : RAMBlockQuery r, ramBlockG2 A_pow B_pow K_w q = true →
      q.w ≤ K_w * QS q ∧
      (RAMSparseSnapshot.writesStrictlySorted q.startSnap.writes = true ∧
        ∀ e ∈ q.startSnap.writes, Fits q.w e.addr ∧ Fits q.w e.val) ∧
      (RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true ∧
        ∀ e ∈ q.endSnap.writes, Fits q.w e.addr ∧ Fits q.w e.val) := fun q h => by
    dsimp only [ramBlockG2] at h
    obtain ⟨h1, hwf⟩ := ite_false_eq_true h
    simp only [Bool.and_eq_true] at hwf
    dsimp only [ramBlockG1] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1.1.1.1.1.2, (checkWritesWF_iff q.w _).mp hwf.1,
      (checkWritesWF_iff q.w _).mp hwf.2⟩
  obtain ⟨Dm1, hDm1, hendPairs⟩ := qcomp_streamMap_writes (K_w := K_w) hg2 (qlin_endWrites r)
    q_endWrites_enc_le ((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').prod
      (MultiTapeTM.ComputableInPolyTime.const true) |>.of_enc_eq fun _ => rfl)
    fun q h => by
      obtain ⟨hw_le, _, hew⟩ := hg2_info q h
      exact listMax_le fun e he =>
        (length_encRAMWriteEntry_le q.w e (hew.2 e he).1 (hew.2 e he).2).trans (by omega)
  obtain ⟨Dm2, hDm2, hstartAddrs⟩ := qcomp_streamMap_writes (K_w := K_w) hg2 (qlin_startWrites r)
    q_startWrites_enc_le ((encRAMWriteEntry_addr_polyTime
      MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl)
    fun q h => by
      obtain ⟨hw_le, hsw, _⟩ := hg2_info q h
      exact listMax_le fun e he =>
        (length_encRAMWriteEntry_le q.w e (hsw.2 e he).1 (hsw.2 e he).2).trans (by omega)
  let Dm := max Dm1 Dm2
  obtain ⟨Dg, hDg, hgbk⟩ := qcomp_gatherByKey (K_w := K_w) false
    (qcomp_lift (D := Dm) (le_trans hDm1 (le_max_left _ _)) hg2)
    (qcomp_lift (D := Dm) (le_max_left _ _) hendPairs)
    (qcomp_lift (D := Dm) (le_max_right _ _) hstartAddrs)
    (fun q h => (hg2_info q h).1)
    (fun q _ => by rw [List.length_map]; exact q_endWrites_len_le q)
    (fun q _ => by rw [List.length_map]; exact q_startWrites_len_le q)
    (fun q h p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hw_le, _, hew⟩ := hg2_info q h
      refine ⟨?_, (encBool_length_le_two true).trans (by nlinarith [Nat.succ_pos (QN q).size])⟩
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr (hew.2 e he).1).trans
        (hw_le.trans (by nlinarith [Nat.succ_pos (QN q).size])))
    (fun q h a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hw_le, hsw, _⟩ := hg2_info q h
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr (hsw.2 e he).1).trans
        (hw_le.trans (by nlinarith [Nat.succ_pos (QN q).size])))
  have hallSub : QComp (fun q => (if ramBlockG2 A_pow B_pow K_w q then
      gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
        (q.startSnap.writes.map RAMWriteEntry.addr) else []).all id) encBool Dg :=
    (computableInO_listAllTrue.comp_linear hgbk).of_enc_eq fun _ => rfl
  refine ⟨Dg, (qcomp_ite (qcomp_lift (D := Dg) (le_trans (le_trans hDm1 (le_max_left _ _)) hDg) hg2)
    hallSub (qcomp_const false Dg)).of_enc_eq fun q => congrArg encBool (by
      dsimp only [ramBlockStaticGuard, ramBlockG2, ramBlockG1]
      split_ifs <;> simp_all)⟩

private theorem ramBlockInitTable_gathers_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then
          (gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
            (q.endSnap.writes.map RAMWriteEntry.addr),
           gatherByKey q.w (none : Option ℕ)
            (q.startSnap.writes.map fun e => (e.addr, some e.val))
            (q.endSnap.writes.map RAMWriteEntry.addr))
        else ([], []))
      (encProd (encList encNat) (encList (encOption encNat))) D := by
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dm1, hDm1, hendAddrs⟩ := qcomp_streamMap_writes (K_w := K_w) hg (qlin_endWrites r)
    q_endWrites_enc_le (f := RAMWriteEntry.addr)
    ((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl)
    fun q h => by
      obtain ⟨_, hw_le, _, _, _, _, hew, _⟩ := (ramBlockStaticGuard_iff q).mp h
      exact listMax_le fun e he =>
        (length_encRAMWriteEntry_le q.w e (hew.2.2 e he).1 (hew.2.2 e he).2).trans
          (by dsimp only [QS, QN]; omega)
  obtain ⟨Dm2, hDm2, hstPairs⟩ := qcomp_streamMap_writes (K_w := K_w) hg (qlin_startWrites r)
    q_startWrites_enc_le (f := fun e => (e.addr, some e.val))
    (((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').prod
      ((MultiTapeTM.ComputableInPolyTime.optionSome encNat).comp
        (encRAMWriteEntry_val_polyTime MultiTapeTM.ComputableInPolyTime.id'))).of_enc_eq
      fun _ => rfl) fun q h => by
      obtain ⟨_, hw_le, _, _, _, hsw, _, _⟩ := (ramBlockStaticGuard_iff q).mp h
      exact listMax_le fun e he =>
        (length_encRAMWriteEntry_le q.w e (hsw.2.2 e he).1 (hsw.2.2 e he).2).trans
          (by dsimp only [QS, QN]; omega)
  let Dm := max Dm1 Dm2
  have hg_m := qcomp_lift (D := Dm) (le_trans hDm1 (le_max_left _ _)) hg
  have hend_m := qcomp_lift (D := Dm) (le_max_left _ _) hendAddrs
  have hst_m := qcomp_lift (D := Dm) (le_max_right _ _) hstPairs
  have hend_bd : ∀ q : RAMBlockQuery r, ramBlockStaticGuard A_pow B_pow K_w q = true →
      ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, (encNat a).length ≤ (K_w + 2) * QS q := by
    intro q h a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, hw_le, _, _, _, _, hew, _⟩ := (ramBlockStaticGuard_iff q).mp h
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (hew.2.2 e he).1).trans
      (hw_le.trans (by nlinarith [Nat.succ_pos (QN q).size]))
  obtain ⟨Dgbk, hDgbk, hgbk⟩ := qcomp_gatherByKey (K_w := K_w) (none : Option ℕ) hg_m hst_m hend_m
    (fun q h => ((ramBlockStaticGuard_iff q).mp h).2.1)
    (fun q _ => by rw [List.length_map]; exact q_startWrites_len_le q)
    (fun q _ => by rw [List.length_map]; exact q_endWrites_len_le q)
    (fun q h p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, hw_le, _, _, _, hsw, _, _⟩ := (ramBlockStaticGuard_iff q).mp h
      refine ⟨by rw [encNat_apply, Nat.size_eq_bits_len]
                 exact (Nat.size_le.mpr (hsw.2.2 e he).1).trans
                   (by nlinarith [Nat.succ_pos (QN q).size]),
        by rw [encOption_some, List.length_cons, encNat_apply, Nat.size_eq_bits_len]
           have := (Nat.size_le.mpr (hsw.2.2 e he).2).trans hw_le
           nlinarith [Nat.succ_pos (QN q).size]⟩) hend_bd
  have htab_g : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then q.inputTotalLen :: q.inputPrefix else [])
      (encList encNat) Dm :=
    qcomp_ite hg_m (qcomp_of_lin (weaken_same (T' := QN)
      ((MultiTapeTM.ComputableInO.delimit' (encRAMBlockQuery_inputTotalLen_inO r)).append
        (encRAMBlockQuery_inputPrefix_inO r) fun _ => (encList_cons encNat _ _).symm) 4 fun q => by
        have := encRAMBlockQuery_inputTotalLen_length_le r q
        have := encRAMBlockQuery_inputPrefix_length_le r q
        dsimp only [QN]
        omega)) (qcomp_const [] Dm)
  obtain ⟨Dgbi, hDgbi, hgbi⟩ := qcomp_gatherByIndex (K_w := K_w) 0 hg_m htab_g hend_m
    (fun q h => ((ramBlockStaticGuard_iff q).mp h).2.1)
    (fun q _ => by simp only [List.length_cons]; have := q_inputPrefix_len_le q; omega)
    (fun q _ => by rw [List.length_map]; exact q_endWrites_len_le q)
    (fun q h v hv => by
      obtain ⟨_, hw_le, hfitL, _, hprefF, _, _, _⟩ := (ramBlockStaticGuard_iff q).mp h
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr ((List.mem_cons.mp hv).elim (fun he => he ▸ hfitL) (hprefF v))).trans
        (hw_le.trans (by nlinarith [Nat.succ_pos (QN q).size]))) hend_bd
  let D := max Dgbi Dgbk
  exact ⟨D, (qcomp_ite (qcomp_lift (D := D) (le_trans hDgbi (le_max_left _ _)) hg_m)
    (qcomp_prod (qcomp_lift (D := D) (le_max_left _ _) hgbi)
      (qcomp_lift (D := D) (le_max_right _ _) hgbk))
    (qcomp_const ([], []) D)).of_enc_eq fun q => congrArg _ (by split_ifs <;> rfl)⟩

private theorem ramBlockInitTable_gather_bounds {r A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r)
    (h : ramBlockStaticGuard A_pow B_pow K_w q = true) :
    let endAL := q.endSnap.writes.map RAMWriteEntry.addr
    let baseL := gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix) endAL
    let startL := gatherByKey q.w (none : Option ℕ)
      (q.startSnap.writes.map fun e => (e.addr, some e.val)) endAL
    baseL.length = q.endSnap.writes.length ∧ startL.length = q.endSnap.writes.length ∧
    listMax (fun v => (encNat v).length) baseL ≤ K_w * QS q ∧
    listMax (fun o => (encOption encNat o).length) startL ≤ (K_w + 1) * QS q ∧
    listMax (fun a => (encNat a).length) endAL ≤ K_w * QS q := by
  obtain ⟨_, hw_le, hfitL, _, hprefF, hsw, hew, _⟩ := (ramBlockStaticGuard_iff q).mp h
  have hend_lt : ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (hew.2.2 e he).1
  have hgbi_eq := gatherByIndex_eq q.w 0 (q.inputTotalLen :: q.inputPrefix)
    (q.endSnap.writes.map RAMWriteEntry.addr)
    (by simp only [List.length_cons]; unfold Fits at hfitL; omega) hend_lt
  have hgbk_eq := gatherByKey_eq q.w (none : Option ℕ)
    (q.startSnap.writes.map fun e => (e.addr, some e.val))
    (q.endSnap.writes.map RAMWriteEntry.addr)
    (by rw [List.map_map]; exact nodup_map_addr_of_strictlySorted _ hsw.2.1)
    (fun p hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact (hsw.2.2 e he).1) hend_lt
  refine ⟨by rw [hgbi_eq]; simp, by rw [hgbk_eq]; simp, ?_, ?_, ?_⟩
  · rw [hgbi_eq]
    refine listMax_le fun v hv => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hfv : Fits q.w ((q.inputTotalLen :: q.inputPrefix).getD a 0) := by
      cases a with
      | zero => exact hfitL
      | succ j =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        cases hg0 : q.inputPrefix[j]? with
        | none => exact Nat.two_pow_pos q.w
        | some x => exact hprefF x (List.mem_of_getElem? hg0)
    exact (Nat.size_le.mpr hfv).trans hw_le
  · rw [hgbk_eq]
    refine listMax_le fun o ho => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    cases hf0 :
        (q.startSnap.writes.map fun e => (e.addr, some e.val)).find? (fun p => p.1 == a) with
    | none => simp [encOption_none]
    | some p =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf0)
      simp only [Option.elim_some, encOption_some, List.length_cons, encNat_apply,
        Nat.size_eq_bits_len]
      have := (Nat.size_le.mpr (hsw.2.2 e he).2).trans hw_le
      nlinarith [Nat.succ_pos (QN q).size]
  · refine listMax_le fun a ha => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (hew.2.2 e he).1).trans hw_le

private theorem ramBlockInitTable_guarded_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])
      (encList encRAMWriteEntry) D := by
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dgb, hgb⟩ := ramBlockInitTable_gathers_inO (r := r) A_pow B_pow K_w hA
  have hew_len : ∀ q : RAMBlockQuery r,
      (encList encRAMWriteEntry q.endSnap.writes).length ≤ QN q := fun q =>
    (encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
      (encRAMBlockQuery_endSnap_length_le r q)
  obtain ⟨Dea, _, hendAddrs⟩ := qcomp_streamMap_writes (K_w := K_w) hg (qlin_endWrites r)
    q_endWrites_enc_le (f := RAMWriteEntry.addr)
    ((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl)
    fun q h => by
      obtain ⟨_, hw_le, _, _, _, _, hew, _⟩ := (ramBlockStaticGuard_iff q).mp h
      exact listMax_le fun e he =>
        (length_encRAMWriteEntry_le q.w e (hew.2.2 e he).1 (hew.2.2 e he).2).trans
          (by dsimp only [QS, QN]; omega)
  have hbase : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then
        gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
          (q.endSnap.writes.map RAMWriteEntry.addr) else []) (encList encNat) Dgb :=
    ((MultiTapeTM.ComputableInO.fst (encList encNat) _).comp_linear hgb).of_enc_eq fun q =>
      congrArg (encList encNat) (by dsimp only [Function.comp_apply]; split_ifs <;> rfl)
  have hstart : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then
        gatherByKey q.w (none : Option ℕ) (q.startSnap.writes.map fun e => (e.addr, some e.val))
          (q.endSnap.writes.map RAMWriteEntry.addr) else []) (encList (encOption encNat)) Dgb :=
    ((MultiTapeTM.ComputableInO.snd (encList encNat) _).comp_linear hgb).of_enc_eq fun q =>
      congrArg (encList (encOption encNat)) (by dsimp only [Function.comp_apply]; split_ifs <;> rfl)
  obtain ⟨Dz1, _, hinitVals⟩ := qcomp_zipWith (K := K_w + 1)
    (fun p : ℕ × Option ℕ => p.2.getD p.1)
    ((MultiTapeTM.ComputableInPolyTime.optionGetD encNat).comp
      ((MultiTapeTM.ComputableInPolyTime.snd _ _).prod (MultiTapeTM.ComputableInPolyTime.fst _ _)))
    hbase hstart
    (fun q h => by rw [(ramBlockInitTable_gather_bounds q h).1]; exact q_endWrites_len_le q)
    (fun q h => by rw [(ramBlockInitTable_gather_bounds q h).2.1]; exact q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).2.2.1.trans
      (by nlinarith [Nat.succ_pos (QN q).size]))
    (fun q h => (ramBlockInitTable_gather_bounds q h).2.2.2.1)
  let D1 := max Dea Dz1
  obtain ⟨D2, _, htbl⟩ := qcomp_zipWith (K := K_w + 1)
    (fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : RAMWriteEntry))
    (encRAMWriteEntry_mk_polyTime (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.snd _ _))
    (qcomp_lift (D := D1) (le_max_left _ _) hendAddrs)
    (qcomp_lift (D := D1) (le_max_right _ _) hinitVals)
    (fun q _ => by rw [List.length_map]; exact q_endWrites_len_le q)
    (fun q h => by
      rw [List.length_zipWith, (ramBlockInitTable_gather_bounds q h).1,
        (ramBlockInitTable_gather_bounds q h).2.1, min_self]
      exact q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).2.2.2.2.trans
      (by nlinarith [Nat.succ_pos (QN q).size]))
    (fun q h => listMax_le fun v hv => by
      set endAL := q.endSnap.writes.map RAMWriteEntry.addr
      set baseL := gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix) endAL
      set startL := gatherByKey q.w (none : Option ℕ)
        (q.startSnap.writes.map fun e => (e.addr, some e.val)) endAL
      obtain ⟨_, _, hb_max, hs_max, _⟩ := ramBlockInitTable_gather_bounds q h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [List.getElem_zipWith]
      have hib : i < baseL.length := by rw [List.length_zipWith] at hi; omega
      have his : i < startL.length := by rw [List.length_zipWith] at hi; omega
      cases hsv : startL[i] with
      | none =>
        exact ((le_listMax (f := fun v => (encNat v).length) (List.getElem_mem hib)).trans
          hb_max).trans (by nlinarith [Nat.succ_pos (QN q).size])
      | some x =>
        have hmx := (le_listMax (f := fun o => (encOption encNat o).length)
          (List.getElem_mem his)).trans hs_max
        rw [hsv, encOption_some, List.length_cons] at hmx
        simp only [Option.getD_some]
        omega)
  exact ⟨D2, htbl.of_enc_eq fun _ => rfl⟩

private theorem ramBlockDecider_pc_lt_inO {r : ℕ} (p : Program .additive r) :
    ∃ d_pc : ℕ,
      QComp (fun q : RAMBlockQuery r => decide (q.startSnap.pc < p.length)) encBool d_pc :=
  qcomp_size_screen (K := p.length.size + 1) (qlin_startPC r)
    (fun q => (encRAMSparseSnapshot_pc_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q))
    (MultiTapeTM.ComputableInPolyTime.binary_le' (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.const p.length.size))
    (MultiTapeTM.ComputableInPolyTime.binary_lt' (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.const p.length))
    (fun _ h => decide_eq_true (Nat.size_le_size (of_decide_eq_true h).le))
    (fun q h => (of_decide_eq_true h).trans (by nlinarith [Nat.succ_pos (QN q).size]))

private def ramBlockRunCond {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : Bool :=
  ramBlockStaticGuard A_pow B_pow K_w q && !(q.steps == 0) && decide (q.startSnap.pc < p.length)

private def ramBlockRunSteps {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : ℕ :=
  if ramBlockRunCond p A_pow B_pow K_w q then q.steps else 0

private def ramBlockInitSt {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : BlockSimState :=
  if ramBlockRunCond p A_pow B_pow K_w q then
    ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc, List.ofFn q.startSnap.regs,
      if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else []⟩
  else default

private theorem ramBlockDecider_traj_bounds {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) (k : ℕ)
    (hk : k ≤ ramBlockRunSteps p A_pow B_pow K_w q) :
    let K_sw := (2 * r + 8) * K_w + maxProgPC (progToFlat p) + 2 * r + 32
    let K_bs := 32 * K_sw + 64
    let st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
    simWidth st ≤ K_sw * QS q ∧
    (encBlockSimState st).length ≤ K_bs * ((QN q + 1) * QS q) ∧
    st.inputPrefix.length + st.memTable.length ≤ 2 * QN q := by
  intro K_sw K_bs
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  by_cases hrc : ramBlockRunCond p A_pow B_pow K_w q = true
  · have hrc' := hrc
    dsimp only [ramBlockRunCond] at hrc'
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrc'
    obtain ⟨⟨hg_t, _⟩, hpc_lt⟩ := hrc'
    obtain ⟨_, hw_le, hfitL, hprefL, hprefF, hsw, hew, hsub⟩ := (ramBlockStaticGuard_iff q).mp hg_t
    change q.w ≤ K_w * QS q at hw_le
    have hinv₀ : BlockSimInv q (ramBlockInitSt p A_pow B_pow K_w q)
        (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix) := by
      have hst0 : ramBlockInitSt p A_pow B_pow K_w q =
          ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
            List.ofFn q.startSnap.regs, ramBlockInitTable q⟩ := by
        dsimp only [ramBlockInitSt]
        simp [hrc, hg_t]
      exact hst0 ▸ ramBlockInitState_inv q hfitL hprefL hprefF hsw hew hsub
    obtain ⟨hbw, hbitl, hbpref, hbpc, hbr_l, hbr_f, hbm_l, hbm_f⟩ :=
      blockSimStep_iter_bounds (p := p) hew (ramBlockInitSt p A_pow B_pow K_w q) _ hinv₀ (by
        dsimp only [RAMSparseSnapshot.toStatePref, maxProgPC, progToFlat]
        rw [List.length_map]
        omega) k
    set st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
    have hlen_p := q_inputPrefix_len_le q
    have hlen_e := q_endWrites_len_le q
    have hsw_le : simWidth st ≤ K_sw * QS q := by
      have hw_sz := size_le_mul_of_le_mul hS1 hw_le
      have hregs_enc : (encList encNat st.regs).length ≤ r * (2 * (K_w * QS q) + 1) := by
        have hl := length_encList_le encNat st.regs (b := K_w * QS q) fun v hv => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le.mpr (hbr_f v hv)).trans hw_le
        rwa [hbr_l] at hl
      have hpref_max : listMax (fun v => (encNat v).length) q.inputPrefix ≤ K_w * QS q :=
        listMax_le fun v hv => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le.mpr (hprefF v hv)).trans hw_le
      have hmem_max : listMax (fun e => (encRAMWriteEntry e).length) st.memTable ≤
          3 * (K_w * QS q) + 1 := listMax_le fun e he =>
        (length_encRAMWriteEntry_le q.w e (hbm_f e he).1 (hbm_f e he).2).trans (by omega)
      have hitl_s : q.inputTotalLen.size ≤ K_w * QS q := (Nat.size_le.mpr hfitL).trans hw_le
      have hpc_s : st.pc.size ≤ maxProgPC (progToFlat p) := (Nat.size_le_self _).trans hbpc
      have hpl_s : q.inputPrefix.length.size ≤ QS q :=
        (Nat.size_le_size hlen_p).trans (Nat.le_succ _)
      unfold simWidth
      rw [hbw, hbitl, hbpref]
      dsimp only [K_sw]
      nlinarith
    have hbs_le : (encBlockSimState st).length ≤ K_bs * ((QN q + 1) * QS q) := by
      rw [encBlockSimState_apply, encBlockSimStateFields, length_encProd, length_encProd,
        length_encProd, length_encProd, length_encProd, length_encProd]
      dsimp only
      have hok_l := encBool_length_le_two st.ok
      have hsw' := hsw_le
      unfold simWidth at hsw'
      have hnat_l : ∀ {n : ℕ}, n.size ≤ K_sw * QS q → (encNat n).length ≤ K_sw * QS q := by
        intro n hn
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact hn
      have hw_l := hnat_l (by omega : st.w.size ≤ K_sw * QS q)
      have hitl_l := hnat_l (by omega : st.inputTotalLen.size ≤ K_sw * QS q)
      have hpc_l := hnat_l (by omega : st.pc.size ≤ K_sw * QS q)
      have hpref_l :
          (encList encNat st.inputPrefix).length ≤ (QN q + 1) * (2 * (K_sw * QS q) + 1) :=
        (length_encList_le encNat st.inputPrefix (b := K_sw * QS q) fun v hv =>
          (le_listMax (f := fun v => (encNat v).length) hv).trans (by omega)).trans
          (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hbpref ▸ hlen_p)))
      have hmem_l :
          (encList encRAMWriteEntry st.memTable).length ≤ (QN q + 1) * (2 * (K_sw * QS q) + 1) :=
        (length_encList_le encRAMWriteEntry st.memTable (b := K_sw * QS q) fun e he =>
          (le_listMax (f := fun e => (encRAMWriteEntry e).length) he).trans (by omega)).trans
          (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hbm_l ▸ hlen_e)))
      dsimp only [K_bs]
      nlinarith
    exact ⟨hsw_le, hbs_le,
      (Nat.add_le_add (hbpref ▸ hlen_p) (hbm_l ▸ hlen_e)).trans_eq (two_mul _).symm⟩
  · simp only [Bool.not_eq_true] at hrc
    have hk0 : k = 0 := by
      simp only [ramBlockRunSteps, hrc, Bool.false_eq_true, ↓reduceIte] at hk
      omega
    subst hk0
    have hst_d : (blockSimStep (progToFlat p))^[0] (ramBlockInitSt p A_pow B_pow K_w q) =
        default := by simp [ramBlockInitSt, hrc]
    rw [hst_d]
    have hsw_d : simWidth default = 1 := by decide
    have hbs_d : (encBlockSimState default).length ≤ 64 := by decide
    have hKsw1 : 1 ≤ K_sw := Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_add_left 32 _)
    have hKbs64 : 64 ≤ K_bs := Nat.le_add_left 64 _
    exact ⟨hsw_d ▸ Nat.mul_pos hKsw1 hS1,
      hbs_d.trans (hKbs64.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hS1))),
      by simp [default]⟩

private theorem ramBlockDecider_iter_inO {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D_it K_bs : ℕ, 0 < K_bs ∧
      TMCompO (fun q : RAMBlockQuery r =>
          (blockSimStep (progToFlat p))^[ramBlockRunSteps p A_pow B_pow K_w q]
            (ramBlockInitSt p A_pow B_pow K_w q))
        (encRAMBlockQuery r) encBlockSimState
        (fun q => QT D_it q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1)) (QT D_it) ∧
      ∀ q : RAMBlockQuery r,
        (encBlockSimState ((blockSimStep (progToFlat p))^[ramBlockRunSteps p A_pow B_pow K_w q]
          (ramBlockInitSt p A_pow B_pow K_w q))).length ≤ K_bs * ((QN q + 1) * QS q) := by
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Di, hinitTbl⟩ := ramBlockInitTable_guarded_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨d_pc, hpc_lt⟩ := ramBlockDecider_pc_lt_inO p
  obtain ⟨d_step, hstep⟩ := computableInO_blockSimStep (progToFlat p)
  have hNot :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool) Bool.not).inO_one
  let D_rc := max Dg d_pc
  have hrunCond : QComp (ramBlockRunCond p A_pow B_pow K_w) encBool D_rc :=
    (qcomp_and (qcomp_and (qcomp_lift (le_max_left _ _) hg)
      (qcomp_of_lin (hNot.comp_linear (qlin_stepsIsZero r))))
      (qcomp_lift (le_max_right _ _) hpc_lt)).of_enc_eq fun _ => rfl
  let rs := ramBlockRunSteps p A_pow B_pow K_w
  have hrunSteps : QComp rs encNat D_rc :=
    qcomp_ite hrunCond (qcomp_of_lin (encRAMBlockQuery_steps_inO r)) (qcomp_const 0 D_rc)
  let D_init := max D_rc Di
  have hinitSt : QComp (ramBlockInitSt p A_pow B_pow K_w) encBlockSimState D_init :=
    qcomp_ite (qcomp_lift (D := D_init) (le_max_left _ _) hrunCond)
      (weaken_same (T' := QT D_init) (encBlockSimState_mk_inO (qcomp_const true D_init)
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_w_inO r))
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_inputTotalLen_inO r))
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_inputPrefix_inO r))
        (qcomp_of_lin (D := D_init) (qlin_startPC r))
        (qcomp_of_lin (D := D_init) (qlin_startRegs r))
        (qcomp_lift (D := D_init) (le_max_right _ _) hinitTbl)) 8 fun _ => by omega)
      (qcomp_const default D_init)
  let K_sw : ℕ := (2 * r + 8) * K_w + maxProgPC (progToFlat p) + 2 * r + 32
  let K_bs : ℕ := 32 * K_sw + 64
  let R_it (q : RAMBlockQuery r) : ℕ := (K_bs + 3 * K_sw ^ d_step) * QT (d_step + 1) q
  let B_it (q : RAMBlockQuery r) : ℕ := K_bs * ((QN q + 1) * QS q)
  have hstep_bd : ∀ q k, k ≤ rs q →
      let st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
      (encBlockSimState st).length + (st.inputPrefix.length + st.memTable.length + 1) *
        (simWidth st) ^ d_step ≤ R_it q := fun q k hk => by
    obtain ⟨hsw, hbs, hlen⟩ := ramBlockDecider_traj_bounds p q k hk
    change simWidth _ ≤ K_sw * QS q at hsw
    exact (Nat.add_le_add
      (hbs.trans (Nat.mul_le_mul_left K_bs
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) (QS q)))))
      ((Nat.mul_le_mul (by omega : _ + _ + 1 ≤ 3 * (QN q + 1))
        (((Nat.pow_le_pow_left hsw d_step).trans_eq (mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_add_right d_step 1))))).trans_eq
        (by ring : _ = 3 * K_sw ^ d_step * QT (d_step + 1) q))).trans_eq (add_mul _ _ _).symm
  have hiter := MultiTapeTM.ComputableInO.iterate (R := R_it) (Q := R_it) (B := B_it) hrunSteps
    hinitSt hstep hstep_bd hstep_bd fun q k hk => (ramBlockDecider_traj_bounds p q k hk).2.1
  let D_it := max D_init (d_step + 1) + 2
  let M_it := K_bs + 3 * K_sw ^ d_step + 2 * B_pow + 8
  let C_it := 32 * M_it ^ 2 + 32
  have hbd (q : RAMBlockQuery r) :
      (QT D_rc q + QT D_init q + (rs q + 1) * (R_it q + B_it q + ((encNat (rs q)).length + 1) ^ 2) ≤
        C_it * (QT D_it q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1) + 1)) ∧
      (QT D_rc q + QT D_init q + R_it q + B_it q + (encNat (rs q)).length ≤
        C_it * (QT D_it q + 1)) := by
    set F := Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hrun_le : rs q + 1 ≤ F ∧ (encNat (rs q)).length + 1 ≤ M_it * QS q := by
      dsimp only [rs, ramBlockRunSteps, F]
      split_ifs with hrc
      · simp only [ramBlockRunCond, Bool.and_eq_true] at hrc
        have hpow := ((ramBlockStaticGuard_iff q).mp hrc.1.1).1
        refine ⟨Nat.add_le_add_right ((Nat.le_nthRoot_iff hA.ne').2 hpow) 1, ?_⟩
        rw [encNat_apply, Nat.size_eq_bits_len]
        have h1 := (size_le_of_pow_le_pow hA hpow).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left B_pow (size_qn_succ_le_qs q)) 2)
        simp only [M_it, add_mul, mul_assoc]
        omega
      · simp only [encNat_apply, Nat.zero_bits, List.length_nil]
        exact ⟨Nat.succ_pos _, Nat.mul_pos (Nat.le_add_left 8 _ |>.trans' (by decide)) hS1⟩
    have hQT_le {d : ℕ} (hd : d ≤ D_it) : QT d q ≤ QT D_it q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 hd)
    have hR_le : R_it q ≤ M_it ^ 2 * QT D_it q := Nat.mul_le_mul
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)))
      (hQT_le (le_trans (le_max_right _ _) (Nat.le_add_right _ 2)))
    have hB_le : B_it q ≤ R_it q := Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) (QS q)))
    have hcnt_sq : ((encNat (rs q)).length + 1) ^ 2 ≤ M_it ^ 2 * QT D_it q :=
      ((Nat.pow_le_pow_left hrun_le.2 2).trans_eq (mul_pow _ _ _)).trans
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left 2 _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    have hcnt_lin := (Nat.le_self_pow two_ne_zero _).trans hcnt_sq
    have hiter_tm : _ ≤ 3 * (M_it ^ 2 * (QT D_it q * F)) :=
      (Nat.mul_le_mul hrun_le.1 (Nat.add_le_add (Nat.add_le_add hR_le (hB_le.trans hR_le))
        hcnt_sq)).trans_eq (by ring)
    have hD_in : D_init ≤ D_it := le_trans (le_max_left _ _) (Nat.le_add_right _ 2)
    have hDrc_le := hQT_le ((le_max_left _ _).trans hD_in)
    have hDin_le := hQT_le hD_in
    have hTF : QT D_it q ≤ QT D_it q * F := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [C_it]
    have hmul (x : ℕ) : (32 * M_it ^ 2 + 32) * (x + 1) =
        32 * (M_it ^ 2 * x) + 32 * x + 32 * M_it ^ 2 + 32 := by ring
    rw [hmul, hmul]
    exact ⟨by omega, by omega⟩
  exact ⟨D_it, K_bs, Nat.le_trans (by decide : 1 ≤ 64) (Nat.le_add_left 64 _),
    hiter.mono C_it (fun q => (hbd q).1) (fun q => (hbd q).2),
    fun q => (ramBlockDecider_traj_bounds p q _ le_rfl).2.1⟩

private theorem ramBlockInitTable_encLen_le {r : ℕ} {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry
      (if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])).length ≤
      (6 * K_w + 4) * ((QN q + 1) * QS q) := by
  by_cases h : ramBlockStaticGuard A_pow B_pow K_w q = true
  · simp only [h, ↓reduceIte]
    obtain ⟨_, hw_le, hfitL, hprefL, hprefF, hsw, hew, hsub⟩ := (ramBlockStaticGuard_iff q).mp h
    have hinv := ramBlockInitState_inv q hfitL hprefL hprefF hsw hew hsub
    have hlen_m : (ramBlockInitTable q).length = q.endSnap.writes.length := by
      have := congrArg List.length hinv.2.2.2.2.2.2.1
      simpa using this
    have hlen_e : q.endSnap.writes.length ≤ QN q :=
      (length_le_length_encList encRAMWriteEntry _).trans
        ((encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
          (encRAMBlockQuery_endSnap_length_le r q))
    have hl := length_encList_le encRAMWriteEntry (ramBlockInitTable q) (b := 3 * (K_w * QS q) + 1)
      fun e he => by
        have ha_in : e.addr ∈ q.endSnap.writes.map RAMWriteEntry.addr :=
          hinv.2.2.2.2.2.2.1 ▸ List.mem_map.mpr ⟨e, he, rfl⟩
        obtain ⟨e', he', hea⟩ := List.mem_map.mp ha_in
        have hfv : Fits q.w e.val := hinv.2.2.2.2.2.2.2.1 e he ▸ hinv.2.2.2.2.2.2.2.2.1.2 e.addr
        exact (length_encRAMWriteEntry_le q.w e (hea ▸ (hew.2.2 e' he').1) hfv).trans
          (by dsimp only [QS, QN]; omega)
    rw [hlen_m] at hl
    exact hl.trans (by nlinarith [Nat.succ_pos (QN q).size])
  · simp only [Bool.not_eq_true] at h
    simp [h]

private theorem ramBlockDecider_inO {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D : ℕ, TMCompO (ramBlockDecider p A_pow B_pow K_w) (encRAMBlockQuery r) encBool
      (fun q => QT D q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1)) (QT D) := by
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Di, hinitTbl⟩ := ramBlockInitTable_guarded_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨d_pc, hpc_lt⟩ := ramBlockDecider_pc_lt_inO p
  obtain ⟨D_it, K_bs, _, hiter, hfin_bd⟩ :=
    ramBlockDecider_iter_inO p (A_pow := A_pow) (B_pow := B_pow) (K_w := K_w) hA
  let F (q : RAMBlockQuery r) : ℕ := Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1
  have hF1 : ∀ q, 1 ≤ F q := fun _ => Nat.succ_pos _
  let K_sz := max K_bs (6 * K_w + 4)
  have hK4 : 4 ≤ K_sz := by dsimp only [K_sz]; omega
  have hN_K : ∀ q : RAMBlockQuery r, QN q ≤ K_sz * ((QN q + 1) * QS q) := fun q =>
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hfin_K : ∀ q, (encBlockSimState _).length ≤ K_sz * ((QN q + 1) * QS q) :=
    fun q => (hfin_bd q).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have h1F : ∀ {D β} {encB : β ↪ List Bool} {f : RAMBlockQuery r → β},
      QComp f encB D → TMCompO f (encRAMBlockQuery r) encB (fun q => QT D q * F q) (QT D) :=
    fun hf => hf.mono_le (fun q => Nat.le_mul_of_pos_right _ (hF1 q)) fun _ => le_rfl
  obtain ⟨D1, _, hz1⟩ := qcomp_fastEq hF1 hK4 (h1F (qcomp_of_lin (D := 1) (qlin_startPC r)))
    (qcomp_of_lin (qlin_endPC r))
    (fun q => (encRAMSparseSnapshot_pc_length_le r _).trans
      ((encRAMBlockQuery_startSnap_length_le r q).trans (hN_K q)))
    (fun q => (encRAMSparseSnapshot_pc_length_le r _).trans
      ((encRAMBlockQuery_endSnap_length_le r q).trans (hN_K q)))
  obtain ⟨D2, _, hz2⟩ := qcomp_fastEq hF1 hK4 (h1F (qcomp_of_lin (D := 1) (qlin_startRegs r)))
    (qcomp_of_lin (qlin_endRegs r))
    (fun q => (encRAMSparseSnapshot_regs_length_le r _).trans
      ((encRAMBlockQuery_startSnap_length_le r q).trans (hN_K q)))
    (fun q => (encRAMSparseSnapshot_regs_length_le r _).trans
      ((encRAMBlockQuery_endSnap_length_le r q).trans (hN_K q)))
  obtain ⟨D3, _, hz3⟩ := qcomp_fastEq hF1 hK4 (h1F hinitTbl) (qcomp_of_lin (qlin_endWrites r))
    (fun q => (ramBlockInitTable_encLen_le q).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    fun q => (encRAMSparseSnapshot_writes_length_le r _).trans
      ((encRAMBlockQuery_endSnap_length_le r q).trans (hN_K q))
  obtain ⟨D4, _, hp1⟩ := qcomp_fastEq hF1 hK4 (encBlockSimState_pc_inO.comp_linear hiter)
    (qcomp_of_lin (qlin_endPC r)) (fun q => (encBlockSimState_pc_length_le _).trans (hfin_K q))
    fun q => (encRAMSparseSnapshot_pc_length_le r _).trans
      ((encRAMBlockQuery_endSnap_length_le r q).trans (hN_K q))
  obtain ⟨D5, _, hp2⟩ := qcomp_fastEq hF1 hK4 (encBlockSimState_regs_inO.comp_linear hiter)
    (qcomp_of_lin (qlin_endRegs r)) (fun q => (encBlockSimState_regs_length_le _).trans (hfin_K q))
    fun q => (encRAMSparseSnapshot_regs_length_le r _).trans
      ((encRAMBlockQuery_endSnap_length_le r q).trans (hN_K q))
  obtain ⟨D6, _, hp3⟩ := qcomp_fastEq hF1 hK4 (encBlockSimState_memTable_inO.comp_linear hiter)
    (qcomp_of_lin (qlin_endWrites r))
    (fun q => (encBlockSimState_memTable_length_le _).trans (hfin_K q))
    fun q => (encRAMSparseSnapshot_writes_length_le r _).trans
      ((encRAMBlockQuery_endSnap_length_le r q).trans (hN_K q))
  let D := max (max (max Dg d_pc) D_it) (max (max D1 D2) (max D3 (max D4 (max D5 D6))))
  have liftF : ∀ {d β} {encB : β ↪ List Bool} {f : RAMBlockQuery r → β}, d ≤ D →
      TMCompO f (encRAMBlockQuery r) encB (fun q => QT d q * F q) (QT d) →
      TMCompO f (encRAMBlockQuery r) encB (fun q => QT D q * F q) (QT D) := fun hd hf =>
    hf.mono_le (fun q => Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))
      fun q => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  have hzeroOk := ((liftF (by dsimp only [D]; omega) hz1).and'
    (liftF (by dsimp only [D]; omega) hz2)).and' (liftF (by dsimp only [D]; omega) hz3)
  have hposOk := (((liftF (by dsimp only [D]; omega)
    (encBlockSimState_ok_inO.comp_linear hiter)).and'
    (liftF (by dsimp only [D]; omega) hp1)).and' (liftF (by dsimp only [D]; omega) hp2)).and'
    (liftF (by dsimp only [D]; omega) hp3)
  have hdecFull := (h1F (qcomp_lift (D := D) (by dsimp only [D]; omega) hg)).ite
    ((h1F (qcomp_of_lin (D := D) (qlin_stepsIsZero r))).ite hzeroOk
      ((h1F (qcomp_lift (D := D) (by dsimp only [D]; omega) hpc_lt)).ite hposOk
        (h1F (qcomp_const false D)))) (h1F (qcomp_const false D))
  refine ⟨D, (hdecFull.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply, ramBlockDecider]
    by_cases h1 : ramBlockStaticGuard A_pow B_pow K_w q = true
    · simp only [h1, ↓reduceIte]
      cases hst0 : q.steps with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      | succ m =>
        have hne : (m + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero m)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hpc : q.startSnap.pc < p.length
        · have hrc : ramBlockRunCond p A_pow B_pow K_w q = true := by
            simp [ramBlockRunCond, h1, hst0, hpc]
          have hstep_eq : ramBlockRunSteps p A_pow B_pow K_w q = m + 1 := by
            simp [ramBlockRunSteps, hrc, hst0]
          have hist_eq : ramBlockInitSt p A_pow B_pow K_w q =
              ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
                List.ofFn q.startSnap.regs, ramBlockInitTable q⟩ := by
            simp [ramBlockInitSt, hrc, h1]
          simp only [decide_eq_true hpc, ↓reduceIte, hstep_eq, hist_eq]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        · simp only [decide_eq_false hpc, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte])).mono 32
    (fun q => by dsimp only [F]; split_ifs <;> omega)
    (fun q => by split_ifs <;> omega)⟩

end RAMBlockComplexity

/-- **Complexity of `(RAMBlockLang p A_pow B_pow K_w)ᶜ`:** on queries of encoded length `N`, the
complement of `RAMBlockLang` is decided in `RAMTISP .additive` in time
`O((N + 1) * (N.size + 1) ^ D * (⌊(N + 1) ^ (B_pow / A_pow)⌋ + 1))` and space
`O((N + 1) * (N.size + 1) ^ D)`. -/
theorem ramBlockLang_compl_mem_RAMTISP {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D : ℕ, (RAMBlockLang p A_pow B_pow K_w)ᶜ ∈
      RAMTISP .additive (encRAMBlockQuery r)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) := by
  obtain ⟨D, hdec⟩ := ramBlockDecider_inO p (A_pow := A_pow) (B_pow := B_pow) (K_w := K_w) hA
  refine ⟨D, ?_⟩
  have hTISP : RAMBlockLang p A_pow B_pow K_w ∈
      TISP (encRAMBlockQuery r)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) := by
    rw [mem_TISP_iff_computableInO]
    refine hdec.of_enc_eq fun q => congrArg encBool ?_
    dsimp only [indicator]
    by_cases h : q ∈ RAMBlockLang p A_pow B_pow K_w
    · simp only [h, ↓reduceIte]; exact ((ramBlockDecider_iff p A_pow B_pow K_w q).mpr h).symm
    · simp only [h, ↓reduceIte]
      exact (Bool.eq_false_iff.mpr fun ht =>
          h ((ramBlockDecider_iff p A_pow B_pow K_w q).mp ht)).symm
  have hpoly : Cslib.PolynomiallyBounded (fun N : ℕ => (N + 1) * (N.size + 1) ^ D) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨1, D + 1, fun N => ?_⟩
    have hsz : N.size + 1 ≤ N + 1 := by have := Nat.size_le_self N; omega
    calc (N + 1) * (N.size + 1) ^ D
        ≤ (N + 1) * (N + 1) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz D)
      _ = 1 * (N + 1) ^ (D + 1) := by rw [one_mul, pow_succ, Nat.mul_comm]
  exact compl_mem_RAMTISP (TISP_subset_RAMTISP_additive hpoly hTISP)

end Cslib.WordRAM
