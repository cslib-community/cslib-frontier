/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Footprint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Time and Space on the Word RAM (`RAMTISP`) and Sparse Snapshots

Core definitions and structural closure properties for simultaneous deterministic time and
write-footprint space on the canonical word RAM (`Cslib.WordRAM.RAMTISP`), together with sparse
memory snapshots (`RAMWriteEntry`, `RAMSparseSnapshot`) and their `enc_structure` binary encodings.

## Main definitions

* `Cslib.WordRAM.RAMWriteEntry`, `Cslib.WordRAM.RAMSparseSnapshot`: sparse memory snapshots over a
  read-only input array, with canonical `enc_structure` encodings `encRAMWriteEntry` and
  `encRAMSparseSnapshot`, and the `Prop`-valued `RAMSparseSnapshot.WellFormed` structure.
* `Cslib.WordRAM.RunsInWriteSet`, `Cslib.WordRAM.ExecutesInWriteSpace`,
  `Cslib.WordRAM.Program.AnswersInTimeAndSpace`, `Cslib.WordRAM.Program.DecidesInTimeAndSpace`,
  `Cslib.WordRAM.UniformDecidableInTimeAndSpace`,
  `Cslib.WordRAM.UniformDecidableInTimeAndSpaceLogWord`, `Cslib.WordRAM.RAMTISP`: simultaneous
  time and write-footprint space classes on the word RAM.

## Main results

* `Cslib.WordRAM.RunsInWriteSet.runs`, `Cslib.WordRAM.RunsInWriteSet.mono`,
  `Cslib.WordRAM.RunsInWriteSet.trans`, `Cslib.WordRAM.RunsInWriteSet.modifies`,
  `Cslib.WordRAM.Runs.det`, `Cslib.WordRAM.RunsInWriteSet.inter`,
  `Cslib.WordRAM.RunsInWriteSet.split`: structural lemmas for write-footprint-bounded runs.
* `Cslib.WordRAM.RAMTISP_subset_RAMTIME`, `Cslib.WordRAM.RAMTISP_mono_of_le_mul_add`,
  `Cslib.WordRAM.RAMTISP_mono`, `Cslib.WordRAM.RAMTISP_subset_of_hom`,
  `Cslib.WordRAM.RAMTISP_self_eq_RAMTIME`, `Cslib.WordRAM.compl_mem_RAMTISP`,
  `Cslib.WordRAM.RAMTISP_polylog_subset_rpow`: closure and inclusion properties of `RAMTISP`.

## Implementation notes

* `RAMSparseSnapshot.WellFormed` is modeled as a `Prop`-valued `structure` with named fields
  (`regs_fit`, `writes_sorted`, `addr_fit`, `val_fit`) rather than a nested conjunction.
* Complement closure (`compl_mem_RAMTISP`) adds a single scratch register and replaces each
  `halt i` instruction with a jump to a 5-instruction negation gadget, preserving the exact
  memory write set `W` while adding at most 4 steps.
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
structure WellFormed (w : ℕ) (snap : RAMSparseSnapshot r) : Prop where
  /-- Every register value fits in `w` bits. -/
  regs_fit : ∀ i : Fin r, Fits w (snap.regs i)
  /-- Write entries are listed in strictly increasing order of address. -/
  writes_sorted : writesStrictlySorted snap.writes = true
  /-- Every written address fits in `w` bits. -/
  addr_fit : ∀ e ∈ snap.writes, Fits w e.addr
  /-- Every written value fits in `w` bits. -/
  val_fit : ∀ e ∈ snap.writes, Fits w e.val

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

/-! ### 3. Structural lemmas on `RunsInWriteSet` and `ExecutesInWriteSpace` -/

section WriteSetLemmas

variable {w m n v : ℕ} {p : Program B r} {W W' : Finset ℕ} {s u t : State r}

/-- A run inside write set `W` is a canonical `WordRAM.Runs`. -/
theorem RunsInWriteSet.runs (h : RunsInWriteSet w p W s t n) : Runs w p s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep _ ih => exact ih.tail _ _ _ _ hstep

/-- Monotonicity of `RunsInWriteSet` in the write set `W`. -/
theorem RunsInWriteSet.mono (hW : W ⊆ W') (h : RunsInWriteSet w p W s t n) :
    RunsInWriteSet w p W' s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep hw ih => exact .tail ih hstep (hw.trans hW)

/-- Transitivity of `RunsInWriteSet` across consecutive segments. -/
theorem RunsInWriteSet.trans (h₁ : RunsInWriteSet w p W s u m) (h₂ : RunsInWriteSet w p W u t n) :
    RunsInWriteSet w p W s t (m + n) := by
  induction h₂ with
  | refl => simpa using h₁
  | tail _ hstep hw ih => exact .tail ih hstep hw

/-- Prepend a single write-set-respecting step to `RunsInWriteSet`. -/
theorem RunsInWriteSet.head (hstep : Next w p s u) (hw : Probe.writes (probes p s) ⊆ W)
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

private theorem RunsInWriteSet.of_runs (h : Runs w p s t n) :
    ∃ W : Finset ℕ, W.card ≤ n ∧ RunsInWriteSet w p W s t n := by
  induction h with
  | refl => exact ⟨∅, by simp, .refl s⟩
  | @tail u t n _ hstep ih =>
    obtain ⟨W, hW, hr⟩ := ih
    refine ⟨W ∪ Probe.writes (probes p u),
      (Finset.card_union_le _ _).trans (Nat.add_le_add hW (card_probe_writes_le p u)),
      .tail (hr.mono Finset.subset_union_left) hstep Finset.subset_union_right⟩

/-- A run inside `W` only modifies memory addresses in `W`. -/
theorem RunsInWriteSet.modifies (h : RunsInWriteSet w p W s t n) :
    Modifies W s.data.mem t.data.mem := by
  induction h with
  | refl => exact Modifies.refl W _
  | tail _ hstep hw ih =>
    simpa only [Finset.union_self] using
      ih.trans (fun a ha => hstep.modifies a fun hmem => ha (hw hmem))

/-- Determinism of canonical `WordRAM.Runs` of fixed length. -/
theorem Runs.det {t₁ t₂ : State r} (h₁ : Runs w p s t₁ n) (h₂ : Runs w p s t₂ n) : t₁ = t₂ := by
  induction n generalizing t₁ t₂ with
  | zero =>
    cases h₁
    cases h₂
    rfl
  | succ n ih =>
    cases h₁ with
    | tail _ _ _ hp₁ hs₁ =>
      cases h₂ with
      | tail _ _ _ hp₂ hs₂ =>
        cases ih hp₁ hp₂
        exact Outcome.next.inj (hs₁.symm.trans hs₂)

/-- Intersection of two valid write sets for the same run. -/
theorem RunsInWriteSet.inter {W₁ W₂ : Finset ℕ}
    (h₁ : RunsInWriteSet w p W₁ s t n) (h₂ : RunsInWriteSet w p W₂ s t n) :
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
theorem RunsInWriteSet.split {m₁ m₂ : ℕ} (h : RunsInWriteSet w p W s t (m₁ + m₂)) :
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
theorem ExecutesInWriteSpace.executes (h : ExecutesInWriteSpace w p W s v n) :
    Executes w p s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.runs, hh, hn⟩

/-- Monotonicity of `ExecutesInWriteSpace` in `W`. -/
theorem ExecutesInWriteSpace.mono (hW : W ⊆ W') (h : ExecutesInWriteSpace w p W s v n) :
    ExecutesInWriteSpace w p W' s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.mono hW, hh, hn⟩

private theorem ExecutesInWriteSpace.of_executes (h : Executes w p s v n) :
    ∃ W : Finset ℕ, W.card ≤ n ∧ ExecutesInWriteSpace w p W s v n := by
  obtain ⟨t, m, hr, hh, rfl⟩ := h
  obtain ⟨W, hW, hrW⟩ := RunsInWriteSet.of_runs hr
  exact ⟨W, hW.trans (Nat.le_succ m), t, m, hrW, hh, rfl⟩

private theorem probes_mapOp {B' : Basis} (φ : B.Hom B') (p : Program B r) (s : State r) :
    Probe.writes (probes (p.mapOp φ) s) = Probe.writes (probes p s) := by
  unfold probes Program.mapOp
  rw [List.getElem?_map]
  cases hp : p[s.pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | op o => cases o <;> rfl
    | _ => rfl

private theorem RunsInWriteSet.mapOp {B' : Basis} (φ : B.Hom B')
    (h : RunsInWriteSet w p W s t n) : RunsInWriteSet w (p.mapOp φ) W s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep hw ih =>
    refine .tail ih ?_ (by rwa [probes_mapOp])
    unfold Next at hstep ⊢
    rwa [step_mapOp]

private theorem ExecutesInWriteSpace.mapOp {B' : Basis} (φ : B.Hom B')
    (h : ExecutesInWriteSpace w p W s v n) : ExecutesInWriteSpace w (p.mapOp φ) W s v n := by
  obtain ⟨t, m, hr, hh, hn⟩ := h
  exact ⟨t, m, hr.mapOp φ, by rwa [step_mapOp], hn⟩

end WriteSetLemmas

/-! ### 4. Complement closure gadget (`negateProgram`) -/

section NegateProgram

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

private def negateInstr (base : ℕ) : Instr B r → Instr B (r + 1)
  | .op o => .op (liftOp o)
  | .jump k => .jump k
  | .branch c k => .branch (liftCond c) k
  | .halt i => .jump (base + 5 * i.val)
  | .rand d s => .rand d.castSucc s.castSucc

private def negGadget (base : ℕ) (i : Fin r) : Program B (r + 1) :=
  [ .op (.const (Fin.last r) 0),
    .branch (.eq i.castSucc (Fin.last r)) (base + 5 * i.val + 3),
    .halt (Fin.last r),
    .op (.const (Fin.last r) 1),
    .halt (Fin.last r) ]

private def negateProgram (p : Program B r) : Program B (r + 1) :=
  p.map (negateInstr p.length) ++ (List.finRange r).flatMap (negGadget p.length)

private def liftData (d : Data r) (extra : ℕ) : Data (r + 1) :=
  ⟨Fin.snoc d.regs extra, d.mem⟩

private def liftState (s : State r) (extra : ℕ) : State (r + 1) :=
  ⟨s.pc, liftData s.data extra⟩

private theorem eval_liftOp {w : ℕ} {o : Op B r} {x y : Data r} {extra : ℕ}
    (h : o.eval w x = some y) : (liftOp o).eval w (liftData x extra) = some (liftData y extra) := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    simp [liftOp, Op.eval, Data.put_of_fits hv, Data.set, liftData]
  | copy d s =>
    cases h
    simp [liftOp, Op.eval, Data.set, liftData]
  | alu f d args =>
    obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp h
    refine Op.eval_alu_eq_some.mpr ⟨v, ?_, hfit, ?_⟩
    · convert hv using 1
      congr 1
      funext k
      simp [liftData]
    · simp [Data.set, liftData]
  | load d a =>
    cases h
    simp [liftOp, Op.eval, Data.set, liftData]
  | store a s =>
    cases h
    simp [liftOp, Op.eval, Data.write, liftData]

private theorem holds_liftCond {c : Cond r} {x : Data r} {extra : ℕ} :
    (liftCond c).Holds (liftData x extra) ↔ c.Holds x := by
  cases c <;> simp [liftCond, Cond.Holds, liftData]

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
    have hlen_le : (negGadget (B := B) base a).length ≤ 5 * (idx + 1) + off := by
      simp only [negGadget, List.length_cons, List.length_nil]
      omega
    rw [List.flatMap_cons, List.getElem?_append_right hlen_le]
    have hsub : 5 * (idx + 1) + off - (negGadget (B := B) base a).length = 5 * idx + off := by
      simp only [negGadget, List.length_cons, List.length_nil]
      omega
    rw [hsub]
    exact flatMap_negGadget_getElem? B base rest idx i off h hoff

private theorem negateProgram_gadget (p : Program B r) (i : Fin r) {off : ℕ} (hoff : off < 5) :
    (negateProgram p)[p.length + 5 * i.val + off]? = (negGadget p.length i)[off]? := by
  unfold negateProgram
  have hlen_le : (p.map (negateInstr p.length)).length ≤ p.length + 5 * i.val + off := by
    simp only [List.length_map]
    omega
  rw [List.getElem?_append_right hlen_le]
  have hsub : p.length + 5 * i.val + off - (p.map (negateInstr p.length)).length =
      5 * i.val + off := by
    simp only [List.length_map]
    omega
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
              cases o <;> simp [liftOp, Op.probes, Probe.writes, liftData]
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
  -- Phase 1: Lift the prefix run of `p` into `negateProgram p`.
  obtain ⟨t, m, hr, hh, rfl⟩ := h
  have hinit_eq : liftState (State.init input : State r) 0 = State.init input := by
    ext j
    · rfl
    · exact Fin.lastCases (by simp [liftState, liftData, State.init, Data.init])
        (fun _ => by simp [liftState, liftData, State.init, Data.init]) j
    · rfl
  have hr' : RunsInWriteSet w (negateProgram p) W (.init input) (liftState t 0) m :=
    hinit_eq ▸ runsInWriteSet_negateProgram hr
  -- Phase 2: Step through the 5-instruction negation gadget at `base = p.length + 5 * i`.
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
        rw [negateProgram_getElem?_lt p hpc_lt, hp]
        rfl
      let base := p.length + 5 * i.val
      have hg0 : (negateProgram p)[base]? = some (.op (.const (Fin.last r) 0)) := by
        simpa [negGadget] using negateProgram_gadget p i (off := 0) (by omega)
      have hg1 : (negateProgram p)[base + 1]? =
          some (.branch (.eq i.castSucc (Fin.last r)) (base + 3)) :=
        negateProgram_gadget p i (off := 1) (by omega)
      have hg2 : (negateProgram p)[base + 2]? = some (.halt (Fin.last r)) :=
        negateProgram_gadget p i (off := 2) (by omega)
      have hg3 : (negateProgram p)[base + 3]? = some (.op (.const (Fin.last r) 1)) :=
        negateProgram_gadget p i (off := 3) (by omega)
      have hg4 : (negateProgram p)[base + 4]? = some (.halt (Fin.last r)) :=
        negateProgram_gadget p i (off := 4) (by omega)
      let s₁ : State (r + 1) := ⟨base, liftData t.data 0⟩
      have hr₁ : RunsInWriteSet w (negateProgram p) W (.init input) s₁ (m + 1) :=
        .tail hr' (step_jump hjump_at) (by simp [probes, liftState, hjump_at, Probe.writes])
      let d₂ : Data (r + 1) := (liftData t.data 0).set (Fin.last r) 0
      let s₂ : State (r + 1) := ⟨base + 1, d₂⟩
      have hr₂ : RunsInWriteSet w (negateProgram p) W (.init input) s₂ (m + 2) :=
        .tail hr₁
          (step_op hg0 (by simp [Op.eval, Data.put_of_fits (fits_zero w), d₂, s₁]))
          (by simp [probes, s₁, hg0, Op.probes, Probe.writes])
      have hi_reg : d₂.regs i.castSucc = t.data.regs i := by
        simp [d₂, Data.set, liftData]
      have hout_reg : d₂.regs (Fin.last r) = 0 := by simp [d₂, Data.set]
      -- Phase 3: Branch on whether `t.data.regs i` is `0` or `1` and halt with `1 - v`.
      by_cases hv0 : t.data.regs i = 0
      · have hr₃ : RunsInWriteSet w (negateProgram p) W (.init input) ⟨base + 3, d₂⟩ (m + 3) :=
          .tail hr₂
            (by simpa [Next, s₂, Cond.Holds, hi_reg, hout_reg, hv0] using
              step_branch (w := w) (s := s₂) hg1)
            (by simp [probes, s₂, hg1, Probe.writes])
        let d₄ : Data (r + 1) := d₂.set (Fin.last r) 1
        have hr₄ : RunsInWriteSet w (negateProgram p) W (.init input) ⟨base + 4, d₄⟩ (m + 4) :=
          .tail hr₃
            (step_op hg3 (by simp [Op.eval, Data.put_of_fits hw1, d₄]))
            (by simp [probes, hg3, Op.probes, Probe.writes])
        have hhalt4 : step w (negateProgram p) ⟨base + 4, d₄⟩ = .halt (1 - t.data.regs i) := by
          simpa [d₄, Data.set, hv0] using step_halt (w := w) (s := ⟨base + 4, d₄⟩) hg4
        exact ⟨m + 5, by omega, ⟨base + 4, d₄⟩, m + 4, hr₄, hhalt4, rfl⟩
      · have hv1 : t.data.regs i = 1 := by omega
        have hr₃ : RunsInWriteSet w (negateProgram p) W (.init input) ⟨base + 2, d₂⟩ (m + 3) :=
          .tail hr₂
            (by simpa [Next, s₂, Cond.Holds, hi_reg, hout_reg, hv1] using
              step_branch (w := w) (s := s₂) hg1)
            (by simp [probes, s₂, hg1, Probe.writes])
        have hhalt3 : step w (negateProgram p) ⟨base + 2, d₂⟩ = .halt (1 - t.data.regs i) := by
          simpa [hout_reg, hv1] using step_halt (w := w) (s := ⟨base + 2, d₂⟩) hg2
        exact ⟨m + 4, by omega, ⟨base + 2, d₂⟩, m + 3, hr₃, hhalt3, rfl⟩
    | op o => cases ho : o.eval w t.data <;> simp [ho] at hh
    | _ => simp at hh

end NegateProgram

/-! ### 5. Structural closure properties of `RAMTISP` -/

section RAMTISPClosure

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
  exact ⟨v, n, W, hex, hn.trans (by nlinarith [ht (enc a).length]),
    hW.trans (by nlinarith [hs (enc a).length]), hv, hiff⟩

/-- `RAMTISP` is monotone in both time and space bounds. -/
theorem RAMTISP_mono {B : Basis} {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    RAMTISP B enc t₁ s₁ ⊆ RAMTISP B enc t₂ s₂ :=
  RAMTISP_mono_of_le_mul_add (C := 1)
    (fun n => by
      have := ht n
      omega)
    (fun n => by
      have := hs n
      omega)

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
  refine ⟨1 - v, n', W, hex', by nlinarith, by nlinarith, by omega, ?_⟩
  rw [Set.mem_compl_iff, ← hiff]
  omega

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
        have hle_r : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          norm_cast
          omega
        exact Real.rpow_le_rpow (by positivity) hle_r hδ.le
      calc _ ≤ K * ((n : ℝ) + 1) ^ δ := h1.trans (hK n)
        _ ≤ K * ((2 : ℝ) ^ δ * (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (K * (2 : ℝ) ^ δ) * (n : ℝ) ^ δ := by ring
    have hfl : (n : ℝ) ^ δ < (⌊(n : ℝ) ^ δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hC : K * (2 : ℝ) ^ δ ≤ C :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hfin : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤
        (C : ℝ) * (⌊(n : ℝ) ^ δ⌋₊ : ℝ) + (C : ℝ) := by
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) δ]
    exact_mod_cast hfin

end RAMTISPClosure

end Cslib.WordRAM
