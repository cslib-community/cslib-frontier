/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Basis
public import CslibFrontier.Computability.WordRAM.WordTape

/-!
# Decoupled tape-based word-RAM CPU

This module defines a flat word-RAM instruction set and semantics whose storage is an indexed
family of independent `Cslib.WordRAM.WordTape` banks governed by a capability signature
`Cslib.WordRAM.TapeSig`. CPU parameters (`Cslib.WordRAM.Tape.CPUModel`, bundling operation basis,
register word width, and register count) are separated from tape cell widths and frontiers.

Operations fault on out-of-bounds indices, undefined basis operations, empty-tape shrinks, and any
register load, store, frontier query, or width query whose value does not fit the destination word
width. Growth (`Instr.grow`) is verified demonically by `Cslib.WordRAM.Tape.DemonicHaltsPeak`,
requiring success for every word fitting the grown tape's cell width whenever the incremented
frontier fits the CPU word width. Random sampling (`Instr.rand`) has no deterministic or
demonic transition and faults under `stepWith`.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.Tape.CPUModel`: bundle of operation basis, CPU register word width, and register
  count.
* `Cslib.WordRAM.Tape.Op`, `Cslib.WordRAM.Tape.Instr`, `Cslib.WordRAM.Tape.Program`: flat data
  instructions, control instructions, and programs gated by a `TapeSig`.
* `Cslib.WordRAM.Tape.Data`, `Cslib.WordRAM.Tape.Data.Bounded`: register-file and tape-store state
  and word-width boundedness.
* `Cslib.WordRAM.Tape.State`, `Cslib.WordRAM.Tape.Outcome`: program counter paired with `Data` and
  single-step outcomes.
* `Cslib.WordRAM.Tape.Op.eval`, `Cslib.WordRAM.Tape.stepWith`: faulting data-instruction evaluator
  and single-step transition function parameterized by adversarial fill words for `Instr.grow`.
* `Cslib.WordRAM.Tape.DemonicHaltsPeak`, `Cslib.WordRAM.Tape.DemonicHalts`: big-step inductive
  demonic halting relation charging one step per executed instruction (including `halt`) and
  tracking per-tape peak frontiers.
* `Cslib.WordRAM.Tape.Instr.IsGrowFree`, `Cslib.WordRAM.Tape.Program.IsGrowFree`: syntactic absence
  predicates for `Instr.grow`.
* `Cslib.WordRAM.Tape.Op.weaken`, `Cslib.WordRAM.Tape.Instr.weaken`,
  `Cslib.WordRAM.Tape.Program.weaken`: capability weakening along `TapeSig.Le`.
* `Cslib.WordRAM.Tape.Op.mapOp`, `Cslib.WordRAM.Tape.Instr.mapOp`,
  `Cslib.WordRAM.Tape.Program.mapOp`: translation of basis operations along `Basis.Hom`.

## Main results

* `Cslib.WordRAM.Tape.Op.eval_bounded`, `Cslib.WordRAM.Tape.Op.eval_width_eq`,
  `Cslib.WordRAM.Tape.Op.eval_readOnly_eq`, `Cslib.WordRAM.Tape.Op.eval_frontier_le`,
  `Cslib.WordRAM.Tape.Op.eval_le_frontier_of_not_canShrink`: invariant and capability preservation
  for `Op.eval`.
* `Cslib.WordRAM.Tape.Op.eval_mapOp`: basis-homomorphism invariance of `Op.eval`.
* `Cslib.WordRAM.Tape.DemonicHaltsPeak.mono`, `Cslib.WordRAM.Tape.DemonicHaltsPeak.strengthen`:
  postcondition/budget monotonicity and inductive invariant strengthening.
* `Cslib.WordRAM.Tape.DemonicHaltsPeak.bounded`, `Cslib.WordRAM.Tape.DemonicHaltsPeak.width_eq`,
  `Cslib.WordRAM.Tape.DemonicHaltsPeak.readOnly_eq`,
  `Cslib.WordRAM.Tape.DemonicHaltsPeak.frontier_le_of_not_canGrow`,
  `Cslib.WordRAM.Tape.DemonicHaltsPeak.le_frontier_of_not_canShrink`,
  `Cslib.WordRAM.Tape.DemonicHaltsPeak.le_peak`: preservation of boundedness, cell widths,
  read-only tapes, frontier direction limits, and endpoint dominance by peak frontiers.
* `Cslib.WordRAM.Tape.DemonicHaltsPeak.weaken`, `Cslib.WordRAM.Tape.DemonicHaltsPeak.mapOp`:
  zero-overhead transport of demonic halting along `TapeSig.Le` and `Basis.Hom`.
* `Cslib.WordRAM.Tape.DemonicHaltsPeak.stepWith_cases`, `Cslib.WordRAM.Tape.stepWith_bounded`,
  `Cslib.WordRAM.Tape.stepWith_congr_fill`: single-step unfolding of `DemonicHaltsPeak` against
  `stepWith`, boundedness preservation, and fill independence on grow-free programs.
-/

public section

namespace Cslib.WordRAM.Tape

/-! ## CPU model and instructions -/

/-- Decoupled CPU parameters independent of tape signatures, cell widths, and frontiers. -/
structure CPUModel where
  /-- Operation basis evaluated by `Op.alu`. -/
  basis : Basis
  /-- Bit-width of each CPU register. -/
  wordWidth : ℕ
  /-- Number of CPU registers. -/
  regs : ℕ

/-- Flat data instructions over tape signature `σ`, operation basis `B`, and `r` registers. -/
inductive Op {ι : Type*} (σ : TapeSig ι) (B : Basis) (r : ℕ) where
  /-- Load the literal `v` into register `d`, faulting if `v` does not fit the CPU width. -/
  | const (d : Fin r) (v : ℕ)
  /-- Copy register `s` into register `d`. -/
  | copy (d s : Fin r)
  /-- Apply basis operation `f` to `args` and store the result in register `d`. -/
  | alu (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r)
  /-- Load cell `regs a` of tape `t` into register `d`, checking bounds and CPU width. -/
  | load (d : Fin r) (t : ι) (a : Fin r)
  /-- Store register `s` into cell `regs a` of writable tape `t`, checking bounds and tape
  width. -/
  | store (t : ι) (ht : (σ t).canWrite = true) (a s : Fin r)
  /-- Pop the last cell from shrinkable tape `t`, faulting when the tape is empty. -/
  | shrink (t : ι) (ht : (σ t).canShrink = true)
  /-- Write the allocated frontier of tape `t` into register `d`, checking CPU width. -/
  | tapeLen (d : Fin r) (t : ι)
  /-- Write the cell width of tape `t` into register `d`, checking CPU width. -/
  | tapeWidth (d : Fin r) (t : ι)

/-- Flat instructions over tape signature `σ`, operation basis `B`, and `r` registers. -/
inductive Instr {ι : Type*} (σ : TapeSig ι) (B : Basis) (r : ℕ) where
  /-- Execute data instruction `o` and advance the program counter by `1`. -/
  | op (o : Op σ B r)
  /-- Append one uninitialized fitting cell to growable tape `t` and write its index (the old
  frontier) into register `d`, faulting if `frontier + 1` does not fit the CPU width. -/
  | grow (d : Fin r) (t : ι) (ht : (σ t).canGrow = true)
  /-- Unconditionally jump to instruction index `target`. -/
  | jump (target : ℕ)
  /-- Jump to `target` if register condition `c` holds, otherwise advance by `1`. -/
  | branch (c : Cond r) (target : ℕ)
  /-- Halt execution, exposing the current `TapeStore` as the observable output. -/
  | halt
  /-- Sample uniformly into `dst` bounded by the value in register `src` under randomized
  semantics; faults under deterministic and demonic execution. -/
  | rand (dst src : Fin r)

/-- A flat tape-machine program indexed by the program counter. -/
abbrev Program {ι : Type*} (σ : TapeSig ι) (B : Basis) (r : ℕ) := List (Instr σ B r)

/-! ## Machine data, states, and outcomes -/

/-- Register file paired with an indexed store of word tapes. -/
@[ext]
structure Data (ι : Type*) (r : ℕ) where
  /-- Contents of the CPU registers. -/
  regs : Fin r → ℕ
  /-- Indexed family of word tapes. -/
  tapes : TapeStore ι

namespace Data

variable {ι : Type*} {r : ℕ}

/-- Initial machine data with all registers cleared to `0` and tape store `tapes`. -/
@[expose] def init (tapes : TapeStore ι) : Data ι r :=
  ⟨fun _ => 0, tapes⟩

/-- Replace register `i` with `v`, leaving all tapes unchanged. -/
@[expose] def set (x : Data ι r) (i : Fin r) (v : ℕ) : Data ι r :=
  ⟨Function.update x.regs i v, x.tapes⟩

/-- Replace tape `t` with `tape`, leaving all registers and other tapes unchanged. -/
@[expose] def setTape [DecidableEq ι] (x : Data ι r) (t : ι) (tape : WordTape) : Data ι r :=
  ⟨x.regs, Function.update x.tapes t tape⟩

/-- Store `v` into register `i` if it fits in `w` bits, and return `none` otherwise. -/
@[expose] def put (w : ℕ) (x : Data ι r) (i : Fin r) (v : ℕ) : Option (Data ι r) :=
  if Fits w v then some (x.set i v) else none

/-- Machine data is bounded at CPU width `w` when every register fits in `w` bits and every tape
in `tapes` satisfies `WordTape.Bounded`. -/
@[expose] def Bounded (w : ℕ) (x : Data ι r) : Prop :=
  (∀ i, Fits w (x.regs i)) ∧ x.tapes.Bounded

/-- `put` succeeds iff `v` fits in `w` bits and yields `x.set i v`. -/
theorem put_eq_some {w : ℕ} {x y : Data ι r} {i : Fin r} {v : ℕ} :
    x.put w i v = some y ↔ Fits w v ∧ x.set i v = y := by
  simp [put]

/-- Initializing machine data from a bounded tape store produces bounded data at any CPU width. -/
theorem bounded_init (w : ℕ) {tapes : TapeStore ι} (ht : tapes.Bounded) :
    (init (r := r) tapes).Bounded w :=
  ⟨fun _ => fits_zero w, ht⟩

end Data

/-- Execution state consisting of a program counter and machine data. -/
@[ext]
structure State (ι : Type*) (r : ℕ) where
  /-- Index of the next instruction to fetch. -/
  pc : ℕ
  /-- Current registers and tapes. -/
  data : Data ι r

/-- Initial execution state starting at instruction `0` with zeroed registers and `tapes`. -/
@[expose] def State.init {ι : Type*} {r : ℕ} (tapes : TapeStore ι) : State ι r :=
  ⟨0, .init tapes⟩

/-- Outcome of executing a single instruction under `stepWith`. -/
inductive Outcome (ι : Type*) (r : ℕ) where
  /-- Continue execution from state `s`. -/
  | next (s : State ι r)
  /-- Terminate normally with final tape store `tapes`. -/
  | halt (tapes : TapeStore ι)
  /-- Abort execution due to a fault. -/
  | fault

/-! ## Operational semantics -/

variable {ι : Type*} {σ σ₁ σ₂ : TapeSig ι} {B B' : Basis} {r : ℕ}

/-- Evaluate a single data instruction at CPU register width `w`, returning `none` on fault. -/
@[expose] def Op.eval [DecidableEq ι] (w : ℕ) : Op σ B r → Data ι r → Option (Data ι r)
  | .const d v, x => x.put w d v
  | .copy d s, x => some (x.set d (x.regs s))
  | .alu f d args, x => (B.interp w f (x.regs ∘ args)).bind (x.put w d)
  | .load d t a, x => ((x.tapes t).read? (x.regs a)).bind (x.put w d)
  | .store t _ a s, x => ((x.tapes t).write? (x.regs a) (x.regs s)).map (x.setTape t)
  | .shrink t _, x => (x.tapes t).pop?.map (x.setTape t)
  | .tapeLen d t, x => x.put w d (x.tapes t).frontier
  | .tapeWidth d t, x => x.put w d (x.tapes t).width

private theorem canWrite_of_canGrow {m : TapeMode} (h : m.canGrow = true) : m.canWrite = true := by
  cases m with
  | readOnly => cases h
  | readWrite _ => rfl

private theorem canWrite_of_canShrink {m : TapeMode} (h : m.canShrink = true) :
    m.canWrite = true := by
  cases m with
  | readOnly => cases h
  | readWrite _ => rfl

private theorem bounded_set {w : ℕ} {x : Data ι r} (hx : x.Bounded w) {i : Fin r} {v : ℕ}
    (hv : Fits w v) : (x.set i v).Bounded w := by
  refine ⟨fun j => ?_, hx.2⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa [Data.set] using hv
  · simpa [Data.set, Function.update_of_ne hji] using hx.1 j

private theorem bounded_setTape [DecidableEq ι] {w : ℕ} {x : Data ι r} (hx : x.Bounded w)
    {t : ι} {tape : WordTape} (ht : tape.Bounded) : (x.setTape t tape).Bounded w := by
  refine ⟨hx.1, fun i => ?_⟩
  rcases eq_or_ne i t with rfl | hit
  · simpa [Data.setTape] using ht
  · simpa [Data.setTape, Function.update_of_ne hit] using hx.2 i

private theorem bounded_put {w : ℕ} {x y : Data ι r} (hx : x.Bounded w) {i : Fin r} {v : ℕ}
    (h : x.put w i v = some y) : y.Bounded w := by
  obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
  exact bounded_set hx hv

private theorem eval_tape_step [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) (t : ι) :
    y.tapes t = x.tapes t ∨
      ((σ t).canWrite = true ∧ ∃ a v, (x.tapes t).write? a v = some (y.tapes t)) ∨
      ((σ t).canShrink = true ∧ (x.tapes t).pop? = some (y.tapes t)) := by
  cases o with
  | const d v | tapeLen d t' | tapeWidth d t' =>
    obtain ⟨-, rfl⟩ := Data.put_eq_some.mp h
    exact Or.inl rfl
  | copy d s =>
    cases h
    exact Or.inl rfl
  | alu | load =>
    obtain ⟨v, -, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Data.put_eq_some.mp hput
    exact Or.inl rfl
  | store t' ht' a s =>
    obtain ⟨tape, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases eq_or_ne t t' with rfl | hne
    · exact Or.inr (Or.inl ⟨ht', x.regs a, x.regs s, by simpa [Data.setTape] using hw⟩)
    · exact Or.inl (by simp [Data.setTape, Function.update_of_ne hne])
  | shrink t' ht' =>
    obtain ⟨tape, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases eq_or_ne t t' with rfl | hne
    · exact Or.inr (Or.inr ⟨ht', by simpa [Data.setTape] using hp⟩)
    · exact Or.inl (by simp [Data.setTape, Function.update_of_ne hne])

/-- A successful `Op.eval` preserves `Data.Bounded w`. -/
theorem Op.eval_bounded [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (hx : x.Bounded w) (h : o.eval w x = some y) : y.Bounded w := by
  cases o with
  | const | tapeLen | tapeWidth => exact bounded_put hx h
  | copy d s =>
    cases h
    exact bounded_set hx (hx.1 s)
  | alu | load =>
    obtain ⟨_, -, hput⟩ := Option.bind_eq_some_iff.mp h
    exact bounded_put hx hput
  | store t _ a s =>
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact bounded_setTape hx ((hx.2 t).write? hw)
  | shrink t _ =>
    obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact bounded_setTape hx ((hx.2 t).pop? hp)

/-- `Op.eval` preserves the cell width of every tape. -/
theorem Op.eval_width_eq [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) (t : ι) : (y.tapes t).width = (x.tapes t).width := by
  rcases eval_tape_step h t with heq | ⟨-, _, _, hw⟩ | ⟨-, hp⟩
  · rw [heq]
  · obtain ⟨-, -, hw'⟩ := WordTape.write?_eq_some.mp hw
    rw [← hw']
  · obtain ⟨-, hp'⟩ := WordTape.pop?_eq_some.mp hp
    rw [← hp']

/-- `Op.eval` leaves every read-only tape unchanged. -/
theorem Op.eval_readOnly_eq [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) {t : ι} (hro : (σ t).canWrite = false) :
    y.tapes t = x.tapes t := by
  rcases eval_tape_step h t with heq | ⟨hw, -⟩ | ⟨hs, -⟩
  · exact heq
  · exact absurd hw (by simp [hro])
  · exact absurd (canWrite_of_canShrink hs) (by simp [hro])

/-- No data instruction increases any tape's frontier. -/
theorem Op.eval_frontier_le [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) (t : ι) : (y.tapes t).frontier ≤ (x.tapes t).frontier := by
  rcases eval_tape_step h t with heq | ⟨-, _, _, hw⟩ | ⟨-, hp⟩
  · rw [heq]
  · obtain ⟨-, -, hw'⟩ := WordTape.write?_eq_some.mp hw
    rw [← hw']
  · obtain ⟨-, hp'⟩ := WordTape.pop?_eq_some.mp hp
    rw [← hp']
    exact Nat.sub_le _ _

/-- `Op.eval` never shrinks a tape whose mode disallows shrinking. -/
theorem Op.eval_le_frontier_of_not_canShrink [DecidableEq ι] {w : ℕ} {o : Op σ B r}
    {x y : Data ι r} (h : o.eval w x = some y) {t : ι} (hns : (σ t).canShrink = false) :
    (x.tapes t).frontier ≤ (y.tapes t).frontier := by
  rcases eval_tape_step h t with heq | ⟨-, _, _, hw⟩ | ⟨hs, -⟩
  · rw [heq]
  · obtain ⟨-, -, hw'⟩ := WordTape.write?_eq_some.mp hw
    rw [← hw']
  · exact absurd hs (by simp [hns])

/-- Execute one instruction of `p` at CPU width `w`, initializing a cell allocated by `Instr.grow`
on tape `t` with `fill t % 2 ^ width`. -/
@[expose] def stepWith [DecidableEq ι] (w : ℕ) (fill : ι → ℕ)
    (p : Program σ B r) (s : State ι r) : Outcome ι r :=
  match p[s.pc]? with
  | none => .fault
  | some (.op o) =>
    match o.eval w s.data with
    | some x => .next ⟨s.pc + 1, x⟩
    | none => .fault
  | some (.grow d t _) =>
    let tape := s.data.tapes t
    if Fits w (tape.frontier + 1) then
      let v := fill t % 2 ^ tape.width
      let t' : WordTape :=
        ⟨tape.width, tape.frontier + 1, Function.update tape.mem tape.frontier v⟩
      .next ⟨s.pc + 1, (s.data.setTape t t').set d tape.frontier⟩
    else
      .fault
  | some (.jump target) => .next ⟨target, s.data⟩
  | some (.branch c target) =>
    .next ⟨if c.Holds ⟨s.data.regs, fun _ => 0⟩ then target else s.pc + 1, s.data⟩
  | some .halt => .halt s.data.tapes
  | some (.rand _ _) => .fault

/-- Big-step demonic halting with per-tape peak frontier tracking. Every executed instruction,
including `halt`, consumes `1` step from `bound`. On `Instr.grow`, the incremented frontier must
fit in `w` bits and execution must succeed for every fitting fill word `v`. -/
inductive DemonicHaltsPeak [DecidableEq ι] (w : ℕ) (p : Program σ B r) :
    State ι r → (TapeStore ι → (ι → ℕ) → Prop) → ℕ → Prop where
  /-- Halt within any nonzero step budget `bound + 1`, recording each tape's current frontier as its
  peak. -/
  | halt {s : State ι r} {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some .halt →
      post s.data.tapes (fun t => (s.data.tapes t).frontier) →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Execute data instruction `o` and fold the pre-step frontiers into the peak function. -/
  | op {s : State ι r} {o : Op σ B r} {x : Data ι r}
      {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.op o) →
      o.eval w s.data = some x →
      DemonicHaltsPeak w p ⟨s.pc + 1, x⟩
        (fun fin peak => post fin (fun t => max (s.data.tapes t).frontier (peak t))) bound →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Grow tape `t` by one cell, branching universally over every fitting initial value `v`. -/
  | grow {s : State ι r} {d : Fin r} {t : ι} {ht : (σ t).canGrow = true}
      {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.grow d t ht) →
      Fits w ((s.data.tapes t).frontier + 1) →
      (∀ v t', (s.data.tapes t).push? v = some t' →
        DemonicHaltsPeak w p ⟨s.pc + 1, (s.data.setTape t t').set d (s.data.tapes t).frontier⟩
          (fun fin peak => post fin (fun i => max (s.data.tapes i).frontier (peak i))) bound) →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Jump unconditionally to `target`. -/
  | jump {s : State ι r} {target : ℕ}
      {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.jump target) →
      DemonicHaltsPeak w p ⟨target, s.data⟩ post bound →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Branch to `target` when `c` holds of the current registers, otherwise step to `s.pc + 1`. -/
  | branch {s : State ι r} {c : Cond r} {target : ℕ}
      {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.branch c target) →
      DemonicHaltsPeak w p
        ⟨if c.Holds ⟨s.data.regs, fun _ => 0⟩ then target else s.pc + 1, s.data⟩
        post bound →
      DemonicHaltsPeak w p s post (bound + 1)

/-- Big-step demonic halting ignoring the per-tape peak frontier trace. -/
abbrev DemonicHalts [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (post : TapeStore ι → Prop) (bound : ℕ) : Prop :=
  DemonicHaltsPeak w p s (fun fin _ => post fin) bound

/-! ## Syntactic predicates and program translations -/

/-- An instruction is `grow`-free when it is not `Instr.grow`. -/
@[expose] def Instr.IsGrowFree : Instr σ B r → Prop
  | .grow .. => False
  | _ => True

/-- Decidability of `Instr.IsGrowFree`. -/
instance (i : Instr σ B r) : Decidable i.IsGrowFree :=
  match i with
  | .grow .. => isFalse id
  | .op _ | .jump _ | .branch _ _ | .halt | .rand _ _ => isTrue trivial

/-- A program is `grow`-free when none of its instructions is `Instr.grow`. -/
@[expose] def Program.IsGrowFree (p : Program σ B r) : Prop :=
  ∀ i ∈ p, i.IsGrowFree

/-- Decidability of `Program.IsGrowFree`. -/
instance (p : Program σ B r) : Decidable p.IsGrowFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsGrowFree))

/-- Coerce a data instruction along a pointwise inclusion of tape capabilities. -/
@[expose] def Op.weaken (hσ : σ₁.Le σ₂) : Op σ₁ B r → Op σ₂ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d t a => .load d t a
  | .store t ht a s =>
    let ⟨hwrite, _, _⟩ := hσ t
    .store t (hwrite ht) a s
  | .shrink t ht =>
    let ⟨_, _, hshrink⟩ := hσ t
    .shrink t (hshrink ht)
  | .tapeLen d t => .tapeLen d t
  | .tapeWidth d t => .tapeWidth d t

/-- Coerce an instruction along a pointwise inclusion of tape capabilities. -/
@[expose] def Instr.weaken (hσ : σ₁.Le σ₂) : Instr σ₁ B r → Instr σ₂ B r
  | .op o => .op (o.weaken hσ)
  | .grow d t ht =>
    let ⟨_, hgrow, _⟩ := hσ t
    .grow d t (hgrow ht)
  | .jump target => .jump target
  | .branch c target => .branch c target
  | .halt => .halt
  | .rand dst src => .rand dst src

/-- Coerce every instruction of a program along a pointwise inclusion of tape capabilities. -/
@[expose] def Program.weaken (hσ : σ₁.Le σ₂) (p : Program σ₁ B r) : Program σ₂ B r :=
  p.map (Instr.weaken hσ)

/-- Weakening a data instruction's tape signature does not change `Op.eval`. -/
@[simp]
theorem Op.eval_weaken [DecidableEq ι] (hσ : σ₁.Le σ₂) (w : ℕ) (o : Op σ₁ B r) (x : Data ι r) :
    (o.weaken hσ).eval w x = o.eval w x := by
  cases o <;> rfl

/-- Translate the basis operation symbol inside a data instruction along `φ`. -/
@[expose] def Op.mapOp (φ : B.Hom B') : Op σ B r → Op σ B' r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu (φ.map f) d fun a => args (Fin.cast (φ.arity_map f) a)
  | .load d t a => .load d t a
  | .store t ht a s => .store t ht a s
  | .shrink t ht => .shrink t ht
  | .tapeLen d t => .tapeLen d t
  | .tapeWidth d t => .tapeWidth d t

/-- Translate an instruction's basis operations along `φ`. -/
@[expose] def Instr.mapOp (φ : B.Hom B') : Instr σ B r → Instr σ B' r
  | .op o => .op (o.mapOp φ)
  | .grow d t ht => .grow d t ht
  | .jump target => .jump target
  | .branch c target => .branch c target
  | .halt => .halt
  | .rand dst src => .rand dst src

/-- Translate every instruction of a program along basis homomorphism `φ`. -/
@[expose] def Program.mapOp (φ : B.Hom B') (p : Program σ B r) : Program σ B' r :=
  p.map (Instr.mapOp φ)

/-- Translating a data instruction along a basis homomorphism preserves `Op.eval`. -/
@[simp]
theorem Op.eval_mapOp [DecidableEq ι] (φ : B.Hom B') (w : ℕ) (o : Op σ B r) (x : Data ι r) :
    (o.mapOp φ).eval w x = o.eval w x := by
  cases o with
  | alu f d args =>
    change (B'.interp w (φ.map f) fun a => (x.regs ∘ args) (Fin.cast (φ.arity_map f) a)).bind _ = _
    rw [φ.interp_map]
    rfl
  | const | copy | load | store | shrink | tapeLen | tapeWidth => rfl

/-! ## Core execution theorems -/

/-- Weaken the postcondition and enlarge the step bound of a `DemonicHaltsPeak` derivation. -/
theorem DemonicHaltsPeak.mono [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post₁ post₂ : TapeStore ι → (ι → ℕ) → Prop} {b₁ b₂ : ℕ}
    (h : DemonicHaltsPeak w p s post₁ b₁)
    (hpost : ∀ fin peak, post₁ fin peak → post₂ fin peak) (hb : b₁ ≤ b₂) :
    DemonicHaltsPeak w p s post₂ b₂ := by
  induction h generalizing post₂ b₂ with
  | halt hpc hp =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .halt hpc (hpost _ _ hp)
  | op hpc heval _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .op hpc heval (ih (fun _ _ hp => hpost _ _ hp) (Nat.le_of_succ_le_succ hb))
  | grow hpc hfit _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ =>
      exact .grow hpc hfit fun v t' hpush =>
        ih v t' hpush (fun _ _ hp => hpost _ _ hp) (Nat.le_of_succ_le_succ hb)
  | jump hpc _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .jump hpc (ih hpost (Nat.le_of_succ_le_succ hb))
  | branch hpc _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .branch hpc (ih hpost (Nat.le_of_succ_le_succ hb))

/-- Conjoin any backward-preserved invariant `inv` onto the postcondition of `DemonicHaltsPeak`. -/
theorem DemonicHaltsPeak.strengthen [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    {inv : Data ι r → TapeStore ι → (ι → ℕ) → Prop}
    (hhalt : ∀ x, inv x x.tapes (fun t => (x.tapes t).frontier))
    (hop : ∀ {o : Op σ B r} {x y fin peak}, o.eval w x = some y →
      inv y fin peak → inv x fin (fun t => max (x.tapes t).frontier (peak t)))
    (hgrow : ∀ {d : Fin r} {t : ι} {x : Data ι r} {v : ℕ} {t' : WordTape} {fin peak},
      (σ t).canGrow = true →
      Fits w ((x.tapes t).frontier + 1) →
      (x.tapes t).push? v = some t' →
      inv ((x.setTape t t').set d (x.tapes t).frontier) fin peak →
      inv x fin (fun i => max (x.tapes i).frontier (peak i)))
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s (fun fin peak => post fin peak ∧ inv s.data fin peak) bound := by
  induction h with
  | halt hpc hp => exact .halt hpc ⟨hp, hhalt _⟩
  | op hpc heval _ ih =>
    exact .op hpc heval (ih.mono (fun _ _ ⟨hp, hi⟩ => ⟨hp, hop heval hi⟩) le_rfl)
  | @grow _ _ _ ht _ _ hpc hfit _ ih =>
    exact .grow hpc hfit fun v t' hpush =>
      (ih v t' hpush).mono (fun _ _ ⟨hp, hi⟩ => ⟨hp, hgrow ht hfit hpush hi⟩) le_rfl
  | jump hpc _ ih => exact .jump hpc ih
  | branch hpc _ ih => exact .branch hpc ih

/-- Starting from a bounded tape store, demonic halting ends in a bounded tape store. -/
theorem DemonicHaltsPeak.bounded [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (ht : s.data.tapes.Bounded) (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s (fun fin peak => post fin peak ∧ fin.Bounded) bound := by
  refine (h.strengthen (inv := fun x fin _ => x.tapes.Bounded → fin.Bounded)
    (fun _ hbt => hbt) (fun heval ih hbt => ih fun i => ?_)
    (fun {_ t _ _ _ _ _} _ _ hpush ih hbt => ih fun i => ?_)).mono
    (fun _ _ ⟨hp, hi⟩ => ⟨hp, hi ht⟩) le_rfl
  · rcases eval_tape_step heval i with heq | ⟨-, _, _, hw⟩ | ⟨-, hp⟩
    · exact heq ▸ hbt i
    · exact (hbt i).write? hw
    · exact (hbt i).pop? hp
  · rcases eq_or_ne i t with rfl | hit
    · simpa [Data.set, Data.setTape] using (hbt i).push? hpush
    · simpa [Data.set, Data.setTape, Function.update_of_ne hit] using hbt i

/-- Every tape retains its initial cell width across a halting execution. -/
theorem DemonicHaltsPeak.width_eq [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧ ∀ t, (fin t).width = (s.data.tapes t).width) bound := by
  refine h.strengthen (inv := fun x fin _ => ∀ t, (fin t).width = (x.tapes t).width)
    (fun _ _ => rfl) (fun heval ih t => (ih t).trans (Op.eval_width_eq heval t))
    (fun {d t x v t' _ _} _ _ hpush ih i => ?_)
  rcases eq_or_ne i t with rfl | hit
  · obtain ⟨-, rfl⟩ := WordTape.push?_eq_some.mp hpush
    simpa [Data.set, Data.setTape] using ih i
  · simpa [Data.set, Data.setTape, Function.update_of_ne hit] using ih i

/-- Every read-only tape is untouched across a halting execution. -/
theorem DemonicHaltsPeak.readOnly_eq [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧ ∀ t, (σ t).canWrite = false → fin t = s.data.tapes t)
      bound := by
  refine h.strengthen (inv := fun x fin _ => ∀ t, (σ t).canWrite = false → fin t = x.tapes t)
    (fun _ _ _ => rfl)
    (fun heval ih t hro => (ih t hro).trans (Op.eval_readOnly_eq heval hro))
    (fun {d t x v t' _ _} ht _ _ ih i hro => ?_)
  rcases eq_or_ne i t with rfl | hit
  · exact absurd (canWrite_of_canGrow ht) (by simp [hro])
  · simpa [Data.set, Data.setTape, Function.update_of_ne hit] using ih i hro

/-- Every tape lacking grow permission ends with frontier at most its initial frontier and keeps its
initial frontier as its peak across a halting execution. -/
theorem DemonicHaltsPeak.frontier_le_of_not_canGrow [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧
        ∀ t, (σ t).canGrow = false →
          (fin t).frontier ≤ (s.data.tapes t).frontier ∧ peak t = (s.data.tapes t).frontier)
      bound := by
  refine h.strengthen
    (inv := fun x fin peak => ∀ t, (σ t).canGrow = false →
      (fin t).frontier ≤ (x.tapes t).frontier ∧ peak t = (x.tapes t).frontier)
    (fun _ _ _ => ⟨le_rfl, rfl⟩)
    (fun heval ih t hng =>
      let hle := Op.eval_frontier_le heval t
      let ⟨hfin, hpeak⟩ := ih t hng
      ⟨hfin.trans hle, Nat.max_eq_left (hpeak.le.trans hle)⟩)
    (fun {d t x v t' _ _} ht _ _ ih i hng => ?_)
  rcases eq_or_ne i t with rfl | hit
  · exact absurd ht (by simp [hng])
  · obtain ⟨hfin, hpeak⟩ := ih i hng
    simp only [Data.set, Data.setTape, Function.update_of_ne hit] at hfin hpeak
    exact ⟨hfin, Nat.max_eq_left hpeak.le⟩

/-- No tape lacking shrink permission ends with a smaller frontier than it started with. -/
theorem DemonicHaltsPeak.le_frontier_of_not_canShrink [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧
        ∀ t, (σ t).canShrink = false → (s.data.tapes t).frontier ≤ (fin t).frontier) bound := by
  refine h.strengthen
    (inv := fun x fin _ => ∀ t, (σ t).canShrink = false → (x.tapes t).frontier ≤ (fin t).frontier)
    (fun _ _ _ => le_rfl)
    (fun heval ih t hns => (Op.eval_le_frontier_of_not_canShrink heval hns).trans (ih t hns))
    (fun {d t x v t' _ _} _ _ hpush ih i hns => ?_)
  rcases eq_or_ne i t with rfl | hit
  · obtain ⟨-, rfl⟩ := WordTape.push?_eq_some.mp hpush
    exact (Nat.le_succ _).trans (by simpa [Data.set, Data.setTape] using ih i hns)
  · simpa [Data.set, Data.setTape, Function.update_of_ne hit] using ih i hns

/-- Each tape's recorded peak frontier bounds both its initial frontier and its halting frontier. -/
theorem DemonicHaltsPeak.le_peak [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧
        ∀ t, (s.data.tapes t).frontier ≤ peak t ∧ (fin t).frontier ≤ peak t) bound :=
  h.strengthen
    (inv := fun x fin peak => ∀ t, (x.tapes t).frontier ≤ peak t ∧ (fin t).frontier ≤ peak t)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ ih t => ⟨Nat.le_max_left _ _, (ih t).2.trans (Nat.le_max_right _ _)⟩)
    (fun _ _ _ ih i => ⟨Nat.le_max_left _ _, (ih i).2.trans (Nat.le_max_right _ _)⟩)

/-- Weakening a program's tape signature preserves `DemonicHaltsPeak` with zero step overhead. -/
theorem DemonicHaltsPeak.weaken [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (hσ : σ₁.Le σ₂) (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w (p.weaken hσ) s post bound := by
  induction h with
  | halt hpc hp => exact .halt (by simp [Program.weaken, hpc, Instr.weaken]) hp
  | @op _ o _ _ _ hpc heval _ ih =>
    exact .op (o := o.weaken hσ) (by simp [Program.weaken, hpc, Instr.weaken])
      (by simpa using heval) ih
  | @grow _ _ t ht _ _ hpc hfit _ ih =>
    let ⟨_, hgrow, _⟩ := hσ t
    exact .grow (ht := hgrow ht) (by simp [Program.weaken, hpc, Instr.weaken]) hfit ih
  | jump hpc _ ih => exact .jump (by simp [Program.weaken, hpc, Instr.weaken]) ih
  | branch hpc _ ih => exact .branch (by simp [Program.weaken, hpc, Instr.weaken]) ih

/-- Translating a program along a basis homomorphism preserves `DemonicHaltsPeak` with zero step
overhead. -/
theorem DemonicHaltsPeak.mapOp [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (φ : B.Hom B') (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w (p.mapOp φ) s post bound := by
  induction h with
  | halt hpc hp => exact .halt (by simp [Program.mapOp, hpc, Instr.mapOp]) hp
  | @op _ o _ _ _ hpc heval _ ih =>
    exact .op (o := o.mapOp φ) (by simp [Program.mapOp, hpc, Instr.mapOp])
      (by simpa using heval) ih
  | @grow _ _ _ ht _ _ hpc hfit _ ih =>
    exact .grow (ht := ht) (by simp [Program.mapOp, hpc, Instr.mapOp]) hfit ih
  | jump hpc _ ih => exact .jump (by simp [Program.mapOp, hpc, Instr.mapOp]) ih
  | branch hpc _ ih => exact .branch (by simp [Program.mapOp, hpc, Instr.mapOp]) ih

/-- Unfold one step of `DemonicHaltsPeak` against `stepWith` for any fill function `fill`. -/
theorem DemonicHaltsPeak.stepWith_cases [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {post : TapeStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post (bound + 1)) (fill : ι → ℕ) :
    (stepWith w fill p s = .halt s.data.tapes ∧
      post s.data.tapes (fun t => (s.data.tapes t).frontier)) ∨
    ∃ s', stepWith w fill p s = .next s' ∧
      DemonicHaltsPeak w p s'
        (fun fin peak => post fin (fun t => max (s.data.tapes t).frontier (peak t))) bound := by
  cases h with
  | halt hpc hp => exact Or.inl ⟨by simp [stepWith, hpc], hp⟩
  | op hpc heval hnext => exact Or.inr ⟨_, by simp [stepWith, hpc, heval], hnext⟩
  | @grow _ d t _ _ _ hpc hfit hnext =>
    let tape := s.data.tapes t
    let v := fill t % 2 ^ tape.width
    let t' : WordTape :=
      ⟨tape.width, tape.frontier + 1, Function.update tape.mem tape.frontier v⟩
    have hpush : tape.push? v = some t' :=
      WordTape.push?_eq_some.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩
    exact Or.inr ⟨_, by simp [stepWith, hpc, hfit, tape, v, t'], hnext v t' hpush⟩
  | jump hpc hnext | branch hpc hnext =>
    refine Or.inr ⟨_, by simp [stepWith, hpc], hnext.le_peak.mono ?_ le_rfl⟩
    intro fin peak ⟨hp, hle⟩
    have hmax : (fun t => max (s.data.tapes t).frontier (peak t)) = peak :=
      funext fun t => Nat.max_eq_right (hle t).1
    rwa [hmax]

/-- A continuing `stepWith` transition preserves `Data.Bounded w`. -/
theorem stepWith_bounded [DecidableEq ι] {w : ℕ} {fill : ι → ℕ} {p : Program σ B r}
    {s s' : State ι r} (hx : s.data.Bounded w) (h : stepWith w fill p s = .next s') :
    s'.data.Bounded w := by
  unfold stepWith at h
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at h
  | some instr =>
    rw [hpc] at h
    cases instr with
    | op o =>
      dsimp only at h
      cases heval : o.eval w s.data with
      | none => simp [heval] at h
      | some x =>
        rw [heval] at h
        cases h
        exact Op.eval_bounded hx heval
    | grow d t ht =>
      dsimp only at h
      split at h
      · rename_i hfit
        cases h
        exact bounded_set
          (bounded_setTape hx ((hx.2 t).push?
            (WordTape.push?_eq_some.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩)))
          (hfit.of_le (Nat.le_succ _))
      · cases h
    | jump _ | branch _ _ =>
      cases h
      exact hx
    | halt | rand _ _ => cases h

/-- On a grow-free program, `stepWith` is independent of the adversarial fill function. -/
theorem stepWith_congr_fill [DecidableEq ι] {w : ℕ} (fill₁ fill₂ : ι → ℕ)
    {p : Program σ B r} (hg : p.IsGrowFree) (s : State ι r) :
    stepWith w fill₁ p s = stepWith w fill₂ p s := by
  unfold stepWith
  cases hpc : p[s.pc]? with
  | none => rfl
  | some instr =>
    cases instr with
    | grow => exact (hg _ (List.mem_of_getElem? hpc)).elim
    | op _ | jump _ | branch _ _ | halt | rand _ _ => rfl

end Cslib.WordRAM.Tape

end
