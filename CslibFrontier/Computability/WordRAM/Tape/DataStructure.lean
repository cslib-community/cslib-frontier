/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Tape.Randomized

/-!
# Standalone multi-tape and three-tape data-structure contracts

This module defines a CPU-independent relational specification for persistent-state tape-based word
RAM data structures (`Cslib.WordRAM.Tape.MultiTapeDSSpec`) indexed by disjoint persistent `state`,
read-only `input`, and writable `output` tape banks (`Cslib.WordRAM.Tape.DSPort`). Deterministic
single-operation realization (`Cslib.WordRAM.Tape.DataStructureImpl`), uniform realization with
input admissibility (`Cslib.WordRAM.Tape.UniformDataStructureSolves`), and randomized realization
(`Cslib.WordRAM.Tape.RandDataStructureImpl`) delegate directly to
`Cslib.WordRAM.Tape.Program.SolvesAt`, `Cslib.WordRAM.Tape.UniformSolves`, and
`Cslib.WordRAM.Tape.Program.SolvesRandAt` via `Cslib.WordRAM.Tape.MultiTapeDSSpec.toProblemSpec`.

All non-randomized definitions and theorems live in a universe-polymorphic section over
`ι_s ι_i ι_o : Type*`. The randomized section (`RandDataStructureImpl`, `DataStructureImpl.toRand`,
and `RandDataStructureImpl.weakenState`) pins `ι_s`, `ι_i`, and `ι_o` to `Type` because
`Cslib.WordRAM.Tape.stepRand` and `Cslib.WordRAM.Tape.Program.SolvesRandAt` pin the tape index type
to `Type`.

The primary ergonomic surface is the zero-overhead three-tape specialization
(`Cslib.WordRAM.Tape.ThreeTapePort`, `Cslib.WordRAM.Tape.ThreeTapeSig`,
`Cslib.WordRAM.Tape.threeTapeStore`, and `Cslib.WordRAM.Tape.threeTapeSpec`), defined directly as
`DSPort Unit Unit Unit` so every multi-tape lemma applies without conversion.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec` and `Cslib.WordRAM.Resizable`.

## Main definitions

* `Cslib.WordRAM.Tape.DSPort`, `Cslib.WordRAM.Tape.dsSig`: disjoint persistent state, read-only
  input, and writable output port indices and capability signature.
* `Cslib.WordRAM.Tape.packDSStore`, `Cslib.WordRAM.Tape.dsState`, `Cslib.WordRAM.Tape.dsInput`,
  `Cslib.WordRAM.Tape.dsOutput`: store assembly and bank projections for `DSPort`.
* `Cslib.WordRAM.Tape.MultiTapeDSSpec`, `Cslib.WordRAM.Tape.MultiTapeDSSpec.toProblemSpec`:
  CPU-independent persistent-state data-structure specification and translation into `ProblemSpec`.
* `Cslib.WordRAM.Tape.MultiTapeDSSpec.CallsValid`, `Cslib.WordRAM.Tape.MultiTapeDSSpec.TracePost`,
  `Cslib.WordRAM.Tape.DemonicRunSeq`: sequential operation admissibility, relational trace
  postcondition, and chained demonic execution across a finite list of calls.
* `Cslib.WordRAM.Tape.DataStructureImpl`, `Cslib.WordRAM.Tape.UniformDataStructureSolves`:
  fixed-width and uniform deterministic data-structure realizations reusing `Program.SolvesAt` and
  `UniformSolves`.
* `Cslib.WordRAM.Tape.RandDataStructureImpl`: randomized data-structure realization reusing
  `Program.SolvesRandAt`.
* `Cslib.WordRAM.Tape.DataStructureImpl.weakenState`,
  `Cslib.WordRAM.Tape.RandDataStructureImpl.weakenState`,
  `Cslib.WordRAM.Tape.DataStructureImpl.toRand`: zero-copy state-capability transports and embedding
  of deterministic implementations into randomized ones.
* `Cslib.WordRAM.Tape.ThreeTapePort`, `Cslib.WordRAM.Tape.ThreeTapeSig`,
  `Cslib.WordRAM.Tape.threeTapeStore`, `Cslib.WordRAM.Tape.threeTapeSpec`: zero-conversion
  three-tape wrapper supporting static read-only, fixed mutable, and resizable mutable state tapes.

## Main results

* `Cslib.WordRAM.Tape.DemonicRunSeq.mono`: postcondition and step-budget monotonicity for chained
  demonic execution.
* `Cslib.WordRAM.Tape.DataStructureImpl.runSeq`: multi-operation soundness showing any finite valid
  call sequence starting from a bounded state satisfying `impl.inv` preserves `inv` and
  `TapeStore.Bounded` and satisfies `TracePost`.
* `Cslib.WordRAM.Tape.UniformDataStructureSolves.weakenState`: zero-copy transport of uniform
  deterministic implementations along state-tape capability weakening `TapeSig.Le`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.Tape

/-! ## Multi-tape persistent-state specifications -/

section Poly

variable {ι_s ι_i ι_o : Type*} {σ_s σ_s₁ σ_s₂ : TapeSig ι_s} {σ_o : ι_o → ResizeMode}
variable {B : Basis} {r w : ℕ}

/-- Port index partitioning a data-structure tape store into persistent `state`, read-only `input`,
and writable `output` tape banks. -/
inductive DSPort (ι_s ι_i ι_o : Type*) where
  /-- Persistent state tape index. -/
  | state (t : ι_s)
  /-- Read-only per-operation input tape index. -/
  | input (t : ι_i)
  /-- Writable per-operation output tape index. -/
  | output (t : ι_o)
  deriving DecidableEq

/-- Tape capability signature assigning `σ_s` to state ports, `.readOnly` to input ports, and
`.readWrite (σ_o t)` to output ports. -/
@[expose] def dsSig (σ_s : TapeSig ι_s) (ι_i : Type*) (σ_o : ι_o → ResizeMode) :
    TapeSig (DSPort ι_s ι_i ι_o)
  | .state t => σ_s t
  | .input _ => .readOnly
  | .output t => .readWrite (σ_o t)

/-- Combine separate state, input, and output tape stores into a single `DSPort` tape store. -/
@[expose] def packDSStore (st : TapeStore ι_s) (inp : TapeStore ι_i) (out : TapeStore ι_o) :
    TapeStore (DSPort ι_s ι_i ι_o)
  | .state t => st t
  | .input t => inp t
  | .output t => out t

/-- Project the persistent state bank from a `DSPort` tape store. -/
@[expose] def dsState (s : TapeStore (DSPort ι_s ι_i ι_o)) : TapeStore ι_s :=
  fun t => s (.state t)

/-- Project the per-operation input bank from a `DSPort` tape store. -/
@[expose] def dsInput (s : TapeStore (DSPort ι_s ι_i ι_o)) : TapeStore ι_i :=
  fun t => s (.input t)

/-- Project the per-operation output bank from a `DSPort` tape store. -/
@[expose] def dsOutput (s : TapeStore (DSPort ι_s ι_i ι_o)) : TapeStore ι_o :=
  fun t => s (.output t)

/-- Reading the state bank of a packed store recovers the original state bank. -/
@[simp] theorem dsState_packDSStore (st : TapeStore ι_s) (inp : TapeStore ι_i)
    (out : TapeStore ι_o) : dsState (packDSStore st inp out) = st := rfl

/-- Reading the input bank of a packed store recovers the original input bank. -/
@[simp] theorem dsInput_packDSStore (st : TapeStore ι_s) (inp : TapeStore ι_i)
    (out : TapeStore ι_o) : dsInput (packDSStore st inp out) = inp := rfl

/-- Reading the output bank of a packed store recovers the original output bank. -/
@[simp] theorem dsOutput_packDSStore (st : TapeStore ι_s) (inp : TapeStore ι_i)
    (out : TapeStore ι_o) : dsOutput (packDSStore st inp out) = out := rfl

/-- A packed `DSPort` store is bounded iff each of its three tape banks is bounded. -/
@[simp] theorem packDSStore_bounded_iff {st : TapeStore ι_s} {inp : TapeStore ι_i}
    {out : TapeStore ι_o} :
    (packDSStore st inp out).Bounded ↔ st.Bounded ∧ inp.Bounded ∧ out.Bounded := by
  refine ⟨fun h => ⟨fun t => h (.state t), fun t => h (.input t), fun t => h (.output t)⟩,
    fun ⟨hs, hi, ho⟩ p => ?_⟩
  cases p with
  | state t => exact hs t
  | input t => exact hi t
  | output t => exact ho t

/-- Lift a pointwise capability inclusion on persistent state tapes to `dsSig`. -/
theorem dsSig_le_of_state (ι_i : Type*) (σ_o : ι_o → ResizeMode) (hσ : σ_s₁.Le σ_s₂) :
    (dsSig σ_s₁ ι_i σ_o).Le (dsSig σ_s₂ ι_i σ_o)
  | .state t => hσ t
  | .input _ => TapeMode.Le.refl _
  | .output _ => TapeMode.Le.refl _

/-- CPU-independent relational specification for a multi-tape persistent-state data structure with
state signature `σ_s`, read-only input bank `ι_i`, and writable output resize policies `σ_o`. -/
structure MultiTapeDSSpec {ι_s ι_o : Type*} (σ_s : TapeSig ι_s) (ι_i : Type*)
    (σ_o : ι_o → ResizeMode) where
  /-- Predicate characterizing valid initial persistent state stores. -/
  initPre : TapeStore ι_s → Prop
  /-- Precondition for executing one operation on `(state, input, output)`. -/
  opPre : TapeStore ι_s → TapeStore ι_i → TapeStore ι_o → Prop
  /-- Postcondition relating `(state, input, output)` before a call to `(state', output')` after. -/
  opPost : TapeStore ι_s → TapeStore ι_i → TapeStore ι_o → TapeStore ι_s → TapeStore ι_o → Prop

namespace MultiTapeDSSpec

/-- Convert `spec` augmented by a preserved state representation invariant `inv` into a single-call
`ProblemSpec` over `dsSig σ_s ι_i σ_o`. -/
@[expose] def toProblemSpec (spec : MultiTapeDSSpec σ_s ι_i σ_o)
    (inv : TapeStore ι_s → Prop) : ProblemSpec (dsSig σ_s ι_i σ_o) where
  pre s := inv (dsState s) ∧ spec.opPre (dsState s) (dsInput s) (dsOutput s)
  post s fin :=
    inv (dsState fin) ∧
      spec.opPost (dsState s) (dsInput s) (dsOutput s) (dsState fin) (dsOutput fin)

/-- Admissibility of a finite sequence of `(input, output)` buffers starting from state `st` under
invariant `inv`, branching universally over every reachable post-state and output satisfying `inv`,
`TapeStore.Bounded`, and `spec.opPost`. -/
@[expose] def CallsValid (spec : MultiTapeDSSpec σ_s ι_i σ_o)
    (inv : TapeStore ι_s → Prop) : TapeStore ι_s → List (TapeStore ι_i × TapeStore ι_o) → Prop
  | _, [] => True
  | st, (inp, out) :: rest =>
    inp.Bounded ∧ out.Bounded ∧ spec.opPre st inp out ∧
      ∀ st' out', inv st' → st'.Bounded → out'.Bounded → spec.opPost st inp out st' out' →
        spec.CallsValid inv st' rest

/-- Relational postcondition witnessing a chain of `spec.opPost` steps mapping `st` across `calls`
to final state `stFin` and collected output banks `outs`. -/
@[expose] def TracePost (spec : MultiTapeDSSpec σ_s ι_i σ_o) :
    TapeStore ι_s → List (TapeStore ι_i × TapeStore ι_o) →
      TapeStore ι_s → List (TapeStore ι_o) → Prop
  | st, [], stFin, outs => stFin = st ∧ outs = []
  | st, (inp, out) :: rest, stFin, out' :: outs =>
    ∃ st', spec.opPost st inp out st' out' ∧ spec.TracePost st' rest stFin outs
  | _, _ :: _, _, [] => False

end MultiTapeDSSpec

/-! ## Deterministic implementations and multi-operation execution -/

/-- Chained demonic execution of `p` across a finite sequence of per-operation `(input, output)`
banks starting from persistent state `st`, charging `time (packDSStore st inp out)` steps per call
and threading only the persistent state bank forward. -/
@[expose] def DemonicRunSeq [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (w : ℕ) (p : Program (dsSig σ_s ι_i σ_o) B r)
    (time : TapeStore (DSPort ι_s ι_i ι_o) → ℕ) :
    TapeStore ι_s → List (TapeStore ι_i × TapeStore ι_o) →
      (TapeStore ι_s → List (TapeStore ι_o) → Prop) → Prop
  | st, [], post => post st []
  | st, (inp, out) :: rest, post =>
    DemonicHalts w p (.init (packDSStore st inp out))
      (fun fin => DemonicRunSeq w p time (dsState fin) rest
        fun stFin outs => post stFin (dsOutput fin :: outs))
      (time (packDSStore st inp out))

/-- Weaken the postcondition and per-call step budget of a `DemonicRunSeq` derivation. -/
theorem DemonicRunSeq.mono [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {p : Program (dsSig σ_s ι_i σ_o) B r} {time₁ time₂ : TapeStore (DSPort ι_s ι_i ι_o) → ℕ}
    {st : TapeStore ι_s} {calls : List (TapeStore ι_i × TapeStore ι_o)}
    {post₁ post₂ : TapeStore ι_s → List (TapeStore ι_o) → Prop}
    (h : DemonicRunSeq w p time₁ st calls post₁)
    (hpost : ∀ stFin outs, post₁ stFin outs → post₂ stFin outs)
    (htime : ∀ s, time₁ s ≤ time₂ s) :
    DemonicRunSeq w p time₂ st calls post₂ := by
  induction calls generalizing st post₁ post₂ with
  | nil => exact hpost _ _ h
  | cons call rest ih =>
    obtain ⟨inp, out⟩ := call
    exact DemonicHaltsPeak.mono h
      (fun fin _ hnext => ih hnext fun _ _ hp => hpost _ _ hp) (htime _)

/-- Deterministic fixed-width implementation of `spec`, storing a preserved state representation
invariant `inv` and delegating operation correctness to `Program.SolvesAt`. -/
structure DataStructureImpl [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (σ_s : TapeSig ι_s) (σ_o : ι_o → ResizeMode) (B : Basis) (r w : ℕ)
    (spec : MultiTapeDSSpec σ_s ι_i σ_o) where
  /-- Representation invariant on the persistent state bank. -/
  inv : TapeStore ι_s → Prop
  /-- Every bounded initial state admitted by `spec.initPre` satisfies `inv`. -/
  init_inv : ∀ st, st.Bounded → spec.initPre st → inv st
  /-- Program realizing each operation call from zeroed registers. -/
  opProg : Program (dsSig σ_s ι_i σ_o) B r
  /-- Per-operation worst-case demonic step budget. -/
  opTime : TapeStore (DSPort ι_s ι_i ι_o) → ℕ
  /-- Single-operation soundness established through `Program.SolvesAt`. -/
  op_sound : opProg.SolvesAt w (spec.toProblemSpec inv) opTime

/-- Execute any finite valid call sequence starting from a bounded persistent state satisfying
`impl.inv`, preserving both `impl.inv` and `TapeStore.Bounded` across every step and realizing
`spec.TracePost`. Pass `impl.init_inv st hb hinit` when starting from an initial state meeting
`spec.initPre`. -/
theorem DataStructureImpl.runSeq [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {spec : MultiTapeDSSpec σ_s ι_i σ_o}
    (impl : DataStructureImpl σ_s σ_o B r w spec)
    {st : TapeStore ι_s} (hb : st.Bounded) (hinv : impl.inv st)
    (calls : List (TapeStore ι_i × TapeStore ι_o))
    (hcalls : spec.CallsValid impl.inv st calls) :
    DemonicRunSeq w impl.opProg impl.opTime st calls
      (fun stFin outs => impl.inv stFin ∧ stFin.Bounded ∧ spec.TracePost st calls stFin outs) := by
  induction calls generalizing st with
  | nil => exact ⟨hinv, hb, rfl, rfl⟩
  | cons call rest ih =>
    obtain ⟨inp, out⟩ := call
    obtain ⟨hbi, hbo, hpre, hrest⟩ := hcalls
    have hpack : (packDSStore st inp out).Bounded := packDSStore_bounded_iff.mpr ⟨hb, hbi, hbo⟩
    have hstep := (impl.op_sound (packDSStore st inp out) hpack ⟨hinv, hpre⟩).bounded hpack
    refine hstep.mono (fun fin _ ⟨⟨hinv', hpost⟩, hbfin⟩ => ?_) le_rfl
    have hbst' : (dsState fin).Bounded := fun t => hbfin (.state t)
    have hbout' : (dsOutput fin).Bounded := fun t => hbfin (.output t)
    exact (ih hbst' hinv' (hrest _ _ hinv' hbst' hbout' hpost)).mono
      (fun stFin outs ⟨hi, hbf, htr⟩ => ⟨hi, hbf, dsState fin, hpost, htr⟩) fun _ => le_rfl

/-- Lift a deterministic data-structure implementation along a state-tape capability inclusion `hσ`
with zero copying and unchanged invariant and time bound. In particular, a read-only static query
runs directly against fixed or resizable mutable state tapes. -/
@[expose] def DataStructureImpl.weakenState [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {spec : MultiTapeDSSpec σ_s₁ ι_i σ_o}
    (impl : DataStructureImpl σ_s₁ σ_o B r w spec) (hσ : σ_s₁.Le σ_s₂) :
    DataStructureImpl σ_s₂ σ_o B r w ⟨spec.initPre, spec.opPre, spec.opPost⟩ where
  inv := impl.inv
  init_inv := impl.init_inv
  opProg := impl.opProg.weaken (dsSig_le_of_state ι_i σ_o hσ)
  opTime := impl.opTime
  op_sound := impl.op_sound.weaken (dsSig_le_of_state ι_i σ_o hσ)

/-- Uniform deterministic realization of `spec` over basis `B` and `r` registers. Existence of an
admissible CPU width for every bounded configuration meeting the invariant and `spec.opPre` is
inherited directly from `UniformSolves`. -/
@[expose] def UniformDataStructureSolves [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (B : Basis) (r : ℕ) (allowed : ℕ → TapeStore (DSPort ι_s ι_i ι_o) → Prop)
    (spec : MultiTapeDSSpec σ_s ι_i σ_o)
    (time : ℕ → TapeStore (DSPort ι_s ι_i ι_o) → ℕ) : Prop :=
  ∃ inv : TapeStore ι_s → Prop,
    (∀ st, st.Bounded → spec.initPre st → inv st) ∧
      UniformSolves B r allowed (spec.toProblemSpec inv) time

/-- Lift a uniform deterministic data-structure solution along a state-tape capability inclusion
with zero copying and unchanged `allowed` predicate and time bound. -/
theorem UniformDataStructureSolves.weakenState [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {allowed : ℕ → TapeStore (DSPort ι_s ι_i ι_o) → Prop}
    {spec : MultiTapeDSSpec σ_s₁ ι_i σ_o}
    {time : ℕ → TapeStore (DSPort ι_s ι_i ι_o) → ℕ}
    (h : UniformDataStructureSolves B r allowed spec time) (hσ : σ_s₁.Le σ_s₂) :
    UniformDataStructureSolves B r allowed
      (⟨spec.initPre, spec.opPre, spec.opPost⟩ : MultiTapeDSSpec σ_s₂ ι_i σ_o) time :=
  match h with
  | ⟨inv, hinit, hunif⟩ => ⟨inv, hinit, hunif.weaken (dsSig_le_of_state ι_i σ_o hσ)⟩

end Poly

/-! ## Randomized implementations -/

section Rand

variable {ι_s ι_i ι_o : Type} {σ_s σ_s₁ σ_s₂ : TapeSig ι_s} {σ_o : ι_o → ResizeMode}
variable {B : Basis} {r w : ℕ}

/-- Randomized fixed-width implementation of `spec`, reusing `Program.SolvesRandAt` directly for
expected running time, almost-sure halting, and support-wide invariant and postcondition
preservation. -/
structure RandDataStructureImpl [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (σ_s : TapeSig ι_s) (σ_o : ι_o → ResizeMode) (B : Basis) (r w : ℕ)
    (spec : MultiTapeDSSpec σ_s ι_i σ_o) where
  /-- Representation invariant preserved on every supported halting state. -/
  inv : TapeStore ι_s → Prop
  /-- Every bounded initial state admitted by `spec.initPre` satisfies `inv`. -/
  init_inv : ∀ st, st.Bounded → spec.initPre st → inv st
  /-- Program realizing each operation call from zeroed registers. -/
  opProg : Program (dsSig σ_s ι_i σ_o) B r
  /-- Per-operation worst-case adaptive-adversary expected step bound. -/
  opTime : TapeStore (DSPort ι_s ι_i ι_o) → ℝ≥0∞
  /-- Single-operation soundness established through `Program.SolvesRandAt`. -/
  op_sound : opProg.SolvesRandAt w (spec.toProblemSpec inv) opTime

/-- Embed a deterministic `DataStructureImpl` into `RandDataStructureImpl` with the same program,
invariant, and cast numerical time bound. -/
@[expose] def DataStructureImpl.toRand [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {spec : MultiTapeDSSpec σ_s ι_i σ_o}
    (impl : DataStructureImpl σ_s σ_o B r w spec) :
    RandDataStructureImpl σ_s σ_o B r w spec where
  inv := impl.inv
  init_inv := impl.init_inv
  opProg := impl.opProg
  opTime s := (impl.opTime s : ℝ≥0∞)
  op_sound := impl.op_sound.toSolvesRandAt

/-- Lift a randomized data-structure implementation along a state-tape capability inclusion `hσ`
with zero copying and unchanged invariant and expected time bound. -/
@[expose] def RandDataStructureImpl.weakenState [DecidableEq ι_s] [DecidableEq ι_i]
    [DecidableEq ι_o] {spec : MultiTapeDSSpec σ_s₁ ι_i σ_o}
    (impl : RandDataStructureImpl σ_s₁ σ_o B r w spec) (hσ : σ_s₁.Le σ_s₂) :
    RandDataStructureImpl σ_s₂ σ_o B r w ⟨spec.initPre, spec.opPre, spec.opPost⟩ where
  inv := impl.inv
  init_inv := impl.init_inv
  opProg := impl.opProg.weaken (dsSig_le_of_state ι_i σ_o hσ)
  opTime := impl.opTime
  op_sound := impl.op_sound.weaken (dsSig_le_of_state ι_i σ_o hσ)

end Rand

/-! ## Three-tape wrapper -/

/-- Canonical three-tape port index (`state`, `input`, `output`) defined directly as
`DSPort Unit Unit Unit` so all multi-tape lemmas apply with zero conversion. -/
abbrev ThreeTapePort : Type := DSPort Unit Unit Unit

/-- Persistent state tape port of `ThreeTapePort`. -/
@[match_pattern] abbrev ThreeTapePort.state : ThreeTapePort := DSPort.state ()

/-- Read-only input tape port of `ThreeTapePort`. -/
@[match_pattern] abbrev ThreeTapePort.input : ThreeTapePort := DSPort.input ()

/-- Writable output tape port of `ThreeTapePort`. -/
@[match_pattern] abbrev ThreeTapePort.output : ThreeTapePort := DSPort.output ()

/-- Three-tape signature with persistent state capability `stateMode`, read-only input, and writable
output resize policy `outResize` (defaulting to `.fixed`). -/
abbrev ThreeTapeSig (stateMode : TapeMode) (outResize : ResizeMode := .fixed) :
    TapeSig ThreeTapePort :=
  dsSig (fun _ => stateMode) Unit (fun _ => outResize)

/-- Assemble a `TapeStore ThreeTapePort` from individual `state`, `input`, and `output` tapes. -/
@[expose] def threeTapeStore (state input output : WordTape) : TapeStore ThreeTapePort :=
  packDSStore (fun _ => state) (fun _ => input) (fun _ => output)

/-- Construct a `MultiTapeDSSpec` over a single `state`, single `input`, and single `output`
`WordTape`. -/
@[expose] def threeTapeSpec (stateMode : TapeMode) (outResize : ResizeMode := .fixed)
    (initPre : WordTape → Prop)
    (opPre : WordTape → WordTape → WordTape → Prop)
    (opPost : WordTape → WordTape → WordTape → WordTape → WordTape → Prop) :
    MultiTapeDSSpec (fun _ : Unit => stateMode) Unit (fun _ : Unit => outResize) where
  initPre st := initPre (st ())
  opPre st inp out := opPre (st ()) (inp ()) (out ())
  opPost st inp out st' out' := opPost (st ()) (inp ()) (out ()) (st' ()) (out' ())

end Cslib.WordRAM.Tape

end
