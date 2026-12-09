/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Tape.Defs

/-!
# CPU-independent problem specifications for tape-based word RAMs

This module specifies computational problems purely as precondition/postcondition relations on
`Cslib.WordRAM.TapeStore` (`Cslib.WordRAM.Tape.ProblemSpec`), with no mention of an operation
basis, register count, or CPU word width. Fixed-width (`Program.SolvesAt`, `CPUModel.Solves`) and
uniform-program (`UniformSolves`) realization contracts quantify over demonic halting derivations
from `Cslib.WordRAM.Tape.DemonicHalts` and transport without overhead across basis homomorphisms
and tape-capability weakening while keeping `pre` and `post` fixed.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.Tape.ProblemSpec`: CPU-independent relational specification over `TapeStore ι`.
* `Cslib.WordRAM.Tape.Program.SolvesAt`: satisfaction of a `ProblemSpec` by a fixed program at a
  fixed CPU register width `w`.
* `Cslib.WordRAM.Tape.CPUModel.Solves`: existence of a program for a given `CPUModel` solving a
  `ProblemSpec` within a given time bound.
* `Cslib.WordRAM.Tape.UniformSolves`: input admissibility together with existence of a single
  program over `(B, r)` solving a `ProblemSpec` across all admitted `(w, tapes)` pairs.

## Main results

* `Cslib.WordRAM.Tape.Program.SolvesAt.mapOp`, `Cslib.WordRAM.Tape.CPUModel.Solves.mapOp`,
  `Cslib.WordRAM.Tape.UniformSolves.mapOp`: transport of solutions along `Basis.Hom` keeping the
  specification and time bound unchanged.
* `Cslib.WordRAM.Tape.Program.SolvesAt.weaken`, `Cslib.WordRAM.Tape.CPUModel.Solves.weaken`,
  `Cslib.WordRAM.Tape.UniformSolves.weaken`: transport of solutions along `TapeSig.Le` keeping the
  precondition, postcondition, and time bound unchanged.
* `Cslib.WordRAM.Tape.UniformSolves.toCPUModel`: instantiation of a uniform solution at any width
  admitting every bounded input meeting the precondition.
-/

public section

namespace Cslib.WordRAM.Tape

/-- A CPU-independent relational specification on tape stores typed by capability signature `σ`. -/
structure ProblemSpec.{u} {ι : Type u} (σ : TapeSig ι) where
  /-- Precondition assumed of the initial tape store. -/
  pre : TapeStore ι → Prop
  /-- Postcondition relating the initial tape store to the halting tape store. -/
  post : TapeStore ι → TapeStore ι → Prop

variable {ι : Type*} {σ σ₁ σ₂ : TapeSig ι} {B B' : Basis} {r : ℕ}

/-- Program `p` solves `spec` at CPU width `w` within `time` steps when it demonically halts
satisfying `spec.post s` from every bounded tape store `s` meeting `spec.pre s`. -/
@[expose] def Program.SolvesAt [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (spec : ProblemSpec σ) (time : TapeStore ι → ℕ) : Prop :=
  ∀ s, s.Bounded → spec.pre s → DemonicHalts w p (.init s) (spec.post s) (time s)

/-- `CPUModel` `M` solves `spec` within `time` steps if some program over `M`'s basis and register
count solves `spec` at `M.wordWidth`. -/
@[expose] def CPUModel.Solves [DecidableEq ι] (M : CPUModel)
    (spec : ProblemSpec σ) (time : TapeStore ι → ℕ) : Prop :=
  ∃ p : Program σ M.basis M.regs, p.SolvesAt M.wordWidth spec time

/-- Every bounded tape store meeting `spec.pre` admits at least one width under `allowed`, and a
single program over basis `B` and `r` registers uniformly solves `spec` on all admitted `(w, s)`
pairs within `time w s` steps. -/
@[expose] def UniformSolves [DecidableEq ι] (B : Basis) (r : ℕ)
    (allowed : ℕ → TapeStore ι → Prop) (spec : ProblemSpec σ)
    (time : ℕ → TapeStore ι → ℕ) : Prop :=
  (∀ s, s.Bounded → spec.pre s → ∃ w, allowed w s) ∧
    ∃ p : Program σ B r,
      ∀ w s, allowed w s → s.Bounded → spec.pre s →
        DemonicHalts w p (.init s) (spec.post s) (time w s)

/-- Transport `Program.SolvesAt` along a basis homomorphism with the same spec and time bound. -/
theorem Program.SolvesAt.mapOp [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : TapeStore ι → ℕ}
    (h : p.SolvesAt w spec time) (φ : B.Hom B') :
    (p.mapOp φ).SolvesAt w spec time :=
  fun s hb hpre => (h s hb hpre).mapOp φ

/-- Transport `CPUModel.Solves` along a basis homomorphism with the same spec and time bound. -/
theorem CPUModel.Solves.mapOp [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ} {time : TapeStore ι → ℕ}
    (h : M.Solves spec time) (φ : M.basis.Hom B') :
    (⟨B', M.wordWidth, M.regs⟩ : CPUModel).Solves spec time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.mapOp φ, hp.mapOp φ⟩

/-- Transport `UniformSolves` along a basis homomorphism with the same spec and time bound. -/
theorem UniformSolves.mapOp [DecidableEq ι] {allowed : ℕ → TapeStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → TapeStore ι → ℕ}
    (h : UniformSolves B r allowed spec time) (φ : B.Hom B') :
    UniformSolves B' r allowed spec time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.mapOp φ, fun w s ha hb hpre => (hp w s ha hb hpre).mapOp φ⟩

/-- Transport `Program.SolvesAt` along tape-capability weakening without altering `pre` or
`post`. -/
theorem Program.SolvesAt.weaken [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r}
    {spec : ProblemSpec σ₁} {time : TapeStore ι → ℕ}
    (h : p.SolvesAt w spec time) (hσ : σ₁.Le σ₂) :
    (p.weaken hσ).SolvesAt w ⟨spec.pre, spec.post⟩ time :=
  fun s hb hpre => (h s hb hpre).weaken hσ

/-- Transport `CPUModel.Solves` along tape-capability weakening without altering `pre` or
`post`. -/
theorem CPUModel.Solves.weaken [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ₁} {time : TapeStore ι → ℕ}
    (h : M.Solves spec time) (hσ : σ₁.Le σ₂) :
    M.Solves (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.weaken hσ, hp.weaken hσ⟩

/-- Transport `UniformSolves` along tape-capability weakening without altering `pre` or `post`. -/
theorem UniformSolves.weaken [DecidableEq ι] {allowed : ℕ → TapeStore ι → Prop}
    {spec : ProblemSpec σ₁} {time : ℕ → TapeStore ι → ℕ}
    (h : UniformSolves B r allowed spec time) (hσ : σ₁.Le σ₂) :
    UniformSolves B r allowed (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.weaken hσ, fun w s ha hb hpre => (hp w s ha hb hpre).weaken hσ⟩

/-- Instantiate a uniform solution as a `CPUModel.Solves` witness at any width `w` admitting all
bounded inputs satisfying `spec.pre`. -/
theorem UniformSolves.toCPUModel [DecidableEq ι] {allowed : ℕ → TapeStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → TapeStore ι → ℕ}
    (h : UniformSolves B r allowed spec time) (w : ℕ)
    (hw : ∀ s, s.Bounded → spec.pre s → allowed w s) :
    (⟨B, w, r⟩ : CPUModel).Solves spec (time w) :=
  match h with
  | ⟨_, p, hp⟩ => ⟨p, fun s hb hpre => hp w s (hw s hb hpre) hb hpre⟩

end Cslib.WordRAM.Tape

end
