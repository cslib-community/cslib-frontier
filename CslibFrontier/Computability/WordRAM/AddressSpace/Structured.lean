/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.Program.Map
public import CslibFrontier.Computability.WordRAM.AddressSpace.Defs

/-!
# Structured control flow for address-space-based word RAMs

This module instantiates `Cslib.Program.Code` with primitive address-space-machine atoms
(`Cslib.WordRAM.AddressSpace.Atom`, covering flat data operations, address space growth, and random
sampling) and register comparisons (`Cslib.WordRAM.Cond`). Assembly
(`Cslib.WordRAM.AddressSpace.Code.assemble`) and syntax translations
(`Cslib.WordRAM.AddressSpace.Code.weaken`, `Cslib.WordRAM.AddressSpace.Code.mapOp`) delegate
directly to `Cslib.Program.Code.assemble` and `Cslib.Program.Code.map` without duplicating the
structured syntax tree or layout logic.

Deterministic grow-free and `rand`-free programs reuse `Cslib.Program.Exec` via
`Cslib.WordRAM.AddressSpace.instructionSet` and `Cslib.WordRAM.AddressSpace.flatMachine`. Programs
that also invoke `Atom.grow` are verified compositionally with
`Cslib.WordRAM.AddressSpace.CodeExecPeak`, matching the exact branch and loop instruction layout of
`Cslib.Program.Code.assemble` while tracking step bounds and per-address-space peak frontiers under
demonic growth.

This module is original infrastructure for tracking issue `#13293` and stays independent of
`Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Atom`, `Cslib.WordRAM.AddressSpace.Atom.ReadsWidth`,
  `Cslib.WordRAM.AddressSpace.Atom.toInstr`, `Cslib.WordRAM.AddressSpace.Atom.weaken`,
  `Cslib.WordRAM.AddressSpace.Atom.mapSimulates`, `Cslib.WordRAM.AddressSpace.Atom.mapOp`:
  primitive non-control address space instructions, width-read predicate, and translations.
* `Cslib.WordRAM.AddressSpace.Code`, `Cslib.WordRAM.AddressSpace.Code.ReadsWidth`: structured
  address space programs as an abbreviation for `Cslib.Program.Code` and their width-read predicate.
* `Cslib.WordRAM.AddressSpace.instructionSet`, `Cslib.WordRAM.AddressSpace.flatMachine`:
  deterministic adapters into `Cslib.Program.InstructionSet` and `Cslib.Program.FlatMachine`.
* `Cslib.WordRAM.AddressSpace.Code.assemble`, `Cslib.WordRAM.AddressSpace.Code.program`: assembly
  via `Cslib.Program.Code.assemble` on a syntax-only `Cslib.Program.FlatMachine` and complete
  program emission ending with `Instr.halt`.
* `Cslib.WordRAM.AddressSpace.Code.weaken`, `Cslib.WordRAM.AddressSpace.Code.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Code.mapOp`: capability weakening and basis translation defined
  through `Cslib.Program.Code.map`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak`, `Cslib.WordRAM.AddressSpace.CodeExec`: compositional
  big-step demonic structured execution tracking step bounds and per-address-space peak frontiers.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.length_assemble`,
  `Cslib.WordRAM.AddressSpace.Code.assemble_eq_flatMachine`,
  `Cslib.WordRAM.AddressSpace.Code.assemble_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Code.program_mapSimulates`: assembled length equality, agreement with
  `Cslib.Program.Code.assemble` on `flatMachine w fill σ B r`, and commutation with basis
  simulation.
* `Cslib.WordRAM.AddressSpace.Program.readsWidth_assemble`,
  `Cslib.WordRAM.AddressSpace.Program.readsWidth_program`,
  `Cslib.WordRAM.AddressSpace.Atom.readsWidth_of_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Code.readsWidth_of_mapSimulates`: preservation of CPU-register-width
  reads across assembly and reflection along `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.assemble_sound`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.program_halts`: sound embedding into any containing flat
  program with continuation composition and specialization to `Code.program`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.loop_invariant`: decreasing-measure `while`-loop rule
  with a per-address-space peak frontier bound checked when exiting immediately from the initial
  state.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.weaken`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.mapOp`: zero-overhead transport along pointwise `≤` on
  `AddressSpaceSig`, `Basis.Simulates`, and `Basis.Hom`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_program_exec`: lifting deterministic, grow-free and
  `rand`-free `Cslib.Program.Exec` derivations into `CodeExecPeak` with exact initial peak
  frontiers.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ σ₁ σ₂ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-! ## Primitive atoms and structured syntax -/

/-- Primitive non-control instructions embedded inside `Cslib.Program.Code`. -/
inductive Atom {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) where
  /-- Execute a flat data instruction. -/
  | op (o : Op σ B r)
  /-- Append one demonically initialized cell to growable address space `t` and write its index into
  `d`. -/
  | grow (d : Fin r) (t : ι) (ht : (σ t).canGrow = true)
  /-- Sample uniformly from `[0, regs src]` into register `dst` under randomized semantics. -/
  | rand (dst src : Fin r)

namespace Atom

/-- The primitive atom reads the CPU register width `w`. -/
@[expose] def ReadsWidth : Atom σ B r → Prop
  | .op o => o.ReadsWidth
  | _ => False

/-- Decidability of `Atom.ReadsWidth`. -/
instance : DecidablePred (ReadsWidth (σ := σ) (B := B) (r := r)) := fun a =>
  match a with
  | .op o => inferInstanceAs (Decidable o.ReadsWidth)
  | .grow .. | .rand .. => isFalse id

/-- Lower a primitive atom to its flat `Instr`. -/
@[expose] def toInstr : Atom σ B r → Instr σ B r
  | .op o => .op o
  | .grow d t ht => .grow d t ht
  | .rand dst src => .rand dst src

/-- Weaken the address space capability signature of a primitive atom along `hσ`. -/
@[expose] def weaken (hσ : σ₁ ≤ σ₂) : Atom σ₁ B r → Atom σ₂ B r
  | .op o => .op (o.weaken hσ)
  | .grow d t ht =>
    let ⟨_, hgrow, _⟩ := hσ t
    .grow d t (hgrow ht)
  | .rand dst src => .rand dst src

/-- Translate basis operations inside a primitive atom along basis simulation `φ`. -/
@[expose] def mapSimulates (φ : B.Simulates B') : Atom σ B r → Atom σ B' r
  | .op o => .op (o.mapSimulates φ)
  | .grow d t ht => .grow d t ht
  | .rand dst src => .rand dst src

/-- Translate basis operations inside a primitive atom along basis homomorphism `φ`. -/
abbrev mapOp (φ : B.Hom B') : Atom σ B r → Atom σ B' r :=
  mapSimulates (.ofHom φ)

/-- An atom translated along a simulation reads the CPU word width only if the original atom
does. -/
theorem readsWidth_of_mapSimulates (φ : B.Simulates B') {a : Atom σ B r}
    (h : (a.mapSimulates φ).ReadsWidth) : a.ReadsWidth := by
  cases a with
  | op o => exact Op.readsWidth_of_mapSimulates φ h
  | grow | rand => exact h

end Atom

/-- Structured address-space-machine programs reusing `Cslib.Program.Code`. -/
abbrev Code {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) :=
  Cslib.Program.Code (Atom σ B r) (Cond r)

namespace Code

/-- Empty structured program emitting zero instructions. -/
@[match_pattern] abbrev skip : Code σ B r := Cslib.Program.Code.skip

/-- Execute a single flat data instruction `o`. -/
@[match_pattern] abbrev op (o : Op σ B r) : Code σ B r := Cslib.Program.Code.op (.op o)

/-- Append one cell to growable address space `t` and place its index in register `d`. -/
@[match_pattern] abbrev grow (d : Fin r) (t : ι) (ht : (σ t).canGrow = true) : Code σ B r :=
  Cslib.Program.Code.op (.grow d t ht)

/-- Sample uniformly from `[0, regs src]` into register `dst` under randomized semantics. -/
@[match_pattern] abbrev rand (dst src : Fin r) : Code σ B r :=
  Cslib.Program.Code.op (.rand dst src)

/-- Run `c₁` followed by `c₂`. -/
@[match_pattern] abbrev seq (c₁ c₂ : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.seq c₁ c₂

/-- Run `pos` if register condition `c` holds and `neg` otherwise. -/
@[match_pattern] abbrev branch (c : Cond r) (pos neg : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.branch c pos neg

/-- Repeatedly run `body` while register condition `c` holds. -/
@[match_pattern] abbrev loop (c : Cond r) (body : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.loop c body

/-- Repeatedly run `body` until register condition `c` holds. -/
@[match_pattern] abbrev loopUntil (c : Cond r) (body : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.loopUntil c body

/-- A structured program reads the CPU register width `w` if one of its atoms does. -/
@[expose] def ReadsWidth : Code σ B r → Prop
  | .skip => False
  | Cslib.Program.Code.op a => a.ReadsWidth
  | .seq c₁ c₂ => ReadsWidth c₁ ∨ ReadsWidth c₂
  | .branch _ pos neg => ReadsWidth pos ∨ ReadsWidth neg
  | .loop _ body | .loopUntil _ body => ReadsWidth body

/-- Decidability of `Code.ReadsWidth`. -/
instance decidableReadsWidth : (c : Code σ B r) → Decidable (ReadsWidth c)
  | .skip => isFalse id
  | Cslib.Program.Code.op a => inferInstanceAs (Decidable a.ReadsWidth)
  | .seq c₁ c₂ =>
    have := decidableReadsWidth c₁
    have := decidableReadsWidth c₂
    inferInstanceAs (Decidable (_ ∨ _))
  | .branch _ pos neg =>
    have := decidableReadsWidth pos
    have := decidableReadsWidth neg
    inferInstanceAs (Decidable (_ ∨ _))
  | .loop _ body | .loopUntil _ body => decidableReadsWidth body

/-- Weaken the address space capability signature of a structured program via
`Cslib.Program.Code.map`. -/
@[expose] def weaken (hσ : σ₁ ≤ σ₂) (c : Code σ₁ B r) : Code σ₂ B r :=
  c.map (Atom.weaken hσ) id

/-- Translate basis operations in a structured program along basis simulation `φ` via
`Cslib.Program.Code.map`. -/
@[expose] def mapSimulates (φ : B.Simulates B') (c : Code σ B r) : Code σ B' r :=
  c.map (Atom.mapSimulates φ) id

/-- Translate basis operations in a structured program along `φ` via `Cslib.Program.Code.map`. -/
abbrev mapOp (φ : B.Hom B') (c : Code σ B r) : Code σ B' r :=
  mapSimulates (.ofHom φ) c

/-- Translating a structured program along a basis simulation preserves its assembled size. -/
@[simp] theorem size_mapSimulates (φ : B.Simulates B') (c : Code σ B r) :
    (c.mapSimulates φ).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

/-- A structured program translated along a simulation reads the CPU word width only if the
original program does. -/
theorem readsWidth_of_mapSimulates (φ : B.Simulates B') {c : Code σ B r}
    (h : (c.mapSimulates φ).ReadsWidth) : c.ReadsWidth := by
  induction c with
  | skip => exact h
  | op a => exact Atom.readsWidth_of_mapSimulates φ h
  | seq _ _ ih₁ ih₂ => exact h.imp ih₁ ih₂
  | branch _ _ _ ihp ihn => exact h.imp ihp ihn
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

end Code

/-! ## Generic `Cslib.Program` adapters and compilation -/

/-- Deterministic `Cslib.Program.InstructionSet` at CPU width `w`. Growth and random atoms have no
deterministic transition and evaluate to `none`. -/
@[expose] def instructionSet [DecidableEq ι] (w : ℕ) (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) :
    Cslib.Program.InstructionSet where
  Data := Data ι r
  Op := Atom σ B r
  Test := Cond r
  eval
    | .op o, x => o.eval w x
    | .grow .., _ | .rand .., _ => none
  Holds c x := c.Holds ⟨x.regs, fun _ => 0⟩

/-- `Cslib.Program.FlatMachine` wiring `Atom.toInstr`, `Instr.jump`, and `Instr.branch` to
deterministic `stepWith w fill` transitions. -/
@[expose] def flatMachine [DecidableEq ι] (w : ℕ) (fill : ι → ℕ) (σ : AddressSpaceSig ι) (B : Basis)
    (r : ℕ) : Cslib.Program.FlatMachine (instructionSet w σ B r) where
  Instr := Instr σ B r
  op := Atom.toInstr
  goto := .jump
  jumpIf := .branch
  Step p s t := stepWith w fill p ⟨s.1, s.2⟩ = .next ⟨t.1, t.2⟩
  step_op := fun {p pc a x y} hp he => by
    cases a with
    | op o =>
      have ho : o.eval w x = some y := he
      simp only [Atom.toInstr] at hp
      simp [stepWith, hp, ho]
    | grow | rand => cases he
  step_goto := fun hp => by
    simp [stepWith, hp]
  step_jumpIf_pos := fun {p pc label c x} hp hc => by
    have hc' : c.Holds ⟨x.regs, fun _ => 0⟩ := hc
    simp [stepWith, hp, hc']
  step_jumpIf_neg := fun {p pc label c x} hp hc => by
    have hc' : ¬c.Holds ⟨x.regs, fun _ => 0⟩ := hc
    simp [stepWith, hp, hc']

namespace Code

/-- Assemble structured code `c` for placement at program counter `pc` via
`Cslib.Program.Code.assemble`, using a syntax-only `Cslib.Program.FlatMachine`. -/
@[expose] def assemble (c : Code σ B r) (pc : ℕ) : Program σ B r :=
  Cslib.Program.Code.assemble
    (I := ⟨Unit, Atom σ B r, Cond r, fun _ _ => none, fun _ _ => False⟩)
    ⟨Instr σ B r, Atom.toInstr, .jump, .branch, fun _ _ _ => True,
      fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
    c pc

/-- Assemble structured code `c` starting at address `0` and append a trailing `Instr.halt`. -/
@[expose] def program (c : Code σ B r) : Program σ B r :=
  c.assemble 0 ++ [.halt]

/-- Assembling `c` at any base address yields exactly `c.size` flat instructions. -/
@[simp] theorem length_assemble (c : Code σ B r) (pc : ℕ) :
    (c.assemble pc).length = c.size :=
  Cslib.Program.Code.length_assemble _ _ _

/-- `Code.assemble` produces the same instruction list as `Cslib.Program.Code.assemble` on
`flatMachine w fill σ B r` for every word width `w` and growth fill selector `fill`. -/
theorem assemble_eq_flatMachine [DecidableEq ι] (w : ℕ) (fill : ι → ℕ)
    (c : Code σ B r) (pc : ℕ) :
    c.assemble pc = Cslib.Program.Code.assemble (flatMachine w fill σ B r) c pc := by
  induction c generalizing pc with
  | skip | op => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [assemble, Cslib.Program.Code.assemble] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    rfl
  | branch _ _ _ ihp ihn =>
    simp only [assemble, Cslib.Program.Code.assemble, flatMachine] at ihp ihn ⊢
    rw [ihp, ihn]
    rfl
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [assemble, Cslib.Program.Code.assemble, flatMachine] at ih ⊢
    rw [ih]
    rfl

/-- Translating a structured program along a basis simulation commutes with assembly. -/
theorem assemble_mapSimulates (φ : B.Simulates B') (c : Code σ B r) (pc : ℕ) :
    (c.mapSimulates φ).assemble pc = (c.assemble pc).mapSimulates φ := by
  induction c generalizing pc with
  | skip => rfl
  | op a => cases a <;> rfl
  | _ =>
    simp_all [mapSimulates, Cslib.Program.Code.map, assemble, Cslib.Program.Code.assemble,
      Program.mapSimulates, Instr.mapSimulates]

/-- Translating a structured program along a basis simulation commutes with `Code.program`. -/
theorem program_mapSimulates (φ : B.Simulates B') (c : Code σ B r) :
    (c.mapSimulates φ).program = c.program.mapSimulates φ := by
  simp [program, assemble_mapSimulates, Program.mapSimulates, Instr.mapSimulates]

end Code

/-- An assembled structured program reads the CPU word width iff the structured program does. -/
theorem Program.readsWidth_assemble (c : Code σ B r) (pc : ℕ) :
    (c.assemble pc).ReadsWidth ↔ c.ReadsWidth := by
  induction c generalizing pc with
  | skip => simp [Code.assemble, Cslib.Program.Code.assemble, Program.ReadsWidth, Code.ReadsWidth]
  | op a =>
    cases a <;> simp [Code.assemble, Cslib.Program.Code.assemble, Atom.toInstr,
      Program.ReadsWidth, Instr.ReadsWidth, Code.ReadsWidth, Atom.ReadsWidth]
  | seq c₁ c₂ ih₁ ih₂ =>
    change (∃ i ∈ Code.assemble c₁ pc ++ Code.assemble c₂ (pc + c₁.size), i.ReadsWidth) ↔
      Code.ReadsWidth c₁ ∨ Code.ReadsWidth c₂
    rw [← ih₁ pc, ← ih₂ (pc + c₁.size)]
    simp [Program.ReadsWidth, or_and_right, exists_or]
  | branch cond pos neg ihp ihn =>
    change (∃ i ∈ Instr.branch cond (pc + neg.size + 2) :: Code.assemble neg (pc + 1) ++
      Instr.jump (pc + neg.size + pos.size + 2) :: Code.assemble pos (pc + neg.size + 2),
      i.ReadsWidth) ↔ Code.ReadsWidth pos ∨ Code.ReadsWidth neg
    rw [← ihp (pc + neg.size + 2), ← ihn (pc + 1)]
    simp [Program.ReadsWidth, Instr.ReadsWidth, or_and_right, exists_or, or_comm]
  | loop cond body ih =>
    change (∃ i ∈ Instr.branch cond (pc + 2) :: Instr.jump (pc + body.size + 3) ::
      Code.assemble body (pc + 2) ++ [Instr.jump pc], i.ReadsWidth) ↔ Code.ReadsWidth body
    rw [← ih (pc + 2)]
    simp [Program.ReadsWidth, Instr.ReadsWidth]
  | loopUntil cond body ih =>
    change (∃ i ∈ Instr.branch cond (pc + body.size + 2) ::
      Code.assemble body (pc + 1) ++ [Instr.jump pc], i.ReadsWidth) ↔ Code.ReadsWidth body
    rw [← ih (pc + 1)]
    simp [Program.ReadsWidth, Instr.ReadsWidth]

/-- A compiled halting structured program reads the CPU word width iff the structured program does.
-/
theorem Program.readsWidth_program (c : Code σ B r) :
    c.program.ReadsWidth ↔ c.ReadsWidth := by
  simpa [Code.program, Program.ReadsWidth, Instr.ReadsWidth] using
    Program.readsWidth_assemble c 0

/-! ## Compositional demonic execution with peak frontiers -/

/-- Big-step demonic execution of a structured address space program `c` from data `x` at CPU width
`w`, establishing `post` on the exit data and pointwise per-address-space peak frontiers within
`bound` flat instructions matching `Cslib.Program.Code.assemble`. -/
inductive CodeExecPeak [DecidableEq ι] (w : ℕ) :
    Code σ B r → Data ι r → (Data ι r → (ι → ℕ) → Prop) → ℕ → Prop where
  /-- Empty code finishes in `0` steps with current frontiers as peaks. -/
  | skip {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} :
      post x (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w .skip x post 0
  /-- A succeeding flat data operation finishes in `1` step with pre-step frontiers as peaks
  (data operations never enlarge any address space frontier). -/
  | op {o : Op σ B r} {x y : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} :
      o.eval w x = some y →
      post y (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w (.op o) x post 1
  /-- Growing address space `t` finishes in `1` step when the incremented frontier fits in `w` bits
  and `post` holds for every fitting initial cell word `v`. -/
  | grow {d : Fin r} {t : ι} {ht : (σ t).canGrow = true} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} :
      Fits w ((x.addressSpaces t).frontier + 1) →
      (∀ v t', (x.addressSpaces t).push? v = some t' →
        let y := (x.setAddressSpace t t').set d (x.addressSpaces t).frontier
        post y (fun i => (y.addressSpaces i).frontier)) →
      CodeExecPeak w (.grow d t ht) x post 1
  /-- Sequential composition adds step bounds and takes pointwise maxima of peak frontiers. -/
  | seq {c₁ c₂ : Code σ B r} {x : Data ι r}
      {mid post : Data ι r → (ι → ℕ) → Prop} {n₁ n₂ : ℕ} :
      CodeExecPeak w c₁ x mid n₁ →
      (∀ y peak₁, mid y peak₁ →
        CodeExecPeak w c₂ y (fun z peak₂ => post z (fun t => max (peak₁ t) (peak₂ t))) n₂) →
      CodeExecPeak w (.seq c₁ c₂) x post (n₁ + n₂)
  /-- Taking the true arm of a branch charges the conditional branch (`1` step). -/
  | branch_pos {c : Cond r} {pos neg : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} {n : ℕ} :
      c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w pos x post n →
      CodeExecPeak w (.branch c pos neg) x post (n + 1)
  /-- Taking the false arm of a branch charges the branch and trailing skip jump (`2` steps). -/
  | branch_neg {c : Cond r} {pos neg : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} {n : ℕ} :
      ¬c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w neg x post n →
      CodeExecPeak w (.branch c pos neg) x post (n + 2)
  /-- Exiting a `while` loop charges the branch fall-through and exit jump (`2` steps). -/
  | loop_exit {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} :
      ¬c.Holds ⟨x.regs, fun _ => 0⟩ →
      post x (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w (.loop c body) x post 2
  /-- One iteration of a `while` loop charges the guard branch, the body, the back jump, and the
  remaining loop execution (`n₁ + n₂ + 2` steps). -/
  | loop_iter {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {mid post : Data ι r → (ι → ℕ) → Prop} {n₁ n₂ : ℕ} :
      c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w body x mid n₁ →
      (∀ y peak₁, mid y peak₁ →
        CodeExecPeak w (.loop c body) y
          (fun z peak₂ => post z (fun t => max (peak₁ t) (peak₂ t))) n₂) →
      CodeExecPeak w (.loop c body) x post (n₁ + n₂ + 2)
  /-- Exiting an `until` loop charges the taken guard branch (`1` step). -/
  | loopUntil_exit {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} :
      c.Holds ⟨x.regs, fun _ => 0⟩ →
      post x (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w (.loopUntil c body) x post 1
  /-- One iteration of an `until` loop charges the guard branch, the body, the back jump, and the
  remaining loop execution (`n₁ + n₂ + 2` steps). -/
  | loopUntil_iter {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {mid post : Data ι r → (ι → ℕ) → Prop} {n₁ n₂ : ℕ} :
      ¬c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w body x mid n₁ →
      (∀ y peak₁, mid y peak₁ →
        CodeExecPeak w (.loopUntil c body) y
          (fun z peak₂ => post z (fun t => max (peak₁ t) (peak₂ t))) n₂) →
      CodeExecPeak w (.loopUntil c body) x post (n₁ + n₂ + 2)
  /-- Weaken the postcondition and enlarge the step budget. -/
  | mono {c : Code σ B r} {x : Data ι r}
      {post₁ post₂ : Data ι r → (ι → ℕ) → Prop} {b₁ b₂ : ℕ} :
      CodeExecPeak w c x post₁ b₁ →
      (∀ y peak, post₁ y peak → post₂ y peak) →
      b₁ ≤ b₂ →
      CodeExecPeak w c x post₂ b₂

/-- Compositional demonic execution ignoring peak frontier bounds. -/
abbrev CodeExec [DecidableEq ι] (w : ℕ) (c : Code σ B r) (x : Data ι r)
    (post : Data ι r → Prop) (bound : ℕ) : Prop :=
  CodeExecPeak w c x (fun y _ => post y) bound

private theorem contains_after_assemble {p q : Program σ B r} {c : Code σ B r}
    {pc k : ℕ} (h : Cslib.Program.Contains p pc (c.assemble pc ++ q)) (hk : pc + c.size = k) :
    Cslib.Program.Contains p k q := by
  have h' := h.append_right
  rwa [Code.length_assemble, hk] at h'

private theorem branch_step [DecidableEq ι] {w pc target nextPc b₁ b₂ : ℕ} {p : Program σ B r}
    {cond : Cond r} {x : Data ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hbr : p[pc]? = some (.branch cond target))
    (hnext : DemonicHaltsPeak w p ⟨nextPc, x⟩ post b₁)
    (hgo : (if cond.Holds ⟨x.regs, fun _ => 0⟩ then target else pc + 1) = nextPc)
    (hb : b₁ + 1 ≤ b₂) :
    DemonicHaltsPeak w p ⟨pc, x⟩ post b₂ :=
  (DemonicHaltsPeak.branch hbr (hgo ▸ hnext)).mono (fun _ _ h => h) hb

private theorem assemble_sound_iter [DecidableEq ι] {w pc bodyPc n₁ n₂ contBound bodySize : ℕ}
    {p : Program σ B r} {cond : Cond r} {target : ℕ} {x : Data ι r}
    {mid : Data ι r → (ι → ℕ) → Prop} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hbr : p[pc]? = some (.branch cond target))
    (hgo : (if cond.Holds ⟨x.regs, fun _ => 0⟩ then target else pc + 1) = bodyPc)
    (hback : p[bodyPc + bodySize]? = some (.jump pc))
    (ihb : ∀ {post' : AddressSpaceStore ι → (ι → ℕ) → Prop} {cb : ℕ},
      (∀ y peak₁, mid y peak₁ →
        DemonicHaltsPeak w p ⟨bodyPc + bodySize, y⟩
          (fun fin peak₂ => post' fin (fun t => max (peak₁ t) (peak₂ t))) cb) →
      DemonicHaltsPeak w p ⟨bodyPc, x⟩ post' (n₁ + cb))
    (ihl : ∀ y peak₁, mid y peak₁ →
      DemonicHaltsPeak w p ⟨pc, y⟩
        (fun fin peak₂ => post fin (fun t => max (peak₁ t) (peak₂ t))) (n₂ + contBound)) :
    DemonicHaltsPeak w p ⟨pc, x⟩ post (n₁ + n₂ + 2 + contBound) := by
  refine (DemonicHaltsPeak.branch hbr (bound := n₁ + (n₂ + contBound + 1)) ?_).mono
    (fun _ _ h => h) (by omega)
  rw [hgo]
  exact ihb fun y peak₁ hy => .jump hback (ihl y peak₁ hy)

private theorem CodeExecPeak.frontier_le [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post bound) :
    CodeExecPeak w c x
      (fun y peak => post y peak ∧ ∀ t, (y.addressSpaces t).frontier ≤ peak t) bound := by
  induction hc with
  | skip h => exact .skip ⟨h, fun _ => le_rfl⟩
  | op heval h => exact .op heval ⟨h, fun t => Op.eval_frontier_le heval t⟩
  | grow hfit h => exact .grow hfit fun v t' hpush => ⟨h v t' hpush, fun _ => le_rfl⟩
  | seq _ _ ih₁ ih₂ =>
    exact .seq ih₁ fun y peak₁ ⟨hy, _⟩ =>
      (ih₂ y peak₁ hy).mono (fun _ _ ⟨hz, hle⟩ =>
        ⟨hz, fun t => (hle t).trans (Nat.le_max_right _ _)⟩) le_rfl
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc h => exact .loop_exit hc ⟨h, fun _ => le_rfl⟩
  | loop_iter hc _ _ ihb ihl =>
    exact .loop_iter hc ihb fun y peak₁ ⟨hy, _⟩ =>
      (ihl y peak₁ hy).mono (fun _ _ ⟨hz, hle⟩ =>
        ⟨hz, fun t => (hle t).trans (Nat.le_max_right _ _)⟩) le_rfl
  | loopUntil_exit hc h => exact .loopUntil_exit hc ⟨h, fun _ => le_rfl⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    exact .loopUntil_iter hc ihb fun y peak₁ ⟨hy, _⟩ =>
      (ihl y peak₁ hy).mono (fun _ _ ⟨hz, hle⟩ =>
        ⟨hz, fun t => (hle t).trans (Nat.le_max_right _ _)⟩) le_rfl
  | mono _ hpost hb ih => exact ih.mono (fun y peak ⟨hy, hle⟩ => ⟨hpost y peak hy, hle⟩) hb

/-- **Assembly soundness.** Any `CodeExecPeak` derivation for `c` embeds inside any flat program
`p` containing `c.assemble pc` at `pc`, composing with any continuation `DemonicHaltsPeak` starting
at `pc + c.size` by adding step bounds and taking pointwise peak maxima. -/
theorem CodeExecPeak.assemble_sound [DecidableEq ι] {w pc bound contBound : ℕ}
    {c : Code σ B r} {x : Data ι r} {p : Program σ B r}
    {mid : Data ι r → (ι → ℕ) → Prop} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hp : Cslib.Program.Contains p pc (c.assemble pc))
    (hc : CodeExecPeak w c x mid bound)
    (hcont : ∀ y peak₁, mid y peak₁ →
      DemonicHaltsPeak w p ⟨pc + c.size, y⟩
        (fun fin peak₂ => post fin (fun t => max (peak₁ t) (peak₂ t))) contBound) :
    DemonicHaltsPeak w p ⟨pc, x⟩ post (bound + contBound) := by
  induction hc generalizing pc post contBound with
  | skip h =>
    simpa only [Cslib.Program.Code.size, Nat.add_zero, Nat.zero_add] using
      DemonicHaltsPeak.max_init_frontier_iff.mp (hcont _ _ h)
  | op heval h =>
    exact (DemonicHaltsPeak.op hp.head heval (hcont _ _ h)).mono (fun _ _ h => h) (by omega)
  | @grow d t _ x _ hfit h =>
    refine (DemonicHaltsPeak.grow hp.head hfit (bound := contBound) fun v t' hpush => ?_).mono
      (fun _ _ h => h) (by omega)
    obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
    refine (hcont _ _ (h v _ hpush)).le_peak.mono (fun _ peak ⟨hp', hle⟩ => ?_) le_rfl
    rwa [show (fun i => max (x.addressSpaces i).frontier (peak i)) = _ from funext fun i =>
      (Nat.max_eq_right (by
        rcases eq_or_ne i t with rfl | hne
        · exact (Nat.le_succ _).trans (by simpa [Data.set, Data.setAddressSpace] using (hle i).1)
        · simpa [Data.set, Data.setAddressSpace, Function.update_of_ne hne] using (hle i).1)).trans
        (Nat.max_eq_right (hle i).1).symm]
  | @seq c₁ c₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rw [Nat.add_assoc]
    exact ih₁ hp.append_left fun y peak₁ hy =>
      ih₂ y peak₁ hy (contains_after_assemble hp rfl) fun z peak₂ hz => by
        simpa only [Cslib.Program.Code.size, Nat.add_assoc, ← Nat.max_assoc] using hcont z _ hz
  | @branch_pos _ pos neg _ _ _ hcond _ ih =>
    have hpos :=
      (contains_after_assemble hp.cons_tail (k := pc + neg.size + 1) (by omega)).cons_tail
    exact branch_step hp.head (ih hpos fun y peak hy => by
      simpa only [Cslib.Program.Code.size,
        show pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) by omega] using
        hcont y peak hy) (by simp [hcond]) (by omega)
  | @branch_neg _ _ _ _ _ _ hcond _ ih =>
    have hj := (contains_after_assemble hp.cons_tail rfl).head
    exact branch_step hp.head (ih hp.cons_tail.append_left fun y peak hy => .jump hj (by
      simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hcont y peak hy))
      (by simp [hcond]) (by omega)
  | loop_exit hcond h =>
    have hskip : DemonicHaltsPeak w p ⟨pc + _ + 3, _⟩ post contBound :=
      DemonicHaltsPeak.max_init_frontier_iff.mp
        (by simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hcont _ _ h)
    exact branch_step hp.head (.jump hp.cons_tail.head hskip) (by simp [hcond]) (by omega)
  | @loop_iter _ body _ _ _ _ _ hcond _ _ ihb ihl =>
    have htl : Cslib.Program.Contains p (pc + 2) (body.assemble (pc + 2) ++ [.jump pc]) := by
      have h' := hp.cons_tail.cons_tail
      rwa [Nat.add_assoc] at h'
    have hback := (contains_after_assemble htl (k := pc + 2 + body.size) rfl).head
    exact assemble_sound_iter hp.head (by simp [hcond]) hback (ihb htl.append_left)
      fun y peak₁ hy => ihl y peak₁ hy hp fun z peak₂ hz => by
        simpa only [← Nat.max_assoc] using hcont z _ hz
  | loopUntil_exit hcond h =>
    have hskip : DemonicHaltsPeak w p ⟨pc + _ + 2, _⟩ post contBound :=
      DemonicHaltsPeak.max_init_frontier_iff.mp
        (by simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hcont _ _ h)
    exact branch_step hp.head hskip (by simp [hcond]) (by omega)
  | @loopUntil_iter _ body _ _ _ _ _ hcond _ _ ihb ihl =>
    have hback := (contains_after_assemble hp.cons_tail rfl).head
    exact assemble_sound_iter hp.head (by simp [hcond]) hback (ihb hp.cons_tail.append_left)
      fun y peak₁ hy => ihl y peak₁ hy hp fun z peak₂ hz => by
        simpa only [← Nat.max_assoc] using hcont z _ hz
  | mono _ hpost hb ih =>
    exact (ih hp fun y peak hy => hcont y peak (hpost y peak hy)).mono
      (fun _ _ h => h) (Nat.add_le_add_right hb contBound)

/-- Specialize `CodeExecPeak.assemble_sound` to `c.program`, charging one extra step for the
trailing `Instr.halt`. -/
theorem CodeExecPeak.program_halts [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post bound) :
    DemonicHaltsPeak w c.program ⟨0, x⟩ (fun fin peak => ∃ y, y.addressSpaces = fin ∧ post y peak)
      (bound + 1) := by
  have hp : Cslib.Program.Contains c.program 0 (c.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  refine hc.frontier_le.assemble_sound hp fun y peak ⟨hy, hle⟩ => .halt (by simp [Code.program]) ?_
  exact ⟨y, rfl, by rwa [show (fun t => max (peak t) (y.addressSpaces t).frontier) = peak from
    funext fun t => Nat.max_eq_left (hle t)]⟩

private theorem CodeExecPeak.exists_post [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} (h : CodeExecPeak w c x post bound) :
    ∃ y peak, post y peak := by
  induction h with
  | skip hp | op _ hp | loop_exit _ hp | loopUntil_exit _ hp => exact ⟨_, _, hp⟩
  | grow _ hp => exact ⟨_, _, hp 0 _ (AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩)⟩
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    obtain ⟨y, peak, hy⟩ := ih₁
    obtain ⟨z, peak₂, hz⟩ := ih₂ y peak hy
    exact ⟨z, _, hz⟩
  | branch_pos _ _ ih | branch_neg _ _ ih => exact ih
  | mono _ hpost _ ih =>
    obtain ⟨y, peak, hy⟩ := ih
    exact ⟨y, peak, hpost y peak hy⟩

/-- Decreasing-measure invariant rule for `Code.loop` bounded pointwise by `peakBound`. -/
theorem CodeExecPeak.loop_invariant [DecidableEq ι] {w stepBound : ℕ}
    {cond : Cond r} {body : Code σ B r} {x : Data ι r}
    (inv : Data ι r → Prop) (peakBound : ι → ℕ) (μ : Data ι r → ℕ)
    (hfront : ¬cond.Holds ⟨x.regs, fun _ => 0⟩ → ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hbody : ∀ s, inv s → cond.Holds ⟨s.regs, fun _ => 0⟩ →
      CodeExecPeak w body s
        (fun y peak => inv y ∧ μ y < μ s ∧ ∀ t, peak t ≤ peakBound t) stepBound)
    (hx : inv x) :
    CodeExecPeak w (.loop cond body) x
      (fun y peak => inv y ∧ ¬cond.Holds ⟨y.regs, fun _ => 0⟩ ∧ ∀ t, peak t ≤ peakBound t)
      (μ x * (stepBound + 2) + 2) := by
  induction x using (measure μ).wf.induction with
  | h s ih =>
    by_cases hc : cond.Holds ⟨s.regs, fun _ => 0⟩
    · have hb := (hbody s hx hc).frontier_le
      obtain ⟨_, _, ⟨_, hμpos, _⟩, _⟩ := hb.exists_post
      refine (hb.loop_iter hc (n₂ := (μ s - 1) * (stepBound + 2) + 2)
        fun y peak₁ ⟨⟨hy, hμ, hp₁⟩, hfy⟩ =>
          (ih y hμ (fun _ t => (hfy t).trans (hp₁ t)) hy).mono
            (fun z peak₂ ⟨hz, hzc, hp₂⟩ =>
              ⟨hz, hzc, fun t => Nat.max_le.mpr ⟨hp₁ t, hp₂ t⟩⟩)
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2)).mono
        (fun _ _ h => h) ?_
      cases hm : μ s with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
        omega
    · exact (CodeExecPeak.loop_exit
        (post := fun y peak => inv y ∧ ¬cond.Holds ⟨y.regs, fun _ => 0⟩ ∧ ∀ t, peak t ≤ peakBound t)
        hc ⟨hx, hc, hfront hc⟩).mono (fun _ _ hp => hp) (Nat.le_add_left _ _)

private theorem CodeExecPeak.mapAtoms [DecidableEq ι] {w bound : ℕ} {c : Code σ₁ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (f : Atom σ₁ B r → Atom σ₂ B' r)
    (hop : ∀ (o : Op σ₁ B r) (a b : Data ι r), o.eval w a = some b →
      ∃ o' : Op σ₂ B' r, f (.op o) = .op o' ∧ o'.eval w a = some b)
    (hgrow : ∀ (d : Fin r) (t : ι) (ht : (σ₁ t).canGrow = true),
      ∃ ht' : (σ₂ t).canGrow = true, f (.grow d t ht) = .grow d t ht')
    (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.map f id) x post bound := by
  induction h with
  | skip hp => exact .skip hp
  | @op o _ _ _ heval hp =>
    obtain ⟨o', hf, heval'⟩ := hop o _ _ heval
    simpa only [Cslib.Program.Code.map, hf] using CodeExecPeak.op heval' hp
  | @grow d t ht _ _ hfit hp =>
    obtain ⟨ht', hf⟩ := hgrow d t ht
    simpa only [Cslib.Program.Code.map, hf] using CodeExecPeak.grow (ht := ht') hfit hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc hp => exact .loop_exit hc hp
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl
  | loopUntil_exit hc hp => exact .loopUntil_exit hc hp
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb ihl
  | mono _ hpost hb ih => exact ih.mono hpost hb

/-- Weakening a structured program's address space signature preserves `CodeExecPeak` with zero step
overhead. -/
theorem CodeExecPeak.weaken [DecidableEq ι] {w bound : ℕ} {c : Code σ₁ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hσ : σ₁ ≤ σ₂) (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.weaken hσ) x post bound :=
  h.mapAtoms (Atom.weaken hσ)
    (fun o _ _ he => ⟨o.weaken hσ, rfl, by simpa using he⟩)
    (fun _ t ht =>
      let ⟨_, hgrow, _⟩ := hσ t
      ⟨hgrow ht, rfl⟩)

/-- Translating a structured program along a basis simulation preserves `CodeExecPeak` with zero
step overhead. -/
theorem CodeExecPeak.mapSimulates [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (φ : B.Simulates B') (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.mapSimulates φ) x post bound :=
  h.mapAtoms (Atom.mapSimulates φ)
    (fun o _ _ he => ⟨o.mapSimulates φ, rfl, Op.eval_mapSimulates_of_some φ he⟩)
    (fun _ _ ht => ⟨ht, rfl⟩)

/-- Translating a structured program along a basis homomorphism preserves `CodeExecPeak` with zero
step overhead. -/
theorem CodeExecPeak.mapOp [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (φ : B.Hom B') (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.mapOp φ) x post bound :=
  h.mapSimulates (.ofHom φ)

/-- Lift a deterministic, grow-free and `rand`-free `Cslib.Program.Exec` derivation into
`CodeExecPeak`, preserving the initial per-address-space frontiers as exact peaks. -/
theorem CodeExecPeak.of_program_exec [DecidableEq ι] {w n : ℕ} {c : Code σ B r}
    {x y₀ : Data ι r} (h : Cslib.Program.Exec (instructionSet w σ B r) c x y₀ n) :
    CodeExecPeak w c x (fun y peak => y = y₀ ∧ peak = fun t => (x.addressSpaces t).frontier) n := by
  let P (a b y : Data ι r) (peak : ι → ℕ) : Prop :=
    y = b ∧ peak = (fun t => (a.addressSpaces t).frontier) ∧
      ∀ t, (y.addressSpaces t).frontier ≤ (a.addressSpaces t).frontier
  have join {a b d : Data ι r} {c₂ : Code σ B r} {n₂ : ℕ}
      (ih₂ : CodeExecPeak w c₂ b (P b d) n₂) :
      ∀ y peak₁, P a b y peak₁ →
        CodeExecPeak w c₂ y (fun z peak₂ => P a d z (fun t => max (peak₁ t) (peak₂ t))) n₂ := by
    rintro _ _ ⟨rfl, rfl, hle₁⟩
    exact ih₂.mono (fun _ _ ⟨hz, hpk, hle₂⟩ =>
      ⟨hz, hpk ▸ funext fun t => Nat.max_eq_left (hle₁ t),
        fun t => (hle₂ t).trans (hle₁ t)⟩) le_rfl
  refine (Cslib.Program.Exec.rec (I := instructionSet w σ B r)
    (motive := fun c a b n _ => CodeExecPeak w c a (P a b) n)
    (skip := .skip ⟨rfl, rfl, fun _ => le_rfl⟩)
    (op := fun {a _ _} ho => match a, ho with
      | .op _, ho => .op ho ⟨rfl, rfl, Op.eval_frontier_le ho⟩)
    (seq := fun _ _ ih₁ ih₂ => ih₁.seq (join ih₂))
    (branch_pos := fun hc _ ih => ih.branch_pos hc)
    (branch_neg := fun hc _ ih => ih.branch_neg hc)
    (loop_exit := fun hc => .loop_exit hc ⟨rfl, rfl, fun _ => le_rfl⟩)
    (loop_iter := fun hc _ _ ihb ihl => ihb.loop_iter hc (join ihl))
    (loopUntil_exit := fun hc => .loopUntil_exit hc ⟨rfl, rfl, fun _ => le_rfl⟩)
    (loopUntil_iter := fun hc _ _ ihb ihl => ihb.loopUntil_iter hc (join ihl))
    h).mono (fun _ _ ⟨hy, hp, _⟩ => ⟨hy, hp⟩) le_rfl

end Cslib.WordRAM.AddressSpace

end
