/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Defs
public import CslibFrontier.Computability.Program.Assemble

/-!
# Structured Generic RAM programs

`Code` uses the shared structured control flow and its exact costs. A test has a true
outcome and a false outcome. A fault cannot justify either branch. Assembly reuses the
shared assembler and keeps the executed instruction count once the code labels fit.

## Main definitions

* `Code`: shared statements specialized to Generic RAM instructions and tests.
* `Code.program`: assemble a statement and append a halt.

## Main results

* `Exec.runs_program`: the assembled statement reaches its halt at the structured cost.
* `Exec.executes`: executing the halt adds one instruction.
* `Exec.mem_eq_of_no_store`: a statement with no stores preserves memory.
-/

public section

namespace Cslib.GenericRAM

variable {M : Model} {r : ℕ}

/-- The Generic RAM data semantics for shared structured programs. -/
abbrev instructionSet (k : M.Config) (r : ℕ) : Cslib.Program.InstructionSet where
  Data := Data M r
  Op := Op M r
  Test := Cond M r
  eval o x := o.eval k x
  Holds t x := t.eval k x = some true
  Rejects t x := t.eval k x = some false
  rejects_not_holds := by
    intro t x hf ht
    cases hf.symm.trans ht

/-- Structured statements with the Generic RAM's data instructions and tests. -/
abbrev Code (M : Model) (r : ℕ) := Cslib.Program.Code (Op M r) (Cond M r)

/-- Successful structured execution, with the exact assembled instruction count. -/
abbrev Exec (k : M.Config) (c : Code M r) :=
  Cslib.Program.Exec (instructionSet k r) c

/-- Successful structured execution within an instruction budget. -/
abbrev ExecWithin (k : M.Config) (c : Code M r) :=
  Cslib.Program.ExecWithin (instructionSet k r) c

private def TargetsWithin (limit : ℕ) : Instr M r → Prop
  | .jump target | .branch _ target => target ≤ limit
  | _ => True

private theorem TargetsWithin.mono {a b : ℕ} {i : Instr M r} (h : TargetsWithin a i)
    (hab : a ≤ b) : TargetsWithin b i := by
  cases i with
  | jump _ | branch _ _ => exact Nat.le_trans h hab
  | op _ | halt _ => trivial

private theorem mem_of_fetch {p : Program M r} {pc : ℕ} {i : Instr M r}
    (h : p[pc]? = some i) : i ∈ p := by
  obtain ⟨hp, hi⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hi]
  exact List.getElem_mem hp

private abbrev flatMachine (k : M.Config) : Cslib.Program.FlatMachine (instructionSet (M := M) k r)
    where
  Instr := Instr M r
  op := .op
  goto := .jump
  jumpIf := .branch
  Step p s t :=
    (∀ i ≤ p.length, M.validPC k i = true) →
    (∀ i ∈ p, TargetsWithin p.length i) →
    Next k p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc o x y hp ho hpc _
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    change o.eval k x = some y at ho
    simp [Next, step, hhere, hp, ho, Outcome.continue, hpc (pc + 1) h]
  step_goto := by
    intro p pc label x hp hpc hj
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    have hl : label ≤ p.length := hj _ (mem_of_fetch hp)
    simp [Next, step, hhere, hp, Outcome.continue, hpc label hl]
  step_jumpIf_pos := by
    intro p pc label t x hp ht hpc hj
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    have hl : label ≤ p.length := hj _ (mem_of_fetch hp)
    change t.eval k x = some true at ht
    simp [Next, step, hhere, hp, ht, Outcome.continue, hpc label hl]
  step_jumpIf_neg := by
    intro p pc label t x hp ht hpc _
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    change t.eval k x = some false at ht
    simp [Next, step, hhere, hp, ht, Outcome.continue, hpc (pc + 1) h]

/-- Assemble at a specified instruction label. The emitted instructions are independent of the
configuration used to certify the execution. -/
def Code.assemble (c : Code M r) (pc : ℕ) (k : M.Config) : Program M r :=
  Cslib.Program.Code.assemble (flatMachine k) c pc

theorem Code.assemble_config (c : Code M r) (pc : ℕ) (k k' : M.Config) :
    c.assemble pc k = c.assemble pc k' := by
  induction c generalizing pc <;> simp_all [Code.assemble, Cslib.Program.Code.assemble]

@[simp] theorem Code.length_assemble (c : Code M r) (pc : ℕ) (k : M.Config) :
    (c.assemble pc k).length = c.size := by
  exact Cslib.Program.Code.length_assemble (flatMachine k) c pc

/-- Append a halt returning the given register. The assembly configuration can be fixed once
for the resulting program. -/
@[expose] def Code.program (c : Code M r) (out : Fin r) (k : M.Config) : Program M r :=
  c.assemble 0 k ++ [.halt out]

private theorem Code.targets_assemble (c : Code M r) (pc : ℕ) (k : M.Config)
    {i : Instr M r} (hi : i ∈ c.assemble pc k) : TargetsWithin (pc + c.size) i := by
  induction c generalizing pc with
  | skip => simp [Code.assemble, Cslib.Program.Code.assemble] at hi
  | op o =>
    have he : i = .op o := by simpa [Code.assemble, Cslib.Program.Code.assemble] using hi
    subst i
    trivial
  | seq c d hc hd =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_append] at hi
    rcases hi with hi | hi
    · exact (hc _ hi).mono (by simp)
    · simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hd _ hi
  | branch t pos neg hpos hneg =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hn) | rfl | hp
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (hneg _ hn).mono (by simp only [Cslib.Program.Code.size]; omega)
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (hpos _ hp).mono (by simp only [Cslib.Program.Code.size]; omega)
  | loop t body ih =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | hb) | rfl
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (ih _ hb).mono (by simp only [Cslib.Program.Code.size]; omega)
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
  | loopUntil t body ih =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | hb) | rfl
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (ih _ hb).mono (by simp only [Cslib.Program.Code.size]; omega)
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega

/-- Execute the assembled code up to its halt, using exactly the structured instruction count.
The bound includes one label past the halt, so all possible advancing labels are valid. -/
theorem Exec.runs_program {k k₀ : M.Config} {c : Code M r} {x y : Data M r} {n : ℕ}
    (h : Exec k c x y n) (out : Fin r) (hpc : ∀ i ≤ c.size + 1, M.validPC k i = true) :
    Runs k (c.program out k₀) ⟨0, x⟩ ⟨c.size, y⟩ n := by
  have run := Cslib.Program.Exec.runs (flatMachine k) h [] [.halt out]
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at run
  change Relation.RelatesInSteps
    (fun s t : ℕ × Data M r =>
      (∀ i ≤ (c.program out k).length, M.validPC k i = true) →
      (∀ i ∈ c.program out k, TargetsWithin (c.program out k).length i) →
      Next k (c.program out k) ⟨s.1, s.2⟩ ⟨t.1, t.2⟩)
    (0, x) (c.size, y) n at run
  have hlength : (c.program out k).length = c.size + 1 := by simp [Code.program]
  have hj : ∀ i ∈ c.program out k, TargetsWithin (c.program out k).length i := by
    intro i hi
    rw [Code.program, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact (c.targets_assemble 0 k hi).mono (by rw [hlength]; omega)
    · trivial
  have hr : Runs k (c.program out k) ⟨0, x⟩ ⟨c.size, y⟩ n :=
    run.map (fun s : ℕ × Data M r => (⟨s.1, s.2⟩ : State M r))
      (fun _ _ hstep => hstep (by simpa only [hlength] using hpc) hj)
  simpa only [Code.program, c.assemble_config 0 k k₀] using hr

/-- The final instruction of a compiled program returns the chosen register when admissible. -/
theorem Code.step_halt (c : Code M r) {k k₀ : M.Config} (out : Fin r) (x : Data M r)
    (hpc : M.validPC k c.size = true) (hvalue : M.validMove k (x.regs out) = true) :
    step k (c.program out k₀) ⟨c.size, x⟩ = .halt (x.regs out) := by
  have hp : (c.program out k₀)[c.size]? = some (.halt out) := by
    simp [Code.program]
  simp [step, hpc, hp, hvalue]

/-- The compiled program returns the final register value, charging one more step for halt. -/
theorem Exec.executes {k k₀ : M.Config} {c : Code M r} {x y : Data M r} {n : ℕ}
    (h : Exec k c x y n) (out : Fin r) (hpc : ∀ i ≤ c.size + 1, M.validPC k i = true)
    (hvalue : M.validMove k (y.regs out) = true) :
    Executes k (c.program out k₀) ⟨0, x⟩ (y.regs out) (n + 1) :=
  Executes.of_runs (h.runs_program out hpc) (.halt (c.step_halt out y (hpc _ (by omega)) hvalue))

/-- A load updates the destination register and preserves memory. -/
theorem Exec.load {k : M.Config} {x : Data M r} {dst addr : Fin r} {a : M.Address}
    (ha : M.address k (x.regs addr) = some a) (hv : M.validMove k (x.mem a) = true) :
    Exec k (.op (.load dst addr)) x (x.set dst (x.mem a)) 1 :=
  .op (by simp [Op.eval, ha, Data.move, hv])

/-- A store writes the addressed cell, leaving registers and other cells alone. -/
theorem Exec.store {k : M.Config} {x : Data M r} {addr src : Fin r} {a : M.Address}
    (ha : M.address k (x.regs addr) = some a) (hv : M.validMove k (x.regs src) = true) :
    Exec k (.op (.store addr src)) x (x.write a (x.regs src)) 1 :=
  .op (by simp [Op.eval, ha, hv])

private theorem Data.mem_eq_of_put {k : M.Config} {x y : Data M r} {i : Fin r} {v : M.Value}
    (h : x.put k i v = some y) : y.mem = x.mem := by
  unfold Data.put at h
  split at h
  · cases h
    rfl
  · cases h

private theorem Data.mem_eq_of_move {k : M.Config} {x y : Data M r} {i : Fin r} {v : M.Value}
    (h : x.move k i v = some y) : y.mem = x.mem := by
  unfold Data.move at h
  split at h
  · cases h
    rfl
  · cases h

/-- Structured code with no store instruction preserves the whole memory. -/
theorem Exec.mem_eq_of_no_store {k : M.Config} {c : Code M r} {x y : Data M r} {n : ℕ}
    (h : Exec k c x y n) (hs : ∀ a b, Op.store a b ∉ c.ops) : y.mem = x.mem := by
  refine Cslib.Program.Exec.invariant_ops (I := instructionSet k r)
    (fun z : Data M r => z.mem = x.mem) h ?_ rfl
  intro o ho z z' he hz
  refine Eq.trans ?_ hz
  change o.eval k z = some z' at he
  cases o with
  | const d c =>
    obtain ⟨v, _, hp⟩ := Option.bind_eq_some_iff.mp he
    exact Data.mem_eq_of_put hp
  | copy d s => exact Data.mem_eq_of_move he
  | alu f d args =>
    obtain ⟨v, _, hp⟩ := Option.bind_eq_some_iff.mp he
    exact Data.mem_eq_of_put hp
  | load d a =>
    obtain ⟨u, _, hm⟩ := Option.bind_eq_some_iff.mp he
    exact Data.mem_eq_of_move hm
  | store a b => exact (hs a b ho).elim

end Cslib.GenericRAM
