/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Compile

/-!
# Structural size and width-blindness lemmas for `WordRAM.Code`

One-step definitional unfolding lemmas for `Cslib.Program.Code.size` on `WordRAM.Code`
constructors (`op`, `seq`, `branch`), together with converse width-blindness lemmas lifting
`¬(c.program out).ReadsWidth` back to `¬c.ReadsWidth`. These let compositional program proofs
avoid expanding large subprograms during `simp` or kernel reduction (alongside
`Cslib.WordRAM.Code.length_program` from `CslibFrontier.Computability.WordRAM.FlatEndpoint`).

## Main results

* `Cslib.WordRAM.Code.not_readsWidth_of_ops`: a structured `Code` is width-blind whenever every
  lowered operation in `c.ops` is width-blind.
* `Cslib.WordRAM.Code.not_readsWidth_of_program`: converse of `Code.not_readsWidth_program`,
  recovering `¬c.ReadsWidth` from `¬(c.program out).ReadsWidth`.
* `Cslib.WordRAM.Code.size_op`, `Cslib.WordRAM.Code.size_seq`, `Cslib.WordRAM.Code.size_branch`:
  single-step size equations for `Code.op`, `Code.seq`, and `Code.branch`.
-/

public section

namespace Cslib.WordRAM

/-- A structured word-RAM program does not inspect physical word width whenever every lowered
operation occurring in `c.ops` is width-blind. -/
theorem Code.not_readsWidth_of_ops {B : Basis} {r : ℕ} {c : Code B r}
    (hops : ∀ o ∈ c.ops, ¬((flatMachine 0 B r).op o).ReadsWidth) : ¬c.ReadsWidth := by
  induction c using Code.induct with
  | skip | rand _ _ => exact id
  | op o =>
    exact fun hr =>
      hops (Sum.inl o) (List.mem_singleton.2 rfl)
        (by simpa [flatMachine, Instr.ReadsWidth, Code.ReadsWidth] using hr)
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    rintro (hr | hr)
    · exact ih₁ (fun o ho => hops o (List.mem_append.2 (.inl ho))) hr
    · exact ih₂ (fun o ho => hops o (List.mem_append.2 (.inr ho))) hr
  | loop _ _ ih | loopUntil _ _ ih => exact ih hops

/-- Converse of `Code.not_readsWidth_program`: if the compiled flat program `c.program out` does
not inspect physical word width, neither does the structured source `c`. -/
theorem Code.not_readsWidth_of_program {B : Basis} {r : ℕ} {c : Code B r} {out : Fin r}
    (h : ¬(c.program out).ReadsWidth) : ¬c.ReadsWidth :=
  Code.not_readsWidth_of_ops <|
    (Cslib.Program.Code.forall_mem_assemble_iff (flatMachine 0 B r) c 0
      (fun i => ¬i.ReadsWidth) (fun _ => id) (fun _ _ => id)).1
      (fun i hi hr => h ⟨i, List.mem_append.2 (.inl hi), hr⟩)

/-- A single primitive operation has assembled size `1`. -/
theorem Code.size_op {B : Basis} {r : ℕ} (o : Op B r) : (Code.op o).size = 1 := rfl

/-- Sequential composition sums the assembled sizes of its two subprograms. -/
theorem Code.size_seq {B : Basis} {r : ℕ} (a b : Code B r) :
    (Code.seq a b).size = a.size + b.size := rfl

/-- Conditional branching has assembled size `b.size + a.size + 2`. -/
theorem Code.size_branch {B : Basis} {r : ℕ} (c : Cond r) (a b : Code B r) :
    (Code.branch c a b).size = b.size + a.size + 2 := rfl

end Cslib.WordRAM
