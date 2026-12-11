/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Program.Assemble

/-!
# Recursive procedure bodies and their return labels

A `Body` contains ordinary Word-RAM code, branches, returns and self calls. At a call, the caller's
saved registers are captured before the argument code runs. Its continuation then has the restored
locals, the child's returned registers and the child's memory effects. A tail call re-enters the
current procedure using its current registers.

## Main definitions

* `Body` is the source syntax. `Block` replaces each call continuation with its table index.
* `Body.blocks` builds the entry and return blocks. `Body.Lowered` relates them to source bodies.

## Main results

* `Body.lowered_blocks` relates the source body to block zero. At every call site its return
  label identifies the block corresponding to the source continuation.
-/

public section

namespace Cslib.WordRAM.Procedure

/-- A recursive procedure over `r` programmer-visible registers. -/
inductive Body (r : ℕ) where
  /-- Return to the caller with the current register results and memory. -/
  | ret
  /-- Restart at the procedure's entry, reusing the current frame. -/
  | tail
  /-- Run ordinary structured RAM code before continuing. -/
  | exec (code : Code .standard r) (next : Body r)
  /-- Select a body by testing two registers. -/
  | branch (cond : Cond r) (yes no : Body r)
  /-- Save the caller's locals, prepare the arguments, call the entry, and resume here. -/
  | call (prepare : Code .standard r) (resume : Body r)

/-- A block of a procedure after the compiler assigns numeric return labels. -/
inductive Block (r : ℕ) where
  /-- Return to the label from the caller's frame. -/
  | ret
  /-- Jump to the procedure's entry. -/
  | tail
  /-- Run a native fragment before the rest of the block. -/
  | exec (code : Code .standard r) (next : Block r)
  /-- Select a subblock on the given test. -/
  | branch (cond : Cond r) (yes no : Block r)
  /-- Save the return label and caller's locals, prepare arguments and enter the procedure. -/
  | call (prepare : Code .standard r) (label : ℕ)

namespace Body

variable {r : ℕ}

/-- A procedure fragment's entry block and the return sites it contributes to the table. -/
structure Layout (r : ℕ) where
  /-- Executed on entering the source fragment. -/
  entry : Block r
  /-- Blocks resumed by calls inside the fragment, in label order. -/
  returns : List (Block r)

/-- Assign return labels to a fragment, starting at the first available label. -/
@[expose] def layout (base : ℕ) : Body r → Layout r
  | .ret => ⟨.ret, []⟩
  | .tail => ⟨.tail, []⟩
  | .exec c next =>
    let cont := layout base next
    ⟨.exec c cont.entry, cont.returns⟩
  | .branch cond yes no =>
    let left := layout base yes
    let right := layout (base + left.returns.length) no
    ⟨.branch cond left.entry right.entry, left.returns ++ right.returns⟩
  | .call prepare resume =>
    let cont := layout (base + 1) resume
    ⟨.call prepare base, cont.entry :: cont.returns⟩

/-- The entry at index zero followed by the return sites in source order. -/
@[expose] def blocks (body : Body r) : List (Block r) :=
  let compiled := layout 1 body
  compiled.entry :: compiled.returns

/-- The block represents the source body, including every continuation reachable by a return. -/
inductive Lowered (table : List (Block r)) : Body r → Block r → Prop where
  /-- Returning has no continuation within the current body. -/
  | ret : Lowered table .ret .ret
  /-- A tail call transfers to the root in both representations. -/
  | tail : Lowered table .tail .tail
  /-- The native fragment is preserved. -/
  | exec {next : Body r} {block : Block r} {c : Code .standard r} :
      Lowered table next block → Lowered table (.exec c next) (.exec c block)
  /-- Both alternatives of the register test are preserved. -/
  | branch {cond : Cond r} {yes no : Body r} {a b : Block r} :
      Lowered table yes a → Lowered table no b →
      Lowered table (.branch cond yes no) (.branch cond a b)
  /-- The return site contains exactly the continuation's block. -/
  | call {label : ℕ} {block : Block r} {resume : Body r} {prepare : Code .standard r} :
      table[label]? = some block → Lowered table resume block →
      Lowered table (.call prepare resume) (.call prepare label)

private theorem lowered_layout (body : Body r) (base : ℕ) (table : List (Block r))
    (hs : Cslib.Program.Contains table base (layout base body).returns) :
    Lowered table body (layout base body).entry := by
  induction body generalizing base with
  | ret => exact .ret
  | tail => exact .tail
  | exec _ _ ih => exact .exec (ih _ hs)
  | branch _ _ _ ih₁ ih₂ => exact .branch (ih₁ _ hs.append_left) (ih₂ _ hs.append_right)
  | call _ _ ih => exact .call hs.head (ih _ hs.cons_tail)

/-- The table starts with the procedure body and resolves every generated return label. -/
theorem lowered_blocks (body : Body r) :
    ∃ entry, body.blocks[0]? = some entry ∧ Lowered body.blocks body entry :=
  ⟨_, rfl, lowered_layout body 1 body.blocks ⟨[(layout 1 body).entry], [], by simp [blocks], rfl⟩⟩

end Body

end Cslib.WordRAM.Procedure
