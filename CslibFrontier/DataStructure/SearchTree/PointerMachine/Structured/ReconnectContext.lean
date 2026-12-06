/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.SearchTree.PointerMachine.ReconnectContext
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Reconnect

/-!
# Reconnecting a changed focus inside its context, for the structured program

`reconnect_context` is the theorem of `ReconnectContext` for `Structured.reconnect`: after a
focus of a linked tree is replaced by a nonempty tree with the same addresses, reconnecting it
restores the representation of the whole tree, with the result `ReconnectResult`.

## Main results

* `reconnect_context`: reconnection takes at most eight instructions.
-/

public section

namespace Cslib.DataStructure.SearchTree.PointerMachine.Structured

open Cslib.PointerMachine

variable {M : Model} {extra regs : ℕ}

/-- Reattach a nonempty replacement with the original focus's footprint. Every hypothesis
about the changed heap is local to the focus; the whole-tree conclusion is proved by the
program. The root case takes four instructions and a proper ancestor at most eight. -/
theorem reconnect_context (h : List (Record M (layout extra regs)))
    (s : State M (layout extra regs)) (cs : List (Frame M extra))
    (old new : BinaryTree (Label M extra))
    (rep : Represents h none (plug cs old)) (distinct : AddressesDistinct (plug cs old))
    (newRep : Represents s.heap (contextParent cs) new) (newDistinct : AddressesDistinct new)
    (same : addresses new = addresses old)
    (frame : ∀ a, a ∉ addresses old → s.heap[a]? = h[a]?)
    (oldNonempty : old ≠ .nil) (newNonempty : new ≠ .nil)
    (cursor : s.ptr 0 = root new) (saved : s.ptr 6 = root old)
    (rootReg : s.ptr 1 = root (plug cs old)) :
    ∃ t, ExecWithin reconnect s t 8 ∧ ReconnectResult s cs new t :=
  reconnect_context_of_steps h s cs old new rep distinct newRep newDistinct same frame
    oldNonempty newNonempty cursor saved rootReg
    (fun node read parent =>
      let ⟨t, run, rest⟩ := reconnect_root s node read parent
      ⟨t, run.mono (by omega), rest⟩)
    (reconnect_child s)

end Cslib.DataStructure.SearchTree.PointerMachine.Structured
