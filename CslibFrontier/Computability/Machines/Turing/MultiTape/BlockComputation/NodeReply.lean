/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitNode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitialVector
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerNative
import CslibFrontier.Tactic.Space

/-!
# Native node replies for the implicit block evaluator

Node replies use the evaluator's existing tags: invalid zero, leaf one and gate two. A leaf
returns its packed source vector only when actual assignment-capacity storage pays its runtime
length. Gates return only a tag; gate interpolation is a separate supplier operation.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.NodeReply

open MultiTapeTM MultiTapeTM.ComputableInSpace
open Cslib.TreeEval.Ary.Packed
open scoped RawController

variable {k s : ℕ} {Q : Type}

/-- Actual path metadata and the paid source-vector parameters. -/
abbrev Args := ImplicitPath.WalkArgs × InitialVector.Args

/-- The raw path, schedule and all binary capacity/packing data are charged explicitly. -/
@[expose] noncomputable def encArgs : Args ↪ List Bool :=
  encProd ImplicitPath.encWalkArgs InitialVector.encArgs

/-- Produce exactly the raw evaluator's node-reply format, rejecting unpaid leaf vectors. -/
@[expose] def reply (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) : Args → RawController.Reply :=
  fun (address, (limit, m, r)) =>
    let tag := ImplicitNode.classify k address
    if tag = 1 then
      if r ≤ limit.size then ⟨1, InitialVector.values M e (limit, m, r)⟩ else ⟨0, []⟩
    else ⟨tag, []⟩

/-- Classification and paid leaf construction are native in actual encoded-argument space. -/
theorem reply_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpace (reply M e) encArgs RawController.encReply
      (fun a => (encArgs a).length) := by
  have := ImplicitNode.classify_inSpace k
  have := InitialVector.values_inSpace M e
  space [reply]

end Turing.MultiTapePTM.BlockComputation.NodeReply
