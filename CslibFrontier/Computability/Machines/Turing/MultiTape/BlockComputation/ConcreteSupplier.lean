/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateReplyBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NodeReply
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Tactic.Space

/-!
# Concrete native requests for the uniform raw evaluator

Node requests return the existing paid node reply. Gate requests initialize the existing routed
gate-vector supplier on the same original input. Runtime alphabet and assignment capacity are
stored explicitly; initialization does not expand binary chunk-width metadata into an alphabet
or a vector. The existing gate-reply machine, answer and encoding serve both request kinds.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ConcreteSupplier

open MultiTapeTM MultiTapeTM.ComputableInSpace Cslib.TreeEval.Ary.Packed

variable {k s : ℕ} {Q : Type}

/-- Input length, block width, schedule, horizon, chunk width, alphabet and paid capacity. -/
abbrev Context := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The raw evaluator's actual request, including its runtime field/arity/count header. -/
abbrev Args := RawController.Query.RequestArgs Context

/-- Seven explicitly retained binary metadata registers. -/
@[expose] noncomputable def encContext : Context ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat (encProd encNat encNat)))))

/-- Reuse the raw evaluator's concrete request encoding. -/
@[expose] noncomputable def encArgs : Args ↪ List Bool :=
  RawController.Query.encRequestArgs encContext

/-- Pass the actual path and paid source-vector metadata to node classification. -/
@[expose] def nodeArgs : Args → NodeReply.Args :=
  fun ((_, _, σ, q, m, _, limit), (_, _, r), (_, path, _, _)) =>
    ((σ, q, path), (limit, m, r))

/-- Pass the actual stored point to routed interpolation, retaining the supplied alphabet. -/
@[expose] def gateArgs : Args → QueryReplay.GateReply.Args :=
  fun ((N, b, σ, q, m, alphabet, limit), (p, d, r), (_, path, point, chunk)) =>
    ((σ, q, path), (⟨⟨N, b, σ, 0, m, chunk, r * m⟩,
      ⟨p, alphabet, d * r⟩, point, limit⟩, r))

/-- Node replies are immediate; gate requests enter the existing concrete gate supplier. -/
@[expose] def start (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    Args → QueryReplay.GateReply.State k Q := fun args =>
  let (_, _, (tag, _, _, _)) := args
  if tag = 0 then .inl (NodeReply.reply M e (nodeArgs args))
  else if tag = 1 then QueryReplay.GateReply.initial M e (gateArgs args)
  else .inl (0, [])

/-- Node argument extraction is native in actual request storage. -/
theorem nodeArgs_inSpace : ComputableInSpace nodeArgs encArgs NodeReply.encArgs
    (fun a => (encArgs a).length) := by
  unfold encArgs encContext NodeReply.encArgs
  space [nodeArgs]

/-- Gate argument extraction performs only binary products and retains the actual point. -/
theorem gateArgs_inSpace : ComputableInSpace gateArgs encArgs QueryReplay.GateReply.encArgs
    (fun a => (encArgs a).length) := by
  unfold encArgs encContext QueryReplay.GateReply.encArgs QueryReplay.GateVector.encParams
  have : ComputableInSpace (fun a : Args =>
      QueryGate.Params.mk
        ⟨a.1.1, a.1.2.1, a.1.2.2.1, 0, a.1.2.2.2.2.1, a.2.2.2.2.2, a.2.1.2.2 * a.1.2.2.2.2.1⟩
        ⟨a.2.1.1, a.1.2.2.2.2.2.1, a.2.1.2.1 * a.2.1.2.2⟩ a.2.2.2.2.1 a.1.2.2.2.2.2.2)
      (RawController.Query.encRequestArgs (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat (encProd encNat encNat)))))))
      (QueryGate.encParams QueryReplay.Interpolation.encContext)
      (fun a => (RawController.Query.encRequestArgs (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat (encProd encNat encNat)))))) a).length) :=
    QueryGate.encParams_mk_budget QueryReplay.Interpolation.encContext
      (QueryReplay.Interpolation.encContext_mk_budget (by space) (by space) (by space) (by space)
        (by space) (by space) (by space))
      (QueryGate.encGridParams_mk_budget (by space) (by space) (by space)) (by space) (by space)
  space [gateArgs]

variable [Finite Q]

/-- Request dispatch and concrete supplier initialization use native linear local space. -/
theorem start_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpace (start M e) encArgs QueryReplay.GateReply.encState
      (fun a => (encArgs a).length) := by
  have := budget_comp_linear (NodeReply.reply_inSpace M e) nodeArgs_inSpace
  have := budget_comp_linear (QueryReplay.GateReply.initial_inSpace M e) gateArgs_inSpace
  unfold encArgs encContext QueryReplay.GateReply.encState
  space [start]

end Turing.MultiTapePTM.BlockComputation.ConcreteSupplier
