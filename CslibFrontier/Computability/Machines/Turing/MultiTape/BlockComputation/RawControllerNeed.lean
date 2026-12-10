/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerQuery

/-!
# Request-decoding lemmas for `RawController.need` on `RawController.ofCfg`

Shared lemmas decoding the `RawController.need` request emitted by a canonical
`RawController.ofCfg` state in `.call` and `.ret` modes, reused by `ConcreteSupplierCorrect`
and `UnboundedCircuitSpace.Evaluator`.

## Main results

* `Turing.MultiTapePTM.BlockComputation.need_ofCfg_call`: request emitted in `.call` mode.
* `Turing.MultiTapePTM.BlockComputation.need_ofCfg_ret`: request emitted in `.ret` mode on a
  finished non-undo stack frame.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation

open Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed

/-- In `.call` mode, `RawController.need` emits a tag-`0` node lookup along `Iter.path stack`. -/
theorem need_ofCfg_call {p d r : ℕ} [Fact p.Prime]
    (S : Cslib.TreeEval.Ary.State (ZMod p) d r) (stack : List (Iter.Frame (ZMod p) d))
    (c : ZMod p) (target : Fin (d + 1)) :
    RawController.need p d r (RawController.ofCfg ⟨S, stack, .call c target⟩) =
      some (0, (Iter.path stack).map Fin.val, [], 0) := by
  have hv := RawController.validBank_ofRegs (Fact.out : p.Prime).two_le S
  simp only [RawController.need, RawController.ofCfg, hv, ↓reduceIte,
    RawController.needCore, RawController.State.stack, RawController.ofMode,
    RawController.path_ofFrame]

/-- In `.ret` mode on a non-undo frame whose last child has finished, `RawController.need` emits
a tag-`1` gate request for the cyclic child-register point. -/
theorem need_ofCfg_ret {p d r : ℕ} [Fact p.Prime]
    (S : Cslib.TreeEval.Ary.State (ZMod p) d r) (fr : Iter.Frame (ZMod p) d)
    (stack : List (Iter.Frame (ZMod p) d))
    (hu : fr.undo = false) (hc : ¬fr.child.val + 1 < d) :
    RawController.need p d r (RawController.ofCfg ⟨S, fr :: stack, .ret⟩) =
      some (1, (Iter.path stack).map Fin.val,
        RawController.point d r fr.target.val (RawController.ofRegs S), 0) := by
  have hv := RawController.validBank_ofRegs (Fact.out : p.Prime).two_le S
  simp only [RawController.need, RawController.ofCfg, hv, ↓reduceIte,
    RawController.needCore, RawController.State.bank, RawController.Frame.undo,
    RawController.Frame.target, RawController.ofMode, List.map_cons, RawController.ofFrame,
    hu, hc, decide_false, Bool.false_or, Bool.false_eq_true, RawController.path_ofFrame]

end Turing.MultiTapePTM.BlockComputation
