/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

-- `import all` lets the tests inspect the rotation of the noncomputable quotient.
import all CslibFrontier.Foundations.Combinatorics.Expander.QuotientPoincare

/-! # Occupied darts and padding loops in a fiber quotient -/

set_option linter.privateModule false

namespace Cslib.RotationMap

private def oneEdge : RotationMap Bool Unit where
  rot p := (!p.1, p.2)
  rot_involutive := by
    rintro ⟨v, d⟩
    simp

private def firstSlot : Bool ↪ Bool × Bool where
  toFun v := (v, false)
  inj' _ _ h := congrArg Prod.fst h

-- The first slot follows the edge at either endpoint.
example (v : Bool) :
    (oneEdge.fiberQuotient firstSlot).rot (v, (false, ())) = (!v, (false, ())) := by
  change ((oneEdge.rot_involutive.toPerm _).viaEmbedding (dartEmbedding firstSlot))
    (dartEmbedding firstSlot (v, ())) = _
  rw [Equiv.Perm.viaEmbedding_apply]
  rfl

-- The second slot is unused, so its dart is fixed at either endpoint.
example (v : Bool) :
    (oneEdge.fiberQuotient firstSlot).rot (v, (true, ())) = (v, (true, ())) := by
  change ((oneEdge.rot_involutive.toPerm _).viaEmbedding (dartEmbedding firstSlot))
    (v, (true, ())) = _
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨p, h⟩
  exact Bool.false_ne_true (congrArg (fun d : Bool × (Bool × Unit) => d.2.1) h)

end Cslib.RotationMap
