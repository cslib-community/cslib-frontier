/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Distributed.Transport.OrderedByteStream
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-! Boundary and ordinary-import checks for the executable ordered-delivery model. -/

-- This module exports no test declarations.
set_option linter.privateModule false

namespace Cslib.Distributed.OrderedByteStream

-- A second byte arrives first and is discarded. The first byte is lost, retransmitted and
-- duplicated. The receiver accepts one copy, discards the late duplicate, then accepts the
-- retransmission of the second byte.
private def lossDuplicateReordering : List Action :=
  [.submit 42, .submit 93, .deliver 0, .drop 0, .retry 0, .duplicate 0,
    .deliver 1, .deliver 0, .retry 1, .deliver 0]

example : (lossDuplicateReordering.take 4).foldlM step start = some ⟨[42, 93], [], []⟩ := by rfl

-- Absent retry/deliver/duplicate are disabled, while an absent drop is an idle channel action.
example : step start (.retry 0) = none ∧ step start (.deliver 0) = none ∧
    step start (.duplicate 0) = none ∧ step start (.drop 0) = some start := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : ([42, 93] : List UInt8) <+: lossDuplicateReordering.filterMap Action.submittedByte? :=
  received_prefix_submitted (s := ⟨[42, 93], [42, 93], []⟩)
    ((LTS.foldlM_eq_some_iff_mTr step start _ _).mp (by rfl))

end Cslib.Distributed.OrderedByteStream
