/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.SL2F4CayleyMixing

/-!
# Tests for Diaconis–Shahshahani Mixing on SL₂(𝔽₄)

Tests for `CslibFrontier/Foundations/GroupTheory/SL2F4CayleyMixing.lean`:
* Verifies order-class cardinalities (`card_class2A`, `card_class3A`, `card_class5`).
-/

namespace CslibFrontierTests.Foundations.GroupTheory.SL2F4CayleyMixing

open Cslib
open Cslib.GF4

example : class2A.card = 15 := by rw [card_class2A]
example : class3A.card = 20 := by rw [card_class3A]
example : class5.card = 24 := by rw [card_class5]

end CslibFrontierTests.Foundations.GroupTheory.SL2F4CayleyMixing
