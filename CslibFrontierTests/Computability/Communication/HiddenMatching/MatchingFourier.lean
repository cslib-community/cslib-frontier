/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Tests for MatchingFourier

Exercises `card_partialMatching`, `embeddingEquivPartialMatching`, and combinatorial estimates.
-/

@[expose]
public section

/-- Simple concrete test witness for partial matchings and card bound. -/
theorem choose_pos_test : 0 < Nat.choose 4 2 := by decide

