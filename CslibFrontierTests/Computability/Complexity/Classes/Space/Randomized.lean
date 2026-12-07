/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Space.Randomized

/-!
# Client Witnesses for Parametric Randomized Space (`RPSPACE` and `BPSPACE`)
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.Randomized

open Cslib.Complexity

theorem rpspace_log2_eq_rl {α : Type} (enc : α ↪ List Bool) :
    RPSPACE enc Nat.log2 = RL enc :=
  RPSPACE_log2_eq_RL

theorem bpspace_log2_eq_bpl {α : Type} (enc : α ↪ List Bool) :
    BPSPACE enc Nat.log2 = BPL enc :=
  BPSPACE_log2_eq_BPL

theorem dspace_subset_bpspace {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ) :
    DSPACE enc s ⊆ BPSPACE enc s :=
  fun _ h => RPSPACE_subset_BPSPACE (DSPACE_subset_RPSPACE h)

theorem rpspace_subset_nspace {α : Type} (enc : α ↪ List Bool) (s : ℕ → ℕ) :
    RPSPACE enc s ⊆ NSPACE enc s :=
  fun _ h => RPSPACE_subset_NSPACE h

end CslibFrontierTests.Computability.Complexity.Classes.Space.Randomized
