/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting

/-!
# Tests for `Oracle.BQP.Counting`

Concrete checks for `BQPWithOracle_subset_PPWithOracle`, `BQPWithOracle_subset_PSPACE`, and the
`PSPACE`-complete and `TQBF` oracle collapses of `BQPWithOracle` and `BPPWithOracle`.
-/

public section

namespace CslibFrontierTests.OracleBQPCounting

open Cslib.Complexity Turing.MultiTapeTM

example : ({[true]} : Set (List Bool)) ∈ PPWithOracle {[true]} encBits :=
  BQPWithOracle_subset_PPWithOracle {[true]} encBits
    (PWithOracle_subset_BQPWithOracle {[true]} encBits (mem_PWithOracle_self {[true]}))

example : (encQBF '' TQBF) ∈ PSPACE encBits :=
  BQPWithOracle_subset_PSPACE image_TQBF_mem_PSPACE
    (PWithOracle_subset_BQPWithOracle (encQBF '' TQBF) encBits
      (mem_PWithOracle_self (encQBF '' TQBF)))

example {α : Type} (enc : α ↪ List Bool) :
    BQPWithOracle (encQBF '' TQBF) enc = PSPACE enc :=
  BQPWithOracle_eq_PSPACE image_TQBF_pspaceComplete enc

example {α : Type} (enc : α ↪ List Bool) :
    BPPWithOracle (encQBF '' TQBF) enc = PSPACE enc :=
  BPPWithOracle_eq_PSPACE image_TQBF_pspaceComplete enc

example {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (encQBF '' TQBF) enc = BQPWithOracle (encQBF '' TQBF) enc :=
  PWithOracle_eq_BQPWithOracle image_TQBF_pspaceComplete enc

example : BQPWithOracle (encQBF '' TQBF) encBits = NPWithOracle (encQBF '' TQBF) encBits :=
  BQPWithOracle_image_TQBF_eq_NPWithOracle encBits

example : BPPWithOracle (encQBF '' TQBF) encBits = BQPWithOracle (encQBF '' TQBF) encBits :=
  BPPWithOracle_image_TQBF_eq_BQPWithOracle encBits

example : ∃ A : Set (List Bool), BQPWithOracle A encBits = NPWithOracle A encBits :=
  exists_BQPWithOracle_eq_NPWithOracle

example : ∃ A : Set (List Bool), BPPWithOracle A encBits = BQPWithOracle A encBits :=
  exists_BPPWithOracle_eq_BQPWithOracle

end CslibFrontierTests.OracleBQPCounting
