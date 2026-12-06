/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.TimeBound
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for the quasilinear reduction for any time bound

A module client of `CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.TimeBound`: the
empty language is in nondeterministic time `n ^ k` for some `k`, so it reduces to `ThreeSAT` by a
polynomial-time map whose formulas are quasilinear in `n ^ k + n + 2` and never satisfiable.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.TimeBound

open Cslib Cslib.Complexity Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

example : ∃ (k c : ℕ) (f : List Bool → CNF ℕ), ComputableInPolyTime f encBits encCNF ∧
    ∀ x : List Bool, f x ∉ ThreeSAT ∧
      (f x).length ≤ c * (x.length ^ k + x.length + 2) *
        Nat.log 2 (x.length ^ k + x.length + 2) ^ 3 := by
  obtain ⟨k, hk⟩ := mem_NP_iff_exists_mem_NTIME.1 (P_subset_NP (empty_mem_P (enc := encBits)))
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
    fun_prop
  obtain ⟨c, f, hf, h⟩ := exists_cnf_of_mem_NTIME hk ((unary_pow k).comp hlen)
  refine ⟨k, c, f, hf, fun x => ?_⟩
  obtain ⟨hmem, hsize, -⟩ := h x
  exact ⟨fun hs => hmem.2 hs, hsize⟩

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.TimeBound
