/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Dichotomy
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.UpperBound

/-! Tests for the `2 ^ O(√N)` syntactically multilinear circuit for the incidence-graph 2-CNF: its
size on three vertices, and the exponent `δ ≤ 1 / 2` of the bound from either case of ports. -/

public section

namespace CslibFrontierTests.IncidenceCNFUpperBound

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF Filter

-- On three vertices (`N = 6` bits), some syntactically multilinear circuit over `ℚ` computing the
-- multilinear representative has at most `8 · 33 = 264` gates.
example : ∃ A : Circuit (arithSignature ℚ) (3 + Nat.choose 3 2) 1,
    A.IsSyntacticallyMultilinear ∧ A.ComputesMultilinear (fn 3) ∧ A.size ≤ 264 := by
  obtain ⟨A, hA, hf, hs⟩ := exists_size_le_of_isSyntacticallyMultilinear ℚ 3
  exact ⟨A, hA, hf, hs.trans (by decide)⟩

-- The bound from either case of ports has an exponent at most `1 / 2`.
example (F K : Type) [Field F] [Field K] [Algebra F K] [Infinite K]
    (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
        A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size := by
  obtain ⟨δ, hδ, hb⟩ := exists_rpow_le_size_of_bound F K h
  exact ⟨δ, hδ, le_half_of_rpow_le_size F hb, hb⟩

end CslibFrontierTests.IncidenceCNFUpperBound
