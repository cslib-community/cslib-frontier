/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative

/-!
# Hard lengths for every full-basis circuit

A client picks an arbitrary minimum length. The same language and positive constant
work for every such choice, and every circuit computing the resulting slice is large.
-/

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM Filter

example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, ∃ n ≥ N, ∀ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single (L.slice n)) →
        c * n * Real.sqrt (Real.log n) < C.size := by
  obtain ⟨L, hL, c, hc, hhard⟩ := exists_mem_ENP_frequently_lt_circuitComplexity
  refine ⟨L, hL, c, hc, fun N => ?_⟩
  obtain ⟨n, hN, hn⟩ := frequently_atTop.1 hhard N
  exact ⟨n, hN, fun C hC => hn.trans_le (by exact_mod_cast complexity_le_of_computes C hC)⟩
