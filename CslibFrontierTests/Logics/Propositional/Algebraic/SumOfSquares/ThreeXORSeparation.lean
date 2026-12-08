/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
import Mathlib.Data.ZMod.Basic

/-!
# Concrete witnesses for `ThreeXORSeparation`

Exercises:
* A concrete 2-equation 3-XOR `(2, 1/2)` boundary expander on `4` variables (`{0, 1, 2}` and
  `{0, 1, 3}`): verifies `IsBoundaryExpander H 2`, `xorCNF` length `8` and clause length `3`,
  and instantiates `not_derives_xorParitySystem_empty_true` and
  `not_sos_refutableInDegree_xorParitySystem` (over `ℚ`).
* A concrete unsatisfiable 3-XOR CNF on `3` variables (`H 0 = H 1 = {0, 1, 2}`, opposite parities
  `b 0 = false`, `b 1 = true`, kernel `s = ![1, 1]`): verifies unsatisfiability and instantiates
  `exists_ns_refutation_xorCNF_of_charP_two` over `ZMod 2`.
* Concrete instantiation of `exists_unsat_rhs_of_lt` (`n = 3 < m = 4`) and the master
  `exists_threeXOR_ns_pc_vs_sos_separation` at `n = 2 ^ 48` over `ZMod 2`, `ℚ`, and `ℝ`.
-/

namespace CslibFrontierTests.ThreeXORSeparation

open Finset Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-! ### 1. Concrete 3-uniform boundary expander (`m = 2, n = 4`, `r = 2`) -/

/-- `{0, 1, 2}` and `{0, 1, 3}` form a concrete `(2, 1/2)` unique-boundary expander on `4`
variables (`#∂₁({0}) = 3`, `#∂₁({1}) = 3`, `#∂₁({0, 1}) = 2`), yielding a concrete 8-clause
3-CNF with `¬ Derives 0 ∅ true` and `¬ SOS.RefutableInDegree _ 0` over `ℚ`. -/
example :
    let H : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}]
    let b : Fin 2 → Bool := ![false, true]
    (∀ e, #(H e) = 3) ∧
    IsBoundaryExpander H 2 ∧
    (xorCNF H b).length = 8 ∧
    (∀ c ∈ xorCNF H b, c.length = 3) ∧
    ¬ (xorParitySystem H b).Derives 0 ∅ true ∧
    ¬ SOS.RefutableInDegree ((xorParitySystem H b).toPolys ℚ) 0 := by
  intro H b
  have hk : ∀ e : Fin 2, #(H e) = 3 := by decide
  have hExp : IsBoundaryExpander H 2 := by
    intro S hS1 _
    have hcases : S = {0} ∨ S = {1} ∨ S = {0, 1} := by
      revert S hS1; decide
    rcases hcases with rfl | rfl | rfl <;> decide
  exact ⟨hk, hExp, length_xorCNF_eq_four_mul hk b, fun c hc => length_of_mem_xorCNF hk b hc,
    not_derives_xorParitySystem_empty_true hExp (by decide) (by decide) b,
    not_sos_refutableInDegree_xorParitySystem (R := ℚ) hExp (by decide) (by decide) b⟩

/-! ### 2. Concrete unsatisfiable 3-XOR CNF & `NS(ZMod 2)` refutation witness -/

/-- Two identical 3-variable parity equations with opposite right-hand sides (`x₀ ⊕ x₁ ⊕ x₂ = 0`
and `x₀ ⊕ x₁ ⊕ x₂ = 1`) give an unsatisfiable 8-clause 3-CNF admitting an explicit `NS(ZMod 2)`
refutation of degree `≤ 3` and size `≤ 64`. -/
example :
    let H : Fin 2 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 2 → Bool := ![false, true]
    ¬ (xorCNF H b).Satisfiable ∧
    NS.RefutableInDegree ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin 3) (ZMod 2)) 3 ∧
    NS.RefutableInSize ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin 3) (ZMod 2)) 64 := by
  intro H b
  have hk : ∀ e : Fin 2, #(H e) = 3 := by decide
  have hAT : ∀ v : Fin 3, ∑ e : Fin 2, (if v ∈ H e then (1 : ZMod 2) else 0) = 0 := by decide
  have hbs : ∑ e : Fin 2, (if b e then (1 : ZMod 2) else 0) = 1 := by decide
  obtain ⟨P, hP, hsz, hdeg⟩ :=
    exists_ns_refutation_xorCNF_of_charP_two (R := ZMod 2) hk hAT hbs
  refine ⟨?_, ⟨P, hP, hdeg⟩, ⟨P, hP, hsz⟩⟩
  rintro ⟨a, ha⟩
  have hholds := (eval_xorCNF_eq_true_iff H b a).1 ha
  have h0 := hholds ⟨{0, 1, 2}, false⟩ (List.mem_ofFn.2 ⟨0, rfl⟩)
  have h1 := hholds ⟨{0, 1, 2}, true⟩ (List.mem_ofFn.2 ⟨1, rfl⟩)
  exact Bool.false_ne_true (h0.symm.trans h1)

/-! ### 3. Master separation instantiation at `n = 2 ^ 48` over `ZMod 2`, `ℚ`, and `ℝ` -/

/-- Non-vacuous instantiation of `exists_unsat_rhs_of_lt` (`3 < 4`) and
`exists_threeXOR_ns_pc_vs_sos_separation` at `n = 2 ^ 48` over `ZMod 2`, `ℚ`, and `ℝ`. -/
example :
    (∃ b : Fin 4 → Bool,
      ¬ ∃ a : Fin 3 → Bool,
        (xorParitySystem (fun _ : Fin 4 => ({0, 1, 2} : Finset (Fin 3))) b).Holds a) ∧
    ∃ (H : Fin (2 ^ 48 + 1) → Finset (Fin (2 ^ 48))) (b : Fin (2 ^ 48 + 1) → Bool),
      (∀ e, #(H e) = 3) ∧
      (xorCNF H b).length = 4 * (2 ^ 48 + 1) ∧
      ¬ (xorCNF H b).Satisfiable ∧
      (¬ ∃ a : Fin (2 ^ 48) → Bool, (xorParitySystem H b).Holds a) ∧
      NS.RefutableInDegree
        ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2)) 3 ∧
      NS.RefutableInSize
        ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2))
        (32 * (2 ^ 48 + 1)) ∧
      PC.RefutableInDegree
        ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2)) 3 ∧
      ¬ SOS.RefutableInDegree ((xorParitySystem H b).toPolys ℝ) 4 ∧
      ¬ SOS.Psatz.RefutableInDegree
          (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin (2 ^ 48)) ℚ))
          (SOS.Psatz.booleanAxioms (Fin (2 ^ 48)) ℚ) 1 := by
  obtain ⟨b₀, -, hunsat₀, -, -⟩ :=
    exists_unsat_rhs_of_lt (by decide : 3 < 4) (fun _ : Fin 4 => ({0, 1, 2} : Finset (Fin 3)))
  obtain ⟨H, b, hk, hlen, -, hφ_unsat, hP_unsat, hns, hpc, hsos, hpsatz⟩ :=
    exists_threeXOR_ns_pc_vs_sos_separation (2 ^ 48) le_rfl
  exact ⟨⟨b₀, hunsat₀⟩, H, b, hk, hlen, hφ_unsat, hP_unsat, (hns (ZMod 2)).1, (hns (ZMod 2)).2,
    (hpc (ZMod 2)).1, hsos ℝ, hpsatz ℚ⟩

end CslibFrontierTests.ThreeXORSeparation
