/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (client and non-vacuity tests for TseitinCharTwoSize)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinCharTwoSize
import Mathlib.Algebra.Field.ZMod

/-!
# Client and non-vacuity tests for `TseitinCharTwoSize`

Concrete finite witnesses over `ZMod 2` exercising all five public theorems of
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinCharTwoSize`:
* `CNF.exists_ns_rename_toBoolPoly_of_nodup` on a concrete 2-literal `Nodup` clause;
* `CNF.exists_ns_refutation_tseitinFormula_of_charP_two`,
  `CNF.ns_refutableInSize_tseitinFormula_of_charP_two`, and
  `CNF.pcr_refutableInSize_tseitinFormula_of_charP_two` on odd-charged `K₃` over `ZMod 2`;
* `CNF.exists_tseitin_pcr_charTwo_vs_resolution_separation` at `p = X ^ 2 + 1` over `ZMod 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinCharTwoSize

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic Finset MvPolynomial

/-- Triangle graph `K₃` with a single charged vertex. -/
private def triangleEnds : Fin 3 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 0)

private def triangleCharge : Fin 3 → Bool
  | 0 => true
  | _ => false

private theorem triangle_incidence_le (v : Fin 3) :
    #(Multigraph.incidence triangleEnds v) ≤ 2 := by
  fin_cases v <;> decide

private theorem triangle_parity : parityOn Finset.univ triangleCharge = true := by
  decide

/-- Non-vacuous witness of `exists_ns_rename_toBoolPoly_of_nodup` on `[(0, true), (1, false)]`
over `ZMod 2`. -/
example :
    let c : Clause (Fin 2) := [(0, true), (1, false)]
    let φ : CNF (Fin 2) := [c]
    ∃ P, NS.IsProof (φ.toPCRPolys (ZMod 2)) P
        (rename (fun v : Fin 2 => (v, true)) (c.toBoolPoly (ZMod 2))) ∧
      NS.size (φ.toPCRPolys (ZMod 2)) P ≤ 28 ∧
      NS.degree (φ.toPCRPolys (ZMod 2)) P ≤ 2 := by
  let c : Clause (Fin 2) := [(0, true), (1, false)]
  let φ : CNF (Fin 2) := [c]
  simpa [c, φ] using CNF.exists_ns_rename_toBoolPoly_of_nodup (R := ZMod 2)
    (φ := φ) (c := c) (List.mem_singleton.2 rfl) (by decide)

/-- Linear `NS` refutation (without Boolean axioms) of odd-charged `K₃` over `ZMod 2`. -/
example : ∃ P,
    NS.IsProof ((CNF.tseitinFormula triangleEnds triangleCharge).toBoolPolys (ZMod 2)) P 1 ∧
    NS.size ((CNF.tseitinFormula triangleEnds triangleCharge).toBoolPolys (ZMod 2)) P ≤
      2 ^ (2 * 2) * 3 ∧
    NS.degree ((CNF.tseitinFormula triangleEnds triangleCharge).toBoolPolys (ZMod 2)) P ≤ 2 :=
  CNF.exists_ns_refutation_tseitinFormula_of_charP_two triangle_incidence_le triangle_parity

/-- Linear `NS` refutation (with Boolean axioms) of odd-charged `K₃` over `ZMod 2`. -/
example : NS.RefutableInSize
    ((CNF.tseitinFormula triangleEnds triangleCharge).toBoolPolys (ZMod 2) ++
      boolAxioms (Fin 3) (ZMod 2))
    (2 ^ (2 * 2) * 3) :=
  CNF.ns_refutableInSize_tseitinFormula_of_charP_two triangle_incidence_le triangle_parity

/-- Quadratic `PCR` refutation of odd-charged `K₃` over `ZMod 2`. -/
example : PC.RefutableInSize
    ((CNF.tseitinFormula triangleEnds triangleCharge).toPCRPolys (ZMod 2))
    (((3 * 2 + 1) * 2 ^ (2 * 2) * 3) ^ 2 + (2 + 1) * ((3 * 2 + 1) * 2 ^ (2 * 2) * 3)) :=
  CNF.pcr_refutableInSize_tseitinFormula_of_charP_two triangle_incidence_le triangle_parity

/-- Non-vacuous instantiation of the exponential `PCR(char = 2)` vs. `Resolution` separation at
`p = X ^ 2 + 1` over `ZMod 2`. -/
example : ∃ (m : ℕ) (φ : CNF (Fin m)) (s₂ : ℕ),
    (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toPCRPolys (ZMod 2)) s₂ ∧
    ∀ s, φ.RefutableInSize s → s₂ ^ 2 + 1 < s := by
  obtain ⟨m, φ, s₂, hcw, hunsat, h2, hres⟩ :=
    CNF.exists_tseitin_pcr_charTwo_vs_resolution_separation.{0} (Polynomial.X ^ 2 + 1)
  refine ⟨m, φ, s₂, hcw, hunsat, h2 (ZMod 2), fun s hs => ?_⟩
  simpa using hres s hs

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinCharTwoSize
