module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.LefschetzEmbedding

namespace Cslib

-- Test algebraically independent tuples and Lefschetz embedding of finitely generated subfields
example : ∃ w : Fin 2 → ℂ, AlgebraicIndependent ℚ w :=
  exists_algIndep_fin_complex 2

example (S : Finset ℝ) : Nonempty (IntermediateField.adjoin ℚ (S : Set ℝ) →+* ℂ) :=
  exists_ringHom_adjoin_complex S

example (P : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.map (algebraMap ℚ ℂ) P).totalDegree = P.totalDegree :=
  totalDegree_map_eq_of_injective (algebraMap ℚ ℂ) (FaithfulSMul.algebraMap_injective ℚ ℂ) P

end Cslib
