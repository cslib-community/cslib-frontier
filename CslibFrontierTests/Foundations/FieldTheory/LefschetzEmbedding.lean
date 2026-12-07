module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.LefschetzEmbedding

namespace Cslib

-- Test that we can find algebraically independent elements in C for m = 1
example : ∃ w : Fin 1 → ℂ, AlgebraicIndependent ℚ w :=
  exists_algIndep_fin_complex 1

end Cslib
