/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Collapse

/-!
# Tests for `Collapse`

Concrete checks for the unitary-oracle counting upper bounds (`QMA^{U_A} ⊆ A₀PP^A ⊆ PP^A`),
`PSPACE` containment relative to `PSPACE` oracles, the `U_TQBF` collapse
`QMA^{U_TQBF} = QCMA^{U_TQBF} = BQP^{U_TQBF} = PSPACE`, and existence of a collapsing unitary
oracle.
-/

public section

namespace CslibFrontierTests.OracleQMACollapse

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

example :
    BQPWithUnitaryOracle (languageUnitaryOracle (∅ : Set (List Bool))) encBits ⊆
      A0PPWithOracle (∅ : Set (List Bool)) encBits :=
  (BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle _ encBits).trans
    ((QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle _ encBits).trans
      (QMAWithUnitaryOracle_languageUnitaryOracle_subset_A0PPWithOracle ∅ encBits))

example :
    BQPWithUnitaryOracle (languageUnitaryOracle (∅ : Set (List Bool))) encUnary ⊆
      PPWithOracle (∅ : Set (List Bool)) encUnary :=
  (BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle _ encUnary).trans
    ((QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle _ encUnary).trans
      (QMAWithUnitaryOracle_languageUnitaryOracle_subset_PPWithOracle ∅ encUnary))

example :
    QMAWithUnitaryOracle (languageUnitaryOracle (encQBF '' TQBF)) encUnary ⊆ PSPACE encUnary :=
  QMAWithUnitaryOracle_languageUnitaryOracle_subset_PSPACE image_TQBF_mem_PSPACE encUnary

example :
    QMAWithUnitaryOracle (languageUnitaryOracle (encQBF '' TQBF)) encBits = PSPACE encBits := by
  have ⟨h1, h2, h3⟩ := QMAWithUnitaryOracle_TQBF_collapse
  exact h1.trans (h2.trans h3)

example :
    encQBF '' TQBF ∈ QMAWithUnitaryOracle (languageUnitaryOracle (encQBF '' TQBF)) encBits := by
  have ⟨h1, h2, h3⟩ := QMAWithUnitaryOracle_TQBF_collapse
  rw [h1, h2, h3]
  exact image_TQBF_mem_PSPACE

example :
    ∃ U : UnitaryOracle,
      QMAWithUnitaryOracle U encBits = BQPWithUnitaryOracle U encBits ∧
      QMAWithUnitaryOracle U encBits = PSPACE encBits := by
  obtain ⟨U, h1, h2, h3⟩ := exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle
  exact ⟨U, h1.trans h2, h1.trans (h2.trans h3)⟩

end CslibFrontierTests.OracleQMACollapse
