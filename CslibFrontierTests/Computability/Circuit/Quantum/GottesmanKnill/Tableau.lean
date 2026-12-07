/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Tableau

/-!
# Tests for Stabilizer–destabilizer tableau algebra (CHP formalism)

Concrete witnesses exercising Bell-state Clifford preparation, modulo-4 `rowsum` phase
accumulation on commuting rows, and deterministic vs. random measurement updates.
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill.Tableau

open Cslib.Quantum.GottesmanKnill

/-- Bell-state preparation `CNOT(0, 1) ∘ H(0)` on `|00⟩` preserves tableau validity and yields
stabilizers `+X₀X₁`, `+Z₀Z₁`, whose `rowsum` product is `-Y₀Y₁` (`r = true` from `i · i = -1`). -/
example :
    let bellOps : List (CliffordOp 2) := [.h 0, .cnot 0 1 (by decide)]
    let bell := applyOps bellOps (Tableau.init 2)
    bell.IsValid ∧
      bell.stab 0 = ⟨![true, true], ![false, false], false⟩ ∧
      bell.stab 1 = ⟨![false, false], ![true, true], false⟩ ∧
      sympInner (bell.stab 0) (bell.stab 1) = false ∧
      rowsum (bell.stab 0) (bell.stab 1) = ⟨![true, true], ![true, true], true⟩ := by
  let bellOps : List (CliffordOp 2) := [.h 0, .cnot 0 1 (by decide)]
  refine ⟨applyOps_isValid bellOps (Tableau.init_isValid 2),
    PauliRow.ext (funext fun i => by fin_cases i <;> decide)
      (funext fun i => by fin_cases i <;> decide) (by decide),
    PauliRow.ext (funext fun i => by fin_cases i <;> decide)
      (funext fun i => by fin_cases i <;> decide) (by decide),
    by decide,
    PauliRow.ext (funext fun i => by fin_cases i <;> decide)
      (funext fun i => by fin_cases i <;> decide) (by decide)⟩

/-- Deterministic measurement on computational basis state `|10⟩` (no stabilizer anticommutes
with `Z₀`): `firstAnticommutingStab` returns `none`, `deterministicSign` returns `true` (`-1`),
and `deterministicAcc` equals `-Z₀`. -/
example :
    let T := Tableau.initBasis ![true, false]
    firstAnticommutingStab T 0 = none ∧
      deterministicSign T 0 = true ∧
      deterministicAcc T 0 = PauliRow.singleZSign 0 true := by
  refine ⟨by decide, by decide, ?_⟩
  exact deterministicAcc_eq_singleZSign (Tableau.initBasis_isValid _) 0 (by decide)

/-- Random measurement on qubit `0` of the Bell state: stabilizer `0` (`+X₀X₁`) anticommutes with
`Z₀`, and collapsing with outcome `true` (`-1`) preserves tableau validity and yields `-Z₀`. -/
example :
    let bellOps : List (CliffordOp 2) := [.h 0, .cnot 0 1 (by decide)]
    let bell := applyOps bellOps (Tableau.init 2)
    firstAnticommutingStab bell 0 = some 0 ∧
      (measureUpdateRandom bell 0 0 true).IsValid ∧
      (measureUpdateRandom bell 0 0 true).stab 0 = PauliRow.singleZSign 0 true := by
  let bellOps : List (CliffordOp 2) := [.h 0, .cnot 0 1 (by decide)]
  refine ⟨by decide, ?_, rfl⟩
  exact measureUpdateRandom_isValid true (applyOps_isValid bellOps (Tableau.init_isValid 2))
    (by decide)

end CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill.Tableau
