/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
public import CslibFrontier.Logics.Propositional.ExtendedFrege.Reflection

/-!
# Optimality Consequences of Extended Frege Reflection

Connects `Cslib.Logic.PL.EF.proofSystem_simulates_of_hasPolyReflection` and
`Cslib.Logic.PL.EF.proofSystem_polynomiallyBounded_iff` with the optimal Cook–Reckhow proof system
interface `Cslib.Complexity.ProofSystem.IsOptimal` ([KrajicekPudlak1989]; [Krajicek2019]).

## Main results

* `Cslib.Logic.PL.EF.proofSystem_isOptimal_of_forall_hasPolyReflection`: if `EF` has
  polynomial-size proofs of reflection for every `P : ProofSystem encCNF UNSAT`, then
  `EF.proofSystem` is optimal.
* `Cslib.Complexity.ProofSystem.ef_superpolynomialLowerBound_of_not_exists_isOptimal`:
  non-existence of an optimal proof system for `UNSAT` implies superpolynomial `EF` lower bounds.
* `Cslib.Complexity.ProofSystem.frege_superpolynomialSymbolLowerBound_of_not_exists_isOptimal`:
  non-existence of an optimal proof system for `UNSAT` implies superpolynomial Frege symbol-size
  lower bounds.
* `Cslib.Complexity.ProofSystem.exists_proofSystem_not_hasPolyReflection_of_not_exists_isOptimal`:
  non-existence of an optimal proof system for `UNSAT` implies the existence of a Cook–Reckhow
  proof system whose reflection principle requires superpolynomial `EF` proofs with respect to
  every polynomial-size sound and complete verifier circuit family `V : EF.VerifierCircuitFamily P`.

## References

* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
* [J. Krajíček, P. Pudlák, *Propositional proof systems, the consistency of first order theories
  and the complexity of computations*][KrajicekPudlak1989]
-/

public section

namespace Cslib.Logic.PL.EF

open Cslib.Complexity

/-- **Optimality of `EF` from reflection for all proof systems**: if `EF` has polynomial-size
proofs of reflection for every `P : ProofSystem encCNF UNSAT` (with respect to some
`VerifierCircuitFamily P`), then `EF.proofSystem` is an optimal Cook–Reckhow proof system for
`UNSAT`. -/
theorem proofSystem_isOptimal_of_forall_hasPolyReflection
    (h : ∀ P : ProofSystem encCNF UNSAT, ∃ V : VerifierCircuitFamily P, HasPolyReflection V) :
    EF.proofSystem.IsOptimal :=
  fun P => let ⟨V, hV⟩ := h P; proofSystem_simulates_of_hasPolyReflection V hV

end Cslib.Logic.PL.EF

namespace Cslib.Complexity.ProofSystem

open Cslib.Logic.PL

/-- **No optimal proof system for `UNSAT` implies superpolynomial Extended Frege lower bounds**
([KrajicekPudlak1989]; [Krajicek2019]): if `EF` were polynomially bounded, `EF.proofSystem` would
be polynomially bounded and hence optimal. -/
theorem ef_superpolynomialLowerBound_of_not_exists_isOptimal
    (h : ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal) :
    EF.SuperpolynomialLowerBound :=
  fun hEF => h ⟨EF.proofSystem, (EF.proofSystem_polynomiallyBounded_iff.2 hEF).isOptimal⟩

/-- **No optimal proof system for `UNSAT` implies superpolynomial Frege symbol-size lower
bounds.** -/
theorem frege_superpolynomialSymbolLowerBound_of_not_exists_isOptimal
    (h : ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal) :
    Frege.SuperpolynomialSymbolLowerBound :=
  (ef_superpolynomialLowerBound_of_not_exists_isOptimal h).frege

/-- **Contrapositive barrier**: if no optimal Cook–Reckhow proof system for `UNSAT` exists
([KrajicekPudlak1989]), then there exists a Cook–Reckhow proof system
`P : ProofSystem encCNF UNSAT` whose reflection principle requires superpolynomial `EF` proofs
with respect to every polynomial-size sound and complete verifier circuit family
`V : EF.VerifierCircuitFamily P`. -/
theorem exists_proofSystem_not_hasPolyReflection_of_not_exists_isOptimal
    (hNoOpt : ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal) :
    ∃ P : ProofSystem encCNF UNSAT, ∀ V : EF.VerifierCircuitFamily P, ¬ EF.HasPolyReflection V := by
  by_contra h
  push Not at h
  exact hNoOpt ⟨EF.proofSystem, EF.proofSystem_isOptimal_of_forall_hasPolyReflection h⟩

end Cslib.Complexity.ProofSystem
