/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Structured
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredChecker

/-!
# A structured `PSPACE`-hard language

The anchored language `Cslib.Complexity.QBFProtocol.anchoredLanguage`, the bits of the values of
the subformulas of the arithmetization of a quantified Boolean formula ([Shamir1992],
[Shen1992]), is structured (`Cslib.Complexity.EasyWitness.QuasiPoly.Structured`): it has the
properties of the language of [MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses, as in
[Santhanam2009] and [TrevisanVadhan2007], in circuit form and without membership in `PSPACE`
(open under #889). It contains the empty word and is closed under prepending `true`
(`Cslib.Complexity.QBFProtocol.nil_mem_anchoredLanguage`,
`Cslib.Complexity.QBFProtocol.cons_true_mem_anchoredLanguage`), it is downward self-reducible from
circuits (`Cslib.Complexity.QBFProtocol.exists_dsr_anchoredLanguage`), has a same-length checker
(`Cslib.Complexity.QBFProtocol.exists_checker_anchoredLanguage`) and is `PSPACE`-hard
(`Cslib.Complexity.QBFProtocol.anchoredLanguage_pspaceHard`). This file puts these together.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_structured`: a structured language exists.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 2.2
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
* [L. Trevisan, S. Vadhan, *Pseudorandomness and average-case complexity via uniform
  reductions*][TrevisanVadhan2007]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
-/

open Cslib.Complexity Cslib.Complexity.QBFProtocol

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- **A structured language exists**, a step after [MurrayWilliams2018], Theorem 2.2, not that
theorem: the anchored language of the values of the subformulas of the arithmetization of a
quantified Boolean formula has the properties of their language that their Theorem 3.1 uses
(`Structured`: circuit forms of the downward self-reduction and of the checker, over De Morgan
circuits `Cslib.Circuits.Boolean.signature`, and `PSPACE`-hardness), without membership in
`PSPACE` (open under #889). -/
theorem exists_structured : ∃ K : Language Bool, Structured K :=
  ⟨anchoredLanguage, nil_mem_anchoredLanguage, cons_true_mem_anchoredLanguage,
    exists_dsr_anchoredLanguage, exists_checker_anchoredLanguage, anchoredLanguage_pspaceHard⟩

end Cslib.Complexity.EasyWitness.QuasiPoly
