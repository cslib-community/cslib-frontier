/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Intercode
public import CslibFrontier.Computability.Languages.Code.RegularDecision
public import CslibFrontier.Computability.Languages.Code.RegularOutfix
public import CslibFrontier.Computability.Languages.Code.RegularUniformSynchronization
import CslibFrontier.Computability.Languages.Code.IntercodeProperness

/-!
# Deciding intercodes of some index for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
class `𝓛_inter` of intercodes (of some index, p. 554) as decidable for regular languages,
citing [61]. This module proves that entry: for a finite DFA `M` over a finite alphabet, it is
decidable whether `M.accepts` is an intercode of some index.

A language is an intercode of some index iff it is a bifix code of nonempty words that is
uniformly synchronous with some delay
(`exists_isIntercode_iff_isBiprefix_isUniformlySynchronous`). Each part is decidable for regular
languages: the empty word by `M.start ∈ M.accept`, bifixity by
`instDecidableIsBiprefixAccepts`, and uniform synchronization by
`decidableUniformlySynchronousCodeAccepts`; a bifix set of nonempty words is a code, so the
code condition of the last procedure is automatic. The procedure is original: the table cites
[61] and gives no procedure, and [61] was not consulted. The source assumes an alphabet with
`|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the result here holds for every finite alphabet.

## Main results

* `Cslib.Language.decidableExistsIsIntercodeAccepts`: the decision procedure. It is a `def`,
  not an instance, since an instance on `∃ n, …` would be tried for every
  `Decidable (∃ n : ℕ, _)` goal.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α σ : Type*} (M : DFA α σ) [Fintype α] [Fintype σ] [DecidableEq σ]
  [DecidablePred (· ∈ M.accept)]

/-- **[JurgensenKonstantinidis1997, Table 9.1, row `L_inter`]** Whether the language of a finite
DFA over a finite alphabet is an intercode of some index (p. 554) is decidable. The procedure is
original; the table cites [61] and gives no procedure. -/
def decidableExistsIsIntercodeAccepts : Decidable (∃ n, IsIntercode n M.accepts) :=
  haveI := decidableUniformlySynchronousCodeAccepts M
  decidable_of_iff (M.start ∉ M.accept ∧ IsBiprefix M.accepts ∧
      (IsUniquelyDecodable (M.accepts : Set (List α)) ∧
        ∃ n, IsUniformlySynchronous M.accepts n)) (by
    refine Iff.trans ?_ exists_isIntercode_iff_isBiprefix_isUniformlySynchronous.symm
    exact ⟨fun ⟨hε, hb, _, hs⟩ => ⟨hε, hb, hs⟩,
      fun ⟨hε, hb, hs⟩ => ⟨hε, hb, hb.isUniquelyDecodable hε, hs⟩⟩)

end Cslib.Language
