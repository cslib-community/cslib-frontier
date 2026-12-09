/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AbiteboulVianu.Ordered

/-!
# Tests for ordered `FO(PFP) = PSPACE` and ordered `FO(LFP) = FO(PFP) ↔ P = PSPACE`

Strict `module` client witnesses exercising `Ordered.PFPDefinable.of_encodedLanguage_mem_PSPACE`,
`Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE`, and
`Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE` on concrete relational vocabularies
and queries.
-/

public section

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.AbiteboulVianu.Ordered

/-- Concrete relational language with a single unary relation symbol. -/
@[expose] def unaryLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

instance : unaryLang.IsRelational := fun _ => ⟨PEmpty.elim⟩

/-- Empty vocabulary for `Language.empty`. -/
@[expose] def emptyVocab : Vocabulary Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

/-- Concrete instantiation of ordered `FO(PFP) = PSPACE` on the universal empty-language query. -/
theorem empty_univ_query_mem_PSPACE :
    Ordered.Query.encodedLanguage (Set.univ : Ordered.Query Language.empty) emptyVocab ∈
      PSPACE encStructure :=
  (Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE emptyVocab Set.univ).mp
    ⟨.ofFO ⊤, fun _ => by simp⟩

/-- Concrete instantiation of the converse `PSPACE ⊆ FO(PFP)` on the empty query. -/
theorem empty_query_pfpDefinable
    (h : Ordered.Query.encodedLanguage (∅ : Ordered.Query Language.empty) emptyVocab ∈
      PSPACE encStructure) :
    Ordered.PFPDefinable (∅ : Ordered.Query Language.empty) :=
  Ordered.PFPDefinable.of_encodedLanguage_mem_PSPACE emptyVocab h

/-- Concrete instantiation of the ordered collapse equivalence: assuming `P = PSPACE`, every
ordered `FO(PFP)`-definable query over `unaryLang` is `FO(LFP)`-definable. -/
theorem pfp_implies_lfp_of_P_eq_PSPACE (hEq : P encBits = PSPACE encBits)
    (K : Ordered.Query unaryLang) (hK : Ordered.PFPDefinable K) :
    Ordered.LFPDefinable K :=
  ((Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE.mpr hEq) unaryLang K).mpr hK

end CslibFrontierTests.Computability.Complexity.AbiteboulVianu.Ordered
