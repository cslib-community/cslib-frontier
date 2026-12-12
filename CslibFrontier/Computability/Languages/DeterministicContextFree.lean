/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Computability.Automata.DPDA.Compl
import CslibFrontier.Computability.Automata.DPDA.ToPDA
import CslibFrontier.Computability.Automata.PDA.ContextFree

/-!
# Deterministic context-free languages

`Cslib.Language.IsDeterministicContextFree` is the DCFL predicate. A language over a finite
alphabet is deterministic context-free if a deterministic pushdown automaton with finite
control and stack alphabet accepts it by final state. See the class studied by
[Ginsburg and Greibach][GinsburgGreibach1966] and the final-state convention in
[Hopcroft et al., Section 6.4][Hopcroft2006].

## Main results

* `Cslib.Language.IsDeterministicContextFree.isContextFree`: every deterministic context-free
  language is context-free ([Autebert, Berstel and Boasson, §5.2][AutebertBerstelBoasson1997];
  [Hopcroft et al., Section 6.4][Hopcroft2006]).
* `Cslib.Language.IsDeterministicContextFree.compl`: deterministic context-free languages are
  closed under complementation ([Autebert, Berstel and Boasson, §5.2,
  Theorem 5.2][AutebertBerstelBoasson1997]; [Ginsburg and Greibach,
  Theorem 2.1][GinsburgGreibach1966]).
-/

public section

namespace Cslib.Language

open Automata

/-- The class DCFL of languages recognized by finite deterministic pushdown automata. -/
@[expose] def IsDeterministicContextFree {Symbol : Type*} (L : Language Symbol) : Prop :=
  Finite Symbol ∧
    ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : DPDA State Symbol Γ),
      Acceptor.language M = L

/-- Every deterministic context-free language is context-free
([AutebertBerstelBoasson1997, Section 5.2]; [Hopcroft2006, Section 6.4]). -/
theorem IsDeterministicContextFree.isContextFree {Symbol : Type*} {L : Language Symbol}
    (h : IsDeterministicContextFree L) : L.IsContextFree := by
  obtain ⟨hSym, State, Γ, hS, hΓ, M, rfl⟩ := h
  rw [← M.language_toPDA]
  exact M.toPDA.isContextFree_language M.toPDA_finiteTransitions

/-- The family of deterministic context-free languages is closed under complementation
([Autebert, Berstel and Boasson, §5.2, Theorem 5.2][AutebertBerstelBoasson1997];
[Ginsburg and Greibach, Theorem 2.1][GinsburgGreibach1966]). -/
theorem IsDeterministicContextFree.compl {Symbol : Type*} {L : Language Symbol}
    (h : IsDeterministicContextFree L) : IsDeterministicContextFree Lᶜ := by
  rcases h with ⟨hSym, State, Γ, _, _, M, rfl⟩
  exact ⟨hSym, DPDA.ComplState State, Option Γ, inferInstance, inferInstance, M.compl,
    DPDA.language_compl M⟩

end Cslib.Language
