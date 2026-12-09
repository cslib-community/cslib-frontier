/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Logics.Paraconsistent.InfiniteValued

/-! # Tests for infinite-valued and finite-valued paraconsistent propositional logics -/

namespace CslibFrontierTests.Logics.Paraconsistent.InfiniteValued

open Cslib.Logic.Paraconsistent Cslib.Logic.Paraconsistent.Formula

-- Constructive decision of countably infinite-valued validity `Valid ℕ`: double negation holds,
-- while classical explosion fails in `Valid ℕ` and holds in classical 2-valued `Valid Empty`.
example :
    Valid ℕ (iff (atom 0) (neg (neg (atom 0)))) ∧
      ¬ Valid ℕ (imp (conj (atom 0) (neg (atom 0))) (atom 1)) ∧
      Valid Empty (imp (conj (atom 0) (neg (atom 0))) (atom 1)) := by
  decide

-- Dugundji pigeonhole separation between 3-valued (`Unit`), 4-valued (`Bool`), and `ℕ`-valued
-- logics: `natPigeonholeFormula 2` holds in 3-valued logic but fails in 4-valued and `ℕ`-valued
-- logics, while `natPigeonholeFormula 3` separates 4-valued from `ℕ`-valued logic.
example :
    Valid Unit (natPigeonholeFormula 2) ∧
      ¬ Valid Bool (natPigeonholeFormula 2) ∧
      Valid Bool (natPigeonholeFormula 3) ∧
      ¬ Valid ℕ (natPigeonholeFormula 3) :=
  ⟨(valid_natPigeonholeFormula_iff 2).mpr (by decide),
   by simp [valid_natPigeonholeFormula_iff],
   (valid_natPigeonholeFormula_iff 3).mpr (by decide),
   not_valid_natPigeonholeFormula_of_infinite 3⟩

/--
info: 'Cslib.Logic.Paraconsistent.Formula.valid_iff_of_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valid_iff_of_infinite

/--
info: 'Cslib.Logic.Paraconsistent.Formula.decidableValidNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decidableValidNat

/--
info: 'Cslib.Logic.Paraconsistent.Formula.valid_ne_valid_of_infinite_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valid_ne_valid_of_infinite_finite

end CslibFrontierTests.Logics.Paraconsistent.InfiniteValued
