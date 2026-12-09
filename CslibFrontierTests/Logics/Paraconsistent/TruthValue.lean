/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Logics.Paraconsistent.TruthValue

/-! # Tests for paraconsistent many-valued truth-value algebras -/

namespace CslibFrontierTests.Logics.Paraconsistent.TruthValue

open Cslib.Logic.Paraconsistent Cslib.Logic.Paraconsistent.TruthValue

-- Classical (2-valued), Kleene K₃ / Priest LP (3-valued), and Belnap–Dunn (4-valued) sizes.
example : Fintype.card (TruthValue Empty) = 2 ∧
    Fintype.card (TruthValue Unit) = 3 ∧
    Fintype.card (TruthValue Bool) = 4 := by
  simp [card_eq]

-- Priest LP fixed point and failure of classical non-contradiction collapse on `TruthValue Unit`.
example : neg (indet ()) = indet () ∧
    conj (indet ()) (neg (indet ())) = indet () ∧
    disj (indet ()) (neg (indet ())) = indet () := by
  decide

-- Belnap–Dunn 4-valued meet/join of distinct indeterminate values on `TruthValue Bool`.
example : conj (indet false) (indet true) = det false ∧
    disj (indet false) (indet true) = det true ∧
    iff (indet false) (indet true) = det false := by
  decide

-- For `|ι| = 3`, `TruthValue (Fin 3)` is the 5-element modular non-distributive diamond `M₃`.
example : IsModularLattice (TruthValue (Fin 3)) := inferInstance
example : (indet (0 : Fin 3)) ⊓ (indet 1 ⊔ indet 2) ≠
    (indet 0 ⊓ indet 1) ⊔ (indet 0 ⊓ indet 2) := by
  decide

-- Bounded lattice `simp` normal forms fire cleanly without premature bridge rewrites.
example (a b c : TruthValue Bool) :
    a ≤ ⊤ ∧ ⊥ ≤ a ∧ (a ≤ b ⊓ c ↔ a ≤ b ∧ a ≤ c) ∧ (a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c) := by
  simp

/--
info: 'Cslib.Logic.Paraconsistent.TruthValue.instIsModularLattice' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.Paraconsistent.TruthValue.instIsModularLattice

/--
info: 'Cslib.Logic.Paraconsistent.TruthValue.map_iff_of_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_iff_of_injective

/--
info: 'Cslib.Logic.Paraconsistent.TruthValue.card_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_eq

end CslibFrontierTests.Logics.Paraconsistent.TruthValue
