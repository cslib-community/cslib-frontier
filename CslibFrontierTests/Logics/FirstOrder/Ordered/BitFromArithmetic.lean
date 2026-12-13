/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Logics.FirstOrder.Ordered.BitFromArithmetic
import Mathlib.Data.Fin.VecNotation
import Mathlib.ModelTheory.Graph

/-!
# Checked instances and boundaries for `Ordered.BitFromArithmetic`

Client-side checks exercising the public API of
`CslibFrontier.Logics.FirstOrder.Ordered.BitFromArithmetic`:

* positive, negative, and `n = 1` boundary witnesses for `bitFormula`;
* concrete realization checks of the bidirectional translations `arithToOrdered` and
  `orderedToArith` over both `Language.empty` (including non-modular multiplication overflow)
  and `Language.graph`.
-/

open FirstOrder Language
open Cslib.Logic.FO.Ordered

namespace Cslib.Tests.Logics.FirstOrder.Ordered.BitFromArithmetic

/-! ### `bitFormula` -/

example :
    bitFormula.Realize (![⟨13, by omega⟩, ⟨2, by omega⟩] : Fin 2 → Fin 20) ∧
    ¬bitFormula.Realize (![⟨13, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin 20) ∧
    ¬bitFormula.Realize (![⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 2 → Fin 1) := by
  simp only [realize_bitFormula]
  decide

/-! ### Bidirectional translations `arithToOrdered` and `orderedToArith` -/

private instance : Fact (2 ≤ 5) := ⟨by decide⟩
private instance : Fact (2 ≤ 3) := ⟨by decide⟩

/-- `arithToOrdered` preserves non-modular multiplication semantics over `Language.empty`. -/
example :
    letI : Language.empty.Structure (Fin 5) := Language.emptyStructure
    let mulAtom : (arithExpansion Language.empty).Formula (Fin 3) :=
      Relations.formula (.inr ArithRel.mul) ![.var 0, .var 1, .var 2]
    Formula.Realize (arithToOrdered Language.empty mulAtom)
      (![⟨2, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] : Fin 3 → Fin 5) ∧
    ¬Formula.Realize (arithToOrdered Language.empty mulAtom)
      (![⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩] : Fin 3 → Fin 5) := by
  let : Language.empty.Structure (Fin 5) := Language.emptyStructure
  simp only [realize_arithToOrdered_formula]
  change 2 * 2 = 4 ∧ ¬(2 * 3 = 1)
  decide

/-- `orderedToArith` preserves `BIT` and numeric constants `one`, `max` over `Language.empty`. -/
example :
    letI : Language.empty.Structure (Fin 5) := Language.emptyStructure
    let φ : (language Language.empty).Formula (Fin 1) :=
      bit Language.empty (.var 0) (one Language.empty) ⊓
        le Language.empty (.var 0) (Cslib.Logic.FO.Ordered.max Language.empty)
    (orderedToArith Language.empty φ).Realize (![⟨3, by omega⟩] : Fin 1 → Fin 5) ∧
    ¬(orderedToArith Language.empty φ).Realize (![⟨4, by omega⟩] : Fin 1 → Fin 5) := by
  let : Language.empty.Structure (Fin 5) := Language.emptyStructure
  simp only [realize_orderedToArith, Formula.realize_inf, realize_bit, realize_le,
    Term.realize_var, realize_one_val]
  constructor
  · exact ⟨by decide, by change 3 ≤ 4; omega⟩
  · rintro ⟨h, _⟩
    revert h
    decide

/-- `orderedToArith` and `arithToOrdered` preserve truth over a non-empty relational vocabulary
(`Language.graph` on a 3-vertex path `0 — 1 — 2`). -/
example :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun x y => (x.val = 0 ∧ y.val = 1) ∨
      (x.val = 1 ∧ y.val = 2)
    letI : Language.graph.Structure (Fin 3) := G.structure
    let φ : (language Language.graph).Formula (Fin 1) :=
      Relations.formula₂ (.inl Language.adj) (zero Language.graph) (.var 0) ⊓
        bit Language.graph (.var 0) (zero Language.graph)
    (orderedToArith Language.graph φ).Realize (![⟨1, by omega⟩] : Fin 1 → Fin 3) ∧
    ¬(orderedToArith Language.graph φ).Realize (![⟨2, by omega⟩] : Fin 1 → Fin 3) ∧
    Formula.Realize (arithToOrdered Language.graph (orderedToArith Language.graph φ))
      (![⟨1, by omega⟩] : Fin 1 → Fin 3) := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun x y => (x.val = 0 ∧ y.val = 1) ∨
    (x.val = 1 ∧ y.val = 2)
  let : Language.graph.Structure (Fin 3) := G.structure
  simp only [realize_arithToOrdered_formula, realize_orderedToArith, Formula.realize_inf,
    realize_bit, Term.realize_var, realize_zero_val]
  have h1 : (Relations.formula₂ (.inl Language.adj) (zero Language.graph) (.var 0) :
      (language Language.graph).Formula (Fin 1)).Realize (![⟨1, by omega⟩] : Fin 1 → Fin 3) := by
    change G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [G]
  refine ⟨⟨h1, by decide⟩, ?_, ⟨h1, by decide⟩⟩
  rintro ⟨_, hbit⟩
  revert hbit
  decide

end Cslib.Tests.Logics.FirstOrder.Ordered.BitFromArithmetic
