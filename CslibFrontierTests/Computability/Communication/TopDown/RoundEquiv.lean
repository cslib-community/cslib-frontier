/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.TopDown.RoundEquiv

/-!
# Tests for `CslibFrontier.Computability.Communication.TopDown.RoundEquiv`

Concrete instances exercising `AltFormula.IsMonotone`, `RoundProtocol.SolvesMonotoneKW`,
`RoundProtocol.mapAlphabet`, `RoundProtocol.toAltFormula`, and the two-way bounded-round
Karchmer–Wigderson characterizations, including same-speaker collapse and constant functions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.TopDown.RoundEquiv

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.AltFormula Cslib.Communication

/-- A negated literal is not monotone, while the depth-1 positive conjunction for 2-bit AND is
monotone and yields a monotone KW round protocol. -/
example :
    ¬ AltFormula.IsMonotone (n := 1) (d := 0) (0, false) ∧
    let F : AltFormula 2 1 := [(0, true), (1, true)]
    F.IsMonotone ∧
    (AltFormula.kwProtocol (AltFormula.size F) 0 .and F false).SolvesMonotoneKW
      (fun x => x 0 && x 1) := by
  refine ⟨by simp, ?_⟩
  intro F
  have hmon : F.IsMonotone := by
    intro g hg
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  have hev : ∀ x : BitString 2, AltFormula.eval .and F x = (x 0 && x 1) := fun x => by
    simp [F, AltFormula.eval, Cslib.Logic.PL.Literal.eval]
  exact ⟨hmon, AltFormula.kwProtocol_solvesMonotone hmon hev 0⟩

/-- A 2-round protocol with consecutive Alice rounds solving monotone KW for 2-bit AND exercises
`mapAlphabet`, `toAltFormula`, `eval_toAltFormula_eq`, `size_toAltFormula_le`,
`isMonotone_toAltFormula`, `monotone_of_solvesMonotoneKW`, and the two-way monotone theorems. -/
example :
    let P : KWRoundProtocol (Fin 2) Bool 2 :=
      .alice (fun x => x 0) fun b0 =>
        .alice (fun x => x 1) fun _ => if b0 then .output 1 else .output 0
    let f : BitString 2 → Bool := fun x => x 0 && x 1
    let e : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
    (P.mapAlphabet e).run (fun _ => false) (fun _ => true) = 0 ∧
    (P.mapAlphabet e).SolvesMonotoneKW f ∧
    Monotone f ∧
    (P.toAltFormula f).IsMonotone ∧
    (∀ x, AltFormula.eval (P.toAltOp f) (P.toAltFormula f) x = f x) ∧
    AltFormula.size (P.toAltFormula f) ≤ 18 := by
  intro P f e
  have hP : P.SolvesMonotoneKW f := by
    intro x y hx hy
    simp only [f, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [P, RoundProtocol.run_alice, ExceedsAt]
    cases hx0 : x 0 with
    | false => exact ⟨hy.1, hx0⟩
    | true =>
      have hx1 : x 1 = false := by
        rcases hx with h | h
        · exact absurd h (by rw [hx0]; decide)
        · exact h
      exact ⟨hy.2, hx1⟩
  refine ⟨by rw [RoundProtocol.run_mapAlphabet]; rfl, hP.mapAlphabet e,
    RoundProtocol.monotone_of_solvesMonotoneKW hP, P.isMonotone_toAltFormula hP,
    P.eval_toAltFormula_eq hP.solvesKW, ?_⟩
  simpa using P.size_toAltFormula_le f

/-- Constant-function boundary case for `toAltFormula` and the existential backward theorem. -/
example :
    let P : KWRoundProtocol (Fin 2) Bool 1 := .output 0
    let ctrue : BitString 2 → Bool := fun _ => true
    (P.toAltFormula ctrue).IsMonotone ∧
    (∀ x, AltFormula.eval (P.toAltOp ctrue) (P.toAltFormula ctrue) x = true) ∧
    ∃ (op : AltOp) (F : AltFormula 2 1),
      (∀ x, AltFormula.eval op F x = true) ∧ AltFormula.size F ≤ 3 := by
  intro P ctrue
  have hP : P.SolvesMonotoneKW ctrue := fun x _ hx => absurd hx (by decide)
  obtain ⟨op, F, hev, hsz⟩ := exists_altFormula_of_kwRoundProtocol (by decide) hP.solvesKW
  exact ⟨P.isMonotone_toAltFormula hP, P.eval_toAltFormula_eq hP.solvesKW,
    op, F, hev, by simpa using hsz⟩

end CslibFrontierTests.Computability.Communication.TopDown.RoundEquiv
