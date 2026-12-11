/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.ColoringPolynomial
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-! A repeated query and an out-of-alphabet value in the coloring polynomial. -/

set_option linter.privateModule false

namespace CslibFrontierTests.ColoringPolynomial

open Cslib.PCP MvPolynomial

private def alphabet : Bool ↪ ℚ where
  toFun b := if b then 1 else 0
  inj' := by
    intro a b h
    cases a <;> cases b <;> norm_num at *

private def address : Unit ⊕ Unit ↪ ℚ where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> cases a <;> cases b <;>
      first | rfl | norm_num at h

/-- All three reads may use the same query. A single witness accepts label `1`, rejects label
`0` by the ternary predicate, and rejects label `2` by the alphabet check. -/
example :
    ∃ p : MvPolynomial (Fin 2) ℚ,
      (∀ s, eval (Fin.snoc (fun _ : Fin 1 => 1) (address s)) p = 0) ∧
      (¬ ∀ s, eval (Fin.snoc (fun _ : Fin 1 => 0) (address s)) p = 0) ∧
      ¬ ∀ s, eval (Fin.snoc (fun _ : Fin 1 => 2) (address s)) p = 0 := by
  obtain ⟨p, -, -, hp⟩ := exists_coloringConstraintPolynomial_of_queryAddresses
    alphabet address (fun _ (_ : Fin 1) => 0) (fun _ _ => ()) (fun _ _ => 0) 0
    (fun _ a => a 0 = true ∧ a 1 = true ∧ a 2 = true) (by intros; rfl) (by intros; rfl)
  refine ⟨p, (hp (fun _ => 1)).mpr ⟨fun _ => true, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, ?_⟩
  · intro h
    obtain ⟨color, hc⟩ := (hp (fun _ => 0)).mp h
    obtain ⟨hvalue, haccept, -⟩ := hc ()
    change color () = true at haccept
    rw [haccept] at hvalue
    change (0 : ℚ) = 1 at hvalue
    norm_num at hvalue
  · intro h
    obtain ⟨color, hc⟩ := (hp (fun _ => 2)).mp h
    have hvalue := (hc ()).1
    change (2 : ℚ) = (if color () then 1 else 0) at hvalue
    cases ha : color () <;> norm_num [ha] at hvalue

end CslibFrontierTests.ColoringPolynomial
