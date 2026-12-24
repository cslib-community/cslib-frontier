/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgData

/-!
# The run of the checking program in the tableau

[Fortnow2026, Section 5.3]. The tableau of the machine of `Cslib.Complexity.TwoQueries.qMachine`
runs the machine described by `e` on `delimit s ++ v ++ π` for `2 ^ |s|` steps. Here `e` is the
description of a machine for the checking program `Cslib.Complexity.TwoQueries.Pfun`. Within its
time bound, the machine described by `e` decides the checking program, so the tableau accepts
exactly the data that the checking program accepts, if the clock is large enough:
`Cslib.Complexity.TwoQueries.exists_progCode`.

## Main results

* `Cslib.Complexity.TwoQueries.exists_progCode`: the description of a machine for the checking
  program, and a time bound, such that the question of the tableau on the description is the
  checking program for every clock of at least the time bound.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
  _root_.Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity.Diagonal

variable {E A : Set Str} (I : PIngr E A)

/-- **The tableau of the description of a machine for the checking program asks whether the
checking program accepts**: the description, a polynomial time bound of the machine, and the
equivalence of the question with the program for every clock of at least that bound. -/
theorem exists_progCode :
    ∃ (e : Str) (T : ℕ → ℕ), PolynomiallyBounded T ∧
      ∀ (s : Str) (d : PDat) (π : Str), T (pinEnc ⟨s, d, π⟩).length ≤ 2 ^ s.length →
        (lazyAccepts qClock e s (vOf d ++ π) = true ↔ Pfun I ⟨s, d, π⟩ = true) := by
  obtain ⟨t, sp, ht, hs, k, State, hfin, tm, htm⟩ := Pfun_polyTime I
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  refine ⟨eDesc (desc eS eBit tm), t, ht, fun s d π hT => ?_⟩
  rw [lazyAccepts_desc_iff eS tm qClock s (vOf d ++ π)]
  have hrun := (htm ⟨s, d, π⟩).runFrom_of_le (J := qClock s (vOf d ++ π))
    (by simpa [qClock] using hT)
  have hin : delimit s ++ (vOf d ++ π) = pinEnc ⟨s, d, π⟩ := (pinEnc_mk s d π).symm
  rw [hin]
  rw [hrun.2]
  simp only [encBool_apply, List.cons.injEq, and_true]
  exact ⟨fun h => h.2, fun h => ⟨hrun.1, h⟩⟩

end Cslib.Complexity.TwoQueries
