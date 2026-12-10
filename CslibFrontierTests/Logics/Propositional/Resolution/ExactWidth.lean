/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.ExactWidth
import CslibFrontier.Logics.Propositional.Resolution.SymRes

/-! # Tests for exact Resolution width and global symmetry-rule Resolution -/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

/-! ## Logics/Propositional/Resolution/ExactWidth.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.ExactWidth

open Cslib.Logic.PL CNF

/-- Boundary witness for `countTwo 1` (`[] ∈ countTwo 1`, width `0`, demonstrating why the `1 ≤ k`
guard on `nonempty_duplicatorStrategy_countTwo` is sharp) and `countTwo 3` (`k = 1`: `2`-pebble
strategy exists, exact width is `2`, and no `3`-pebble strategy exists via
`DuplicatorStrategy.not_refutableInWidth`). -/
example :
    ([] : Clause (CountEdge 1)) ∈ countTwo 1 ∧
    (countTwo 1).RefutableInWidth 0 ∧
    Nonempty (DuplicatorStrategy (countTwo 3) 2) ∧
    (countTwo 3).RefutableInWidth 2 ∧ ¬ (countTwo 3).RefutableInWidth 1 ∧
    ¬ Nonempty (DuplicatorStrategy (countTwo 3) 3) :=
  ⟨mem_countTwo.2 (Or.inl ⟨0, rfl⟩),
   (refutableInWidth_countTwo_iff (k := 0) (w := 0)).2 le_rfl,
   nonempty_duplicatorStrategy_countTwo 1 le_rfl,
   (refutableInWidth_countTwo_iff (k := 1) (w := 2)).2 le_rfl,
   fun h => absurd ((refutableInWidth_countTwo_iff (k := 1) (w := 1)).1 h) (by decide),
   fun ⟨S⟩ => S.not_refutableInWidth ((refutableInWidth_countTwo_iff (k := 1) (w := 2)).2 le_rfl)⟩

/-- Regime-transition boundary witnesses for `pigeonhole` (`n = 0` vs `n = 1`), `pigeonholeExt`
(`n = 0` vs `n = 2`), and `ordering` (`n = 1, 2, 3, 5`). -/
example :
    (pigeonhole 1 0).RefutableInWidth 0 ∧
    (pigeonhole 2 1).RefutableInWidth 2 ∧ ¬ (pigeonhole 2 1).RefutableInWidth 1 ∧
    (pigeonholeExt 1 0).RefutableInWidth 1 ∧ ¬ (pigeonholeExt 1 0).RefutableInWidth 0 ∧
    (pigeonholeExt 3 2).RefutableInWidth 3 ∧ ¬ (pigeonholeExt 3 2).RefutableInWidth 2 ∧
    (ordering 1).RefutableInWidth 0 ∧
    (ordering 2).RefutableInWidth 2 ∧ ¬ (ordering 2).RefutableInWidth 1 ∧
    (ordering 3).RefutableInWidth 3 ∧ ¬ (ordering 3).RefutableInWidth 2 ∧
    (ordering 5).RefutableInWidth 4 ∧ ¬ (ordering 5).RefutableInWidth 3 := by
  simp only [refutableInWidth_pigeonhole_iff (show 0 < 1 by decide),
    refutableInWidth_pigeonhole_iff (show 1 < 2 by decide),
    refutableInWidth_pigeonholeExt_iff (show 0 < 1 by decide),
    refutableInWidth_pigeonholeExt_iff (show 2 < 3 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 1 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 2 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 3 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 5 by decide)]
  decide

end CslibFrontierTests.Logics.Propositional.Resolution.ExactWidth
end

/-! ## Logics/Propositional/Resolution/SymRes.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.SymRes

open Cslib.Logic.PL CNF

/-- Model-boundary witness: on `[[(0, true)]] : CNF (Fin 3)`, swapping unused variables `1` and `2`
is a non-identity global symmetry (`≠ 1`), yet every global symmetry fixes `φ.vars = [0]`, so
support-rigid collapse `SymRefutableInSize φ s ↔ RefutableInSize φ s` applies. -/
example (s : ℕ) :
    let φ : CNF (Fin 3) := [[(0, true)]]
    φ.IsSymmetry (Equiv.swap (1 : Fin 3) 2) ∧
    Equiv.swap (1 : Fin 3) 2 ≠ 1 ∧
    (φ.SymRefutableInSize s ↔ φ.RefutableInSize s) := by
  intro φ
  refine ⟨?_, ?_, symRefutableInSize_iff_refutableInSize_of_rigid fun π hπ v hv => ?_⟩
  · intro c hc
    have hc' : c = [(0, true)] := List.mem_singleton.1 hc
    subst hc'
    refine ⟨[(0, true)], List.mem_cons_self, ?_⟩
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    simp [Clause.relabel, h0]
  · intro h
    have h1 := Equiv.congr_fun h 1
    simp at h1
  · have hv0 : v = 0 := by
      have : v ∈ ([0] : List (Fin 3)) := hv
      exact List.mem_singleton.1 this
    subst hv0
    obtain ⟨d, hd, hfin⟩ := hπ [(0, true)] List.mem_cons_self
    have hd' : d = [(0, true)] := List.mem_singleton.1 hd
    subst hd'
    have hmem : (π 0, true) ∈ ([(0, true)] : Clause (Fin 3)).toFinset := by
      rw [← hfin]
      simp [Clause.relabel]
    simpa using hmem

/-- Unsatisfiable support-rigid formula with unused ambient variables `1, 2 : Fin 3`:
`SymRefutableInSize` and `RefutableInSize` coincide despite non-trivial ambient symmetries, and
soundness yields unsatisfiability. -/
example :
    let φ : CNF (Fin 3) := [[(0, true)], [(0, false)]]
    (φ.SymRefutableInSize 3 ↔ φ.RefutableInSize 3) ∧
    φ.SymRefutableInSize 3 ∧
    ¬ φ.Satisfiable := by
  intro φ
  have hiff : φ.SymRefutableInSize 3 ↔ φ.RefutableInSize 3 :=
    symRefutableInSize_iff_refutableInSize_of_rigid fun π hπ v hv => by
      have hv0 : v = 0 := by
        have : v ∈ ([0, 0] : List (Fin 3)) := hv
        simpa using this
      subst hv0
      obtain ⟨d, hd, hfin⟩ := hπ [(0, true)] List.mem_cons_self
      have hmem : (π 0, true) ∈ d.toFinset := by
        rw [← hfin]
        simp [Clause.relabel]
      rcases List.mem_cons.1 hd with rfl | hd
      · simpa using hmem
      · rw [List.mem_singleton.1 hd] at hmem
        simp at hmem
  have hp : φ.IsProof [[], [(0, false)], [(0, true)]] :=
    ((IsProof.nil.mem List.mem_cons_self).mem (List.mem_cons_of_mem _ List.mem_cons_self)).resolvent
      0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  have href : φ.RefutableInSize 3 := ⟨_, hp, List.mem_cons_self, le_rfl⟩
  have hsym : φ.SymRefutableInSize 3 := href.symRefutableInSize
  exact ⟨hiff, hsym, hsym.not_satisfiable⟩

/-- Witness executing a non-trivial global symmetry on occurring variables: on
`φ = [[(0, true)], [(1, true)]] : CNF (Fin 2)`, `Equiv.swap 0 1` is a global symmetry moving the
occurring variables `0` and `1`; introducing `[(0, true)]` as an axiom and applying the symmetry
rule derives the distinct line `[(1, true)]` in a 2-line `SymRes` proof. -/
example :
    let φ : CNF (Fin 2) := [[(0, true)], [(1, true)]]
    φ.IsSymmetry (Equiv.swap (0 : Fin 2) 1) ∧
    φ.IsSymProof [[(1, true)], [(0, true)]] ∧
    ([(1, true)] : Clause (Fin 2)) ≠ [(0, true)] := by
  intro φ
  have hsym : φ.IsSymmetry (Equiv.swap (0 : Fin 2) 1) := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨[(1, true)], List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
    · rw [List.mem_singleton.1 hc]
      exact ⟨[(0, true)], List.mem_cons_self, by decide⟩
  have hax : φ.IsSymProof [[(0, true)]] := LineProof.nil.hyp List.mem_cons_self
  have hrel : Clause.relabel (Equiv.swap (0 : Fin 2) 1) [(0, true)] = [(1, true)] := by decide
  have hstep : φ.IsSymProof [[(1, true)], [(0, true)]] :=
    hrel ▸ hax.step (Or.inr ⟨[(0, true)], Equiv.swap 0 1, hsym, rfl⟩) fun
      | _, .head _ => List.mem_cons_self
  exact ⟨hsym, hstep, by decide⟩

end CslibFrontierTests.Logics.Propositional.Resolution.SymRes
end
