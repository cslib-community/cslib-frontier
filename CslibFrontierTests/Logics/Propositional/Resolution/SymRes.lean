/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Logics.Propositional.Resolution.SymRes

/-!
# Regression Tests for Global Symmetry-Rule Resolution (`SymRes`)

Strict-`module` client witnesses exercising `SymRes` (`LineProof` over `symResolutionRules`),
soundness, formula-support rigidity in the presence of unused ambient variables, and the
quadratic-size `SymRes` upper bound on `CNF.pigeonhole (n + 1) n`.
-/

assert_not_exists Real
assert_not_exists Complex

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

/-- Quadratic `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes` upper bound at boundary `n = 0` (`1` line)
and `n = 2` (`13` lines), together with soundness. -/
example :
    (pigeonhole 1 0).SymRefutableInSize 1 ∧
    (pigeonhole 3 2).SymRefutableInSize 13 ∧
    ¬ (pigeonhole 3 2).Satisfiable :=
  ⟨symRefutableInSize_pigeonhole_succ 0,
   symRefutableInSize_pigeonhole_succ 2,
   (symRefutableInSize_pigeonhole_succ 2).not_satisfiable⟩

end CslibFrontierTests.Logics.Propositional.Resolution.SymRes
