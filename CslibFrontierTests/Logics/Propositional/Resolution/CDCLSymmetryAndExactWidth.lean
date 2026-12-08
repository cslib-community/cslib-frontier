/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Logics.Propositional.Resolution.CDCLSymmetryAndExactWidth

/-!
# Regression Tests for `CDCL ↔ Resolution`, `SymRes` `PHP`, and Exact Resolution Widths

Binder-free concrete witnesses exercising nondeterministic asserting-clause `CDCL` conflict
learning, forward and backward `CDCL ↔ Resolution` simulations, Krishnamurthy `SymRes` refutations
and rigid-formula collapse, and all boundary regimes (`n = 0, 1, 2, 3, …`) of the exact Resolution
width characterizations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Logics.Propositional.Resolution.CDCLSymmetryAndExactWidth

open Cslib.Logic.PL CNF

/-! ### 1. Concrete `CDCL` Trace and Two-Way `CDCL ↔ Resolution` Witnesses -/

/-- Explicit asserting-clause `CDCL` refutation of `x₀ ∧ ¬x₀` (`Fin 1`) in `2` transitions
(`.propagate` followed by `.learnEmpty`), extracting a Resolution refutation and
unsatisfiability. -/
example :
    CDCLRefutableInSteps ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1)) 2 ∧
    RefutableInSize ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1)) 7 ∧
    ¬ Satisfiable ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1)) := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hprop : φ.CDCLStep ⟨φ, []⟩ (.propagate [(0, true)] (0, true))
      ⟨φ, [⟨(0, true), some [(0, true)]⟩]⟩ :=
    CDCLStep.propagate List.mem_cons_self List.mem_cons_self (by simp)
      (fun x hx hne => absurd (List.mem_singleton.1 hx) hne)
  have hres : ConflictResolves [⟨((0 : Fin 1), true), some [(0, true)]⟩] [(0, false)] [] :=
    ConflictResolves.resolve List.mem_cons_self List.mem_cons_self ConflictResolves.done
  have hempty : φ.CDCLStep ⟨φ, [⟨(0, true), some [(0, true)]⟩]⟩ (.learnEmpty [(0, false)])
      ⟨[] :: φ, []⟩ :=
    CDCLStep.learnEmpty (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun x hx => ⟨⟨(0, true), some [(0, true)]⟩, List.mem_cons_self,
        by rw [List.mem_singleton.1 hx]; rfl⟩) hres
  have hcdcl : φ.CDCLRefutableInSteps 2 :=
    ⟨[.propagate [(0, true)] (0, true), .learnEmpty [(0, false)]], ⟨[] :: φ, []⟩,
      .stepL hprop (.stepL hempty .refl), List.mem_cons_self, le_rfl⟩
  have hcard : φ.vars.toFinset.card = 1 := by decide
  obtain ⟨href, hunsat⟩ := hcdcl.refutableInSize
  rw [hcard] at href
  exact ⟨hcdcl, href, hunsat⟩

/-- Explicit `.learnBackjump` transition witness on the four-clause `2`-variable contradiction,
together with forward `IsProof.cdclRefutableInSteps_of_width_le` (`(2 + 3) * 7 = 35` steps) and
`RefutableInSize.cdclRefutableInSteps` (`(2 + 2) * 7 = 28` steps) simulations. -/
example :
    CDCLRefutableInSteps
      ([[((0 : Fin 2), true), (1, true)], [(0, true), (1, false)],
        [(0, false), (1, true)], [(0, false), (1, false)]] : CNF (Fin 2)) 35 ∧
    CDCLRefutableInSteps
      ([[((0 : Fin 2), true), (1, true)], [(0, true), (1, false)],
        [(0, false), (1, true)], [(0, false), (1, false)]] : CNF (Fin 2)) 28 ∧
    ∃ S' : CDCLState (Fin 2),
      CDCLStep
        ([[((0 : Fin 2), true), (1, true)], [(0, true), (1, false)],
          [(0, false), (1, true)], [(0, false), (1, false)]] : CNF (Fin 2))
        ⟨[[((0 : Fin 2), true), (1, true)], [(0, true), (1, false)],
          [(0, false), (1, true)], [(0, false), (1, false)]],
          [⟨(1, true), some [(0, true), (1, true)]⟩, ⟨(0, false), none⟩]⟩
        (.learnBackjump [(0, true), (1, false)] [(0, true), (0, true)] (0, true) []) S' := by
  let φ : CNF (Fin 2) :=
    [[(0, true), (1, true)], [(0, true), (1, false)],
     [(0, false), (1, true)], [(0, false), (1, false)]]
  let c0 : Clause (Fin 2) := [(0, true), (1, true)]
  let c1 : Clause (Fin 2) := [(0, true), (1, false)]
  let c2 : Clause (Fin 2) := [(0, false), (1, true)]
  let c3 : Clause (Fin 2) := [(0, false), (1, false)]
  have hp0 : φ.IsProof [c3, c2, c1, c0] :=
    (((IsProof.nil.mem (by decide)).mem (by decide)).mem (by decide)).mem (by decide)
  let r_pos := c0.resolvent c1 1
  have hp1 : φ.IsProof (r_pos :: [c3, c2, c1, c0]) :=
    hp0.resolvent 1 (by decide) (by decide) (by decide) (by decide)
  let r_neg := c2.resolvent c3 1
  have hp2 : φ.IsProof (r_neg :: r_pos :: [c3, c2, c1, c0]) :=
    hp1.resolvent 1 (by decide) (by decide) (by decide) (by decide)
  let r_empty := r_pos.resolvent r_neg 0
  have hp3 : φ.IsProof (r_empty :: r_neg :: r_pos :: [c3, c2, c1, c0]) :=
    hp2.resolvent 0 (by decide) List.mem_cons_self (by decide) (by decide)
  have hnil : [] ∈ (r_empty :: r_neg :: r_pos :: [c3, c2, c1, c0]) := by decide
  have hw : ∀ c ∈ (r_empty :: r_neg :: r_pos :: [c3, c2, c1, c0]), c.width ≤ 2 := by decide
  have hvars : φ.vars.toFinset.card = 2 := by decide
  have hsim1 := hp3.cdclRefutableInSteps_of_width_le hnil hw
  have href_sz : φ.RefutableInSize 7 :=
    ⟨r_empty :: r_neg :: r_pos :: [c3, c2, c1, c0], hp3, hnil, le_rfl⟩
  have hsim2 := href_sz.cdclRefutableInSteps
  simp only [hvars, List.length_cons, List.length_nil] at hsim1 hsim2
  have hbj : φ.CDCLStep
      ⟨φ, [⟨(1, true), some c0⟩, ⟨(0, false), none⟩]⟩
      (.learnBackjump c1 [(0, true), (0, true)] (0, true) [])
      ⟨[(0, true), (0, true)] :: φ, [⟨(0, true), some [(0, true), (0, true)]⟩]⟩ :=
    CDCLStep.learnBackjump (by decide)
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨⟨(0, false), none⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · rw [List.mem_singleton.1 hx]
          exact ⟨⟨(1, true), some c0⟩, List.mem_cons_self, rfl⟩)
      (ConflictResolves.resolve (by decide) (by decide) ConflictResolves.done)
      List.mem_cons_self
      ⟨[⟨(1, true), some c0⟩], (0, false), rfl⟩
      (by simp)
      (fun x hx hne => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hne
        · exact absurd (List.mem_singleton.1 hx) hne)
  exact ⟨hsim1, hsim2, _, hbj⟩

/-! ### 2. Concrete `SymRes` Refutations and Rigid-Formula Collapse -/

/-- Krishnamurthy's `(2 n² + 2 n + 1)`-line `SymRes` refutation of `PHP^1_0` (`1` line), `PHP^2_1`
(`5` lines), and `PHP^3_2` (`13` lines), plus soundness. -/
example :
    (pigeonhole 1 0).SymRefutableInSize 1 ∧
    (pigeonhole 2 1).SymRefutableInSize 5 ∧
    (pigeonhole 3 2).SymRefutableInSize 13 ∧
    ¬ (pigeonhole 3 2).Satisfiable :=
  ⟨symRefutableInSize_pigeonhole_succ 0,
   symRefutableInSize_pigeonhole_succ 1,
   symRefutableInSize_pigeonhole_succ 2,
   symRefutableInSize_sound_and_rigid.1 (symRefutableInSize_pigeonhole_succ 2)⟩

/-- Concrete rigid formula on `Fin 2` (`[[(0, true)], [(0, false)], [(1, true), (0, true)]]`) where
only `π = 1` is a symmetry, witnessing `(SymRefutableInSize ↔ RefutableInSize)`. -/
example :
    SymRefutableInSize
      ([[((0 : Fin 2), true)], [(0, false)], [(1, true), (0, true)]] : CNF (Fin 2)) 3 ↔
    RefutableInSize
      ([[((0 : Fin 2), true)], [(0, false)], [(1, true), (0, true)]] : CNF (Fin 2)) 3 := by
  refine symRefutableInSize_sound_and_rigid.2.2 fun π hπ => ?_
  by_cases h0 : π 0 = 0
  · apply Equiv.ext
    rintro ⟨_ | _ | v, hv⟩
    · exact h0
    · have hne10 : π 1 ≠ 0 := fun h10 =>
        absurd (π.injective (h10.trans h0.symm)) (by decide)
      rcases hπ1 : π 1 with ⟨_ | _ | w, hw⟩
      · exact absurd hπ1 hne10
      · exact hπ1
      · omega
    · omega
  · exfalso
    have h01 : π 0 = 1 := by
      rcases hπ0 : π 0 with ⟨_ | _ | w, hw⟩
      · exact absurd hπ0 h0
      · rfl
      · omega
    obtain ⟨d, hd, hfin⟩ := hπ [(0, false)] (by decide)
    have hmem : ((1 : Fin 2), false) ∈ d :=
      List.mem_toFinset.1 (hfin ▸ by simp [Clause.relabel, h01])
    clear hfin hπ
    revert d hd hmem
    decide

/-! ### 3. Concrete Boundary Witnesses for All Four Exact Resolution Width Laws -/

/-- Exact width boundaries of `CNF.pigeonhole m n` at `n = 0` (`0`), `n = 1` (`2`), and `n = 3`
(`3`). -/
example :
    (pigeonhole 1 0).RefutableInWidth 0 ∧
    (pigeonhole 2 1).RefutableInWidth 2 ∧ ¬ (pigeonhole 2 1).RefutableInWidth 1 ∧
    (pigeonhole 4 3).RefutableInWidth 3 ∧ ¬ (pigeonhole 4 3).RefutableInWidth 2 := by
  simp only [refutableInWidth_pigeonhole_iff (show 0 < 1 by decide),
    refutableInWidth_pigeonhole_iff (show 1 < 2 by decide),
    refutableInWidth_pigeonhole_iff (show 3 < 4 by decide)]
  decide

/-- Exact width boundaries of `3`-CNF `CNF.pigeonholeExt m n` at `n = 0` (`1`), `n = 2` (`3`), and
`n = 4` (`4`). -/
example :
    (pigeonholeExt 1 0).RefutableInWidth 1 ∧ ¬ (pigeonholeExt 1 0).RefutableInWidth 0 ∧
    (pigeonholeExt 3 2).RefutableInWidth 3 ∧ ¬ (pigeonholeExt 3 2).RefutableInWidth 2 ∧
    (pigeonholeExt 5 4).RefutableInWidth 4 ∧ ¬ (pigeonholeExt 5 4).RefutableInWidth 3 := by
  simp only [refutableInWidth_pigeonholeExt_iff (show 0 < 1 by decide),
    refutableInWidth_pigeonholeExt_iff (show 2 < 3 by decide),
    refutableInWidth_pigeonholeExt_iff (show 4 < 5 by decide)]
  decide

/-- Exact width boundaries (`0`, `2`, `3`, `4`) and `(n + 3) * n ^ 3` `CDCL` bound (`1000` at
`n = 5`) on `CNF.ordering n` at `n = 1, 2, 3, 5`. -/
example :
    (ordering 1).RefutableInWidth 0 ∧
    (ordering 2).RefutableInWidth 2 ∧ ¬ (ordering 2).RefutableInWidth 1 ∧
    (ordering 3).RefutableInWidth 3 ∧ ¬ (ordering 3).RefutableInWidth 2 ∧
    (ordering 5).RefutableInWidth 4 ∧ ¬ (ordering 5).RefutableInWidth 3 ∧
    (ordering 5).CDCLRefutableInSteps 1000 := by
  have h1 := refutableInWidth_ordering_iff (n := 1) (w := 0) (by decide)
  have h2a := refutableInWidth_ordering_iff (n := 2) (w := 2) (by decide)
  have h2b := refutableInWidth_ordering_iff (n := 2) (w := 1) (by decide)
  have h3a := refutableInWidth_ordering_iff (n := 3) (w := 3) (by decide)
  have h3b := refutableInWidth_ordering_iff (n := 3) (w := 2) (by decide)
  have h5a := refutableInWidth_ordering_iff (n := 5) (w := 4) (by decide)
  have h5b := refutableInWidth_ordering_iff (n := 5) (w := 3) (by decide)
  have h5c := cdclRefutableInSteps_ordering (n := 5) (by decide)
  exact ⟨h1.2 (by decide), h2a.2 (by decide), fun h => absurd (h2b.1 h) (by decide),
    h3a.2 (by decide), fun h => absurd (h3b.1 h) (by decide),
    h5a.2 (by decide), fun h => absurd (h5b.1 h) (by decide), h5c⟩

/-- Exact width `2 k` and sharp `2 k` vs. `2 k + 1` pebble threshold on `CNF.countTwo (2 * k + 1)`
at `k = 0, 1, 2`. -/
example :
    (countTwo 1).RefutableInWidth 0 ∧
    ¬ Nonempty (DuplicatorStrategy (countTwo 1) 1) ∧
    Nonempty (DuplicatorStrategy (countTwo 3) 2) ∧
    (countTwo 3).RefutableInWidth 2 ∧ ¬ (countTwo 3).RefutableInWidth 1 ∧
    ¬ Nonempty (DuplicatorStrategy (countTwo 3) 3) ∧
    Nonempty (DuplicatorStrategy (countTwo 5) 4) ∧
    (countTwo 5).RefutableInWidth 4 ∧ ¬ (countTwo 5).RefutableInWidth 3 ∧
    ¬ Nonempty (DuplicatorStrategy (countTwo 5) 5) :=
  ⟨(refutableInWidth_countTwo_iff (k := 0) (w := 0)).2 (by decide),
   not_nonempty_duplicatorStrategy_countTwo 0,
   nonempty_duplicatorStrategy_countTwo 1 (by decide),
   (refutableInWidth_countTwo_iff (k := 1) (w := 2)).2 (by decide),
   fun h => absurd ((refutableInWidth_countTwo_iff (k := 1) (w := 1)).1 h) (by decide),
   not_nonempty_duplicatorStrategy_countTwo 1,
   nonempty_duplicatorStrategy_countTwo 2 (by decide),
   (refutableInWidth_countTwo_iff (k := 2) (w := 4)).2 (by decide),
   fun h => absurd ((refutableInWidth_countTwo_iff (k := 2) (w := 3)).1 h) (by decide),
   not_nonempty_duplicatorStrategy_countTwo 2⟩

end CslibFrontierTests.Logics.Propositional.Resolution.CDCLSymmetryAndExactWidth
