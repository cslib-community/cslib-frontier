/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic
import Mathlib.Tactic.NormNum

/-!
# Client tests for `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic`

Exercises the public interface and model boundaries of one-sided Tait-style `TC0Frege` from a
strict `module` client:
- threshold formula evaluation, negation duality, size, and depth;
- threshold syntax boundaries: duplicate inputs (multiplicity), above-arity cutoffs, and the
  double-negation truncation boundary `(atLeast 2 []).neg.neg = atLeast 1 []` with preserved
  Boolean duality;
- `DMFormula` embedding, unified `ofClause` bridge, direct `LineProof` representation, linear-line
  Resolution simulation (`CNF.IsProof.dmFrege` / `CNF.IsProof.tc0frege`), and fixed depth-`1` CNF
  completeness;
- positive-depth (`d = 1`, `n = 64 ^ 8`) non-vacuity of the `PHP.DMFrege` lower bound, exhibiting
  an actual depth-`1` `PHP.DMFrege` refutation and verifying the arithmetic lower bound exceeds `1`.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.ThresholdFrege.Basic

open Cslib Cslib.Logic.PL

/-- Basic threshold gate evaluation, negation duality, size, and depth. -/
example :
    let f : TCFormula (Fin 3) := .atLeast 2 [.lit 0 true, .lit 1 true, .lit 2 true]
    let σ : Fin 3 → Bool := fun i => i != 2
    let τ : Fin 3 → Bool := fun i => i == 0
    f.eval σ = true ∧ f.neg.eval σ = false ∧
      f.eval τ = false ∧ f.neg.eval τ = true ∧
      f.subSize = 4 ∧ f.neg.subSize = 4 ∧ f.depth = 1 ∧ f.neg.depth = 1 := by
  intro f σ τ
  refine ⟨by simp [f, σ], by simp [f, σ], by simp [f, τ], by simp [f, τ],
    by simp [f], by simp [f], by simp [f], by simp [f]⟩

/-- Threshold syntax boundaries: duplicate inputs (counted with multiplicity), above-arity cutoffs,
and the double-negation truncation boundary `(atLeast 2 []).neg.neg = atLeast 1 []` where Boolean
duality still holds. -/
example :
    let dup : TCFormula (Fin 1) := .atLeast 2 [.lit 0 true, .lit 0 true]
    let over : TCFormula (Fin 2) := .atLeast 3 [.lit 0 true, .lit 1 true]
    let trunc : TCFormula (Fin 1) := .atLeast 2 []
    let σAll : Fin 1 → Bool := fun _ => true
    let σNone : Fin 1 → Bool := fun _ => false
    dup.eval σAll = true ∧ dup.neg.eval σAll = false ∧
      dup.eval σNone = false ∧ dup.neg.eval σNone = true ∧
      over.eval (fun _ => true) = false ∧ over.neg.eval (fun _ => true) = true ∧
      (TCFormula.atLeast 0 ([] : List (TCFormula (Fin 1)))).eval σNone = true ∧
      (TCFormula.atLeast 1 ([] : List (TCFormula (Fin 1)))).eval σAll = false ∧
      trunc.neg = .atLeast 0 [] ∧
      trunc.neg.neg = .atLeast 1 [] ∧
      trunc.neg.eval σAll = !trunc.eval σAll ∧
      trunc.neg.neg.eval σAll = trunc.eval σAll := by
  intro dup over trunc σAll σNone
  refine ⟨by simp [dup, σAll], by simp [dup, σAll], by simp [dup, σNone], by simp [dup, σNone],
    by simp [over], by simp [over], by simp, by simp,
    by simp [trunc], by simp [trunc], by simp [trunc], by simp [trunc]⟩

/-- `DMFormula` embedding preserves evaluation, negation, size, depth, and clause encoding. -/
example :
    let f : PHP.DMFormula (Fin 2) :=
      .or [.lit 0 true, .and [.lit 0 false, .lit 1 true]]
    let σ : Fin 2 → Bool := fun i => i == 1
    (TCFormula.ofDM f).eval σ = true ∧ f.eval σ = true ∧
      TCFormula.ofDM f.neg = (TCFormula.ofDM f).neg ∧
      (TCFormula.ofDM f).subSize = 5 ∧ f.subSize = 5 ∧
      (TCFormula.ofDM f).depth = 2 ∧ f.depth = 2 ∧
      ∀ c : Clause (Fin 2), TCFormula.ofClause c = TCFormula.ofDM (PHP.DMFormula.ofClause c) := by
  intro f σ
  have hEval : (TCFormula.ofDM f).eval σ = true := by simp [f, σ]
  have hSz : (TCFormula.ofDM f).subSize = 5 := by simp [f]
  have hDep : (TCFormula.ofDM f).depth = 2 := by simp [f]
  exact ⟨hEval, (TCFormula.eval_ofDM σ f).symm.trans hEval, TCFormula.ofDM_neg f,
    hSz, (TCFormula.subSize_ofDM f).symm.trans hSz,
    hDep, (TCFormula.depth_ofDM f).symm.trans hDep, fun _ => rfl⟩

/-- `DMFrege.IsProof.toTC0Frege`, `proofSize_map_ofDM`, and direct `LineProof` representation. -/
example :
    let dmp : List (PHP.DMFormula (Fin 1)) :=
      [.or [.lit 0 true, (PHP.DMFormula.lit 0 true).neg]]
    TC0Frege.IsProof ([] : List (TCFormula (Fin 1))) (dmp.map TCFormula.ofDM) ∧
      LineProof (TC0Frege.rules (Fin 1)) ∅ (dmp.map TCFormula.ofDM) ∧
      TC0Frege.proofSize (dmp.map TCFormula.ofDM) = PHP.DMFrege.proofSize dmp := by
  have hdmp : PHP.DMFrege.IsProof ([] : List (PHP.DMFormula (Fin 1)))
      [.or [.lit 0 true, (PHP.DMFormula.lit 0 true).neg]] :=
    PHP.DMFrege.IsProof.excludedMiddle (.lit 0 true) .nil
  have htc := hdmp.toTC0Frege
  exact ⟨htc, by simpa [TC0Frege.IsProof] using htc, TC0Frege.proofSize_map_ofDM _⟩

/-- Depth-`1` linear-line simulation of Resolution (`L.length ≤ 4 * ls.length`) and fixed depth-`1`
CNF completeness on an unsatisfiable 1-variable CNF. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    (∃ L, TC0Frege.IsProof (φ.map TCFormula.ofClause) L ∧ TCFormula.or [] ∈ L ∧
      (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 12) ∧
    (∃ s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) 1 s) ∧
    ¬ CNF.Satisfiable φ := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hres : φ.IsProof [[], [(0, false)], [(0, true)]] := by
    have h1 : φ.IsProof [[(0, true)]] := CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[(0, false)], [(0, true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [Clause.resolvent] using h2.resolvent 0
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  obtain ⟨L, hL, hmem, hdep, hlen⟩ := hres.tc0frege
  have hbot : TCFormula.or [] ∈ L := by
    simpa [TCFormula.ofClause_eq_or] using hmem [] List.mem_cons_self
  have hunsat : ¬ CNF.Satisfiable φ :=
    CNF.not_satisfiable_of_tc0frege ⟨L, hL, hbot, hdep, le_rfl⟩
  exact ⟨⟨L, hL, hbot, hdep, by simpa using hlen⟩,
    CNF.exists_tc0frege_refutation_iff_not_satisfiable.mpr hunsat, hunsat⟩

/-- Positive-depth (`d = 1`, `n = 64 ^ 8`) non-vacuity and non-triviality of the separation:
1. `PHP^{64^8 + 1}_{64^8}` actually admits a depth-`1` `PHP.DMFrege` refutation `L` (obtained
   directly via `CNF.IsProof.dmFrege`);
2. the stretched-exponential lower bound at `(d = 1, n = 64 ^ 8)` evaluates to `2 > 1`, so
   `stretchedExponential_separation_from_DMFrege 1 (64 ^ 8)` yields `1 < PHP.DMFrege.proofSize L`
   on an admitted witness while also giving a depth-`3` polynomial-size `TC0Frege` refutation. -/
example :
    let n := 64 ^ 8
    TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses n) 3 (TC0Frege.phpSizeBound n) ∧
    (∃ L : List (PHP.DMFormula (Fin (n + 1) × Fin n)),
      PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map PHP.DMFormula.ofClause) L ∧
      .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      1 < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) / 64) ∧
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) / 64) ≤ PHP.DMFrege.proofSize L) := by
  intro n
  have hunsat : ¬ (CNF.pigeonhole (n + 1) n).Satisfiable :=
    mt CNF.satisfiable_pigeonhole_iff.mp (by omega)
  obtain ⟨_, ls, hls, hnil, -⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.mpr hunsat
  obtain ⟨L, hL, hmem, hdep, -⟩ := hls.dmFrege
  have ⟨hup, hlb⟩ := TC0Frege.stretchedExponential_separation_from_DMFrege 1 n
  have hpow : ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) = 64 := by
    have hn : (n : ℝ) = (64 : ℝ) ^ (8 : ℕ) := by norm_num [n]
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : 1 < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) / 64) := by
    rw [hpow]
    norm_num
  exact ⟨hup, ⟨L, hL, hmem [] hnil, hdep, hlt, hlb L hL (hmem [] hnil) hdep⟩⟩

/-- Polynomial upper-bound witness and asymptotic no-polynomial-simulation corollary on `PHP`. -/
example :
    PolynomiallyBounded TC0Frege.phpSizeBound ∧
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ m s, TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses m) 3 s →
        ∃ L : List (PHP.DMFormula (Fin (m + 1) × Fin m)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (m + 1) m).map PHP.DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ 2) ∧ PHP.DMFrege.proofSize L ≤ f s :=
  ⟨TC0Frege.polynomiallyBounded_phpSizeBound,
    TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole 2⟩

end CslibFrontierTests.Logics.Propositional.Frege.ThresholdFrege.Basic
