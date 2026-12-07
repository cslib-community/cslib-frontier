/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-!
# Tests for Segerlind–Buss–Impagliazzo `Res(k)` lower bounds

Exercises `CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound` as a strict `module`
client on concrete instances of `decodeCoord`, `sbiCover`, `sbiHeight`, `normalizeDNF`,
`sbiSwitching_prob_le`, `WClause`/`toCNF`, `exists_unsat_expanding_wcnf`,
`exists_unsat_wcnf_resK_size_ge`, and `exists_unsat_wcnf_resK_superpolynomial`.
-/

public section

open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResKLowerBound

/-- `decodeCoord` maps `0 ↦ some true`, `1 ↦ some false`, and `2 ↦ none` for `M = 2`. -/
theorem witness_decodeCoord :
    SBI.decodeCoord 2 ⟨0, by omega⟩ = some true ∧
      SBI.decodeCoord 2 ⟨1, by omega⟩ = some false ∧
      SBI.decodeCoord 2 ⟨2, by omega⟩ = none := by
  decide

/-- Concrete values of `sbiCover` and `sbiHeight` at `M = 1, k = 1, b = 1`. -/
theorem witness_sbiHeight :
    SBI.sbiCover 1 1 1 = 2 ∧ SBI.sbiHeight 1 1 1 = 2 := by
  decide

/-- `normalizeDNF` deduplicates literals and drops contradictory terms. -/
theorem witness_normalizeDNF :
    let F : DNF (Fin 2) :=
      [[((0 : Fin 2), true), ((0 : Fin 2), true)], [((0 : Fin 2), true), ((0 : Fin 2), false)]]
    SBI.normalizeDNF F = [[((0 : Fin 2), true)]] ∧
      ∀ σ : Fin 2 → Bool, (SBI.normalizeDNF F).eval σ = F.eval σ := by
  refine ⟨by decide, ?_⟩
  exact (SBI.normalizeDNF_spec (k := 2) (by decide)).2

/-- Concrete strictly-positive-LHS application of `sbiSwitching_prob_le` at `M = 2, k = 1, b = 1`
on the 5-variable OR 1-DNF over `Fin 5` (`sbiHeight 2 1 1 = 4`, so the all-free restriction has
decision-tree depth `5 > 4` and strictly positive probability). -/
theorem witness_sbiSwitching :
    let F : DNF (Fin 5) :=
      [[((0 : Fin 5), true)], [(1, true)], [(2, true)], [(3, true)], [(4, true)]]
    0 < SBI.restrictProb 2 (fun ω : Fin 5 → Fin (2 * 2) =>
        ¬ SBI.HasShallowTree F (SBI.decodeRestrict 2 ω) (SBI.sbiHeight 2 1 1)) ∧
    SBI.restrictProb 2 (fun ω : Fin 5 → Fin (2 * 2) =>
        ¬ SBI.HasShallowTree F (SBI.decodeRestrict 2 ω) (SBI.sbiHeight 2 1 1)) ≤
      (1 / 2 : ℝ) ^ 1 := by
  intro F
  refine ⟨?_, SBI.sbiSwitching_prob_le (M := 2) (by omega) 1 1 F (by decide)⟩
  let ω₀ : Fin 5 → Fin (2 * 2) := fun _ => ⟨2, by omega⟩
  have hnot : ¬ SBI.HasShallowTree F (SBI.decodeRestrict 2 ω₀) (SBI.sbiHeight 2 1 1) := by
    rintro ⟨T, hTd, hTc⟩
    have hsub := Cslib.DecisionTree.subset_queries_of_forall_update_ne hTc
      (x := fun _ => false) (S := Finset.univ) fun i _ => by
        fin_cases i <;> decide
    have hcard := (Finset.card_le_card hsub).trans (T.card_queries_le_depth _)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hh : SBI.sbiHeight 2 1 1 = 4 := by decide
    omega
  have hne : Nonempty (Fin 5 → Fin (2 * 2)) := ⟨ω₀⟩
  simp only [SBI.restrictProb, hne, ↓reduceDIte]
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
    ⟨ω₀, hnot, Cslib.Probability.PMF.mem_support_uniformOfFintype ω₀⟩

/-- Concrete `WClause` / `toCNF` witness and non-vacuous `restrictProb_clause_damaged_le` bound
(`1 * 2 ^ 2 / 8 ^ 1 = 1 / 2 < 1`). -/
theorem witness_wclause_damage :
    let c : SBI.WClause 2 2 := ⟨Function.Embedding.refl (Fin 2), fun _ => true⟩
    let Φ : Fin 1 → SBI.WClause 2 2 := fun _ => c
    SBI.toCNF Φ = [[((0 : Fin 2), true), ((1 : Fin 2), true)]] ∧
      SBI.restrictProb 8 (fun ω : Fin 2 → Fin (2 * 8) =>
        ∃ i : Fin 1, 1 ≤ ((CNF.clauseVars (Φ i).toClause).filter
          fun v => SBI.decodeCoord 8 (ω v) ≠ none).card) ≤
        ((1 : ℕ) : ℝ) * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 1 :=
  ⟨by decide, SBI.restrictProb_clause_damaged_le (M := 8) (q := 1) (by omega) _⟩

/-- Concrete instantiation of `exists_unsat_expanding_wcnf` at `w = 8, n = 8`. -/
theorem witness_exists_unsat_expanding_wcnf :
    ∃ Φ : Fin (2 ^ 8 * 8) → SBI.WClause 8 8, ¬ (SBI.toCNF Φ).Satisfiable := by
  obtain ⟨Φ, hunsat, -⟩ := SBI.exists_unsat_expanding_wcnf (n := 8) (w := 8)
    (le_refl 8) (le_refl 8)
  exact ⟨Φ, hunsat⟩

/-- Concrete instantiation of the exponential and superpolynomial general `Res(k)` lower bounds. -/
theorem witness_resK_lower_bounds :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n), ¬ φ.Satisfiable ∧ φ.length = 2 ^ 32 * n ∧
        (∀ c ∈ φ, c.width ≤ 32) ∧
        ∀ s : ℕ, ResK.RefutableInSize 1 φ s → (2 : ℝ) ^ ((n : ℝ) ^ (1 / (8 : ℝ)) / 2) ≤ s) ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n), ¬ φ.Satisfiable ∧ φ.length = 2 ^ 32 * n ∧
        (∀ c ∈ φ, c.width ≤ 32) ∧ ¬ ResK.RefutableInSize 1 φ (n ^ 2)) :=
  ⟨by simpa using SBI.exists_unsat_wcnf_resK_size_ge (k := 1) (le_refl 1),
   by simpa using SBI.exists_unsat_wcnf_resK_superpolynomial (k := 1) (le_refl 1) 2⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResKLowerBound
