/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
import Mathlib.Tactic.NormNum

/-!
# Client tests for bounded-depth Frege and `AC⁰`-Frege PHP lower bounds

Exercises the public interface of `CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP` from a
strict `module` client using ordinary `import` (no `import all`, no `native_decide`):

* Concrete `DMFrege` and `Frege` refutations of `PHP^1_0` (`n = 0, d = 0`) verifying tightness of
  both `two_pow_le_proofSize_of_pigeonhole_refutation` bounds at `proofSize = 1`.
* Concrete multi-step `DMFrege` refutation of `PHP^2_1` (`n = 1, d = 1`) using `hyp` and `cut`,
  verifying `DMFrege.IsProof.eval`, `DMFormula.eval_ofClause`, and `DMFormula.depth_ofClause_le`.
* Concrete `DMFrege` soundness check exercising `excludedMiddle`, `weaken`, `orUnmerge`, `orMerge`,
  and `andIntro`.
* Constant alternation depth (`≤ 1`) of all `PHP^{n+1}_n` clauses in both `DMFormula.ofClause` and
  `Clause.toFormula` for arbitrary `n`, plus `Frege.Formula.eval_toDM`.
* Non-trivial lower bound `2 ≤ proofSize L` at `d = 0, n = 4096` for both `DMFrege` and `Frege`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthPHP

open Cslib.Logic.PL
open Cslib.Logic.PL.PHP

/-! ### Boundary tightness on `PHP^1_0` (`n = 0, d = 0`) -/

/-- Concrete 1-line `DMFrege` refutation of `PHP^1_0`: `proofSize = 1` matches the lower bound
`2 ^ (⌊0 ^ (1 / 2)⌋ / 64) = 1`. -/
example :
    ∃ L : List (DMFormula (Fin 1 × Fin 0)),
      DMFrege.IsProof ((CNF.pigeonhole 1 0).map DMFormula.ofClause) L ∧
      .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 0) ∧
      2 ^ (Nat.floor ((0 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) ≤ DMFrege.proofSize L ∧
      DMFrege.proofSize L = 1 := by
  have hmem : DMFormula.ofClause (CNF.pigeonClause (m := 1) 0 0) ∈
      (CNF.pigeonhole 1 0).map DMFormula.ofClause :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨0, rfl⟩))
  have hnil : DMFormula.ofClause (CNF.pigeonClause (m := 1) 0 0) = .or [] := rfl
  rw [hnil] at hmem
  refine ⟨[.or []], .hyp .nil hmem, List.mem_cons_self .., fun f hf => ?_, ?_, ?_⟩
  · simp only [List.mem_singleton] at hf
    subst hf
    simp
  · simpa using DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation (d := 0)
      (.hyp .nil hmem) (List.mem_cons_self ..) fun f hf => by
        simp only [List.mem_singleton] at hf
        subst hf
        simp
  · simp [DMFrege.proofSize]

/-- Concrete 1-line `Frege` refutation of `PHP^1_0`: `Frege.proofSize = 1` matches the lower bound
at `n = 0, d = 0`. -/
example :
    ∃ L : List (Frege.Formula (Fin 1 × Fin 0)),
      Frege.IsProof ((CNF.pigeonhole 1 0).map Clause.toFormula) L ∧
      ⊥ ∈ L ∧ (∀ φ ∈ L, Frege.Formula.altDepth φ ≤ 0) ∧
      2 ^ (Nat.floor ((0 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) ≤ Frege.proofSize L ∧
      Frege.proofSize L = 1 := by
  have hmem : Clause.toFormula (CNF.pigeonClause (m := 1) 0 0) ∈
      (CNF.pigeonhole 1 0).map Clause.toFormula :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨0, rfl⟩))
  have hbot : Clause.toFormula (CNF.pigeonClause (m := 1) 0 0) = ⊥ := rfl
  rw [hbot] at hmem
  have hdep : ∀ φ ∈ [(⊥ : Frege.Formula (Fin 1 × Fin 0))], Frege.Formula.altDepth φ ≤ 0 := by
    intro φ hφ
    simp only [List.mem_singleton] at hφ
    subst hφ
    simp [Frege.Formula.altDepth]
  refine ⟨[⊥], .hyp .nil hmem, List.mem_cons_self .., hdep, ?_, ?_⟩
  · simpa using Frege.two_pow_le_proofSize_of_pigeonhole_refutation
      (.hyp .nil hmem) (List.mem_cons_self ..) hdep
  · simp [Frege.proofSize, Proposition.size]

/-! ### Concrete multi-step `DMFrege` refutation of `PHP^2_1` (`n = 1, d = 1`) -/

/-- Explicit depth-1 `DMFrege` refutation of `PHP^2_1` using `hyp` and two `cut` steps, and its
soundness witness (`¬ (CNF.pigeonhole 2 1).Satisfiable`). -/
example :
    ∃ L : List (DMFormula (Fin 2 × Fin 1)),
      DMFrege.IsProof ((CNF.pigeonhole 2 1).map DMFormula.ofClause) L ∧
      .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      ¬ (CNF.pigeonhole 2 1).Satisfiable := by
  let Γ := (CNF.pigeonhole 2 1).map DMFormula.ofClause
  have hp0 : DMFormula.or [.lit ((0 : Fin 2), (0 : Fin 1)) true] ∈ Γ :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨0, rfl⟩))
  have hp1 : DMFormula.or [.lit ((1 : Fin 2), (0 : Fin 1)) true] ∈ Γ :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨1, rfl⟩))
  have hh01 :
      DMFormula.or [.lit ((0 : Fin 2), (0 : Fin 1)) false,
        .lit ((1 : Fin 2), (0 : Fin 1)) false] ∈ Γ :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inr ⟨0, 1, 0, by decide, rfl⟩))
  let L₁ : List (DMFormula (Fin 2 × Fin 1)) := [.or [.lit (0, 0) true]]
  let L₂ := .or [.lit (1, 0) true] :: L₁
  let L₃ := .or [.lit (0, 0) false, .lit (1, 0) false] :: L₂
  let L₄ := .or [.lit (1, 0) false] :: L₃
  let L₅ := .or [] :: L₄
  have h1 : DMFrege.IsProof Γ L₁ := .hyp .nil hp0
  have h2 : DMFrege.IsProof Γ L₂ := .hyp h1 hp1
  have h3 : DMFrege.IsProof Γ L₃ := .hyp h2 hh01
  have h4 : DMFrege.IsProof Γ L₄ := by
    have hcut := DMFrege.IsProof.cut h3
      (a := .lit ((0 : Fin 2), (0 : Fin 1)) true) (fs := [])
      (gs := [.lit ((1 : Fin 2), (0 : Fin 1)) false]) (by simp [L₃, L₂, L₁]) (by simp [L₃])
    simpa [L₄] using hcut
  have h5 : DMFrege.IsProof Γ L₅ := by
    have hcut := DMFrege.IsProof.cut h4
      (a := .lit ((1 : Fin 2), (0 : Fin 1)) true) (fs := []) (gs := [])
      (by simp [L₄, L₃, L₂]) (by simp [L₄])
    simpa [L₅] using hcut
  have hdep : ∀ f ∈ L₅, f.depth ≤ 1 := by
    intro f hf
    simp only [L₅, L₄, L₃, L₂, L₁, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        simp
  refine ⟨L₅, h5, List.mem_cons_self .., hdep, fun ⟨σ, hσ⟩ => ?_⟩
  have hΓ : ∀ γ ∈ Γ, γ.eval σ = true := by
    intro γ hγ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
    rw [DMFormula.eval_ofClause]
    exact List.all_eq_true.mp hσ c hc
  have hbot := h5.eval hΓ (.or []) (List.mem_cons_self ..)
  simp at hbot

/-! ### `DMFrege` structural rules & `Formula.toDM` faithfulness -/

/-- Exercise `excludedMiddle`, `orUnmerge`, `orMerge`, `weaken`, and `andIntro` with
`IsProof.eval`. -/
example (σ : Fin 1 → Bool) :
    let a : DMFormula (Fin 1) := .lit 0 true
    (DMFormula.or [.and [a], a.neg]).eval σ = true := by
  intro a
  let L₁ : List (DMFormula (Fin 1)) := [.or [a, a.neg]]
  let L₂ := .or [.or [a], a.neg] :: L₁
  let L₃ := .or [a, a.neg] :: L₂
  let L₄ := .or [.and [a], a.neg] :: L₃
  have h1 : DMFrege.IsProof [] L₁ := .excludedMiddle a .nil
  have h2 : DMFrege.IsProof [] L₂ :=
    .orUnmerge (fs₁ := []) (fs₂ := [a]) (fs₃ := [a.neg]) h1 (List.mem_cons_self ..)
  have h3 : DMFrege.IsProof [] L₃ :=
    .orMerge (fs₁ := []) (fs₂ := [a]) (fs₃ := [a.neg]) h2 (List.mem_cons_self ..)
  have h4 : DMFrege.IsProof [] L₄ :=
    .andIntro (fs := [a.neg]) (gs := [a]) h3 fun g hg => by
      simp only [List.mem_singleton] at hg
      subst hg
      exact List.mem_cons_self ..
  exact h4.eval (fun _ h => by cases h) _ (List.mem_cons_self ..)

/-- Every clause of `PHP^{n+1}_n` has constant alternation depth `≤ 1` under both
`DMFormula.ofClause` and `Clause.toFormula`, and `Formula.toDM` preserves Boolean evaluation. -/
example (n : ℕ) (c : Clause (Fin (n + 1) × Fin n)) (σ : Fin (n + 1) × Fin n → Bool) :
    (DMFormula.ofClause c).depth ≤ 1 ∧
    Frege.Formula.altDepth (Clause.toFormula c) ≤ 1 ∧
    (Frege.Formula.toDM (Clause.toFormula c)).eval σ = (Clause.toFormula c).eval σ :=
  ⟨DMFormula.depth_ofClause_le c, Frege.Formula.altDepth_toFormula_clause_le c,
    Frege.Formula.eval_toDM σ _⟩

/-! ### Non-trivial stretched-exponential lower bound at `d = 0, n = 4096` -/

/-- At `d = 0` and `n = 4096 = 64 ^ 2`, the stretched-exponential lower bound gives `2 ≤ proofSize`
for both `DMFrege` and `Frege` depth-`0` refutations of `PHP^{4097}_{4096}`. -/
example :
    (∀ L : List (DMFormula (Fin 4097 × Fin 4096)),
      DMFrege.IsProof ((CNF.pigeonhole 4097 4096).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ 0) → 2 ≤ DMFrege.proofSize L) ∧
    (∀ L : List (Frege.Formula (Fin 4097 × Fin 4096)),
      Frege.IsProof ((CNF.pigeonhole 4097 4096).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Frege.Formula.altDepth φ ≤ 0) → 2 ≤ Frege.proofSize L) := by
  have hbase : 2 ≤ 2 ^ (Nat.floor ((4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) := by
    have h64 : (64 : ℝ) ≤ (4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ)) := by
      rw [show (1 / (2 * 4 ^ 0 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hfl : 64 ≤ Nat.floor ((4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) := Nat.le_floor h64
    have hdiv : 1 ≤ Nat.floor ((4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64 :=
      Nat.div_pos hfl (by omega)
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) hdiv)
  exact ⟨fun L hproof href hdep =>
      hbase.trans (DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdep),
    fun L hproof href hdep =>
      hbase.trans (Frege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdep)⟩

end CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthPHP
