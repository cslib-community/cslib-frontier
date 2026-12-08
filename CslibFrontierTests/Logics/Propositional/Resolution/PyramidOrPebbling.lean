/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/
module

-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.PyramidOrPebbling

/-!
# Tests for `Peb_{Π_h}[∨₂]` Resolution Separation

Concrete non-vacuous witnesses exercising:
1. `pyramidOrPebblingCNF h` and `pyramidOrPebblingCNFFin h` at heights `h = 0, 1, 2` (clause
   counts, width ≤ 4 and width-4 attainment, explicit general Resolution refutations, explicit
   tree-like `Derivation []`, explicit `DecisionTree.FindsFalsifiedClause`, and unsatisfiability).
2. Direct instantiations of the unconditional separation and superpolynomial theorems plus exact
   variable counts (`card_vars_pyramidOrPebblingCNF`).
3. Explicit bijection and round-trip checks for `pyramidOrVarEquiv h` at `h = 0, 1, 2`.
4. General non-pyramid DAG witnesses: 3-vertex fork DAG (`0 → 2 ← 1`) and 4-vertex diamond DAG
   (`0 → 1, 0 → 2, {1, 2} → 3`) with explicit `Derivation []`, `FindsFalsifiedClause`,
   general Resolution upper bounds, width-4 attainment, unsatisfiability, and `Fin` relabeling.
-/

public section

namespace CslibFrontierTests.Logics.Propositional.Resolution.PyramidOrPebbling

open Cslib Cslib.Logic.PL Cslib.Pebbling
open Cslib.Logic.PL.CNF.PyramidOrPebbling

/-- Explicit computable bijection `Fin n × Bool ≃ Fin (2 * n)` for test relabelings. -/
@[expose] def finBoolEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun
    | (v, b) => ⟨2 * v.val + (if b then 1 else 0), by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte]
        omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv
    | (v, b) => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply Prod.ext
        · apply Fin.ext
          dsimp only
          omega
        · have hmod : (2 * v.val) % 2 = 0 := by omega
          simp only [hmod, Nat.zero_ne_one, decide_false]
      · simp only [↓reduceIte]
        apply Prod.ext
        · apply Fin.ext
          dsimp only
          omega
        · have hmod : (2 * v.val + 1) % 2 = 1 := by omega
          simp only [hmod, decide_true]
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ### Height `h = 0` witnesses (`pyramidOrPebblingCNF 0` and `pyramidOrPebblingCNFFin 0`) -/

/-- Height-0 concrete witness: exact length `3`, width `≤ 2`, size-`5` width-`2` general
Resolution refutation, and unsatisfiability for both `pyramidOrPebblingCNF 0` and
`pyramidOrPebblingCNFFin 0`. -/
theorem height0_base_and_fin_witness :
    ¬ (pyramidOrPebblingCNF 0).Satisfiable ∧
    (pyramidOrPebblingCNF 0).length = 3 ∧
    (∀ c ∈ pyramidOrPebblingCNF 0, c.width ≤ 2) ∧
    (pyramidOrPebblingCNF 0).RefutableInSize 5 ∧
    (pyramidOrPebblingCNF 0).RefutableInWidth 2 ∧
    ¬ (pyramidOrPebblingCNFFin 0).Satisfiable ∧
    (pyramidOrPebblingCNFFin 0).length = 3 ∧
    (pyramidOrPebblingCNFFin 0).RefutableInSize 5 ∧
    (pyramidOrPebblingCNFFin 0).RefutableInWidth 2 := by
  let φF := pyramidOrPebblingCNFFin 0
  let c₀ : Clause (Fin 2) := [((0 : Fin 2), true), ((1 : Fin 2), true)]
  let c₁ : Clause (Fin 2) := [((0 : Fin 2), false)]
  let c₂ : Clause (Fin 2) := [((1 : Fin 2), false)]
  let c₃ : Clause (Fin 2) := [((1 : Fin 2), true)]
  have hproofF : CNF.IsProof φF [[], c₃, c₂, c₁, c₀] := by
    have h0 : CNF.IsProof φF [c₀] := CNF.IsProof.mem CNF.IsProof.nil (by decide)
    have h1 : CNF.IsProof φF [c₁, c₀] := CNF.IsProof.mem h0 (by decide)
    have h2 : CNF.IsProof φF [c₂, c₁, c₀] := CNF.IsProof.mem h1 (by decide)
    have hres1 : c₀.resolvent c₁ 0 = c₃ := by decide
    have h3 : CNF.IsProof φF [c₃, c₂, c₁, c₀] := by
      rw [← hres1]
      exact CNF.IsProof.resolvent 0 h2 (by decide) (by decide) (by decide) (by decide)
    have hres2 : c₃.resolvent c₂ 1 = [] := by decide
    rw [← hres2]
    exact CNF.IsProof.resolvent 1 h3 (by decide) (by decide) (by decide) (by decide)
  have hdeg0 : ∀ v ∈ PyramidVertex.vertices 0, (PyramidVertex.preds 0 v).length ≤ 0 := fun v _ => by
    have hlv : v.level = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) v.le)
    simp [PyramidVertex.length_preds, hlv]
  have hunsat : ¬ (pyramidOrPebblingCNF 0).Satisfiable :=
    not_satisfiable_pyramidOrPebblingCNF 0
  have hunsatF : ¬ φF.Satisfiable := fun hsat =>
    hunsat ((CNF.satisfiable_relabel (pyramidOrVarEquiv 0).injective _).mp hsat)
  have hlenF : φF.length = 3 := by decide
  have hsizeF : φF.RefutableInSize 5 := ⟨[[], c₃, c₂, c₁, c₀], hproofF, List.Mem.head _, by decide⟩
  have hrwidF : φF.RefutableInWidth 2 :=
    ⟨[[], c₃, c₂, c₁, c₀], hproofF, List.Mem.head _, by decide⟩
  exact ⟨hunsat, pyramidOrPebblingCNF_length 0,
    fun _ hc => width_le_of_mem_orPebblingCNF (d := 0) hdeg0 hc,
    CNF.RefutableInSize.of_relabel (pyramidOrVarEquiv 0).injective hsizeF,
    refutableInWidth_orPebblingCNF (PyramidVertex.vertices 0) (PyramidVertex.preds 0)
      (PyramidVertex.top 0) 0 (isTopoOrdered_pyramidVertices 0)
      (PyramidVertex.mem_vertices 0 _) hdeg0,
    hunsatF, hlenF, hsizeF, hrwidF⟩

/-- Height-0 explicit tree-like `Derivation []` (size `5`) and DPLL witness (`leafCount = 3`). -/
theorem height0_tree_and_dpll_witness :
    ∃ (d : (pyramidOrPebblingCNF 0).Derivation [])
      (t : DecisionTree (PyramidVertex 0 × Bool) (Clause (PyramidVertex 0 × Bool))),
      d.size = 5 ∧ t.FindsFalsifiedClause (pyramidOrPebblingCNF 0) ∧ t.leafCount = 3 := by
  let φF := pyramidOrPebblingCNFFin 0
  let c₀ : Clause (Fin 2) := [((0 : Fin 2), true), ((1 : Fin 2), true)]
  let c₁ : Clause (Fin 2) := [((0 : Fin 2), false)]
  let c₂ : Clause (Fin 2) := [((1 : Fin 2), false)]
  let d0 : φF.Derivation c₀ := CNF.Derivation.mem (by decide)
  let d1 : φF.Derivation c₁ := CNF.Derivation.mem (by decide)
  let d2 : φF.Derivation c₂ := CNF.Derivation.mem (by decide)
  let d3 : φF.Derivation (c₀.resolvent c₁ 0) :=
    CNF.Derivation.resolvent 0 d0 d1 (by decide) (by decide)
  have hnil : (c₀.resolvent c₁ 0).resolvent c₂ 1 = [] := by decide
  let dF : φF.Derivation [] := hnil ▸ CNF.Derivation.resolvent 1 d3 d2 (by decide) (by decide)
  have hsizeF : dF.size = 5 := rfl
  rcases CNF.Derivation.exists_size_eq_of_relabel (pyramidOrVarEquiv 0).injective dF with
    ⟨d, hdsize⟩
  have hsz : d.size = 5 := hdsize.trans hsizeF
  have hleaf : d.toDecisionTree.leafCount = 3 := by
    have h2 := d.two_mul_leafCount_toDecisionTree
    omega
  exact ⟨d, d.toDecisionTree, hsz, d.findsFalsifiedClause_toDecisionTree, hleaf⟩

/-! ### Height `h = 1` witnesses (`length = 8`, `width ≤ 4` & width-4 attainment,
`RefutableInSize 16`, explicit tree-like `Derivation []` size `17`, DPLL leafCount `9`) -/

/-- Explicit tree-like Resolution refutation of `pyramidOrPebblingCNFFin 1`. -/
def height1_fin_derivation : (pyramidOrPebblingCNFFin 1).Derivation [] :=
  let s0 : Clause (Fin 6) := [(2, true), (3, true)]
  let s1 : Clause (Fin 6) := [(4, true), (5, true)]
  let tff : Clause (Fin 6) := [(4, false), (2, false), (0, true), (1, true)]
  let tft : Clause (Fin 6) := [(5, false), (2, false), (0, true), (1, true)]
  let ttf : Clause (Fin 6) := [(4, false), (3, false), (0, true), (1, true)]
  let ttt : Clause (Fin 6) := [(5, false), (3, false), (0, true), (1, true)]
  let kf : Clause (Fin 6) := [(0, false)]
  let kt : Clause (Fin 6) := [(1, false)]
  let ds0 : (pyramidOrPebblingCNFFin 1).Derivation s0 := CNF.Derivation.mem (by decide)
  let ds1 : (pyramidOrPebblingCNFFin 1).Derivation s1 := CNF.Derivation.mem (by decide)
  let dtff : (pyramidOrPebblingCNFFin 1).Derivation tff := CNF.Derivation.mem (by decide)
  let dtft : (pyramidOrPebblingCNFFin 1).Derivation tft := CNF.Derivation.mem (by decide)
  let dttf : (pyramidOrPebblingCNFFin 1).Derivation ttf := CNF.Derivation.mem (by decide)
  let dttt : (pyramidOrPebblingCNFFin 1).Derivation ttt := CNF.Derivation.mem (by decide)
  let dkf : (pyramidOrPebblingCNFFin 1).Derivation kf := CNF.Derivation.mem (by decide)
  let dkt : (pyramidOrPebblingCNFFin 1).Derivation kt := CNF.Derivation.mem (by decide)
  let da1 := CNF.Derivation.resolvent (2 : Fin 6) ds0 dtff (by decide) (by decide)
  let db1 := CNF.Derivation.resolvent (3 : Fin 6) da1 dttf (by decide) (by decide)
  let da2 := CNF.Derivation.resolvent (2 : Fin 6) ds0 dtft (by decide) (by decide)
  let db2 := CNF.Derivation.resolvent (3 : Fin 6) da2 dttt (by decide) (by decide)
  let dc1 := CNF.Derivation.resolvent (4 : Fin 6) ds1 db1 (by decide) (by decide)
  let dtop := CNF.Derivation.resolvent (5 : Fin 6) dc1 db2 (by decide) (by decide)
  let df1 := CNF.Derivation.resolvent (0 : Fin 6) dtop dkf (by decide) (by decide)
  have hnil :
      ((((s1.resolvent ((s0.resolvent tff 2).resolvent ttf 3) 4).resolvent
          ((s0.resolvent tft 2).resolvent ttt 3) 5).resolvent kf 0).resolvent kt 1) = [] := by
    decide
  hnil ▸ CNF.Derivation.resolvent (1 : Fin 6) df1 dkt (by decide) (by decide)

/-- Height-1 tree-like, DPLL, width-4 attainment, and unsatisfiability witness. -/
theorem height1_tree_dpll_width4_and_unsat :
    (pyramidOrPebblingCNF 1).length = 8 ∧
    (pyramidOrPebblingCNFFin 1).length = 8 ∧
    (∀ c ∈ pyramidOrPebblingCNF 1, c.width ≤ 4) ∧
    (∀ c ∈ pyramidOrPebblingCNFFin 1, c.width ≤ 4) ∧
    (∃ c ∈ pyramidOrPebblingCNFFin 1, c.width = 4) ∧
    (∃ c ∈ pyramidOrPebblingCNF 1, c.width = 4) ∧
    height1_fin_derivation.size = 17 ∧
    height1_fin_derivation.toDecisionTree.FindsFalsifiedClause (pyramidOrPebblingCNFFin 1) ∧
    height1_fin_derivation.toDecisionTree.leafCount = 9 ∧
    (∃ d : (pyramidOrPebblingCNF 1).Derivation [], d.size = 17) ∧
    ¬ (pyramidOrPebblingCNF 1).Satisfiable ∧
    ¬ (pyramidOrPebblingCNFFin 1).Satisfiable := by
  have hdpllF := height1_fin_derivation.findsFalsifiedClause_toDecisionTree
  have hunsat := not_satisfiable_pyramidOrPebblingCNF 1
  have hunsatF : ¬ (pyramidOrPebblingCNFFin 1).Satisfiable := fun hsat =>
    hunsat ((CNF.satisfiable_relabel (pyramidOrVarEquiv 1).injective _).mp hsat)
  have hlenF : (pyramidOrPebblingCNFFin 1).length = 8 := by decide
  have hwidF : ∀ c ∈ pyramidOrPebblingCNFFin 1, c.width ≤ 4 := by decide
  have hw4F : ∃ c ∈ pyramidOrPebblingCNFFin 1, c.width = 4 :=
    ⟨[(4, false), (2, false), (0, true), (1, true)], by decide, by decide⟩
  have hw4Base : ∃ c ∈ pyramidOrPebblingCNF 1, c.width = 4 := by
    rcases hw4F with ⟨cF, hcF, hw⟩
    rcases List.mem_map.mp hcF with ⟨c, hc, rfl⟩
    have hle : c.width ≤ 4 := width_le_four_pyramidOrPebblingCNF 1 hc
    have himg : (c.relabel (pyramidOrVarEquiv 1)).toFinset =
        c.toFinset.image (Prod.map (pyramidOrVarEquiv 1) id) := by
      ext x
      simp only [Clause.relabel, List.mem_toFinset, List.mem_map, Finset.mem_image]
    have hge : 4 ≤ c.width := by
      rw [← hw, Clause.width, Clause.width, himg]
      exact Finset.card_image_le
    exact ⟨c, hc, le_antisymm hle hge⟩
  have hsizeF : height1_fin_derivation.size = 17 := by decide
  rcases CNF.Derivation.exists_size_eq_of_relabel (pyramidOrVarEquiv 1).injective
      height1_fin_derivation with ⟨dBase, hdBase⟩
  exact ⟨pyramidOrPebblingCNF_length 1, hlenF,
    fun _ hc => width_le_four_pyramidOrPebblingCNF 1 hc, hwidF, hw4F, hw4Base, hsizeF, hdpllF,
    by decide, ⟨dBase, hdBase.trans hsizeF⟩, hunsat, hunsatF⟩

/-- Height-1 explicit 16-line, width-4 general Resolution refutation witness. -/
theorem height1_general_resolution_refutation :
    (pyramidOrPebblingCNF 1).RefutableInSize 16 ∧
    (pyramidOrPebblingCNF 1).RefutableInWidth 4 ∧
    (pyramidOrPebblingCNFFin 1).RefutableInSize 16 ∧
    (pyramidOrPebblingCNFFin 1).RefutableInWidth 4 := by
  let φF := pyramidOrPebblingCNFFin 1
  let s0 : Clause (Fin 6) := [(2, true), (3, true)]
  let s1 : Clause (Fin 6) := [(4, true), (5, true)]
  let tff : Clause (Fin 6) := [(4, false), (2, false), (0, true), (1, true)]
  let tft : Clause (Fin 6) := [(5, false), (2, false), (0, true), (1, true)]
  let ttf : Clause (Fin 6) := [(4, false), (3, false), (0, true), (1, true)]
  let ttt : Clause (Fin 6) := [(5, false), (3, false), (0, true), (1, true)]
  let kf : Clause (Fin 6) := [(0, false)]
  let kt : Clause (Fin 6) := [(1, false)]
  let a1 := s0.resolvent tff 2
  let b1 := a1.resolvent ttf 3
  let a2 := s0.resolvent tft 2
  let b2 := a2.resolvent ttt 3
  let c1 := s1.resolvent b1 4
  let topC := c1.resolvent b2 5
  let f1 := topC.resolvent kf 0
  have hnil : f1.resolvent kt 1 = [] := by decide
  have p0 : CNF.IsProof φF [s0] := CNF.IsProof.mem CNF.IsProof.nil (by decide)
  have p1 : CNF.IsProof φF [s1, s0] := CNF.IsProof.mem p0 (by decide)
  have p2 : CNF.IsProof φF [tff, s1, s0] := CNF.IsProof.mem p1 (by decide)
  have p3 : CNF.IsProof φF [tft, tff, s1, s0] := CNF.IsProof.mem p2 (by decide)
  have p4 : CNF.IsProof φF [ttf, tft, tff, s1, s0] := CNF.IsProof.mem p3 (by decide)
  have p5 : CNF.IsProof φF [ttt, ttf, tft, tff, s1, s0] := CNF.IsProof.mem p4 (by decide)
  have p6 : CNF.IsProof φF [kf, ttt, ttf, tft, tff, s1, s0] := CNF.IsProof.mem p5 (by decide)
  have p7 : CNF.IsProof φF [kt, kf, ttt, ttf, tft, tff, s1, s0] := CNF.IsProof.mem p6 (by decide)
  have p8 : CNF.IsProof φF (a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 2 p7 (by decide) (by decide) (by decide) (by decide)
  have p9 : CNF.IsProof φF (b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 3 p8 (by decide) (by decide) (by decide) (by decide)
  have p10 : CNF.IsProof φF (a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 2 p9 (by decide) (by decide) (by decide) (by decide)
  have p11 : CNF.IsProof φF (b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 3 p10 (by decide) (by decide) (by decide) (by decide)
  have p12 :
      CNF.IsProof φF (c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 4 p11 (by decide) (by decide) (by decide) (by decide)
  have p13 :
      CNF.IsProof φF (topC :: c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 5 p12 (by decide) (by decide) (by decide) (by decide)
  have p14 :
      CNF.IsProof φF
        (f1 :: topC :: c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    CNF.IsProof.resolvent 0 p13 (by decide) (by decide) (by decide) (by decide)
  have p15 :
      CNF.IsProof φF
        ([] :: f1 :: topC :: c1 :: b2 :: a2 :: b1 :: a1 :: [kt, kf, ttt, ttf, tft, tff, s1, s0]) :=
    by
      rw [← hnil]
      exact CNF.IsProof.resolvent 1 p14 (by decide) (by decide) (by decide) (by decide)
  have hsizeF : φF.RefutableInSize 16 := ⟨_, p15, List.Mem.head _, by decide⟩
  have hrwidF : φF.RefutableInWidth 4 := ⟨_, p15, List.Mem.head _, by decide⟩
  exact ⟨CNF.RefutableInSize.of_relabel (pyramidOrVarEquiv 1).injective hsizeF,
    refutableInWidth_pyramidOrPebblingCNF 1, hsizeF, hrwidF⟩

/-! ### Height `h = 2` checks, width-4 attainment, and `pyramidOrVarEquiv` round-trips -/

/-- Height-2 concrete length, width-4 attainment, variable counts, and `pyramidOrVarEquiv`
round-trip witnesses. -/
theorem height2_checks_and_equiv_roundtrip :
    (pyramidOrPebblingCNF 2).length = 17 ∧
    (pyramidOrPebblingCNFFin 2).length = 17 ∧
    (∀ c ∈ pyramidOrPebblingCNF 2, c.width ≤ 4) ∧
    (∀ c ∈ pyramidOrPebblingCNFFin 2, c.width ≤ 4) ∧
    (∃ c ∈ pyramidOrPebblingCNFFin 2, c.width = 4) ∧
    (pyramidOrPebblingCNF 0).vars.toFinset.card = 2 ∧
    (pyramidOrPebblingCNF 1).vars.toFinset.card = 6 ∧
    (pyramidOrPebblingCNF 2).vars.toFinset.card = 12 ∧
    (∀ i : Fin 2, pyramidOrVarEquiv 0 ((pyramidOrVarEquiv 0).symm i) = i) ∧
    (∀ i : Fin 6, pyramidOrVarEquiv 1 ((pyramidOrVarEquiv 1).symm i) = i) ∧
    (∀ i : Fin 12, pyramidOrVarEquiv 2 ((pyramidOrVarEquiv 2).symm i) = i) ∧
    pyramidOrVarEquiv 2 (PyramidVertex.top 2, false) = ⟨0, by omega⟩ ∧
    pyramidOrVarEquiv 2 (PyramidVertex.top 2, true) = ⟨1, by omega⟩ := by
  have hlenF : (pyramidOrPebblingCNFFin 2).length = 17 := by decide
  have hwidF : ∀ c ∈ pyramidOrPebblingCNFFin 2, c.width ≤ 4 := by decide
  have hw4F : ∃ c ∈ pyramidOrPebblingCNFFin 2, c.width = 4 :=
    ⟨[(4, false), (2, false), (0, true), (1, true)], by decide, by decide⟩
  exact ⟨pyramidOrPebblingCNF_length 2, hlenF,
    fun _ hc => width_le_four_pyramidOrPebblingCNF 2 hc, hwidF, hw4F,
    card_vars_pyramidOrPebblingCNF 0,
    card_vars_pyramidOrPebblingCNF 1,
    card_vars_pyramidOrPebblingCNF 2,
    (pyramidOrVarEquiv 0).apply_symm_apply,
    (pyramidOrVarEquiv 1).apply_symm_apply,
    (pyramidOrVarEquiv 2).apply_symm_apply, rfl, rfl⟩

/-! ### Direct instantiations of the unconditional separation theorems -/

/-- Direct concrete instantiations of `pyramid_or_pebbling_tree_vs_general_resolution_separation`,
`pyramidOrPebblingCNFFin_separation` (at both `h = 0` and `h = 2`), and
`pyramidOrPebblingCNFFin_superpolynomial_separation`. -/
theorem unconditional_separation_instantiations :
    ((∀ d : (pyramidOrPebblingCNF 0).Derivation [], 4 ≤ d.size + 1) ∧
      (∀ t : DecisionTree (PyramidVertex 0 × Bool) (Clause (PyramidVertex 0 × Bool)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNF 0) → 2 ≤ t.leafCount) ∧
      (∀ d : (pyramidOrPebblingCNFFin 0).Derivation [], 4 ≤ d.size + 1) ∧
      (∀ t : DecisionTree (Fin 2) (Clause (Fin 2)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNFFin 0) → 2 ≤ t.leafCount)) ∧
    ((pyramidOrPebblingCNF 2).RefutableInSize 37 ∧
      (pyramidOrPebblingCNF 2).RefutableInWidth 4 ∧
      (∀ d : (pyramidOrPebblingCNF 2).Derivation [], 16 ≤ d.size + 1) ∧
      (∀ t : DecisionTree (PyramidVertex 2 × Bool) (Clause (PyramidVertex 2 × Bool)),
        t.FindsFalsifiedClause (pyramidOrPebblingCNF 2) → 8 ≤ t.leafCount)) ∧
    ((pyramidOrPebblingCNFFin 2).RefutableInSize 37 ∧
      (pyramidOrPebblingCNFFin 2).RefutableInWidth 4 ∧
      (∀ d : (pyramidOrPebblingCNFFin 2).Derivation [], 16 ≤ d.size + 1)) ∧
    (∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      let N := (h + 1) * (h + 2)
      let φ := pyramidOrPebblingCNFFin h
      ¬ φ.Satisfiable ∧
      φ.length ≤ 2 * N ∧
      (∀ c ∈ φ, c.width ≤ 4) ∧
      φ.RefutableInSize (5 * N) ∧
      φ.RefutableInWidth 4 ∧
      (∀ d : φ.Derivation [], 1 * N ^ 2 < d.size) ∧
      (∀ t : DecisionTree (Fin N) (Clause (Fin N)),
        t.FindsFalsifiedClause φ → 1 * N ^ 2 < t.leafCount)) := by
  rcases pyramid_or_pebbling_tree_vs_general_resolution_separation 0 with
    ⟨_, _, _, _, _, htree0, hdpll0⟩
  rcases pyramidOrPebblingCNFFin_separation 0 with ⟨_, _, _, _, _, htreeF0, hdpllF0⟩
  rcases pyramid_or_pebbling_tree_vs_general_resolution_separation 2 with
    ⟨_, _, _, hsize2, hwid2, htree2, hdpll2⟩
  rcases pyramidOrPebblingCNFFin_separation 2 with ⟨_, _, _, hsizeF2, hwidF2, htreeF2, _⟩
  exact ⟨⟨htree0, hdpll0, htreeF0, hdpllF0⟩, ⟨hsize2, hwid2, htree2, hdpll2⟩,
    ⟨hsizeF2, hwidF2, htreeF2⟩, pyramidOrPebblingCNFFin_superpolynomial_separation 2 1⟩

/-! ### General non-pyramid 3-vertex fork DAG witness (`0 → 2 ← 1`) and `Fin 6` relabeling -/

/-- Predecessor map of the 3-vertex fork DAG (`0 → 2 ← 1`). -/
@[expose] def forkPreds : Fin 3 → List (Fin 3) :=
  fun v => if v = 2 then [0, 1] else []

/-- `∨₂`-pebbling CNF on the 3-vertex fork DAG. -/
@[expose] def forkCNF : CNF (Fin 3 × Bool) :=
  orPebblingCNF [0, 1, 2] forkPreds 2

private theorem fork_topo : IsTopoOrdered [0, 1, 2] forkPreds := by
  intro l₁ v l₂ hsplit u hu
  cases l₁ with
  | nil =>
    cases hsplit
    simp only [forkPreds, Fin.reduceEq, ↓reduceIte, List.not_mem_nil] at hu
  | cons a l₁' =>
    cases l₁' with
    | nil =>
      cases hsplit
      simp only [forkPreds, Fin.reduceEq, ↓reduceIte, List.not_mem_nil] at hu
    | cons b l₁'' =>
      cases l₁'' with
      | nil =>
        cases hsplit
        simp only [forkPreds, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> decide
      | cons c l₁''' =>
        have hlen := congrArg List.length hsplit
        simp only [List.length_cons, List.length_nil, List.length_append] at hlen
        omega

/-- Non-pyramid 3-vertex fork DAG witness (`0 → 2 ← 1`) exercising general `orPebblingCNF`
upper bounds, width-4 attainment, unsatisfiability, and `Fin 6` relabeling. -/
theorem fork_dag_and_relabel_witness :
    forkCNF.length = 8 ∧
    (∀ c ∈ forkCNF, c.width ≤ 4) ∧
    (∃ c ∈ forkCNF, c.width = 4) ∧
    ¬ forkCNF.Satisfiable ∧
    forkCNF.RefutableInSize 34 ∧
    forkCNF.RefutableInWidth 4 ∧
    (forkCNF.relabel (finBoolEquiv 3)).length = 8 ∧
    (∀ c ∈ forkCNF.relabel (finBoolEquiv 3), c.width ≤ 4) ∧
    ¬ (forkCNF.relabel (finBoolEquiv 3)).Satisfiable := by
  have hlen : forkCNF.length = 8 := by decide
  have hwid : ∀ c ∈ forkCNF, c.width ≤ 4 := by decide
  have hw4 : ∃ c ∈ forkCNF, c.width = 4 :=
    ⟨[((1, false), false), ((0, false), false), ((2, false), true), ((2, true), true)],
      by decide, by decide⟩
  have hunsat : ¬ forkCNF.Satisfiable :=
    not_satisfiable_orPebblingCNF_of_topo fork_topo (by decide)
  have hdeg : ∀ v ∈ ([0, 1, 2] : List (Fin 3)), (forkPreds v).length ≤ 2 := by decide
  have hsize : forkCNF.RefutableInSize 34 :=
    refutableInSize_orPebblingCNF [0, 1, 2] forkPreds 2 2 fork_topo (by decide) hdeg
  have hrwid : forkCNF.RefutableInWidth 4 :=
    refutableInWidth_orPebblingCNF [0, 1, 2] forkPreds 2 2 fork_topo (by decide) hdeg
  refine ⟨hlen, hwid, hw4, hunsat, hsize, hrwid, by decide, by decide, ?_⟩
  intro hsat
  exact hunsat ((CNF.satisfiable_relabel (finBoolEquiv 3).injective forkCNF).mp hsat)

/-! ### Genuinely non-pyramid 4-vertex diamond DAG witness (`0 → 1, 0 → 2, {1, 2} → 3`) -/

/-- Predecessor map of the 4-vertex diamond DAG (`0 → 1, 0 → 2, {1, 2} → 3`). -/
@[expose] def diamondPreds : Fin 4 → List (Fin 4)
  | 0 => []
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]

/-- `∨₂`-pebbling CNF on the 4-vertex diamond DAG. -/
@[expose] def diamondCNF : CNF (Fin 4 × Bool) :=
  orPebblingCNF [0, 1, 2, 3] diamondPreds 3

/-- Explicit tree-like Resolution refutation of `diamondCNF`. -/
def diamond_derivation : diamondCNF.Derivation [] :=
  let s0 : Clause (Fin 4 × Bool) := [((0, false), true), ((0, true), true)]
  let v1f : Clause (Fin 4 × Bool) := [((0, false), false), ((1, false), true), ((1, true), true)]
  let v1t : Clause (Fin 4 × Bool) := [((0, true), false), ((1, false), true), ((1, true), true)]
  let v2f : Clause (Fin 4 × Bool) := [((0, false), false), ((2, false), true), ((2, true), true)]
  let v2t : Clause (Fin 4 × Bool) := [((0, true), false), ((2, false), true), ((2, true), true)]
  let tff : Clause (Fin 4 × Bool) :=
    [((2, false), false), ((1, false), false), ((3, false), true), ((3, true), true)]
  let tft : Clause (Fin 4 × Bool) :=
    [((2, true), false), ((1, false), false), ((3, false), true), ((3, true), true)]
  let ttf : Clause (Fin 4 × Bool) :=
    [((2, false), false), ((1, true), false), ((3, false), true), ((3, true), true)]
  let ttt : Clause (Fin 4 × Bool) :=
    [((2, true), false), ((1, true), false), ((3, false), true), ((3, true), true)]
  let kf : Clause (Fin 4 × Bool) := [((3, false), false)]
  let kt : Clause (Fin 4 × Bool) := [((3, true), false)]
  let ds0 : diamondCNF.Derivation s0 := CNF.Derivation.mem (by decide)
  let dv1f : diamondCNF.Derivation v1f := CNF.Derivation.mem (by decide)
  let dv1t : diamondCNF.Derivation v1t := CNF.Derivation.mem (by decide)
  let dv2f : diamondCNF.Derivation v2f := CNF.Derivation.mem (by decide)
  let dv2t : diamondCNF.Derivation v2t := CNF.Derivation.mem (by decide)
  let dtff : diamondCNF.Derivation tff := CNF.Derivation.mem (by decide)
  let dtft : diamondCNF.Derivation tft := CNF.Derivation.mem (by decide)
  let dttf : diamondCNF.Derivation ttf := CNF.Derivation.mem (by decide)
  let dttt : diamondCNF.Derivation ttt := CNF.Derivation.mem (by decide)
  let dkf : diamondCNF.Derivation kf := CNF.Derivation.mem (by decide)
  let dkt : diamondCNF.Derivation kt := CNF.Derivation.mem (by decide)
  let dm1 := CNF.Derivation.resolvent (0, false) ds0 dv1f (by decide) (by decide)
  let dp1 := CNF.Derivation.resolvent (0, true) dm1 dv1t (by decide) (by decide)
  let dm2 := CNF.Derivation.resolvent (0, false) ds0 dv2f (by decide) (by decide)
  let dp2 := CNF.Derivation.resolvent (0, true) dm2 dv2t (by decide) (by decide)
  let da1 := CNF.Derivation.resolvent (1, false) dp1 dtff (by decide) (by decide)
  let db1 := CNF.Derivation.resolvent (1, true) da1 dttf (by decide) (by decide)
  let da2 := CNF.Derivation.resolvent (1, false) dp1 dtft (by decide) (by decide)
  let db2 := CNF.Derivation.resolvent (1, true) da2 dttt (by decide) (by decide)
  let dc1 := CNF.Derivation.resolvent (2, false) dp2 db1 (by decide) (by decide)
  let dtop := CNF.Derivation.resolvent (2, true) dc1 db2 (by decide) (by decide)
  let df1 := CNF.Derivation.resolvent (3, false) dtop dkf (by decide) (by decide)
  have hnil :
      ((((((s0.resolvent v2f (0, false)).resolvent v2t (0, true)).resolvent
            ((((s0.resolvent v1f (0, false)).resolvent v1t (0, true)).resolvent
              tff (1, false)).resolvent ttf (1, true)) (2, false)).resolvent
          ((((s0.resolvent v1f (0, false)).resolvent v1t (0, true)).resolvent
            tft (1, false)).resolvent ttt (1, true)) (2, true)).resolvent
        kf (3, false)).resolvent kt (3, true)) = [] := by decide
  hnil ▸ CNF.Derivation.resolvent (3, true) df1 dkt (by decide) (by decide)

/-- Non-pyramid 4-vertex diamond DAG witness (`0 → 1, 0 → 2, {1, 2} → 3`) with explicit
tree-like derivation, `FindsFalsifiedClause`, width-4 attainment, and `Fin 8` relabeling. -/
theorem diamond_dag_full_witness :
    diamondCNF.length = 11 ∧
    (∀ c ∈ diamondCNF, c.width ≤ 4) ∧
    (∃ c ∈ diamondCNF, c.width = 4) ∧
    ¬ diamondCNF.Satisfiable ∧
    diamond_derivation.toDecisionTree.FindsFalsifiedClause diamondCNF ∧
    (diamondCNF.relabel (finBoolEquiv 4)).length = 11 ∧
    (∀ c ∈ diamondCNF.relabel (finBoolEquiv 4), c.width ≤ 4) ∧
    ¬ (diamondCNF.relabel (finBoolEquiv 4)).Satisfiable := by
  have hdpll := diamond_derivation.findsFalsifiedClause_toDecisionTree
  have hunsat : ¬ diamondCNF.Satisfiable := by
    rintro ⟨σ, hσ⟩
    have hspec := hdpll σ
    have htrue := List.all_eq_true.mp hσ _ hspec.1
    exact Bool.noConfusion (htrue.symm.trans hspec.2)
  have hlen : diamondCNF.length = 11 := by decide
  have hwid : ∀ c ∈ diamondCNF, c.width ≤ 4 := by decide
  have hw4 : ∃ c ∈ diamondCNF, c.width = 4 :=
    ⟨[((2, false), false), ((1, false), false), ((3, false), true), ((3, true), true)],
      by decide, by decide⟩
  refine ⟨hlen, hwid, hw4, hunsat, hdpll, by decide, by decide, ?_⟩
  intro hsat
  exact hunsat ((CNF.satisfiable_relabel (finBoolEquiv 4).injective diamondCNF).mp hsat)

end CslibFrontierTests.Logics.Propositional.Resolution.PyramidOrPebbling

end
