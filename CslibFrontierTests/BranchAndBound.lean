/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.BranchAndBound.Basic
import Mathlib.Tactic.Linarith

/-!
# Branch-and-Bound Certificate Tree Smoke Tests

Module-encapsulated ordinary-import regression tests covering both bounded finite instances and
unbounded/infeasible `⊤` boundaries:
* on `{x : Fin 1 → ℝ | x 0 = 1 / 2}`, constructs an explicit 3-node split-disjunction tree
  certifying integer-infeasibility and separating `fun _ => 1 / 2` (upper bound `≤ 3`), and
  instantiates `helly_infeas_leaf_lower_bound` on `C_P = D = {{x | x 0 ≤ 1 / 2}, {x | 1 / 2 ≤ x 0}}`
  to establish exact finite `ℕ∞` values `BBhardness halfSingleton = 3`,
  `BBminSize halfSingleton c = 3`, `BBdepth (fun _ => 1 / 2) halfSingleton = 3`, and
  `BBrank halfSingleton = 3`;
* on `∅ : Set (Fin 1 → ℝ)`, checks `BBrank ∅ = 0` and `BBhardness ∅ = 1`;
* on `Set.univ : Set (Fin 1 → ℝ)`, proves `BBminSize Set.univ 0 = 1`,
  `BBminSize Set.univ ![1] = ⊤`, `BBhardness Set.univ = ⊤`, and `BBdepth 0 Set.univ = ⊤`,
  confirming that infeasible objectives and unbounded sets return `⊤` rather than collapsing to
  `0` or `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BranchAndBound

open Cslib.Algorithms.BranchAndBound

private noncomputable def halfPoint : Fin 1 → ℝ := fun _ => (1 / 2 : ℝ)
private def halfSingleton : Set (Fin 1 → ℝ) := {x | x 0 = (1 / 2 : ℝ)}
private def halfLe : Set (Fin 1 → ℝ) := {x | x 0 ≤ (1 / 2 : ℝ)}
private def halfGe : Set (Fin 1 → ℝ) := {x | (1 / 2 : ℝ) ≤ x 0}
private def splitZero : BBTree 1 := .branch ![1] 0 .leaf .leaf

private theorem splitZero_certifiesInfeas : splitZero.CertifiesInfeas halfSingleton := by
  ext x
  simp only [BBTree.mem_eval_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hx C hC hxC
  simp only [splitZero, BBTree.leafConstraintSets, List.mem_append, List.mem_map,
    List.mem_singleton, exists_eq_left] at hC
  rcases hC with rfl | rfl
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_one,
      Int.cast_zero] at hxC
    have hx0 : x 0 = (1 / 2 : ℝ) := hx
    have h1 : BBTree.castIntVec ![1] 0 = 1 := by simp [BBTree.castIntVec]
    rw [h1, one_mul, hx0] at hxC
    linarith
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_one,
      Int.cast_zero, zero_add] at hxC
    have hx0 : x 0 = (1 / 2 : ℝ) := hx
    have h1 : BBTree.castIntVec ![1] 0 = 1 := by simp [BBTree.castIntVec]
    rw [h1, one_mul, hx0] at hxC
    linarith

private theorem halfSingleton_infeas : {x ∈ halfSingleton | IsIntegerPoint x} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hZ
  obtain ⟨k, hk⟩ := hZ 0
  have hx0 : x 0 = (1 / 2 : ℝ) := hx
  have h2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have h2Z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
  omega

private theorem halfSingleton_eq_singleton : halfSingleton = {halfPoint} := by
  ext x
  constructor
  · intro hx
    exact funext fun i => by rw [Fin.eq_zero i]; exact hx
  · intro hx
    rw [Set.mem_singleton_iff.1 hx]
    rfl

private theorem halfSingleton_size_ge_three {t : BBTree 1}
    (ht : t.CertifiesInfeas halfSingleton) : 3 ≤ t.size := by
  classical
  let C_P : Finset (Set (Fin 1 → ℝ)) := {halfLe, halfGe}
  have hsInter : ⋂₀ (C_P : Set (Set (Fin 1 → ℝ))) = halfSingleton := by
    ext x
    simp only [C_P, Finset.coe_insert, Finset.coe_singleton, Set.sInter_insert,
      Set.sInter_singleton, Set.mem_inter_iff]
    constructor
    · rintro ⟨hle, hge⟩
      exact le_antisymm hle hge
    · intro hx
      exact ⟨le_of_eq hx, le_of_eq hx.symm⟩
  have hne_sets : halfLe ≠ halfGe := by
    intro hEq
    have h0 : (0 : Fin 1 → ℝ) ∈ halfLe := by change (0 : ℝ) ≤ 1 / 2; linarith
    rw [hEq] at h0
    have h0' : (1 / 2 : ℝ) ≤ 0 := h0
    linarith
  have hconv : ∀ c ∈ C_P, Convex ℝ c := by
    intro c hc
    simp only [C_P, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · intro x hx y hy a b ha hb hab
      change a * x 0 + b * y 0 ≤ 1 / 2
      have hx' : x 0 ≤ 1 / 2 := hx
      have hy' : y 0 ≤ 1 / 2 := hy
      nlinarith
    · intro x hx y hy a b ha hb hab
      change 1 / 2 ≤ a * x 0 + b * y 0
      have hx' : 1 / 2 ≤ x 0 := hx
      have hy' : 1 / 2 ≤ y 0 := hy
      nlinarith
  have hPne : (⋂₀ (C_P : Set (Set (Fin 1 → ℝ)))).Nonempty := by
    rw [hsInter]
    exact ⟨halfPoint, rfl⟩
  have hPinf : {x ∈ ⋂₀ (C_P : Set (Set (Fin 1 → ℝ))) | IsIntegerPoint x} = ∅ := by
    rw [hsInter]
    exact halfSingleton_infeas
  have hcrit : ∀ C ⊆ C_P, ¬ (C_P ⊆ C) →
      ∃ z : Fin 1 → ℝ, IsIntegerPoint z ∧ ∀ c ∈ C, z ∈ c := by
    intro C hsub hnsub
    by_cases hle : halfLe ∈ C
    · have hge : halfGe ∉ C := by
        intro hge
        apply hnsub
        intro c hc
        simp only [C_P, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      refine ⟨fun _ => (0 : ℝ), fun _ => ⟨0, by simp⟩, fun c hc => ?_⟩
      have hc' := hsub hc
      simp only [C_P, Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · change (0 : ℝ) ≤ 1 / 2; linarith
      · exact (hge hc).elim
    · refine ⟨fun _ => (1 : ℝ), fun _ => ⟨1, by simp⟩, fun c hc => ?_⟩
      have hc' := hsub hc
      simp only [C_P, Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact (hle hc).elim
      · change (1 / 2 : ℝ) ≤ 1; linarith
  have hres := helly_infeas_leaf_lower_bound C_P C_P hconv (Finset.Subset.refl C_P) hPne hPinf
    hcrit (by rw [hsInter]; exact ht)
  have hcard : C_P.card = 2 := Finset.card_pair hne_sets
  have hleaves : 2 ≤ t.numLeaves := by
    have := hres.2.1
    rw [hcard, one_mul] at this
    exact this
  have hts : t.size = 2 * t.numLeaves - 1 := t.size_eq_two_mul_numLeaves_sub_one
  omega

example : splitZero.size = 3 := by simp [splitZero, BBTree.size]

example : BBhardness halfSingleton = 3 := by
  apply le_antisymm
  · exact BBhardness_le_of_infeas halfSingleton_infeas splitZero_certifiesInfeas
  · exact le_BBhardness_of_infeas halfSingleton_infeas
      (fun _ ht => Nat.cast_le.2 (halfSingleton_size_ge_three ht))

example (c : Fin 1 → ℝ) : BBminSize halfSingleton c = 3 := by
  apply le_antisymm
  · exact BBminSize_le_of_solves
      ((BBTree.solves_iff_certifiesInfeas_of_infeas splitZero halfSingleton_infeas c).2
        splitZero_certifiesInfeas)
  · exact le_BBminSize_of_forall_solves fun t ht =>
      Nat.cast_le.2 (halfSingleton_size_ge_three
        ((BBTree.solves_iff_certifiesInfeas_of_infeas t halfSingleton_infeas c).1 ht))

private theorem halfPoint_BBdepth_eq_three : BBdepth halfPoint halfSingleton = 3 := by
  have hsepZero : splitZero.Separates halfSingleton halfPoint := by
    rw [BBTree.Separates, show splitZero.eval halfSingleton = ∅ from splitZero_certifiesInfeas,
      convexHull_empty]
    exact Set.notMem_empty _
  apply le_antisymm
  · exact BBdepth_le_of_separates hsepZero
  · refine le_BBdepth_of_forall_separates fun t ht => Nat.cast_le.2 (halfSingleton_size_ge_three ?_)
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxEq : x = halfPoint := funext fun i => by
      rw [Fin.eq_zero i]
      exact t.eval_subset halfSingleton hx
    exact ht (subset_convexHull ℝ _ (hxEq ▸ hx))

example : BBdepth halfPoint halfSingleton = 3 := halfPoint_BBdepth_eq_three

example : BBrank halfSingleton = 3 := by
  have hPI : integerHull halfSingleton = ∅ := by simp [integerHull, halfSingleton_infeas]
  have hdiff : halfSingleton \ integerHull halfSingleton = {halfPoint} := by
    rw [hPI, Set.sdiff_empty, halfSingleton_eq_singleton]
  rw [BBrank, hdiff, iSup_singleton, halfPoint_BBdepth_eq_three]

example : BBrank (∅ : Set (Fin 1 → ℝ)) = 0 := by
  simp [BBrank]

example : BBhardness (∅ : Set (Fin 1 → ℝ)) = 1 := by
  have hinf : {x ∈ (∅ : Set (Fin 1 → ℝ)) | IsIntegerPoint x} = ∅ := by simp
  have hleaf : (BBTree.leaf : BBTree 1).CertifiesInfeas ∅ := by
    simp [BBTree.CertifiesInfeas, BBTree.eval]
  apply le_antisymm
  · exact BBhardness_le_of_infeas hinf hleaf
  · exact le_BBhardness_of_infeas hinf fun t _ => Nat.cast_le.2 t.size_pos

private theorem univ_no_solves_one (t : BBTree 1) :
    ¬ t.Solves (Set.univ : Set (Fin 1 → ℝ)) ![1] := by
  intro ht
  have hleaf_bdd : ∀ C ∈ t.leafConstraintSets, ∃ B : ℝ, ∀ x ∈ C, x 0 ≤ B := by
    intro C hC
    rcases ht C hC with hEmp | ⟨z, _, hzmax⟩
    · refine ⟨0, fun x hx => ?_⟩
      have hmem : x ∈ (Set.univ : Set (Fin 1 → ℝ)) ∩ C := ⟨Set.mem_univ x, hx⟩
      rw [hEmp] at hmem
      exact hmem.elim
    · refine ⟨z 0, fun x hx => ?_⟩
      have hdot := hzmax x ⟨Set.mem_univ x, hx⟩
      simpa [dotProduct] using hdot
  have hlist_bdd : ∀ L : List (Set (Fin 1 → ℝ)),
      (∀ C ∈ L, ∃ B : ℝ, ∀ x ∈ C, x 0 ≤ B) →
      ∃ B : ℝ, ∀ C ∈ L, ∀ x ∈ C, x 0 ≤ B := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons C rest ih =>
      intro hL
      obtain ⟨B₁, hB₁⟩ := hL C List.mem_cons_self
      obtain ⟨B₂, hB₂⟩ := ih fun C' hC' => hL C' (List.mem_cons_of_mem _ hC')
      refine ⟨max B₁ B₂, fun C' hC' x hx => ?_⟩
      rcases List.mem_cons.1 hC' with rfl | hrest
      · exact (hB₁ x hx).trans (le_max_left B₁ B₂)
      · exact (hB₂ C' hrest x hx).trans (le_max_right B₁ B₂)
  obtain ⟨B, hB⟩ := hlist_bdd t.leafConstraintSets hleaf_bdd
  let y : Fin 1 → ℝ := fun _ => ((Int.floor B + 1 : ℤ) : ℝ)
  have hyZ : IsIntegerPoint y := fun _ => ⟨Int.floor B + 1, rfl⟩
  obtain ⟨C, hC, hyC⟩ := t.exists_leafConstraintSet_mem_of_isInteger hyZ
  have hle : y 0 ≤ B := hB C hC y hyC
  have hlt : B < y 0 := by simp [y]
  linarith

private theorem univ_BBminSize_one_eq_top :
    BBminSize (Set.univ : Set (Fin 1 → ℝ)) ![1] = ⊤ :=
  top_le_iff.1 (le_BBminSize_of_forall_solves fun t ht => (univ_no_solves_one t ht).elim)

example : BBminSize (Set.univ : Set (Fin 1 → ℝ)) ![1] = ⊤ := univ_BBminSize_one_eq_top

example : BBhardness (Set.univ : Set (Fin 1 → ℝ)) = ⊤ :=
  top_le_iff.1 (univ_BBminSize_one_eq_top ▸ BBminSize_le_BBhardness Set.univ ![1])

example : BBminSize (Set.univ : Set (Fin 1 → ℝ)) 0 = 1 := by
  apply le_antisymm
  · refine BBminSize_le_of_solves (t := .leaf) fun C _ => Or.inr ⟨0, ?_, fun x _ => by simp⟩
    exact subset_convexHull ℝ _ ⟨Set.mem_univ _, fun _ => ⟨0, by simp⟩⟩
  · exact le_BBminSize_of_forall_solves fun t _ => Nat.cast_le.2 t.size_pos

example : BBdepth (0 : Fin 1 → ℝ) Set.univ = ⊤ := by
  refine top_le_iff.1 (le_BBdepth_of_forall_separates fun t ht => ?_)
  have h0Z : IsIntegerPoint (0 : Fin 1 → ℝ) := fun _ => ⟨0, by simp⟩
  have h0eval : (0 : Fin 1 → ℝ) ∈ t.eval Set.univ :=
    t.integer_subset_eval Set.univ ⟨Set.mem_univ _, h0Z⟩
  exact (ht (subset_convexHull ℝ _ h0eval)).elim

end CslibFrontierTests.BranchAndBound
