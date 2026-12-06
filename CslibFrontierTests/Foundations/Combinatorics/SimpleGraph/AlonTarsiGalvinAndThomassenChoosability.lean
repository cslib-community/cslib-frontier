/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (client test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability
import Mathlib.Tactic.FinCases

assert_not_exists Real

set_option linter.privateModule false

namespace CslibFrontierTests.Choosability

open Cslib.Combinatorics.Choosability

/-! ### Concrete Alon–Tarsi, degeneracy, cycle, grid, and ERT witnesses -/

private def directedC3 : GraphOrientation (SimpleGraph.cycleGraph 3) where
  arc u v := decide ((u.val + 1) % 3 = v.val)
  arc_irrefl := by decide
  arc_antisymm := by decide
  adj_iff_arc := by decide

private def acyclicC3 : GraphOrientation (SimpleGraph.cycleGraph 3) where
  arc u v := decide (u.val < v.val)
  arc_irrefl := by decide
  arc_antisymm := by decide
  adj_iff_arc := by decide

private def directedC4 : GraphOrientation (SimpleGraph.cycleGraph 4) where
  arc u v := decide ((u.val + 1) % 4 = v.val)
  arc_irrefl := by decide
  arc_antisymm := by decide
  adj_iff_arc := by decide

example : evenEulerianCount directedC3 = 1 ∧ oddEulerianCount directedC3 = 1 := by decide

example :
    (orientationPoly ℤ directedC3).coeff (Finsupp.equivFunOnFinite.symm directedC3.arcOutdeg) =
      0 := by
  rw [coeff_arcOutdeg_orientationPoly]
  decide

example : evenEulerianCount acyclicC3 = 1 ∧ oddEulerianCount acyclicC3 = 0 := by decide

example :
    (orientationPoly ℤ acyclicC3).coeff (Finsupp.equivFunOnFinite.symm acyclicC3.arcOutdeg) =
      1 := by
  rw [coeff_arcOutdeg_orientationPoly]
  decide

example : evenEulerianCount directedC4 = 2 ∧ oddEulerianCount directedC4 = 0 := by decide

example :
    (orientationPoly ℤ directedC4).coeff (Finsupp.equivFunOnFinite.symm directedC4.arcOutdeg) =
      2 := by
  rw [coeff_arcOutdeg_orientationPoly]
  decide

/-- Direct concrete witness of `alon_tarsi_isSizeChoosable` on `directedC4`. -/
example : IsSizeChoosable (SimpleGraph.cycleGraph 4) fun v => directedC4.arcOutdeg v + 1 :=
  alon_tarsi_isSizeChoosable directedC4 (by decide)

/-- Direct concrete witness of `bipartite_oddEulerianCount_eq_zero_and_choosable` on `C_4`. -/
example :
    oddEulerianCount directedC4 = 0 ∧
      1 ≤ evenEulerianCount directedC4 ∧
      IsSizeChoosable (SimpleGraph.cycleGraph 4) fun v => directedC4.arcOutdeg v + 1 := by
  have hbip : (SimpleGraph.cycleGraph 4).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun i : Fin 4 => (⟨i.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      (by decide)⟩
  exact bipartite_oddEulerianCount_eq_zero_and_choosable hbip directedC4

/-- Direct concrete witness of `isSizeChoosable_of_isKernelPerfect` on `acyclicC3`. -/
example : IsSizeChoosable (SimpleGraph.cycleGraph 3) fun v => acyclicC3.arcOutdeg v + 1 := by
  have hkp : acyclicC3.IsKernelPerfect := by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S (fun v : Fin 3 => v.val) hS
      refine ⟨{m}, Finset.singleton_subset_iff.2 hmS, ?_, ?_⟩
      · intro u hu v hv
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]
        exact acyclicC3.arc_irrefl m
      · intro u huS hum
        refine ⟨m, Finset.mem_singleton_self m, ?_⟩
        have hle : u.val ≤ m.val := hmmax u huS
        have hne : u ≠ m := fun h => hum (Finset.mem_singleton.2 h)
        have hlt : u.val < m.val := Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        simpa [acyclicC3] using hlt
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS]
      exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  exact isSizeChoosable_of_isKernelPerfect acyclicC3 hkp

example :
    IsChoosable (SimpleGraph.cycleGraph 4) 2 ∧
      ¬ IsChoosable (SimpleGraph.cycleGraph 5) 2 ∧
      IsChoosable (SimpleGraph.cycleGraph 5) 3 :=
  cycleGraph_even_isChoosable_two_and_odd_not (m := 2) le_rfl

example :
    ∃ c : Fin 4 → String,
      IsProperListColoring (SimpleGraph.cycleGraph 4)
        (fun i => match i.val with
          | 0 => {"a", "b"}
          | 1 => {"b", "c"}
          | 2 => {"c", "d"}
          | _ => {"d", "a"}) c := by
  have hC4 : IsChoosable (SimpleGraph.cycleGraph 4) 2 :=
    (cycleGraph_even_isChoosable_two_and_odd_not (m := 2) le_rfl).left
  exact hC4.exists_listColoring _ fun i => by fin_cases i <;> decide

example :
    IsChoosable ((SimpleGraph.pathGraph 3).boxProd (SimpleGraph.pathGraph 4)) 3 ∧
      IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph 2)) 2 ∧
      ¬ IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph 3)) 2 := by
  have ⟨h34, _⟩ := gridGraph_choosability 3 4
  have ⟨_, h22⟩ := gridGraph_choosability 2 2
  have ⟨_, h23⟩ := gridGraph_choosability 2 3
  refine ⟨h34, h22.mpr le_rfl, fun h => ?_⟩
  have := h23.mp h
  omega

/-- Boundary witnesses for `bipCompleteGraph_isChoosable_iff_lt_pow` at `k = 0`, `k = 1`, `k = 2`,
and `k = 3`. -/
example :
    IsChoosable (completeBipartiteGraph (Fin 0) (Fin 0)) 0 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 0) (Fin 1)) 0 ∧
      IsChoosable (completeBipartiteGraph (Fin 1) (Fin 0)) 1 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 1) (Fin 1)) 1 ∧
      IsChoosable (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 2) (Fin 4)) 2 ∧
      IsChoosable (completeBipartiteGraph (Fin 2) (Fin 4)) 3 ∧
      IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 2 := by
  have ⟨h2r, h33_yes, h33_no⟩ := bipCompleteGraph_two_four_and_three_three_exact
  have ⟨h24_yes, h24_no⟩ := h2r 4 le_rfl
  exact ⟨(bipCompleteGraph_isChoosable_iff_lt_pow 0 0).right.mpr (by decide),
    fun h => by
      have := (bipCompleteGraph_isChoosable_iff_lt_pow 0 1).right.mp h
      omega,
    (bipCompleteGraph_isChoosable_iff_lt_pow 1 0).right.mpr (by decide),
    fun h => by
      have := (bipCompleteGraph_isChoosable_iff_lt_pow 1 1).right.mp h
      omega,
    (bipCompleteGraph_isChoosable_iff_lt_pow 2 3).right.mpr (by decide),
    h24_no, h24_yes, h33_yes, h33_no⟩

example :
    (completeBipartiteGraph (Fin 1) (Fin 1)).Colorable 2 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 1) (Fin 1)) 1 ∧
      (completeBipartiteGraph (Fin 10) (Fin 10)).Colorable 2 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 10) (Fin 10)) 3 := by
  have h1 := erdos_rubin_taylor_choose_not_isChoosable 0
  have h3 := erdos_rubin_taylor_choose_not_isChoosable 2
  exact ⟨h1.left, h1.right, h3.left, h3.right⟩

/-! ### Concrete Kőnig, Galvin (non-constant lists), and Dinitz witnesses -/

example : bipMaxDegree (Finset.univ : Finset (Fin 3 × Fin 3)) = 3 := by decide

example :
    ∃ col : Fin 3 × Fin 3 → ℕ,
      (∀ e ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), col e < 3) ∧
      ∀ e₁ ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
        ∀ e₂ ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
          e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  have h := konig_bipartite_edgeColoring (Finset.univ : Finset (Fin 3 × Fin 3))
  rwa [show bipMaxDegree (Finset.univ : Finset (Fin 3 × Fin 3)) = 3 by decide] at h

/-- Direct concrete witness of `galvin_bipartite_list_edgeColoring` with non-constant lists. -/
example :
    let E : Finset (Fin 2 × Fin 2) := Finset.univ
    let L : Fin 2 × Fin 2 → Finset String := fun e =>
      match e.fst.val, e.snd.val with
      | 0, 0 => {"a", "b"}
      | 0, 1 => {"b", "c"}
      | 1, 0 => {"c", "d"}
      | _, _ => {"d", "a"}
    ∃ c : Fin 2 × Fin 2 → String, (∀ e ∈ E, c e ∈ L e) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → c e₁ ≠ c e₂ := by
  intro E L
  refine galvin_bipartite_list_edgeColoring E L fun e _ => ?_
  have hdeg : bipMaxDegree E = 2 := by decide
  rw [hdeg]
  rcases e with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

example :
    let L : Sym2 (Fin 4) → Finset String := fun e =>
      if (0 : Fin 4) ∈ e then {"x", "y"} else {"y", "z"}
    ∃ c : Sym2 (Fin 4) → String,
      (∀ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset, c e ∈ L e) ∧
      ∀ e₁ ∈ (SimpleGraph.cycleGraph 4).edgeFinset,
        ∀ e₂ ∈ (SimpleGraph.cycleGraph 4).edgeFinset,
          e₁ ≠ e₂ → (∃ v : Fin 4, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂ := by
  intro L
  have hbip : (SimpleGraph.cycleGraph 4).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun i : Fin 4 => (⟨i.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      (by decide)⟩
  refine galvin_simpleGraph_edgeChoosable_maxDegree (SimpleGraph.cycleGraph 4) hbip L
    fun e _ => ?_
  dsimp only [L]
  split_ifs <;> decide

example :
    ∃ M : Fin 0 → Fin 0 → Empty,
      (∀ i j : Fin 0, M i j ∈ (fun _ _ => (∅ : Finset Empty)) i j) ∧
      (∀ (i j₁ j₂ : Fin 0), j₁ ≠ j₂ → M i j₁ ≠ M i j₂) ∧
      (∀ (i₁ i₂ j : Fin 0), i₁ ≠ i₂ → M i₁ j ≠ M i₂ j) :=
  dinitz_list_latin_square 0 (fun _ _ => (∅ : Finset Empty)) fun i => Fin.elim0 i

/-- Concrete `3 × 3` Dinitz list Latin square witness with non-constant lists. -/
example :
    let L : Fin 3 → Fin 3 → Finset String := fun i j =>
      if i = j then {"r", "g", "b"} else {"g", "b", "y"}
    ∃ M : Fin 3 → Fin 3 → String,
      (∀ i j : Fin 3, M i j ∈ L i j) ∧
      (∀ (i j₁ j₂ : Fin 3), j₁ ≠ j₂ → M i j₁ ≠ M i j₂) ∧
      (∀ (i₁ i₂ j : Fin 3), i₁ ≠ i₂ → M i₁ j ≠ M i₂ j) := by
  intro L
  refine dinitz_list_latin_square 3 L fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

/-! ### Concrete degeneracy & Thomassen-reducible witnesses -/

private def diamondGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (i.val = 0 ∧ j.val = 3) ∧ ¬ (i.val = 3 ∧ j.val = 0)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1.symm, fun ⟨a, b⟩ => h3 ⟨b, a⟩, fun ⟨a, b⟩ => h2 ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ ⟨h1, _, _⟩ => h1 rfl⟩

private instance : DecidableRel diamondGraph.Adj := fun i j => by
  unfold diamondGraph
  infer_instance

/-- Direct concrete witness of `isChoosable_of_degenerate` (`d = 2`) on `diamondGraph`. -/
example : IsChoosable diamondGraph 3 :=
  isChoosable_of_degenerate diamondGraph (fun i : Fin 4 => i.val) (fun _ _ h => Fin.ext h) (d := 2)
    (by decide)

private theorem diamondGraph_isThomassenReducible :
    IsThomassenReducible diamondGraph Finset.univ [0, 1, 3, 2] := by
  have hNT : IsThomassenReducible diamondGraph ({0, 1, 2, 3} : Finset (Fin 4)) [0, 1, 3, 2] :=
    IsThomassenReducible.chordGlue
      (IsThomassenReducible.triangle (0 : Fin 4) 1 2 (by decide) (by decide) (by decide))
      (IsThomassenReducible.triangle (1 : Fin 4) 2 3 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hU : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
  rwa [hU] at hNT

/-- Direct concrete witness of `thomassen_reducible_list_colorable` on `diamondGraph` with
precolored edge `(0, 1)` and distinct lists. -/
example :
    let L : Fin 4 → Finset ℕ := fun i =>
      match i.val with
      | 0 => {0}
      | 1 => {1}
      | 2 => {0, 1, 2}
      | _ => {1, 2, 3}
    ∃ c : Fin 4 → ℕ, c 0 = 0 ∧ c 1 = 1 ∧ (∀ w ∈ (Finset.univ : Finset (Fin 4)), c w ∈ L w) ∧
      ∀ u ∈ (Finset.univ : Finset (Fin 4)), ∀ w ∈ (Finset.univ : Finset (Fin 4)),
        diamondGraph.Adj u w → c u ≠ c w := by
  intro L
  refine thomassen_reducible_list_colorable diamondGraph_isThomassenReducible L
    (c₀ := 0) (c₁ := 1) (by decide) (by decide) (by decide) ?_ ?_
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  · intro u _ hu
    fin_cases u <;> simp at hu

example : IsChoosable diamondGraph 3 :=
  (isChoosable_five_and_outerplanar_three le_rfl diamondGraph_isThomassenReducible).right
    (by decide)

example :
    IsChoosable (wheelGraph 5) 5 ∧
      IsChoosable (completeBipartiteGraph (Fin 2) (Fin 7)) 5 ∧
      IsChoosable octahedronGraph 5 ∧
      (∀ v : Fin 12, icosahedronGraph.degree v = 5) ∧
      icosahedronGraph.edgeFinset.card = 30 ∧
      IsChoosable icosahedronGraph 5 := by
  have ⟨hWheel, hK2m, hOct, hIcoDeg, hIcoCh⟩ := planar_families_choosable
  exact ⟨hWheel 5 (by decide), hK2m 7, hOct, hIcoDeg, by decide, hIcoCh⟩

end CslibFrontierTests.Choosability
