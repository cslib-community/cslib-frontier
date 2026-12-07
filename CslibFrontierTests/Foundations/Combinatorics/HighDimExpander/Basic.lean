/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic`

Concrete sanity checks on the complete `2`-uniform simplicial complex on `Fin 3`, its uniform
weighting, links, conditional link weights, marginalization, and weighted `L²` inequalities.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.Basic

open Cslib.HighDimExpander Finset

/-- The complete `2`-uniform complex (triangle) on `Fin 3`. -/
def triangle : PureComplex (Fin 3) 2 :=
  PureComplex.complete Finset.univ 2 (by decide)

example : (triangle.level 1).card = 3 ∧ (triangle.level 2).card = 3 := by
  have h1 : triangle.level 1 = Finset.univ.powersetCard 1 :=
    PureComplex.complete_level Finset.univ (by decide) (by decide)
  have h2 : triangle.level 2 = Finset.univ.powersetCard 2 :=
    PureComplex.complete_level Finset.univ (by decide) (by decide)
  rw [h1, h2]
  decide

example : triangle.verts = Finset.univ := by
  ext v
  rw [PureComplex.mem_verts_iff]
  simp only [triangle, PureComplex.complete, mem_filter, mem_powerset, subset_univ,
    card_singleton, Nat.one_le_ofNat, and_self, mem_univ]

example : triangle.linkLevel ({0} : Finset (Fin 3)) 1 = {{1}, {2}} := by
  ext σ
  rw [PureComplex.mem_linkLevel]
  simp only [triangle, PureComplex.complete, mem_filter, mem_powerset, subset_univ, true_and]
  decide +revert

example :
    ∑ τ ∈ triangle.level 1, (WeightedPureComplex.uniform triangle).weight 1 τ = 1 :=
  (WeightedPureComplex.uniform triangle).sum_weight_eq_one (by decide)

example :
    (WeightedPureComplex.uniform triangle).weight 1 ({0} : Finset (Fin 3)) = 1 / 3 := by
  have h1 : triangle.level 1 = (Finset.univ : Finset (Fin 3)).powersetCard 1 :=
    PureComplex.complete_level Finset.univ (d := 2) (r := 1) (by decide) (by decide)
  have h2 : triangle.level 2 = (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
    PureComplex.complete_level Finset.univ (d := 2) (r := 2) (by decide) (by decide)
  have h0 : ({0} : Finset (Fin 3)) ∈ triangle.level 1 := by
    rw [h1]
    decide
  rw [(WeightedPureComplex.uniform triangle).weight_of_mem h0]
  have htop : ∀ F ∈ triangle.level 2,
      (WeightedPureComplex.uniform triangle).topWeight F = 1 / 3 := by
    intro F hF
    simp only [WeightedPureComplex.uniform, hF, ↓reduceIte]
    rw [h2]
    norm_num
  have hfilt : (triangle.level 2).filter (fun F => ({0} : Finset (Fin 3)) ⊆ F) =
      {{0, 1}, {0, 2}} := by
    ext F
    simp only [mem_filter, h2]
    decide +revert
  change (↑(Nat.choose 2 1) : ℝ)⁻¹ *
      ∑ F ∈ (triangle.level 2).filter (fun F => ({0} : Finset (Fin 3)) ⊆ F),
        (WeightedPureComplex.uniform triangle).topWeight F = 1 / 3
  rw [sum_congr rfl (fun F hF => htop F (mem_filter.mp hF).1), hfilt,
    sum_pair (by decide)]
  norm_num

example :
    wmean ({0, 1} : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun x => (x : ℝ)) = 1 / 2 ∧
      wnormSq ({0, 1} : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun x => (x : ℝ)) = 1 / 2 := by
  simp only [wmean, wnormSq]
  rw [sum_pair (by decide)]
  norm_num

end CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.Basic
