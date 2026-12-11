/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer-Lattice `L_∞`/`L_1` Balls and Spatial Hashing

Lattice balls, strict `2δ`-separation, and spatial hashing of width `w = 2 * δ + 1` on
`Fin d → ℤ` from Garimella–Rosulek–Singh ([GarimellaRosulekSingh2022]):

1. **Integer `L_∞`/`L_1` balls and `2δ`-separation.** Metric balls `ballLinf δ c`, `ballL1 δ c` on
   `Fin d → ℤ`, disjointness under strict `2δ`-separation `IsSeparated δ X`
   (`disjoint_balls_of_separated`, `disjoint_ballL1_of_separated`), and midpoint overlap at exact
   distance `2δ` (`exists_overlap_of_dist_eq_two_mul`).
2. **Spatial hashing with grid width `w = 2δ + 1`.** Zero bucket overflows on `2δ`-separated
   centers (`gridCell_injective_of_separated`) and `≤ 2 ^ d` query-cell cover completeness for
   both `L_∞` and `L_1` (`mem_cellCoverLinf_of_distLinf_le`, `mem_cellCoverLinf_of_distL1_le`,
   `card_cellCoverLinf_le`, `card_queryCells_le`).

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
-/

public section

namespace Cslib.Crypto.Protocols.StructureAwarePSI

/-! ### 1. Metric balls and `2δ`-separation -/

section MetricBalls

variable {d n : ℕ}

/-- The `L_∞` (Chebyshev) distance on the integer lattice `Fin d → ℤ`. -/
@[expose] def distLinf (x y : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (x i - y i).natAbs

/-- The `L_1` (Manhattan) distance on the integer lattice `Fin d → ℤ`. -/
@[expose] def distL1 (x y : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

/-- `distLinf x y ≤ r` if and only if every coordinate differs by at most `r`. -/
theorem distLinf_le_iff {x y : Fin d → ℤ} {r : ℕ} :
    distLinf x y ≤ r ↔ ∀ i, (x i - y i).natAbs ≤ r := by
  simp [distLinf, Finset.sup_le_iff]

/-- Every coordinate difference is bounded by `distLinf`. -/
theorem natAbs_sub_le_distLinf (x y : Fin d → ℤ) (i : Fin d) :
    (x i - y i).natAbs ≤ distLinf x y := distLinf_le_iff.mp le_rfl i

/-- The `L_∞` distance from a point to itself is zero. -/
@[simp] theorem distLinf_self (x : Fin d → ℤ) : distLinf x x = 0 := by simp [distLinf]

/-- Symmetry of `distLinf`. -/
theorem distLinf_comm (x y : Fin d → ℤ) : distLinf x y = distLinf y x :=
  Finset.sup_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `distLinf`. -/
theorem distLinf_triangle (x y z : Fin d → ℤ) :
    distLinf x z ≤ distLinf x y + distLinf y z := distLinf_le_iff.mpr fun i ↦
  calc (x i - z i).natAbs
      ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
        rw [show x i - z i = (x i - y i) + (y i - z i) by ring]; exact Int.natAbs_add_le _ _
    _ ≤ distLinf x y + distLinf y z :=
        add_le_add (natAbs_sub_le_distLinf x y i) (natAbs_sub_le_distLinf y z i)

/-- `distLinf` is always bounded above by `distL1`. -/
theorem distLinf_le_distL1 (x y : Fin d → ℤ) : distLinf x y ≤ distL1 x y :=
  distLinf_le_iff.mpr fun i ↦ Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The closed `L_∞` ball of radius `δ` centered at `c` in `Fin d → ℤ`. -/
@[expose] def ballLinf (δ : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (c i - (δ : ℤ)) (c i + (δ : ℤ))

/-- Membership in `ballLinf δ c` is equivalent to `distLinf x c ≤ δ`. -/
theorem mem_ballLinf_iff {δ : ℕ} {c x : Fin d → ℤ} :
    x ∈ ballLinf δ c ↔ distLinf x c ≤ δ := by
  rw [ballLinf, Fintype.mem_piFinset, distLinf_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]; omega

/-- Every center belongs to its own `L_∞` ball. -/
theorem self_mem_ballLinf (δ : ℕ) (c : Fin d → ℤ) : c ∈ ballLinf δ c :=
  mem_ballLinf_iff.mpr (by simp)

/-- The exact cardinality of an `L_∞` ball of radius `δ` in `ℤ^d` is `(2 * δ + 1) ^ d`. -/
theorem card_ballLinf (δ : ℕ) (c : Fin d → ℤ) :
    (ballLinf δ c).card = (2 * δ + 1) ^ d := by
  rw [ballLinf, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin d, (Finset.Icc (c i - (δ : ℤ)) (c i + (δ : ℤ))).card = 2 * δ + 1 :=
    fun i ↦ by rw [Int.card_Icc]; omega
  simp [hcoord]

/-- The closed `L_1` ball of radius `δ` centered at `c` in `Fin d → ℤ`. -/
@[expose] def ballL1 (δ : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (ballLinf δ c).filter fun x ↦ distL1 x c ≤ δ

/-- The `L_1` ball is contained in the `L_∞` ball of the same radius. -/
theorem ballL1_subset_ballLinf (δ : ℕ) (c : Fin d → ℤ) : ballL1 δ c ⊆ ballLinf δ c :=
  Finset.filter_subset _ _

/-- Membership in `ballL1 δ c` is equivalent to `distL1 x c ≤ δ`. -/
theorem mem_ballL1_iff {δ : ℕ} {c x : Fin d → ℤ} :
    x ∈ ballL1 δ c ↔ distL1 x c ≤ δ := by
  rw [ballL1, Finset.mem_filter, mem_ballLinf_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(distLinf_le_distL1 x c).trans h, h⟩⟩

/-- Strict `2δ`-separation in `L_∞`: distinct centers have `L_∞` distance strictly `> 2 * δ`. -/
@[expose] def IsSeparated (δ : ℕ) (X : Fin n → Fin d → ℤ) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < distLinf (X i) (X j)

/-- **Disjointness of `δ`-balls under `2δ`-separation**: if `X` is `2δ`-separated in `L_∞`, then
the closed `L_∞` balls `ballLinf δ (X i)` are pairwise disjoint. -/
theorem disjoint_balls_of_separated {δ : ℕ} {X : Fin n → Fin d → ℤ} (hX : IsSeparated δ X) :
    Pairwise fun i j ↦ Disjoint (ballLinf δ (X i)) (ballLinf δ (X j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hzi hzj
  have hi : distLinf (X i) z ≤ δ := by rw [distLinf_comm]; exact mem_ballLinf_iff.mp hzi
  have hj : distLinf z (X j) ≤ δ := mem_ballLinf_iff.mp hzj
  have htri : distLinf (X i) (X j) ≤ 2 * δ := by
    have := distLinf_triangle (X i) z (X j); omega
  exact absurd (hX i j hij) (not_lt.mpr htri)

/-- Corollary: `L_1` balls around `2δ`-separated centers are also pairwise disjoint. -/
theorem disjoint_ballL1_of_separated {δ : ℕ} {X : Fin n → Fin d → ℤ} (hX : IsSeparated δ X) :
    Pairwise fun i j ↦ Disjoint (ballL1 δ (X i)) (ballL1 δ (X j)) :=
  fun i j hij ↦ (disjoint_balls_of_separated hX hij).mono
    (ballL1_subset_ballLinf δ (X i)) (ballL1_subset_ballLinf δ (X j))

/-- **Sharpness of strict `2δ`-separation**: in any positive dimension `d > 0` and for every radius
`δ : ℕ`, there exist centers `x, y` at exact `L_∞` distance `2 * δ` whose `δ`-balls overlap at the
midpoint `z` (and hence are not disjoint). -/
theorem exists_overlap_of_dist_eq_two_mul (hd : 0 < d) (δ : ℕ) :
    ∃ x y z : Fin d → ℤ,
      distLinf x y = 2 * δ ∧ z ∈ ballLinf δ x ∧ z ∈ ballLinf δ y ∧
        ¬ Disjoint (ballLinf δ x) (ballLinf δ y) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ (2 * δ : ℤ), fun _ ↦ (δ : ℤ), ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (distLinf_le_iff.mpr fun _ ↦ by omega) ?_
    have h0 := natAbs_sub_le_distLinf (fun _ : Fin d ↦ (0 : ℤ)) (fun _ ↦ (2 * δ : ℤ)) ⟨0, hd⟩
    omega
  · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega
  · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega
  · intro hdisj
    refine Finset.disjoint_left.mp hdisj (?_ : (fun _ ↦ (δ : ℤ)) ∈ ballLinf δ (fun _ ↦ 0)) ?_
    · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega
    · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega

end MetricBalls

/-! ### 2. GRS '22 spatial hashing -/

section SpatialHashing

variable {d nX nY : ℕ}

/-- Spatial hashing grid cell of width `w`: divides each integer coordinate by `w` using Euclidean
division (`Int.ediv`), so for `w = 2 * δ + 1` every cell has `L_∞` diameter `2 * δ`. -/
@[expose] def gridCell (w : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ x i / (w : ℤ)

/-- Two points mapped to the same cell of width `2 * δ + 1` have `L_∞` distance at most `2 * δ`. -/
theorem distLinf_le_of_gridCell_eq {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell (2 * δ + 1) x = gridCell (2 * δ + 1) y) :
    distLinf x y ≤ 2 * δ := by
  rw [distLinf_le_iff]
  intro i
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hi : x i / w = y i / w := congrFun h i
  have hw : 0 < w := by positivity
  have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
  have hxm := Int.mul_ediv_add_emod (x i) w
  have hym := Int.mul_ediv_add_emod (y i) w
  have hdiff : x i - y i = x i % w - y i % w := by linear_combination -hxm + hym + w * hi
  have hx0 := Int.emod_nonneg (x i) hw.ne'
  have hy0 := Int.emod_nonneg (y i) hw.ne'
  have hxw := Int.emod_lt_of_pos (x i) hw
  have hyw := Int.emod_lt_of_pos (y i) hw
  omega

/-- **Zero-overflow spatial hashing**: on any `2δ`-separated set of centers `X`, the grid cell map
`gridCell (2 * δ + 1)` is injective — every cell contains at most one sender center. -/
theorem gridCell_injective_of_separated {δ : ℕ} {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X) :
    Function.Injective fun i ↦ gridCell (2 * δ + 1) (X i) := by
  intro i j hij
  by_contra hne
  exact absurd (hX i j hne) (not_lt.mpr (distLinf_le_of_gridCell_eq hij))

/-- The at most two 1D grid cells of width `2 * δ + 1` spanned by `[a - δ, a + δ]`. -/
@[expose] def coordCells (δ : ℕ) (a : ℤ) : Finset ℤ :=
  {(a - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ), (a + (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ)}

/-- Every coordinate interval `[a - δ, a + δ]` intersects at most `2` cells of width `2 * δ + 1`. -/
theorem card_coordCells_le (δ : ℕ) (a : ℤ) : (coordCells δ a).card ≤ 2 :=
  Finset.card_le_two

/-- Any integer `x` within `δ` of `a` falls in one of the two endpoint cells `coordCells δ a`. -/
theorem mem_coordCells_of_natAbs_sub_le {δ : ℕ} {x a : ℤ} (h : (x - a).natAbs ≤ δ) :
    x / ((2 * δ + 1 : ℕ) : ℤ) ∈ coordCells δ a := by
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := by positivity
  have hlo : (a - (δ : ℤ)) / w ≤ x / w := Int.ediv_le_ediv hw (by omega)
  have hhi : x / w ≤ (a + (δ : ℤ)) / w := Int.ediv_le_ediv hw (by omega)
  have hgap : (a + (δ : ℤ)) / w ≤ (a - (δ : ℤ)) / w + 1 := by
    have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
    have hmod := Int.mul_ediv_add_emod (a - (δ : ℤ)) w
    have hlt := Int.emod_lt_of_pos (a - (δ : ℤ)) hw
    have hmod2 := Int.mul_ediv_add_emod (a + (δ : ℤ)) w
    have hnn2 := Int.emod_nonneg (a + (δ : ℤ)) hw.ne'
    nlinarith
  have hcases : x / w = (a - (δ : ℤ)) / w ∨ x / w = (a + (δ : ℤ)) / w := by omega
  simp only [coordCells, Finset.mem_insert, Finset.mem_singleton]
  exact hcases

/-- The GRS '22 spatial cell cover of a query point `y`: Cartesian product of `coordCells δ (y i)`.
-/
@[expose] def cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ coordCells δ (y i)

/-- **Spatial cover completeness (`L_∞`)**: whenever `distLinf x y ≤ δ`, the grid cell of `x` lies
in the cell cover `cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_distLinf_le {δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y := by
  rw [cellCoverLinf, Fintype.mem_piFinset]
  exact fun i ↦ mem_coordCells_of_natAbs_sub_le (distLinf_le_iff.mp h i)

/-- **Spatial cover completeness (`L_1`)**: whenever `distL1 x y ≤ δ`, the grid cell of `x` lies in
`cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_distL1_le {δ : ℕ} {x y : Fin d → ℤ} (h : distL1 x y ≤ δ) :
    gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y :=
  mem_cellCoverLinf_of_distLinf_le ((distLinf_le_distL1 x y).trans h)

/-- Every point's own grid cell belongs to its cell cover. -/
theorem gridCell_mem_cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) :
    gridCell (2 * δ + 1) y ∈ cellCoverLinf δ y :=
  mem_cellCoverLinf_of_distLinf_le (by simp)

/-- **Spatial cover size bound**: `cellCoverLinf δ y` contains at most `2 ^ d` grid cells. -/
theorem card_cellCoverLinf_le (δ : ℕ) (y : Fin d → ℤ) :
    (cellCoverLinf δ y).card ≤ 2 ^ d := by
  rw [cellCoverLinf, Fintype.card_piFinset]
  calc ∏ i : Fin d, (coordCells δ (y i)).card
      ≤ ∏ _i : Fin d, 2 := Finset.prod_le_prod fun i _ ↦ card_coordCells_le δ (y i)
    _ = 2 ^ d := by simp

/-- At radius `δ = 0`, `cellCoverLinf 0 y` reduces to the singleton `{y}`. -/
theorem cellCoverLinf_zero (y : Fin d → ℤ) : cellCoverLinf 0 y = {y} := by
  ext z
  simp only [cellCoverLinf, Fintype.mem_piFinset, coordCells, Finset.mem_insert,
    Finset.mem_singleton, Nat.cast_zero, sub_zero, add_zero, mul_zero, zero_add, Nat.cast_one,
    Int.ediv_one, or_self, funext_iff]

/-- The union of spatial cell covers across all receiver query points `Y : Fin nY → Fin d → ℤ`. -/
@[expose] def queryCells (δ : ℕ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun b ↦ cellCoverLinf δ (Y b)

/-- The total number of distinct receiver cell queries is at most `n_Y * 2 ^ d`. -/
theorem card_queryCells_le (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    (queryCells δ Y).card ≤ nY * 2 ^ d := by
  calc (queryCells δ Y).card
      ≤ ∑ b : Fin nY, (cellCoverLinf δ (Y b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : Fin nY, 2 ^ d := Finset.sum_le_sum fun b _ ↦ card_cellCoverLinf_le δ (Y b)
    _ = nY * 2 ^ d := by simp

end SpatialHashing

end Cslib.Crypto.Protocols.StructureAwarePSI
