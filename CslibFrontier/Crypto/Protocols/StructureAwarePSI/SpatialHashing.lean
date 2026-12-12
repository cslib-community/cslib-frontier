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
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Integer-Lattice `L_∞`/`L_1` Balls and Spatial Hashing

Lattice balls, strict `2δ`-separation, and spatial hashing of width `w = 2 * δ + 1` on
`Fin d → ℤ` from Garimella–Rosulek–Singh ([GarimellaRosulekSingh2022]).

## Main definitions

* `Cslib.Crypto.Protocols.StructureAwarePSI.distLinf`: `L_∞` (Chebyshev) distance on `Fin d → ℤ`.
* `Cslib.Crypto.Protocols.StructureAwarePSI.distL1`: `L_1` (Manhattan) distance on `Fin d → ℤ`.
* `Cslib.Crypto.Protocols.StructureAwarePSI.ballLinf`: closed `L_∞` ball of radius `δ`.
* `Cslib.Crypto.Protocols.StructureAwarePSI.ballL1`: closed `L_1` ball of radius `δ`.
* `Cslib.Crypto.Protocols.StructureAwarePSI.IsSeparated`: strict `2δ`-separation in `L_∞`.
* `Cslib.Crypto.Protocols.StructureAwarePSI.gridCell`: Euclidean spatial hash cell of width
  `2 * δ + 1`.
* `Cslib.Crypto.Protocols.StructureAwarePSI.cellCoverLinf`: `≤ 2 ^ d` spatial cell cover of a
  query point.
* `Cslib.Crypto.Protocols.StructureAwarePSI.queryCells`: union of `cellCoverLinf` over receiver
  queries.

Interface characterizations (`distLinf_le_iff`, `mem_ballLinf_iff`, `mem_ballL1_iff`,
`mem_cellCoverLinf_iff`, `mem_queryCells_iff`) expose the underlying `Finset` / `Fintype` predicates
for non-exposed definitions across `module` boundaries.

## Main results

* `distLinf_comm`, `distLinf_triangle`, `distL1_comm`, `distL1_triangle`, `distLinf_le_distL1`:
  basic lattice metric inequalities.
* `card_ballLinf`: closed `L_∞` ball cardinality `(2 * δ + 1) ^ d`.
* `disjoint_balls_of_separated`, `disjoint_ballL1_of_separated`,
  `exists_overlap_of_dist_eq_two_mul`: disjointness of `δ`-balls under strict `2δ`-separation (in
  `L_∞` and `L_1` respectively) and exact sharpness at `L_∞` distance `2 * δ` (`0 < d`).
* `distLinf_le_of_gridCell_eq`, `gridCell_injective_of_separated`: zero-overflow spatial hashing on
  `IsSeparated` centers.
* `mem_cellCoverLinf_of_distLinf_le`, `mem_cellCoverLinf_of_distL1_le`, `cellCoverLinf_zero`,
  `card_cellCoverLinf_le`, `card_queryCells_le`: `L_∞`/`L_1` cover completeness, `δ = 0` singleton
  collapse, and the `2 ^ d` / `nY * 2 ^ d` query-cover bounds.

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
private theorem natAbs_sub_le_distLinf (x y : Fin d → ℤ) (i : Fin d) :
    (x i - y i).natAbs ≤ distLinf x y := distLinf_le_iff.mp le_rfl i

/-- The `L_∞` distance from a point to itself is zero. -/
@[simp] theorem distLinf_self (x : Fin d → ℤ) : distLinf x x = 0 :=
  Nat.le_zero.mp (Finset.sup_le fun _ _ ↦ by simp)

/-- Symmetry of `distLinf`. -/
theorem distLinf_comm (x y : Fin d → ℤ) : distLinf x y = distLinf y x :=
  Finset.sup_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `distLinf`. -/
theorem distLinf_triangle (x y z : Fin d → ℤ) :
    distLinf x z ≤ distLinf x y + distLinf y z := distLinf_le_iff.mpr fun i ↦
  calc (x i - z i).natAbs
      ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
        rw [← sub_add_sub_cancel (x i) (y i) (z i)]
        exact Int.natAbs_add_le _ _
    _ ≤ distLinf x y + distLinf y z :=
        Nat.add_le_add (natAbs_sub_le_distLinf x y i) (natAbs_sub_le_distLinf y z i)

/-- Symmetry of `distL1`. -/
theorem distL1_comm (x y : Fin d → ℤ) : distL1 x y = distL1 y x :=
  Finset.sum_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `distL1`. -/
theorem distL1_triangle (x y z : Fin d → ℤ) :
    distL1 x z ≤ distL1 x y + distL1 y z := by
  unfold distL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact Int.natAbs_add_le _ _

/-- `distLinf` is always bounded above by `distL1`. -/
theorem distLinf_le_distL1 (x y : Fin d → ℤ) : distLinf x y ≤ distL1 x y :=
  distLinf_le_iff.mpr fun i ↦ Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The closed `L_∞` ball of radius `δ` centered at `c` in `Fin d → ℤ`. -/
def ballLinf (δ : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (c i - (δ : ℤ)) (c i + (δ : ℤ))

/-- Membership in `ballLinf δ c` is equivalent to `distLinf x c ≤ δ`. -/
theorem mem_ballLinf_iff {δ : ℕ} {c x : Fin d → ℤ} :
    x ∈ ballLinf δ c ↔ distLinf x c ≤ δ := by
  rw [ballLinf, Fintype.mem_piFinset, distLinf_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]
  omega

/-- The exact cardinality of an `L_∞` ball of radius `δ` in `ℤ^d` is `(2 * δ + 1) ^ d`. -/
theorem card_ballLinf (δ : ℕ) (c : Fin d → ℤ) :
    (ballLinf δ c).card = (2 * δ + 1) ^ d := by
  rw [ballLinf, Fintype.card_piFinset]
  have hcoord (i : Fin d) : (Finset.Icc (c i - (δ : ℤ)) (c i + (δ : ℤ))).card = 2 * δ + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcoord]

/-- The closed `L_1` ball of radius `δ` centered at `c` in `Fin d → ℤ`. -/
def ballL1 (δ : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (ballLinf δ c).filter fun x ↦ distL1 x c ≤ δ

/-- Membership in `ballL1 δ c` is equivalent to `distL1 x c ≤ δ`. -/
theorem mem_ballL1_iff {δ : ℕ} {c x : Fin d → ℤ} :
    x ∈ ballL1 δ c ↔ distL1 x c ≤ δ := by
  rw [ballL1, Finset.mem_filter, mem_ballLinf_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(distLinf_le_distL1 x c).trans h, h⟩⟩

/-- Strict `2δ`-separation in `L_∞`: distinct centers have `L_∞` distance strictly `> 2 * δ`. -/
@[expose] def IsSeparated (δ : ℕ) (X : Fin n → Fin d → ℤ) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < distLinf (X i) (X j)

/-- Generic pairwise disjointness of `δ`-balls whose metric centers are `> 2 * δ` apart. -/
private theorem disjoint_ball_of_separated {dist : (Fin d → ℤ) → (Fin d → ℤ) → ℕ}
    {ball : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)} {δ : ℕ} {X : Fin n → Fin d → ℤ}
    (hcomm : ∀ x y, dist x y = dist y x) (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hmem : ∀ {z c}, z ∈ ball δ c → dist z c ≤ δ)
    (hX : ∀ i j, i ≠ j → 2 * δ < dist (X i) (X j)) :
    Pairwise fun i j ↦ Disjoint (ball δ (X i)) (ball δ (X j)) := fun i j hij ↦
  Finset.disjoint_left.mpr fun z hzi hzj ↦ by
    have hi : dist (X i) z ≤ δ := hcomm z (X i) ▸ hmem hzi
    have hsum : dist (X i) (X j) ≤ 2 * δ :=
      (htri (X i) z (X j)).trans ((Nat.add_le_add hi (hmem hzj)).trans_eq (two_mul δ).symm)
    exact absurd (hX i j hij) (not_lt.mpr hsum)

/-- **Disjointness of `δ`-balls under `2δ`-separation**: if `X` is `2δ`-separated in `L_∞`, then
the closed `L_∞` balls `ballLinf δ (X i)` are pairwise disjoint. -/
theorem disjoint_balls_of_separated {δ : ℕ} {X : Fin n → Fin d → ℤ} (hX : IsSeparated δ X) :
    Pairwise fun i j ↦ Disjoint (ballLinf δ (X i)) (ballLinf δ (X j)) :=
  disjoint_ball_of_separated distLinf_comm distLinf_triangle mem_ballLinf_iff.mp hX

/-- **`L_1` ball disjointness under strict `2δ`-separation in `L_1`**: if distinct centers have
`2 * δ < distL1 (X i) (X j)` (strictly weaker than `IsSeparated δ X` for `d ≥ 2`), then their
closed `L_1` balls `ballL1 δ (X i)` are pairwise disjoint. -/
theorem disjoint_ballL1_of_separated {δ : ℕ} {X : Fin n → Fin d → ℤ}
    (hX : ∀ i j, i ≠ j → 2 * δ < distL1 (X i) (X j)) :
    Pairwise fun i j ↦ Disjoint (ballL1 δ (X i)) (ballL1 δ (X j)) :=
  disjoint_ball_of_separated distL1_comm distL1_triangle mem_ballL1_iff.mp hX

/-- **Sharpness of strict `2δ`-separation**: in any positive dimension `d > 0` and for every radius
`δ : ℕ`, there exist centers `x, y` at exact `L_∞` distance `2 * δ` whose `δ`-balls share a
midpoint `z`. -/
theorem exists_overlap_of_dist_eq_two_mul (hd : 0 < d) (δ : ℕ) :
    ∃ x y z : Fin d → ℤ,
      distLinf x y = 2 * δ ∧ z ∈ ballLinf δ x ∧ z ∈ ballLinf δ y := by
  have hmid (a : ℤ) (ha : ((δ : ℤ) - a).natAbs ≤ δ) :
      (fun _ : Fin d ↦ (δ : ℤ)) ∈ ballLinf δ (fun _ ↦ a) :=
    mem_ballLinf_iff.mpr (distLinf_le_iff.mpr fun _ ↦ ha)
  refine ⟨fun _ ↦ 0, fun _ ↦ (2 * δ : ℤ), fun _ ↦ (δ : ℤ), ?_,
    hmid 0 (by omega), hmid (2 * δ) (by omega)⟩
  refine le_antisymm (distLinf_le_iff.mpr fun _ ↦ by omega) ?_
  have h0 := natAbs_sub_le_distLinf (fun _ : Fin d ↦ (0 : ℤ)) (fun _ ↦ (2 * δ : ℤ)) ⟨0, hd⟩
  omega

end MetricBalls

/-! ### 2. GRS '22 spatial hashing -/

section SpatialHashing

variable {d nX nY : ℕ}

/-- Spatial hashing grid cell of width `2 * δ + 1`: divides each integer coordinate by
`(2 * δ + 1 : ℤ)` using Euclidean division (`Int.ediv`), so every cell has `L_∞` diameter
`2 * δ` and avoids any `w = 0` division boundary. -/
@[expose] def gridCell (δ : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ x i / ((2 * δ + 1 : ℕ) : ℤ)

/-- Two points mapped to the same cell `gridCell δ` have `L_∞` distance at most `2 * δ`. -/
theorem distLinf_le_of_gridCell_eq {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell δ x = gridCell δ y) :
    distLinf x y ≤ 2 * δ := by
  rw [distLinf_le_iff]
  intro i
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hi : x i / w = y i / w := congrFun h i
  have hw : 0 < w := Int.natCast_pos.mpr (Nat.succ_pos _)
  have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
  have hxm := Int.mul_ediv_add_emod (x i) w
  have hym := Int.mul_ediv_add_emod (y i) w
  have hmul : w * (x i / w) = w * (y i / w) := congrArg (w * ·) hi
  have hx0 := Int.emod_nonneg (x i) hw.ne'
  have hy0 := Int.emod_nonneg (y i) hw.ne'
  have hxw := Int.emod_lt_of_pos (x i) hw
  have hyw := Int.emod_lt_of_pos (y i) hw
  omega

/-- **Zero-overflow spatial hashing**: on any `2δ`-separated set of centers `X`, the grid cell map
`gridCell δ` is injective — every cell contains at most one sender center. -/
theorem gridCell_injective_of_separated {δ : ℕ} {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X) :
    Function.Injective fun i ↦ gridCell δ (X i) := by
  intro i j hij
  by_contra hne
  exact absurd (hX i j hne) (not_lt.mpr (distLinf_le_of_gridCell_eq hij))

/-- The at most two 1D grid cells of width `2 * δ + 1` spanned by `[a - δ, a + δ]`. -/
private def coordCells (δ : ℕ) (a : ℤ) : Finset ℤ :=
  {(a - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ), (a + (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ)}

/-- Any integer `x` within `δ` of `a` falls in one of the two endpoint cells `coordCells δ a`. -/
private theorem mem_coordCells_of_natAbs_sub_le {δ : ℕ} {x a : ℤ} (h : (x - a).natAbs ≤ δ) :
    x / ((2 * δ + 1 : ℕ) : ℤ) ∈ coordCells δ a := by
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := Int.natCast_pos.mpr (Nat.succ_pos _)
  have hlo : (a - (δ : ℤ)) / w ≤ x / w := Int.ediv_le_ediv hw (by omega)
  have hhi : x / w ≤ (a + (δ : ℤ)) / w := Int.ediv_le_ediv hw (by omega)
  have hgap : (a + (δ : ℤ)) / w ≤ (a - (δ : ℤ)) / w + 1 := by
    have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
    have hmod := Int.mul_ediv_add_emod (a - (δ : ℤ)) w
    have hlt := Int.emod_lt_of_pos (a - (δ : ℤ)) hw
    have hlt_mul : a + (δ : ℤ) < ((a - (δ : ℤ)) / w + 1 + 1) * w := by
      rw [add_mul, add_mul, one_mul, mul_comm ((a - (δ : ℤ)) / w) w]
      omega
    exact Int.lt_add_one_iff.mp (Int.ediv_lt_of_lt_mul hw hlt_mul)
  have hcases : x / w = (a - (δ : ℤ)) / w ∨ x / w = (a + (δ : ℤ)) / w := by omega
  simp only [coordCells, Finset.mem_insert, Finset.mem_singleton]
  exact hcases

/-- The GRS '22 spatial cell cover of a query point `y`: Cartesian product of `coordCells δ (y i)`.
-/
def cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ coordCells δ (y i)

/-- Membership characterization for `cellCoverLinf`: every coordinate of `z` matches either the
lower or upper endpoint cell of `y i ± δ` at width `2 * δ + 1`. -/
theorem mem_cellCoverLinf_iff {δ : ℕ} {z y : Fin d → ℤ} :
    z ∈ cellCoverLinf δ y ↔
      ∀ i, z i = (y i - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ) ∨
        z i = (y i + (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ) := by
  simp only [cellCoverLinf, Fintype.mem_piFinset, coordCells, Finset.mem_insert,
    Finset.mem_singleton]

/-- **Spatial cover completeness (`L_∞`)**: whenever `distLinf x y ≤ δ`, the grid cell of `x` lies
in the cell cover `cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_distLinf_le {δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    gridCell δ x ∈ cellCoverLinf δ y := by
  rw [cellCoverLinf, Fintype.mem_piFinset]
  exact fun i ↦ mem_coordCells_of_natAbs_sub_le (distLinf_le_iff.mp h i)

/-- **Spatial cover completeness (`L_1`)**: whenever `distL1 x y ≤ δ`, the grid cell of `x` lies in
`cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_distL1_le {δ : ℕ} {x y : Fin d → ℤ} (h : distL1 x y ≤ δ) :
    gridCell δ x ∈ cellCoverLinf δ y :=
  mem_cellCoverLinf_of_distLinf_le ((distLinf_le_distL1 x y).trans h)

/-- **Spatial cover size bound**: `cellCoverLinf δ y` contains at most `2 ^ d` grid cells. -/
theorem card_cellCoverLinf_le (δ : ℕ) (y : Fin d → ℤ) :
    (cellCoverLinf δ y).card ≤ 2 ^ d := by
  rw [cellCoverLinf, Fintype.card_piFinset]
  calc ∏ i : Fin d, (coordCells δ (y i)).card
      ≤ ∏ _i : Fin d, 2 := Finset.prod_le_prod fun i _ ↦ Finset.card_le_two
    _ = 2 ^ d := by simp

/-- At radius `δ = 0`, `cellCoverLinf 0 y` reduces to the singleton `{y}`. -/
theorem cellCoverLinf_zero (y : Fin d → ℤ) : cellCoverLinf 0 y = {y} := by
  ext z
  simp [mem_cellCoverLinf_iff, funext_iff]

/-- The union of spatial cell covers across all receiver query points `Y : Fin nY → Fin d → ℤ`. -/
def queryCells (δ : ℕ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun b ↦ cellCoverLinf δ (Y b)

/-- Membership characterization for `queryCells`: `z ∈ queryCells δ Y` iff `z` lies in the cell
cover of at least one receiver query point `Y b`. -/
theorem mem_queryCells_iff {δ : ℕ} {z : Fin d → ℤ} {Y : Fin nY → Fin d → ℤ} :
    z ∈ queryCells δ Y ↔ ∃ b, z ∈ cellCoverLinf δ (Y b) := by
  simp [queryCells]

/-- The total number of distinct receiver cell queries is at most `n_Y * 2 ^ d`. -/
theorem card_queryCells_le (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    (queryCells δ Y).card ≤ nY * 2 ^ d := by
  calc (queryCells δ Y).card
      ≤ ∑ b : Fin nY, (cellCoverLinf δ (Y b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : Fin nY, 2 ^ d := Finset.sum_le_sum fun b _ ↦ card_cellCoverLinf_le δ (Y b)
    _ = nY * 2 ^ d := by simp

end SpatialHashing

/-- Concrete non-vacuity and boundary witnesses:
1. `L_1`-separated centers `(0, 0)` and `(2, 1)` (`distL1 = 3 > 2`, `distLinf = 2 ≤ 2`) have
   disjoint closed `ballL1 1` balls (strictly weaker hypothesis than `IsSeparated`).
2. `2δ`-separated centers `(0, 0)` and `(3, 0)` (`δ = 1`) map injectively under `gridCell 1`, with
   `card_ballLinf 1 = 9`, `cellCoverLinf 0 = {·}`, `mem_cellCoverLinf_of_distL1_le`,
   `mem_cellCoverLinf_iff`, `mem_queryCells_iff`, `card_queryCells_le`, and the negative Euclidean
   `Int.ediv` boundary `gridCell 1 (-1, -1) = (-1, -1)`. -/
private example :
    let ptsL1 : Fin 2 → Fin 2 → ℤ := fun i j ↦ if i = 0 then 0 else if j = 0 then 2 else 1
    let ptsLinf : Fin 2 → Fin 2 → ℤ := fun i j ↦ if i = 0 then 0 else if j = 0 then 3 else 0
    distLinf (ptsL1 0) (ptsL1 1) = 2 ∧
    2 < distL1 (ptsL1 0) (ptsL1 1) ∧
    Disjoint (ballL1 1 (ptsL1 0)) (ballL1 1 (ptsL1 1)) ∧
    ptsL1 0 ∈ ballLinf 1 (ptsL1 0) ∧
    (ballLinf 1 (ptsL1 0)).card = 9 ∧
    IsSeparated 1 ptsLinf ∧
    Function.Injective (fun i ↦ gridCell 1 (ptsLinf i)) ∧
    gridCell 1 (fun _ : Fin 2 ↦ (0 : ℤ)) ∈
      cellCoverLinf 1 (fun j : Fin 2 ↦ if j = 0 then 1 else 0) ∧
    gridCell 1 (fun _ : Fin 2 ↦ (-1 : ℤ)) = (fun _ : Fin 2 ↦ (-1 : ℤ)) ∧
    gridCell 1 (fun _ : Fin 2 ↦ (-1 : ℤ)) ∈ queryCells 1 ptsLinf ∧
    cellCoverLinf 0 (ptsLinf 1) = {ptsLinf 1} ∧
    (queryCells 1 ptsLinf).card ≤ 2 * 2 ^ 2 := by
  intro ptsL1 ptsLinf
  have hl1 : ∀ i j : Fin 2, i ≠ j → 2 * 1 < distL1 (ptsL1 i) (ptsL1 j) := by decide
  have hsep : IsSeparated 1 ptsLinf := fun i j hij ↦ by
    revert i j hij
    decide
  have hcover : gridCell 1 (fun _ : Fin 2 ↦ (0 : ℤ)) ∈
      cellCoverLinf 1 (fun j : Fin 2 ↦ if j = 0 then 1 else 0) :=
    mem_cellCoverLinf_of_distL1_le (by decide)
  have hnegCover : gridCell 1 (fun _ : Fin 2 ↦ (-1 : ℤ)) ∈ cellCoverLinf 1 (ptsLinf 0) :=
    mem_cellCoverLinf_iff.mpr fun i ↦ Or.inl (by
      revert i
      decide)
  refine ⟨by decide, by decide, disjoint_ballL1_of_separated hl1 (by decide),
    mem_ballLinf_iff.mpr (by decide), card_ballLinf 1 _, hsep,
    gridCell_injective_of_separated hsep, hcover, by decide,
    mem_queryCells_iff.mpr ⟨0, hnegCover⟩, cellCoverLinf_zero _,
    card_queryCells_le 1 ptsLinf⟩

end Cslib.Crypto.Protocols.StructureAwarePSI
