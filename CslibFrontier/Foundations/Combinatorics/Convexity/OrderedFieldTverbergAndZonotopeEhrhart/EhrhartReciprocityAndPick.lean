/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.LatticeTriangleGeometry

import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.LaplaceDeletionContraction
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shephard–Stanley Zonotope Ehrhart, Ehrhart–Macdonald Reciprocity, and 2D Pick's Theorem

Purely algebraic, zero-`Real` (`assert_not_exists Real`) proofs of the five headline lattice-point
counting theorems for integer zonotopes and 2D lattice polygons:

1. **Shephard–Stanley Zonotope Ehrhart Theorem (`card_zonotopeLatticePts_eq_eval`):** for every
   integer generator family `V : Fin m → Fin d → ℤ` and every `t : ℕ`,
   `|(t · Z(V)) ∩ ℤ^d| = L_{Z(V)}(t) = ∑_I minorGcd(V_I) t^{|I|}`.
2. **Unimodular specialization (`card_zonotopeLatticePts_of_isUnimodular`):** when every linearly
   independent subset has `minorGcd V I = 1`, `|(t · Z(V)) ∩ ℤ^d| = ∑_{I indep} t^{|I|}`.
3. **Ehrhart–Macdonald Reciprocity (`card_zonotopeRelIntLatticePts_reciprocity`):** for every
   `V : Fin m → Fin d → ℤ` and every `t ≥ 1`,
   `|(t · Z(V)°) ∩ ℤ^d| = (-1)^{rank V} L_{Z(V)}(-t)`.
4. **2D Pick's Theorem for full-rank zonogons (`pick_zonogon`):** `2 A t² + 2 = 2 i + b`.
5. **2D Pick's Theorem for nondegenerate lattice triangles (`pick_lattice_triangle`):**
   `|det| + 2 = 2 i + b` with exact boundary count `b = g₁ + g₂ + g₃`.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.IsUnimodularGenerators`: predicate characterizing
  integer generator families whose linearly independent row subsets all have unit minor gcd.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_eq_eval`: Shephard–Stanley
  zonotope Ehrhart polynomial identity.
* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_of_isUnimodular`: unimodular
  zonotope Ehrhart specialization.
* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelIntLatticePts_reciprocity`:
  Ehrhart–Macdonald reciprocity for arbitrary (possibly degenerate or non-unimodular) zonotopes.
* `Cslib.Combinatorics.OrderedFieldConvexity.pick_zonogon`: exact 2D Pick's theorem for full-rank
  integer zonogons.
* `Cslib.Combinatorics.OrderedFieldConvexity.pick_lattice_triangle`: exact 2D Pick's theorem for
  arbitrary nondegenerate lattice triangles.

## Implementation notes

The five primary headline theorems share this single defining module so that the results registry
entry `shephard-stanley-zonotope-ehrhart-reciprocity-pick` records one defining module. Both
`card_zonotopeLatticePts_eq_eval` and `card_zonotopeRelIntLatticePts_reciprocity` proceed by
induction on the generator count `m`, combining `GL(d, ℤ)` reduction
(`exists_unimodular_vec_to_last`), Fourier–Motzkin fiber interval bounds, and Laplace
deletion–contraction.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
* I. G. Macdonald, *Polynomials associated with finite cell-complexes*, J. London Math. Soc. (2)
  4:181–192, 1971 [Macdonald1971].
* G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos Prag 19:311–319, 1899 [Pick1899].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Fiber Decomposition and Base-Case Helpers -/

section FiberInductionHelpers

/-- Exact count of integers in the closed rational interval `[a, b]` (`a ≤ b`). -/
private theorem card_int_Icc_rat (a b : ℚ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := by
  have hle : ⌈a⌉ ≤ ⌊b⌋ + 1 := by
    have h1 : (⌈a⌉ : ℚ) - 1 < a := by linarith [Int.ceil_lt_add_one a]
    have h2 : b < (⌊b⌋ : ℚ) + 1 := Int.lt_floor_add_one b
    have h3 : (⌈a⌉ : ℚ) - 1 < (⌊b⌋ : ℚ) + 1 := lt_of_lt_of_le h1 (le_trans hab h2.le)
    have h4 : (⌈a⌉ : ℤ) - 1 < ⌊b⌋ + 1 := by exact_mod_cast h3
    omega
  rw [Int.card_Icc]
  omega

/-- Exact count of integers in the open rational interval `(a, b)` (`a < b`). -/
private theorem card_int_Ioo_rat (a b : ℚ) (hab : a < b) :
    ((Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)).card : ℤ) = ⌈b⌉ - ⌊a⌋ - 1 := by
  have hle : ⌊a⌋ + 1 ≤ ⌈b⌉ := by
    have h1 : (⌊a⌋ : ℚ) ≤ a := Int.floor_le a
    have h2 : b ≤ (⌈b⌉ : ℚ) := Int.le_ceil b
    have h3 : (⌊a⌋ : ℚ) < (⌈b⌉ : ℚ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hab h2)
    have h4 : ⌊a⌋ < ⌈b⌉ := by exact_mod_cast h3
    omega
  rw [Int.card_Icc]
  omega

/-- Membership in `Finset.Icc ⌈a⌉ ⌊b⌋` characterizes integers in `[a, b]`. -/
private theorem mem_Icc_ceil_floor_iff (a b : ℚ) (n : ℤ) :
    n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ ↔ a ≤ (n : ℚ) ∧ (n : ℚ) ≤ b := by
  simp only [Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Membership in `Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)` characterizes integers in `(a, b)`. -/
private theorem mem_Icc_floor_ceil_open_iff (a b : ℚ) (n : ℤ) :
    n ∈ Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1) ↔ a < (n : ℚ) ∧ (n : ℚ) < b := by
  simp only [Finset.mem_Icc]
  have h1 : ⌊a⌋ + 1 ≤ n ↔ a < (n : ℚ) := by
    rw [← Int.floor_lt]
    omega
  have h2 : n ≤ ⌈b⌉ - 1 ↔ (n : ℚ) < b := by
    rw [← Int.lt_ceil]
    omega
  rw [h1, h2]

private theorem eval_zonotopeEhrhartPoly_fin0 {d : ℕ} (V : Fin 0 → Fin d → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x = 1 := by
  rw [eval_zonotopeEhrhartPoly]
  have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty I
  rw [huniv, Finset.sum_singleton, minorGcd_empty]
  simp

private theorem card_fiber_eq_of_iff_last {d' : ℕ} (S : Finset (Fin (d' + 1) → ℤ))
    (x' : Fin d' → ℤ) (T : Finset ℤ)
    (hfwd : ∀ z ∈ S, (fun j : Fin d' => z j.castSucc) = x' → z (Fin.last d') ∈ T)
    (hbwd : ∀ n ∈ T, Fin.snoc x' n ∈ S) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = T.card := by
  refine Finset.card_bij (fun z _ => z (Fin.last d')) ?_ ?_ ?_
  · intro z hz
    have hzm := Finset.mem_filter.mp hz
    exact hfwd z hzm.left hzm.right
  · intro z₁ hz₁ z₂ hz₂ hlast_eq
    have h1 := (Finset.mem_filter.mp hz₁).right
    have h2 := (Finset.mem_filter.mp hz₂).right
    funext j
    refine Fin.lastCases hlast_eq (fun j' => ?_) j
    exact congrFun (h1.trans h2.symm) j'
  · intro n hn
    refine ⟨Fin.snoc x' n, Finset.mem_filter.mpr ⟨hbwd n hn, ?_⟩, by simp⟩
    funext j'
    simp

private theorem snoc_last_basis_decomp {m d' : ℕ} {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    {lam : Fin (m + 1) → ℚ} {z : Fin (d' + 1) → ℤ}
    (heq : ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (W i j : ℚ)) :
    (∀ j : Fin d', (z j.castSucc : ℚ) =
      ∑ i : Fin m, lam i.castSucc * (W i.castSucc j.castSucc : ℚ)) ∧
    (z (Fin.last d') : ℚ) =
      (∑ i : Fin m, lam i.castSucc * (W i.castSucc (Fin.last d') : ℚ)) +
        lam (Fin.last m) * (g : ℚ) := by
  constructor
  · intro j
    have hj := heq j.castSucc
    rw [Fin.sum_univ_castSucc, hWlast] at hj
    simpa [(Fin.castSucc_lt_last j).ne] using hj
  · have hL := heq (Fin.last d')
    rw [Fin.sum_univ_castSucc, hWlast] at hL
    simpa using hL

private theorem snoc_last_basis_build {m d' : ℕ} {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    {lam' : Fin m → ℚ} {s : ℚ} {x' : Fin d' → ℤ} {n : ℤ}
    (hproj : ∀ j : Fin d', (x' j : ℚ) =
      ∑ i : Fin m, lam' i * (W i.castSucc j.castSucc : ℚ))
    (hlast : (n : ℚ) =
      (∑ i : Fin m, lam' i * (W i.castSucc (Fin.last d') : ℚ)) + s * (g : ℚ)) :
    ∀ j : Fin (d' + 1),
      ((Fin.snoc x' n : Fin (d' + 1) → ℤ) j : ℚ) =
        ∑ i : Fin (m + 1), (Fin.snoc lam' s : Fin (m + 1) → ℚ) i * (W i j : ℚ) := by
  intro j
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, hWlast]
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte]
    exact hlast
  · intro j'
    have hne : j'.castSucc ≠ Fin.last d' := (Fin.castSucc_lt_last j').ne
    simpa [hne] using hproj j'

private theorem snoc_coord_build {m d' : ℕ} {W' : Fin m → Fin (d' + 1) → ℤ}
    {lam : Fin m → ℚ} {x' : Fin d' → ℤ} {n : ℤ}
    (hproj : ∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (W' i j.castSucc : ℚ))
    (hlast : (n : ℚ) = ∑ i : Fin m, lam i * (W' i (Fin.last d') : ℚ)) :
    ∀ j : Fin (d' + 1),
      ((Fin.snoc x' n : Fin (d' + 1) → ℤ) j : ℚ) = ∑ i : Fin m, lam i * (W' i j : ℚ) := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simpa using hlast
  · intro j'
    simpa using hproj j'

private theorem fin0_zonotope_eq_singleton {d : ℕ} (V : Fin 0 → Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) (P : (Fin 0 → ℚ) → Prop) (hP0 : P Fin.elim0)
    (hmem : ∀ z, z ∈ S ↔ ∃ lam : Fin 0 → ℚ, P lam ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin 0, lam i * (V i j : ℚ)) :
    S = {0} := by
  ext z
  rw [hmem z, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, heq⟩
    funext j
    have hj := heq j
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hj
    exact_mod_cast hj
  · rintro rfl
    exact ⟨Fin.elim0, hP0, fun j => by simp⟩

private theorem snoc_zero_zonotope_eq {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hv0 : V (Fin.last m) = 0) (S S' : Finset (Fin d → ℤ)) (Q : ℚ → Prop)
    (s0 : ℚ) (hs0 : Q s0)
    (hmem : ∀ z, z ∈ S ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (V i j : ℚ))
    (hmem' : ∀ z, z ∈ S' ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i.castSucc j : ℚ)) :
    S = S' := by
  ext z
  rw [hmem z, hmem' z]
  constructor
  · rintro ⟨lam, hlam, heq⟩
    refine ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc, fun j => ?_⟩
    have hj := heq j
    rw [Fin.sum_univ_castSucc, hv0] at hj
    simpa using hj
  · rintro ⟨lam', hlam', heq⟩
    refine ⟨Fin.snoc lam' s0, fun i => ?_, fun j => ?_⟩
    · refine Fin.lastCases (by simpa using hs0) (fun i' => by simpa using hlam' i') i
    · rw [Fin.sum_univ_castSucc, hv0]
      simp [Fin.snoc_castSucc, Fin.snoc_last, heq j]

private theorem zonotope_proj_maps_of_last_basis {m d' : ℕ}
    {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (S_W S_W' : Finset (Fin (d' + 1) → ℤ)) (S_pi : Finset (Fin d' → ℤ)) (Q : ℚ → Prop)
    (hW : ∀ z, z ∈ S_W ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (W i j : ℚ))
    (hW' : ∀ z, z ∈ S_W' ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin m, lam i * (W i.castSucc j : ℚ))
    (hpi : ∀ x', x' ∈ S_pi ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (W i.castSucc j.castSucc : ℚ)) :
    (∀ z ∈ S_W, (fun j : Fin d' => z j.castSucc) ∈ S_pi) ∧
    (∀ z ∈ S_W', (fun j : Fin d' => z j.castSucc) ∈ S_pi) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := (hW z).mp hz
    exact (hpi _).mpr ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc,
      (snoc_last_basis_decomp hWlast heq).left⟩
  · obtain ⟨lam, hlam, heq⟩ := (hW' z).mp hz
    exact (hpi _).mpr ⟨lam, hlam, fun j => heq j.castSucc⟩

/-- Generic cardinality identification of a zonotope lattice-point fiber with a 1D integer
interval `Finset.Icc lo hi`. -/
private theorem card_zonotope_fiber_eq_Icc {m d' : ℕ} (W' : Fin m → Fin (d' + 1) → ℤ)
    (S : Finset (Fin (d' + 1) → ℤ)) (Q : ℚ → Prop)
    (hS : ∀ z, z ∈ S ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j, (z j : ℚ) = ∑ i, lam i * (W' i j : ℚ))
    (x' : Fin d' → ℤ) (lo hi : ℤ)
    (hIcc : ∀ n : ℤ, n ∈ Finset.Icc lo hi ↔
      ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (W' i j.castSucc : ℚ)) ∧
        (n : ℚ) = ∑ i, lam i * (W' i (Fin.last d') : ℚ)) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = (Finset.Icc lo hi).card := by
  refine card_fiber_eq_of_iff_last S x' (Finset.Icc lo hi) (fun z hz hπ => ?_) (fun n hn => ?_)
  · obtain ⟨lam, hlam, heq⟩ := (hS z).mp hz
    refine (hIcc _).mpr ⟨lam, hlam, fun j => ?_, heq (Fin.last d')⟩
    rw [← hπ]
    exact heq j.castSucc
  · obtain ⟨lam, hlam, hproj, hlast⟩ := (hIcc n).mp hn
    exact (hS _).mpr ⟨lam, hlam, snoc_coord_build hproj hlast⟩

/-- Generic cardinality identification of a snoc-extended zonotope fiber along `g · e_{d'}`
via the 1D Minkowski sum of the projected fiber predicate `P_y` with the scaling predicate `Q`. -/
private theorem card_zonotope_snoc_fiber_eq_Icc {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (S : Finset (Fin (d' + 1) → ℤ)) (Q : ℚ → Prop)
    (hS : ∀ z, z ∈ S ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j, (z j : ℚ) = ∑ i, lam i * (W i j : ℚ))
    (x' : Fin d' → ℤ) (P_y : ℚ → Prop)
    (hfib : ∀ y : ℚ, P_y y ↔ ∃ lam' : Fin m → ℚ, (∀ i, Q (lam' i)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam' i * (W i.castSucc j.castSucc : ℚ)) ∧
      y = ∑ i, lam' i * (W i.castSucc (Fin.last d') : ℚ))
    (lo hi : ℤ)
    (hIcc : ∀ n : ℤ, n ∈ Finset.Icc lo hi ↔
      ∃ y s : ℚ, P_y y ∧ Q s ∧ (n : ℚ) = y + s * (g : ℚ)) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = (Finset.Icc lo hi).card := by
  refine card_fiber_eq_of_iff_last S x' (Finset.Icc lo hi) (fun z hz hπ => ?_) (fun n hn => ?_)
  · obtain ⟨lam, hlam, heq⟩ := (hS z).mp hz
    obtain ⟨hproj, hlast⟩ := snoc_last_basis_decomp hWlast heq
    let y := ∑ i : Fin m, lam i.castSucc * (W i.castSucc (Fin.last d') : ℚ)
    have hy : P_y y := by
      refine (hfib y).mpr ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc, fun j => ?_, rfl⟩
      rw [← hπ]
      exact hproj j
    exact (hIcc _).mpr ⟨y, lam (Fin.last m), hy, hlam (Fin.last m), hlast⟩
  · obtain ⟨y, s, hy, hs, hns⟩ := (hIcc n).mp hn
    obtain ⟨lam', hlam', hproj, hy_eq⟩ := (hfib y).mp hy
    refine (hS _).mpr ⟨Fin.snoc lam' s, fun i =>
      Fin.lastCases (by simpa using hs) (fun i' => by simpa using hlam' i') i,
      snoc_last_basis_build hWlast hproj (by rwa [← hy_eq])⟩

end FiberInductionHelpers

/-! ### Shephard–Stanley Zonotope Ehrhart Theorem and Unimodular Specialization -/

section ClosedEhrhart

/-- Closed zonotope fiber-extension count along a last basis generator `g · e_{d'}`: every fiber
over `x' ∈ Z(πW', t)` gains exactly `t * g` integer points. -/
private theorem card_zonotopeLatticePts_fiber_add {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (x' : Fin d' → ℤ) (hx' : x' ∈ zonotopeLatticePts (fun i j => W i.castSucc j.castSucc) t) :
    (((zonotopeLatticePts W t).filter fun z => (fun j : Fin d' => z j.castSucc) = x').card : ℤ) =
      (((zonotopeLatticePts (fun i => W i.castSucc) t).filter fun z =>
        (fun j : Fin d' => z j.castSucc) = x').card : ℤ) + (t : ℤ) * (g : ℤ) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  let π : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ) := fun z j => z j.castSucc
  let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  have hx'_in := (mem_zonotopeLatticePts_iff πW' t x').left.mp hx'
  obtain ⟨a, b, hab, hfib⟩ := exists_zonotope_fiber_closed_bounds W' t x' hx'_in
  have hfibW' : ((zonotopeLatticePts W' t).filter fun z => π z = x').card =
      (Finset.Icc ⌈a⌉ ⌊b⌋).card :=
    card_zonotope_fiber_eq_Icc W' _ (fun r => 0 ≤ r ∧ r ≤ (t : ℚ))
      (fun z => (mem_zonotopeLatticePts_iff W' t z).left) x' _ _
      (fun n => (mem_Icc_ceil_floor_iff a b n).trans (hfib n).symm)
  -- The extended fiber over `x'` is `[a, b] + [0, t * g] = [a, b + t * g]`.
  have hfibW : ((zonotopeLatticePts W t).filter fun z => π z = x').card =
      (Finset.Icc ⌈a⌉ ⌊b + ((t * g : ℕ) : ℚ)⌋).card := by
    refine card_zonotope_snoc_fiber_eq_Icc W hWlast _ (fun r => 0 ≤ r ∧ r ≤ (t : ℚ))
      (fun z => (mem_zonotopeLatticePts_iff W t z).left) x' (fun y => a ≤ y ∧ y ≤ b)
      (fun y => (hfib y).symm) _ _ fun n => ?_
    rw [mem_Icc_ceil_floor_iff]
    constructor
    · rintro ⟨hlo, hhi⟩
      let y : ℚ := min b (n : ℚ)
      let s : ℚ := ((n : ℚ) - y) / (g : ℚ)
      refine ⟨y, s, ⟨le_min hab hlo, min_le_left _ _⟩,
        ⟨div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hgQ.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hgQ]
        rcases le_total b (n : ℚ) with hbn | hnb
        · have hyb : y = b := min_eq_left hbn
          cast_linarith [hhi, hyb]
        · have hyn : y = (n : ℚ) := min_eq_right hnb
          rw [hyn, sub_self]
          positivity
      · rw [div_mul_cancel₀ _ hgQ.ne']
        ring
    · rintro ⟨y, s, ⟨hya, hyb⟩, ⟨hs0, hst⟩, hns⟩
      rw [hns]
      refine ⟨by nlinarith [hya, hs0, hgQ], ?_⟩
      cast_nlinarith [hyb, hst, hgQ]
  rw [hfibW, hfibW']
  have hab' : a ≤ b + ((t * g : ℕ) : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) (t * g)]
  rw [card_int_Icc_rat a (b + ((t * g : ℕ) : ℚ)) hab', card_int_Icc_rat a b hab]
  have hfl : ⌊b + ((t * g : ℕ) : ℚ)⌋ = ⌊b⌋ + ((t * g : ℕ) : ℤ) := by
    simpa using Int.floor_add_intCast b ((t * g : ℕ) : ℤ)
  rw [hfl]
  push_cast
  ring

/-- Shephard (1974)–Stanley [Stanley1991] Zonotope Ehrhart Theorem for every integer generator
matrix `V : Fin m → Fin d → ℤ` and every `t : ℕ`. -/
theorem card_zonotopeLatticePts_eq_eval {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    ((zonotopeLatticePts V t).card : ℤ) = (zonotopeEhrhartPoly V).eval (t : ℤ) := by
  induction m generalizing d with
  | zero =>
    have hpts : zonotopeLatticePts V t = {0} :=
      fin0_zonotope_eq_singleton V _ (fun lam => ∀ i, 0 ≤ lam i ∧ lam i ≤ (t : ℚ))
        (fun i => i.elim0) fun z => (mem_zonotopeLatticePts_iff V t z).left
    rw [hpts, Finset.card_singleton, Nat.cast_one, eval_zonotopeEhrhartPoly_fin0]
  | succ m ih =>
    by_cases hv0 : V (Fin.last m) = 0
    · let V' : Fin m → Fin d → ℤ := fun i => V i.castSucc
      have hpts : zonotopeLatticePts V t = zonotopeLatticePts V' t :=
        snoc_zero_zonotope_eq V hv0 _ _ (fun r => 0 ≤ r ∧ r ≤ (t : ℚ)) 0
          ⟨le_rfl, Nat.cast_nonneg t⟩
          (fun z => (mem_zonotopeLatticePts_iff V t z).left)
          (fun z => (mem_zonotopeLatticePts_iff V' t z).left)
      rw [hpts, zonotopeEhrhartPoly_snoc_zero V hv0]
      exact ih V'
    · cases d with
      | zero => exact (hv0 (funext fun j => j.elim0)).elim
      | succ d' =>
        -- Map the last generator to `g · e_{d'}` and sum fiber extensions over `Z(πW', t)`.
        obtain ⟨U, Uinv, g, _, hUinvU, hg_pos, hUv⟩ :=
          exists_unimodular_vec_to_last (V (Fin.last m)) hv0
        let W := applyMat U V
        rw [← card_zonotopeLatticePts_applyMat hUinvU V t,
          ← zonotopeEhrhartPoly_applyMat hUinvU V]
        let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
        let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
        obtain ⟨hmapsW, hmapsW'⟩ := zonotope_proj_maps_of_last_basis hUv
          (zonotopeLatticePts W t) (zonotopeLatticePts W' t) (zonotopeLatticePts πW' t)
          (fun r => 0 ≤ r ∧ r ≤ (t : ℚ))
          (fun z => (mem_zonotopeLatticePts_iff W t z).left)
          (fun z => (mem_zonotopeLatticePts_iff W' t z).left)
          (fun x' => (mem_zonotopeLatticePts_iff πW' t x').left)
        have hcount : ((zonotopeLatticePts W t).card : ℤ) =
            ((zonotopeLatticePts W' t).card : ℤ) +
              (g : ℤ) * (t : ℤ) * ((zonotopeLatticePts πW' t).card : ℤ) := by
          rw [Finset.card_eq_sum_card_fiberwise hmapsW, Finset.card_eq_sum_card_fiberwise hmapsW',
            Nat.cast_sum, Nat.cast_sum,
            Finset.sum_congr rfl fun x' hx' =>
              card_zonotopeLatticePts_fiber_add W hg_pos hUv x' hx',
            Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hcount, ih W', ih πW', zonotopeEhrhartPoly_snoc_last_basis W g hUv]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring

/-- Unimodularity predicate on integer generator families `V : Fin m → Fin d → ℤ`. -/
@[expose] def IsUnimodularGenerators {m d : ℕ} (V : Fin m → Fin d → ℤ) : Prop :=
  ∀ I : Finset (Fin m),
    LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) → minorGcd V I = 1

/-- Unimodular zonotope Ehrhart specialization: `|(t · Z(V)) ∩ ℤ^d| = ∑_{I indep} t^{|I|}`. -/
theorem card_zonotopeLatticePts_of_isUnimodular {m d : ℕ} {V : Fin m → Fin d → ℤ}
    (hu : IsUnimodularGenerators V) (t : ℕ) {S : Finset (Finset (Fin m))}
    (hS : ∀ I : Finset (Fin m), I ∈ S ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ))) :
    (zonotopeLatticePts V t).card = ∑ I ∈ S, t ^ I.card := by
  have hZ : ((zonotopeLatticePts V t).card : ℤ) = ((∑ I ∈ S, t ^ I.card : ℕ) : ℤ) := by
    rw [card_zonotopeLatticePts_eq_eval V t, eval_zonotopeEhrhartPoly, Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun I hI => ?_
      have hli := (hS I).mp hI
      rw [hu I hli]
      simp
    · intro I _ hInotS
      have hnotli : ¬ LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) :=
        fun h => hInotS ((hS I).mpr h)
      have h0 : minorGcd V I = 0 := by
        by_contra hne
        exact hnotli ((minorGcd_ne_zero_iff_linearIndependent V I).mp hne)
      rw [h0]
      simp
  exact_mod_cast hZ

end ClosedEhrhart

/-! ### Ehrhart–Macdonald Reciprocity -/

section EhrhartReciprocity

/-- Open-interval integer count shifted by a positive integer `t * g`:
`|(a, b + t * g) ∩ ℤ| = ⌈b⌉ - ⌊a⌋ - 1 + t * g`. -/
private theorem card_int_Ioo_add_natMul (a b : ℚ) {t g : ℕ} (ht : 1 ≤ t) (hg : 0 < g)
    (hab : a ≤ b) :
    ((Finset.Icc (⌊a⌋ + 1) (⌈b + ((t * g : ℕ) : ℚ)⌉ - 1)).card : ℤ) =
      ⌈b⌉ - ⌊a⌋ - 1 + (t : ℤ) * (g : ℤ) := by
  have htgQ : (0 : ℚ) < ((t * g : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hg)
  rw [card_int_Ioo_rat a (b + ((t * g : ℕ) : ℚ)) (by linarith)]
  have hcl : ⌈b + ((t * g : ℕ) : ℚ)⌉ = ⌈b⌉ + ((t * g : ℕ) : ℤ) := by
    simpa using Int.ceil_add_intCast b ((t * g : ℕ) : ℤ)
  rw [hcl]
  push_cast
  ring

/-- Non-coloop relative-interior fiber count along a last basis generator `g · e_{d'}`:
every fiber over `x' ∈ (t · Z(πW'))°` gains `t * g` lattice points. -/
private theorem card_zonotopeRelInt_fiber_noncoloop {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (ht : 1 ≤ t) (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (W i.castSucc j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (W i.castSucc (Fin.last d') : ℚ) ≠ 0)
    (x' : Fin d' → ℤ)
    (hx' : x' ∈ zonotopeRelIntLatticePts (fun i j => W i.castSucc j.castSucc) t) :
    (((zonotopeRelIntLatticePts W t).filter fun z =>
      (fun j : Fin d' => z j.castSucc) = x').card : ℤ) =
      (((zonotopeRelIntLatticePts (fun i => W i.castSucc) t).filter fun z =>
        (fun j : Fin d' => z j.castSucc) = x').card : ℤ) + (t : ℤ) * (g : ℤ) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  let π : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ) := fun z j => z j.castSucc
  let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  have htgQ : (0 : ℚ) < ((t * g : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hg_pos)
  have hx'_in := (mem_zonotopeLatticePts_iff πW' t x').right.mp hx'
  obtain ⟨a, b, hab, hfib⟩ := exists_zonotope_fiber_open_bounds_noncoloop W' t x' hx'_in hnc
  have hfibW' : ((zonotopeRelIntLatticePts W' t).filter fun z => π z = x').card =
      (Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)).card :=
    card_zonotope_fiber_eq_Icc W' _ (fun r => 0 < r ∧ r < (t : ℚ))
      (fun z => (mem_zonotopeLatticePts_iff W' t z).right) x' _ _
      (fun n => (mem_Icc_floor_ceil_open_iff a b n).trans (hfib n).symm)
  -- The extended relative-interior fiber is `(a, b) + (0, t * g) = (a, b + t * g)`.
  have hfibW : ((zonotopeRelIntLatticePts W t).filter fun z => π z = x').card =
      (Finset.Icc (⌊a⌋ + 1) (⌈b + ((t * g : ℕ) : ℚ)⌉ - 1)).card := by
    refine card_zonotope_snoc_fiber_eq_Icc W hWlast _ (fun r => 0 < r ∧ r < (t : ℚ))
      (fun z => (mem_zonotopeLatticePts_iff W t z).right) x' (fun y => a < y ∧ y < b)
      (fun y => (hfib y).symm) _ _ fun n => ?_
    rw [mem_Icc_floor_ceil_open_iff]
    constructor
    · rintro ⟨hlo, hhi⟩
      let lo := max a ((n : ℚ) - ((t * g : ℕ) : ℚ))
      let hi := min b (n : ℚ)
      have hlo_lt_hi : lo < hi := by
        dsimp only [lo, hi]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨hab, hlo⟩, ⟨by linarith, by linarith⟩⟩
      let y := (lo + hi) / 2
      let s : ℚ := ((n : ℚ) - y) / (g : ℚ)
      have hle_a : a ≤ lo := le_max_left a _
      have hle_b : hi ≤ b := min_le_left b _
      have hle_n : hi ≤ (n : ℚ) := min_le_right b _
      have hle_tg : (n : ℚ) - ((t * g : ℕ) : ℚ) ≤ lo := le_max_right a _
      have hy_lo : lo < y := by
        dsimp only [y]
        linarith
      have hy_hi : y < hi := by
        dsimp only [y]
        linarith
      refine ⟨y, s, ⟨by linarith, by linarith⟩, ⟨div_pos (by linarith) hgQ, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hgQ]
        have h2 : (n : ℚ) - ((t * g : ℕ) : ℚ) < y := by linarith
        cast_linarith [h2]
      · rw [div_mul_cancel₀ _ hgQ.ne']
        ring
    · rintro ⟨y, s, ⟨hya, hyb⟩, ⟨hs0, hst⟩, hns⟩
      rw [hns]
      refine ⟨by nlinarith [hya, hs0, hgQ], ?_⟩
      cast_nlinarith [hyb, hst, hgQ]
  rw [hfibW, hfibW', card_int_Ioo_add_natMul a b ht hg_pos hab.le, card_int_Ioo_rat a b hab]

/-- Coloop relative-interior fiber count along a last basis generator `g · e_{d'}`:
each projected fiber collapses to a single rational point `r`, so
`|(W° fiber)| = t * g - |(W'° fiber)|`. -/
private theorem card_zonotopeRelInt_fiber_coloop {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (ht : 1 ≤ t) (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (hcol : ¬ ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (W i.castSucc j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (W i.castSucc (Fin.last d') : ℚ) ≠ 0)
    (x' : Fin d' → ℤ)
    (hx' : x' ∈ zonotopeRelIntLatticePts (fun i j => W i.castSucc j.castSucc) t) :
    (((zonotopeRelIntLatticePts W t).filter fun z =>
      (fun j : Fin d' => z j.castSucc) = x').card : ℤ) =
      (t : ℤ) * (g : ℤ) -
        (((zonotopeRelIntLatticePts (fun i => W i.castSucc) t).filter fun z =>
          (fun j : Fin d' => z j.castSucc) = x').card : ℤ) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  let π : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ) := fun z j => z j.castSucc
  let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  obtain ⟨lam₀, hlam₀, hproj₀⟩ := (mem_zonotopeLatticePts_iff πW' t x').right.mp hx'
  let r : ℚ := ∑ i : Fin m, lam₀ i * (W' i (Fin.last d') : ℚ)
  -- In the coloop case, the last coordinate over `x'` is uniquely determined as `r`.
  have huniq : ∀ lam : Fin m → ℚ,
      (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (W' i j.castSucc : ℚ)) →
      ∑ i, lam i * (W' i (Fin.last d') : ℚ) = r := fun lam hproj => by
    by_contra hne
    apply hcol
    refine ⟨fun i => lam i - lam₀ i, fun j => ?_, ?_⟩
    · simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h0 : (x' j : ℚ) = ∑ i, lam₀ i * (W' i j.castSucc : ℚ) := hproj₀ j
      rw [← hproj j, ← h0, sub_self]
    · simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_ne_zero.mpr hne
  have hfib_r : ∀ y : ℚ, y = r ↔ ∃ lam' : Fin m → ℚ, (∀ i, 0 < lam' i ∧ lam' i < (t : ℚ)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam' i * (W i.castSucc j.castSucc : ℚ)) ∧
      y = ∑ i, lam' i * (W i.castSucc (Fin.last d') : ℚ) := fun y =>
    ⟨fun hy => ⟨lam₀, hlam₀, hproj₀, hy⟩, fun ⟨lam, _, hproj, hy⟩ => hy.trans (huniq lam hproj)⟩
  have hfibW' : ((zonotopeRelIntLatticePts W' t).filter fun z => π z = x').card =
      (Finset.Icc ⌈r⌉ ⌊r⌋).card :=
    card_zonotope_fiber_eq_Icc W' _ (fun q => 0 < q ∧ q < (t : ℚ))
      (fun z => (mem_zonotopeLatticePts_iff W' t z).right) x' _ _
      (fun n => (mem_Icc_ceil_floor_iff r r n).trans
        ⟨fun h => (hfib_r n).mp (le_antisymm h.right h.left), fun h => by
          have heq := (hfib_r n).mpr h
          exact ⟨heq.ge, heq.le⟩⟩)
  have hfibW : ((zonotopeRelIntLatticePts W t).filter fun z => π z = x').card =
      (Finset.Icc (⌊r⌋ + 1) (⌈r + ((t * g : ℕ) : ℚ)⌉ - 1)).card := by
    refine card_zonotope_snoc_fiber_eq_Icc W hWlast _ (fun q => 0 < q ∧ q < (t : ℚ))
      (fun z => (mem_zonotopeLatticePts_iff W t z).right) x' (fun y => y = r) hfib_r _ _ fun n => ?_
    rw [mem_Icc_floor_ceil_open_iff]
    constructor
    · rintro ⟨hlo, hhi⟩
      let s : ℚ := ((n : ℚ) - r) / (g : ℚ)
      refine ⟨r, s, rfl, ⟨div_pos (sub_pos.mpr hlo) hgQ, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hgQ]
        cast_linarith [hhi]
      · rw [div_mul_cancel₀ _ hgQ.ne']
        ring
    · rintro ⟨y, s, rfl, ⟨hs0, hst⟩, hns⟩
      rw [hns]
      refine ⟨by nlinarith [hs0, hgQ], ?_⟩
      cast_nlinarith [hst, hgQ]
  rw [hfibW, hfibW', card_int_Ioo_add_natMul r r ht hg_pos le_rfl, card_int_Icc_rat r r le_rfl]
  ring

/-- Inductive step of Ehrhart–Macdonald reciprocity after unimodular reduction of the last generator
to `g · e_{d'}`. -/
private theorem card_zonotopeRelInt_reciprocity_last_basis {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (ht : 1 ≤ t) (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (ihW' : ((zonotopeRelIntLatticePts (fun i => W i.castSucc) t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank (fun i => W i.castSucc) *
        (zonotopeEhrhartPoly (fun i => W i.castSucc)).eval (-(t : ℤ)))
    (ihπW' : ((zonotopeRelIntLatticePts (fun i j => W i.castSucc j.castSucc) t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank (fun i j => W i.castSucc j.castSucc) *
        (zonotopeEhrhartPoly (fun i j => W i.castSucc j.castSucc)).eval (-(t : ℤ))) :
    ((zonotopeRelIntLatticePts W t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank W * (zonotopeEhrhartPoly W).eval (-(t : ℤ)) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
  obtain ⟨hmapsW, hmapsW'⟩ := zonotope_proj_maps_of_last_basis hWlast
    (zonotopeRelIntLatticePts W t) (zonotopeRelIntLatticePts W' t)
    (zonotopeRelIntLatticePts πW' t) (fun r => 0 < r ∧ r < (t : ℚ))
    (fun z => (mem_zonotopeLatticePts_iff W t z).right)
    (fun z => (mem_zonotopeLatticePts_iff W' t z).right)
    (fun x' => (mem_zonotopeLatticePts_iff πW' t x').right)
  have hrk_cases := generatorRank_snoc_last_basis_cases W g hg_pos hWlast
  by_cases hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (W' i j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (W' i (Fin.last d') : ℚ) ≠ 0
  · -- Non-coloop branch: fiber counts add `+ g * t` and `rank V = rank V' = rank πV' + 1`.
    have hrk := hrk_cases.left hnc
    have hcount : ((zonotopeRelIntLatticePts W t).card : ℤ) =
        ((zonotopeRelIntLatticePts W' t).card : ℤ) +
          (g : ℤ) * (t : ℤ) * ((zonotopeRelIntLatticePts πW' t).card : ℤ) := by
      rw [Finset.card_eq_sum_card_fiberwise hmapsW, Finset.card_eq_sum_card_fiberwise hmapsW',
        Nat.cast_sum, Nat.cast_sum,
        Finset.sum_congr rfl fun x' hx' =>
          card_zonotopeRelInt_fiber_noncoloop W ht hg_pos hWlast hnc x' hx',
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcount, ihW', ihπW', zonotopeEhrhartPoly_snoc_last_basis W g hWlast, hrk.left, hrk.right,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_succ]
    ring
  · -- Coloop branch: fibers give `g * t - |W'°|` with `rank V = rank V' + 1`, `rank V' = rank πV'`.
    have hrk := hrk_cases.right hnc
    have hcount : ((zonotopeRelIntLatticePts W t).card : ℤ) =
        (g : ℤ) * (t : ℤ) * ((zonotopeRelIntLatticePts πW' t).card : ℤ) -
          ((zonotopeRelIntLatticePts W' t).card : ℤ) := by
      rw [Finset.card_eq_sum_card_fiberwise hmapsW, Finset.card_eq_sum_card_fiberwise hmapsW',
        Nat.cast_sum, Nat.cast_sum,
        Finset.sum_congr rfl fun x' hx' =>
          card_zonotopeRelInt_fiber_coloop W ht hg_pos hWlast hnc x' hx',
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcount, ihW', ihπW', zonotopeEhrhartPoly_snoc_last_basis W g hWlast, hrk.left, hrk.right,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_succ]
    ring

/-- Zonotope Ehrhart–Macdonald Reciprocity (Macdonald 1971) for every `V : Fin m → Fin d → ℤ`
and every `t ≥ 1`. -/
theorem card_zonotopeRelIntLatticePts_reciprocity {m d : ℕ} (V : Fin m → Fin d → ℤ)
    {t : ℕ} (ht : 1 ≤ t) :
    ((zonotopeRelIntLatticePts V t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank V * (zonotopeEhrhartPoly V).eval (-(t : ℤ)) := by
  induction m generalizing d with
  | zero =>
    have hpts : zonotopeRelIntLatticePts V t = {0} :=
      fin0_zonotope_eq_singleton V _ (fun lam => ∀ i, 0 < lam i ∧ lam i < (t : ℚ))
        (fun i => i.elim0) fun z => (mem_zonotopeLatticePts_iff V t z).right
    have hrk : generatorRank V = 0 := by
      obtain ⟨_, _, I, _, hIcard⟩ := generatorRank_spec V
      rw [← hIcard, Finset.eq_empty_of_isEmpty I, Finset.card_empty]
    rw [hpts, Finset.card_singleton, Nat.cast_one, hrk, pow_zero, one_mul,
      eval_zonotopeEhrhartPoly_fin0]
  | succ m ih =>
    by_cases hv0 : V (Fin.last m) = 0
    · let V' : Fin m → Fin d → ℤ := fun i => V i.castSucc
      have htQ : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
      have hpts : zonotopeRelIntLatticePts V t = zonotopeRelIntLatticePts V' t :=
        snoc_zero_zonotope_eq V hv0 _ _ (fun r => 0 < r ∧ r < (t : ℚ)) (1 / 2 : ℚ)
          ⟨by norm_num, by linarith⟩
          (fun z => (mem_zonotopeLatticePts_iff V t z).right)
          (fun z => (mem_zonotopeLatticePts_iff V' t z).right)
      rw [hpts, generatorRank_snoc_zero V hv0, zonotopeEhrhartPoly_snoc_zero V hv0]
      exact ih V'
    · cases d with
      | zero => exact (hv0 (funext fun j => j.elim0)).elim
      | succ d' =>
        obtain ⟨U, Uinv, g, _, hUinvU, hg_pos, hUv⟩ :=
          exists_unimodular_vec_to_last (V (Fin.last m)) hv0
        rw [← card_zonotopeRelIntLatticePts_applyMat hUinvU V t,
          ← generatorRank_applyMat hUinvU V,
          ← zonotopeEhrhartPoly_applyMat hUinvU V]
        exact card_zonotopeRelInt_reciprocity_last_basis (applyMat U V) ht hg_pos hUv
          (ih (fun i => applyMat U V i.castSucc))
          (ih (fun i j => applyMat U V i.castSucc j.castSucc))

end EhrhartReciprocity

/-! ### 2D Pick's Theorem for Full-Rank Zonogons and Nondegenerate Lattice Triangles -/

section PickTheorems

/-- Exact 2D Pick's Theorem for all full-rank integer zonogons (`2 A t² + 2 = 2 i + b`). -/
theorem pick_zonogon {m : ℕ} (V : Fin m → Fin 2 → ℤ) (hrk : generatorRank V = 2)
    {t : ℕ} (ht : 1 ≤ t) :
    (zonotopeLatticePts V t).card - (zonotopeRelIntLatticePts V t).card =
      2 * t * zonogonPerim V ∧
    2 * zonogonArea V * t ^ 2 + 2 =
      2 * (zonotopeRelIntLatticePts V t).card +
        ((zonotopeLatticePts V t).card - (zonotopeRelIntLatticePts V t).card) := by
  let area := zonogonArea V
  let perim := zonogonPerim V
  let iCnt := (zonotopeRelIntLatticePts V t).card
  let bCnt := (zonotopeLatticePts V t).card - iCnt
  have hcl : ((zonotopeLatticePts V t).card : ℤ) =
      1 + (perim : ℤ) * (t : ℤ) + (area : ℤ) * (t : ℤ) ^ 2 := by
    rw [card_zonotopeLatticePts_eq_eval V t, eval_zonotopeEhrhartPoly_dim2 V (t : ℤ)]
  have hop : (iCnt : ℤ) = 1 - (perim : ℤ) * (t : ℤ) + (area : ℤ) * (t : ℤ) ^ 2 := by
    dsimp only [iCnt]
    rw [card_zonotopeRelIntLatticePts_reciprocity V ht, hrk,
      eval_zonotopeEhrhartPoly_dim2 V (-(t : ℤ))]
    ring
  have hsub : zonotopeRelIntLatticePts V t ⊆ zonotopeLatticePts V t := fun z hz => by
    rw [(mem_zonotopeLatticePts_iff V t z).right] at hz
    rw [(mem_zonotopeLatticePts_iff V t z).left]
    obtain ⟨lam, hlam, heq⟩ := hz
    exact ⟨lam, fun i => ⟨(hlam i).left.le, (hlam i).right.le⟩, heq⟩
  have hbZ : (bCnt : ℤ) = ((zonotopeLatticePts V t).card : ℤ) - (iCnt : ℤ) :=
    Int.ofNat_sub (Finset.card_le_card hsub)
  constructor
  · have h1 : (bCnt : ℤ) = ((2 * t * perim : ℕ) : ℤ) := by
      rw [hbZ, hcl, hop]
      push_cast
      ring
    exact_mod_cast h1
  · have h2 : ((2 * area * t ^ 2 + 2 : ℕ) : ℤ) = ((2 * iCnt + bCnt : ℕ) : ℤ) := by
      push_cast
      rw [hbZ, hcl, hop]
      ring
    exact_mod_cast h2

/-- Exact 2D Pick's Theorem (Pick 1899) for every nondegenerate lattice triangle
`conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
theorem pick_lattice_triangle (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (triangleBdryPts p₀ p₁ p₂).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) +
        (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) ∧
    ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs + 2 =
      2 * (triangleIntPts p₀ p₁ p₂).card + (triangleBdryPts p₀ p₁ p₂).card := by
  -- Apply `pick_zonogon` to the fundamental parallelogram spanned by `p₁ - p₀` and `p₂ - p₀`.
  let V : Fin 2 → Fin 2 → ℤ := ![p₁ - p₀, p₂ - p₀]
  have hV_det : V 0 0 * V 1 1 - V 0 1 * V 1 0 =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := rfl
  have hrk : generatorRank V = 2 := by
    have huniv_eq : (univ : Finset (Fin 2)) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    have hmg : minorGcd V univ ≠ 0 := by
      rw [huniv_eq, minorGcd_pair_fin2 V (by decide : (0 : Fin 2) < 1), hV_det]
      exact Int.natAbs_ne_zero.mpr hdet
    have hli := (minorGcd_ne_zero_iff_linearIndependent V univ).mp hmg
    obtain ⟨hle, hmax, _⟩ := generatorRank_spec V
    have hge := hmax univ hli
    simp only [Finset.card_univ, Fintype.card_fin] at hge
    omega
  have hzon := pick_zonogon V hrk (t := 1) le_rfl
  have harea : zonogonArea V =
      ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs := by
    have hfilt : univ.filter (fun p : Fin 2 × Fin 2 => p.fst < p.snd) = {(0, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    unfold zonogonArea
    rw [hfilt, Finset.sum_singleton, hV_det]
  have hperim : zonogonPerim V =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) := by
    unfold zonogonPerim
    rw [Fin.sum_univ_two]
    rfl
  have hZ_b : (zonotopeLatticePts V 1).card - (zonotopeRelIntLatticePts V 1).card =
      2 * ((p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1)) := by
    have h1 := hzon.left
    rw [hperim] at h1
    simpa using h1
  have hZ_pick : 2 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs + 2 =
      2 * (zonotopeRelIntLatticePts V 1).card +
        ((zonotopeLatticePts V 1).card - (zonotopeRelIntLatticePts V 1).card) := by
    have h2 := hzon.right
    rw [harea] at h2
    simpa using h2
  -- Split the parallelogram interior along `p₁ ↔ p₂` and substitute the triangle counts.
  have hZint_eq : (zonotopeRelIntLatticePts V 1).card =
      2 * (triangleIntPts p₀ p₁ p₂).card + ((p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) - 1) :=
    card_zonotopeRelInt_parallelogram_eq p₀ p₁ p₂ hdet
  have hB_card := card_triangleBdryPts_eq p₀ p₁ p₂ hdet
  have hg₃_pos : 0 < (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
    by_contra h0
    have hgcd0 : (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) = 0 := by omega
    have hpair := Int.gcd_eq_zero_iff.mp hgcd0
    have h00 : p₂ 0 = p₁ 0 := sub_eq_zero.mp hpair.left
    have h01 : p₂ 1 = p₁ 1 := sub_eq_zero.mp hpair.right
    apply hdet
    rw [h00, h01]
    ring
  refine ⟨hB_card, ?_⟩
  omega

end PickTheorems

end Cslib.Combinatorics.OrderedFieldConvexity
