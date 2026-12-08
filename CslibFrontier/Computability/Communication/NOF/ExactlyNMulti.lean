/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.ExactlyNUpperBound
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `k`-player Exactly-N: multidimensional corners, converse, and Behrend upper bound

This module generalizes three-player `NOF.exactlyN`
(`CslibFrontier.Computability.Communication.NOF.ExactlyN`) and its Behrend upper bound
(`CslibFrontier.Computability.Communication.NOF.ExactlyNUpperBound`) to arbitrary `k`-player
number-on-forehead protocols (`NOF.exactlyNMulti k N`, deciding `∑ i : Fin k, (x i : ℕ) = N`):

1. **Multidimensional corners (`Cslib.Communication.NOF.ExactlyN.IsMultiCorner`,
   `IsMultiCornerFree`):** a `d`-dimensional corner in `ℕ^d` is a pair `a, b : Fin d → ℕ` with
   `a ∈ A`, every axis point `Function.update a j (b j) ∈ A`, and common coordinate difference
   `∀ j₁ j₂, a j₁ + b j₂ = b j₁ + a j₂`; a set is `IsMultiCornerFree` if every corner is trivial
   (`a = b`). At `d = 2` this coincides with Mathlib's `IsCornerFree` (`isMultiCornerFree_two_iff`);
   at `d = 1` it states `A.Subsingleton`.
2. **`k`-player Chandra–Furst–Lipton star-lemma lower bound (`isMultiCornerFree_leaf`,
   `lt_ecomplexityFun_multi_of_cornerFree_bound`, `tendsto_ecomplexityFun_multi`,
   [ChandraFurstLipton1983]):** for every `d : ℕ` and every deterministic `(d + 1)`-player NOF
   protocol computing `exactlyNMulti (d + 1) N`, the yes-inputs reaching any leaf form a
   `d`-dimensional corner-free set. Combining `isMultiCornerFree_leaf` with Mathlib's finite
   Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`) yields the
   unconditional qualitative lower bound `D_{d + 1}(Exactly-N) → ∞` for every `d ≥ 1`
   (`tendsto_ecomplexityFun_multi`). For quantitative bounds, any upper bound `< 2 ^ (-c)` on the
   density of `d`-corner-free subsets of `{0, …, M - 1}^d` (with `d * (M - 1) ≤ N`) is a
   sufficient hypothesis implying `c < Protocol.ecomplexityFun (exactlyNMulti (d + 1) N)`.
3. **`k`-player Chandra–Furst–Lipton converse (`ecomplexityFun_multi_le_of_cube_coloring`,
   `ecomplexityFun_multi_le_of_simplex_coloring`):** for every `d ≥ 1`, any `C`-coloring of the
   cube `{0, …, N}^d` (resp. simplex `{∑ j, a j ≤ N}`) into `IsMultiCornerFree` sets yields a
   deterministic `(d + 1)`-player NOF protocol of depth at most `⌈log₂ C⌉ + d` (resp.
   `⌈log₂ (C + 1)⌉ + d`).
4. **`k`-player Behrend `O(√(log N))` upper bound (`ecomplexityFun_multi_le_behrend`,
   [Behrend1946], [ChandraFurstLipton1983]):** for every `k ≥ 3` and every `N : ℕ`, three active
   players jointly observe the sum of the remaining `k - 3` foreheads and execute the corner-free
   coloring protocol of `NOF.ExactlyN.exists_behrend_cornerFree_coloring` on the residual target,
   achieving depth at most `4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10` independently of `k` (without
   attempting `k`-dependent improvements).
5. **`k = 2` complexity up to one bit and `k ≥ 3` vs. `k = 2` separation:** instantiating
   `isMultiCornerFree_leaf` at `d = 1` proves `⌈log₂(N + 1)⌉ ≤ D₂(Exactly-N) ≤ ⌈log₂(N + 1)⌉ + 1`
   (`clog_le_ecomplexityFun_multi_two`, `ecomplexityFun_multi_two_le`), strictly separated from the
   `O(√(log N))` `k`-player Behrend upper bound for every `k ≥ 3` and `N ≥ 2 ^ 30`
   (`ecomplexityFun_multi_lt_two`).

## Scope

Deterministic `k`-player NOF protocols for `exactlyNMulti k N`. The qualitative unconditional
lower bound `D_k(Exactly-N) → ∞` for every `k ≥ 2` (`tendsto_ecomplexityFun_multi`) is proved via
Mathlib's finite Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`).
Quantitative lower bounds for `k ≥ 4` (giving an explicit growth rate in `N`) are not proved here
because Mathlib does not yet contain the density multidimensional corners theorem;
`lt_ecomplexityFun_multi_of_cornerFree_bound` isolates a sufficient density hypothesis for
quantitative bounds.

## Main definitions

* `Cslib.Communication.NOF.exactlyNMulti`: the `k`-player Exactly-N Boolean function.
* `Cslib.Communication.NOF.ExactlyN.IsMultiCorner`,
  `Cslib.Communication.NOF.ExactlyN.IsMultiCornerFree`: `d`-dimensional corners in `ℕ^d`.
* `Cslib.Communication.NOF.ExactlyN.multiPoint`: canonical yes-input in `Fin (d + 1) → Fin (N + 1)`.

## Main results

* `Cslib.Communication.NOF.exactlyNMulti_three`: agreement with `NOF.exactlyN` at `k = 3`.
* `Cslib.Communication.NOF.ExactlyN.isMultiCornerFree_two_iff`: equivalence with `IsCornerFree`.
* `Cslib.Communication.NOF.ExactlyN.isMultiCornerFree_leaf`: `k`-player star-lemma leaf bound.
* `Cslib.Communication.NOF.ExactlyN.lt_ecomplexityFun_multi_of_cornerFree_bound`: reduction from
  a sufficient multidimensional corner-free density hypothesis to quantitative `k`-player NOF
  lower bounds.
* `Cslib.Communication.NOF.ExactlyN.tendsto_ecomplexityFun_multi`: unconditional `k`-player lower
  bound `D_{d + 1}(Exactly-N) → ∞` for every `d ≥ 1` via Hales–Jewett.
* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_of_cube_coloring`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_of_simplex_coloring`: `k`-player CFL
  converse from multidimensional corner-free colorings.
* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_behrend`: `k`-independent
  `O(√(log N))` Behrend upper bound for all `k ≥ 3`.
* `Cslib.Communication.NOF.ExactlyN.clog_le_ecomplexityFun_multi_two`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_two_le`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_lt_two`: `k = 2` complexity up to one bit
  and strict `k ≥ 3` vs. `k = 2` separation.

## References

* [F. A. Behrend, *On Sets of Integers Which Contain No Three Terms in Arithmetical
  Progression*][Behrend1946]
* [A. K. Chandra, M. L. Furst, and R. J. Lipton, *Multi-Party Protocols*][ChandraFurstLipton1983]
* [A. Rao and A. Yehudayoff, *Communication Complexity and Applications*][RaoYehudayoff2020]
-/

open Finset Filter Topology

public section

namespace Cslib.Communication.NOF

/-- The `k`-player **Exactly-N** function: whether the `k` numbers on the foreheads sum to `N`. -/
@[expose] def exactlyNMulti (k N : ℕ) (x : Fin k → Fin (N + 1)) : Bool :=
  decide (∑ i : Fin k, (x i : ℕ) = N)

@[simp] theorem exactlyNMulti_eq_true_iff {k N : ℕ} {x : Fin k → Fin (N + 1)} :
    exactlyNMulti k N x = true ↔ ∑ i : Fin k, (x i : ℕ) = N := by
  simp [exactlyNMulti]

/-- At `k = 3`, `exactlyNMulti 3 N` coincides with `NOF.exactlyN N`. -/
theorem exactlyNMulti_three (N : ℕ) : exactlyNMulti 3 N = exactlyN N := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [exactlyNMulti_eq_true_iff, exactlyN_eq_true_iff, Fin.sum_univ_three]

namespace ExactlyN

/-! ### Multidimensional corners -/

/-- A `d`-dimensional corner in `A ⊆ ℕ^d`: a base point `a ∈ A` and a partner `b` such that every
axis-shifted point `Function.update a j (b j)` belongs to `A`, with all coordinate shifts equal
(`a j₁ + b j₂ = b j₁ + a j₂`). -/
structure IsMultiCorner {d : ℕ} (A : Set (Fin d → ℕ)) (a b : Fin d → ℕ) : Prop where
  /-- The base point belongs to `A`. -/
  base_mem : a ∈ A
  /-- Every axis-shifted point belongs to `A`. -/
  axis_mem : ∀ j : Fin d, Function.update a j (b j) ∈ A
  /-- All coordinate shifts coincide. -/
  sum_eq : ∀ j₁ j₂ : Fin d, a j₁ + b j₂ = b j₁ + a j₂

/-- A subset of `ℕ^d` is `d`-dimensional corner-free if every `d`-corner in it is trivial
(`a = b`). -/
@[expose] def IsMultiCornerFree {d : ℕ} (A : Set (Fin d → ℕ)) : Prop :=
  ∀ ⦃a b : Fin d → ℕ⦄, IsMultiCorner A a b → a = b

theorem IsMultiCornerFree.mono {d : ℕ} {A B : Set (Fin d → ℕ)} (hAB : A ⊆ B)
    (hB : IsMultiCornerFree B) : IsMultiCornerFree A :=
  fun _ _ h => hB ⟨hAB h.base_mem, fun j => hAB (h.axis_mem j), h.sum_eq⟩

/-- At `d = 2`, `IsMultiCornerFree` coincides with Mathlib's `IsCornerFree`. -/
theorem isMultiCornerFree_two_iff (A : Set (ℕ × ℕ)) :
    IsMultiCornerFree {a : Fin 2 → ℕ | (a 0, a 1) ∈ A} ↔ IsCornerFree A := by
  constructor
  · rintro h x₁ y₁ x₂ y₂ ⟨h11, h12, h21, hadd⟩
    let a : Fin 2 → ℕ := ![x₁, y₁]
    let b : Fin 2 → ℕ := ![x₂, y₂]
    have hc : IsMultiCorner {v : Fin 2 → ℕ | (v 0, v 1) ∈ A} a b := by
      refine ⟨h11, fun j => ?_, fun j₁ j₂ => ?_⟩
      · fin_cases j
        · simpa [a, b, Function.update] using h21
        · simpa [a, b, Function.update] using h12
      · fin_cases j₁ <;> fin_cases j₂ <;> simp [a, b] <;> omega
    exact congrFun (h hc) 0
  · rintro h a b ⟨h0, haxis, hsum⟩
    have hc : IsCorner A (a 0) (a 1) (b 0) (b 1) := by
      refine ⟨h0, ?_, ?_, hsum 0 1⟩
      · have h1 := haxis 1
        simpa [Function.update] using h1
      · have h2 := haxis 0
        simpa [Function.update] using h2
    have h0eq : a 0 = b 0 := h hc
    have h1eq : a 1 = b 1 := by
      have := hsum 0 1
      omega
    funext j
    fin_cases j
    · exact h0eq
    · exact h1eq

/-! ### `k`-player star-lemma leaf theorem and lower-bound reduction -/

/-- Canonical `(d + 1)`-player yes-input for `a : Fin d → ℕ` (meant for `∑ j, a j ≤ N`): player
`j.castSucc` holds `a j` and player `Fin.last d` holds `N - ∑ j, a j`. -/
@[expose] def multiPoint (d N : ℕ) (a : Fin d → ℕ) : Fin (d + 1) → Fin (N + 1) :=
  Fin.snoc (fun j => Fin.ofNat (N + 1) (a j)) (Fin.ofNat (N + 1) (N - ∑ j : Fin d, a j))

theorem val_multiPoint_castSucc {d N : ℕ} {a : Fin d → ℕ} (ha : ∑ j, a j ≤ N) (j : Fin d) :
    (multiPoint d N a j.castSucc : ℕ) = a j := by
  have hj : a j ≤ ∑ i : Fin d, a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  simp only [multiPoint, Fin.snoc_castSucc, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem val_multiPoint_last {d N : ℕ} {a : Fin d → ℕ} (ha : ∑ j, a j ≤ N) :
    (multiPoint d N a (Fin.last d) : ℕ) = N - ∑ j, a j := by
  simp only [multiPoint, Fin.snoc_last, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem exactlyNMulti_multiPoint {d N : ℕ} {a : Fin d → ℕ} (ha : ∑ j, a j ≤ N) :
    exactlyNMulti (d + 1) N (multiPoint d N a) = true := by
  rw [exactlyNMulti_eq_true_iff, Fin.sum_univ_castSucc, val_multiPoint_last ha]
  have hsum : ∑ j : Fin d, (multiPoint d N a j.castSucc : ℕ) = ∑ j : Fin d, a j :=
    Finset.sum_congr rfl fun j _ => val_multiPoint_castSucc ha j
  rw [hsum]
  omega

private theorem sum_update_add_self {d : ℕ} (a : Fin d → ℕ) (j₀ : Fin d) (v : ℕ) :
    (∑ j : Fin d, Function.update a j₀ v j) + a j₀ = (∑ j : Fin d, a j) + v := by
  classical
  have h1 := Finset.add_sum_erase univ (Function.update a j₀ v) (mem_univ j₀)
  have h2 := Finset.add_sum_erase univ a (mem_univ j₀)
  have hrest : ∑ j ∈ univ.erase j₀, Function.update a j₀ v j = ∑ j ∈ univ.erase j₀, a j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) v a
  rw [Function.update_self, hrest] at h1
  omega

/-- **`k`-player star-lemma leaf theorem** [ChandraFurstLipton1983]: for every deterministic
`(d + 1)`-player NOF protocol computing `exactlyNMulti (d + 1) N`, the simplex points
`a : Fin d → ℕ` (`∑ j, a j ≤ N`) whose canonical yes-input reaches a fixed leaf `l` form a
`d`-dimensional corner-free set. -/
theorem isMultiCornerFree_leaf {d N : ℕ}
    (p : Protocol (fun _ : Fin (d + 1) => Fin (N + 1)) Bool)
    (hp : p.run = exactlyNMulti (d + 1) N) (l : Fin p.leafCount) :
    IsMultiCornerFree {a : Fin d → ℕ | ∑ j, a j ≤ N ∧ p.leaf (multiPoint d N a) = l} := by
  rintro a b ⟨⟨ha_le, ha_leaf⟩, haxis, hsum_eq⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact funext fun j => j.elim0
  let j₀ : Fin d := ⟨0, hd⟩
  have hsum_axis : ∀ j : Fin d,
      ∑ i : Fin d, Function.update a j (b j) i = ∑ i : Fin d, Function.update a j₀ (b j₀) i := by
    intro j
    have h1 := sum_update_add_self a j (b j)
    have h2 := sum_update_add_self a j₀ (b j₀)
    have h3 := hsum_eq j j₀
    omega
  set S' := ∑ i : Fin d, Function.update a j₀ (b j₀) i
  have hS'_le : S' ≤ N := (haxis j₀).1
  let q : Fin (d + 1) → Fin (N + 1) :=
    Fin.snoc (fun j => Fin.ofNat (N + 1) (a j)) (Fin.ofNat (N + 1) (N - S'))
  let wit : Fin (d + 1) → Fin (d + 1) → Fin (N + 1) :=
    Fin.snoc (fun j => multiPoint d N (Function.update a j (b j))) (multiPoint d N a)
  have hview : ∀ i : Fin (d + 1), view i (wit i) = view i q := by
    intro i
    funext ⟨k, hki⟩
    simp only [view_apply]
    revert k hki
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro k
      refine Fin.lastCases (fun hki => absurd rfl hki) (fun r _ => ?_) k
      simp [wit, q, multiPoint]
    · intro k
      refine Fin.lastCases (fun _ => ?_) (fun r hki => ?_) k
      · simp [wit, q, multiPoint, hsum_axis j, S']
      · have hrj : r ≠ j := fun h => hki (congrArg Fin.castSucc h)
        simp [wit, q, multiPoint, Function.update_of_ne hrj]
  have hleaf : ∀ i : Fin (d + 1), p.leaf (wit i) = l := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [wit] using ha_leaf
    · simpa [wit] using (haxis j).2
  have hq_leaf := p.leaf_eq_of_view_eq hview (fun i j => (hleaf i).trans (hleaf j).symm)
    (Fin.last d)
  have hq_true : exactlyNMulti (d + 1) N q = true := by
    rw [← hp, Protocol.run, p.run_eq_of_leaf_eq hq_leaf, ← Protocol.run, hp]
    simpa [wit] using exactlyNMulti_multiPoint ha_le
  rw [exactlyNMulti_eq_true_iff, Fin.sum_univ_castSucc] at hq_true
  have hq_cast : ∑ j : Fin d, (q j.castSucc : ℕ) = ∑ j : Fin d, a j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : a j ≤ ∑ i : Fin d, a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [q, Fin.snoc_castSucc, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hq_last : (q (Fin.last d) : ℕ) = N - S' := by
    simp only [q, Fin.snoc_last, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hq_cast, hq_last] at hq_true
  have hS'_eq : S' = ∑ j : Fin d, a j := by omega
  funext j
  have h1 := sum_update_add_self a j (b j)
  have h2 := hsum_axis j
  omega

private theorem lt_ecomplexityFun_multi_of_no_small_leafCount {d N c : ℕ}
    (h : ∀ p : Protocol (fun _ : Fin (d + 1) => Fin (N + 1)) Bool,
      p.run = exactlyNMulti (d + 1) N → p.leafCount ≤ 2 ^ c → False) :
    (c : ℕ∞) < Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top c), ← Nat.cast_succ,
    ViewProtocol.le_ecomplexityFun_iff]
  intro p hp
  suffices hlt : c < p.depth by exact_mod_cast hlt
  by_contra hnot
  exact h p hp
    (p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hnot)))

/-- **General `k`-player quantitative lower-bound reduction**: a sufficient density hypothesis for
`(d + 1)`-player NOF lower bounds — if every `d`-corner-free subset of `{0, …, M - 1}^d` has
cardinality strictly less than `2 ^ (-c) * M ^ d` (with `d * (M - 1) ≤ N`), then every
deterministic `(d + 1)`-player NOF protocol for `exactlyNMulti (d + 1) N` needs more than `c`
bits. -/
theorem lt_ecomplexityFun_multi_of_cornerFree_bound {d N M c : ℕ} (hM : 1 ≤ M)
    (hMN : d * (M - 1) ≤ N)
    (hcorner : ∀ A : Finset (Fin d → ℕ), A ⊆ Fintype.piFinset (fun _ : Fin d => range M) →
      IsMultiCornerFree (A : Set (Fin d → ℕ)) → (#A : ℝ) < (2 ^ c : ℝ)⁻¹ * (M : ℝ) ^ d) :
    (c : ℕ∞) < Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) := by
  refine lt_ecomplexityFun_multi_of_no_small_leafCount fun p hp hleaves => ?_
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => range M
  have hbox_card : #box = M ^ d := by simp [box]
  have hne : (univ : Finset (Fin p.leafCount)).Nonempty := ⟨⟨0, p.leafCount_pos⟩, mem_univ _⟩
  have hcard : #(univ : Finset (Fin p.leafCount)) • ((2 ^ c : ℝ)⁻¹ * (M : ℝ) ^ d) ≤ #box := by
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, hbox_card, Nat.cast_pow]
    have h2 : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast hleaves
    have hpos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    calc (p.leafCount : ℝ) * (((2 : ℝ) ^ c)⁻¹ * (M : ℝ) ^ d)
        ≤ (2 : ℝ) ^ c * (((2 : ℝ) ^ c)⁻¹ * (M : ℝ) ^ d) := by gcongr
      _ = (M : ℝ) ^ d := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  obtain ⟨l, -, hl⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun a : Fin d → ℕ => p.leaf (multiPoint d N a))
    (fun _ _ => mem_univ _) hne hcard
  have hcf : IsMultiCornerFree
      ((box.filter fun a => p.leaf (multiPoint d N a) = l : Finset (Fin d → ℕ)) :
        Set (Fin d → ℕ)) := by
    refine (isMultiCornerFree_leaf p hp l).mono ?_
    intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq] at ha
    refine ⟨?_, ha.2⟩
    have hbox_a : ∀ j : Fin d, a j ≤ M - 1 := fun j =>
      Nat.le_sub_one_of_lt (mem_range.mp ((Fintype.mem_piFinset.mp ha.1) j))
    calc ∑ j : Fin d, a j ≤ ∑ _j : Fin d, (M - 1) := Finset.sum_le_sum fun j _ => hbox_a j
      _ = d * (M - 1) := by simp
      _ ≤ N := hMN
  have hlt_card := hcorner _ (filter_subset _ _) hcf
  linarith

private def hjBasis {d : ℕ} : Option (Fin d) → Fin d → ℕ
  | none => fun _ => 0
  | some j => fun r => if r = j then 1 else 0

private def hjEmbed {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → Option (Fin d)) : Fin d → ℕ :=
  fun r => ∑ i : ι, hjBasis (v i) r

private theorem sum_hjEmbed_le {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → Option (Fin d)) :
    ∑ r : Fin d, hjEmbed v r ≤ Fintype.card ι := by
  have h1 : ∀ x : Option (Fin d), ∑ r : Fin d, hjBasis x r ≤ 1 := by
    rintro (_ | j)
    · simp [hjBasis]
    · simp [hjBasis]
  calc ∑ r : Fin d, hjEmbed v r
      = ∑ i : ι, ∑ r : Fin d, hjBasis (v i) r := Finset.sum_comm
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => h1 (v i)
    _ = Fintype.card ι := by simp

private theorem hjEmbed_line_some {ι : Type*} [Fintype ι] {d : ℕ}
    (l : Combinatorics.Line (Option (Fin d)) ι) (j : Fin d) :
    hjEmbed (l (some j)) =
      Function.update (hjEmbed (l none)) j
        (hjEmbed (l none) j + #(univ.filter fun i => l.idxFun i = none)) := by
  classical
  let s : Finset ι := univ.filter fun i => l.idxFun i = none
  funext r
  have hsplit : ∀ x : Option (Fin d),
      hjEmbed (l x) r = (∑ i ∈ s, hjBasis (l x i) r) + ∑ i ∈ sᶜ, hjBasis (l x i) r := fun x =>
    (Finset.sum_add_sum_compl s (fun i => hjBasis (l x i) r)).symm
  have hcompl : ∑ i ∈ sᶜ, hjBasis (l (some j) i) r = ∑ i ∈ sᶜ, hjBasis (l none i) r := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : l.idxFun i ≠ none := fun hnone =>
      (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, hnone⟩)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    simp only [Combinatorics.Line.coe_apply, hy, Option.getD_some]
  have hs_none : ∑ i ∈ s, hjBasis (l none i) r = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnone : l.idxFun i = none := (mem_filter.mp hi).2
    simp [Combinatorics.Line.coe_apply, hnone, hjBasis]
  have hs_some : ∑ i ∈ s, hjBasis (l (some j) i) r = if r = j then #s else 0 := by
    have hterm : ∀ i ∈ s, hjBasis (l (some j) i) r = if r = j then 1 else 0 := fun i hi => by
      have hnone : l.idxFun i = none := (mem_filter.mp hi).2
      simp [Combinatorics.Line.coe_apply, hnone, hjBasis]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    split_ifs <;> simp
  have ha_eq : hjEmbed (l none) r = ∑ i ∈ sᶜ, hjBasis (l none i) r := by
    rw [hsplit none, hs_none, zero_add]
  rw [hsplit (some j), hcompl, hs_some, ← ha_eq]
  by_cases hrj : r = j
  · subst hrj
    simp only [↓reduceIte, Function.update_self, s]
    omega
  · simp [hrj]

/-- **Unconditional `k`-player NOF lower bound for `Exactly-N`** [ChandraFurstLipton1983]: for
every `d ≥ 1` (`k = d + 1 ≥ 2` players), the deterministic NOF communication complexity of
`exactlyNMulti (d + 1) N` tends to infinity as `N → ∞`. Proved from Mathlib's finite Hales–Jewett
theorem (`Combinatorics.Line.exists_mono_in_high_dimension`) on the simplex alphabet
`Option (Fin d)` together with `isMultiCornerFree_leaf`. -/
theorem tendsto_ecomplexityFun_multi {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N => Protocol.ecomplexityFun (exactlyNMulti (d + 1) N)) atTop (𝓝 ⊤) := by
  classical
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun c => ?_
  obtain ⟨ι, _inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Option (Fin d)) (Fin (2 ^ c))
  refine eventually_atTop.mpr ⟨Fintype.card ι, fun N hN => ?_⟩
  refine lt_ecomplexityFun_multi_of_no_small_leafCount fun p hp hleaves => ?_
  let C : (ι → Option (Fin d)) → Fin (2 ^ c) := fun v =>
    ⟨(p.leaf (multiPoint d N (hjEmbed v))).val, lt_of_lt_of_le (p.leaf _).isLt hleaves⟩
  obtain ⟨l, _, hl⟩ := hι C
  let s : Finset ι := univ.filter fun i => l.idxFun i = none
  have hs_pos : 0 < #s := by
    obtain ⟨i₀, hi₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
  let a : Fin d → ℕ := hjEmbed (l none)
  let b : Fin d → ℕ := fun r => a r + #s
  let leaf₀ : Fin p.leafCount := p.leaf (multiPoint d N a)
  have hleaf_eq : ∀ x : Option (Fin d),
      p.leaf (multiPoint d N (hjEmbed (l x))) = leaf₀ := fun x => by
    apply Fin.ext
    have hx := congrArg Fin.val (hl x)
    have h0 := congrArg Fin.val (hl none)
    dsimp only [C] at hx h0
    exact hx.trans h0.symm
  have hcorner : IsMultiCorner
      {v : Fin d → ℕ | ∑ r, v r ≤ N ∧ p.leaf (multiPoint d N v) = leaf₀} a b := by
    refine ⟨⟨(sum_hjEmbed_le (l none)).trans hN, rfl⟩, fun j => ?_, fun j₁ j₂ => ?_⟩
    · rw [← hjEmbed_line_some l j]
      exact ⟨(sum_hjEmbed_le (l (some j))).trans hN, hleaf_eq (some j)⟩
    · dsimp only [b]
      omega
  have hab : a = b := isMultiCornerFree_leaf p hp leaf₀ hcorner
  have h0 := congrFun hab ⟨0, hd⟩
  dsimp only [b] at h0
  omega

/-! ### `k`-player Chandra–Furst–Lipton converse -/

/-- Sum of all players' inputs other than `j₀.castSucc`, computable from player `j₀.castSucc`'s
view. -/
private def otherSum {d N : ℕ} (j₀ : Fin d)
    (v : View (fun _ : Fin (d + 1) => Fin (N + 1)) j₀.castSucc) : ℕ :=
  (∑ j : Fin d,
      if h : j = j₀ then 0 else (v ⟨j.castSucc, fun hc => h (Fin.castSucc_inj.mp hc)⟩ : ℕ)) +
    (v ⟨Fin.last d, (Fin.castSucc_lt_last j₀).ne'⟩ : ℕ)

private theorem otherSum_add_self {d N : ℕ} (x : Fin (d + 1) → Fin (N + 1)) (j₀ : Fin d) :
    otherSum j₀ (view j₀.castSucc x) + (x j₀.castSucc : ℕ) = ∑ i : Fin (d + 1), (x i : ℕ) := by
  classical
  rw [Fin.sum_univ_castSucc]
  have h1 := Finset.add_sum_erase univ (fun j : Fin d => (x j.castSucc : ℕ)) (mem_univ j₀)
  have h2 : (∑ j : Fin d,
      if h : j = j₀ then 0 else
        (view j₀.castSucc x ⟨j.castSucc, fun hc => h (Fin.castSucc_inj.mp hc)⟩ : ℕ)) =
      ∑ j ∈ univ.erase j₀, (x j.castSucc : ℕ) := by
    rw [← Finset.sum_erase_add _ _ (mem_univ j₀)]
    simp only [↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
    simp [hne]
  dsimp only [otherSum]
  rw [h2]
  simp only [view_apply]
  omega

/-- Reconstruct `Function.update (fun j => (x j.castSucc : ℕ)) j₀ val` from player `j₀.castSucc`'s
view. -/
private def updateFromView {d N : ℕ} (j₀ : Fin d)
    (v : View (fun _ : Fin (d + 1) => Fin (N + 1)) j₀.castSucc) (val : ℕ) : Fin d → ℕ :=
  fun j => if h : j = j₀ then val else (v ⟨j.castSucc, fun hc => h (Fin.castSucc_inj.mp hc)⟩ : ℕ)

private theorem updateFromView_eq {d N : ℕ} (x : Fin (d + 1) → Fin (N + 1)) (j₀ : Fin d)
    (val : ℕ) :
    updateFromView j₀ (view j₀.castSucc x) val =
      Function.update (fun j : Fin d => (x j.castSucc : ℕ)) j₀ val := by
  funext j
  by_cases h : j = j₀
  · subst h
    simp [updateFromView]
  · simp [updateFromView, h]

private def validColoringCheck {d N C m : ℕ} (χ : (Fin d → ℕ) → Fin C) (bits : BitString m)
    (j : Fin d) (v : View (fun _ : Fin (d + 1) => Fin (N + 1)) j.castSucc) : Bool :=
  let s := otherSum j v
  decide (s ≤ N ∧ (χ (updateFromView j v (N - s))).val = (Cslib.BitString.equivFin m bits).val)

private def validColoringProtocol {d N C m : ℕ} (χ : (Fin d → ℕ) → Fin C)
    (encode : View (fun _ : Fin (d + 1) => Fin (N + 1)) (Fin.last d) → BitString m)
    (valid : BitString m → Bool) :
    Protocol (fun _ : Fin (d + 1) => Fin (N + 1)) Bool :=
  ViewProtocol.sendBits (Fin.last d) m encode fun bits =>
    if valid bits then
      ViewProtocol.sendEach d Fin.castSucc (validColoringCheck χ bits) fun resp =>
        ViewProtocol.output (decide (∀ j : Fin d, resp j = true))
    else
      ViewProtocol.output false

private theorem depth_validColoringProtocol_le {d N C m : ℕ} (χ : (Fin d → ℕ) → Fin C)
    (encode : View (fun _ : Fin (d + 1) => Fin (N + 1)) (Fin.last d) → BitString m)
    (valid : BitString m → Bool) :
    (validColoringProtocol χ encode valid).depth ≤ m + d := by
  refine ViewProtocol.depth_sendBits_le fun _ => ?_
  split_ifs
  · exact (ViewProtocol.depth_sendEach_le (d := 0) fun _ => by simp).trans (by omega)
  · simp

/-- Shared `(d + 1)`-player CFL converse core: given a domain predicate `P ⊆ (Fin d → ℕ)`
containing all yes-input prefixes and closed under the axis partner shifts, a `C`-coloring `χ`
whose color classes within `P` are `IsMultiCornerFree`, and an `m`-bit encoder of `χ a` together
with a validity bit deciding `P`, `exactlyNMulti (d + 1) N` has depth at most `m + d`. -/
private theorem ecomplexityFun_multi_le_of_valid_coloring {d N C m : ℕ} (hd : 1 ≤ d)
    (χ : (Fin d → ℕ) → Fin C) (P : (Fin d → ℕ) → Prop)
    (hP_yes : ∀ x : Fin (d + 1) → Fin (N + 1),
      ∑ i : Fin (d + 1), (x i : ℕ) = N → P fun j : Fin d => (x j.castSucc : ℕ))
    (hP_shift : ∀ (x : Fin (d + 1) → Fin (N + 1)) (j : Fin d),
      P (fun i : Fin d => (x i.castSucc : ℕ)) → otherSum j (view j.castSucc x) ≤ N →
      P (Function.update (fun i : Fin d => (x i.castSucc : ℕ)) j
        (N - otherSum j (view j.castSucc x))))
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | P a ∧ χ a = c})
    (encode : View (fun _ : Fin (d + 1) => Fin (N + 1)) (Fin.last d) → BitString m)
    (valid : BitString m → Bool)
    (hvalid : ∀ x, valid (encode (view (Fin.last d) x)) = true ↔
      P fun j : Fin d => (x j.castSucc : ℕ))
    (hcode : ∀ x, P (fun j : Fin d => (x j.castSucc : ℕ)) →
      (Cslib.BitString.equivFin m (encode (view (Fin.last d) x))).val =
        (χ fun j : Fin d => (x j.castSucc : ℕ)).val) :
    Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) ≤ ((m + d : ℕ) : ℕ∞) := by
  let proto := validColoringProtocol χ encode valid
  have hrun : proto.run = exactlyNMulti (d + 1) N := by
    funext x
    let a : Fin d → ℕ := fun j => (x j.castSucc : ℕ)
    by_cases hP : P a
    · have hv : valid (encode (view (Fin.last d) x)) = true := (hvalid x).mpr hP
      have hbits : (Cslib.BitString.equivFin m (encode (view (Fin.last d) x))).val = (χ a).val :=
        hcode x hP
      have hrun_eq : proto.run x =
          decide (∀ j : Fin d,
            validColoringCheck χ (encode (view (Fin.last d) x)) j (view j.castSucc x) = true) := by
        simp [proto, validColoringProtocol, hv]
      rw [hrun_eq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, exactlyNMulti_eq_true_iff]
      simp only [validColoringCheck, hbits, updateFromView_eq, decide_eq_true_eq, ← Fin.ext_iff]
      constructor
      · intro hall
        let b : Fin d → ℕ := fun j => N - otherSum j (view j.castSucc x)
        have hcorner : IsMultiCorner {v : Fin d → ℕ | P v ∧ χ v = χ a} a b := by
          refine ⟨⟨hP, rfl⟩, fun j => ⟨hP_shift x j hP (hall j).1, (hall j).2⟩, fun j₁ j₂ => ?_⟩
          have h1 := otherSum_add_self x j₁
          have h2 := otherSum_add_self x j₂
          have hs1 := (hall j₁).1
          have hs2 := (hall j₂).1
          dsimp only [a, b]
          omega
        have hab : a = b := hχ (χ a) hcorner
        let j₀ : Fin d := ⟨0, hd⟩
        have h0 := congrFun hab j₀
        have hs0 := (hall j₀).1
        have hsum0 := otherSum_add_self x j₀
        dsimp only [a, b] at h0
        omega
      · intro hsum j
        have hsumj := otherSum_add_self x j
        have hsub : N - otherSum j (view j.castSucc x) = a j := by
          dsimp only [a]
          omega
        refine ⟨by omega, ?_⟩
        rw [hsub]
        exact congrArg χ (Function.update_eq_self j a)
    · have hv : valid (encode (view (Fin.last d) x)) = false :=
        Bool.eq_false_iff.mpr (mt (hvalid x).mp hP)
      have hproto : proto.run x = false := by simp [proto, validColoringProtocol, hv]
      have hfalse : exactlyNMulti (d + 1) N x = false :=
        Bool.eq_false_iff.mpr fun ht => hP (hP_yes x (exactlyNMulti_eq_true_iff.mp ht))
      rw [hproto, hfalse]
  exact (ViewProtocol.ecomplexityFun_le_depth hrun).trans
    (Nat.cast_le.mpr (depth_validColoringProtocol_le χ encode valid))

/-- **`k`-player Chandra–Furst–Lipton converse (cube coloring)** [ChandraFurstLipton1983]: for
every `d ≥ 1` (`k = d + 1` players), any `C`-coloring of `{0, …, N}^d` into `IsMultiCornerFree`
sets gives a deterministic `(d + 1)`-player NOF protocol for `exactlyNMulti (d + 1) N` of depth
at most `⌈log₂ C⌉ + d`. -/
theorem ecomplexityFun_multi_le_of_cube_coloring {d N C : ℕ} (hd : 1 ≤ d)
    (χ : (Fin d → ℕ) → Fin C)
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | (∀ j, a j ≤ N) ∧ χ a = c}) :
    Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) ≤ ((Nat.clog 2 C + d : ℕ) : ℕ∞) := by
  set m := Nat.clog 2 C
  have hCm : C ≤ 2 ^ m := Nat.le_pow_clog (by omega) C
  refine ecomplexityFun_multi_le_of_valid_coloring hd χ (fun a => ∀ j, a j ≤ N)
    (fun x _ j => Nat.le_of_lt_succ (x j.castSucc).isLt)
    (fun x j hP _ i => by
      by_cases hi : i = j
      · subst hi
        simp
      · simp [Function.update_of_ne hi, hP i])
    hχ
    (fun v =>
      let a : Fin d → ℕ := fun j => (v ⟨j.castSucc, (Fin.castSucc_lt_last j).ne⟩ : ℕ)
      (Cslib.BitString.equivFin m).symm ⟨(χ a).val, lt_of_lt_of_le (χ a).isLt hCm⟩)
    (fun _ => true)
    (fun x => by simp [fun j : Fin d => Nat.le_of_lt_succ (x j.castSucc).isLt])
    (fun x _ => by simp)

/-- **`k`-player Chandra–Furst–Lipton converse (simplex coloring)** [ChandraFurstLipton1983]: for
every `d ≥ 1`, any `C`-coloring of the simplex `{∑ j, a j ≤ N}` into `IsMultiCornerFree` sets
gives a deterministic `(d + 1)`-player NOF protocol for `exactlyNMulti (d + 1) N` of depth at
most `⌈log₂ (C + 1)⌉ + d`. -/
theorem ecomplexityFun_multi_le_of_simplex_coloring {d N C : ℕ} (hd : 1 ≤ d)
    (χ : (Fin d → ℕ) → Fin C)
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | ∑ j, a j ≤ N ∧ χ a = c}) :
    Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) ≤ ((Nat.clog 2 (C + 1) + d : ℕ) : ℕ∞) := by
  set m := Nat.clog 2 (C + 1)
  have hCm : C + 1 ≤ 2 ^ m := Nat.le_pow_clog (by omega) (C + 1)
  refine ecomplexityFun_multi_le_of_valid_coloring hd χ (fun a => ∑ j, a j ≤ N)
    (fun x hsum => by
      rw [Fin.sum_univ_castSucc] at hsum
      dsimp only
      omega)
    (fun x j _ hsj => by
      have hsum_u := sum_update_add_self (fun i : Fin d => (x i.castSucc : ℕ)) j
        (N - otherSum j (view j.castSucc x))
      have hsum_j := otherSum_add_self x j
      have htot_eq : ∑ i : Fin (d + 1), (x i : ℕ) =
          (∑ i : Fin d, (x i.castSucc : ℕ)) + (x (Fin.last d) : ℕ) :=
        Fin.sum_univ_castSucc _
      omega)
    hχ
    (fun v =>
      let a : Fin d → ℕ := fun j => (v ⟨j.castSucc, (Fin.castSucc_lt_last j).ne⟩ : ℕ)
      if ∑ j, a j ≤ N then
        (Cslib.BitString.equivFin m).symm ⟨(χ a).val, lt_of_lt_of_le (by omega) hCm⟩
      else
        (Cslib.BitString.equivFin m).symm ⟨C, lt_of_lt_of_le (Nat.lt_succ_self C) hCm⟩)
    (fun bits => decide ((Cslib.BitString.equivFin m bits).val < C))
    (fun x => by
      by_cases ha : ∑ j : Fin d, (x j.castSucc : ℕ) ≤ N
      · simp [ha, (χ _).isLt]
      · simp [ha])
    (fun x ha => by simp [ha])

/-! ### `k`-player Behrend `O(√(log N))` upper bound and `k ≥ 3` vs. `k = 2` separation -/

private def restIdx {k : ℕ} (hk : 3 ≤ k) : Finset (Fin k) :=
  univ.filter fun i => i ≠ ⟨0, by omega⟩ ∧ i ≠ ⟨1, by omega⟩ ∧ i ≠ ⟨2, by omega⟩

private def restSum {k N : ℕ} (hk : 3 ≤ k) (p : Fin k)
    (hp : p = ⟨0, by omega⟩ ∨ p = ⟨1, by omega⟩ ∨ p = ⟨2, by omega⟩)
    (v : View (fun _ : Fin k => Fin (N + 1)) p) : ℕ :=
  ∑ i : Fin k, if h : i ≠ ⟨0, by omega⟩ ∧ i ≠ ⟨1, by omega⟩ ∧ i ≠ ⟨2, by omega⟩ then
    (v ⟨i, fun heq => by
      rcases hp with rfl | rfl | rfl
      · exact h.1 heq
      · exact h.2.1 heq
      · exact h.2.2 heq⟩ : ℕ)
  else 0

private theorem restSum_view {k N : ℕ} (hk : 3 ≤ k) (p : Fin k)
    (hp : p = ⟨0, by omega⟩ ∨ p = ⟨1, by omega⟩ ∨ p = ⟨2, by omega⟩)
    (x : Fin k → Fin (N + 1)) :
    restSum hk p hp (view p x) = ∑ i ∈ restIdx hk, (x i : ℕ) := by
  dsimp only [restSum, restIdx]
  trans (∑ i : Fin k,
    if i ≠ ⟨0, by omega⟩ ∧ i ≠ ⟨1, by omega⟩ ∧ i ≠ ⟨2, by omega⟩ then (x i : ℕ) else 0)
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ≠ ⟨0, by omega⟩ ∧ i ≠ ⟨1, by omega⟩ ∧ i ≠ ⟨2, by omega⟩ <;> simp [h]
  · rw [← Finset.sum_filter]

private theorem sum_split_three {k N : ℕ} (hk : 3 ≤ k) (x : Fin k → Fin (N + 1)) :
    ∑ i : Fin k, (x i : ℕ) =
      (x ⟨0, by omega⟩ : ℕ) + (x ⟨1, by omega⟩ : ℕ) + (x ⟨2, by omega⟩ : ℕ) +
        ∑ i ∈ restIdx hk, (x i : ℕ) := by
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  let p₂ : Fin k := ⟨2, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have h02 : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
  have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  have hdisj : Disjoint ({p₀, p₁, p₂} : Finset (Fin k)) (restIdx hk) := by
    rw [Finset.disjoint_left]
    intro i hi hri
    have h := (mem_filter.mp hri).2
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h.1 rfl
    · exact h.2.1 rfl
    · exact h.2.2 rfl
  have hunion : ({p₀, p₁, p₂} : Finset (Fin k)) ∪ restIdx hk = univ := by
    ext i
    simp only [mem_union, mem_insert, mem_singleton, restIdx, mem_filter, mem_univ, true_and,
      iff_true]
    by_cases h0 : i = p₀
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : i = p₁
      · exact Or.inl (Or.inr (Or.inl h1))
      · by_cases h2 : i = p₂
        · exact Or.inl (Or.inr (Or.inr h2))
        · exact Or.inr ⟨h0, h1, h2⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  dsimp only [p₀, p₁, p₂]
  omega

private theorem ecomplexityFun_multi_le_of_two_dim_coloring {k N C : ℕ} (hk : 3 ≤ k)
    (col : ℕ × ℕ → Fin C)
    (hcol : ∀ c : Fin C, IsCornerFree {ab : ℕ × ℕ | ab.1 < N + 1 ∧ ab.2 < N + 1 ∧ col ab = c}) :
    Protocol.ecomplexityFun (exactlyNMulti k N) ≤ ((Nat.clog 2 C + 2 : ℕ) : ℕ∞) := by
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  let p₂ : Fin k := ⟨2, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have h02 : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
  have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  let encode : View (fun _ : Fin k => Fin (N + 1)) p₂ → BitString (Nat.clog 2 C) := fun v =>
    Cslib.BitString.indexBits (col ((v ⟨p₀, h02⟩ : ℕ), (v ⟨p₁, h12⟩ : ℕ)))
  let check0 (bits : BitString (Nat.clog 2 C)) :
      View (fun _ : Fin k => Fin (N + 1)) p₀ → Bool := fun v =>
    let r := restSum hk p₀ (Or.inl rfl) v
    let b := (v ⟨p₁, h01.symm⟩ : ℕ)
    let c := (v ⟨p₂, h02.symm⟩ : ℕ)
    decide (r + b + c ≤ N ∧ Cslib.BitString.indexBits (col (N - r - b - c, b)) = bits)
  let check1 (bits : BitString (Nat.clog 2 C)) :
      View (fun _ : Fin k => Fin (N + 1)) p₁ → Bool := fun v =>
    let r := restSum hk p₁ (Or.inr (Or.inl rfl)) v
    let a := (v ⟨p₀, h01⟩ : ℕ)
    let c := (v ⟨p₂, h12.symm⟩ : ℕ)
    decide (r + a + c ≤ N ∧ Cslib.BitString.indexBits (col (a, N - r - a - c)) = bits)
  let proto : Protocol (fun _ : Fin k => Fin (N + 1)) Bool :=
    ViewProtocol.sendBits p₂ (Nat.clog 2 C) encode fun bits =>
      ViewProtocol.speak p₀ (check0 bits)
        (ViewProtocol.output false)
        (ViewProtocol.speak p₁ (check1 bits) (ViewProtocol.output false) (ViewProtocol.output true))
  have hdepth : proto.depth ≤ Nat.clog 2 C + 2 := ViewProtocol.depth_sendBits_le fun _ => by simp
  have hrun : proto.run = exactlyNMulti k N := by
    funext x
    have hrun_eq : proto.run x =
        (check0 (encode (view p₂ x)) (view p₀ x) && check1 (encode (view p₂ x)) (view p₁ x)) := by
      simp only [proto, ViewProtocol.run_sendBits, ViewProtocol.run_speak, ViewProtocol.run_output]
      cases check0 (encode (view p₂ x)) (view p₀ x) <;>
        cases check1 (encode (view p₂ x)) (view p₁ x) <;> rfl
    rw [hrun_eq]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, exactlyNMulti_eq_true_iff, sum_split_three hk x]
    simp only [check0, check1, encode, view_apply, restSum_view, decide_eq_true_eq,
      Cslib.BitString.indexBits_injective.eq_iff]
    set R := ∑ i ∈ restIdx hk, (x i : ℕ)
    change _ ↔ (x p₀ : ℕ) + (x p₁ : ℕ) + (x p₂ : ℕ) + R = N
    constructor
    · rintro ⟨⟨hbc, hcol0⟩, ⟨hac, hcol1⟩⟩
      set c₀ := col ((x p₀ : ℕ), (x p₁ : ℕ))
      have hcorner : IsCorner {ab : ℕ × ℕ | ab.1 < N + 1 ∧ ab.2 < N + 1 ∧ col ab = c₀}
          (x p₀ : ℕ) (x p₁ : ℕ) (N - R - (x p₁ : ℕ) - (x p₂ : ℕ))
          (N - R - (x p₀ : ℕ) - (x p₂ : ℕ)) :=
        ⟨⟨(x p₀).isLt, (x p₁).isLt, rfl⟩, ⟨(x p₀).isLt, by omega, hcol1⟩,
          ⟨by omega, (x p₁).isLt, hcol0⟩, by omega⟩
      have heq := hcol c₀ hcorner
      omega
    · intro hsum
      have h1 : N - R - (x p₁ : ℕ) - (x p₂ : ℕ) = (x p₀ : ℕ) := by omega
      have h2 : N - R - (x p₀ : ℕ) - (x p₂ : ℕ) = (x p₁ : ℕ) := by omega
      exact ⟨⟨by omega, by rw [h1]⟩, ⟨by omega, by rw [h2]⟩⟩
  exact (ViewProtocol.ecomplexityFun_le_depth hrun).trans (Nat.cast_le.mpr hdepth)

/-- **`k`-player Behrend `O(√(log N))` NOF upper bound** [Behrend1946],
[ChandraFurstLipton1983]: for every `k ≥ 3` and every `N : ℕ`, three active players jointly
observe the sum of the remaining `k - 3` foreheads and run the 3-player Behrend corner-free
coloring protocol (`exists_behrend_cornerFree_coloring`) on the residual target, giving
`Protocol.ecomplexityFun (exactlyNMulti k N) ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10`
independently of `k` (without attempting `k`-dependent improvements). -/
theorem ecomplexityFun_multi_le_behrend {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    Protocol.ecomplexityFun (exactlyNMulti k N) ≤
      ((4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10 : ℕ) : ℕ∞) := by
  obtain ⟨C, col, hC, hcol⟩ := exists_behrend_cornerFree_coloring (N + 1)
  have hlog : Nat.clog 2 C ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 8 := Nat.clog_le_of_le_pow hC
  exact (ecomplexityFun_multi_le_of_two_dim_coloring hk col hcol).trans
    (Nat.cast_le.mpr (by omega))

/-- **Two-player lower bound for `exactlyNMulti 2 N`**: instantiating `isMultiCornerFree_leaf` at
`d = 1` shows each leaf holds at most one yes-input `(a, N - a)`, so
`⌈log₂(N + 1)⌉ ≤ Protocol.ecomplexityFun (exactlyNMulti 2 N)`. -/
theorem clog_le_ecomplexityFun_multi_two (N : ℕ) :
    (Nat.clog 2 (N + 1) : ℕ∞) ≤ Protocol.ecomplexityFun (exactlyNMulti 2 N) := by
  rw [ViewProtocol.le_ecomplexityFun_iff]
  intro (p : Protocol _ Bool) hp
  have hinj :
      Function.Injective (fun a : Fin (N + 1) => p.leaf (multiPoint 1 N fun _ => a.val)) := by
    intro a b hab
    have hcf := isMultiCornerFree_leaf (d := 1) p hp (p.leaf (multiPoint 1 N fun _ => a.val))
    have ha_le : (∑ _j : Fin 1, a.val) ≤ N := by simpa using Nat.le_of_lt_succ a.isLt
    have hb_le : (∑ _j : Fin 1, b.val) ≤ N := by simpa using Nat.le_of_lt_succ b.isLt
    have hcorner : IsMultiCorner
        {v : Fin 1 → ℕ |
          ∑ j, v j ≤ N ∧ p.leaf (multiPoint 1 N v) = p.leaf (multiPoint 1 N fun _ => a.val)}
        (fun _ => a.val) (fun _ => b.val) := by
      refine ⟨⟨ha_le, rfl⟩, fun j => ?_, fun j₁ j₂ => ?_⟩
      · have hupd : Function.update (fun _ : Fin 1 => a.val) j b.val = fun _ => b.val := by
          funext i
          rw [Subsingleton.elim i j, Function.update_self]
        rw [hupd]
        exact ⟨hb_le, hab.symm⟩
      · omega
    exact Fin.ext (congrFun (hcf hcorner) 0)
  have hcard : N + 1 ≤ p.leafCount := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hpow : N + 1 ≤ 2 ^ p.depth := hcard.trans p.leafCount_le_two_pow_depth
  exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow hpow)

/-- **Two-player upper bound for `exactlyNMulti 2 N`**: player `1` writes player `0`'s forehead in
`⌈log₂(N + 1)⌉` bits, and player `0` announces the answer. -/
theorem ecomplexityFun_multi_two_le (N : ℕ) :
    Protocol.ecomplexityFun (exactlyNMulti 2 N) ≤ ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℕ∞) := by
  set m := Nat.clog 2 (N + 1)
  have hNm : N + 1 ≤ 2 ^ m := Nat.le_pow_clog (by omega) (N + 1)
  have h := Protocol.ecomplexityFun_le_succ (X := fun _ : Fin 2 => Fin (N + 1))
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) (n := m)
    (fun v => (Cslib.BitString.equivFin m).symm
      ⟨(v ⟨0, by decide⟩ : ℕ), lt_of_lt_of_le (v ⟨0, by decide⟩).isLt hNm⟩)
    (fun bits => Fin.ofNat (N + 1) (Cslib.BitString.equivFin m bits).val)
    (fun x => by
      ext
      simp only [view_apply, Equiv.apply_symm_apply, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (x 0).isLt)
    (exactlyNMulti 2 N)
  exact_mod_cast h

private theorem four_mul_sqrt_log_add_ten_lt_clog {N : ℕ} (hN : 2 ^ 30 ≤ N) :
    4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10 < Nat.clog 2 (N + 1) := by
  set L := Nat.log 2 (N + 1)
  set s := Nat.sqrt L
  have hclog31 : 30 < Nat.clog 2 (N + 1) :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
  have hL_le : L ≤ Nat.clog 2 (N + 1) :=
    (Nat.pow_le_pow_iff_right one_lt_two).mp
      ((Nat.pow_log_le_self 2 (Nat.succ_ne_zero N)).trans (Nat.le_pow_clog one_lt_two (N + 1)))
  by_cases hs : s ≤ 5
  · omega
  · have hsq : s * s ≤ L := Nat.sqrt_le L
    have h6s : 6 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega

/-- **Unconditional `k ≥ 3` vs. `k = 2` NOF separation for `Exactly-N`**: for every `k ≥ 3` and
every `N ≥ 2 ^ 30`, the `k`-player NOF complexity (`O(√(log N))`) is strictly smaller than the
two-player complexity (`≥ ⌈log₂(N + 1)⌉`). -/
theorem ecomplexityFun_multi_lt_two {k N : ℕ} (hk : 3 ≤ k) (hN : 2 ^ 30 ≤ N) :
    Protocol.ecomplexityFun (exactlyNMulti k N) < Protocol.ecomplexityFun (exactlyNMulti 2 N) :=
  (ecomplexityFun_multi_le_behrend hk N).trans_lt
    ((Nat.cast_lt.mpr (four_mul_sqrt_log_add_ten_lt_clog hN)).trans_le
      (clog_le_ecomplexityFun_multi_two N))

end ExactlyN

end Cslib.Communication.NOF
