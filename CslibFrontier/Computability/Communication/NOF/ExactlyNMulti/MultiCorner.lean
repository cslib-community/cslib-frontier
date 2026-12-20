/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.ExactlyN
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Pigeonhole

/-!
# `k`-player Exactly-N: multidimensional corners and Hales–Jewett lower bound

Generalizes three-player `NOF.exactlyN` to arbitrary `k`-player number-on-forehead protocols
(`NOF.exactlyNMulti k N`), defines `d`-dimensional corners (`IsMultiCorner`, `IsMultiCornerFree`),
and proves the `k`-player Chandra–Furst–Lipton star-lemma leaf theorem (`isMultiCornerFree_leaf`),
the density-hypothesis lower-bound reduction (`lt_ecomplexityFun_multi_of_cornerFree_bound`), and
the unconditional qualitative lower bound `D_{d + 1}(Exactly-N) → ∞` via Mathlib's finite
Hales–Jewett theorem (`tendsto_ecomplexityFun_multi`) [ChandraFurstLipton1983],
[RaoYehudayoff2020].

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

## References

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
    have h1 := Finset.sum_apply_update_add_of_mem (mem_univ j) (fun _ x => x) a (b j)
    have h2 := Finset.sum_apply_update_add_of_mem (mem_univ j₀) (fun _ x => x) a (b j₀)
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
  have h1 := Finset.sum_apply_update_add_of_mem (mem_univ j) (fun _ x => x) a (b j)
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
theorem lt_ecomplexityFun_multi_of_cornerFree_bound {d N M c : ℕ} (_hM : 1 ≤ M)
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
    have hpos : (0 : ℝ) < (2 : ℝ) ^ c := pow_pos zero_lt_two c
    calc (p.leafCount : ℝ) * (((2 : ℝ) ^ c)⁻¹ * (M : ℝ) ^ d)
        ≤ (2 : ℝ) ^ c * (((2 : ℝ) ^ c)⁻¹ * (M : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right h2
            (mul_nonneg (inv_nonneg.mpr hpos.le) (pow_nonneg (Nat.cast_nonneg M) d))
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
  exact not_lt_of_ge hl (hcorner _ (filter_subset _ _) hcf)

private def hjBasis {d : ℕ} : Option (Fin d) → Fin d → ℕ
  | none => fun _ => 0
  | some j => fun r => if r = j then 1 else 0

private def hjEmbed {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → Option (Fin d)) : Fin d → ℕ :=
  fun r => ∑ i : ι, hjBasis (v i) r

private theorem sum_hjEmbed_le {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → Option (Fin d)) :
    ∑ r : Fin d, hjEmbed v r ≤ Fintype.card ι := by
  have h1 : ∀ x : Option (Fin d), ∑ r : Fin d, hjBasis x r ≤ 1 := by
    rintro (_ | j) <;> simp [hjBasis]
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

end ExactlyN

end Cslib.Communication.NOF
