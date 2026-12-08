/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Basic
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic

/-!
# `C^{k-1}_{∞ω}` clique lower bound and unordered `FO + MOD_2` `#K_k mod 2` undefinability

This file establishes two classical finite-model-theory undefinability lower bounds for `k`-cliques
and `k`-clique counts on unordered finite simple graphs (`k ≥ 2`):

1. **Compact undirected `ℤ_q`-CFI graphs over `K_k` and one-sided `(k - 1)`-pebble / `C^{k-1}_{∞ω}`
   lower bound.** Adapting the Cai–Fürer–Immerman construction and separator lower bound
   ([CaiFurerImmerman1992], Section 6, Theorem 6.4), for any `k ≥ 2`, `q ≥ 1`, and vertex charge
   `f : Fin k → ZMod q`, the graph `zqCfiGraph k q f` has vertex set `ZqCfiVert k q f` consisting
   of pairs `(u, α)` with `u : Fin k` and `α : {w : Fin k // w ≠ u} → ZMod q` summing to `f u`,
   with `(u, α)` adjacent to `(w, β)` iff `u ≠ w` and `α ⟨w, _⟩ + β ⟨u, _⟩ = 0`. Every fiber is an
   independent set, so any `k`-clique selects one vertex per base index and induces a
   skew-symmetric zero-diagonal edge assignment:
   * when `∑ u, f u ≠ 0`, `zqCfiGraph k q f` is `K_k`-free
     (`card_cliqueFinset_zqCfiGraph_eq_zero`);
   * when `f = 0`, `zqCfiGraph k q 0` has exactly `q ^ (k - 1).choose 2` `k`-cliques
     (`card_cliqueFinset_zqCfiGraph_zero`).
   Moreover, for every `k ≥ 2` and `q : ℕ`, Duplicator wins the infinite `(k - 1)`-pebble bijective
   game between `zqCfiGraph k q 0` and `zqCfiGraph k q (Pi.single u₀ 1)`
   (`bijPebbleWinsForever_zqCfiGraph`), reducing the complete-graph base order for `v = k - 1`
   pebbles from `2v + 2` (in `CFI.lean`, where `2 * (v - 1) + 4 = 2v + 2`) to `v + 1 = k`. Setting
   `q = m + 1` yields finite graphs on `Fin n` indistinguishable by every sentence of `C^{k-1}_{∞ω}`
   whose `k`-clique counts are `(m + 1) ^ (k - 1).choose 2 ≡ 1 (mod m)` versus `0`
   (`exists_infinitaryCounting_equiv_cliqueCount_mod`). This module proves only this one-sided
   `(k - 1)`-pebble / `C^{k-1}_{∞ω}` lower bound; it does not prove the matching `k`-pebble upper
   bound, `k`-pebble distinguishability of the `ℤ_q`-CFI pair, or `C^k_{∞ω}` definability of
   `#K_k % m`.

2. **Unordered `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`) at
   any variable count.** Equipping `GenFormula` with the unary parity quantifier `ModTwoQuant`
   (modular-quantifier logic after [Nurmonen2000] and [Libkin2004], Chapter 8, Sections 8.1 and
   8.4), we construct for any `k ≥ 2` and any `v`-variable `FO + MOD_2` formula `φ` equal-sized
   finite graphs `G, H` on `Fin n` (isolated vertices plus disjoint `K₂` edges joined to `k - 2`
   universal apexes) whose `k`-clique counts are odd (`2r + 3`) versus even (`2r + 2`) yet on which
   `φ` agrees (`exists_foModTwo_equiv_odd_even_cliqueCount`). Note that unary domain parity is
   directly definable in `FO + MOD_2`, and this undefinability result applies specifically to
   `k`-clique count parity on unordered finite graphs (not ordered graphs).

## Main definitions

* `Cslib.Logic.FO.FiniteVariable.ZqCfiVert`: vertex type of the compact `ℤ_q`-CFI graph over `K_k`.
* `Cslib.Logic.FO.FiniteVariable.zqCfiGraph`: undirected `ℤ_q`-CFI simple graph over `K_k`.
* `Cslib.Logic.FO.FiniteVariable.ModTwoQuant`: quantifier tags (`∃` and unary `MOD_2`) for
  `FO + MOD_2`.
* `Cslib.Logic.FO.FiniteVariable.instExQuantTagModTwoQuant`,
  `Cslib.Logic.FO.FiniteVariable.instQuantifierModTwoQuant`,
  `Cslib.Logic.FO.FiniteVariable.instLawfulExQuantModTwoQuant`: extensional semantics of
  `ModTwoQuant` on arbitrary domains.

## Main results

* `Cslib.Logic.FO.FiniteVariable.card_cliqueFinset_zqCfiGraph_zero`: exact `k`-clique count
  `q ^ (k - 1).choose 2` of `zqCfiGraph k q 0`.
* `Cslib.Logic.FO.FiniteVariable.card_cliqueFinset_zqCfiGraph_eq_zero`: `zqCfiGraph k q f` is
  `K_k`-free whenever `∑ u, f u ≠ 0`.
* `Cslib.Logic.FO.FiniteVariable.bijPebbleWinsForever_zqCfiGraph`: Duplicator wins the infinite
  `(k - 1)`-pebble bijective game between `zqCfiGraph k q 0` and
  `zqCfiGraph k q (Pi.single u₀ 1)`.
* `Cslib.Logic.FO.FiniteVariable.exists_infinitaryCounting_equiv_cliqueCount_mod`: one-sided
  `(k - 1)`-pebble / `C^{k-1}_{∞ω}` sentence undefinability lower bound for `Clique_k` and
  `#K_k % m` (`k, m ≥ 2`).
* `Cslib.Logic.FO.FiniteVariable.exists_foModTwo_equiv_odd_even_cliqueCount`: unordered
  `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`) at any variable
  count `v`.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6, Theorem 6.4
* [J. Nurmonen, *Counting modulo quantifiers on finite structures*][Nurmonen2000]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 8 (Sections 8.1 and 8.4)
-/

public section

namespace Cslib.Logic.FO.FiniteVariable

open FirstOrder Finset

universe w

/-! ### Part 1: Undirected `ℤ_q`-CFI over `K_k` and `(k - 1)`-pebble `C^{k-1}_{∞ω}` lower bound -/

/-- Vertex type of the compact undirected `ℤ_q`-CFI graph over `K_k` with charge `f`:
pairs `(u, α)` with `u : Fin k` and `α : {w : Fin k // w ≠ u} → ZMod q` summing to `f u`
(cardinality `k * q ^ (k - 2)` for `k ≥ 2, q ≥ 1`). -/
abbrev ZqCfiVert (k q : ℕ) (f : Fin k → ZMod q) : Type :=
  (u : Fin k) × { α : {w : Fin k // w ≠ u} → ZMod q // ∑ w, α w = f u }

/-- The undirected `ℤ_q`-CFI simple graph over `K_k`: `(u, α)` and `(w, β)` are adjacent iff
`h : u ≠ w` and `α ⟨w, h.symm⟩ + β ⟨u, h⟩ = 0` in `ZMod q`. -/
@[expose] def zqCfiGraph (k q : ℕ) (f : Fin k → ZMod q) : SimpleGraph (ZqCfiVert k q f) where
  Adj
    | ⟨u, α⟩, ⟨w, β⟩ => ∃ h : u ≠ w, α.val ⟨w, h.symm⟩ + β.val ⟨u, h⟩ = 0
  symm := ⟨by
    rintro ⟨u, α⟩ ⟨w, β⟩ ⟨h, heq⟩
    exact ⟨h.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun ⟨u, α⟩ ⟨h, _⟩ => h rfl⟩

section ZqCfiCliques

private theorem zqCfiGraph_adj_iff {k q : ℕ} {f : Fin k → ZMod q}
    {x y : ZqCfiVert k q f} :
    (zqCfiGraph k q f).Adj x y ↔
      ∃ h : x.1 ≠ y.1, x.2.val ⟨y.1, h.symm⟩ + y.2.val ⟨x.1, h⟩ = 0 := by
  rcases x with ⟨u, α⟩
  rcases y with ⟨w, β⟩
  exact Iff.rfl

/-- Double sum of a skew-symmetric zero-diagonal matrix over a finite linear order vanishes
in any additive commutative group (no division by `2` is required). -/
private theorem sum_sum_eq_zero_of_skew {α : Type*} [Fintype α] [LinearOrder α]
    {G : Type*} [AddCommGroup G] (M : α → α → G)
    (hdiag : ∀ a, M a a = 0) (hskew : ∀ a b, M a b + M b a = 0) :
    ∑ a : α, ∑ b : α, M a b = 0 := by
  classical
  let U : Finset (α × α) := univ.filter fun p => p.1 < p.2
  let L : Finset (α × α) := univ.filter fun p => p.2 < p.1
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hL : L = U.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [L, U, mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    refine ⟨fun h => ⟨b, a, h, rfl, rfl⟩, ?_⟩
    rintro ⟨x, y, hxy, rfl, rfl⟩
    exact hxy
  have hsum_pair : ∑ a : α, ∑ b : α, M a b = ∑ p ∈ U ∪ L, M p.1 p.2 := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [U, L, mem_union, mem_filter, mem_univ, true_and, not_or] at hp
    have heq : p.1 = p.2 := le_antisymm (le_of_not_gt hp.2) (le_of_not_gt hp.1)
    rw [heq, hdiag]
  rw [hsum_pair, Finset.sum_union hdisj, hL,
    Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h), ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ => hskew p.1 p.2

open Classical in
/-- A `k`-clique in `zqCfiGraph k q f` has injective first projection onto `Fin k`, hence selects
a unique vertex per base coordinate `u : Fin k`. -/
private theorem clique_proj_bijective {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) :
    Set.InjOn Sigma.fst (s : Set (ZqCfiVert k q f)) ∧ s.image Sigma.fst = univ := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs
  have hinj : Set.InjOn Sigma.fst (s : Set (ZqCfiVert k q f)) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨hneq, _⟩ := zqCfiGraph_adj_iff.1 (hs.1 hx hy hne)
    exact hneq hxy
  have himg : s.image Sigma.fst = univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hs.2, Fintype.card_fin]
  exact ⟨hinj, himg⟩

open Classical in
/-- Extracting the unique vertex of a `k`-clique in fiber `u : Fin k`. -/
private noncomputable def cliqueSection {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    ZqCfiVert k q f :=
  have hu : u ∈ s.image Sigma.fst := (clique_proj_bijective hs).2.symm ▸ mem_univ u
  (Finset.mem_image.1 hu).choose

open Classical in
private theorem cliqueSection_mem {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    cliqueSection hs u ∈ s :=
  ((Finset.mem_image.1 ((clique_proj_bijective hs).2.symm ▸ mem_univ u)).choose_spec).1

open Classical in
private theorem cliqueSection_fst {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    (cliqueSection hs u).1 = u :=
  ((Finset.mem_image.1 ((clique_proj_bijective hs).2.symm ▸ mem_univ u)).choose_spec).2

open Classical in
/-- The skew-symmetric zero-diagonal edge-label matrix induced by a `k`-clique in
`zqCfiGraph k q f`. -/
private noncomputable def cliqueMatrix {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k)
    (u w : Fin k) : ZMod q :=
  if h : u = w then 0
  else (cliqueSection hs u).2.val ⟨w, (cliqueSection_fst hs u).symm ▸ Ne.symm h⟩

open Classical in
private theorem cliqueMatrix_diag {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    cliqueMatrix hs u u = 0 := by
  simp only [cliqueMatrix, ↓reduceDIte]

open Classical in
private theorem cliqueMatrix_skew {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u w : Fin k) :
    cliqueMatrix hs u w + cliqueMatrix hs w u = 0 := by
  by_cases h : u = w
  · subst h
    simp only [cliqueMatrix_diag, add_zero]
  · simp only [cliqueMatrix, h, Ne.symm h, ↓reduceDIte]
    have hcl := (SimpleGraph.mem_cliqueFinset_iff.1 hs).isClique
    have hne : cliqueSection hs u ≠ cliqueSection hs w := fun heq =>
      h ((cliqueSection_fst hs u).symm.trans ((congrArg Sigma.fst heq).trans
        (cliqueSection_fst hs w)))
    obtain ⟨hxy, heq⟩ := zqCfiGraph_adj_iff.1
      (hcl (cliqueSection_mem hs u) (cliqueSection_mem hs w) hne)
    have h1 : (⟨(cliqueSection hs w).1, hxy.symm⟩ :
        {z : Fin k // z ≠ (cliqueSection hs u).1}) =
        ⟨w, (cliqueSection_fst hs u).symm ▸ Ne.symm h⟩ :=
      Subtype.ext (cliqueSection_fst hs w)
    have h2 : (⟨(cliqueSection hs u).1, hxy⟩ :
        {z : Fin k // z ≠ (cliqueSection hs w).1}) =
        ⟨u, (cliqueSection_fst hs w).symm ▸ h⟩ :=
      Subtype.ext (cliqueSection_fst hs u)
    rw [h1, h2] at heq
    exact heq

open Classical in
private theorem cliqueMatrix_row_sum {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    {s : Finset (ZqCfiVert k q f)} (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    ∑ w : Fin k, cliqueMatrix hs u w = f u := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ u, cliqueMatrix_diag hs u, zero_add]
  have hfst := cliqueSection_fst hs u
  let e : {w : Fin k // w ≠ u} ≃ {w : Fin k // w ≠ (cliqueSection hs u).1} :=
    Equiv.subtypeEquivRight fun w => by rw [hfst]
  have hsum : ∑ w : {w : Fin k // w ≠ u}, cliqueMatrix hs u w.val =
      ∑ w : {w : Fin k // w ≠ (cliqueSection hs u).1}, (cliqueSection hs u).2.val w := by
    refine Fintype.sum_equiv e _ _ fun ⟨w, hw⟩ => ?_
    simp only [cliqueMatrix, Ne.symm hw, ↓reduceDIte]
    rfl
  rw [hsum, (cliqueSection hs u).2.property, hfst]

open Classical in
/-- Whenever `∑ u, f u ≠ 0` in `ZMod q`, `zqCfiGraph k q f` is `K_k`-free
(holds for all `k : ℕ`). -/
theorem card_cliqueFinset_zqCfiGraph_eq_zero {k q : ℕ} [NeZero q] {f : Fin k → ZMod q}
    (hf : ∑ u, f u ≠ 0) :
    #((zqCfiGraph k q f).cliqueFinset k) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  apply hf
  have hrow : (fun u => f u) = fun u => ∑ w : Fin k, cliqueMatrix hs u w :=
    funext fun u => (cliqueMatrix_row_sum hs u).symm
  rw [hrow]
  exact sum_sum_eq_zero_of_skew (cliqueMatrix hs) (cliqueMatrix_diag hs) (cliqueMatrix_skew hs)

/-- Upper-triangular off-zero coordinate index set `{ (i, j) | 1 ≤ i < j < k }`. -/
private abbrev UpperOffZero (k : ℕ) : Type :=
  { p : Fin k × Fin k // 1 ≤ p.1.val ∧ p.1.val < p.2.val }

private theorem sum_range_eq_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem card_upperOffZero (k : ℕ) : Fintype.card (UpperOffZero k) = (k - 1).choose 2 := by
  rw [Fintype.card_subtype]
  have hbij : #(univ.filter fun p : Fin k × Fin k => 1 ≤ p.1.val ∧ p.1.val < p.2.val) =
      #(univ.filter fun p : Fin (k - 1) × Fin (k - 1) => p.1.val < p.2.val) := by
    refine Finset.card_bij
      (fun p hp =>
        have h : 1 ≤ p.1.val ∧ p.1.val < p.2.val := (mem_filter.1 hp).2
        (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      have h : 1 ≤ p.1.val ∧ p.1.val < p.2.val := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : 1 ≤ p₁.1.val ∧ p₁.1.val < p₁.2.val := (mem_filter.1 hp₁).2
      have h2 : 1 ≤ p₂.1.val ∧ p₂.1.val < p₂.2.val := (mem_filter.1 hp₂).2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      have h : q.1.val < q.2.val := (mem_filter.1 hq).2
      refine ⟨(⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        omega
      · ext <;> simp only [Nat.add_sub_cancel]
  rw [hbij]
  let m := k - 1
  change #(univ.filter fun p : Fin m × Fin m => p.1.val < p.2.val) = m.choose 2
  have hsum : #(univ.filter fun p : Fin m × Fin m => p.1.val < p.2.val) =
      ∑ j : Fin m, #(univ.filter fun i : Fin m => i.val < j.val) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have hinner : ∀ j : Fin m, #(univ.filter fun i : Fin m => i.val < j.val) = j.val := fun j =>
    Fin.card_filter_val_lt_of_le j.isLt.le
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun x => x) m, sum_range_eq_choose_two]

/-- Off-zero block of the skew-symmetric matrix reconstructed from `c : UpperOffZero k → ZMod q`. -/
private def offZeroMatrix {k q : ℕ} (c : UpperOffZero k → ZMod q)
    (u w : {x : Fin k // 1 ≤ x.val}) : ZMod q :=
  if hlt : u.val.val < w.val.val then c ⟨(u.val, w.val), u.property, hlt⟩
  else if hgt : w.val.val < u.val.val then -c ⟨(w.val, u.val), w.property, hgt⟩
  else 0

private theorem offZeroMatrix_diag {k q : ℕ} (c : UpperOffZero k → ZMod q)
    (u : {x : Fin k // 1 ≤ x.val}) : offZeroMatrix c u u = 0 := by
  simp only [offZeroMatrix, lt_irrefl, ↓reduceDIte]

private theorem offZeroMatrix_skew {k q : ℕ} (c : UpperOffZero k → ZMod q)
    (u w : {x : Fin k // 1 ≤ x.val}) : offZeroMatrix c u w + offZeroMatrix c w u = 0 := by
  by_cases h1 : u.val.val < w.val.val
  · have h2 : ¬ w.val.val < u.val.val := not_lt_of_gt h1
    simp only [offZeroMatrix, h1, h2, ↓reduceDIte, add_neg_cancel]
  · by_cases h2 : w.val.val < u.val.val
    · simp only [offZeroMatrix, h1, h2, ↓reduceDIte, neg_add_cancel]
    · simp only [offZeroMatrix, h1, h2, ↓reduceDIte, add_zero]

/-- Full `k × k` skew-symmetric zero-row-sum matrix reconstructed from
`c : UpperOffZero k → ZMod q`. Row `0` and column `0` are uniquely forced by the row-sum `= 0`
equations. -/
private def fullMatrix {k q : ℕ} (c : UpperOffZero k → ZMod q) (u w : Fin k) : ZMod q :=
  if hu : 1 ≤ u.val then
    if hw : 1 ≤ w.val then offZeroMatrix c ⟨u, hu⟩ ⟨w, hw⟩
    else -∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨u, hu⟩ x
  else
    if hw : 1 ≤ w.val then ∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨w, hw⟩ x
    else 0

private theorem fullMatrix_diag {k q : ℕ} (c : UpperOffZero k → ZMod q) (u : Fin k) :
    fullMatrix c u u = 0 := by
  by_cases hu : 1 ≤ u.val
  · simp only [fullMatrix, hu, ↓reduceDIte, offZeroMatrix_diag]
  · simp only [fullMatrix, hu, ↓reduceDIte]

private theorem fullMatrix_skew {k q : ℕ} (c : UpperOffZero k → ZMod q) (u w : Fin k) :
    fullMatrix c u w + fullMatrix c w u = 0 := by
  by_cases hu : 1 ≤ u.val <;> by_cases hw : 1 ≤ w.val
  · simp only [fullMatrix, hu, hw, ↓reduceDIte, offZeroMatrix_skew]
  · simp only [fullMatrix, hu, hw, ↓reduceDIte, neg_add_cancel]
  · simp only [fullMatrix, hu, hw, ↓reduceDIte, add_neg_cancel]
  · simp only [fullMatrix, hu, hw, ↓reduceDIte, add_zero]

private theorem ne_zero_iff_one_le {k : ℕ} (hk : 2 ≤ k) (w : Fin k) :
    w ≠ ⟨0, by omega⟩ ↔ 1 ≤ w.val := by
  constructor
  · intro h
    by_contra hlt
    exact h (Fin.ext (by dsimp only; omega))
  · intro h heq
    rw [heq] at h
    exact Nat.not_succ_le_zero 0 h

private theorem fullMatrix_row_sum {k q : ℕ} (hk : 2 ≤ k) (c : UpperOffZero k → ZMod q)
    (u : Fin k) : ∑ w : Fin k, fullMatrix c u w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ ⟨0, by omega⟩]
  have hreidx : ∑ w : {w : Fin k // w ≠ ⟨0, by omega⟩}, fullMatrix c u w.val =
      ∑ x : {x : Fin k // 1 ≤ x.val}, fullMatrix c u x.val :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight (ne_zero_iff_one_le hk)) _ _ (fun _ => rfl)
  rw [hreidx]
  have h0 : ¬ 1 ≤ (⟨0, by omega⟩ : Fin k).val := Nat.not_succ_le_zero 0
  by_cases hu : 1 ≤ u.val
  · simp only [fullMatrix, hu, h0, ↓reduceDIte]
    have hsub : (fun x : {x : Fin k // 1 ≤ x.val} =>
        if hx : 1 ≤ x.val.val then offZeroMatrix c ⟨u, hu⟩ ⟨x.val, hx⟩
        else -∑ y : {y : Fin k // 1 ≤ y.val}, offZeroMatrix c ⟨u, hu⟩ y) =
        fun x => offZeroMatrix c ⟨u, hu⟩ x := funext fun x => by simp only [x.property, ↓reduceDIte]
    rw [hsub, neg_add_cancel]
  · simp only [fullMatrix, hu, h0, ↓reduceDIte, zero_add]
    have hsub : (fun x : {x : Fin k // 1 ≤ x.val} =>
        if hx : 1 ≤ x.val.val then ∑ y : {y : Fin k // 1 ≤ y.val}, offZeroMatrix c ⟨x.val, hx⟩ y
        else 0) =
        fun x => ∑ y : {y : Fin k // 1 ≤ y.val}, offZeroMatrix c x y :=
      funext fun x => by simp only [x.property, ↓reduceDIte]
    rw [hsub]
    exact sum_sum_eq_zero_of_skew (offZeroMatrix c) (offZeroMatrix_diag c) (offZeroMatrix_skew c)

private def vertOfUpper {k q : ℕ} (hk : 2 ≤ k) (c : UpperOffZero k → ZMod q) (u : Fin k) :
    ZqCfiVert k q 0 :=
  ⟨u, ⟨fun w => fullMatrix c u w.val, by
    have hrow := fullMatrix_row_sum hk c u
    rw [Fintype.sum_eq_add_sum_subtype_ne _ u, fullMatrix_diag c u, zero_add] at hrow
    exact hrow⟩⟩

private def cliqueOfUpper {k q : ℕ} (hk : 2 ≤ k) (c : UpperOffZero k → ZMod q) :
    Finset (ZqCfiVert k q 0) :=
  univ.image (vertOfUpper hk c)

open Classical in
private theorem cliqueOfUpper_mem {k q : ℕ} (hk : 2 ≤ k) [NeZero q]
    (c : UpperOffZero k → ZMod q) :
    cliqueOfUpper hk c ∈ (zqCfiGraph k q 0).cliqueFinset k := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    rcases mem_image.1 hx with ⟨u, -, rfl⟩
    rcases mem_image.1 hy with ⟨w, -, rfl⟩
    have huw : u ≠ w := fun heq => hne (heq ▸ rfl)
    exact zqCfiGraph_adj_iff.2 ⟨huw, fullMatrix_skew c u w⟩
  · rw [cliqueOfUpper, Finset.card_image_of_injective _ (fun u w h => congrArg Sigma.fst h),
      Finset.card_univ, Fintype.card_fin]

private theorem zqCfiVert_ext {k q : ℕ} {f : Fin k → ZMod q}
    {x y : ZqCfiVert k q f} (h1 : x.1 = y.1)
    (h2 : ∀ (w : Fin k) (hw : w ≠ x.1), x.2.val ⟨w, hw⟩ = y.2.val ⟨w, h1 ▸ hw⟩) : x = y := by
  rcases x with ⟨ux, ⟨αx, hαx⟩⟩
  rcases y with ⟨uy, ⟨αy, hαy⟩⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk ux) (Subtype.ext (funext fun ⟨w, hw⟩ => h2 w hw))

private theorem cliqueOfUpper_inj {k q : ℕ} (hk : 2 ≤ k)
    {c₁ c₂ : UpperOffZero k → ZMod q} (hcl : cliqueOfUpper hk c₁ = cliqueOfUpper hk c₂) :
    c₁ = c₂ := by
  funext ⟨⟨u, w⟩, hu, hlt⟩
  have hu1 : vertOfUpper hk c₁ u ∈ cliqueOfUpper hk c₁ := mem_image.2 ⟨u, mem_univ u, rfl⟩
  rw [hcl] at hu1
  rcases mem_image.1 hu1 with ⟨u', -, heq'⟩
  have huu' : u' = u := congrArg Sigma.fst heq'
  subst u'
  have h2 := eq_of_heq (Sigma.mk.inj heq').2
  have hval := congrFun (congrArg Subtype.val h2)
    ⟨w, fun h => lt_irrefl _ (h ▸ hlt)⟩
  have hw : 1 ≤ w.val := Nat.le_trans hu (Nat.le_of_lt hlt)
  simpa only [vertOfUpper, fullMatrix, hu, hw, ↓reduceDIte, offZeroMatrix, hlt] using hval.symm

open Classical in
private theorem fullMatrix_eq_cliqueMatrix {k q : ℕ} (hk : 2 ≤ k) [NeZero q]
    {s : Finset (ZqCfiVert k q 0)} (hs : s ∈ (zqCfiGraph k q 0).cliqueFinset k)
    (u w : Fin k) :
    fullMatrix (fun p : UpperOffZero k => cliqueMatrix hs p.val.1 p.val.2) u w =
      cliqueMatrix hs u w := by
  let c : UpperOffZero k → ZMod q := fun p => cliqueMatrix hs p.val.1 p.val.2
  have hoff : ∀ a b : {x : Fin k // 1 ≤ x.val},
      offZeroMatrix c a b = cliqueMatrix hs a.val b.val := fun a b => by
    by_cases h1 : a.val.val < b.val.val
    · simp only [offZeroMatrix, h1, ↓reduceDIte, c]
    · by_cases h2 : b.val.val < a.val.val
      · simp only [offZeroMatrix, h1, h2, ↓reduceDIte, c]
        exact (eq_neg_of_add_eq_zero_right (cliqueMatrix_skew hs b.val a.val)).symm
      · have hab : a = b := Subtype.ext (Fin.ext (by omega))
        subst hab
        rw [offZeroMatrix_diag, cliqueMatrix_diag]
  have hcol0 : ∀ a : {x : Fin k // 1 ≤ x.val}, ∀ b : Fin k, ¬ 1 ≤ b.val →
      -∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c a x = cliqueMatrix hs a.val b := by
    intro a b hb
    have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hb0]
    have hrow := cliqueMatrix_row_sum hs a.val
    rw [Pi.zero_apply, Fintype.sum_eq_add_sum_subtype_ne _ ⟨0, by omega⟩] at hrow
    have hreidx : ∑ x : {x : Fin k // x ≠ ⟨0, by omega⟩}, cliqueMatrix hs a.val x.val =
        ∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c a x :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight (ne_zero_iff_one_le hk)) _ _
        (fun x => (hoff a ⟨x.val, (ne_zero_iff_one_le hk x.val).1 x.property⟩).symm)
    rw [hreidx] at hrow
    exact (eq_neg_of_add_eq_zero_left hrow).symm
  by_cases hu : 1 ≤ u.val <;> by_cases hw : 1 ≤ w.val
  · simp only [fullMatrix, hu, hw, ↓reduceDIte]
    exact hoff ⟨u, hu⟩ ⟨w, hw⟩
  · simp only [fullMatrix, hu, hw, ↓reduceDIte]
    exact hcol0 ⟨u, hu⟩ w hw
  · simp only [fullMatrix, hu, hw, ↓reduceDIte]
    have h1 := hcol0 ⟨w, hw⟩ u hu
    have h2 := cliqueMatrix_skew hs u w
    calc ∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨w, hw⟩ x
        = -(-∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨w, hw⟩ x) := (neg_neg _).symm
      _ = -cliqueMatrix hs w u := congrArg Neg.neg h1
      _ = cliqueMatrix hs u w := (eq_neg_of_add_eq_zero_left h2).symm
  · have huw : u = w := Fin.ext (by omega)
    subst huw
    rw [fullMatrix_diag, cliqueMatrix_diag]

open Classical in
/-- Exact `k`-clique count of the untwisted `ℤ_q`-CFI graph (`k ≥ 2, q ≥ 1`):
`#((zqCfiGraph k q 0).cliqueFinset k) = q ^ (k - 1).choose 2`. -/
theorem card_cliqueFinset_zqCfiGraph_zero {k q : ℕ} (hk : 2 ≤ k) [NeZero q] :
    #((zqCfiGraph k q 0).cliqueFinset k) = q ^ (k - 1).choose 2 := by
  have heq : #((zqCfiGraph k q 0).cliqueFinset k) =
      #(univ : Finset (UpperOffZero k → ZMod q)) := by
    symm
    refine Finset.card_bij (fun c _ => cliqueOfUpper hk c)
      (fun c _ => cliqueOfUpper_mem hk c) (fun _ _ _ _ h => cliqueOfUpper_inj hk h) ?_
    intro s hs
    let c : UpperOffZero k → ZMod q := fun p => cliqueMatrix hs p.val.1 p.val.2
    refine ⟨c, mem_univ c, ?_⟩
    have hver : ∀ u : Fin k, vertOfUpper hk c u = cliqueSection hs u := fun u =>
      zqCfiVert_ext (cliqueSection_fst hs u).symm fun w hw => by
        change fullMatrix c u w = _
        have huw : u ≠ w := fun h => hw h.symm
        rw [fullMatrix_eq_cliqueMatrix hk hs u w]
        simp only [cliqueMatrix, huw, ↓reduceDIte]
    ext x
    constructor
    · intro hx
      rcases mem_image.1 hx with ⟨u, -, rfl⟩
      rw [hver u]
      exact cliqueSection_mem hs u
    · intro hx
      have hsec : x = cliqueSection hs x.1 :=
        (clique_proj_bijective hs).1 hx (cliqueSection_mem hs x.1)
          (cliqueSection_fst hs x.1).symm
      exact mem_image.2 ⟨x.1, mem_univ x.1, (hver x.1).trans hsec.symm⟩
  rw [heq, Finset.card_univ, Fintype.card_fun, ZMod.card, card_upperOffZero]

end ZqCfiCliques

section ZqCfiPebbleGame

open Cslib.Logic.FO

/-- Retype a vertex of `zqCfiGraph k q 0` lying outside fiber `u` as a vertex of
`zqCfiGraph k q (Pi.single u 1)`. -/
private def castAway {k q : ℕ} (u : Fin k) (x : ZqCfiVert k q 0) (hx : x.1 ≠ u) :
    ZqCfiVert k q (Pi.single u 1) :=
  ⟨x.1, ⟨x.2.val, by rw [x.2.property, Pi.zero_apply, Pi.single_eq_of_ne hx]⟩⟩

private theorem castAway_inj {k q : ℕ} {u : Fin k} {x y : ZqCfiVert k q 0}
    {hx : x.1 ≠ u} {hy : y.1 ≠ u} :
    castAway u x hx = castAway u y hy ↔ x = y := by
  constructor
  · intro h
    rcases x with ⟨ux, ⟨αx, hαx⟩⟩
    rcases y with ⟨uy, ⟨αy, hαy⟩⟩
    simp only [castAway] at h
    have hu : ux = uy := congrArg Sigma.fst h
    subst hu
    have hα : αx = αy := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    subst hα
    rfl
  · rintro rfl
    rfl

private theorem castAway_adj_iff {k q : ℕ} {u : Fin k} {x y : ZqCfiVert k q 0}
    {hx : x.1 ≠ u} {hy : y.1 ≠ u} :
    (zqCfiGraph k q (Pi.single u 1)).Adj (castAway u x hx) (castAway u y hy) ↔
      (zqCfiGraph k q 0).Adj x y := by
  rcases x with ⟨ux, α⟩
  rcases y with ⟨uy, β⟩
  exact Iff.rfl

private def shiftFiberFun {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q 0) : ZqCfiVert k q (Pi.single u 1) :=
  if hx : x.1 = u then
    ⟨u, ⟨(fun z : {z : Fin k // z ≠ u} => x.2.val ⟨z.val, hx.symm ▸ z.property⟩) +
        Pi.single ⟨w, h.symm⟩ 1, by
      have hsum : ∑ z : {z : Fin k // z ≠ u}, x.2.val ⟨z.val, hx.symm ▸ z.property⟩ = 0 := by
        rcases x with ⟨ux, ⟨α, hα⟩⟩
        dsimp only at hx
        subst hx
        simpa only [Pi.zero_apply] using hα
      simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_eq_same, hsum, zero_add,
        Fintype.sum_pi_single']⟩⟩
  else castAway u x hx

private def shiftFiberInv {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (y : ZqCfiVert k q (Pi.single u 1)) : ZqCfiVert k q 0 :=
  if hy : y.1 = u then
    ⟨u, ⟨(fun z : {z : Fin k // z ≠ u} => y.2.val ⟨z.val, hy.symm ▸ z.property⟩) -
        Pi.single ⟨w, h.symm⟩ 1, by
      have hsum : ∑ z : {z : Fin k // z ≠ u}, y.2.val ⟨z.val, hy.symm ▸ z.property⟩ = 1 := by
        rcases y with ⟨uy, ⟨β, hβ⟩⟩
        dsimp only at hy
        subst hy
        simpa only [Pi.single_eq_same] using hβ
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, Fintype.sum_pi_single', sub_self,
        Pi.zero_apply]⟩⟩
  else ⟨y.1, ⟨y.2.val, by rw [y.2.property, Pi.single_eq_of_ne hy, Pi.zero_apply]⟩⟩

private theorem shiftFiber_left_inv {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q 0) :
    shiftFiberInv u w h (shiftFiberFun u w h x) = x := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  by_cases hx : ux = u
  · subst ux
    have h1 : shiftFiberFun u w h ⟨u, ⟨α, hα⟩⟩ =
        ⟨u, ⟨α + Pi.single ⟨w, h.symm⟩ 1, by
          simp only [Pi.add_apply, Finset.sum_add_distrib, hα, Pi.zero_apply, zero_add,
            Fintype.sum_pi_single', Pi.single_eq_same]⟩⟩ := by
      simp only [shiftFiberFun, ↓reduceDIte]
    rw [h1]
    simp only [shiftFiberInv, ↓reduceDIte]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_sub_cancel_right α _)))
  · have h1 : shiftFiberFun u w h ⟨ux, ⟨α, hα⟩⟩ = castAway u ⟨ux, ⟨α, hα⟩⟩ hx := by
      simp only [shiftFiberFun, hx, ↓reduceDIte]
    rw [h1]
    simp only [shiftFiberInv, castAway, hx, ↓reduceDIte]
    rfl

private theorem shiftFiber_right_inv {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (y : ZqCfiVert k q (Pi.single u 1)) :
    shiftFiberFun u w h (shiftFiberInv u w h y) = y := by
  rcases y with ⟨uy, ⟨β, hβ⟩⟩
  by_cases hy : uy = u
  · subst uy
    have h1 : shiftFiberInv u w h ⟨u, ⟨β, hβ⟩⟩ =
        ⟨u, ⟨β - Pi.single ⟨w, h.symm⟩ 1, by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, hβ, Pi.single_eq_same,
            Fintype.sum_pi_single', sub_self, Pi.zero_apply]⟩⟩ := by
      simp only [shiftFiberInv, ↓reduceDIte]
    rw [h1]
    simp only [shiftFiberFun, ↓reduceDIte]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (sub_add_cancel β _)))
  · have h1 : shiftFiberInv u w h ⟨uy, ⟨β, hβ⟩⟩ =
        ⟨uy, ⟨β, by rw [hβ, Pi.single_eq_of_ne hy, Pi.zero_apply]⟩⟩ := by
      simp only [shiftFiberInv, hy, ↓reduceDIte]
    rw [h1]
    simp only [shiftFiberFun, castAway, hy, ↓reduceDIte]

/-- Coordinate bijection `ZqCfiVert k q 0 ≃ ZqCfiVert k q (Pi.single u 1)` shifting fiber `u`
along direction `w ≠ u` by `+1` and leaving every other fiber untouched. -/
private def shiftFiber {k q : ℕ} (u w : Fin k) (h : u ≠ w) :
    ZqCfiVert k q 0 ≃ ZqCfiVert k q (Pi.single u 1) where
  toFun := shiftFiberFun u w h
  invFun := shiftFiberInv u w h
  left_inv := shiftFiber_left_inv u w h
  right_inv := shiftFiber_right_inv u w h

private theorem shiftFiber_of_ne {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q 0) (hx : x.1 ≠ u) :
    shiftFiber u w h x = castAway u x hx := by
  simp only [shiftFiber, Equiv.coe_fn_mk, shiftFiberFun, hx, ↓reduceDIte]

/-- Forward map of the edge-shift isomorphism moving a unit charge from `u` to `w`. -/
private def singleShiftFun {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q (Pi.single u 1)) : ZqCfiVert k q (Pi.single w 1) :=
  if hu : x.1 = u then
    ⟨u, ⟨(fun z : {z : Fin k // z ≠ u} => x.2.val ⟨z.val, hu.symm ▸ z.property⟩) -
        Pi.single ⟨w, h.symm⟩ 1, by
      have hsum : ∑ z : {z : Fin k // z ≠ u}, x.2.val ⟨z.val, hu.symm ▸ z.property⟩ = 1 := by
        rcases x with ⟨ux, ⟨α, hα⟩⟩
        dsimp only at hu
        subst hu
        simpa only [Pi.single_eq_same] using hα
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, Fintype.sum_pi_single', sub_self,
        Pi.single_eq_of_ne h]⟩⟩
  else if hw : x.1 = w then
    ⟨w, ⟨(fun z : {z : Fin k // z ≠ w} => x.2.val ⟨z.val, hw.symm ▸ z.property⟩) +
        Pi.single ⟨u, h⟩ 1, by
      have hsum : ∑ z : {z : Fin k // z ≠ w}, x.2.val ⟨z.val, hw.symm ▸ z.property⟩ = 0 := by
        rcases x with ⟨ux, ⟨α, hα⟩⟩
        dsimp only at hw
        subst hw
        simpa only [Pi.single_eq_of_ne h.symm] using hα
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, zero_add, Fintype.sum_pi_single',
        Pi.single_eq_same]⟩⟩
  else ⟨x.1, ⟨x.2.val, by
    rw [x.2.property, Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hw]⟩⟩

private theorem singleShiftFun_fst {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q (Pi.single u 1)) :
    (singleShiftFun u w h x).1 = x.1 := by
  unfold singleShiftFun
  split_ifs with hu hw
  · exact hu.symm
  · exact hw.symm
  · rfl

private theorem zqCfiVert_val_eq_of_eq {k q : ℕ} {f : Fin k → ZMod q}
    {x y : ZqCfiVert k q f} (hxy : x = y) {z : Fin k} (hx : z ≠ x.1) (hy : z ≠ y.1) :
    x.2.val ⟨z, hx⟩ = y.2.val ⟨z, hy⟩ := by
  subst hxy
  rfl

private theorem singleShiftFun_eval {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q (Pi.single u 1)) {z : Fin k} (hz : z ≠ x.1) :
    (singleShiftFun u w h x).2.val ⟨z, (singleShiftFun_fst u w h x).symm ▸ hz⟩ =
      x.2.val ⟨z, hz⟩ +
        (if x.1 = u ∧ z = w then (-1 : ZMod q) else if x.1 = w ∧ z = u then 1 else 0) := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  dsimp only at hz ⊢
  by_cases hxu : ux = u
  · subst ux
    have hsf : singleShiftFun u w h ⟨u, ⟨α, hα⟩⟩ =
        ⟨u, ⟨α - Pi.single ⟨w, h.symm⟩ 1, by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, hα, Pi.single_eq_same,
            Fintype.sum_pi_single', sub_self, Pi.single_eq_of_ne h]⟩⟩ := by
      simp only [singleShiftFun, ↓reduceDIte]
    rw [zqCfiVert_val_eq_of_eq hsf _ hz]
    dsimp only
    rw [Pi.sub_apply]
    by_cases hzw : z = w
    · subst z
      simp only [Pi.single_eq_same, true_and, ↓reduceIte, sub_eq_add_neg]
    · have hne : (⟨z, hz⟩ : {y : Fin k // y ≠ u}) ≠ ⟨w, h.symm⟩ :=
        fun hs => hzw (congrArg Subtype.val hs)
      simp only [Pi.single_eq_of_ne hne, hzw, h, and_false, false_and, ↓reduceIte,
        sub_zero, add_zero]
  · by_cases hxw : ux = w
    · subst ux
      have hsf : singleShiftFun u w h ⟨w, ⟨α, hα⟩⟩ =
          ⟨w, ⟨α + Pi.single ⟨u, h⟩ 1, by
            simp only [Pi.add_apply, Finset.sum_add_distrib, hα, Pi.single_eq_of_ne h.symm,
              zero_add, Fintype.sum_pi_single', Pi.single_eq_same]⟩⟩ := by
        simp only [singleShiftFun, hxu, ↓reduceDIte]
      rw [zqCfiVert_val_eq_of_eq hsf _ hz]
      dsimp only
      rw [Pi.add_apply]
      by_cases hzu : z = u
      · subst z
        simp only [Pi.single_eq_same, hxu, false_and, true_and, ↓reduceIte]
      · have hne : (⟨z, hz⟩ : {y : Fin k // y ≠ w}) ≠ ⟨u, h⟩ :=
          fun hs => hzu (congrArg Subtype.val hs)
        simp only [Pi.single_eq_of_ne hne, hxu, hzu, false_and, and_false, ↓reduceIte]
    · have hsf : singleShiftFun u w h ⟨ux, ⟨α, hα⟩⟩ =
          ⟨ux, ⟨α, by rw [hα, Pi.single_eq_of_ne hxu, Pi.single_eq_of_ne hxw]⟩⟩ := by
        simp only [singleShiftFun, hxu, hxw, ↓reduceDIte]
      rw [zqCfiVert_val_eq_of_eq hsf _ hz]
      simp only [hxu, hxw, false_and, ↓reduceIte, add_zero]

private theorem singleShiftFun_comp {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q (Pi.single u 1)) :
    singleShiftFun w u h.symm (singleShiftFun u w h x) = x := by
  refine zqCfiVert_ext
    ((singleShiftFun_fst w u h.symm _).trans (singleShiftFun_fst u w h x)) fun z hz => ?_
  have hz' : z ≠ (singleShiftFun u w h x).1 :=
    (singleShiftFun_fst w u h.symm _).symm ▸ hz
  have hzx : z ≠ x.1 := (singleShiftFun_fst u w h x).symm ▸ hz'
  rw [singleShiftFun_eval w u h.symm _ hz', singleShiftFun_eval u w h x hzx]
  have hfst := singleShiftFun_fst u w h x
  simp only [hfst, add_assoc]
  by_cases h1 : x.1 = u ∧ z = w
  · simp only [h1.1, h1.2, h, h.symm, and_self, ↓reduceIte, neg_add_cancel, add_zero]
  · by_cases h2 : x.1 = w ∧ z = u
    · simp only [h2.1, h2.2, h, h.symm, and_self, ↓reduceIte, add_neg_cancel, add_zero]
    · simp only [h1, h2, ↓reduceIte, add_zero]

private theorem singleShiftFun_adj {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    {x y : ZqCfiVert k q (Pi.single u 1)}
    (hadj : (zqCfiGraph k q (Pi.single u 1)).Adj x y) :
    (zqCfiGraph k q (Pi.single w 1)).Adj (singleShiftFun u w h x) (singleShiftFun u w h y) := by
  obtain ⟨hxy, heq⟩ := zqCfiGraph_adj_iff.1 hadj
  have hfst : (singleShiftFun u w h x).1 ≠ (singleShiftFun u w h y).1 := by
    rw [singleShiftFun_fst, singleShiftFun_fst]
    exact hxy
  refine zqCfiGraph_adj_iff.2 ⟨hfst, ?_⟩
  have he1 := singleShiftFun_eval u w h x hxy.symm
  have he2 := singleShiftFun_eval u w h y hxy
  have hsub1 : (⟨(singleShiftFun u w h y).1, hfst.symm⟩ :
      {z : Fin k // z ≠ (singleShiftFun u w h x).1}) =
      ⟨y.1, (singleShiftFun_fst u w h x).symm ▸ hxy.symm⟩ :=
    Subtype.ext (singleShiftFun_fst u w h y)
  have hsub2 : (⟨(singleShiftFun u w h x).1, hfst⟩ :
      {z : Fin k // z ≠ (singleShiftFun u w h y).1}) =
      ⟨x.1, (singleShiftFun_fst u w h y).symm ▸ hxy⟩ :=
    Subtype.ext (singleShiftFun_fst u w h x)
  rw [hsub1, hsub2, he1, he2, add_add_add_comm, heq, zero_add]
  by_cases h1 : x.1 = u ∧ y.1 = w
  · simp only [h1.1, h1.2, h, h.symm, and_self, ↓reduceIte, neg_add_cancel]
  · by_cases h2 : x.1 = w ∧ y.1 = u
    · simp only [h2.1, h2.2, h, h.symm, and_self, ↓reduceIte, add_neg_cancel]
    · have h1' : ¬ (y.1 = w ∧ x.1 = u) := fun hc => h1 ⟨hc.2, hc.1⟩
      have h2' : ¬ (y.1 = u ∧ x.1 = w) := fun hc => h2 ⟨hc.2, hc.1⟩
      simp only [h1, h2, h1', h2', ↓reduceIte, add_zero]

/-- Graph isomorphism shifting the single unit charge along the edge `(u, w)` of `K_k`. -/
private def singleShiftIso {k q : ℕ} (u w : Fin k) (h : u ≠ w) :
    zqCfiGraph k q (Pi.single u 1) ≃g zqCfiGraph k q (Pi.single w 1) where
  toFun := singleShiftFun u w h
  invFun := singleShiftFun w u h.symm
  left_inv := singleShiftFun_comp u w h
  right_inv := singleShiftFun_comp w u h.symm
  map_rel_iff' := by
    intro a b
    refine ⟨fun hadj => ?_, singleShiftFun_adj u w h⟩
    have hback := singleShiftFun_adj w u h.symm (x := singleShiftFun u w h a)
      (y := singleShiftFun u w h b) hadj
    rwa [singleShiftFun_comp u w h a, singleShiftFun_comp u w h b] at hback

private theorem singleShiftIso_castAway_of_eq {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q 0) (hx : x.1 = u) :
    singleShiftIso w u h.symm (castAway w x (hx ▸ h)) = shiftFiber u w h x := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  dsimp only at hx
  subst hx
  simp only [singleShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, singleShiftFun, castAway,
    shiftFiber, shiftFiberFun, h, ↓reduceDIte]

private theorem singleShiftIso_castAway_of_ne {k q : ℕ} (u w : Fin k) (h : u ≠ w)
    (x : ZqCfiVert k q 0) (hxu : x.1 ≠ u) (hxw : x.1 ≠ w) :
    singleShiftIso w u h.symm (castAway w x hxw) = castAway u x hxu := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  simp only [singleShiftIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, singleShiftFun, castAway,
    hxu, hxw, ↓reduceDIte]

private theorem zqCfi_backAndForth_step {k q : ℕ} (hk : 2 ≤ k) (u₀ : Fin k)
    {S : Set (Fin (k - 1))} {a : Fin (k - 1) → ZqCfiVert k q 0}
    {b : Fin (k - 1) → ZqCfiVert k q (Pi.single u₀ 1)}
    {u : Fin k} (φ : zqCfiGraph k q (Pi.single u 1) ≃g zqCfiGraph k q (Pi.single u₀ 1))
    (hS : ∀ p ∈ S, ∃ hp : (a p).1 ≠ u, b p = φ (castAway u (a p) hp)) (i : Fin (k - 1)) :
    ∃ e : ZqCfiVert k q 0 ≃ ZqCfiVert k q (Pi.single u₀ 1),
      ∀ c : ZqCfiVert k q 0,
        ∃ (u' : Fin k) (φ' : zqCfiGraph k q (Pi.single u' 1) ≃g zqCfiGraph k q (Pi.single u₀ 1)),
          ∀ p ∈ insert i S,
            ∃ hp : (Function.update a i c p).1 ≠ u',
              Function.update b i (e c) p = φ' (castAway u' (Function.update a i c p) hp) := by
  let T : Finset (Fin k) := insert u ((univ.erase i).image fun p => (a p).1)
  have hcard : #T < #(univ : Finset (Fin k)) := by
    dsimp only [T]
    finset_card
  obtain ⟨w, -, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have huw : u ≠ w := fun heq => hwT (heq ▸ Finset.mem_insert_self u _)
  have haw : ∀ p : Fin (k - 1), p ≠ i → (a p).1 ≠ w := fun p hpi heq =>
    hwT (Finset.mem_insert_of_mem (mem_image.2 ⟨p, mem_erase.2 ⟨hpi, mem_univ p⟩, heq⟩))
  refine ⟨(shiftFiber u w huw).trans φ.toEquiv, fun c => ?_⟩
  by_cases hc : c.1 = u
  · refine ⟨w, (singleShiftIso w u huw.symm).trans φ, fun p hp => ?_⟩
    rcases eq_or_ne p i with rfl | hpi
    · refine ⟨by rw [Function.update_self, hc]; exact huw, ?_⟩
      simp only [Function.update_self, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
        RelIso.trans_apply]
      rw [singleShiftIso_castAway_of_eq u w huw c hc]
    · have hpS : p ∈ S := (Set.mem_insert_iff.1 hp).resolve_left hpi
      obtain ⟨hpu, hbp⟩ := hS p hpS
      refine ⟨by rw [Function.update_of_ne hpi]; exact haw p hpi, ?_⟩
      simp only [Function.update_of_ne hpi, RelIso.trans_apply]
      rw [singleShiftIso_castAway_of_ne u w huw (a p) hpu (haw p hpi), hbp]
  · refine ⟨u, φ, fun p hp => ?_⟩
    rcases eq_or_ne p i with rfl | hpi
    · refine ⟨by rw [Function.update_self]; exact hc, ?_⟩
      simp only [Function.update_self, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
      rw [shiftFiber_of_ne u w huw c hc]
    · have hpS : p ∈ S := (Set.mem_insert_iff.1 hp).resolve_left hpi
      obtain ⟨hpu, hbp⟩ := hS p hpS
      refine ⟨by rw [Function.update_of_ne hpi]; exact hpu, ?_⟩
      simp only [Function.update_of_ne hpi, hbp]

/-- **One-sided `(k - 1)`-pebble bijective equivalence of `zqCfiGraph k q 0` and
`zqCfiGraph k q (Pi.single u₀ 1)`**: for all `k ≥ 2` and `q : ℕ`, Duplicator wins the infinite
`(k - 1)`-pebble bijective game from `∅` (base order `k = v + 1` for `v = k - 1` pebbles, reducing
the `2v + 2` complete-graph base order of `CFI.lean` to `v + 1`). This proves only the
`(k - 1)`-pebble lower bound and does not prove `k`-pebble distinguishability. -/
theorem bijPebbleWinsForever_zqCfiGraph {k q : ℕ} (hk : 2 ≤ k)
    (u₀ : Fin k) (a : Fin (k - 1) → ZqCfiVert k q 0)
    (b : Fin (k - 1) → ZqCfiVert k q (Pi.single u₀ 1)) :
    @BijPebbleWinsForever Language.graph _ _
      (zqCfiGraph k q 0).structure (zqCfiGraph k q (Pi.single u₀ 1)).structure (k - 1) ∅ a b := by
  let _ := (zqCfiGraph k q 0).structure
  let _ := (zqCfiGraph k q (Pi.single u₀ 1)).structure
  let I : Set (Fin (k - 1)) → (Fin (k - 1) → ZqCfiVert k q 0) →
      (Fin (k - 1) → ZqCfiVert k q (Pi.single u₀ 1)) → Prop :=
    fun S a b =>
      ∃ (u : Fin k) (φ : zqCfiGraph k q (Pi.single u 1) ≃g zqCfiGraph k q (Pi.single u₀ 1)),
        ∀ p ∈ S, ∃ hp : (a p).1 ≠ u, b p = φ (castAway u (a p) hp)
  have hI : IsBijPebbleBackAndForth Language.graph I := by
    refine ⟨?_, ?_⟩
    · rintro S a b ⟨u, φ, hS⟩
      refine ⟨fun p hp r hr => ?_, fun {l} R f hf => ?_⟩
      · obtain ⟨hpu, hbp⟩ := hS p hp
        obtain ⟨hru, hbr⟩ := hS r hr
        rw [hbp, hbr, φ.injective.eq_iff, castAway_inj]
      · match l, R with
        | 2, .adj =>
          obtain ⟨h0, hb0⟩ := hS (f 0) (hf 0)
          obtain ⟨h1, hb1⟩ := hS (f 1) (hf 1)
          change (zqCfiGraph k q 0).Adj (a (f 0)) (a (f 1)) ↔
            (zqCfiGraph k q (Pi.single u₀ 1)).Adj (b (f 0)) (b (f 1))
          rw [hb0, hb1, φ.map_rel_iff, castAway_adj_iff]
    · rintro S a b ⟨u, φ, hS⟩ i
      exact zqCfi_backAndForth_step hk u₀ φ hS i
  exact hI.genPebbleWinsForever ⟨u₀, SimpleGraph.Iso.refl, fun _ hp => False.elim hp⟩

private theorem map_mem_cliqueFinset_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {k : ℕ} {s : Finset V}
    (hs : s ∈ G.cliqueFinset k) :
    s.map e.toEquiv.toEmbedding ∈ H.cliqueFinset k := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs ⊢
  refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
  intro x hx y hy hne
  rcases mem_map.1 hx with ⟨u, hu, rfl⟩
  rcases mem_map.1 hy with ⟨v, hv, rfl⟩
  exact e.map_rel_iff.2 (hs.1 hu hv fun huv => hne (congrArg e.toEquiv.toEmbedding huv))

private theorem card_cliqueFinset_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    #(G.cliqueFinset k) = #(H.cliqueFinset k) := by
  refine Finset.card_bij (fun s _ => s.map e.toEquiv.toEmbedding)
    (fun _ hs => map_mem_cliqueFinset_of_iso e hs)
    (fun _ _ _ _ h => Finset.map_injective e.toEquiv.toEmbedding h) ?_
  intro t ht
  refine ⟨t.map e.symm.toEquiv.toEmbedding, map_mem_cliqueFinset_of_iso e.symm ht, ?_⟩
  ext x
  simp only [mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    exists_exists_and_eq_and, RelIso.apply_symm_apply, exists_eq_right]

private theorem bijPebbleWinsForever_of_iso {V₀ V₁ W₀ W₁ : Type*} [Finite W₀]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (iso₀ : G₀ ≃g H₀) (iso₁ : G₁ ≃g H₁) (v : ℕ)
    (hwin : ∀ a b, @BijPebbleWinsForever Language.graph V₀ V₁ G₀.structure G₁.structure v ∅ a b)
    (a : Fin v → W₀) (b : Fin v → W₁) :
    @BijPebbleWinsForever Language.graph W₀ W₁ H₀.structure H₁.structure v ∅ a b := by
  rw [BijPebbleWinsForever, @genPebbleWinsForever_iff_forall_genPebbleWins Language.graph
    W₀ W₁ H₀.structure H₁.structure v FiniteVariable.CountingQuant]
  intro t
  have hstep0 : @BijPebbleWins Language.graph W₀ V₀ H₀.structure G₀.structure v t ∅
      a (iso₀.symm ∘ a) := by
    have h := @FirstOrder.Language.Equiv.genPebbleWins Language.graph W₀ V₀
      H₀.structure G₀.structure v FiniteVariable.CountingQuant _ _ _
      iso₀.symm.toLanguageEquiv t ∅ a
    simpa only [SimpleGraph.Iso.coe_toLanguageEquiv] using h
  have hstep1 : @BijPebbleWins Language.graph V₀ V₁ G₀.structure G₁.structure v t ∅
      (iso₀.symm ∘ a) (iso₁.symm ∘ b) :=
    @GenPebbleWinsForever.genPebbleWins Language.graph V₀ V₁ G₀.structure G₁.structure v
      FiniteVariable.CountingQuant _ _ _ ∅ _ _ (hwin (iso₀.symm ∘ a) (iso₁.symm ∘ b)) t
  have hstep2 : @BijPebbleWins Language.graph V₁ W₁ G₁.structure H₁.structure v t ∅
      (iso₁.symm ∘ b) b := by
    have h := @FirstOrder.Language.Equiv.genPebbleWins Language.graph V₁ W₁
      G₁.structure H₁.structure v FiniteVariable.CountingQuant _ _ _
      iso₁.toLanguageEquiv t ∅ (iso₁.symm ∘ b)
    have hcomp : (⇑iso₁ ∘ ⇑iso₁.symm ∘ b) = b := funext fun j => iso₁.apply_symm_apply (b j)
    simpa only [SimpleGraph.Iso.coe_toLanguageEquiv, hcomp] using h
  exact @GenPebbleWins.trans Language.graph W₀ V₁ W₁
    H₀.structure G₁.structure H₁.structure v FiniteVariable.CountingQuant _ _ _ _ _ _ _
    t ∅ a (iso₁.symm ∘ b) b
    (@GenPebbleWins.trans Language.graph W₀ V₀ V₁
      H₀.structure G₀.structure G₁.structure v FiniteVariable.CountingQuant _ _ _ _ _ _ _
      t ∅ a (iso₀.symm ∘ a) (iso₁.symm ∘ b) hstep0 hstep1)
    hstep2

open Classical in
/-- **One-sided `(k - 1)`-variable `C^{k-1}_{∞ω}` sentence undefinability lower bound for
`Clique_k` and `#K_k % m` (`k ≥ 2, m ≥ 2`)**: setting `q = m + 1` (e.g. `q = 3` for `#K_k mod 2`)
gives canonical `SimpleGraph (Fin n)` pairs with `#K_k(G₀) = (m + 1) ^ C(k - 1, 2) ≡ 1 (mod m)`
versus `#K_k(G₁) = 0` that are indistinguishable by every sentence
`φ : InfinitaryCountingFormula.{w, 0, 0} Language.graph (k - 1)` with `φ.freeVars = ∅` (via
`bijPebbleWinsForever_iff_forall_infinitaryCountingFormula`). This proves only the `(k - 1)`-pebble
lower bound and does not prove the matching `k`-pebble upper bound or `C^k_{∞ω}` definability of
`#K_k % m`. -/
theorem exists_infinitaryCounting_equiv_cliqueCount_mod {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ (n : ℕ) (hn : 0 < n) (G₀ G₁ : SimpleGraph (Fin n)),
      #(G₀.cliqueFinset k) = (m + 1) ^ (k - 1).choose 2 ∧
      #(G₀.cliqueFinset k) % m = 1 ∧
      #(G₁.cliqueFinset k) = 0 ∧
      (∀ a b : Fin (k - 1) → Fin n,
        @BijPebbleWinsForever Language.graph (Fin n) (Fin n)
          G₀.structure G₁.structure (k - 1) ∅ a b) ∧
      (∀ φ : InfinitaryCountingFormula.{w, 0, 0} Language.graph (k - 1),
        φ.freeVars = ∅ →
        ((letI := G₀.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
         (letI := G₁.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) := by
  let q := m + 1
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  let u₀ : Fin k := ⟨0, by omega⟩
  let u₁ : Fin k := ⟨1, by omega⟩
  have h01 : u₀ ≠ u₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have : Nonempty (ZqCfiVert k q 0) :=
    ⟨⟨u₀, ⟨0, by simp only [Pi.zero_apply, Finset.sum_const_zero]⟩⟩⟩
  let n := Fintype.card (ZqCfiVert k q 0)
  have hn : 0 < n := Fintype.card_pos
  let e₀ : ZqCfiVert k q 0 ≃ Fin n := Fintype.equivFin (ZqCfiVert k q 0)
  let e₁ : ZqCfiVert k q (Pi.single u₀ 1) ≃ Fin n := (shiftFiber u₀ u₁ h01).symm.trans e₀
  let G₀ : SimpleGraph (Fin n) := (zqCfiGraph k q 0).comap e₀.symm
  let G₁ : SimpleGraph (Fin n) := (zqCfiGraph k q (Pi.single u₀ 1)).comap e₁.symm
  let iso₀ : zqCfiGraph k q 0 ≃g G₀ :=
    { toEquiv := e₀
      map_rel_iff' := by
        intro x y
        simp only [G₀, SimpleGraph.comap_adj, Equiv.symm_apply_apply] }
  let iso₁ : zqCfiGraph k q (Pi.single u₀ 1) ≃g G₁ :=
    { toEquiv := e₁
      map_rel_iff' := by
        intro x y
        simp only [G₁, SimpleGraph.comap_adj, Equiv.symm_apply_apply] }
  have hcard₀ : #(G₀.cliqueFinset k) = q ^ (k - 1).choose 2 := by
    rw [← card_cliqueFinset_of_iso iso₀ k, card_cliqueFinset_zqCfiGraph_zero hk]
  have hmod₀ : #(G₀.cliqueFinset k) % m = 1 := by
    rw [hcard₀, Nat.pow_mod, show q % m = 1 by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)], one_pow,
      Nat.mod_eq_of_lt (by omega)]
  have hcard₁ : #(G₁.cliqueFinset k) = 0 := by
    rw [← card_cliqueFinset_of_iso iso₁ k]
    refine card_cliqueFinset_zqCfiGraph_eq_zero ?_
    rw [Fintype.sum_pi_single']
    exact one_ne_zero
  have hwin : ∀ a b : Fin (k - 1) → Fin n,
      @BijPebbleWinsForever Language.graph (Fin n) (Fin n)
        G₀.structure G₁.structure (k - 1) ∅ a b :=
    bijPebbleWinsForever_of_iso iso₀ iso₁ (k - 1) (bijPebbleWinsForever_zqCfiGraph hk u₀)
  refine ⟨n, hn, G₀, G₁, hcard₀, hmod₀, hcard₁, hwin, fun φ hφ => ?_⟩
  exact (@bijPebbleWinsForever_iff_forall_infinitaryCountingFormula.{w} Language.graph
    (Fin n) (Fin n) G₀.structure G₁.structure (k - 1) _ _ ∅
    (fun _ => (⟨0, hn⟩ : Fin n)) (fun _ => (⟨0, hn⟩ : Fin n))).1
    (hwin (fun _ => ⟨0, hn⟩) (fun _ => ⟨0, hn⟩)) φ (by rw [hφ])

end ZqCfiPebbleGame

/-! ### Part 2: Unordered `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`) -/

/-- Quantifier tag type for `FO + MOD_2`: existential `∃` and unary parity `Q_{MOD_2}`. -/
inductive ModTwoQuant : Type
  /-- Existential quantifier `∃`. -/
  | ex : ModTwoQuant
  /-- Unary parity quantifier `Q_{MOD_2}` ("an odd number of elements satisfy the formula"). -/
  | modTwo : ModTwoQuant
  deriving DecidableEq

/-- Distinguished existential quantifier tag for `ModTwoQuant`. -/
instance instExQuantTagModTwoQuant : ExQuantTag ModTwoQuant where
  exQuant := .ex

/-- Extensional semantics of `ModTwoQuant` on any domain `M`
(`modTwo p ↔ Odd (Nat.card {c // p c})`, which reduces to `Odd #(Finset.univ.filter ...)` on
finite types). -/
instance instQuantifierModTwoQuant (M : Type*) : Quantifier ModTwoQuant M where
  eval
    | .ex, p => ∃ c, p c
    | .modTwo, p => Odd (Nat.card {c : M // p c})
  eval_congr q {p p'} h := by
    cases q with
    | ex => exact exists_congr h
    | modTwo =>
      change Odd (Nat.card {c : M // p c}) ↔ Odd (Nat.card {c : M // p' c})
      rw [Nat.card_congr (Equiv.subtypeEquivRight h)]

/-- Lawfulness of the existential tag `ModTwoQuant.ex`. -/
instance instLawfulExQuantModTwoQuant (M : Type*) : LawfulExQuant ModTwoQuant M where
  eval_exQuant _ := Iff.rfl

section FoModTwoUndefinability

/-- The graph on `Fin n` with `s` isolated vertices (`0 .. s - 1`), `e` disjoint `K₂` edges
(`s .. s + 2 * e - 1`), and `n - (s + 2 * e)` universal apexes (`s + 2 * e .. n - 1`) adjacent to
every other vertex. -/
private def apexMatchGraph (n s e : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧
    (s + 2 * e ≤ x.val ∨ s + 2 * e ≤ y.val ∨
      (s ≤ x.val ∧ s ≤ y.val ∧ (x.val - s) / 2 = (y.val - s) / 2))
  symm := ⟨by
    rintro x y ⟨hne, h | h | ⟨hx, hy, heq⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
    · exact ⟨hne.symm, Or.inl h⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hy, hx, heq.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The mate of a `K₂`-pair vertex in `apexMatchGraph n s e` (identity outside
`[s, s + 2 * e)`). -/
private def pairMate (n s e : ℕ) (x : Fin n) : Fin n :=
  if h : s ≤ x.val ∧ x.val < s + 2 * e ∧ s + 2 * e ≤ n then
    if hpar : (x.val - s) % 2 = 0 then
      ⟨x.val + 1, by
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2
        omega⟩
    else ⟨x.val - 1, by
      have hlt := x.isLt
      omega⟩
  else x

private theorem pairMate_mem_pair {n s e : ℕ} (hn : s + 2 * e ≤ n) {x : Fin n}
    (hx : s ≤ x.val ∧ x.val < s + 2 * e) :
    s ≤ (pairMate n s e x).val ∧ (pairMate n s e x).val < s + 2 * e := by
  simp only [pairMate, hx.1, hx.2, hn, and_self, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private theorem pairMate_ne {n s e : ℕ} (hn : s + 2 * e ≤ n) {x : Fin n}
    (hx : s ≤ x.val ∧ x.val < s + 2 * e) :
    pairMate n s e x ≠ x := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [pairMate, hx.1, hx.2, hn, and_self, ↓reduceDIte] at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

private theorem pairMate_invol {n s e : ℕ} (hn : s + 2 * e ≤ n) {x : Fin n}
    (hx : s ≤ x.val ∧ x.val < s + 2 * e) :
    pairMate n s e (pairMate n s e x) = x := by
  have hx1 := hx.1
  have hx2 := hx.2
  have hstep : (pairMate n s e x).val =
      if (x.val - s) % 2 = 0 then x.val + 1 else x.val - 1 := by
    simp only [pairMate, hx1, hx2, hn, and_self, ↓reduceDIte]
    split_ifs <;> rfl
  ext
  have hm := pairMate_mem_pair hn hx
  have hm1 := hm.1
  have hm2 := hm.2
  change (pairMate n s e (pairMate n s e x)).val = x.val
  rw [pairMate]
  simp only [hm1, hm2, hn, and_self, ↓reduceDIte]
  split_ifs at hstep ⊢ <;> dsimp only at * <;> omega

private theorem pairMate_div {n s e : ℕ} (hn : s + 2 * e ≤ n) {x : Fin n}
    (hx : s ≤ x.val ∧ x.val < s + 2 * e) :
    ((pairMate n s e x).val - s) / 2 = (x.val - s) / 2 := by
  simp only [pairMate, hx.1, hx.2, hn, and_self, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private theorem pairMate_parity {n s e : ℕ} (hn : s + 2 * e ≤ n) {x : Fin n}
    (hx : s ≤ x.val ∧ x.val < s + 2 * e) :
    ((pairMate n s e x).val - s) % 2 = 0 ↔ (x.val - s) % 2 ≠ 0 := by
  simp only [pairMate, hx.1, hx.2, hn, and_self, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private theorem adj_nonapex_iff_eq_pairMate {n s e : ℕ} (hn : s + 2 * e ≤ n) {x y : Fin n}
    (hx : s ≤ x.val ∧ x.val < s + 2 * e) (hy : y.val < s + 2 * e) :
    (apexMatchGraph n s e).Adj x y ↔ y = pairMate n s e x := by
  constructor
  · rintro ⟨hne, h1 | h2 | ⟨_, hys, hdiv⟩⟩
    · omega
    · omega
    · ext
      have hnev : x.val ≠ y.val := fun h => hne (Fin.ext h)
      simp only [pairMate, hx.1, hx.2, hn, and_self, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
  · rintro rfl
    exact ⟨(pairMate_ne hn hx).symm,
      Or.inr (Or.inr ⟨hx.1, (pairMate_mem_pair hn hx).1, (pairMate_div hn hx).symm⟩)⟩

private def apexSet (n s e : ℕ) : Finset (Fin n) :=
  univ.filter fun x => s + 2 * e ≤ x.val

private theorem card_apexSet {k n s e : ℕ} (hn : s + 2 * e + (k - 2) = n) :
    #(apexSet n s e) = k - 2 := by
  rw [apexSet, Fin.card_filter_le_val]
  omega

private def mkApexClique {k n s e : ℕ} (hn : s + 2 * e + (k - 2) = n) (j : Fin e) :
    Finset (Fin n) :=
  insert (⟨s + 2 * j.val, by omega⟩ : Fin n)
    (insert (⟨s + 2 * j.val + 1, by omega⟩ : Fin n) (apexSet n s e))

open Classical in
private theorem mkApexClique_mem {k n s e : ℕ} (hk : 2 ≤ k) (hn : s + 2 * e + (k - 2) = n)
    (j : Fin e) :
    mkApexClique hn j ∈ (apexMatchGraph n s e).cliqueFinset k := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  have h0A : (⟨s + 2 * j.val, by omega⟩ : Fin n) ∉ apexSet n s e := by
    simp only [apexSet, mem_filter, mem_univ, true_and]
    omega
  have h1A : (⟨s + 2 * j.val + 1, by omega⟩ : Fin n) ∉ apexSet n s e := by
    simp only [apexSet, mem_filter, mem_univ, true_and]
    omega
  have h01 : (⟨s + 2 * j.val, by omega⟩ : Fin n) ≠ ⟨s + 2 * j.val + 1, by omega⟩ := fun h => by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    simp only [mkApexClique, Finset.mem_coe, mem_insert, apexSet, mem_filter, mem_univ,
      true_and] at hx hy
    refine ⟨hne, ?_⟩
    rcases hx with rfl | rfl | hxA
    · rcases hy with rfl | rfl | hyA
      · exact absurd rfl hne
      · exact Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
      · exact Or.inr (Or.inl hyA)
    · rcases hy with rfl | rfl | hyA
      · exact Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
      · exact absurd rfl hne
      · exact Or.inr (Or.inl hyA)
    · exact Or.inl hxA
  · simp only [mkApexClique, Finset.card_insert_of_notMem, mem_insert, h01, h0A, h1A,
      or_self, not_false_eq_true, card_apexSet hn]
    omega

open Classical in
private theorem exists_eq_mkApexClique {k n s e : ℕ} (hk : 2 ≤ k)
    (hn : s + 2 * e + (k - 2) = n) {C : Finset (Fin n)}
    (hC : C ∈ (apexMatchGraph n s e).cliqueFinset k) :
    ∃ j : Fin e, mkApexClique hn j = C := by
  let A := apexSet n s e
  have hAcard : #A = k - 2 := card_apexSet hn
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hC
  have hCA : #(C ∩ A) ≤ k - 2 := hAcard ▸ Finset.card_le_card Finset.inter_subset_right
  have hdiff_ge : 2 ≤ #(C \ A) := by
    have hadd := Finset.card_sdiff_add_card_inter C A
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < #(C \ A))
  have hnotA : ∀ z ∈ C \ A, z.val < s + 2 * e := fun z hz => by
    have hmem := (mem_sdiff.1 hz).2
    simp only [A, apexSet, mem_filter, mem_univ, true_and, not_le] at hmem
    exact hmem
  have hxlt := hnotA x hx
  have hylt := hnotA y hy
  have hadj := hC.1 (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1 hxy
  have hxs : s ≤ x.val := by
    rcases hadj.2 with h1 | h2 | ⟨hxs, _, _⟩ <;> omega
  let j : Fin e := ⟨(x.val - s) / 2, by omega⟩
  let pairJ : Finset (Fin n) :=
    {⟨s + 2 * j.val, by omega⟩, ⟨s + 2 * j.val + 1, by omega⟩}
  have hdiff_sub : C \ A ⊆ pairJ := by
    intro z hz
    have hzlt := hnotA z hz
    simp only [pairJ, mem_insert, mem_singleton, Fin.ext_iff, j]
    by_cases hzx : z = x
    · subst hzx
      omega
    · have hadjz := hC.1 (mem_sdiff.1 hx).1 (mem_sdiff.1 hz).1 (Ne.symm hzx)
      rcases hadjz.2 with h1 | h2 | ⟨_, hzs, hdiv⟩ <;> omega
  have hdiff_le : #(C \ A) ≤ 2 := (Finset.card_le_card hdiff_sub).trans Finset.card_le_two
  have hpair_card : #pairJ = 2 := by
    rw [Finset.card_pair]
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  have hdiff_eq_pair : C \ A = pairJ := Finset.eq_of_subset_of_card_le hdiff_sub (by omega)
  have hCA_eq : C ∩ A = A := by
    have hadd := Finset.card_sdiff_add_card_inter C A
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  refine ⟨j, ?_⟩
  have hCsplit : C = (C \ A) ∪ (C ∩ A) := (Finset.sdiff_union_inter C A).symm
  rw [hCsplit, hdiff_eq_pair, hCA_eq]
  ext z
  simp only [mkApexClique, pairJ, A, mem_union, mem_insert, mem_singleton, or_assoc]

open Classical in
/-- Exact `k`-clique count of `apexMatchGraph n s e`: when `2 ≤ k` and `s + 2 * e + (k - 2) = n`,
the `k`-cliques are precisely the `e` unions of one `K₂` pair with all `k - 2` universal apexes. -/
private theorem card_cliqueFinset_apexMatchGraph {k n s e : ℕ} (hk : 2 ≤ k)
    (hn : s + 2 * e + (k - 2) = n) :
    #((apexMatchGraph n s e).cliqueFinset k) = e := by
  have hbij : #((apexMatchGraph n s e).cliqueFinset k) = #(univ : Finset (Fin e)) := by
    symm
    refine Finset.card_bij (fun j _ => mkApexClique hn j)
      (fun j _ => mkApexClique_mem hk hn j) ?_ (fun C hC => by
        obtain ⟨j, hj⟩ := exists_eq_mkApexClique hk hn hC
        exact ⟨j, mem_univ j, hj⟩)
    intro j₁ _ j₂ _ heq
    have hmem : (⟨s + 2 * j₁.val, by omega⟩ : Fin n) ∈ mkApexClique hn j₂ :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [mkApexClique, mem_insert, apexSet, mem_filter, mem_univ, true_and,
      Fin.mk.injEq] at hmem
    rcases hmem with h | h | h <;> exact Fin.ext (by omega)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Two `Finset` images of the same index set have equal cardinality when the two maps have the
same kernel relation on that set. -/
private theorem card_image_eq_of_eq_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {F : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ F, ∀ y ∈ F, f x = f y ↔ g x = g y) :
    #(F.image f) = #(F.image g) := by
  refine Finset.card_bij (fun b hb => g (mem_image.1 hb).choose) ?_ ?_ ?_
  · intro b hb
    exact mem_image.2 ⟨_, (mem_image.1 hb).choose_spec.1, rfl⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (mem_image.1 hb₁).choose_spec
    have h2 := (mem_image.1 hb₂).choose_spec
    rw [← h1.2, ← h2.2]
    exact (h _ h1.1 _ h2.1).2 heq
  · intro c hc
    rcases mem_image.1 hc with ⟨a, ha, rfl⟩
    refine ⟨f a, mem_image.2 ⟨a, ha, rfl⟩, ?_⟩
    have hch := (mem_image.1 (mem_image.2 ⟨a, ha, rfl⟩ : f a ∈ F.image f)).choose_spec
    exact (h _ hch.1 _ ha).1 hch.2

/-- Constant-predicate transfer across two finsets of matching non-emptiness and parity. -/
private theorem exists_and_mod_two_of_const {α : Type*} {U V : Finset α}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hconst : ∀ x ∈ U, ∀ y ∈ V, p x ↔ q y)
    (hne : U.Nonempty ↔ V.Nonempty)
    (hpar : #U % 2 = #V % 2) :
    ((∃ x ∈ U, p x) ↔ (∃ y ∈ V, q y)) ∧
      #(U.filter p) % 2 = #(V.filter q) % 2 := by
  by_cases hU : U.Nonempty
  · have hV : V.Nonempty := hne.1 hU
    obtain ⟨x₀, hx₀⟩ := hU
    obtain ⟨y₀, hy₀⟩ := hV
    by_cases hp0 : p x₀
    · have hp : ∀ x ∈ U, p x := fun x hx => (hconst x hx y₀ hy₀).2 ((hconst x₀ hx₀ y₀ hy₀).1 hp0)
      have hq : ∀ y ∈ V, q y := fun y hy => (hconst x₀ hx₀ y hy).1 hp0
      rw [Finset.filter_true_of_mem hp, Finset.filter_true_of_mem hq]
      exact ⟨⟨fun _ => ⟨y₀, hy₀, hq y₀ hy₀⟩, fun _ => ⟨x₀, hx₀, hp0⟩⟩, hpar⟩
    · have hp : ∀ x ∈ U, ¬ p x := fun x hx hpx =>
        hp0 ((hconst x₀ hx₀ y₀ hy₀).2 ((hconst x hx y₀ hy₀).1 hpx))
      have hq : ∀ y ∈ V, ¬ q y := fun y hy hqy => hp0 ((hconst x₀ hx₀ y hy).2 hqy)
      rw [Finset.filter_false_of_mem hp, Finset.filter_false_of_mem hq]
      exact ⟨⟨fun ⟨x, hx, hpx⟩ => absurd hpx (hp x hx),
        fun ⟨y, hy, hqy⟩ => absurd hqy (hq y hy)⟩, rfl⟩
  · have hV : ¬ V.Nonempty := mt hne.2 hU
    rw [Finset.not_nonempty_iff_eq_empty] at hU hV
    subst hU
    subst hV
    simp only [notMem_empty, false_and, exists_false, filter_empty, and_self]

private theorem unpebbled_pairs_nonempty {n s e : ℕ} (S : Finset (Fin n))
    (hse : s + 2 * e ≤ n) (hlt : #S < e) :
    (univ.filter fun c : Fin n =>
      c ∉ S ∧ s ≤ c.val ∧ c.val < s + 2 * e ∧ pairMate n s e c ∉ S).Nonempty := by
  let hit : Finset ℕ := (S.filter fun x => s ≤ x.val ∧ x.val < s + 2 * e).image
    fun x => (x.val - s) / 2
  have hhit_lt : #hit < #(Finset.range e) := by
    rw [Finset.card_range]
    calc #hit ≤ #(S.filter fun x => s ≤ x.val ∧ x.val < s + 2 * e) := Finset.card_image_le
      _ ≤ #S := Finset.card_filter_le _ _
      _ < e := hlt
  obtain ⟨j, hj, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hhit_lt
  rw [mem_range] at hj
  let x : Fin n := ⟨s + 2 * j, by omega⟩
  have hxr : s ≤ x.val ∧ x.val < s + 2 * e := ⟨by dsimp only [x]; omega, by dsimp only [x]; omega⟩
  have hx_not : x ∉ S := fun hxS => hjnot (mem_image.2
    ⟨x, mem_filter.2 ⟨hxS, hxr⟩, by dsimp only [x]; omega⟩)
  have hmx_not : pairMate n s e x ∉ S := fun hmxS => by
    have hmx := pairMate_mem_pair hse hxr
    have hdiv := pairMate_div hse hxr
    refine hjnot (mem_image.2 ⟨pairMate n s e x, mem_filter.2 ⟨hmxS, hmx⟩, ?_⟩)
    rw [hdiv]
    dsimp only [x]
    omega
  exact ⟨x, mem_filter.2 ⟨mem_univ x, hx_not, hxr.1, hxr.2, hmx_not⟩⟩

private theorem unpebbled_pairs_even {n s e : ℕ} (S : Finset (Fin n)) (hse : s + 2 * e ≤ n) :
    #(univ.filter fun c : Fin n =>
      c ∉ S ∧ s ≤ c.val ∧ c.val < s + 2 * e ∧ pairMate n s e c ∉ S) % 2 = 0 := by
  let U := univ.filter fun c : Fin n =>
    c ∉ S ∧ s ≤ c.val ∧ c.val < s + 2 * e ∧ pairMate n s e c ∉ S
  have hmemU : ∀ c ∈ U, pairMate n s e c ∈ U := fun c hc => by
    have h2 := (mem_filter.1 hc).2
    have hm' := pairMate_mem_pair hse ⟨h2.2.1, h2.2.2.1⟩
    refine mem_filter.2 ⟨mem_univ _, h2.2.2.2, hm'.1, hm'.2, ?_⟩
    rw [pairMate_invol hse ⟨h2.2.1, h2.2.2.1⟩]
    exact h2.1
  let U₀ := U.filter fun c => (c.val - s) % 2 = 0
  let U₁ := U.filter fun c => (c.val - s) % 2 ≠ 0
  have hcard_eq : #U₀ = #U₁ := by
    refine Finset.card_bij (fun c _ => pairMate n s e c) ?_ ?_ ?_
    · intro c hc
      have h1 := (mem_filter.1 hc).1
      have h2 := (mem_filter.1 h1).2
      refine mem_filter.2 ⟨hmemU c h1, fun h0 => ?_⟩
      exact (pairMate_parity hse ⟨h2.2.1, h2.2.2.1⟩).1 h0 (mem_filter.1 hc).2
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (mem_filter.1 (mem_filter.1 hc₁).1).2
      have h2 := (mem_filter.1 (mem_filter.1 hc₂).1).2
      have hinv := congrArg (pairMate n s e) heq
      rwa [pairMate_invol hse ⟨h1.2.1, h1.2.2.1⟩, pairMate_invol hse ⟨h2.2.1, h2.2.2.1⟩] at hinv
    · intro d hd
      have h1 := (mem_filter.1 hd).1
      have h2 := (mem_filter.1 h1).2
      refine ⟨pairMate n s e d,
        mem_filter.2 ⟨hmemU d h1, (pairMate_parity hse ⟨h2.2.1, h2.2.2.1⟩).2 (mem_filter.1 hd).2⟩,
        pairMate_invol hse ⟨h2.2.1, h2.2.2.1⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun c => (c.val - s) % 2 = 0)
  change #U₀ + #U₁ = #U at hsplit
  change #U % 2 = 0
  omega

/-- Orbit-matching invariant between assignments into `apexMatchGraph n s₁ e₁` and
`apexMatchGraph n s₂ e₂` with common apex boundary `B = s₁ + 2 * e₁ = s₂ + 2 * e₂`. -/
private structure OrbitMatch {n s₁ e₁ s₂ e₂ v : ℕ} (a b : Fin v → Fin n) : Prop where
  eq_iff : ∀ i j : Fin v, a i = a j ↔ b i = b j
  iso_iff : ∀ i : Fin v, (a i).val < s₁ ↔ (b i).val < s₂
  apex_iff : ∀ i : Fin v, s₁ + 2 * e₁ ≤ (a i).val ↔ s₂ + 2 * e₂ ≤ (b i).val
  adj_iff : ∀ i j : Fin v,
    (apexMatchGraph n s₁ e₁).Adj (a i) (a j) ↔ (apexMatchGraph n s₂ e₂).Adj (b i) (b j)

private theorem OrbitMatch.symm {n s₁ e₁ s₂ e₂ v : ℕ} {a b : Fin v → Fin n}
    (h : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b) :
    OrbitMatch (n := n) (s₁ := s₂) (e₁ := e₂) (s₂ := s₁) (e₂ := e₁) b a :=
  ⟨fun i j => (h.eq_iff i j).symm, fun i => (h.iso_iff i).symm,
    fun i => (h.apex_iff i).symm, fun i j => (h.adj_iff i j).symm⟩

private theorem OrbitMatch.pair_iff {n s₁ e₁ s₂ e₂ v : ℕ} {a b : Fin v → Fin n}
    (h : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b) (i : Fin v) :
    (s₁ ≤ (a i).val ∧ (a i).val < s₁ + 2 * e₁) ↔ (s₂ ≤ (b i).val ∧ (b i).val < s₂ + 2 * e₂) := by
  have hi := h.iso_iff i
  have ha := h.apex_iff i
  omega

private theorem OrbitMatch.update_of_mem {n s₁ e₁ s₂ e₂ v : ℕ} {a b : Fin v → Fin n}
    (h : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (i j₀ : Fin v) :
    OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
      (Function.update a i (a j₀)) (Function.update b i (b j₀)) := by
  refine ⟨fun p q => ?_, fun p => ?_, fun p => ?_, fun p q => ?_⟩
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp only [hp, hq, Function.update_self]
    · simp only [hp, Function.update_self, Function.update_of_ne hq]
      exact h.eq_iff j₀ q
    · simp only [hq, Function.update_self, Function.update_of_ne hp]
      exact h.eq_iff p j₀
    · simp only [Function.update_of_ne hp, Function.update_of_ne hq]
      exact h.eq_iff p q
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact h.iso_iff j₀
    · simp only [Function.update_of_ne hp]
      exact h.iso_iff p
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact h.apex_iff j₀
    · simp only [Function.update_of_ne hp]
      exact h.apex_iff p
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp only [hp, hq, Function.update_self, SimpleGraph.irrefl]
    · simp only [hp, Function.update_self, Function.update_of_ne hq]
      exact h.adj_iff j₀ q
    · simp only [hq, Function.update_self, Function.update_of_ne hp]
      exact h.adj_iff p j₀
    · simp only [Function.update_of_ne hp, Function.update_of_ne hq]
      exact h.adj_iff p q

private theorem OrbitMatch.update_of_fresh {n s₁ e₁ s₂ e₂ v : ℕ} {a b : Fin v → Fin n}
    (h : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (i : Fin v) {c d : Fin n}
    (hc : ∀ j : Fin v, j ≠ i → a j ≠ c)
    (hd : ∀ j : Fin v, j ≠ i → b j ≠ d)
    (hiso : c.val < s₁ ↔ d.val < s₂)
    (hapex : s₁ + 2 * e₁ ≤ c.val ↔ s₂ + 2 * e₂ ≤ d.val)
    (hadj : ∀ j : Fin v, j ≠ i →
      ((apexMatchGraph n s₁ e₁).Adj c (a j) ↔ (apexMatchGraph n s₂ e₂).Adj d (b j))) :
    OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
      (Function.update a i c) (Function.update b i d) := by
  refine ⟨fun p q => ?_, fun p => ?_, fun p => ?_, fun p q => ?_⟩
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp only [hp, hq, Function.update_self]
    · simp only [hp, Function.update_self, Function.update_of_ne hq]
      exact iff_of_false (hc q hq).symm (hd q hq).symm
    · simp only [hq, Function.update_self, Function.update_of_ne hp]
      exact iff_of_false (hc p hp) (hd p hp)
    · simp only [Function.update_of_ne hp, Function.update_of_ne hq]
      exact h.eq_iff p q
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact hiso
    · simp only [Function.update_of_ne hp]
      exact h.iso_iff p
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact hapex
    · simp only [Function.update_of_ne hp]
      exact h.apex_iff p
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp only [hp, hq, Function.update_self, SimpleGraph.irrefl]
    · simp only [hp, Function.update_self, Function.update_of_ne hq]
      exact hadj q hq
    · simp only [hq, Function.update_self, Function.update_of_ne hp]
      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := apexMatchGraph n s₂ e₂)]
      exact hadj p hp
    · simp only [Function.update_of_ne hp, Function.update_of_ne hq]
      exact h.adj_iff p q

/-- Filtering two orbit-matched images by matching predicates gives equal cardinalities. -/
private theorem card_image_filter_eq {α β : Type*} [DecidableEq β]
    {E : Finset α} {a b : α → β} {P Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (heq : ∀ x ∈ E, ∀ y ∈ E, a x = a y ↔ b x = b y)
    (hpq : ∀ x ∈ E, P (a x) ↔ Q (b x)) :
    #((E.image a).filter P) = #((E.image b).filter Q) := by
  have h1 : (E.image a).filter P = (E.filter fun j => P (a j)).image a := by
    ext c
    simp only [mem_filter, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hj, rfl⟩, h⟩
      exact ⟨j, ⟨hj, h⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, h⟩
  have h2 : (E.image b).filter Q = (E.filter fun j => P (a j)).image b := by
    ext d
    simp only [mem_filter, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hj, rfl⟩, h⟩
      exact ⟨j, ⟨hj, (hpq j hj).2 h⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, (hpq j hj).1 h⟩
  rw [h1, h2]
  exact card_image_eq_of_eq_iff fun x hx y hy => heq x (mem_filter.1 hx).1 y (mem_filter.1 hy).1

open Classical in
/-- Region 1 transfer: already-pebbled vertices have matching truth values and equal filtered
counts. -/
private theorem reg_pebbled_transfer {n s₁ e₁ s₂ e₂ v : ℕ}
    (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
        (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    let Sa := (univ.erase i).image a
    let Sb := (univ.erase i).image b
    ((∃ c ∈ Sa, pG c) ↔ (∃ d ∈ Sb, pH d)) ∧ #(Sa.filter pG) = #(Sb.filter pH) := by
  refine ⟨?_, card_image_filter_eq (fun x _ y _ => hm.eq_iff x y)
    (fun j _ => hih _ _ (hm.update_of_mem i j))⟩
  constructor
  · rintro ⟨c, hc, hpc⟩
    rcases mem_image.1 hc with ⟨j, hj, rfl⟩
    exact ⟨b j, mem_image.2 ⟨j, hj, rfl⟩, (hih _ _ (hm.update_of_mem i j)).1 hpc⟩
  · rintro ⟨d, hd, hpd⟩
    rcases mem_image.1 hd with ⟨j, hj, rfl⟩
    exact ⟨a j, mem_image.2 ⟨j, hj, rfl⟩, (hih _ _ (hm.update_of_mem i j)).2 hpd⟩

open Classical in
/-- Region 2 transfer: unpebbled universal apexes have equal count and identical truth value. -/
private theorem reg_apex_transfer {n s₁ e₁ s₂ e₂ v : ℕ}
    (hB : s₁ + 2 * e₁ = s₂ + 2 * e₂)
    (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
        (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    let Sa := (univ.erase i).image a
    let Sb := (univ.erase i).image b
    let UAg := univ.filter fun c => c ∉ Sa ∧ s₁ + 2 * e₁ ≤ c.val
    let UAh := univ.filter fun d => d ∉ Sb ∧ s₂ + 2 * e₂ ≤ d.val
    ((∃ c ∈ UAg, pG c) ↔ (∃ d ∈ UAh, pH d)) ∧
      #(UAg.filter pG) % 2 = #(UAh.filter pH) % 2 := by
  intro Sa Sb UAg UAh
  have hUA_card : #UAg = #UAh := by
    let Ag : Finset (Fin n) := univ.filter fun c => s₁ + 2 * e₁ ≤ c.val
    let Ah : Finset (Fin n) := univ.filter fun d => s₂ + 2 * e₂ ≤ d.val
    have hAg_eq : Ag = Ah := by
      ext x
      simp only [Ag, Ah, mem_filter, hB]
    have hSaA : #(Sa ∩ Ag) = #(Sb ∩ Ah) := by
      have h1 : Sa ∩ Ag = Sa.filter fun c => s₁ + 2 * e₁ ≤ c.val := by
        ext c
        simp only [Ag, mem_inter, mem_filter, mem_univ, true_and]
      have h2 : Sb ∩ Ah = Sb.filter fun d => s₂ + 2 * e₂ ≤ d.val := by
        ext d
        simp only [Ah, mem_inter, mem_filter, mem_univ, true_and]
      rw [h1, h2]
      dsimp only [Sa, Sb]
      exact card_image_filter_eq (E := univ.erase i)
        (P := fun c : Fin n => s₁ + 2 * e₁ ≤ c.val)
        (Q := fun d : Fin n => s₂ + 2 * e₂ ≤ d.val)
        (fun x _ y _ => hm.eq_iff x y) (fun j _ => hm.apex_iff j)
    have hUAg : UAg = Ag \ (Sa ∩ Ag) := by
      ext c
      simp only [UAg, Ag, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    have hUAh : UAh = Ah \ (Sb ∩ Ah) := by
      ext d
      simp only [UAh, Ah, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hUAg, hUAh, Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hSaA, hAg_eq]
  refine exists_and_mod_two_of_const ?_
    (by rw [← Finset.card_pos, ← Finset.card_pos, hUA_card]) (congrArg (· % 2) hUA_card)
  intro c hc d hd
  have hc' := (mem_filter.1 hc).2
  have hd' := (mem_filter.1 hd).2
  refine hih c d (hm.update_of_fresh i
    (fun j hj heq => hc'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (fun j hj heq => hd'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (iff_of_false (by omega) (by omega)) (iff_of_true hc'.2 hd'.2) fun j hj => ?_)
  have hne_c : c ≠ a j := fun h => hc'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, h.symm⟩)
  have hne_d : d ≠ b j := fun h => hd'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, h.symm⟩)
  exact iff_of_true ⟨hne_c, Or.inl hc'.2⟩ ⟨hne_d, Or.inl hd'.2⟩

private theorem pairMate_mem_of_orbitMatch {n s₁ e₁ s₂ e₂ v : ℕ}
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    {E : Finset (Fin v)} {a b : Fin v → Fin n}
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    {j : Fin v} (haj : s₁ ≤ (a j).val ∧ (a j).val < s₁ + 2 * e₁)
    (hmem : pairMate n s₂ e₂ (b j) ∈ E.image b) :
    pairMate n s₁ e₁ (a j) ∈ E.image a := by
  have hbj := (hm.pair_iff j).1 haj
  rcases mem_image.1 hmem with ⟨j', hj', heq⟩
  have hadjH : (apexMatchGraph n s₂ e₂).Adj (b j) (b j') :=
    (adj_nonapex_iff_eq_pairMate hBn₂ hbj (heq ▸ (pairMate_mem_pair hBn₂ hbj).2)).2 heq
  have hadjG : (apexMatchGraph n s₁ e₁).Adj (a j) (a j') := (hm.adj_iff j j').2 hadjH
  have hlt' : (a j').val < s₁ + 2 * e₁ := by
    have hnot : ¬ s₂ + 2 * e₂ ≤ (b j').val :=
      heq ▸ not_le_of_gt (pairMate_mem_pair hBn₂ hbj).2
    exact lt_of_not_ge (mt (hm.apex_iff j').1 hnot)
  exact mem_image.2 ⟨j', hj', (adj_nonapex_iff_eq_pairMate hBn haj hlt').1 hadjG⟩

private theorem OrbitMatch.pairMate_notMem_iff {n s₁ e₁ s₂ e₂ v : ℕ}
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    {E : Finset (Fin v)} {a b : Fin v → Fin n}
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    {j : Fin v} (haj : s₁ ≤ (a j).val ∧ (a j).val < s₁ + 2 * e₁) :
    pairMate n s₁ e₁ (a j) ∉ E.image a ↔ pairMate n s₂ e₂ (b j) ∉ E.image b :=
  ⟨mt (pairMate_mem_of_orbitMatch hBn hBn₂ hm haj),
    mt (pairMate_mem_of_orbitMatch hBn₂ hBn hm.symm ((hm.pair_iff j).1 haj))⟩

private theorem OrbitMatch.adj_apex_iff_of_nonapex {n s₁ e₁ s₂ e₂ v : ℕ} {a b : Fin v → Fin n}
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    {c d : Fin n} (hc : c.val < s₁ + 2 * e₁) (hd : d.val < s₂ + 2 * e₂)
    {j : Fin v} (hap : s₁ + 2 * e₁ ≤ (a j).val) :
    (apexMatchGraph n s₁ e₁).Adj c (a j) ↔ (apexMatchGraph n s₂ e₂).Adj d (b j) := by
  have hap' := (hm.apex_iff j).1 hap
  have hne_c : c ≠ a j := fun h => by
    rw [← h] at hap
    omega
  have hne_d : d ≠ b j := fun h => by
    rw [← h] at hap'
    omega
  exact iff_of_true ⟨hne_c, Or.inr (Or.inl hap)⟩ ⟨hne_d, Or.inr (Or.inl hap')⟩

private theorem OrbitMatch.update_pairMate {n s₁ e₁ s₂ e₂ v : ℕ}
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (i : Fin v) {a b : Fin v → Fin n}
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    {j : Fin v} (haj : s₁ ≤ (a j).val ∧ (a j).val < s₁ + 2 * e₁)
    (hnotG : pairMate n s₁ e₁ (a j) ∉ (univ.erase i).image a) :
    OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
      (Function.update a i (pairMate n s₁ e₁ (a j)))
      (Function.update b i (pairMate n s₂ e₂ (b j))) := by
  have hbj := (hm.pair_iff j).1 haj
  have hnotH := (hm.pairMate_notMem_iff hBn hBn₂ haj).1 hnotG
  have hmc := pairMate_mem_pair hBn haj
  have hmd := pairMate_mem_pair hBn₂ hbj
  refine hm.update_of_fresh i
    (fun l hl heq => hnotG (mem_image.2 ⟨l, mem_erase.2 ⟨hl, mem_univ l⟩, heq⟩))
    (fun l hl heq => hnotH (mem_image.2 ⟨l, mem_erase.2 ⟨hl, mem_univ l⟩, heq⟩))
    (iff_of_false (by omega) (by omega)) (iff_of_false (by omega) (by omega)) fun l _ => ?_
  by_cases hap : s₁ + 2 * e₁ ≤ (a l).val
  · exact hm.adj_apex_iff_of_nonapex hmc.2 hmd.2 hap
  · have hap' : ¬ s₂ + 2 * e₂ ≤ (b l).val := mt (hm.apex_iff l).2 hap
    rw [adj_nonapex_iff_eq_pairMate hBn hmc (lt_of_not_ge hap),
      adj_nonapex_iff_eq_pairMate hBn₂ hmd (lt_of_not_ge hap'),
      pairMate_invol hBn haj, pairMate_invol hBn₂ hbj]
    exact hm.eq_iff l j

private theorem mateSet_eq_image {n s e v : ℕ} (hBn : s + 2 * e ≤ n)
    (E : Finset (Fin v)) (a : Fin v → Fin n) :
    (univ.filter fun c : Fin n =>
      c ∉ E.image a ∧ s ≤ c.val ∧ c.val < s + 2 * e ∧ pairMate n s e c ∈ E.image a) =
      (E.filter fun j => s ≤ (a j).val ∧ (a j).val < s + 2 * e ∧
        pairMate n s e (a j) ∉ E.image a).image (fun j => pairMate n s e (a j)) := by
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hcnot, hcs, hclt, hcm⟩
    rcases hcm with ⟨j, hj, heq⟩
    have hmc := pairMate_mem_pair hBn ⟨hcs, hclt⟩
    have hinv := pairMate_invol hBn ⟨hcs, hclt⟩
    rw [← heq] at hmc hinv
    exact ⟨j, ⟨hj, hmc.1, hmc.2, hinv.symm ▸ hcnot⟩, hinv⟩
  · rintro ⟨j, ⟨hj, h1, h2, hnot⟩, rfl⟩
    have hmc := pairMate_mem_pair hBn ⟨h1, h2⟩
    refine ⟨hnot, hmc.1, hmc.2, ?_⟩
    rw [pairMate_invol hBn ⟨h1, h2⟩]
    exact ⟨j, hj, rfl⟩

open Classical in
/-- Region 3 transfer: unpebbled mates of singly-pebbled `K₂` pairs correspond bijectively. -/
private theorem reg_mate_transfer {n s₁ e₁ s₂ e₂ v : ℕ}
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
        (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    let Sa := (univ.erase i).image a
    let Sb := (univ.erase i).image b
    let UMg := univ.filter fun c =>
      c ∉ Sa ∧ s₁ ≤ c.val ∧ c.val < s₁ + 2 * e₁ ∧ pairMate n s₁ e₁ c ∈ Sa
    let UMh := univ.filter fun d =>
      d ∉ Sb ∧ s₂ ≤ d.val ∧ d.val < s₂ + 2 * e₂ ∧ pairMate n s₂ e₂ d ∈ Sb
    ((∃ c ∈ UMg, pG c) ↔ (∃ d ∈ UMh, pH d)) ∧ #(UMg.filter pG) = #(UMh.filter pH) := by
  intro Sa Sb UMg UMh
  let E : Finset (Fin v) := univ.erase i
  let Fm : Finset (Fin v) := E.filter fun j =>
    s₁ ≤ (a j).val ∧ (a j).val < s₁ + 2 * e₁ ∧ pairMate n s₁ e₁ (a j) ∉ Sa
  have hUMg_eq : UMg = Fm.image (fun j => pairMate n s₁ e₁ (a j)) := mateSet_eq_image hBn E a
  have hFm_eq : Fm = E.filter fun j =>
      s₂ ≤ (b j).val ∧ (b j).val < s₂ + 2 * e₂ ∧ pairMate n s₂ e₂ (b j) ∉ Sb := by
    ext j
    simp only [Fm, mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1, h2, hnot⟩
      have hbj := (hm.pair_iff j).1 ⟨h1, h2⟩
      exact ⟨hbj.1, hbj.2, (hm.pairMate_notMem_iff hBn hBn₂ ⟨h1, h2⟩).1 hnot⟩
    · rintro ⟨h1, h2, hnot⟩
      have haj := (hm.pair_iff j).2 ⟨h1, h2⟩
      exact ⟨haj.1, haj.2, (hm.pairMate_notMem_iff hBn hBn₂ haj).2 hnot⟩
  have hUMh_eq : UMh = Fm.image (fun j => pairMate n s₂ e₂ (b j)) := by
    rw [hFm_eq]
    exact mateSet_eq_image hBn₂ E b
  have hp_iff : ∀ j ∈ Fm, pG (pairMate n s₁ e₁ (a j)) ↔ pH (pairMate n s₂ e₂ (b j)) :=
    fun j hj => by
      have hj' := (mem_filter.1 hj).2
      exact hih _ _ (hm.update_pairMate hBn hBn₂ i ⟨hj'.1, hj'.2.1⟩ hj'.2.2)
  have hpair_eq : ∀ x ∈ Fm, ∀ y ∈ Fm,
      pairMate n s₁ e₁ (a x) = pairMate n s₁ e₁ (a y) ↔
        pairMate n s₂ e₂ (b x) = pairMate n s₂ e₂ (b y) := fun x hx y hy => by
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    have hL : pairMate n s₁ e₁ (a x) = pairMate n s₁ e₁ (a y) ↔ a x = a y :=
      ⟨fun h => by
        have h' := congrArg (pairMate n s₁ e₁) h
        rwa [pairMate_invol hBn ⟨hx'.1, hx'.2.1⟩, pairMate_invol hBn ⟨hy'.1, hy'.2.1⟩] at h',
        congrArg _⟩
    have hR : pairMate n s₂ e₂ (b x) = pairMate n s₂ e₂ (b y) ↔ b x = b y :=
      ⟨fun h => by
        have h' := congrArg (pairMate n s₂ e₂) h
        rwa [pairMate_invol hBn₂ ((hm.pair_iff x).1 ⟨hx'.1, hx'.2.1⟩),
          pairMate_invol hBn₂ ((hm.pair_iff y).1 ⟨hy'.1, hy'.2.1⟩)] at h',
        congrArg _⟩
    rw [hL, hR]
    exact hm.eq_iff x y
  rw [hUMg_eq, hUMh_eq]
  refine ⟨?_, card_image_filter_eq hpair_eq hp_iff⟩
  constructor
  · rintro ⟨c, hc, hpc⟩
    rcases mem_image.1 hc with ⟨j, hj, rfl⟩
    exact ⟨pairMate n s₂ e₂ (b j), mem_image.2 ⟨j, hj, rfl⟩, (hp_iff j hj).1 hpc⟩
  · rintro ⟨d, hd, hpd⟩
    rcases mem_image.1 hd with ⟨j, hj, rfl⟩
    exact ⟨pairMate n s₁ e₁ (a j), mem_image.2 ⟨j, hj, rfl⟩, (hp_iff j hj).2 hpd⟩

open Classical in
/-- Region 4 transfer: completely unpebbled `K₂` pairs are nonempty and even on both sides. -/
private theorem reg_pair_transfer {n s₁ e₁ s₂ e₂ v : ℕ}
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (he1 : #((univ.erase i).image a) < e₁) (he2 : #((univ.erase i).image b) < e₂)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
        (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    let Sa := (univ.erase i).image a
    let Sb := (univ.erase i).image b
    let UPg := univ.filter fun c =>
      c ∉ Sa ∧ s₁ ≤ c.val ∧ c.val < s₁ + 2 * e₁ ∧ pairMate n s₁ e₁ c ∉ Sa
    let UPh := univ.filter fun d =>
      d ∉ Sb ∧ s₂ ≤ d.val ∧ d.val < s₂ + 2 * e₂ ∧ pairMate n s₂ e₂ d ∉ Sb
    ((∃ c ∈ UPg, pG c) ↔ (∃ d ∈ UPh, pH d)) ∧
      #(UPg.filter pG) % 2 = #(UPh.filter pH) % 2 := by
  intro Sa Sb UPg UPh
  refine exists_and_mod_two_of_const ?_
    (iff_of_true (unpebbled_pairs_nonempty Sa hBn he1) (unpebbled_pairs_nonempty Sb hBn₂ he2))
    (by rw [unpebbled_pairs_even Sa hBn, unpebbled_pairs_even Sb hBn₂])
  intro c hc d hd
  have hc' := (mem_filter.1 hc).2
  have hd' := (mem_filter.1 hd).2
  refine hih c d (hm.update_of_fresh i
    (fun j hj heq => hc'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (fun j hj heq => hd'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (iff_of_false (by omega) (by omega)) (iff_of_false (by omega) (by omega)) fun j hj => ?_)
  by_cases hap : s₁ + 2 * e₁ ≤ (a j).val
  · exact hm.adj_apex_iff_of_nonapex hc'.2.2.1 hd'.2.2.1 hap
  · have hap' : ¬ s₂ + 2 * e₂ ≤ (b j).val := mt (hm.apex_iff j).2 hap
    rw [adj_nonapex_iff_eq_pairMate hBn ⟨hc'.2.1, hc'.2.2.1⟩ (lt_of_not_ge hap),
      adj_nonapex_iff_eq_pairMate hBn₂ ⟨hd'.2.1, hd'.2.2.1⟩ (lt_of_not_ge hap')]
    exact iff_of_false
      (fun h => hc'.2.2.2 (h ▸ mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, rfl⟩))
      (fun h => hd'.2.2.2 (h ▸ mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, rfl⟩))

open Classical in
/-- Region 5 transfer: unpebbled isolates are nonempty on both sides and differ in count by `2`. -/
private theorem reg_iso_transfer {n s₁ e₁ s₂ e₂ v : ℕ}
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n) (hs : s₂ = s₁ + 2)
    (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (hs1 : #((univ.erase i).image a) < s₁)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
        (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    let Sa := (univ.erase i).image a
    let Sb := (univ.erase i).image b
    let UIg := univ.filter fun c => c ∉ Sa ∧ c.val < s₁
    let UIh := univ.filter fun d => d ∉ Sb ∧ d.val < s₂
    ((∃ c ∈ UIg, pG c) ↔ (∃ d ∈ UIh, pH d)) ∧
      #(UIg.filter pG) % 2 = #(UIh.filter pH) % 2 := by
  intro Sa Sb UIg UIh
  have hUI_card : #UIh = #UIg + 2 ∧ 0 < #UIg := by
    let Ig : Finset (Fin n) := univ.filter fun c => c.val < s₁
    let Ih : Finset (Fin n) := univ.filter fun d => d.val < s₂
    have hSaI : #(Sa ∩ Ig) = #(Sb ∩ Ih) := by
      have h1 : Sa ∩ Ig = Sa.filter fun c => c.val < s₁ := by
        ext c
        simp only [Ig, mem_inter, mem_filter, mem_univ, true_and]
      have h2 : Sb ∩ Ih = Sb.filter fun d => d.val < s₂ := by
        ext d
        simp only [Ih, mem_inter, mem_filter, mem_univ, true_and]
      rw [h1, h2]
      dsimp only [Sa, Sb]
      exact card_image_filter_eq (E := univ.erase i)
        (P := fun c : Fin n => c.val < s₁) (Q := fun d : Fin n => d.val < s₂)
        (fun x _ y _ => hm.eq_iff x y) (fun j _ => hm.iso_iff j)
    have hUIg : UIg = Ig \ (Sa ∩ Ig) := by
      ext c
      simp only [UIg, Ig, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    have hUIh : UIh = Ih \ (Sb ∩ Ih) := by
      ext d
      simp only [UIh, Ih, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    have hSaI_le : #(Sa ∩ Ig) ≤ #Sa := Finset.card_le_card Finset.inter_subset_left
    have hSa_lt : #Sa < s₁ := hs1
    have hIg_card : #Ig = s₁ := Fin.card_filter_val_lt_of_le (by omega)
    have hIh_card : #Ih = s₂ := Fin.card_filter_val_lt_of_le (by omega)
    rw [hUIg, hUIh, Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hIg_card, hIh_card, ← hSaI]
    exact ⟨by omega, by omega⟩
  refine exists_and_mod_two_of_const ?_
    (iff_of_true (Finset.card_pos.1 hUI_card.2) (Finset.card_pos.1 (by omega))) (by omega)
  intro c hc d hd
  have hc' := (mem_filter.1 hc).2
  have hd' := (mem_filter.1 hd).2
  refine hih c d (hm.update_of_fresh i
    (fun j hj heq => hc'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (fun j hj heq => hd'.1 (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (iff_of_true hc'.2 hd'.2) (iff_of_false (by omega) (by omega)) fun j _ => ?_)
  by_cases hap : s₁ + 2 * e₁ ≤ (a j).val
  · exact hm.adj_apex_iff_of_nonapex (by omega) (by omega) hap
  · have hap' : ¬ s₂ + 2 * e₂ ≤ (b j).val := mt (hm.apex_iff j).2 hap
    refine iff_of_false ?_ ?_
    · rintro ⟨_, h1 | h2 | ⟨h3, _, _⟩⟩ <;> omega
    · rintro ⟨_, h1 | h2 | ⟨h3, _, _⟩⟩ <;> omega

/-- Every vertex of `apexMatchGraph n s e` lies in exactly one of the five partition regions
relative to a pebbled set `S`: pebbled, unpebbled apex, unpebbled mate of a pebbled pair vertex,
unpebbled pair vertex with unpebbled mate, or unpebbled isolate. -/
private theorem apexMatch_five_parts_cover (n s e : ℕ) (S : Finset (Fin n)) (c : Fin n) :
    c ∈ S ∨
      c ∈ (univ.filter fun x : Fin n => x ∉ S ∧ s + 2 * e ≤ x.val) ∨
      c ∈ (univ.filter fun x : Fin n =>
        x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∈ S) ∨
      c ∈ (univ.filter fun x : Fin n =>
        x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∉ S) ∨
      c ∈ (univ.filter fun x : Fin n => x ∉ S ∧ x.val < s) := by
  by_cases h1 : c ∈ S
  · exact Or.inl h1
  · by_cases h2 : s + 2 * e ≤ c.val
    · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ c, h1, h2⟩))
    · by_cases h3 : s ≤ c.val
      · by_cases h4 : pairMate n s e c ∈ S
        · exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨mem_univ c, h1, h3, by omega, h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (mem_filter.2 ⟨mem_univ c, h1, h3, by omega, h4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.2 ⟨mem_univ c, h1, by omega⟩))))

private theorem exists_apexMatch_five_parts_iff (n s e : ℕ) (S : Finset (Fin n))
    (P : Fin n → Prop) :
    (∃ c, P c) ↔
      (∃ c ∈ S, P c) ∨
      (∃ c ∈ univ.filter fun x : Fin n => x ∉ S ∧ s + 2 * e ≤ x.val, P c) ∨
      (∃ c ∈ univ.filter fun x : Fin n =>
        x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∈ S, P c) ∨
      (∃ c ∈ univ.filter fun x : Fin n =>
        x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∉ S, P c) ∨
      (∃ c ∈ univ.filter fun x : Fin n => x ∉ S ∧ x.val < s, P c) := by
  constructor
  · rintro ⟨c, hpc⟩
    rcases apexMatch_five_parts_cover n s e S c with h | h | h | h | h
    · exact Or.inl ⟨c, h, hpc⟩
    · exact Or.inr (Or.inl ⟨c, h, hpc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, h, hpc⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, h, hpc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h, hpc⟩)))
  · rintro (⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, _, h⟩) <;> exact ⟨c, h⟩

open Classical in
private theorem card_subtype_apexMatch_five_parts (n s e : ℕ) (S : Finset (Fin n))
    (P : Fin n → Prop) :
    Nat.card {x : Fin n // P x} =
      #(S.filter P) +
      #((univ.filter fun x : Fin n => x ∉ S ∧ s + 2 * e ≤ x.val).filter P) +
      #((univ.filter fun x : Fin n =>
          x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∈ S).filter P) +
      #((univ.filter fun x : Fin n =>
          x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∉ S).filter P) +
      #((univ.filter fun x : Fin n => x ∉ S ∧ x.val < s).filter P) := by
  let R1 := S
  let R2 := univ.filter fun x : Fin n => x ∉ S ∧ s + 2 * e ≤ x.val
  let R3 := univ.filter fun x : Fin n =>
    x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∈ S
  let R4 := univ.filter fun x : Fin n =>
    x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∉ S
  let R5 := univ.filter fun x : Fin n => x ∉ S ∧ x.val < s
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have huniv : (univ : Finset (Fin n)) = (((R1 ∪ R2) ∪ R3) ∪ R4) ∪ R5 := by
    ext x
    simp only [mem_univ, mem_union, true_iff]
    rcases apexMatch_five_parts_cover n s e S x with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  change #(univ.filter P) =
      #(R1.filter P) + #(R2.filter P) + #(R3.filter P) + #(R4.filter P) + #(R5.filter P)
  have hpart : univ.filter P =
      (((R1.filter P ∪ R2.filter P) ∪ R3.filter P) ∪ R4.filter P) ∪ R5.filter P := by
    rw [huniv, Finset.filter_union, Finset.filter_union, Finset.filter_union, Finset.filter_union]
  rw [hpart]
  have df : ∀ {A B : Finset (Fin n)}, Disjoint A B → Disjoint (A.filter P) (B.filter P) :=
    fun h => h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have d12 : Disjoint R1 R2 := Finset.disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h2).2.1 h1
  have d13 : Disjoint R1 R3 := Finset.disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h2).2.1 h1
  have d14 : Disjoint R1 R4 := Finset.disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h2).2.1 h1
  have d15 : Disjoint R1 R5 := Finset.disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h2).2.1 h1
  have d23 : Disjoint R2 R3 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have d24 : Disjoint R2 R4 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have d25 : Disjoint R2 R5 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have d34 : Disjoint R3 R4 := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.2.2.2 h1.2.2.2
  have d35 : Disjoint R3 R5 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have d45 : Disjoint R4 R5 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact df d12
  · exact Finset.disjoint_union_left.2 ⟨df d13, df d23⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨df d14, df d24⟩, df d34⟩
  · exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨df d15, df d25⟩, df d35⟩, df d45⟩

/-- Quantifier transfer step for `FO + MOD_2` on `apexMatchGraph n s₁ e₁` vs
`apexMatchGraph n s₂ e₂` given orbit-matched assignments with fewer than `r` pebbled vertices. -/
private theorem quant_step_apexMatch
    {n r s₁ e₁ s₂ e₂ v : ℕ}
    (hB : s₁ + 2 * e₁ = s₂ + 2 * e₂) (hBn : s₁ + 2 * e₁ ≤ n)
    (hs : s₂ = s₁ + 2) (hr_s : r ≤ s₁) (hr_e1 : r ≤ e₁) (hr_e2 : r ≤ e₂)
    (q : ModTwoQuant) (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b)
    (hSa_lt : #((univ.erase i).image a) < r)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
        (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    Quantifier.eval q pG ↔ Quantifier.eval q pH := by
  classical
  have hBn₂ : s₂ + 2 * e₂ ≤ n := hB ▸ hBn
  let Sa : Finset (Fin n) := (univ.erase i).image a
  let Sb : Finset (Fin n) := (univ.erase i).image b
  have hSa_eq_Sb : #Sa = #Sb := card_image_eq_of_eq_iff fun x _ y _ => hm.eq_iff x y
  change #Sa < r at hSa_lt
  have hreg1 := reg_pebbled_transfer i a b hm pG pH hih
  have hreg2 := reg_apex_transfer hB i a b hm pG pH hih
  have hreg3 := reg_mate_transfer hBn hBn₂ i a b hm pG pH hih
  have hreg4 := reg_pair_transfer hBn hBn₂ i a b hm
    (lt_of_lt_of_le hSa_lt hr_e1) (lt_of_lt_of_le (hSa_eq_Sb ▸ hSa_lt) hr_e2) pG pH hih
  have hreg5 := reg_iso_transfer hBn hBn₂ hs i a b hm
    (lt_of_lt_of_le hSa_lt hr_s) pG pH hih
  cases q with
  | ex =>
    change (∃ c, pG c) ↔ (∃ d, pH d)
    rw [exists_apexMatch_five_parts_iff n s₁ e₁ Sa pG,
      exists_apexMatch_five_parts_iff n s₂ e₂ Sb pH]
    exact or_congr hreg1.1 (or_congr hreg2.1 (or_congr hreg3.1 (or_congr hreg4.1 hreg5.1)))
  | modTwo =>
    change Odd (Nat.card {c : Fin n // pG c}) ↔ Odd (Nat.card {d : Fin n // pH d})
    rw [card_subtype_apexMatch_five_parts n s₁ e₁ Sa pG,
      card_subtype_apexMatch_five_parts n s₂ e₂ Sb pH, Nat.odd_iff, Nat.odd_iff]
    have h1 := hreg1.2
    have h2 := hreg2.2
    have h3 := hreg3.2
    have h4 := hreg4.2
    have h5 := hreg5.2
    dsimp only [Sa, Sb] at *
    omega

/-- Structural induction proving `FO + MOD_2` indistinguishability of `apexMatchGraph n s₁ e₁`
and `apexMatchGraph n s₂ e₂` at orbit-matched assignments within budget `r`. -/
private theorem realize_foModTwo_apexMatch_iff
    {n r s₁ e₁ s₂ e₂ v : ℕ}
    (hB : s₁ + 2 * e₁ = s₂ + 2 * e₂) (hBn : s₁ + 2 * e₁ ≤ n)
    (hs : s₂ = s₁ + 2) (hr_s : r ≤ s₁) (hr_e1 : r ≤ e₁) (hr_e2 : r ≤ e₂)
    (ψ : GenFormula ModTwoQuant Language.graph v) :
    ∀ (a b : Fin v → Fin n),
      OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂) a b →
      #(univ.image a) + ψ.quantifierRank ≤ r →
      ((letI := (apexMatchGraph n s₁ e₁).structure; ψ.Realize a) ↔
       (letI := (apexMatchGraph n s₂ e₂).structure; ψ.Realize b)) := by
  induction ψ with
  | falsum =>
    intro a b _ _
    simp only [GenFormula.realize_falsum]
  | equal i j =>
    intro a b hm _
    simp only [GenFormula.realize_equal]
    exact hm.eq_iff i j
  | rel R f =>
    intro a b hm _
    simp only [GenFormula.realize_rel]
    cases R
    exact hm.adj_iff (f 0) (f 1)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro a b hm hbud
    simp only [GenFormula.quantifierRank_imp] at hbud
    simp only [GenFormula.realize_imp]
    exact imp_congr (ih₁ a b hm (by omega)) (ih₂ a b hm (by omega))
  | quant q i ψ' ih =>
    intro a b hm hbud
    simp only [GenFormula.quantifierRank_quant] at hbud
    simp only [GenFormula.realize_quant]
    have hSa_lt : #((univ.erase i).image a) < r := by
      have hle : #((univ.erase i).image a) ≤ #(univ.image a) :=
        Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset i univ))
      omega
    refine quant_step_apexMatch hB hBn hs hr_s hr_e1 hr_e2 q i a b hm hSa_lt _ _ fun c d hcd => ?_
    refine ih _ _ hcd ?_
    have hsub : univ.image (Function.update a i c) ⊆ insert c (univ.image a) := by
      intro x hx
      rcases mem_image.1 hx with ⟨j, -, rfl⟩
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, mem_insert, true_or]
      · rw [Function.update_of_ne hji]
        exact Finset.mem_insert_of_mem (mem_image.2 ⟨j, mem_univ j, rfl⟩)
    finset_card [hsub]

open Classical in
/-- **Unordered `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`)**:
for every `k ≥ 2`, `v : ℕ`, and `v`-variable `FO + MOD_2` formula `φ` over unordered graphs, there
exist equal-size finite graphs `G, H` on `Fin n` with `#K_k(G)` odd and `#K_k(H)` even on which
`φ` agrees. -/
theorem exists_foModTwo_equiv_odd_even_cliqueCount {k v : ℕ} (hk : 2 ≤ k)
    (φ : GenFormula ModTwoQuant Language.graph v) :
    ∃ (n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n)),
      Odd #(G.cliqueFinset k) ∧
      Even #(H.cliqueFinset k) ∧
      ((letI := G.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := H.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n)))) := by
  let r := φ.quantifierRank + 1
  let s₁ := 2 * r + 1
  let e₁ := 2 * r + 3
  let s₂ := 2 * r + 3
  let e₂ := 2 * r + 2
  let n := k + 6 * r + 5
  have hn : 0 < n := by omega
  let G := apexMatchGraph n s₁ e₁
  let H := apexMatchGraph n s₂ e₂
  have hGcard : #(G.cliqueFinset k) = e₁ := card_cliqueFinset_apexMatchGraph hk (by omega)
  have hHcard : #(H.cliqueFinset k) = e₂ := card_cliqueFinset_apexMatchGraph hk (by omega)
  have hGodd : Odd #(G.cliqueFinset k) := by
    rw [hGcard]
    exact ⟨r + 1, by omega⟩
  have hHeven : Even #(H.cliqueFinset k) := by
    rw [hHcard]
    exact ⟨r + 1, by omega⟩
  have hm0 : OrbitMatch (n := n) (s₁ := s₁) (e₁ := e₁) (s₂ := s₂) (e₂ := e₂)
      (fun _ : Fin v => (⟨0, hn⟩ : Fin n)) (fun _ : Fin v => (⟨0, hn⟩ : Fin n)) := by
    refine ⟨fun _ _ => Iff.rfl,
      fun _ => iff_of_true (by dsimp only; omega) (by dsimp only; omega),
      fun _ => iff_of_false (by dsimp only; omega) (by dsimp only; omega),
      fun _ _ => iff_of_false ((apexMatchGraph n s₁ e₁).loopless.irrefl _)
        ((apexMatchGraph n s₂ e₂).loopless.irrefl _)⟩
  have hbud0 : #(univ.image (fun _ : Fin v => (⟨0, hn⟩ : Fin n))) + φ.quantifierRank ≤ r := by
    have hsub : univ.image (fun _ : Fin v => (⟨0, hn⟩ : Fin n)) ⊆ {(⟨0, hn⟩ : Fin n)} := by
      intro x hx
      rcases mem_image.1 hx with ⟨_, -, rfl⟩
      exact mem_singleton_self _
    have hle : #(univ.image (fun _ : Fin v => (⟨0, hn⟩ : Fin n))) ≤ 1 :=
      (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    omega
  refine ⟨n, hn, G, H, hGodd, hHeven,
    realize_foModTwo_apexMatch_iff (n := n) (r := r) (s₁ := s₁) (e₁ := e₁)
      (s₂ := s₂) (e₂ := e₂) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      φ (fun _ => ⟨0, hn⟩) (fun _ => ⟨0, hn⟩) hm0 hbud0⟩

end FoModTwoUndefinability

end Cslib.Logic.FO.FiniteVariable
