/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.ExtendedFormulation.Matching.Polytope
public import Mathlib.Basic.Real.Basic

/-!
# Rothvoss parameter bundle, global sets, and ordered vertex partitions

This module formalizes the parameter bundle, global matching/cut families, uniform slice measures,
ordered vertex partitions, and partition-respecting cut/matching dichotomy from T. Rothvoss,
*The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19 (2017),
`arXiv:1311.2369v4`, Sections 2 and 3.1-3.2 (pp. 7-10).

## Parameter boundary (`7 ≤ k`)

For odd integers `k` and `m`, Rothvoss sets `n = 3 * m * (k - 3) + 2 * k` and
`t = ((m + 1) / 2) * (k - 3) + 3`. A cut `U ∈ U_all(T)` uses `s` full `A`-blocks of size `k - 3`
plus `|U ∩ C| ≤ k` vertices of `C`, so `|U ∩ C| = ((m + 1) / 2 - s) * (k - 3) + 3`. Setting
`s = (m + 1) / 2 + 1` gives `|U ∩ C| = 6 - k`, which is nonnegative at `k = 5` (`|U ∩ C| = 1`).
Enforcing `7 ≤ k` (which includes `k = 501`) ensures `6 - k < 0` and yields the exact dichotomy
`|U ∩ C| ∈ {3, k}` (`card_inter_C_mem_three_or_k`).

## Main definitions

* `RothvossParams`: parameter bundle `(k, m)` with `Odd k`, `7 ≤ k`, `Odd m`, and derived
  `n`, `t`, `blockSize`, `halfM`.
* `Mall`, `Uall`, `QSet`, `MatchingRectangle`, `mu`: global perfect matchings, `t`-cuts,
  intersection slices `Q_ℓ`, rectangles `R = 𝒰 × ℳ`, and uniform measures `μ_ℓ(R)`.
* `RothvossPartition`: ordered partitions `T = (A_1, ..., A_m, C, D, B_1, ..., B_m)` of `Fin P.n`.
* `bipartiteEdges`, `bipartiteMatchings`, `MallRespect`, `UallRespect`: cross-set edges
  `C × D`, bipartite matchings on `(C, D)`, and partition-respecting matchings/cuts.

## Main results

* `qSet_nonempty`, `qSet_eq_empty_of_even`: exact nonemptiness for odd `ℓ ≤ P.t` and emptiness for
  even `ℓ`.
* `card_inter_C_mem_three_or_k`: every `U ∈ UallRespect T` satisfies `|U ∩ T.C| ∈ {3, P.k}`.
* `inter_cutEdges_subset_internalEdges_CD`, `inter_cutEdges_eq_of_bipartite`: cut edges of
  partition-respecting matchings and cuts lie inside `E(C ∪ D)` and match the induced `C × D`
  matching `H`.

## References

* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), `arXiv:1311.2369v4`, Sections 2 and 3.1-3.2 (pp. 7-10).
* [Edmonds1965] (odd-cut parity on perfect matchings).
* Builds on `Polytope.lean` in this directory (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching

section Params

/-- Parameter bundle `(k, m)` for Rothvoss's matching-polytope partition construction.
Requiring `7 ≤ k` excludes the degenerate `k = 5` case where `|U ∩ C| = 1` is possible. -/
structure RothvossParams where
  /-- Odd cut/block parameter `k ≥ 7` (instantiated at `k = 501` in the main theorem). -/
  k : ℕ
  /-- Odd number of `A`-blocks and `B`-blocks (`m ≥ 1`). -/
  m : ℕ
  /-- Parity hypothesis on `k`. -/
  hk_odd : Odd k
  /-- Lower bound `7 ≤ k` ensuring `|U ∩ C| ∈ {3, k}`. -/
  hk_ge : 7 ≤ k
  /-- Parity hypothesis on `m`. -/
  hm_odd : Odd m

namespace RothvossParams

/-- Size `k - 3` of each `A_i` block. -/
def blockSize (P : RothvossParams) : ℕ := P.k - 3

/-- Half-count `(m + 1) / 2` of `A`-blocks used in a `3`-intersection cut. -/
def halfM (P : RothvossParams) : ℕ := (P.m + 1) / 2

/-- Number of vertices `n = 3 * m * (k - 3) + 2 * k`. -/
def n (P : RothvossParams) : ℕ := 3 * P.m * (P.k - 3) + 2 * P.k

/-- Cut size `t = ((m + 1) / 2) * (k - 3) + 3`. -/
def t (P : RothvossParams) : ℕ := ((P.m + 1) / 2) * (P.k - 3) + 3

/-- Formula for `blockSize`. -/
@[simp, scoped grind =]
theorem blockSize_eq (P : RothvossParams) : P.blockSize = P.k - 3 := by rfl

/-- Formula for `halfM`. -/
@[simp, scoped grind =]
theorem halfM_eq (P : RothvossParams) : P.halfM = (P.m + 1) / 2 := by rfl

/-- Formula for `n`. -/
@[scoped grind =]
theorem n_eq (P : RothvossParams) : P.n = 3 * P.m * (P.k - 3) + 2 * P.k := by rfl

/-- Formula for `t`. -/
@[scoped grind =]
theorem t_eq (P : RothvossParams) : P.t = ((P.m + 1) / 2) * (P.k - 3) + 3 := by rfl

/-- `1 ≤ P.m` since `P.m` is odd. -/
theorem hm_pos (P : RothvossParams) : 1 ≤ P.m := by
  obtain ⟨r, hr⟩ := P.hm_odd
  omega

scoped grind_pattern hm_pos => P.m

/-- `4 ≤ P.blockSize` since `7 ≤ P.k`. -/
theorem four_le_blockSize (P : RothvossParams) : 4 ≤ P.blockSize := by
  have := P.hk_ge
  simp only [blockSize_eq]
  omega

scoped grind_pattern four_le_blockSize => P.blockSize

/-- `P.blockSize` is even. -/
theorem even_blockSize (P : RothvossParams) : Even P.blockSize := by
  obtain ⟨r, hr⟩ := P.hk_odd
  have := P.hk_ge
  refine ⟨r - 1, ?_⟩
  simp only [blockSize_eq]
  omega

/-- `2 * P.halfM = P.m + 1` since `P.m` is odd. -/
theorem two_mul_halfM (P : RothvossParams) : 2 * P.halfM = P.m + 1 := by
  obtain ⟨r, hr⟩ := P.hm_odd
  simp only [halfM_eq]
  omega

/-- `1 ≤ P.halfM`. -/
theorem one_le_halfM (P : RothvossParams) : 1 ≤ P.halfM := by
  have := P.two_mul_halfM
  have := P.hm_pos
  omega

/-- `P.halfM ≤ P.m`. -/
theorem halfM_le_m (P : RothvossParams) : P.halfM ≤ P.m := by
  have := P.two_mul_halfM
  have := P.hm_pos
  omega

scoped grind_pattern one_le_halfM => P.halfM
scoped grind_pattern halfM_le_m => P.halfM

/-- `P.n` is even. -/
theorem even_n (P : RothvossParams) : Even P.n := by
  obtain ⟨r, hr⟩ := P.even_blockSize
  refine ⟨3 * P.m * r + P.k, ?_⟩
  simp only [n_eq, blockSize_eq] at hr ⊢
  rw [hr]
  ring

/-- `4 ≤ P.n`. -/
theorem four_le_n (P : RothvossParams) : 4 ≤ P.n := by
  have := P.hk_ge
  simp only [n_eq]
  omega

/-- `P.t` is odd. -/
theorem odd_t (P : RothvossParams) : Odd P.t := by
  obtain ⟨r, hr⟩ := P.even_blockSize
  refine ⟨P.halfM * r + 1, ?_⟩
  simp only [t_eq, halfM_eq, blockSize_eq] at hr ⊢
  rw [hr]
  ring

/-- `P.k ≤ P.t`. -/
theorem k_le_t (P : RothvossParams) : P.k ≤ P.t := by
  have h1 := P.one_le_halfM
  have hk := P.hk_ge
  have hmul : 1 * (P.k - 3) ≤ P.halfM * (P.k - 3) := Nat.mul_le_mul_right _ h1
  simp only [t_eq, halfM_eq] at hmul ⊢
  omega

/-- `P.t + P.k ≤ P.n`. -/
theorem t_add_k_le_n (P : RothvossParams) : P.t + P.k ≤ P.n := by
  have hm := P.halfM_le_m
  have hk := P.hk_ge
  have hmul : P.halfM * (P.k - 3) ≤ P.m * (P.k - 3) := Nat.mul_le_mul_right _ hm
  have h3 : P.m * (P.k - 3) ≤ 3 * P.m * (P.k - 3) := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  simp only [t_eq, n_eq, halfM_eq] at hmul h3 ⊢
  omega

/-- `2 * P.t ≤ P.n`. -/
theorem two_mul_t_le_n (P : RothvossParams) : 2 * P.t ≤ P.n := by
  have h2 := P.two_mul_halfM
  have hk := P.hk_ge
  have hm := P.hm_pos
  have hmul : (P.m + 1) * (P.k - 3) ≤ 3 * P.m * (P.k - 3) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [t_eq, n_eq, halfM_eq] at h2 ⊢
  nlinarith

/-- `P.t ≤ P.n`. -/
theorem t_le_n (P : RothvossParams) : P.t ≤ P.n := by
  have := P.t_add_k_le_n
  omega

scoped grind_pattern k_le_t => P.t
scoped grind_pattern t_add_k_le_n => P.t

end RothvossParams

/-- Non-vacuity witness: `(k = 7, m = 1)` satisfies `RothvossParams`. -/
private example : RothvossParams :=
  ⟨7, 1, ⟨3, rfl⟩, le_rfl, ⟨0, rfl⟩⟩

end Params

section IntervalHelpers

private def finInterval (n a len : ℕ) (h : a + len ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin len)).image fun j => ⟨a + j.val, by omega⟩

private theorem card_finInterval (n a len : ℕ) (h : a + len ≤ n) :
    (finInterval n a len h).card = len := by
  rw [finInterval, Finset.card_image_of_injective]
  · simp
  · intro x y heq
    have hv : a + x.val = a + y.val := congrArg Fin.val heq
    exact Fin.ext (by omega)

private theorem mem_finInterval_iff {n a len : ℕ} {h : a + len ≤ n} {v : Fin n} :
    v ∈ finInterval n a len h ↔ a ≤ v.val ∧ v.val < a + len := by
  simp only [finInterval, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨h1, h2⟩ => ⟨⟨v.val - a, by omega⟩, Fin.ext ?_⟩⟩
  · have hv : a + j.val = v.val := congrArg Fin.val hj
    omega
  · dsimp
    omega

private theorem disjoint_finInterval {n a₁ l₁ a₂ l₂ : ℕ} {h₁ : a₁ + l₁ ≤ n} {h₂ : a₂ + l₂ ≤ n}
    (hsep : a₁ + l₁ ≤ a₂ ∨ a₂ + l₂ ≤ a₁) :
    Disjoint (finInterval n a₁ l₁ h₁) (finInterval n a₂ l₂ h₂) :=
  Finset.disjoint_left.2 fun _ hv₁ hv₂ => by
    rw [mem_finInterval_iff] at hv₁ hv₂
    omega

end IntervalHelpers

section BipartiteEdges

variable {V V₁ V₂ : Type*}

/-- The bipartite edge set `C × D`: edges of `K_V` with one endpoint in `C` and one in `D`. -/
def bipartiteEdges [DecidableEq V] (C D : Finset V) : Finset (CompleteEdge V) :=
  ((C ×ˢ D).filter fun q => q.1 ≠ q.2).attach.image fun p =>
    mkEdge (Finset.mem_filter.1 p.prop : p.val ∈ C ×ˢ D ∧ p.val.1 ≠ p.val.2).2

/-- `mkEdge h` lies in `bipartiteEdges C D` iff one endpoint is in `C` and the other in `D`. -/
@[simp, scoped grind =]
theorem mkEdge_mem_bipartiteEdges_iff [DecidableEq V] {C D : Finset V}
    {u v : V} (h : u ≠ v) :
    mkEdge h ∈ bipartiteEdges C D ↔ (u ∈ C ∧ v ∈ D) ∨ (u ∈ D ∧ v ∈ C) := by
  simp only [bipartiteEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨p, hp, heq⟩ => ?_, fun hcd => ?_⟩
  · obtain ⟨hprod, _⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hprod
    rcases (mkEdge_eq_iff _ _).1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h2, h1⟩
  · rcases hcd with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, h⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv, hu⟩, h.symm⟩,
        mkEdge_symm h.symm⟩

/-- Membership characterization for `bipartiteEdges C D`. -/
theorem mem_bipartiteEdges_iff [DecidableEq V] {C D : Finset V} {e : CompleteEdge V} :
    e ∈ bipartiteEdges C D ↔ ∃ u ∈ C, ∃ v ∈ D, e.val = s(u, v) := by
  induction e using CompleteEdge.ind with
  | h a b hab =>
    rw [mkEdge_mem_bipartiteEdges_iff, mkEdge_val]
    exact ⟨fun h => h.elim (fun ⟨ha, hb⟩ => ⟨a, ha, b, hb, rfl⟩)
        (fun ⟨ha, hb⟩ => ⟨b, hb, a, ha, Sym2.eq_swap⟩),
      fun ⟨u, hu, v, hv, h⟩ => (Sym2.eq_iff.1 h).elim
        (fun ⟨ha, hb⟩ => .inl ⟨ha ▸ hu, hb ▸ hv⟩) (fun ⟨ha, hb⟩ => .inr ⟨ha ▸ hv, hb ▸ hu⟩)⟩

/-- Every edge between `C` and `D` lies inside `C ∪ D`. -/
theorem bipartiteEdges_subset_internalEdges_union [DecidableEq V] (C D : Finset V) :
    bipartiteEdges C D ⊆ internalEdges (C ∪ D) := fun _ he => by
  obtain ⟨u, hu, v, hv, hval⟩ := mem_bipartiteEdges_iff.1 he
  refine mem_internalEdges_iff.2 fun w hw => ?_
  rcases Sym2.mem_iff.1 (hval ▸ hw) with rfl | rfl
  · exact Finset.mem_union_left D hu
  · exact Finset.mem_union_right C hv

/-- If `C` and `D` are disjoint, every edge between `C` and `D` crosses `C`. -/
theorem bipartiteEdges_subset_cutEdges [Fintype V] [DecidableEq V] {C D : Finset V}
    (hCD : Disjoint C D) : bipartiteEdges C D ⊆ cutEdges C := fun _ he =>
  let ⟨u, hu, v, hv, hval⟩ := mem_bipartiteEdges_iff.1 he
  mem_cutEdges_iff.2 ⟨u, hu, v, Finset.disjoint_right.1 hCD hv, hval⟩

/-- `mapEdges e` transports `bipartiteEdges C D`. -/
@[simp, scoped grind =]
theorem mapEdges_bipartiteEdges [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (C D : Finset V₁) :
    mapEdges e (bipartiteEdges C D) =
      bipartiteEdges (C.map e.toEmbedding) (D.map e.toEmbedding) := by
  ext a
  induction a using CompleteEdge.ind with
  | h x y hxy =>
    have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    have hmk : mkEdge hxy = mkEdge (e.injective.ne hne) := Subtype.ext (by simp)
    rw [hmk, mkEdge_mem_mapEdges_iff hne]
    simp

end BipartiteEdges

section GlobalSets

variable (P : RothvossParams)

open scoped Classical in
/-- The set `M_all` of all perfect matchings in `K_{P.n}`. -/
noncomputable def Mall : Finset (Finset (CompleteEdge (Fin P.n))) :=
  Finset.univ.filter IsPerfectMatching

/-- The set `U_all` of all `P.t`-vertex subsets of `Fin P.n`. -/
def Uall : Finset (Finset (Fin P.n)) :=
  Finset.univ.filter fun U => U.card = P.t

/-- The slice `Q_ℓ = {(U, M) ∈ U_all × M_all | |M ∩ δ(U)| = ℓ}`. -/
noncomputable def QSet (ℓ : ℕ) :
    Finset (Finset (Fin P.n) × Finset (CompleteEdge (Fin P.n))) :=
  (Uall P ×ˢ Mall P).filter fun p => (p.2 ∩ cutEdges p.1).card = ℓ

/-- A combinatorial rectangle `R = 𝒰 × ℳ` over cuts and perfect matchings. -/
@[ext]
structure MatchingRectangle (P : RothvossParams) where
  /-- Cut family `𝒰`. -/
  cuts : Finset (Finset (Fin P.n))
  /-- Matching family `ℳ`. -/
  matchings : Finset (Finset (CompleteEdge (Fin P.n)))

/-- Uniform measure `μ_ℓ(R)` of a rectangle `R` on `Q_ℓ` (zero when `Q_ℓ = ∅`). -/
noncomputable def mu (ℓ : ℕ) (R : MatchingRectangle P) : ℝ :=
  (((QSet P ℓ).filter fun p => p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings).card : ℝ) /
    ((QSet P ℓ).card : ℝ)

variable {P}

/-- Unfolding formula for `mu P ℓ R`. -/
theorem mu_eq (ℓ : ℕ) (R : MatchingRectangle P) :
    mu P ℓ R = (((QSet P ℓ).filter fun p => p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings).card : ℝ) /
      ((QSet P ℓ).card : ℝ) := by rfl

/-- Membership characterization for `Mall P`. -/
@[simp, scoped grind =]
theorem mem_mall_iff {M : Finset (CompleteEdge (Fin P.n))} :
    M ∈ Mall P ↔ IsPerfectMatching M := by
  classical simp [Mall]

/-- Membership characterization for `Uall P`. -/
@[simp, scoped grind =]
theorem mem_uall_iff {U : Finset (Fin P.n)} : U ∈ Uall P ↔ U.card = P.t := by
  simp [Uall]

/-- Every cut `U ∈ Uall P` has odd cardinality. -/
theorem odd_card_of_mem_uall {U : Finset (Fin P.n)} (hU : U ∈ Uall P) : Odd U.card :=
  (mem_uall_iff.1 hU) ▸ P.odd_t

/-- Membership characterization for `QSet P ℓ`. -/
@[simp, scoped grind =]
theorem mem_qSet_iff {ℓ : ℕ} {p : Finset (Fin P.n) × Finset (CompleteEdge (Fin P.n))} :
    p ∈ QSet P ℓ ↔ p.1 ∈ Uall P ∧ p.2 ∈ Mall P ∧ (p.2 ∩ cutEdges p.1).card = ℓ := by
  simp [QSet, Finset.mem_product, and_assoc]

/-- `Mall P` is nonempty. -/
theorem mall_nonempty : (Mall P).Nonempty := by
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_even_card (V := Fin P.n) (by simpa using P.even_n)
  exact ⟨M, mem_mall_iff.2 hM⟩

/-- `Uall P` is nonempty. -/
theorem uall_nonempty : (Uall P).Nonempty :=
  ⟨finInterval P.n 0 P.t (by simpa using P.t_le_n),
    mem_uall_iff.2 (card_finInterval _ _ _ _)⟩

/-- For even `ℓ`, `QSet P ℓ = ∅` by odd-cut parity. -/
theorem qSet_eq_empty_of_even {ℓ : ℕ} (hℓ : Even ℓ) : QSet P ℓ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hU, hM, hcard⟩ := mem_qSet_iff.1 hp
  exact (Nat.not_even_iff_odd.2
    (hcard ▸ (mem_mall_iff.1 hM).odd_card_cut (odd_card_of_mem_uall hU))) hℓ

open scoped Classical in
/-- All `ℓ`-matchings in the complete bipartite graph `C × D`. -/
noncomputable def bipartiteMatchings (C D : Finset (Fin P.n)) (ℓ : ℕ) :
    Finset (Finset (CompleteEdge (Fin P.n))) :=
  ((bipartiteEdges C D).powersetCard ℓ).filter IsMatching

/-- Membership characterization for `bipartiteMatchings C D ℓ`. -/
@[simp, scoped grind =]
theorem mem_bipartiteMatchings_iff {C D : Finset (Fin P.n)} {ℓ : ℕ}
    {H : Finset (CompleteEdge (Fin P.n))} :
    H ∈ bipartiteMatchings C D ℓ ↔ IsMatching H ∧ H ⊆ bipartiteEdges C D ∧ H.card = ℓ := by
  classical simp [bipartiteMatchings, Finset.mem_powersetCard, and_comm]

private theorem exists_bipartite_matching {V : Type*} [DecidableEq V]
    {C D : Finset V} (hCD : Disjoint C D) {ℓ : ℕ} (hC : ℓ ≤ C.card) (hD : ℓ ≤ D.card) :
    ∃ H : Finset (CompleteEdge V), IsMatching H ∧ H ⊆ bipartiteEdges C D ∧ H.card = ℓ ∧
      (incidentVertices H ∩ C).card = ℓ ∧ (incidentVertices H ∩ D).card = ℓ := by
  obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq hC
  obtain ⟨D₀, hD₀sub, hD₀card⟩ := Finset.exists_subset_card_eq hD
  let eC : Fin ℓ ≃ {v // v ∈ C₀} := Fintype.equivOfCardEq (by simp [hC₀card])
  let eD : Fin ℓ ≃ {v // v ∈ D₀} := Fintype.equivOfCardEq (by simp [hD₀card])
  have hne (i : Fin ℓ) : (eC i).val ≠ (eD i).val := fun h =>
    Finset.disjoint_left.1 hCD (hC₀sub (eC i).prop) (h ▸ hD₀sub (eD i).prop)
  let H : Finset (CompleteEdge V) := Finset.univ.image fun i => mkEdge (hne i)
  have hHm : IsMatching H := isMatching_iff.2 fun e₁ h₁ e₂ h₂ v hv₁ hv₂ => by
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.1 h₂
    rcases (mem_mkEdge_iff _).1 hv₁ with rfl | rfl <;> rcases (mem_mkEdge_iff _).1 hv₂ with h | h
    · exact congrArg (fun i => mkEdge (hne i)) (eC.injective (Subtype.ext h))
    · exact (Finset.disjoint_left.1 hCD (hC₀sub (eC i₁).prop) (h ▸ hD₀sub (eD i₂).prop)).elim
    · exact (Finset.disjoint_left.1 hCD (hC₀sub (eC i₂).prop) (h ▸ hD₀sub (eD i₁).prop)).elim
    · exact congrArg (fun i => mkEdge (hne i)) (eD.injective (Subtype.ext h))
  have hHbip : H ⊆ bipartiteEdges C D := fun _ he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact (mkEdge_mem_bipartiteEdges_iff _).2 (.inl ⟨hC₀sub (eC i).prop, hD₀sub (eD i).prop⟩)
  have hHc : H.card = ℓ := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      rcases (mkEdge_eq_iff _ _).1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact eC.injective (Subtype.ext h1)
      · exact (Finset.disjoint_left.1 hCD (hC₀sub (eC i₁).prop) (h1 ▸ hD₀sub (eD i₂).prop)).elim
  have hV : incidentVertices H = C₀ ∪ D₀ := by
    ext v
    simp only [mem_incidentVertices_iff, H, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_union]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hv⟩ => ?_,
      fun hv => hv.elim
        (fun h => ⟨_, ⟨eC.symm ⟨v, h⟩, rfl⟩, by simp⟩)
        (fun h => ⟨_, ⟨eD.symm ⟨v, h⟩, rfl⟩, by simp⟩)⟩
    rcases (mem_mkEdge_iff _).1 hv with rfl | rfl
    · exact .inl (eC i).prop
    · exact .inr (eD i).prop
  have hC₀eq : incidentVertices H ∩ C = C₀ := by
    rw [hV, Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hC₀sub,
      Finset.disjoint_iff_inter_eq_empty.1 (hCD.symm.mono_left hD₀sub), Finset.union_empty]
  have hD₀eq : incidentVertices H ∩ D = D₀ := by
    rw [hV, Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hD₀sub,
      Finset.disjoint_iff_inter_eq_empty.1 (hCD.mono_left hC₀sub), Finset.empty_union]
  exact ⟨H, hHm, hHbip, hHc, hC₀eq ▸ hC₀card, hD₀eq ▸ hD₀card⟩

/-- For disjoint `C, D` with `ℓ ≤ |C|` and `ℓ ≤ |D|`, `bipartiteMatchings C D ℓ` is nonempty. -/
theorem bipartiteMatchings_nonempty {C D : Finset (Fin P.n)} (hCD : Disjoint C D) {ℓ : ℕ}
    (hC : ℓ ≤ C.card) (hD : ℓ ≤ D.card) : (bipartiteMatchings C D ℓ).Nonempty := by
  obtain ⟨H, hHm, hHbip, hHc, _, _⟩ := exists_bipartite_matching hCD hC hD
  exact ⟨H, mem_bipartiteMatchings_iff.2 ⟨hHm, hHbip, hHc⟩⟩

/-- For every odd `ℓ ≤ P.t`, the slice `QSet P ℓ` is nonempty. -/
theorem qSet_nonempty {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ_le : ℓ ≤ P.t) : (QSet P ℓ).Nonempty := by
  let U : Finset (Fin P.n) := finInterval P.n 0 P.t (by simpa using P.t_le_n)
  let Uc : Finset (Fin P.n) := Finset.univ \ U
  have hU_card : U.card = P.t := card_finInterval _ _ _ _
  have hUc_card : Uc.card = P.n - P.t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
  have hℓU : ℓ ≤ U.card := hU_card ▸ hℓ_le
  have hℓUc : ℓ ≤ Uc.card := by
    have h2t := P.two_mul_t_le_n
    rw [hUc_card]
    omega
  obtain ⟨H, hHm, hHbip, hHc, hVC, hVD⟩ := exists_bipartite_matching Finset.disjoint_sdiff hℓU hℓUc
  have hUrem_even : Even (U \ incidentVertices H).card := by
    have := Finset.card_sdiff_add_card_inter U (incidentVertices H)
    obtain ⟨a, ha⟩ := P.odd_t
    obtain ⟨b, hb⟩ := hℓ_odd
    rw [Finset.inter_comm, hVC, hU_card] at this
    exact ⟨a - b, by omega⟩
  have hVrem_even : Even (Uc \ incidentVertices H).card := by
    have := Finset.card_sdiff_add_card_inter Uc (incidentVertices H)
    obtain ⟨a, ha⟩ := P.even_n
    obtain ⟨b, hb⟩ := P.odd_t
    obtain ⟨c, hc⟩ := hℓ_odd
    rw [Finset.inter_comm, hVD, hUc_card] at this
    exact ⟨a - b - c - 1, by omega⟩
  obtain ⟨MU, hMUm, hMUin, hMUv⟩ := exists_isMatching_incidentVertices_eq hUrem_even
  obtain ⟨MV, hMVm, hMVin, hMVv⟩ := exists_isMatching_incidentVertices_eq hVrem_even
  let M := MU ∪ MV ∪ H
  have hdisj1 : Disjoint (incidentVertices MU) (incidentVertices MV) := by
    rw [hMUv, hMVv]
    exact Finset.disjoint_sdiff.mono Finset.sdiff_subset Finset.sdiff_subset
  have hdisj2 : Disjoint (incidentVertices (MU ∪ MV)) (incidentVertices H) := by
    rw [incidentVertices_union, hMUv, hMVv]
    exact Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩
  have hM_pm : IsPerfectMatching M := isPerfectMatching_iff.2
    ⟨(hMUm.union hMVm hdisj1).union hHm hdisj2, fun v => by
      by_cases hvH : v ∈ incidentVertices H
      · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hvH
        exact ⟨e, Finset.mem_union_right _ he, hve⟩
      · by_cases hvU : v ∈ U
        · have hv := hMUv.symm ▸ Finset.mem_sdiff.2 ⟨hvU, hvH⟩
          obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
          exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ he), hve⟩
        · have hv := hMVv.symm ▸ Finset.mem_sdiff.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvU⟩, hvH⟩
          obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
          exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ he), hve⟩⟩
  have hM_cut : M ∩ cutEdges U = H := by
    ext e
    simp only [M, Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨he, hcut⟩ => ?_, fun heH =>
      ⟨.inr heH, bipartiteEdges_subset_cutEdges Finset.disjoint_sdiff (hHbip heH)⟩⟩
    rcases he with (heU | heV) | heH
    · exact (Finset.disjoint_left.1 (disjoint_cutEdges_internalEdges U) hcut
        (internalEdges_mono Finset.sdiff_subset (hMUin heU))).elim
    · exact (Finset.disjoint_left.1 (disjoint_cutEdges_internalEdges Uc) (by rwa [cutEdges_compl])
        (internalEdges_mono Finset.sdiff_subset (hMVin heV))).elim
    · exact heH
  exact ⟨(U, M), mem_qSet_iff.2 ⟨mem_uall_iff.2 hU_card, mem_mall_iff.2 hM_pm, hM_cut ▸ hHc⟩⟩

/-- `0 ≤ mu P ℓ R`. -/
theorem mu_nonneg (ℓ : ℕ) (R : MatchingRectangle P) : 0 ≤ mu P ℓ R := by
  unfold mu
  positivity

/-- `mu P ℓ R ≤ 1`. -/
theorem mu_le_one (ℓ : ℕ) (R : MatchingRectangle P) : mu P ℓ R ≤ 1 := by
  unfold mu
  by_cases h0 : (QSet P ℓ).card = 0
  · simp [h0]
  · rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_filter_le _ _

/-- `mu P ℓ R = 0` for even `ℓ`. -/
theorem mu_eq_zero_of_even {ℓ : ℕ} (hℓ : Even ℓ) (R : MatchingRectangle P) : mu P ℓ R = 0 := by
  simp [mu, qSet_eq_empty_of_even hℓ]

/-- Characterization of `mu P ℓ R = 0`: no pair in `QSet P ℓ` belongs to `R`. -/
theorem mu_eq_zero_iff (ℓ : ℕ) (R : MatchingRectangle P) :
    mu P ℓ R = 0 ↔ ∀ U M, (U, M) ∈ QSet P ℓ → ¬ (U ∈ R.cuts ∧ M ∈ R.matchings) := by
  by_cases hemp : QSet P ℓ = ∅
  · simp [mu, hemp]
  · have hpos : (0 : ℝ) < ((QSet P ℓ).card : ℝ) :=
      Nat.cast_pos.2 (Finset.ne_empty_iff_nonempty.1 hemp).card_pos
    rw [mu, div_eq_zero_iff]
    simp only [hpos.ne', or_false, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Prod.forall]

end GlobalSets

section Partitions

/-- Ordered Rothvoss partition `T = (A_1, ..., A_m, C, D, B_1, ..., B_m)` of `Fin P.n`
(Rothvoss, Section 3.1, p. 9). Pairwise disjointness and the exact cardinalities automatically
force the blocks to cover `Finset.univ`. -/
@[ext]
structure RothvossPartition (P : RothvossParams) where
  /-- The `m` blocks `A_1, ..., A_m`, each of size `k - 3`. -/
  A : Fin P.m → Finset (Fin P.n)
  /-- Distinguished `k`-vertex block `C`. -/
  C : Finset (Fin P.n)
  /-- Distinguished `k`-vertex block `D`. -/
  D : Finset (Fin P.n)
  /-- The `m` blocks `B_1, ..., B_m`, each of size `2 * (k - 3)`. -/
  B : Fin P.m → Finset (Fin P.n)
  /-- Cardinality of each `A_i`. -/
  hA_card : ∀ i, (A i).card = P.k - 3
  /-- Cardinality of `C`. -/
  hC_card : C.card = P.k
  /-- Cardinality of `D`. -/
  hD_card : D.card = P.k
  /-- Cardinality of each `B_i`. -/
  hB_card : ∀ i, (B i).card = 2 * (P.k - 3)
  /-- Pairwise disjointness among `A_i`. -/
  hA_disj : Pairwise fun i j => Disjoint (A i) (A j)
  /-- Pairwise disjointness among `B_i`. -/
  hB_disj : Pairwise fun i j => Disjoint (B i) (B j)
  /-- Disjointness of `C` and `D`. -/
  hCD_disj : Disjoint C D
  /-- Disjointness of each `A_i` and `C`. -/
  hAC_disj : ∀ i, Disjoint (A i) C
  /-- Disjointness of each `A_i` and `D`. -/
  hAD_disj : ∀ i, Disjoint (A i) D
  /-- Disjointness of each `A_i` and `B_j`. -/
  hAB_disj : ∀ i j, Disjoint (A i) (B j)
  /-- Disjointness of each `B_i` and `C`. -/
  hBC_disj : ∀ i, Disjoint (B i) C
  /-- Disjointness of each `B_i` and `D`. -/
  hBD_disj : ∀ i, Disjoint (B i) D

namespace RothvossPartition

variable {P : RothvossParams}

private def toTuple (T : RothvossPartition P) :
    (Fin P.m → Finset (Fin P.n)) × Finset (Fin P.n) × Finset (Fin P.n) ×
      (Fin P.m → Finset (Fin P.n)) :=
  (T.A, T.C, T.D, T.B)

private theorem toTuple_injective : Function.Injective (toTuple (P := P)) := by
  intro T₁ T₂ h
  rcases Prod.mk.inj h with ⟨hA, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hC, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨hD, hB⟩
  exact RothvossPartition.ext hA hC hD hB

@[no_expose] instance : DecidableEq (RothvossPartition P) :=
  Function.Injective.decidableEq toTuple_injective

@[no_expose] noncomputable instance : Fintype (RothvossPartition P) :=
  Fintype.ofInjective toTuple toTuple_injective

/-- Union `A = ⋃ i, A_i` of all `A`-blocks. -/
def unionA (T : RothvossPartition P) : Finset (Fin P.n) := Finset.univ.biUnion T.A

/-- Union `B = ⋃ i, B_i` of all `B`-blocks. -/
def unionB (T : RothvossPartition P) : Finset (Fin P.n) := Finset.univ.biUnion T.B

/-- Edge set `E(T) = (⋃ i, E(A_i)) ∪ E(C ∪ D) ∪ (⋃ i, E(B_i))` associated with `T`. -/
def edges (T : RothvossPartition P) : Finset (CompleteEdge (Fin P.n)) :=
  (Finset.univ.biUnion fun i => internalEdges (T.A i)) ∪
    internalEdges (T.C ∪ T.D) ∪
    (Finset.univ.biUnion fun i => internalEdges (T.B i))

/-- Membership in `T.unionA`. -/
@[simp, scoped grind =]
theorem mem_unionA_iff (T : RothvossPartition P) {v : Fin P.n} :
    v ∈ T.unionA ↔ ∃ i, v ∈ T.A i := by simp [unionA]

/-- Membership in `T.unionB`. -/
@[simp, scoped grind =]
theorem mem_unionB_iff (T : RothvossPartition P) {v : Fin P.n} :
    v ∈ T.unionB ↔ ∃ i, v ∈ T.B i := by simp [unionB]

/-- Membership in `T.edges`. -/
theorem mem_edges_iff (T : RothvossPartition P) {e : CompleteEdge (Fin P.n)} :
    e ∈ T.edges ↔ (∃ i, e ∈ internalEdges (T.A i)) ∨ e ∈ internalEdges (T.C ∪ T.D) ∨
      (∃ i, e ∈ internalEdges (T.B i)) := by simp [edges]

/-- Cardinality of `T.unionA` is `P.m * (P.k - 3)`. -/
@[simp, scoped grind =]
theorem card_unionA (T : RothvossPartition P) : T.unionA.card = P.m * (P.k - 3) := by
  rw [unionA, Finset.card_biUnion (fun i _ j _ hij => T.hA_disj hij)]
  simp [T.hA_card]

/-- Cardinality of `T.unionB` is `P.m * (2 * (P.k - 3))`. -/
@[simp, scoped grind =]
theorem card_unionB (T : RothvossPartition P) : T.unionB.card = P.m * (2 * (P.k - 3)) := by
  rw [unionB, Finset.card_biUnion (fun i _ j _ hij => T.hB_disj hij)]
  simp [T.hB_card]

/-- `T.unionA` and `T.C` are disjoint. -/
theorem disjoint_unionA_C (T : RothvossPartition P) : Disjoint T.unionA T.C := by
  rw [unionA, Finset.disjoint_biUnion_left]
  exact fun i _ => T.hAC_disj i

/-- `T.unionA` and `T.D` are disjoint. -/
theorem disjoint_unionA_D (T : RothvossPartition P) : Disjoint T.unionA T.D := by
  rw [unionA, Finset.disjoint_biUnion_left]
  exact fun i _ => T.hAD_disj i

/-- `T.unionA` and `T.unionB` are disjoint. -/
theorem disjoint_unionA_unionB (T : RothvossPartition P) : Disjoint T.unionA T.unionB := by
  rw [unionA, Finset.disjoint_biUnion_left]
  intro i _
  rw [unionB, Finset.disjoint_biUnion_right]
  exact fun j _ => T.hAB_disj i j

/-- `T.unionB` and `T.C` are disjoint. -/
theorem disjoint_unionB_C (T : RothvossPartition P) : Disjoint T.unionB T.C := by
  rw [unionB, Finset.disjoint_biUnion_left]
  exact fun i _ => T.hBC_disj i

/-- `T.unionB` and `T.D` are disjoint. -/
theorem disjoint_unionB_D (T : RothvossPartition P) : Disjoint T.unionB T.D := by
  rw [unionB, Finset.disjoint_biUnion_left]
  exact fun i _ => T.hBD_disj i

/-- The blocks of `T` cover all of `Fin P.n`. -/
theorem union_eq_univ (T : RothvossPartition P) :
    T.unionA ∪ T.C ∪ T.D ∪ T.unionB = Finset.univ := by
  apply Finset.eq_univ_of_card
  have h1 : Disjoint (T.unionA ∪ T.C ∪ T.D) T.unionB :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨T.disjoint_unionA_unionB, T.disjoint_unionB_C.symm⟩,
        T.disjoint_unionB_D.symm⟩
  have h2 : Disjoint (T.unionA ∪ T.C) T.D :=
    Finset.disjoint_union_left.2 ⟨T.disjoint_unionA_D, T.hCD_disj⟩
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint T.disjoint_unionA_C, T.card_unionA, T.hC_card, T.hD_card,
    T.card_unionB, Fintype.card_fin, RothvossParams.n_eq]
  ring

/-- Canonical contiguous-interval partition of `Fin P.n`, proving `Nonempty`. -/
def defaultPartition (P : RothvossParams) : RothvossPartition P where
  A i := finInterval P.n (i.val * (P.k - 3)) (P.k - 3) (by
    have h1 : (i.val + 1) * (P.k - 3) ≤ P.m * (P.k - 3) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_one_mul] at h1
    simp only [RothvossParams.n_eq]
    nlinarith)
  C := finInterval P.n (P.m * (P.k - 3)) P.k (by
    simp only [RothvossParams.n_eq]
    nlinarith)
  D := finInterval P.n (P.m * (P.k - 3) + P.k) P.k (by
    simp only [RothvossParams.n_eq]
    nlinarith)
  B i := finInterval P.n (P.m * (P.k - 3) + 2 * P.k + i.val * (2 * (P.k - 3))) (2 * (P.k - 3)) (by
    have h1 : (i.val + 1) * (2 * (P.k - 3)) ≤ P.m * (2 * (P.k - 3)) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_one_mul] at h1
    simp only [RothvossParams.n_eq]
    linarith)
  hA_card _ := card_finInterval _ _ _ _
  hC_card := card_finInterval _ _ _ _
  hD_card := card_finInterval _ _ _ _
  hB_card _ := card_finInterval _ _ _ _
  hA_disj i j hij := disjoint_finInterval <| by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · left
      have := Nat.mul_le_mul_right (P.k - 3) h
      rwa [Nat.add_one_mul] at this
    · right
      have := Nat.mul_le_mul_right (P.k - 3) h
      rwa [Nat.add_one_mul] at this
  hB_disj i j hij := disjoint_finInterval <| by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · left
      have := Nat.mul_le_mul_right (2 * (P.k - 3)) h
      rw [Nat.add_one_mul] at this
      omega
    · right
      have := Nat.mul_le_mul_right (2 * (P.k - 3)) h
      rw [Nat.add_one_mul] at this
      omega
  hCD_disj := disjoint_finInterval (.inl le_rfl)
  hAC_disj i := disjoint_finInterval <| .inl <| by
    have := Nat.mul_le_mul_right (P.k - 3) i.isLt
    rwa [Nat.add_one_mul] at this
  hAD_disj i := disjoint_finInterval <| .inl <| by
    have := Nat.mul_le_mul_right (P.k - 3) i.isLt
    rw [Nat.add_one_mul] at this
    omega
  hAB_disj i _ := disjoint_finInterval <| .inl <| by
    have := Nat.mul_le_mul_right (P.k - 3) i.isLt
    rw [Nat.add_one_mul] at this
    omega
  hBC_disj _ := disjoint_finInterval (.inr (by omega))
  hBD_disj _ := disjoint_finInterval (.inr (by omega))

instance : Nonempty (RothvossPartition P) := ⟨defaultPartition P⟩

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin P.n)` on a partition `T`. -/
def map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) : RothvossPartition P where
  A i := (T.A i).map σ.toEmbedding
  C := T.C.map σ.toEmbedding
  D := T.D.map σ.toEmbedding
  B i := (T.B i).map σ.toEmbedding
  hA_card i := by rw [Finset.card_map, T.hA_card i]
  hC_card := by rw [Finset.card_map, T.hC_card]
  hD_card := by rw [Finset.card_map, T.hD_card]
  hB_card i := by rw [Finset.card_map, T.hB_card i]
  hA_disj _ _ hij := (Finset.disjoint_map _).2 (T.hA_disj hij)
  hB_disj _ _ hij := (Finset.disjoint_map _).2 (T.hB_disj hij)
  hCD_disj := (Finset.disjoint_map _).2 T.hCD_disj
  hAC_disj i := (Finset.disjoint_map _).2 (T.hAC_disj i)
  hAD_disj i := (Finset.disjoint_map _).2 (T.hAD_disj i)
  hAB_disj i j := (Finset.disjoint_map _).2 (T.hAB_disj i j)
  hBC_disj i := (Finset.disjoint_map _).2 (T.hBC_disj i)
  hBD_disj i := (Finset.disjoint_map _).2 (T.hBD_disj i)

/-- `T.map (Equiv.refl _) = T`. -/
@[simp, scoped grind =]
theorem map_refl (T : RothvossPartition P) : T.map (Equiv.refl (Fin P.n)) = T := by
  ext i v <;> simp [map]

/-- Functoriality of `RothvossPartition.map`. -/
@[simp, scoped grind =]
theorem map_trans (σ₁ σ₂ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) :
    (T.map σ₁).map σ₂ = T.map (σ₁.trans σ₂) := by
  ext i v <;> simp [map, Finset.map_map]

/-- Bijection on `RothvossPartition P` induced by `σ : Equiv.Perm (Fin P.n)`. -/
def mapEquiv (σ : Equiv.Perm (Fin P.n)) : RothvossPartition P ≃ RothvossPartition P where
  toFun := map σ
  invFun := map σ.symm
  left_inv T := by rw [map_trans, Equiv.self_trans_symm, map_refl]
  right_inv T := by rw [map_trans, Equiv.symm_trans_self, map_refl]

/-- Evaluation of `RothvossPartition.mapEquiv σ`. -/
@[simp, scoped grind =]
theorem mapEquiv_apply (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) :
    mapEquiv σ T = T.map σ := by rfl

/-- `unionA` transforms equivariantly under `map σ`. -/
@[simp, scoped grind =]
theorem unionA_map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) :
    (T.map σ).unionA = T.unionA.map σ.toEmbedding := by
  ext v
  simp [map, mem_unionA_iff]

/-- `edges` transforms equivariantly under `map σ`. -/
@[simp, scoped grind =]
theorem edges_map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) :
    (T.map σ).edges = mapEdges σ T.edges := by
  ext e
  simp only [mem_edges_iff, map, mem_mapEdges_iff]
  have hmap_in (S : Finset (Fin P.n)) :
      e ∈ internalEdges (S.map σ.toEmbedding) ↔
        ∃ e' ∈ internalEdges S, Sym2.map σ e'.val = e.val := by
    rw [← mapEdges_internalEdges σ S, mem_mapEdges_iff]
  simp only [← Finset.map_union, hmap_in]
  exact ⟨fun h => by
      rcases h with ⟨i, e', he', hv⟩ | ⟨e', he', hv⟩ | ⟨i, e', he', hv⟩
      · exact ⟨e', .inl ⟨i, he'⟩, hv⟩
      · exact ⟨e', .inr (.inl he'), hv⟩
      · exact ⟨e', .inr (.inr ⟨i, he'⟩), hv⟩,
    fun ⟨e', he', hv⟩ => by
      rcases he' with ⟨i, hi⟩ | hcd | ⟨i, hi⟩
      · exact .inl ⟨i, e', hi, hv⟩
      · exact .inr (.inl ⟨e', hcd, hv⟩)
      · exact .inr (.inr ⟨i, e', hi, hv⟩)⟩

/-- `T.A i` transforms equivariantly under `map σ`. -/
@[simp, scoped grind =]
theorem A_map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) (i : Fin P.m) :
    (T.map σ).A i = (T.A i).map σ.toEmbedding := by rfl

/-- `T.C` transforms equivariantly under `map σ`. -/
@[simp, scoped grind =]
theorem C_map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) :
    (T.map σ).C = T.C.map σ.toEmbedding := by rfl

/-- `T.D` transforms equivariantly under `map σ`. -/
@[simp, scoped grind =]
theorem D_map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) :
    (T.map σ).D = T.D.map σ.toEmbedding := by rfl

/-- `T.B i` transforms equivariantly under `map σ`. -/
@[simp, scoped grind =]
theorem B_map (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P) (i : Fin P.m) :
    (T.map σ).B i = (T.B i).map σ.toEmbedding := by rfl

end RothvossPartition

/-- Perfect matchings respecting partition `T`: `M_all(T) = {M ∈ M_all | M ⊆ E(T)}`. -/
noncomputable def MallRespect {P : RothvossParams} (T : RothvossPartition P) :
    Finset (Finset (CompleteEdge (Fin P.n))) :=
  (Mall P).filter fun M => M ⊆ T.edges

/-- `t`-cuts respecting `T`: `U_all(T) = {U ∈ U_all | U ⊆ A ∪ C, ∀ i, U ∩ A_i ∈ {∅, A_i}}`. -/
def UallRespect {P : RothvossParams} (T : RothvossPartition P) : Finset (Finset (Fin P.n)) :=
  (Uall P).filter fun U => U ⊆ T.unionA ∪ T.C ∧ ∀ i, Disjoint U (T.A i) ∨ T.A i ⊆ U

/-- Membership characterization for `MallRespect T`. -/
@[simp, scoped grind =]
theorem mem_mallRespect_iff {P : RothvossParams} {T : RothvossPartition P}
    {M : Finset (CompleteEdge (Fin P.n))} :
    M ∈ MallRespect T ↔ IsPerfectMatching M ∧ M ⊆ T.edges := by
  simp [MallRespect]

/-- Membership characterization for `UallRespect T`. -/
@[simp, scoped grind =]
theorem mem_uallRespect_iff {P : RothvossParams} {T : RothvossPartition P}
    {U : Finset (Fin P.n)} :
    U ∈ UallRespect T ↔
      U.card = P.t ∧ U ⊆ T.unionA ∪ T.C ∧ ∀ i, Disjoint U (T.A i) ∨ T.A i ⊆ U := by
  simp [UallRespect]

/-- For `U ∈ UallRespect T`, every `A_i` has `|U ∩ A_i| ∈ {0, |A_i|}` (Rothvoss, Section 3.1). -/
theorem card_inter_A_eq_zero_or_card {P : RothvossParams} {T : RothvossPartition P}
    {U : Finset (Fin P.n)} (hU : U ∈ UallRespect T) (i : Fin P.m) :
    (U ∩ T.A i).card = 0 ∨ (U ∩ T.A i).card = (T.A i).card := by
  rcases (mem_uallRespect_iff.1 hU).2.2 i with hdisj | hsub
  · exact .inl (by simp [Finset.disjoint_iff_inter_eq_empty.1 hdisj])
  · exact .inr (by rw [Finset.inter_eq_right.2 hsub])

private theorem uallRespect_card_decomp {P : RothvossParams} {T : RothvossPartition P}
    {U : Finset (Fin P.n)} (hU : U ∈ UallRespect T) :
    P.t = (Finset.univ.filter fun i : Fin P.m => T.A i ⊆ U).card * (P.k - 3) + (U ∩ T.C).card := by
  obtain ⟨hcard, hsub, hblocks⟩ := mem_uallRespect_iff.1 hU
  let I := Finset.univ.filter fun i : Fin P.m => T.A i ⊆ U
  have hU_eq : U = I.biUnion T.A ∪ (U ∩ T.C) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, I, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_inter]
    refine ⟨fun hv => ?_, fun h => h.elim (fun ⟨_, hAi, hi⟩ => hAi hi) (fun ⟨hv, _⟩ => hv)⟩
    rcases Finset.mem_union.1 (hsub hv) with hA | hC
    · obtain ⟨i, hi⟩ := T.mem_unionA_iff.1 hA
      rcases hblocks i with hdisj | hAi
      · exact (Finset.disjoint_left.1 hdisj hv hi).elim
      · exact .inl ⟨i, hAi, hi⟩
    · exact .inr ⟨hv, hC⟩
  have hdisj : Disjoint (I.biUnion T.A) (U ∩ T.C) := by
    rw [Finset.disjoint_biUnion_left]
    exact fun i _ => (T.hAC_disj i).mono_right Finset.inter_subset_right
  have hbi : (I.biUnion T.A).card = I.card * (P.k - 3) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => T.hA_disj hij)]
    simp [T.hA_card]
  rw [← hcard]
  conv_lhs => rw [hU_eq]
  rw [Finset.card_union_of_disjoint hdisj, hbi]

/-- **Core dichotomy** (Rothvoss, Section 3.2, p. 10, requiring `7 ≤ P.k`): every cut
`U ∈ UallRespect T` meets `T.C` in either `3` or `P.k` vertices. -/
theorem card_inter_C_mem_three_or_k {P : RothvossParams} {T : RothvossPartition P}
    {U : Finset (Fin P.n)} (hU : U ∈ UallRespect T) :
    (U ∩ T.C).card = 3 ∨ (U ∩ T.C).card = P.k := by
  have hdecomp := uallRespect_card_decomp hU
  set s := (Finset.univ.filter fun i : Fin P.m => T.A i ⊆ U).card
  have hc_le : (U ∩ T.C).card ≤ P.k :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq T.hC_card
  have hk := P.hk_ge
  rw [RothvossParams.t_eq] at hdecomp
  set h := (P.m + 1) / 2
  by_cases hs1 : s = h
  · left
    rw [hs1] at hdecomp
    omega
  · by_cases hs2 : s + 1 = h
    · right
      have : h * (P.k - 3) = s * (P.k - 3) + (P.k - 3) := by rw [← hs2, Nat.add_one_mul]
      omega
    · exfalso
      rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · have hmul : (s + 2) * (P.k - 3) ≤ h * (P.k - 3) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at hmul
        omega
      · have hmul : (h + 1) * (P.k - 3) ≤ s * (P.k - 3) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_one_mul] at hmul
        omega

/-- Every edge in `M ∩ δ(U)` for `M ∈ MallRespect T` and `U ∈ UallRespect T` lies in `E(C ∪ D)`
(Rothvoss, Section 3.1, p. 10). -/
theorem inter_cutEdges_subset_internalEdges_CD {P : RothvossParams} {T : RothvossPartition P}
    {M : Finset (CompleteEdge (Fin P.n))} {U : Finset (Fin P.n)}
    (hM : M ∈ MallRespect T) (hU : U ∈ UallRespect T) :
    M ∩ cutEdges U ⊆ internalEdges (T.C ∪ T.D) := by
  intro e he
  obtain ⟨heM, hcut⟩ := Finset.mem_inter.1 he
  obtain ⟨_, hUsub, hUblocks⟩ := mem_uallRespect_iff.1 hU
  rcases (T.mem_edges_iff).1 ((mem_mallRespect_iff.1 hM).2 heM) with ⟨i, hi⟩ | hCD | ⟨i, hi⟩
  · exfalso
    obtain ⟨u, huU, v, hvU, hval⟩ := mem_cutEdges_iff.1 hcut
    have huA : u ∈ T.A i := mem_internalEdges_iff.1 hi u (hval ▸ Sym2.mem_mk_left u v)
    have hvA : v ∈ T.A i := mem_internalEdges_iff.1 hi v (hval ▸ Sym2.mem_mk_right u v)
    rcases hUblocks i with hdisj | hsub
    · exact Finset.disjoint_left.1 hdisj huU huA
    · exact hvU (hsub hvA)
  · exact hCD
  · exfalso
    obtain ⟨u, huU, v, _, hval⟩ := mem_cutEdges_iff.1 hcut
    have huB : u ∈ T.B i := mem_internalEdges_iff.1 hi u (hval ▸ Sym2.mem_mk_left u v)
    rcases Finset.mem_union.1 (hUsub huU) with huA | huC
    · exact Finset.disjoint_left.1 T.disjoint_unionA_unionB huA (T.mem_unionB_iff.2 ⟨i, huB⟩)
    · exact Finset.disjoint_left.1 (T.hBC_disj i) huB huC

/-- If `M ∈ MallRespect T` contains a bipartite matching `H ⊆ C × D` and `U ∈ UallRespect T` meets
`T.C` in exactly `V(H) ∩ C`, then `M ∩ δ(U) = H`. -/
theorem inter_cutEdges_eq_of_bipartite {P : RothvossParams} {T : RothvossPartition P}
    {M H : Finset (CompleteEdge (Fin P.n))} {U : Finset (Fin P.n)}
    (hM : M ∈ MallRespect T) (hU : U ∈ UallRespect T)
    (hH_bip : H ⊆ bipartiteEdges T.C T.D) (hHM : H ⊆ M)
    (hUC : U ∩ T.C = incidentVertices H ∩ T.C) :
    M ∩ cutEdges U = H := by
  obtain ⟨_, hUsub, _⟩ := mem_uallRespect_iff.1 hU
  have hUD : Disjoint U T.D := Finset.disjoint_left.2 fun v hvU hvD => by
    rcases Finset.mem_union.1 (hUsub hvU) with hvA | hvC
    · exact Finset.disjoint_left.1 T.disjoint_unionA_D hvA hvD
    · exact Finset.disjoint_left.1 T.hCD_disj hvC hvD
  ext e
  constructor
  · intro he
    have heCD := inter_cutEdges_subset_internalEdges_CD hM hU he
    obtain ⟨heM, hcut⟩ := Finset.mem_inter.1 he
    obtain ⟨u, huU, v, _, hval⟩ := mem_cutEdges_iff.1 hcut
    have huCD : u ∈ T.C ∪ T.D := mem_internalEdges_iff.1 heCD u (hval ▸ Sym2.mem_mk_left u v)
    have huC : u ∈ T.C := (Finset.mem_union.1 huCD).resolve_right (Finset.disjoint_left.1 hUD huU)
    have huH : u ∈ incidentVertices H :=
      (Finset.mem_inter.1 (hUC ▸ Finset.mem_inter.2 ⟨huU, huC⟩)).1
    obtain ⟨e', he'H, hue'⟩ := mem_incidentVertices_iff.1 huH
    have heq : e = e' := (mem_mallRespect_iff.1 hM).1.isMatching.eq_of_mem heM (hHM he'H)
      (hval ▸ Sym2.mem_mk_left u v) hue'
    exact heq ▸ he'H
  · intro heH
    refine Finset.mem_inter.2 ⟨hHM heH, ?_⟩
    obtain ⟨u, huC, v, hvD, hval⟩ := mem_bipartiteEdges_iff.1 (hH_bip heH)
    have huU : u ∈ U := (Finset.mem_inter.1 (hUC.symm ▸ Finset.mem_inter.2
      ⟨mem_incidentVertices_iff.2 ⟨e, heH, hval ▸ Sym2.mem_mk_left u v⟩, huC⟩)).1
    exact mem_cutEdges_iff.2 ⟨u, huU, v, Finset.disjoint_right.1 hUD hvD, hval⟩

end Partitions

end Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching
