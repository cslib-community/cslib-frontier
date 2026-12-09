/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.RealBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite `P_{k, r}` hypergraph structure and bad-subset expectation bounds

Defines bipartite `(k, r)`-hyperedges (`BipartiteHyperedge`), bad output subsets (`IsBad`) for
random bipartite Goldreich `NC^0_{k + r}` circuits, the structural vertex/hyperedge cover bounds
`2 v₁ ≤ k s` (with `Even (k * s)`) and `2 v₂ ≤ (2 r - 1) s`, and the single-tuple expectation
bound `(K_{k, r} * s ^ ((k - 1) / 2) * n ^ (-ε)) ^ s`.

## Main definitions

* `Cslib.Complexity.RangeAvoidance.BipartiteHyperedge`: a pair `(a, b)` of `k`- and `r`-element
  coordinate subsets on the two halves `[n₁]` and `[n₂]` of a bipartite seed.
* `Cslib.Complexity.RangeAvoidance.IsBad`: predicate for nonempty gate subsets `S` whose left
  hypergraph has all vertex degrees even and whose right hypergraph has no isolated hyperedge.
* `Cslib.Complexity.RangeAvoidance.goldreichK`, `Cslib.Complexity.RangeAvoidance.goldreichC`,
  `Cslib.Complexity.RangeAvoidance.goldreichTMax`: the exponential-polynomial constant `K_{k, r}`,
  coefficient `c_{k, r}`, and independence threshold `t_max`.

## Main results

* `Cslib.Complexity.RangeAvoidance.even_mul_card_and_two_mul_unionA_le_of_isBad`: even degree
  double-counting gives `Even (k * S.card)` and `2 * |(S.biUnion a)| ≤ k * S.card`.
* `Cslib.Complexity.RangeAvoidance.two_mul_unionB_le_of_isBad`: isolated-hyperedge elimination
  gives `2 * |(S.biUnion b)| ≤ (2 * r - 1) * S.card`.
* `Cslib.Complexity.RangeAvoidance.exists_bad_two_of_not_injective`: duplicate gates produce a bad
  subset of size `2`.
* `Cslib.Complexity.RangeAvoidance.single_tuple_expectation_le`: the `(s, v₁, v₂)` first-moment
  bound `(K_{k, r} * s ^ ((k - 1) / 2) * n ^ (-ε)) ^ s`.
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Finset
open scoped BigOperators

/-- A bipartite `(k, r)`-hyperedge `(a, b)` on input halves `Fin n₁` and `Fin n₂`. -/
@[ext] structure BipartiteHyperedge (n₁ n₂ k r : ℕ) where
  /-- Left (`XOR_k`) input indices `a ⊆ Fin n₁`. -/
  a : Finset (Fin n₁)
  /-- Right (`AND_r`) input indices `b ⊆ Fin n₂`. -/
  b : Finset (Fin n₂)
  /-- Cardinality guarantee `|a| = k`. -/
  card_a : a.card = k
  /-- Cardinality guarantee `|b| = r`. -/
  card_b : b.card = r
  deriving DecidableEq

namespace BipartiteHyperedge

instance (n₁ n₂ k r : ℕ) : Fintype (BipartiteHyperedge n₁ n₂ k r) :=
  Fintype.ofEquiv
    (↥(univ.powersetCard k : Finset (Finset (Fin n₁))) ×
      ↥(univ.powersetCard r : Finset (Finset (Fin n₂))))
    { toFun := fun p =>
        ⟨p.fst.val, p.snd.val, (mem_powersetCard.mp p.fst.property).2,
          (mem_powersetCard.mp p.snd.property).2⟩
      invFun := fun e =>
        (⟨e.a, mem_powersetCard.mpr ⟨subset_univ _, e.card_a⟩⟩,
          ⟨e.b, mem_powersetCard.mpr ⟨subset_univ _, e.card_b⟩⟩)
      left_inv := fun p => by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
      right_inv := fun e => by cases e; rfl }

theorem card_eq (n₁ n₂ k r : ℕ) :
    Fintype.card (BipartiteHyperedge n₁ n₂ k r) = n₁.choose k * n₂.choose r := by
  have heq :
      Fintype.card (BipartiteHyperedge n₁ n₂ k r) =
        Fintype.card
          (↥(univ.powersetCard k : Finset (Finset (Fin n₁))) ×
            ↥(univ.powersetCard r : Finset (Finset (Fin n₂)))) :=
    Fintype.card_congr
      { toFun := fun e =>
          (⟨e.a, mem_powersetCard.mpr ⟨subset_univ _, e.card_a⟩⟩,
            ⟨e.b, mem_powersetCard.mpr ⟨subset_univ _, e.card_b⟩⟩)
        invFun := fun p =>
          ⟨p.fst.val, p.snd.val, (mem_powersetCard.mp p.fst.property).2,
            (mem_powersetCard.mp p.snd.property).2⟩
        left_inv := fun e => by cases e; rfl
        right_inv := fun p => by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  rw [heq, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_powersetCard,
    card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]

theorem nonempty_of_le {n₁ n₂ k r : ℕ} (hk : k ≤ n₁) (hr : r ≤ n₂) :
    Nonempty (BipartiteHyperedge n₁ n₂ k r) := by
  obtain ⟨a, _, ha⟩ := exists_subset_card_eq (by simpa using hk : k ≤ (univ : Finset (Fin n₁)).card)
  obtain ⟨b, _, hb⟩ := exists_subset_card_eq (by simpa using hr : r ≤ (univ : Finset (Fin n₂)).card)
  exact ⟨⟨a, b, ha, hb⟩⟩

end BipartiteHyperedge

/-- Constant `K_{k, r} = exp (k / 2 + r + 1 / 2) * (5 * k / 4) ^ (k / 2) * √(2 * r)`. -/
@[expose] noncomputable def goldreichK (k r : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / 2 + r + 1 / 2) * ((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) * Real.sqrt (2 * r)

/-- Constant `c_{k, r} = (1 / (4 * K_{k, r})) ^ (2 / (k - 1))`. -/
@[expose] noncomputable def goldreichC (k r : ℕ) : ℝ :=
  (1 / (4 * goldreichK k r)) ^ ((2 : ℝ) / ((k : ℝ) - 1))

/-- Target independence order `t_max = ⌊c_{k, r} * n ^ (2 * ε / (k - 1))⌋₊`. -/
@[expose] noncomputable def goldreichTMax (k r n : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1)))

theorem goldreichK_pos {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < goldreichK k r := by
  unfold goldreichK
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  positivity

theorem goldreichC_pos {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < goldreichC k r := by
  unfold goldreichC
  have hK := goldreichK_pos hk hr
  positivity

/-- A nonempty subset `S` of gates is **bad** if every left vertex has even degree in `H_X[S]`
and no right hyperedge `b_j` (`j ∈ S`) is isolated in `H_W[S]`. -/
@[expose] def IsBad {n₁ n₂ k r m : ℕ} (C : Fin m → BipartiteHyperedge n₁ n₂ k r)
    (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧
    (∀ u : Fin n₁, Even (S.filter fun j => u ∈ (C j).a).card) ∧
    (∀ j₁ ∈ S, ∃ j₂ ∈ S, j₂ ≠ j₁ ∧ ¬ Disjoint (C j₁).b (C j₂).b)

theorem two_le_card_of_isBad {n₁ n₂ k r m : ℕ} (hk : 1 ≤ k)
    {C : Fin m → BipartiteHyperedge n₁ n₂ k r} {S : Finset (Fin m)} (hbad : IsBad C S) :
    2 ≤ S.card := by
  by_contra hlt
  have h1 : S.card = 1 := by
    have := hbad.1.card_pos
    omega
  obtain ⟨j, rfl⟩ := card_eq_one.mp h1
  have hne : (C j).a.Nonempty := card_pos.mp (by rw [(C j).card_a]; omega)
  obtain ⟨u, hu⟩ := hne
  have heven := hbad.2.1 u
  have hf : ({j} : Finset (Fin m)).filter (fun j' => u ∈ (C j').a) = {j} := by
    ext j'
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hu⟩⟩
  rw [hf, card_singleton] at heven
  exact (by decide : ¬ Even 1) heven

theorem exists_bad_two_of_not_injective {n₁ n₂ k r m : ℕ} (hr : 1 ≤ r)
    {C : Fin m → BipartiteHyperedge n₁ n₂ k r} (hnot : ¬ Function.Injective C) :
    ∃ S : Finset (Fin m), S.card = 2 ∧ IsBad C S := by
  classical
  have hpair : ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ C j₁ = C j₂ := by
    by_contra h
    push Not at h
    exact hnot fun j₁ j₂ hC => by_contra fun hne => h j₁ j₂ hne hC
  obtain ⟨j₁, j₂, hne, hC⟩ := hpair
  refine ⟨{j₁, j₂}, card_pair hne, ⟨insert_nonempty j₁ {j₂}, fun u => ?_, fun j hj => ?_⟩⟩
  · by_cases hu : u ∈ (C j₁).a
    · have hf : ({j₁, j₂} : Finset (Fin m)).filter (fun j => u ∈ (C j).a) = {j₁, j₂} := by
        ext j
        simp only [mem_filter, mem_insert, mem_singleton]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        rcases h with rfl | rfl
        · exact hu
        · rw [← hC]; exact hu
      rw [hf, card_pair hne]
      exact ⟨1, rfl⟩
    · have hf : ({j₁, j₂} : Finset (Fin m)).filter (fun j => u ∈ (C j).a) = ∅ := by
        ext j
        simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hu
        · rw [← hC]; exact hu
      rw [hf, card_empty]
      exact ⟨0, rfl⟩
  · have hnd : ¬ Disjoint (C j₁).b (C j₂).b := by
      rw [← hC, disjoint_self_iff_empty, ← card_eq_zero, (C j₁).card_b]
      omega
    rcases mem_insert.mp hj with rfl | hj2
    · exact ⟨j₂, mem_insert_of_mem (mem_singleton_self _), hne.symm, hnd⟩
    · rw [mem_singleton.mp hj2]
      exact ⟨j₁, mem_insert_self _ _, hne, fun hd => hnd hd.symm⟩

/-- Even-degree double counting: a subset satisfying `(B1)` has `Even (k * S.card)` and spans at
most `k * S.card / 2` vertices on the left side. -/
theorem even_mul_card_and_two_mul_unionA_le_of_isBad {n₁ n₂ k r m : ℕ}
    {C : Fin m → BipartiteHyperedge n₁ n₂ k r} {S : Finset (Fin m)} (hbad : IsBad C S) :
    Even (k * S.card) ∧ 2 * (S.biUnion fun j => (C j).a).card ≤ k * S.card := by
  classical
  let V₁ : Finset (Fin n₁) := S.biUnion fun j => (C j).a
  have hsum_eq :
      ∑ u ∈ V₁, (S.filter fun j => u ∈ (C j).a).card = k * S.card := by
    calc ∑ u ∈ V₁, (S.filter fun j => u ∈ (C j).a).card
        = ∑ u ∈ V₁, ∑ j ∈ S, if u ∈ (C j).a then 1 else 0 :=
          sum_congr rfl fun u _ => by rw [card_filter]
      _ = ∑ j ∈ S, ∑ u ∈ V₁, if u ∈ (C j).a then 1 else 0 := sum_comm
      _ = ∑ j ∈ S, (C j).a.card := by
          refine sum_congr rfl fun j hj => ?_
          have hsub : (C j).a ⊆ V₁ := subset_biUnion_of_mem (fun j => (C j).a) hj
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, card_eq_sum_ones]
      _ = k * S.card := by
          simp_rw [(C _).card_a, sum_const, smul_eq_mul, mul_comm]
  have heven : Even (k * S.card) := by
    rw [← hsum_eq]
    exact even_iff_two_dvd.mpr (dvd_sum fun u _ => even_iff_two_dvd.mp (hbad.2.1 u))
  have hle : 2 * V₁.card ≤ k * S.card := by
    rw [← hsum_eq]
    have hge2 : ∀ u ∈ V₁, 2 ≤ (S.filter fun j => u ∈ (C j).a).card := fun u hu => by
      obtain ⟨j, hj, huj⟩ := mem_biUnion.mp hu
      have hpos : 1 ≤ (S.filter fun j => u ∈ (C j).a).card :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, huj⟩⟩
      obtain ⟨t, ht⟩ := hbad.2.1 u
      omega
    calc 2 * V₁.card = ∑ _u ∈ V₁, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ V₁, (S.filter fun j => u ∈ (C j).a).card := sum_le_sum hge2
  exact ⟨heven, hle⟩

private lemma two_mul_biUnion_b_le_of_no_isolated {n₁ n₂ k r m : ℕ} (hr : 1 ≤ r)
    (C : Fin m → BipartiteHyperedge n₁ n₂ k r) :
    ∀ (N : ℕ) (S : Finset (Fin m)), S.card = N →
      (∀ j₁ ∈ S, ∃ j₂ ∈ S, j₂ ≠ j₁ ∧ ¬ Disjoint (C j₁).b (C j₂).b) →
      2 * (S.biUnion fun j => (C j).b).card ≤ (2 * r - 1) * S.card := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S hScard hnoiso
    rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp
    obtain ⟨j₁, hj₁, hj01, hnd01⟩ := hnoiso j₀ hj₀
    let T₀ : Finset (Fin m) := {j₀, j₁}
    have hT0_sub : T₀ ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact hj₀
      · rw [mem_singleton.mp hx1]; exact hj₁
    have hT0_card : 2 ≤ T₀.card := by rw [card_pair hj01.symm]
    have hT0_bound : (T₀.biUnion fun j => (C j).b).card ≤ (r - 1) * T₀.card + 1 := by
      rw [card_pair hj01.symm]
      have hunion : T₀.biUnion (fun j => (C j).b) = (C j₀).b ∪ (C j₁).b := by
        ext v; simp [T₀]
      have hinter : 1 ≤ ((C j₀).b ∩ (C j₁).b).card :=
        card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hnd01)
      have hcu := card_union_add_card_inter (C j₀).b (C j₁).b
      rw [(C j₀).card_b, (C j₁).card_b] at hcu
      rw [hunion]
      omega
    let cand : Finset (Finset (Fin m)) :=
      S.powerset.filter fun T =>
        2 ≤ T.card ∧ (T.biUnion fun j => (C j).b).card ≤ (r - 1) * T.card + 1
    have hcand_ne : cand.Nonempty :=
      ⟨T₀, mem_filter.mpr ⟨mem_powerset.mpr hT0_sub, hT0_card, hT0_bound⟩⟩
    obtain ⟨T, hTmem, hTmax⟩ := exists_max_image cand Finset.card hcand_ne
    have hTsub : T ⊆ S := mem_powerset.mp (mem_filter.mp hTmem).1
    have hT2 : 2 ≤ T.card := (mem_filter.mp hTmem).2.1
    have hTbound : (T.biUnion fun j => (C j).b).card ≤ (r - 1) * T.card + 1 :=
      (mem_filter.mp hTmem).2.2
    have hdisj : ∀ j ∈ S \ T, Disjoint (C j).b (T.biUnion fun j' => (C j').b) := by
      intro j hj
      by_contra hnd
      have hjS : j ∈ S := (mem_sdiff.mp hj).1
      have hjT : j ∉ T := (mem_sdiff.mp hj).2
      let T' : Finset (Fin m) := insert j T
      have hT'sub : T' ⊆ S := insert_subset_iff.mpr ⟨hjS, hTsub⟩
      have hT'card : T'.card = T.card + 1 := card_insert_of_notMem hjT
      have hT'2 : 2 ≤ T'.card := by omega
      have hT'bound : (T'.biUnion fun j' => (C j').b).card ≤ (r - 1) * T'.card + 1 := by
        have hunion :
            T'.biUnion (fun j' => (C j').b) = (C j).b ∪ T.biUnion (fun j' => (C j').b) := by
          ext v; simp [T']
        have hinter : 1 ≤ ((C j).b ∩ T.biUnion (fun j' => (C j').b)).card :=
          card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hnd)
        have hcu := card_union_add_card_inter (C j).b (T.biUnion fun j' => (C j').b)
        rw [(C j).card_b] at hcu
        rw [hunion, hT'card]
        have hr' : 1 ≤ r := hr
        zify [hr'] at hTbound ⊢
        nlinarith
      have hT'mem : T' ∈ cand := mem_filter.mpr ⟨mem_powerset.mpr hT'sub, hT'2, hT'bound⟩
      have hle := hTmax T' hT'mem
      omega
    have hnoiso_rest : ∀ j₁ ∈ S \ T, ∃ j₂ ∈ S \ T, j₂ ≠ j₁ ∧ ¬ Disjoint (C j₁).b (C j₂).b := by
      intro j₁ hj₁
      obtain ⟨j₂, hj₂S, hne, hnd⟩ := hnoiso j₁ (mem_sdiff.mp hj₁).1
      have hj₂T : j₂ ∉ T := fun hm => by
        have hd := hdisj j₁ hj₁
        have hsub : (C j₂).b ⊆ T.biUnion (fun j' => (C j').b) :=
          subset_biUnion_of_mem (fun j' => (C j').b) hm
        exact hnd (hd.mono_right hsub)
      exact ⟨j₂, mem_sdiff.mpr ⟨hj₂S, hj₂T⟩, hne, hnd⟩
    have hltN : (S \ T).card < N := by
      have hle : T.card ≤ S.card := card_le_card hTsub
      rw [card_sdiff_of_subset hTsub, hScard]
      omega
    have hrest_bound := ih (S \ T).card hltN (S \ T) rfl hnoiso_rest
    have hS_union : (S.biUnion fun j => (C j).b).card ≤
        (T.biUnion fun j => (C j).b).card + ((S \ T).biUnion fun j => (C j).b).card := by
      have hunion : S.biUnion (fun j => (C j).b) =
          T.biUnion (fun j => (C j).b) ∪ (S \ T).biUnion (fun j => (C j).b) := by
        ext v
        simp only [mem_biUnion, mem_union, mem_sdiff]
        constructor
        · rintro ⟨j, hj, hv⟩
          by_cases hjT : j ∈ T
          · exact Or.inl ⟨j, hjT, hv⟩
          · exact Or.inr ⟨j, ⟨hj, hjT⟩, hv⟩
        · rintro (⟨j, hj, hv⟩ | ⟨j, ⟨hj, _⟩, hv⟩)
          · exact ⟨j, hTsub hj, hv⟩
          · exact ⟨j, hj, hv⟩
      rw [hunion]
      exact card_union_le _ _
    have hT_double : 2 * (T.biUnion fun j => (C j).b).card ≤ (2 * r - 1) * T.card := by
      have h1 : 2 * ((r - 1) * T.card + 1) ≤ (2 * r - 1) * T.card := by
        zify [hr, show 1 ≤ 2 * r from by omega]
        nlinarith
      omega
    have hScard_split : S.card = T.card + (S \ T).card := by
      rw [card_sdiff_of_subset hTsub]
      have := card_le_card hTsub
      omega
    rw [hScard_split, mul_add]
    omega

/-- No-isolated-hyperedge vertex bound: a bad subset `S` satisfies
`2 * |(S.biUnion b)| ≤ (2 * r - 1) * S.card`. -/
theorem two_mul_unionB_le_of_isBad {n₁ n₂ k r m : ℕ} (hr : 1 ≤ r)
    {C : Fin m → BipartiteHyperedge n₁ n₂ k r} {S : Finset (Fin m)} (hbad : IsBad C S) :
    2 * (S.biUnion fun j => (C j).b).card ≤ (2 * r - 1) * S.card :=
  two_mul_biUnion_b_le_of_no_isolated hr C S.card S rfl hbad.2.2

/-- Exact count of bipartite `(k, r)`-hyperedges contained in `U₁ × U₂`. -/
private lemma card_filter_hyperedge_subset {n₁ n₂ k r : ℕ} (U₁ : Finset (Fin n₁))
    (U₂ : Finset (Fin n₂)) :
    (univ.filter fun e : BipartiteHyperedge n₁ n₂ k r => e.a ⊆ U₁ ∧ e.b ⊆ U₂).card =
      U₁.card.choose k * U₂.card.choose r := by
  classical
  have hbij :
      (univ.filter fun e : BipartiteHyperedge n₁ n₂ k r => e.a ⊆ U₁ ∧ e.b ⊆ U₂).card =
        ((U₁.powersetCard k) ×ˢ (U₂.powersetCard r)).card := by
    refine card_bij (fun e _ => (e.a, e.b)) ?_ ?_ ?_
    · intro e he
      have hsub := (mem_filter.mp he).2
      exact mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨hsub.1, e.card_a⟩, mem_powersetCard.mpr ⟨hsub.2, e.card_b⟩⟩
    · intro e₁ _ e₂ _ heq
      ext1
      · exact congrArg Prod.fst heq
      · exact congrArg Prod.snd heq
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨haU, hac⟩ := mem_powersetCard.mp ha
      obtain ⟨hbU, hbc⟩ := mem_powersetCard.mp hb
      exact ⟨⟨a, b, hac, hbc⟩, mem_filter.mpr ⟨mem_univ _, haU, hbU⟩, rfl⟩
  rw [hbij, card_product, card_powersetCard, card_powersetCard]

/-- Real fraction of random bipartite circuits `C : Fin m → BipartiteHyperedge n₁ n₂ k r` whose
gates in `S` lie inside `U₁ × U₂`. -/
theorem dens_filter_subset_eq {n₁ n₂ k r m : ℕ} (hk : k ≤ n₁) (hr : r ≤ n₂)
    (S : Finset (Fin m)) (U₁ : Finset (Fin n₁)) (U₂ : Finset (Fin n₂)) :
    ((univ.filter fun C : Fin m → BipartiteHyperedge n₁ n₂ k r =>
        ∀ j ∈ S, (C j).a ⊆ U₁ ∧ (C j).b ⊆ U₂).card : ℝ) /
        ((Fintype.card (Fin m → BipartiteHyperedge n₁ n₂ k r) : ℕ) : ℝ) =
      ((U₁.card.choose k : ℝ) / (n₁.choose k : ℝ)) ^ S.card *
        ((U₂.card.choose r : ℝ) / (n₂.choose r : ℝ)) ^ S.card := by
  classical
  let E := BipartiteHyperedge n₁ n₂ k r
  let good : Fin m → Finset E := fun j =>
    if j ∈ S then univ.filter fun e : E => e.a ⊆ U₁ ∧ e.b ⊆ U₂ else univ
  have hfilter :
      (univ.filter fun C : Fin m → E => ∀ j ∈ S, (C j).a ⊆ U₁ ∧ (C j).b ⊆ U₂) =
        Fintype.piFinset good := by
    ext C
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, good]
    refine ⟨fun h j => ?_, fun h j hj => ?_⟩
    · split_ifs with hj
      · exact mem_filter.mpr ⟨mem_univ _, h j hj⟩
      · exact mem_univ _
    · have := h j
      simp only [hj, ↓reduceIte, mem_filter, mem_univ, true_and] at this
      exact this
  have hcard_num :
      (Fintype.piFinset good).card =
        (U₁.card.choose k * U₂.card.choose r) ^ S.card *
          (n₁.choose k * n₂.choose r) ^ (m - S.card) := by
    rw [Fintype.card_piFinset]
    have hfac (j : Fin m) :
        (good j).card =
          if j ∈ S then U₁.card.choose k * U₂.card.choose r else n₁.choose k * n₂.choose r := by
      dsimp only [good]
      split_ifs
      · exact card_filter_hyperedge_subset U₁ U₂
      · rw [card_univ, BipartiteHyperedge.card_eq]
    simp_rw [hfac]
    rw [prod_ite, prod_const, prod_const]
    have h1 : (univ.filter fun j : Fin m => j ∈ S).card = S.card := by simp
    have h2 : (univ.filter fun j : Fin m => j ∉ S).card = m - S.card := by
      have hnot : (univ.filter fun j : Fin m => j ∉ S) = univ \ S := by ext j; simp
      rw [hnot, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    rw [h1, h2]
  have hcard_den : Fintype.card (Fin m → E) = (n₁.choose k * n₂.choose r) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, BipartiteHyperedge.card_eq]
  have hpos1 : (0 : ℝ) < n₁.choose k := by exact_mod_cast Nat.choose_pos hk
  have hpos2 : (0 : ℝ) < n₂.choose r := by exact_mod_cast Nat.choose_pos hr
  have hSne : S.card ≤ m := by simpa [Fintype.card_fin] using card_le_univ S
  rw [hfilter, hcard_num, hcard_den]
  let A : ℝ := (n₁.choose k : ℝ)
  let B : ℝ := (n₂.choose r : ℝ)
  have hAB : (A * B) ^ m = (A * B) ^ (m - S.card) * (A ^ S.card * B ^ S.card) := by
    nth_rw 1 [← Nat.sub_add_cancel hSne]
    rw [pow_add, mul_pow]
    ring
  push_cast
  change (((U₁.card.choose k : ℝ) * (U₂.card.choose r : ℝ)) ^ S.card *
      (A * B) ^ (m - S.card)) / (A * B) ^ m =
    ((U₁.card.choose k : ℝ) / A) ^ S.card * ((U₂.card.choose r : ℝ) / B) ^ S.card
  rw [hAB, div_pow, div_pow, mul_pow]
  have hA0 : A ≠ 0 := hpos1.ne'
  have hB0 : B ≠ 0 := hpos2.ne'
  field_simp

/-- Elementary log-monotonicity of `v ↦ exp v * (v / N) ^ (M - v)` on `(0, min N M]`:
`Real.exp v * (v / N) ^ (M - v) ≤ Real.exp v' * (v' / N) ^ (M - v')`. -/
private lemma exp_mul_div_rpow_le_of_le {v v' N M : ℝ} (hv : 0 < v) (hvv' : v ≤ v') (hv'N : v' ≤ N)
    (hv'M : v' ≤ M) :
    Real.exp v * (v / N) ^ (M - v) ≤ Real.exp v' * (v' / N) ^ (M - v') := by
  have hN : 0 < N := hv.trans_le (hvv'.trans hv'N)
  have hv' : 0 < v' := hv.trans_le hvv'
  have hvN : 0 < v / N := div_pos hv hN
  have hv'N_pos : 0 < v' / N := div_pos hv' hN
  rw [Real.rpow_def_of_pos hvN, Real.rpow_def_of_pos hv'N_pos, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog1 : 0 ≤ Real.log (N / v) := Real.log_nonneg ((one_le_div hv).mpr (hvv'.trans hv'N))
  have hlog2 : Real.log (v / N) ≤ Real.log (v' / N) :=
    Real.log_le_log hvN (div_le_div_of_nonneg_right hvv' hN.le)
  have hlog_inv : -Real.log (v / N) = Real.log (N / v) := by
    rw [← Real.log_inv, inv_div]
  have hdiff :
      v' + Real.log (v' / N) * (M - v') - (v + Real.log (v / N) * (M - v)) =
        (v' - v) * (1 + Real.log (N / v)) + (M - v') * (Real.log (v' / N) - Real.log (v / N)) := by
    calc v' + Real.log (v' / N) * (M - v') - (v + Real.log (v / N) * (M - v))
        = (v' - v) * (1 + -Real.log (v / N)) +
            (M - v') * (Real.log (v' / N) - Real.log (v / N)) := by ring
      _ = (v' - v) * (1 + Real.log (N / v)) +
            (M - v') * (Real.log (v' / N) - Real.log (v / N)) := by rw [hlog_inv]
  have hnonneg :
      0 ≤ (v' - v) * (1 + Real.log (N / v)) + (M - v') * (Real.log (v' / N) - Real.log (v / N)) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hvv') (by linarith))
      (mul_nonneg (sub_nonneg.mpr hv'M) (sub_nonneg.mpr hlog2))
  linarith

/-- Binomial-product bound: `C(N, v) * (C(v, d) / C(N, d)) ^ s ≤ exp v * (v / N) ^ (d * s - v)`. -/
private lemma binomial_subset_product_le {N v d s : ℕ} (hd : 1 ≤ d) (hdv : d ≤ v) (hvN : v ≤ N)
    (hN : 1 ≤ N) :
    (N.choose v : ℝ) * (((v.choose d : ℝ) / (N.choose d : ℝ)) ^ s) ≤
      Real.exp v * ((v : ℝ) / N) ^ ((d : ℝ) * s - v) := by
  have hch := Cslib.Choose.RealBounds.choose_le_exp_mul_div_pow N v
  have hrat := Nat.choose_div_choose_le_pow hvN (by omega) d (hdv.trans hvN)
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hpow : ((v.choose d : ℝ) / (N.choose d : ℝ)) ^ s ≤ (((v : ℝ) / N) ^ d) ^ s :=
    pow_le_pow_left₀ (by positivity) hrat s
  have hmul :
      (Real.exp 1 * (N : ℝ) / v) ^ v * (((v : ℝ) / N) ^ d) ^ s =
        Real.exp v * ((v : ℝ) / N) ^ ((d : ℝ) * s - v) := by
    rw [mul_div_assoc, mul_pow, ← Real.exp_natCast_mul, mul_one, ← pow_mul,
      ← Real.rpow_natCast ((v : ℝ) / N), ← Real.rpow_natCast ((N : ℝ) / v),
      show ((d * s : ℕ) : ℝ) = (d : ℝ) * s by push_cast; rfl]
    have hinv : ((N : ℝ) / v) ^ (v : ℝ) = ((v : ℝ) / N) ^ (-(v : ℝ)) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hinv, mul_assoc, ← Real.rpow_add (by positivity)]
    congr 2
    ring
  calc (N.choose v : ℝ) * (((v.choose d : ℝ) / (N.choose d : ℝ)) ^ s)
      ≤ (Real.exp 1 * (N : ℝ) / v) ^ v * (((v : ℝ) / N) ^ d) ^ s :=
        mul_le_mul hch hpow (by positivity) (by positivity)
    _ = Real.exp v * ((v : ℝ) / N) ^ ((d : ℝ) * s - v) := hmul

private lemma goldreich_factor_combine {k r m n s : ℕ}
    (hs0 : (0 : ℝ) < s) (hn0 : (0 : ℝ) < n) :
    (Real.exp 1 * (m : ℝ) / s) ^ s *
        (Real.exp ((k : ℝ) * s / 2) * (5 * (k : ℝ) * s / (4 * n)) ^ ((k : ℝ) * s / 2)) *
        (Real.exp (((r : ℝ) - 1 / 2) * s) * (2 * (r : ℝ) * s / n) ^ ((s : ℝ) / 2)) =
      (goldreichK k r * ((m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) /
        (n : ℝ) ^ (((k : ℝ) + 1) / 2))) ^ s := by
  have hpow1 : Real.exp ((k : ℝ) * s / 2) = (Real.exp ((k : ℝ) / 2)) ^ (s : ℝ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  have hpow2 :
      Real.exp (((r : ℝ) - 1 / 2) * s) = (Real.exp ((r : ℝ) - 1 / 2)) ^ (s : ℝ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hpow3 :
      (5 * (k : ℝ) * s / (4 * n)) ^ ((k : ℝ) * s / 2) =
        (((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) * (s : ℝ) ^ ((k : ℝ) / 2) /
          (n : ℝ) ^ ((k : ℝ) / 2)) ^ (s : ℝ) := by
    rw [show (k : ℝ) * s / 2 = ((k : ℝ) / 2) * s by ring, Real.rpow_mul (by positivity),
      show 5 * (k : ℝ) * s / (4 * n) = (5 * (k : ℝ) / 4) * s / n by ring,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hpow4 :
      (2 * (r : ℝ) * s / n) ^ ((s : ℝ) / 2) =
        (Real.sqrt (2 * r) * (s : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ^ (s : ℝ) := by
    rw [show (s : ℝ) / 2 = (1 / 2 : ℝ) * s by ring, Real.rpow_mul (by positivity),
      Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast (Real.exp 1 * (m : ℝ) / s),
    ← Real.rpow_natCast (goldreichK k r * ((m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) /
      (n : ℝ) ^ (((k : ℝ) + 1) / 2))),
    hpow1, hpow2, hpow3, hpow4]
  have hmr (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ (s : ℝ) * b ^ (s : ℝ) = (a * b) ^ (s : ℝ) := (Real.mul_rpow ha hb).symm
  have hmul_eq :
      (Real.exp 1 * (m : ℝ) / s) ^ (s : ℝ) *
          ((Real.exp ((k : ℝ) / 2)) ^ (s : ℝ) *
            (((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) * (s : ℝ) ^ ((k : ℝ) / 2) /
              (n : ℝ) ^ ((k : ℝ) / 2)) ^ (s : ℝ)) *
          ((Real.exp ((r : ℝ) - 1 / 2)) ^ (s : ℝ) *
            (Real.sqrt (2 * r) * (s : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ^ (s : ℝ)) =
        ((Real.exp 1 * (m : ℝ) / s) *
          (Real.exp ((k : ℝ) / 2) *
            (((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) * (s : ℝ) ^ ((k : ℝ) / 2) /
              (n : ℝ) ^ ((k : ℝ) / 2))) *
          (Real.exp ((r : ℝ) - 1 / 2) *
            (Real.sqrt (2 * r) * (s : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)))) ^ (s : ℝ) := by
    rw [hmr _ _ (Real.exp_pos _).le (by positivity),
      hmr _ _ (Real.exp_pos _).le (by positivity),
      hmr _ _ (by positivity) (by positivity),
      hmr _ _ (by positivity) (by positivity)]
  rw [hmul_eq]
  congr 1
  dsimp only [goldreichK]
  have hexp : Real.exp 1 * Real.exp ((k : ℝ) / 2) * Real.exp ((r : ℝ) - 1 / 2) =
      Real.exp ((k : ℝ) / 2 + r + 1 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hs_exp : (s : ℝ) ^ ((k : ℝ) / 2) * (s : ℝ) ^ (1 / 2 : ℝ) / s =
      (s : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hs0, div_eq_mul_inv, ← Real.rpow_neg_one (s : ℝ), ← Real.rpow_add hs0]
    congr 1
    ring
  have hn_exp : (n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ) =
      (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  calc (Real.exp 1 * (m : ℝ) / s) *
        (Real.exp ((k : ℝ) / 2) *
          (((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) * (s : ℝ) ^ ((k : ℝ) / 2) /
            (n : ℝ) ^ ((k : ℝ) / 2))) *
        (Real.exp ((r : ℝ) - 1 / 2) *
          (Real.sqrt (2 * r) * (s : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)))
      = (Real.exp 1 * Real.exp ((k : ℝ) / 2) * Real.exp ((r : ℝ) - 1 / 2) *
          ((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) * Real.sqrt (2 * r)) *
          ((m : ℝ) * ((s : ℝ) ^ ((k : ℝ) / 2) * (s : ℝ) ^ (1 / 2 : ℝ) / s) /
            ((n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ (1 / 2 : ℝ))) := by ring
    _ = Real.exp ((k : ℝ) / 2 + r + 1 / 2) * ((5 * (k : ℝ) / 4) ^ ((k : ℝ) / 2)) *
          Real.sqrt (2 * r) *
          ((m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) / (n : ℝ) ^ (((k : ℝ) + 1) / 2)) := by
        rw [hexp, hs_exp, hn_exp]

/-- Single-tuple `(s, v₁, v₂)` first-moment upper bound: the expected number of `s`-element gate
subsets spanning at most `(v₁, v₂)` vertices is at most
`(K_{k, r} * s ^ ((k - 1)/2) * n ^ (-ε)) ^ s`. -/
theorem single_tuple_expectation_le {n₁ n₂ k r m n s v₁ v₂ : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ)) (hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ))
    (hnpos : 0 < n) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (hv1_lo : k ≤ v₁) (hv1_hi : 2 * v₁ ≤ k * s) (hv1_n : k * s ≤ 2 * n₁)
    (hv2_lo : r ≤ v₂) (hv2_hi : 2 * v₂ ≤ (2 * r - 1) * s) (hv2_n : r * s ≤ n₂) :
    (m.choose s : ℝ) * (n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s) *
        (n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s) ≤
      (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn1_pos : (0 : ℝ) < n₁ := by linarith
  have hn2_pos : (0 : ℝ) < n₂ := by linarith
  have hv1_le_n1 : v₁ ≤ n₁ := by omega
  have hv2_le_n2 : v₂ ≤ n₂ := by
    have : (2 * r - 1) * s ≤ 2 * (r * s) := by
      zify [show 1 ≤ 2 * r by omega]
      nlinarith
    omega
  have hchoose_m : (m.choose s : ℝ) ≤ (Real.exp 1 * (m : ℝ) / s) ^ s :=
    Cslib.Choose.RealBounds.choose_le_exp_mul_div_pow m s
  have hfac1 :
      (n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s) ≤
        Real.exp ((k : ℝ) * s / 2) * (5 * (k : ℝ) * s / (4 * n)) ^ ((k : ℝ) * s / 2) := by
    have hv1_pos : (0 : ℝ) < v₁ := by exact_mod_cast (by omega : 0 < v₁)
    have hleft := binomial_subset_product_le (by omega) hv1_lo hv1_le_n1
      (by omega : 1 ≤ n₁) (s := s)
    have hv1_half : (v₁ : ℝ) ≤ (k : ℝ) * s / 2 := by
      have : (2 : ℝ) * v₁ ≤ (k : ℝ) * s := by exact_mod_cast hv1_hi
      linarith
    have hks_half_n1 : (k : ℝ) * s / 2 ≤ n₁ := by
      have : (k : ℝ) * s ≤ 2 * n₁ := by exact_mod_cast hv1_n
      linarith
    have hks_half_ks : (k : ℝ) * s / 2 ≤ (k : ℝ) * s := by
      linarith [mul_nonneg hk0.le hs0.le]
    refine hleft.trans ?_
    have hmono := exp_mul_div_rpow_le_of_le hv1_pos hv1_half hks_half_n1 hks_half_ks
    rw [show (k : ℝ) * s - (k : ℝ) * s / 2 = (k : ℝ) * s / 2 by ring] at hmono
    refine hmono.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (Real.exp_pos _).le)
    rw [div_le_div_iff₀ hn1_pos (by positivity)]
    nlinarith [mul_nonneg hk0.le hs0.le]
  have hfac2 :
      (n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s) ≤
        Real.exp (((r : ℝ) - 1 / 2) * s) * (2 * (r : ℝ) * s / n) ^ ((s : ℝ) / 2) := by
    have hv2_pos : (0 : ℝ) < v₂ := by exact_mod_cast (by omega : 0 < v₂)
    have hleft := binomial_subset_product_le (by omega) hv2_lo hv2_le_n2
      (by omega : 1 ≤ n₂) (s := s)
    let v₂' : ℝ := ((r : ℝ) - 1 / 2) * s
    have hv2_le : (v₂ : ℝ) ≤ v₂' := by
      have h2v : (2 : ℝ) * v₂ ≤ ((2 * r - 1 : ℕ) : ℝ) * s := by exact_mod_cast hv2_hi
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at h2v
      push_cast at h2v
      dsimp only [v₂']
      linarith
    have hv2'_nn : 0 ≤ v₂' := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      dsimp only [v₂']
      nlinarith
    have hv2'_le_n2 : v₂' ≤ n₂ := by
      have hrn : (r : ℝ) * s ≤ n₂ := by exact_mod_cast hv2_n
      dsimp only [v₂']
      nlinarith
    have hv2'_le_M : v₂' ≤ (r : ℝ) * s := by dsimp only [v₂']; nlinarith
    have hmono := exp_mul_div_rpow_le_of_le hv2_pos hv2_le hv2'_le_n2 hv2'_le_M
    have hexp_eq : (r : ℝ) * s - v₂' = (s : ℝ) / 2 := by dsimp only [v₂']; ring
    rw [hexp_eq] at hmono
    refine hleft.trans (hmono.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hv2'_nn hn2_pos.le) ?_ (by positivity))
      (Real.exp_pos _).le))
    rw [div_le_div_iff₀ hn2_pos hn0]
    nlinarith
  have hcomb := goldreich_factor_combine (k := k) (r := r) (m := m) hs0 hn0
  have hm_div : (m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) / (n : ℝ) ^ (((k : ℝ) + 1) / 2) ≤
      (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) := by
    have h1 : (m : ℝ) / (n : ℝ) ^ (((k : ℝ) + 1) / 2) ≤ (n : ℝ) ^ (-ε) := by
      rw [div_le_iff₀ (by positivity)]
      calc (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε) := hm_le
        _ = (n : ℝ) ^ (-ε) * (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
            rw [← Real.rpow_add hn0]
            congr 1
            ring
    calc (m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) / (n : ℝ) ^ (((k : ℝ) + 1) / 2)
        = (s : ℝ) ^ (((k : ℝ) - 1) / 2) * ((m : ℝ) / (n : ℝ) ^ (((k : ℝ) + 1) / 2)) := by ring
      _ ≤ (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hprod_le :
      (m.choose s : ℝ) * (n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s) *
          (n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s) ≤
        (Real.exp 1 * (m : ℝ) / s) ^ s *
          (Real.exp ((k : ℝ) * s / 2) * (5 * (k : ℝ) * s / (4 * n)) ^ ((k : ℝ) * s / 2)) *
          (Real.exp (((r : ℝ) - 1 / 2) * s) * (2 * (r : ℝ) * s / n) ^ ((s : ℝ) / 2)) := by
    have h1 :
        (m.choose s : ℝ) * ((n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s)) *
            ((n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s)) ≤
          (Real.exp 1 * (m : ℝ) / s) ^ s *
            (Real.exp ((k : ℝ) * s / 2) * (5 * (k : ℝ) * s / (4 * n)) ^ ((k : ℝ) * s / 2)) *
            (Real.exp (((r : ℝ) - 1 / 2) * s) * (2 * (r : ℝ) * s / n) ^ ((s : ℝ) / 2)) :=
      mul_le_mul (mul_le_mul hchoose_m hfac1 (by positivity) (by positivity)) hfac2
        (by positivity) (by positivity)
    linarith [show
      (m.choose s : ℝ) * (n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s) *
          (n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s) =
        (m.choose s : ℝ) * ((n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s)) *
          ((n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s)) by ring]
  have hKpos := (goldreichK_pos hk hr).le
  have hbase_nn : 0 ≤ goldreichK k r *
      ((m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) / (n : ℝ) ^ (((k : ℝ) + 1) / 2)) :=
    mul_nonneg hKpos (by positivity)
  refine hprod_le.trans (hcomb ▸ pow_le_pow_left₀ hbase_nn ?_ s)
  calc goldreichK k r * ((m : ℝ) * (s : ℝ) ^ (((k : ℝ) - 1) / 2) / (n : ℝ) ^ (((k : ℝ) + 1) / 2))
      ≤ goldreichK k r * ((s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) :=
        mul_le_mul_of_nonneg_left hm_div hKpos
    _ = goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) := by ring

end Cslib.Complexity.RangeAvoidance
