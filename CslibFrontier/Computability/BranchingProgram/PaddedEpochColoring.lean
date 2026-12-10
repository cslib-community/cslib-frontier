/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Contributors to cslib-frontier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Padded-product hypergraph two-coloring and base-optimal branching-program decompositions

This module strengthens the hypergraph two-coloring arguments underlying the balanced-rectangle
decompositions in `CslibFrontier.Computability.BranchingProgram.ReadK` and
`CslibFrontier.Computability.BranchingProgram.TimeSpace`.

In both earlier arguments, averaging `|A_U| · |B_U|` over uniform two-colorings `U ⊆ Fin L` and
then bounding the larger foot trivially by `m` forfeits a square-root factor in the exponential
base (`4^k` instead of `2^k` in `ReadK`; `256^k` instead of `4^k` and `2^k` in `TimeSpace`).
Instead, we equalize every vertex's hyperedge degree to `d_max` by adjoining pairwise-disjoint
dummy epochs `Fin L ⊕ Σ i : V, Fin (d_max - #(E i))`, compute both exact moments
`𝔼[|Â| + |B̂|] = 2 · |V| · 2^{-d_max}` and `𝔼[|Â| · |B̂|] = |DisjPairs(V)| · 4^{-d_max}`, and apply
the pointwise inequality `a * b ≤ min a b * (a + b)`. This eliminates the trivial `|B| ≤ m` step
and extracts the exact base `2^{-d_max}`.

## Main results

* `Cslib.BranchingPrograms.exists_padded_twoColoring_min_ge`: original padded-product hypergraph
  two-coloring lemma establishing
  `⌈|DisjPairs(V)| / (2 * |V| * 2 ^ d_max)⌉ ≤ min |A_U| |B_U|` with `Disjoint A_U B_U`.
* `Cslib.BranchingPrograms.exists_balanced_disjoint_sets_of_bounded_freq_two_pow` and
  `Cslib.BranchingPrograms.NBP.exists_balancedRectangle_cover_of_isReadK_two_pow`: original
  base-optimal `4 ^ k → 2 ^ k` upgrade of the syntactic read-`k` balanced-rectangle cover
  ([Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993],
  [Okol'nishnikova][Okolnishnikova1993]), raising rectangle width to `m / (16 * 2 ^ k)` for
  `m ≥ 64 * k ^ 2 * 2 ^ k` at unchanged cover size `(P.wireCount + 1) ^ (4 * k ^ 2)`.
* `Cslib.BranchingPrograms.completeHypergraph_min_le_two_pow`,
  `Cslib.BranchingPrograms.completeHypergraph_min_lt_two_pow`, and
  `Cslib.BranchingPrograms.completeHypergraph_deg_le`: exact base-`2 ^ k` upper barrier on the
  complete `k`-uniform hypergraph `K_L^{(k)}`, proving `2 ^ k * min |A_U| |B_U| ≤ C(L, k)` for
  every coloring `U` (strict for `2 ≤ k ≤ L`).
* `Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime_four_pow` and
  `Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime_two_pow`:
  two-tier (`256 ^ k → 4 ^ k → 2 ^ k`) upgrades of the general non-oblivious epoch-trace
  decomposition ([Beame, Saks, Sun and Vee][BeameSaksSunVee2003], [Ajtai][Ajtai1999]) using exact
  binomial double-counting over disjoint `(s', s')`-pairs without `s → s / 2` halving.
* `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_lower_bound_four_pow`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_space_lower_bound_two_pow`, and
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_sharp_log_lower_bound`: fixed-problem
  `p`-way time–space tradeoffs for explicit Cauchy quadratic forms over `𝔽_p`, sharpening the
  logarithmic slope in `TimeSpace.lean` from `1 / 11` to `1 - o(1)`
  (`m * Nat.log 2 (m / (S + 1)) ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12)`).

## References

* [M. Ajtai, *A Non-linear Time Lower Bound for Boolean Branching Programs*][Ajtai1999]
* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

/-! ### Section 1: Padded-product hypergraph two-coloring lemma -/

/-- Exact count of subsets `S : Finset α` containing `P` and disjoint from `Q` for disjoint
`P, Q : Finset α`. -/
private theorem card_filter_subset_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) :
    #{S : Finset α | P ⊆ S ∧ Disjoint Q S} = 2 ^ (Fintype.card α - (#P + #Q)) := by
  have hbij : #{S : Finset α | P ⊆ S ∧ Disjoint Q S} = #((P ∪ Q)ᶜ.powerset) := by
    refine Finset.card_bij (fun S _ => S \ P) (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ hEq => ?_)
      (fun T hT => ?_)
    · obtain ⟨_, hPS, hQS⟩ := mem_filter.mp hS
      rw [mem_powerset]
      intro a ha
      rw [mem_sdiff] at ha
      rw [mem_compl, mem_union]
      rintro (hP | hQ)
      · exact ha.2 hP
      · exact disjoint_left.mp hQS hQ ha.1
    · have hP₁ := (mem_filter.mp hS₁).2.1
      have hP₂ := (mem_filter.mp hS₂).2.1
      rw [← union_sdiff_of_subset hP₁, ← union_sdiff_of_subset hP₂, hEq]
    · rw [mem_powerset] at hT
      refine ⟨P ∪ T, mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩, ?_⟩
      · rw [disjoint_union_right]
        refine ⟨hd.symm, disjoint_left.mpr fun a haQ haT => ?_⟩
        have hmem := hT haT
        rw [mem_compl, mem_union] at hmem
        exact hmem (Or.inr haQ)
      · rw [union_sdiff_cancel_left]
        exact disjoint_left.mpr fun a haP haT => by
          have hmem := hT haT
          rw [mem_compl, mem_union] at hmem
          exact hmem (Or.inl haP)
  rw [hbij, card_powerset, card_compl, card_union_of_disjoint hd]

private theorem mul_le_min_mul_add (a b : ℕ) : a * b ≤ min a b * (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact Nat.mul_le_mul_left a (Nat.le_add_left b a)
  · rw [min_eq_right h, mul_comm a b]
    exact Nat.mul_le_mul_left b (Nat.le_add_right a b)

/-- Multiplicative form of the padded-product hypergraph two-coloring lemma: adjoining
pairwise-disjoint dummy epochs `Fin L ⊕ Σ i : V, Fin (d_max - #(E i))` equalizes all vertex
degrees to `d_max`, yielding a subset `U : Finset (Fin L)` with `Disjoint A_U B_U` and
`#(DisjPairs(V)) ≤ 2 * #V * 2 ^ d_max * min #A_U #B_U`. -/
private theorem exists_padded_twoColoring_mul_le {ι : Type*} {L d_max : ℕ}
    (V : Finset ι) (E : ι → Finset (Fin L))
    (hpos : ∀ i ∈ V, 1 ≤ (E i).card) (hle : ∀ i ∈ V, (E i).card ≤ d_max) :
    ∃ U : Finset (Fin L),
      let A := V.filter fun i => E i ⊆ U
      let B := V.filter fun i => Disjoint (E i) U
      let disjPairs := (V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)
      Disjoint A B ∧
      disjPairs.card ≤ 2 * V.card * 2 ^ d_max * min A.card B.card := by
  classical
  let disjPairs : Finset (ι × ι) := (V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)
  have hAB_disj : ∀ U : Finset (Fin L),
      Disjoint (V.filter fun i => E i ⊆ U) (V.filter fun i => Disjoint (E i) U) := by
    intro U
    refine disjoint_left.mpr fun i hiA hiB => ?_
    have hiV : i ∈ V := (mem_filter.mp hiA).1
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hpos i hiV)
    exact disjoint_left.mp (mem_filter.mp hiB).2 he ((mem_filter.mp hiA).2 he)
  by_cases hdp0 : disjPairs.card = 0
  · exact ⟨∅, hAB_disj ∅, by simp [disjPairs, hdp0]⟩
  -- Nonempty disjoint-pair regime: adjoin pairwise-disjoint dummy epochs to equalize degrees.
  let Ω := Fin L ⊕ Σ i : V, Fin (d_max - (E i.val).card)
  let N : ℕ := Fintype.card Ω
  let inlEmb : Fin L ↪ Ω := ⟨Sum.inl, Sum.inl_injective⟩
  let dummyEmb (i : V) : Fin (d_max - (E i.val).card) ↪ Ω :=
    ⟨fun r => Sum.inr ⟨i, r⟩, fun _ _ h => by
      have hsig := Sum.inr.inj h
      exact eq_of_heq (Sigma.mk.inj hsig).2⟩
  let Ehat (i : V) : Finset Ω := (E i.val).map inlEmb ∪ Finset.univ.map (dummyEmb i)
  have hEhat_disj_parts (i : V) :
      Disjoint ((E i.val).map inlEmb) (Finset.univ.map (dummyEmb i)) := by
    refine disjoint_left.mpr fun ω h1 h2 => ?_
    rcases mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases mem_map.mp h2 with ⟨_, _, hEq⟩
    exact Sum.inl_ne_inr hEq.symm
  have hEhat_card (i : V) : (Ehat i).card = d_max := by
    rw [card_union_of_disjoint (hEhat_disj_parts i), card_map, card_map, card_univ,
      Fintype.card_fin]
    have hle_i := hle i.val i.property
    omega
  have hEhat_disj_iff (i j : V) : Disjoint (Ehat i) (Ehat j) ↔ Disjoint (E i.val) (E j.val) := by
    constructor
    · intro hd
      refine disjoint_left.mpr fun e hei hej => ?_
      exact disjoint_left.mp hd
        (mem_union_left _ (mem_map.mpr ⟨e, hei, rfl⟩))
        (mem_union_left _ (mem_map.mpr ⟨e, hej, rfl⟩))
    · intro hd
      have hne : i ≠ j := by
        intro heq
        subst heq
        obtain ⟨e, he⟩ := Finset.card_pos.mp (hpos i.val i.property)
        exact disjoint_left.mp hd he he
      refine disjoint_left.mpr fun ω h1 h2 => ?_
      rcases mem_union.mp h1 with h1l | h1r <;> rcases mem_union.mp h2 with h2l | h2r
      · rcases mem_map.mp h1l with ⟨e₁, he₁, rfl⟩
        rcases mem_map.mp h2l with ⟨e₂, he₂, hEq⟩
        have heq : e₁ = e₂ := Sum.inl.inj hEq.symm
        exact disjoint_left.mp hd he₁ (heq ▸ he₂)
      · rcases mem_map.mp h1l with ⟨_, _, rfl⟩
        rcases mem_map.mp h2r with ⟨_, _, hEq⟩
        exact Sum.inl_ne_inr hEq.symm
      · rcases mem_map.mp h1r with ⟨_, _, rfl⟩
        rcases mem_map.mp h2l with ⟨_, _, hEq⟩
        exact Sum.inl_ne_inr hEq
      · rcases mem_map.mp h1r with ⟨r₁, _, rfl⟩
        rcases mem_map.mp h2r with ⟨r₂, _, hEq⟩
        have hsig := Sum.inr.inj hEq
        exact hne (Sigma.mk.inj hsig).1.symm
  -- Since `disjPairs` is nonempty, `2 * d_max ≤ N`.
  have h2d_le_N : 2 * d_max ≤ N := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdp0)
    have hp' := mem_filter.mp hp
    have hp1 : p.1 ∈ V := (mem_product.mp hp'.1).1
    have hp2 : p.2 ∈ V := (mem_product.mp hp'.1).2
    have hdisj_hat : Disjoint (Ehat ⟨p.1, hp1⟩) (Ehat ⟨p.2, hp2⟩) :=
      (hEhat_disj_iff ⟨p.1, hp1⟩ ⟨p.2, hp2⟩).mpr hp'.2
    have hcard_u : (Ehat ⟨p.1, hp1⟩ ∪ Ehat ⟨p.2, hp2⟩).card ≤ N :=
      card_le_univ (Ehat ⟨p.1, hp1⟩ ∪ Ehat ⟨p.2, hp2⟩)
    rw [card_union_of_disjoint hdisj_hat, hEhat_card, hEhat_card] at hcard_u
    omega
  let Ahat : Finset Ω → Finset V := fun Uhat => Finset.univ.filter fun i => Ehat i ⊆ Uhat
  let Bhat : Finset Ω → Finset V := fun Uhat => Finset.univ.filter fun i => Disjoint (Ehat i) Uhat
  -- First moment: `∑ Uhat, (#(Ahat Uhat) + #(Bhat Uhat)) = 2 * #V * 2 ^ (N - d_max)`.
  have hsum_add :
      ∑ Uhat : Finset Ω, ((Ahat Uhat).card + (Bhat Uhat).card) =
        2 * V.card * 2 ^ (N - d_max) := by
    have hA : ∑ Uhat : Finset Ω, (Ahat Uhat).card = V.card * 2 ^ (N - d_max) := by
      calc ∑ Uhat : Finset Ω, (Ahat Uhat).card
          = ∑ Uhat : Finset Ω, ∑ i : V, if Ehat i ⊆ Uhat then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ i : V, ∑ Uhat : Finset Ω, if Ehat i ⊆ Uhat then 1 else 0 := Finset.sum_comm
        _ = ∑ i : V, #{Uhat : Finset Ω | Ehat i ⊆ Uhat ∧ Disjoint (∅ : Finset Ω) Uhat} :=
            Finset.sum_congr rfl fun i _ => by
              rw [← Finset.card_filter]
              congr 1; ext Uhat; simp
        _ = ∑ _i : V, 2 ^ (N - d_max) :=
            Finset.sum_congr rfl fun i _ => by
              rw [card_filter_subset_disjoint (Ehat i) ∅ (disjoint_empty_right _), hEhat_card i,
                card_empty, add_zero]
        _ = V.card * 2 ^ (N - d_max) := by simp
    have hB : ∑ Uhat : Finset Ω, (Bhat Uhat).card = V.card * 2 ^ (N - d_max) := by
      calc ∑ Uhat : Finset Ω, (Bhat Uhat).card
          = ∑ Uhat : Finset Ω, ∑ i : V, if Disjoint (Ehat i) Uhat then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ i : V, ∑ Uhat : Finset Ω, if Disjoint (Ehat i) Uhat then 1 else 0 := Finset.sum_comm
        _ = ∑ i : V, #{Uhat : Finset Ω | (∅ : Finset Ω) ⊆ Uhat ∧ Disjoint (Ehat i) Uhat} :=
            Finset.sum_congr rfl fun i _ => by
              rw [← Finset.card_filter]
              exact congrArg Finset.card (by ext Uhat; simp)
        _ = ∑ _i : V, 2 ^ (N - d_max) :=
            Finset.sum_congr rfl fun i _ => by
              rw [card_filter_subset_disjoint ∅ (Ehat i) (disjoint_empty_left _), hEhat_card i,
                card_empty, zero_add]
        _ = V.card * 2 ^ (N - d_max) := by simp
    rw [Finset.sum_add_distrib, hA, hB]
    ring
  -- Second moment: `∑ Uhat, #(Ahat Uhat) * #(Bhat Uhat) = #disjPairs * 2 ^ (N - 2 * d_max)`.
  have hsum_mul :
      ∑ Uhat : Finset Ω, (Ahat Uhat).card * (Bhat Uhat).card =
        disjPairs.card * 2 ^ (N - 2 * d_max) := by
    have hcard_dp :
        (∑ i : V, ∑ j : V,
            if Disjoint (E i.val) (E j.val) then (1 : ℕ) else 0) = disjPairs.card := by
      have hbij : disjPairs.card =
          #((Finset.univ : Finset (V × V)).filter fun p => Disjoint (E p.1.val) (E p.2.val)) := by
        refine Finset.card_bij (fun p hp => (⟨p.1, (mem_product.mp (mem_filter.mp hp).1).1⟩,
          ⟨p.2, (mem_product.mp (mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
        · intro p hp
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ hEq
          have h1 := congrArg (fun q : V × V => q.1.val) hEq
          have h2 := congrArg (fun q : V × V => q.2.val) hEq
          exact Prod.ext h1 h2
        · intro q hq
          exact ⟨(q.1.val, q.2.val), mem_filter.mpr ⟨mem_product.mpr ⟨q.1.property, q.2.property⟩,
            (mem_filter.mp hq).2⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ Uhat : Finset Ω, (Ahat Uhat).card * (Bhat Uhat).card
        = ∑ i : V, ∑ j : V, #{Uhat : Finset Ω | Ehat i ⊆ Uhat ∧ Disjoint (Ehat j) Uhat} := by
            simp only [Ahat, Bhat, Finset.card_filter, Finset.sum_mul_sum]
            sum_ring [ite_mul, one_mul, zero_mul, ite_and]
      _ = ∑ i : V, ∑ j : V,
            if Disjoint (E i.val) (E j.val) then 2 ^ (N - 2 * d_max) else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hd : Disjoint (E i.val) (E j.val)
          · rw [ite_eq_left hd, card_filter_subset_disjoint (Ehat i) (Ehat j)
              ((hEhat_disj_iff i j).mpr hd), hEhat_card i, hEhat_card j, two_mul]
          · rw [ite_eq_right hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro Uhat _ ⟨hsub, hdisj⟩
            exact hd ((hEhat_disj_iff i j).mp (disjoint_of_subset_left hsub hdisj.symm))
      _ = (∑ i : V, ∑ j : V, if Disjoint (E i.val) (E j.val) then (1 : ℕ) else 0) *
            2 ^ (N - 2 * d_max) := by
          sum_ring [ite_mul, one_mul, zero_mul]
      _ = disjPairs.card * 2 ^ (N - 2 * d_max) := by rw [hcard_dp]
  -- Pick `Uhat*` maximizing `min #(Ahat Uhat) #(Bhat Uhat)`.
  obtain ⟨Ustar, _, hmax⟩ := Finset.exists_max_image (univ : Finset (Finset Ω))
    (fun Uhat => min (Ahat Uhat).card (Bhat Uhat).card) univ_nonempty
  set M : ℕ := min (Ahat Ustar).card (Bhat Ustar).card
  have hpow_split : 2 ^ (N - d_max) = 2 ^ d_max * 2 ^ (N - 2 * d_max) := by
    rw [← pow_add]
    congr 1
    omega
  have hmul_bound :
      disjPairs.card * 2 ^ (N - 2 * d_max) ≤
        (2 * V.card * 2 ^ d_max * M) * 2 ^ (N - 2 * d_max) := by
    calc disjPairs.card * 2 ^ (N - 2 * d_max)
        = ∑ Uhat : Finset Ω, (Ahat Uhat).card * (Bhat Uhat).card := hsum_mul.symm
      _ ≤ ∑ Uhat : Finset Ω,
            min (Ahat Uhat).card (Bhat Uhat).card * ((Ahat Uhat).card + (Bhat Uhat).card) :=
          Finset.sum_le_sum fun Uhat _ => mul_le_min_mul_add _ _
      _ ≤ ∑ Uhat : Finset Ω, M * ((Ahat Uhat).card + (Bhat Uhat).card) :=
          Finset.sum_le_sum fun Uhat _ => Nat.mul_le_mul_right _ (hmax Uhat (mem_univ Uhat))
      _ = M * ∑ Uhat : Finset Ω, ((Ahat Uhat).card + (Bhat Uhat).card) :=
          (Finset.mul_sum ..).symm
      _ = M * (2 * V.card * 2 ^ (N - d_max)) := by rw [hsum_add]
      _ = (2 * V.card * 2 ^ d_max * M) * 2 ^ (N - 2 * d_max) := by rw [hpow_split]; ring
  have hM_bound : disjPairs.card ≤ 2 * V.card * 2 ^ d_max * M :=
    Nat.le_of_mul_le_mul_right hmul_bound (pow_pos (by omega : 0 < 2) _)
  -- Project `Ustar` onto real epochs `Fin L`.
  let U : Finset (Fin L) := Finset.univ.filter fun e => Sum.inl e ∈ Ustar
  have hA_le : (Ahat Ustar).card ≤ (V.filter fun i => E i ⊆ U).card := by
    have hsub : (Ahat Ustar).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        V.filter fun i => E i ⊆ U := by
      intro i hi
      rcases mem_map.mp hi with ⟨⟨j, hjV⟩, hjA, rfl⟩
      refine mem_filter.mpr ⟨hjV, fun e he => ?_⟩
      refine mem_filter.mpr ⟨mem_univ e, ?_⟩
      exact (mem_filter.mp hjA).2 (mem_union_left _ (mem_map.mpr ⟨e, he, rfl⟩))
    simpa [card_map] using card_le_card hsub
  have hB_le : (Bhat Ustar).card ≤ (V.filter fun i => Disjoint (E i) U).card := by
    have hsub : (Bhat Ustar).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        V.filter fun i => Disjoint (E i) U := by
      intro i hi
      rcases mem_map.mp hi with ⟨⟨j, hjV⟩, hjB, rfl⟩
      refine mem_filter.mpr ⟨hjV, disjoint_left.mpr fun e he heU => ?_⟩
      exact disjoint_left.mp (mem_filter.mp hjB).2
        (mem_union_left _ (mem_map.mpr ⟨e, he, rfl⟩)) (mem_filter.mp heU).2
    simpa [card_map] using card_le_card hsub
  have hmin_le : M ≤ min (V.filter fun i => E i ⊆ U).card
      (V.filter fun i => Disjoint (E i) U).card :=
    le_min (le_trans (min_le_left _ _) hA_le) (le_trans (min_le_right _ _) hB_le)
  exact ⟨U, hAB_disj U, hM_bound.trans (Nat.mul_le_mul_left _ hmin_le)⟩

/-- **Padded-product hypergraph two-coloring lemma** (original): given a finite vertex set `V`
whose epoch sets `E i ⊆ Fin L` satisfy `1 ≤ #(E i) ≤ d_max` for all `i ∈ V`, there exists a
two-coloring `U : Finset (Fin L)` whose monochromatic classes `A = {i ∈ V | E i ⊆ U}` and
`B = {i ∈ V | Disjoint (E i) U}` are disjoint and satisfy
`⌈#(DisjPairs(V)) / (2 * #V * 2 ^ d_max)⌉ ≤ min #A #B`
(written in exact `ℕ` ceiling division `(a + d - 1) / d`). -/
theorem exists_padded_twoColoring_min_ge {ι : Type*} {L d_max : ℕ}
    (V : Finset ι) (E : ι → Finset (Fin L))
    (hpos : ∀ i ∈ V, 1 ≤ (E i).card) (hle : ∀ i ∈ V, (E i).card ≤ d_max) :
    ∃ U : Finset (Fin L),
      let A := V.filter fun i => E i ⊆ U
      let B := V.filter fun i => Disjoint (E i) U
      let disjPairs := (V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)
      Disjoint A B ∧
      (disjPairs.card + 2 * V.card * 2 ^ d_max - 1) / (2 * V.card * 2 ^ d_max) ≤
        min A.card B.card := by
  obtain ⟨U, hdisj, hmul⟩ := exists_padded_twoColoring_mul_le V E hpos hle
  refine ⟨U, hdisj, ?_⟩
  set D : ℕ := 2 * V.card * 2 ^ d_max
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    have hlt : ((V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)).card + D - 1 <
        D * (min (V.filter fun i => E i ⊆ U).card
          (V.filter fun i => Disjoint (E i) U).card + 1) := by
      have hmul' : D * (min (V.filter fun i => E i ⊆ U).card
            (V.filter fun i => Disjoint (E i) U).card + 1) =
          D * min (V.filter fun i => E i ⊆ U).card
            (V.filter fun i => Disjoint (E i) U).card + D := by ring
      omega
    have hdiv_lt :
        (((V ×ˢ V).filter fun p => Disjoint (E p.1) (E p.2)).card + D - 1) / D <
          min (V.filter fun i => E i ⊆ U).card (V.filter fun i => Disjoint (E i) U).card + 1 :=
      (Nat.div_lt_iff_lt_mul hDpos).mpr (by rw [mul_comm]; exact hlt)
    omega

/-! ### Section 2: Base-optimal `4 ^ k → 2 ^ k` syntactic read-`k` rectangle cover and `K_L^{(k)}`
optimality -/

/-- **Base-optimal hypergraph two-coloring for bounded-frequency segment families** (original
upgrade of `ReadK.lean`'s `4 ^ k` bound to `2 ^ k`): given `U : Fin q → Finset (Fin m)` with
`#(U a) ≤ m / (4 * k)` and every coordinate in at most `k` segments (`1 ≤ k`,
`64 * k ^ 2 * 2 ^ k ≤ m`), plus an excluded set `W` of size `≤ 4 * k ^ 2`, there exist
`S : Finset (Fin q)` and disjoint `A, B ⊆ Fin m \ W` of size at least `m / (16 * 2 ^ k)` each
such that `S`-segments avoid `B` and `Sᶜ`-segments avoid `A`. -/
theorem exists_balanced_disjoint_sets_of_bounded_freq_two_pow {m k q : ℕ}
    (hk : 1 ≤ k) (hm : 64 * k ^ 2 * 2 ^ k ≤ m)
    (U : Fin q → Finset (Fin m))
    (hU_card : ∀ a, (U a).card ≤ m / (4 * k))
    (hU_freq : ∀ i, #{a : Fin q | i ∈ U a} ≤ k)
    (W : Finset (Fin m)) (hW : W.card ≤ 4 * k ^ 2) :
    ∃ (S : Finset (Fin q)) (A B : Finset (Fin m)),
      Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧
      (∀ a ∈ S, Disjoint (U a) B) ∧
      (∀ a ∉ S, Disjoint (U a) A) ∧
      m / (16 * 2 ^ k) ≤ A.card ∧ m / (16 * 2 ^ k) ≤ B.card := by
  classical
  let occ : Fin m → Finset (Fin q) := fun i => Finset.univ.filter fun a => i ∈ U a
  let Z : Finset (Fin m) := Finset.univ.filter fun i => occ i = ∅
  let V : Finset (Fin m) := Zᶜ
  have h2k_ge : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    simpa using this
  by_cases hZ : m ≤ 2 * Z.card
  · -- Case 1: at least `m / 2` coordinates never appear in any segment.
    let Z' : Finset (Fin m) := Z \ W
    have hZ'_card : m - 8 * k ^ 2 ≤ 2 * Z'.card := by
      have : Z.card - W.card ≤ Z'.card := le_card_sdiff W Z
      omega
    obtain ⟨A, hAZ', hAcard⟩ := exists_subset_card_eq (Nat.div_le_self Z'.card 2)
    let B : Finset (Fin m) := Z' \ A
    have hBcard : Z'.card / 2 ≤ B.card := by
      have hcard := card_sdiff_add_card_eq_card hAZ'
      change B.card + A.card = Z'.card at hcard
      omega
    have hZ_avoid : ∀ i ∈ Z', ∀ a : Fin q, i ∉ U a := by
      intro i hi a hia
      have hemp : occ i = ∅ := (mem_filter.mp (mem_sdiff.mp hi).1).2
      have hmem : a ∈ occ i := mem_filter.mpr ⟨mem_univ a, hia⟩
      rw [hemp] at hmem
      exact notMem_empty a hmem
    have hhalf_ge : m / (16 * 2 ^ k) ≤ Z'.card / 2 := by
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      have h1 : 16 * k ^ 2 + 4 ≤ m :=
        (by omega : 16 * k ^ 2 + 4 ≤ 64 * k ^ 2 * 2).trans
          ((Nat.mul_le_mul_left _ (by omega : 2 ≤ 2 ^ k)).trans hm)
      have h2 : m / 2 ≤ 2 * Z'.card := by omega
      have h3 : m / 8 ≤ Z'.card / 2 := by omega
      exact (Nat.div_le_div_left (by omega : 8 ≤ 16 * 2 ^ k) (by omega)).trans h3
    refine ⟨∅, A, B, disjoint_sdiff, disjoint_of_subset_left hAZ' sdiff_disjoint,
      disjoint_of_subset_left sdiff_subset sdiff_disjoint, ?_, ?_,
      hAcard ▸ hhalf_ge, hhalf_ge.trans hBcard⟩
    · intro a ha; exact (notMem_empty a ha).elim
    · intro a _
      exact disjoint_right.mpr fun i hiA => hZ_avoid i (hAZ' hiA) a
  · -- Case 2: more than `m / 2` coordinates appear in `1 .. k` segments; apply padded 2-coloring.
    have hV : m < 2 * V.card := by
      have hcard := card_compl_add_card Z
      change V.card + Z.card = Fintype.card (Fin m) at hcard
      rw [Fintype.card_fin] at hcard
      omega
    have hV_pos : 0 < V.card := by omega
    have hV_pos_occ : ∀ i ∈ V, 1 ≤ (occ i).card := by
      intro i hi
      have hne : occ i ≠ ∅ := by
        have := mem_compl.mp hi
        simpa [Z] using this
      exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    have hpartners : ∀ i ∈ V, m ≤ 4 * #{j ∈ V | Disjoint (occ i) (occ j)} := by
      intro i _
      let bad : Finset (Fin m) := (occ i).biUnion U
      have hbad_card : 4 * bad.card ≤ m := by
        have h1 : bad.card ≤ ∑ a ∈ occ i, (U a).card := card_biUnion_le
        have h2 : ∑ a ∈ occ i, (U a).card ≤ (occ i).card * (m / (4 * k)) := by
          calc ∑ a ∈ occ i, (U a).card
              ≤ ∑ _a ∈ occ i, (m / (4 * k)) := sum_le_sum fun a _ => hU_card a
            _ = (occ i).card * (m / (4 * k)) := by simp
        have h3 : (occ i).card * (m / (4 * k)) ≤ k * (m / (4 * k)) :=
          Nat.mul_le_mul_right _ (hU_freq i)
        have h4 : 4 * (k * (m / (4 * k))) = (4 * k) * (m / (4 * k)) := by ring
        have h5 : (4 * k) * (m / (4 * k)) ≤ m := Nat.mul_div_le m (4 * k)
        omega
      have hsub : V \ bad ⊆ V.filter fun j => Disjoint (occ i) (occ j) := by
        intro j hj
        rw [mem_sdiff] at hj
        refine mem_filter.mpr ⟨hj.1, disjoint_left.mpr fun a hai haj => ?_⟩
        exact hj.2 (mem_biUnion.mpr ⟨a, hai, (mem_filter.mp haj).2⟩)
      have hdiff : V.card - bad.card ≤ (V \ bad).card := le_card_sdiff bad V
      have hle := card_le_card hsub
      omega
    let disjPairs : Finset (Fin m × Fin m) := (V ×ˢ V).filter fun p => Disjoint (occ p.1) (occ p.2)
    have hdp_eq : disjPairs.card = ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)} := by
      simp only [disjPairs, Finset.card_filter, Finset.sum_product]
    have hdp_ge : V.card * m ≤ 4 * disjPairs.card := by
      rw [hdp_eq, Finset.mul_sum]
      calc V.card * m = ∑ _i ∈ V, m := by simp
        _ ≤ ∑ i ∈ V, 4 * #{j ∈ V | Disjoint (occ i) (occ j)} :=
          Finset.sum_le_sum fun i hi => hpartners i hi
    obtain ⟨S, hAB₀, hmul⟩ :=
      exists_padded_twoColoring_mul_le V occ hV_pos_occ (fun i _ => hU_freq i)
    set A₀ : Finset (Fin m) := V.filter fun i => occ i ⊆ S
    set B₀ : Finset (Fin m) := V.filter fun i => Disjoint (occ i) S
    have hmin_ge : m ≤ 8 * 2 ^ k * min A₀.card B₀.card := by
      have hprod : V.card * m ≤ V.card * (8 * 2 ^ k * min A₀.card B₀.card) := by
        calc V.card * m
            ≤ 4 * disjPairs.card := hdp_ge
          _ ≤ 4 * (2 * V.card * 2 ^ k * min A₀.card B₀.card) := Nat.mul_le_mul_left 4 hmul
          _ = V.card * (8 * 2 ^ k * min A₀.card B₀.card) := by ring
      exact Nat.le_of_mul_le_mul_left hprod hV_pos
    have hA₀_ge : m ≤ 8 * 2 ^ k * A₀.card :=
      hmin_ge.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    have hB₀_ge : m ≤ 8 * 2 ^ k * B₀.card :=
      hmin_ge.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
    have hsdiff_bound : ∀ C : Finset (Fin m), m ≤ 8 * 2 ^ k * C.card →
        m / (16 * 2 ^ k) ≤ (C \ W).card := by
      intro C hC
      have hdiff : C.card - W.card ≤ (C \ W).card := le_card_sdiff W C
      have h1 : 16 * 2 ^ k * C.card ≤ 16 * 2 ^ k * (C \ W).card + 16 * 2 ^ k * W.card := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      have h2 : 16 * 2 ^ k * W.card ≤ m := by
        calc 16 * 2 ^ k * W.card ≤ 16 * 2 ^ k * (4 * k ^ 2) := Nat.mul_le_mul_left _ hW
          _ = 64 * k ^ 2 * 2 ^ k := by ring
          _ ≤ m := hm
      have h3 : m ≤ 16 * 2 ^ k * (C \ W).card := by
        have : 16 * 2 ^ k * C.card = 2 * (8 * 2 ^ k * C.card) := by ring
        omega
      exact Nat.div_le_of_le_mul h3
    let A : Finset (Fin m) := A₀ \ W
    let B : Finset (Fin m) := B₀ \ W
    refine ⟨S, A, B, Disjoint.mono sdiff_subset sdiff_subset hAB₀, sdiff_disjoint, sdiff_disjoint,
      ?_, ?_, hsdiff_bound A₀ hA₀_ge, hsdiff_bound B₀ hB₀_ge⟩
    · intro a haS
      refine disjoint_right.mpr fun i hiB hia => ?_
      have hiB₀ := mem_filter.mp (mem_sdiff.mp hiB).1
      exact disjoint_left.mp hiB₀.2 (mem_filter.mpr ⟨mem_univ a, hia⟩) haS
    · intro a haS
      refine disjoint_right.mpr fun i hiA hia => ?_
      have hiA₀ := mem_filter.mp (mem_sdiff.mp hiA).1
      exact haS (hiA₀.2 (mem_filter.mpr ⟨mem_univ a, hia⟩))

namespace NBP

/-- Build a single width-`m / (16 * 2 ^ k)` balanced rectangle from a valid syntactic cut sequence
of an NBP using `exists_balanced_disjoint_sets_of_bounded_freq_two_pow`. -/
private theorem exists_balancedRectangle_of_validCut_two_pow
    {m n k : ℕ} {α : Type*} [DecidableEq α] (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hm : 64 * k ^ 2 * 2 ^ k ≤ m) (edges : List (Edge P))
    (hlen : edges.length < 4 * k ^ 2)
    (hcard : ∀ a : Fin (edges.length + 1),
      (P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)).card ≤
        m / (4 * k))
    (hfreq : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k) :
    ∃ R : BalancedRectangle m α (m / (16 * 2 ^ k)),
      R.toSet ⊆ {x | P.Accepts x} ∧
      ∀ x : Fin m → α,
        (∀ e ∈ edges, e.on x = true) →
        (∀ a : Fin (edges.length + 1),
          ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
            σ.Active x) →
        x ∈ R.toSet := by
  classical
  let segVars : Fin (edges.length + 1) → Finset (Fin m) :=
    fun a => P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)
  let cutVars : Finset (Fin m) :=
    (edges.filterMap fun e => e.label.map Prod.fst).toFinset
  have hcutVars : cutVars.card ≤ 4 * k ^ 2 :=
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (le_of_lt hlen))
  obtain ⟨S, A, B, hAB, hAW, hBW, hS_B, hSc_A, hA, hB⟩ :=
    exists_balanced_disjoint_sets_of_bounded_freq_two_pow hk hm segVars hcard hfreq cutVars hcutVars
  have hwalk_indep : ∀ (a : Fin (edges.length + 1)) (C : Finset (Fin m)),
      Disjoint (segVars a) C →
      ∀ (σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a))
        (x y : Fin m → α), (∀ i ∉ C, x i = y i) → (σ.Active x ↔ σ.Active y) := by
    intro a C hdisj σ x y hxy
    rw [σ.active_iff_all_tests x, σ.active_iff_all_tests y, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun p hp => ?_
    have hp_notC : p.1 ∉ C :=
      disjoint_left.mp hdisj ((mem_reachVars P).mpr ⟨σ, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
    rw [hxy p.1 hp_notC]
  refine ⟨{
    left := A
    right := B
    disjoint := hAB
    card_left := hA
    card_right := hB
    predLeft := fun x => (∀ e ∈ edges, e.on x = true) ∧
      ∀ a ∈ S, ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
        σ.Active x
    predRight := fun x =>
      ∀ a ∉ S, ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
        σ.Active x
    indepLeft := fun x y hxy => by
      refine and_congr (forall₂_congr fun e he => ?_)
        (forall₂_congr fun a ha => exists_congr fun σ => hwalk_indep a B (hS_B a ha) σ x y hxy)
      change e.wire.on x = true ↔ e.wire.on y = true
      cases hl : e.wire.label with
      | none => simp [Wire.on, hl]
      | some p =>
        have hpW : p.1 ∈ cutVars := by
          rw [List.mem_toFinset, List.mem_filterMap]
          exact ⟨e, he, by simp [Edge.label, hl]⟩
        simp [Wire.on, hl, hxy p.1 (disjoint_right.mp hBW hpW)]
    indepRight := fun x y hxy =>
      forall₂_congr fun a ha => exists_congr fun σ => hwalk_indep a A (hSc_A a ha) σ x y hxy
  }, ?_, ?_⟩
  · rintro x ⟨⟨hedges, hS⟩, hSc⟩
    refine (accepts_iff_exists_active_walk P x).mpr
      (exists_active_walk_of_segments P x edges P.sourceNode P.targetNode hedges fun a => ?_)
    exact if ha : a ∈ S then hS a ha else hSc a ha
  · intro x hedges hsegs
    exact ⟨⟨hedges, fun a _ => hsegs a⟩, fun a _ => hsegs a⟩

/-- **Base-optimal `4 ^ k → 2 ^ k` syntactic read-`k` balanced rectangle cover theorem** (original
upgrade of `NBP.exists_balancedRectangle_cover_of_isReadK` after
[Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993] and
[Okol'nishnikova][Okolnishnikova1993]): the accepting set of any syntactic read-`k`-times `NBP`
on `m ≥ 64 * k ^ 2 * 2 ^ k` inputs is covered by at most `(P.wireCount + 1) ^ (4 * k ^ 2)`
balanced `s`-rectangles with `s = m / (16 * 2 ^ k)`. -/
theorem exists_balancedRectangle_cover_of_isReadK_two_pow
    {m n k : ℕ} {α : Type*} [DecidableEq α] (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 2 ^ k ≤ m) :
    ∃ cover : List (BalancedRectangle m α (m / (16 * 2 ^ k))),
      cover.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2) ∧
      (∀ R ∈ cover, R.toSet ⊆ {x | P.Accepts x}) ∧
      (∀ x, P.Accepts x → ∃ R ∈ cover, x ∈ R.toSet) := by
  classical
  let Code := Fin (4 * k ^ 2) → Option (Edge P)
  let enc : List (Edge P) → Code := fun edges i => edges[i.val]?
  let GoodCut (edges : List (Edge P)) : Prop :=
    edges.length < 4 * k ^ 2 ∧
    (∀ a : Fin (edges.length + 1),
      (P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)).card ≤
        m / (4 * k)) ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k)
  let HasCut (c : Code) : Prop := ∃ edges : List (Edge P), GoodCut edges ∧ enc edges = c
  let goodCodes : Finset Code := Finset.univ.filter HasCut
  let rectOf : (c : Code) → HasCut c → BalancedRectangle m α (m / (16 * 2 ^ k)) := fun c hc =>
    (exists_balancedRectangle_of_validCut_two_pow P hk hm hc.choose
      hc.choose_spec.1.1 hc.choose_spec.1.2.1 hc.choose_spec.1.2.2).choose
  let cover : List (BalancedRectangle m α (m / (16 * 2 ^ k))) :=
    goodCodes.attach.toList.map fun c => rectOf c.val (mem_filter.mp c.property).2
  refine ⟨cover, ?_, ?_, ?_⟩
  · calc cover.length = goodCodes.card := by simp [cover]
      _ ≤ Fintype.card Code := card_le_univ goodCodes
      _ = (P.wireCount + 1) ^ (4 * k ^ 2) := by
        simp only [Code, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, card_edge]
  · intro R hR
    rcases List.mem_map.mp hR with ⟨⟨c, hc⟩, _, rfl⟩
    have hvc : HasCut c := (mem_filter.mp hc).2
    exact (exists_balancedRectangle_of_validCut_two_pow P hk hm hvc.choose
      hvc.choose_spec.1.1 hvc.choose_spec.1.2.1 hvc.choose_spec.1.2.2).choose_spec.1
  · intro x hx
    obtain ⟨π, hπ⟩ := (accepts_iff_exists_active_walk P x).mp hx
    obtain ⟨edges, hcard, hcross, hwalk, hact⟩ :=
      exists_greedyCut P (m / (4 * k)) π.length π le_rfl
    obtain ⟨hlen, hfreq⟩ := greedyCut_length_and_freq P hk hread edges hcross hwalk
    let c : Code := enc edges
    have hvc : HasCut c := ⟨edges, ⟨hlen, hcard, hfreq⟩, rfl⟩
    have hchoose_eq : hvc.choose = edges := by
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < 4 * k ^ 2
      · exact congrFun hvc.choose_spec.2 ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by have := hvc.choose_spec.1.1; omega),
          List.getElem?_eq_none (by omega)]
    refine ⟨rectOf c hvc,
      List.mem_map.mpr ⟨⟨c, mem_filter.mpr ⟨mem_univ c, hvc⟩⟩,
        Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
    obtain ⟨hedges, hsegs⟩ := hact x hπ
    refine (exists_balancedRectangle_of_validCut_two_pow P hk hm hvc.choose
      hvc.choose_spec.1.1 hvc.choose_spec.1.2.1 hvc.choose_spec.1.2.2).choose_spec.2 x
      (hchoose_eq ▸ hedges) (fun a => ?_)
    have hcast : ∀ {l₁ l₂ : List (Edge P)} (hl : l₁ = l₂) (idx : Fin (l₁.length + 1)),
        (∃ σ : Walk P (segStart P.sourceNode l₂ ⟨idx.val, hl ▸ idx.isLt⟩)
          (segEnd P.targetNode l₂ ⟨idx.val, hl ▸ idx.isLt⟩), σ.Active x) →
        (∃ σ : Walk P (segStart P.sourceNode l₁ idx) (segEnd P.targetNode l₁ idx), σ.Active x) := by
      rintro l _ rfl idx h; exact h
    exact hcast hchoose_eq a (hsegs ⟨a.val, hchoose_eq ▸ a.isLt⟩)

end NBP

/-! ### Exact base-`2 ^ k` optimality on the complete `k`-uniform hypergraph `K_L^{(k)}` -/

private theorem two_pow_mul_descFactorial_div_two_le (L : ℕ) :
    ∀ k : ℕ, 2 ^ k * (L / 2).descFactorial k ≤ L.descFactorial k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    have hstep : 2 * (L / 2 - k) ≤ L - k := by omega
    calc 2 ^ k * 2 * ((L / 2 - k) * (L / 2).descFactorial k)
        = (2 * (L / 2 - k)) * (2 ^ k * (L / 2).descFactorial k) := by ring
      _ ≤ (L - k) * L.descFactorial k :=
          Nat.mul_le_mul hstep (two_pow_mul_descFactorial_div_two_le L k)

private theorem two_pow_mul_descFactorial_div_two_lt {L k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L) :
    2 ^ k * (L / 2).descFactorial k < L.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
    · -- Base case `k = 2`.
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
      have h0 : 2 * (L / 2) ≤ L := by omega
      have h1 : 2 * (L / 2 - 1) < L - 1 := by omega
      have hLpos : 0 < L := by omega
      calc 2 ^ 2 * ((L / 2 - 1) * (L / 2))
          = (2 * (L / 2 - 1)) * (2 * (L / 2)) := by ring
        _ ≤ (2 * (L / 2 - 1)) * L := Nat.mul_le_mul_left _ h0
        _ < (L - 1) * L := Nat.mul_lt_mul_of_pos_right h1 hLpos
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have hih : 2 ^ k * (L / 2).descFactorial k < L.descFactorial k := ih (by omega) (by omega)
      have hstep : 2 * (L / 2 - k) ≤ L - k := by omega
      have hpos : 0 < L - k := by omega
      calc 2 ^ k * 2 * ((L / 2 - k) * (L / 2).descFactorial k)
          = (2 * (L / 2 - k)) * (2 ^ k * (L / 2).descFactorial k) := by ring
        _ ≤ (L - k) * (2 ^ k * (L / 2).descFactorial k) := Nat.mul_le_mul_right _ hstep
        _ < (L - k) * L.descFactorial k := Nat.mul_lt_mul_of_pos_left hih hpos

private theorem completeHypergraph_card_filter (L k : ℕ) (U : Finset (Fin L)) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    (V.filter fun e => e ⊆ U).card = U.card.choose k ∧
    (V.filter fun e => Disjoint e U).card = (L - U.card).choose k := by
  dsimp only
  have hA : ((Finset.univ : Finset (Fin L)).powersetCard k).filter (fun e => e ⊆ U) =
      U.powersetCard k := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact and_comm
  have hB : ((Finset.univ : Finset (Fin L)).powersetCard k).filter (fun e => Disjoint e U) =
      Uᶜ.powersetCard k := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_right]
    exact and_comm
  rw [hA, hB, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- **Exact base-`2 ^ k` optimality on the complete `k`-uniform hypergraph `K_L^{(k)}`** (original):
for any `L, k : ℕ` and any coloring `U : Finset (Fin L)`, the monochromatic vertex classes
`A_U = {e ∈ K_L^{(k)} | e ⊆ U}` and `B_U = {e ∈ K_L^{(k)} | Disjoint e U}` satisfy
`min #A_U #B_U ≤ (L / 2).choose k` and `2 ^ k * min #A_U #B_U ≤ L.choose k`. -/
theorem completeHypergraph_min_le_two_pow (L k : ℕ) (U : Finset (Fin L)) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    let A := V.filter fun e => e ⊆ U
    let B := V.filter fun e => Disjoint e U
    min A.card B.card ≤ (L / 2).choose k ∧ 2 ^ k * min A.card B.card ≤ L.choose k := by
  dsimp only
  obtain ⟨hA, hB⟩ := completeHypergraph_card_filter L k U
  rw [hA, hB]
  have hmin : min (U.card.choose k) ((L - U.card).choose k) ≤ (L / 2).choose k := by
    have hUle : U.card ≤ L := by simpa [Fintype.card_fin] using card_le_univ U
    by_cases h : U.card ≤ L / 2
    · exact (min_le_left _ _).trans (Nat.choose_le_choose k h)
    · exact (min_le_right _ _).trans (Nat.choose_le_choose k (by omega))
  have hchoose : 2 ^ k * (L / 2).choose k ≤ L.choose k := by
    have hfac := two_pow_mul_descFactorial_div_two_le L k
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hfac
    have hprod : k.factorial * (2 ^ k * (L / 2).choose k) ≤ k.factorial * L.choose k := by
      have : k.factorial * (2 ^ k * (L / 2).choose k) = 2 ^ k * (k.factorial * (L / 2).choose k) :=
        by ring
      omega
    exact Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos k)
  exact ⟨hmin, (Nat.mul_le_mul_left (2 ^ k) hmin).trans hchoose⟩

/-- **Strict base-`2 ^ k` barrier on `K_L^{(k)}`** (original): for every `2 ≤ k ≤ L` and every
coloring `U : Finset (Fin L)`, `2 ^ k * min #A_U #B_U < L.choose k`, ruling out any exponential
base strictly smaller than `2` in `k`-uniform hypergraph two-coloring. -/
theorem completeHypergraph_min_lt_two_pow {L k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L)
    (U : Finset (Fin L)) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    let A := V.filter fun e => e ⊆ U
    let B := V.filter fun e => Disjoint e U
    2 ^ k * min A.card B.card < L.choose k := by
  dsimp only
  have hmin := (completeHypergraph_min_le_two_pow L k U).1
  have hlt : 2 ^ k * (L / 2).choose k < L.choose k := by
    have hfac := two_pow_mul_descFactorial_div_two_lt hk hkL
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hfac
    have hprod : k.factorial * (2 ^ k * (L / 2).choose k) < k.factorial * L.choose k := by
      have : k.factorial * (2 ^ k * (L / 2).choose k) = 2 ^ k * (k.factorial * (L / 2).choose k) :=
        by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hprod
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ k) hmin) hlt

/-- Every coordinate `a : Fin L` lies in exactly `(L - 1).choose (k - 1)` edges of `K_L^{(k)}`,
which is at most `L.choose k / (4 * k)` whenever `1 ≤ k` and `4 * k ^ 2 ≤ L` — certifying that
`K_L^{(k)}` satisfies the segment-size hypothesis of
`exists_balanced_disjoint_sets_of_bounded_freq_two_pow`. -/
theorem completeHypergraph_deg_le {L k : ℕ} (hk : 1 ≤ k) (hL : 4 * k ^ 2 ≤ L) (a : Fin L) :
    let V := (Finset.univ : Finset (Fin L)).powersetCard k
    #{e ∈ V | a ∈ e} ≤ L.choose k / (4 * k) := by
  classical
  dsimp only
  have hdeg : #{e ∈ (Finset.univ : Finset (Fin L)).powersetCard k | a ∈ e} =
      (L - 1).choose (k - 1) := by
    have hbij :
        #{e ∈ (Finset.univ : Finset (Fin L)).powersetCard k | a ∈ e} =
          (((Finset.univ : Finset (Fin L)).erase a).powersetCard (k - 1)).card := by
      refine Finset.card_bij (fun e _ => e.erase a) ?_ ?_ ?_
      · intro e he
        obtain ⟨heV, hae⟩ := mem_filter.mp he
        obtain ⟨_, hcard⟩ := mem_powersetCard.mp heV
        refine mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩,
          ?_⟩
        rw [card_erase_of_mem hae, hcard]
      · intro e₁ he₁ e₂ he₂ hEq
        have ha₁ := (mem_filter.mp he₁).2
        have ha₂ := (mem_filter.mp he₂).2
        rw [← insert_erase ha₁, ← insert_erase ha₂, hEq]
      · intro s hs
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
        have hna : a ∉ s := fun ha => (mem_erase.mp (hsub ha)).1 rfl
        refine ⟨insert a s, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          mem_insert_self a s⟩, erase_insert hna⟩
        rw [card_insert_of_notMem hna, hcard]
        omega
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  rw [hdeg]
  have hL_pos : 0 < L := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) hL
  have hident : L * (L - 1).choose (k - 1) = k * L.choose k := by
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      Nat.add_one_mul_choose_eq, mul_comm]
  have hmul : L * (4 * k * (L - 1).choose (k - 1)) ≤ L * L.choose k := by
    calc L * (4 * k * (L - 1).choose (k - 1))
        = 4 * k * (L * (L - 1).choose (k - 1)) := by ring
      _ = 4 * k ^ 2 * L.choose k := by rw [hident]; ring
      _ ≤ L * L.choose k := Nat.mul_le_mul_right _ hL
  have hle : 4 * k * (L - 1).choose (k - 1) ≤ L.choose k :=
    Nat.le_of_mul_le_mul_left hmul hL_pos
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr (Nat.mul_comm (4 * k) _ ▸ hle)

/-! ### Section 3: Two-tier (`256 ^ k → 4 ^ k → 2 ^ k`) general `RunsInTime` decompositions -/

namespace BranchingProgram

variable {m : ℕ} {α : Type*}

/-- Step-count telescoping bound on `queriesAt`: querying during `len` steps adds at most
`evalTime v - evalTime (iterStep len v)` distinct coordinates. -/
private theorem card_queriesAt_add_evalTime_le (P : BranchingProgram (Fin m) α) (x : Fin m → α) :
    ∀ (len : ℕ) (v : Fin P.size),
      (P.queriesAt v len x).card + P.nodes.evalTime x (P.iterStep x len v) ≤
        P.nodes.evalTime x v
  | 0, _ => by simp [queriesAt]
  | len + 1, v => by
    unfold queriesAt
    cases h : P.stepOf v with
    | sink b =>
      have hfix : ∀ t : ℕ, P.iterStep x t v = v := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [iterStep_succ]; simp [oneStep, h, ih]
      rw [hfix (len + 1), card_empty, zero_add]
    | branch i next =>
      dsimp only
      have hstep : P.iterStep x (len + 1) v = P.iterStep x len (next (x i)) := by
        rw [iterStep_succ]; simp [oneStep, h]
      rw [hstep, Nodes.evalTime_eq_of_stepOf_branch P.nodes x h]
      have hih := card_queriesAt_add_evalTime_le P x len (next (x i))
      have hcard := card_insert_le i (P.queriesAt (next (x i)) len x)
      omega

/-- Total epoch query-set sizes across `L` epochs of length `stepLen` are bounded by
`P.evalTime x`. -/
private theorem sum_card_queriesAt_epochs_le (P : BranchingProgram (Fin m) α) (L stepLen : ℕ)
    (x : Fin m → α) :
    ∑ j : Fin L, (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).card ≤
      P.evalTime x := by
  have hpref : ∀ r : ℕ,
      (∑ j : Fin r, (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).card) +
        P.nodes.evalTime x (P.iterStep x (r * stepLen) P.start) ≤ P.evalTime x := by
    intro r
    induction r with
    | zero => simp [evalTime]
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hstep := card_queriesAt_add_evalTime_le P x stepLen
        (P.iterStep x (r * stepLen) P.start)
      rw [Nat.succ_mul, iterStep_add]
      omega
  exact (Nat.le_add_right _ _).trans (hpref L)

/-- Shared pigeonhole lemma: some fiber of `f : β → γ` over `s : Finset β` has size at least
`#s / Fintype.card γ`. -/
private theorem exists_fiber_card_mul_ge {β γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (s : Finset β) (f : β → γ) :
    ∃ y : γ, s.card ≤ (s.filter fun x => f x = y).card * Fintype.card γ := by
  classical
  have hsum : ∑ y : γ, (s.filter fun x => f x = y).card = s.card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := s) (t := univ) (g := f)
      (f := fun _ => (1 : ℕ)) (fun _ _ => mem_univ _)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image (univ : Finset γ)
    (fun z => (s.filter fun x => f x = z).card) univ_nonempty
  refine ⟨y, ?_⟩
  calc s.card = ∑ z : γ, (s.filter fun x => f x = z).card := hsum.symm
    _ ≤ ∑ _z : γ, (s.filter fun x => f x = y).card :=
        Finset.sum_le_sum fun z _ => hmax z (mem_univ z)
    _ = (s.filter fun x => f x = y).card * Fintype.card γ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Shared epoch-trace binomial-pair extraction: given per-input `2`-colorings and disjoint
untouched feet of size `≥ s'` across `L` epochs (`T ≤ L * stepLen`, `2 * s' ≤ m`), double-counting
over all `C(m, s') * C(m - s', s')` disjoint `(s', s')`-subset pairs produces a canonical
`BalancedRectangle m α s'` without `s → s / 2` halving. -/
private theorem exists_balancedRectangle_of_epochFeet [Finite α] {T L stepLen s' : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T) (hLstep : T ≤ L * stepLen)
    (h2s' : 2 * s' ≤ m) (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true)
    (hfoot : ∀ x : Fin m → α,
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x) B) ∧
        (∀ j : Fin L, j ∉ U →
          Disjoint (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x) A)) :
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *
        (P.size ^ (L + 1) * 2 ^ L) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let traceOf : (Fin m → α) → (Fin (L + 1) → Fin P.size) :=
    fun x j => P.iterStep x (j.val * stepLen) P.start
  choose Uof Aof Bof hABof hAof hBof hUBof hVAof using hfoot
  have : Nonempty ((Fin (L + 1) → Fin P.size) × Finset (Fin L)) :=
    ⟨(fun _ => P.start, ∅)⟩
  obtain ⟨⟨c, U⟩, hW_cU⟩ := exists_fiber_card_mul_ge W (fun x => (traceOf x, Uof x))
  have hcard_cU :
      Fintype.card ((Fin (L + 1) → Fin P.size) × Finset (Fin L)) =
        P.size ^ (L + 1) * 2 ^ L := by
    simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  rw [hcard_cU] at hW_cU
  set W' : Finset (Fin m → α) := W.filter fun x => (traceOf x, Uof x) = (c, U)
  -- Enumerate all disjoint `(s', s')`-subset pairs `(I₀, I₁)` in `Fin m`.
  let pairFinset : Finset (Finset (Fin m) × Finset (Fin m)) :=
    ((univ : Finset (Fin m)).powersetCard s').biUnion fun I₀ =>
      (I₀ᶜ.powersetCard s').map
        ⟨fun I₁ => (I₀, I₁), fun _ _ h => (Prod.mk.inj h).2⟩
  have hpair_props : ∀ p ∈ pairFinset, p.1.card = s' ∧ p.2.card = s' ∧ Disjoint p.1 p.2 := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨I₀, hI₀, hp'⟩
    rcases mem_map.mp hp' with ⟨I₁, hI₁, rfl⟩
    refine ⟨(mem_powersetCard.mp hI₀).2, (mem_powersetCard.mp hI₁).2, ?_⟩
    exact (subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI₁).1)
  have hpair_card : pairFinset.card = m.choose s' * (m - s').choose s' := by
    rw [card_biUnion]
    · calc ∑ I₀ ∈ (univ : Finset (Fin m)).powersetCard s',
            ((I₀ᶜ.powersetCard s').map
              ⟨fun I₁ => (I₀, I₁), fun _ _ h => (Prod.mk.inj h).2⟩).card
          = ∑ _I₀ ∈ (univ : Finset (Fin m)).powersetCard s', (m - s').choose s' :=
            Finset.sum_congr rfl fun I₀ hI₀ => by
              rw [card_map, card_powersetCard, card_compl, Fintype.card_fin,
                (mem_powersetCard.mp hI₀).2]
        _ = m.choose s' * (m - s').choose s' := by
            rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    · intro I₀ _ J₀ _ hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      rcases mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases mem_map.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hpair_ne : pairFinset.Nonempty := by
    obtain ⟨I₀, _, hI₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
      (by rw [card_univ, Fintype.card_fin]; omega : s' ≤ (univ : Finset (Fin m)).card)
    have hIc : s' ≤ I₀ᶜ.card := by
      rw [card_compl, Fintype.card_fin, hI₀]; omega
    obtain ⟨I₁, hI₁c, hI₁⟩ := exists_subset_card_eq hIc
    exact ⟨(I₀, I₁), mem_biUnion.mpr ⟨I₀, mem_powersetCard.mpr ⟨subset_univ _, hI₀⟩,
      mem_map.mpr ⟨I₁, mem_powersetCard.mpr ⟨hI₁c, hI₁⟩, rfl⟩⟩⟩
  have hW'_cov : W' ⊆ pairFinset.biUnion fun p => W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x := by
    intro x hx
    obtain ⟨I₀, hI₀A, hI₀card⟩ := exists_subset_card_eq (hAof x)
    obtain ⟨I₁, hI₁B, hI₁card⟩ := exists_subset_card_eq (hBof x)
    have hdisj01 : Disjoint I₀ I₁ := Disjoint.mono hI₀A hI₁B (hABof x)
    have hp_mem : (I₀, I₁) ∈ pairFinset := mem_biUnion.mpr
      ⟨I₀, mem_powersetCard.mpr ⟨subset_univ _, hI₀card⟩,
        mem_map.mpr ⟨I₁, mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr hdisj01,
          hI₁card⟩, rfl⟩⟩
    exact mem_biUnion.mpr ⟨(I₀, I₁), hp_mem, mem_filter.mpr ⟨hx, hI₀A, hI₁B⟩⟩
  obtain ⟨⟨I₀, I₁⟩, hp_mem, hmax⟩ := Finset.exists_max_image pairFinset
    (fun p => (W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x).card) hpair_ne
  obtain ⟨hI₀, hI₁, hdisj01⟩ := hpair_props (I₀, I₁) hp_mem
  have hW'_le :
      W'.card ≤ (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card *
        (m.choose s' * (m - s').choose s') := by
    calc W'.card
        ≤ (pairFinset.biUnion fun p => W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x).card :=
          card_le_card hW'_cov
      _ ≤ ∑ p ∈ pairFinset, (W'.filter fun x => p.1 ⊆ Aof x ∧ p.2 ⊆ Bof x).card :=
          card_biUnion_le
      _ ≤ ∑ _p ∈ pairFinset, (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card :=
          Finset.sum_le_sum fun p hp => hmax p hp
      _ = (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card *
            (m.choose s' * (m - s').choose s') := by
          rw [Finset.sum_const, smul_eq_mul, hpair_card, mul_comm]
  let R : BalancedRectangle m α s' :=
    P.epochRect L stepLen c U I₀ I₁ hdisj01 hI₀.ge hI₁.ge
  have hsubR : (W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card ≤ R.toSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine card_le_card fun x hx => ?_
    rw [Set.mem_toFinset]
    obtain ⟨hxW', hI₀x, hI₁x⟩ := mem_filter.mp hx
    obtain ⟨hxW, hpair_eq⟩ := mem_filter.mp hxW'
    obtain ⟨htrace, hUeq⟩ := Prod.mk.inj hpair_eq
    have hc0 : c 0 = P.start := by rw [← htrace]; simp [traceOf]
    have hstep_epoch (j : Fin L) : P.iterStep x stepLen (c j.castSucc) = c j.succ := by
      rw [← htrace]
      simp only [traceOf, Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, iterStep_add]
    have hsink : P.stepOf (c (Fin.last L)) = .sink true := by
      rw [← htrace]
      simp only [traceOf, Fin.val_last]
      rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x (L * stepLen) P.start ((hrun x).trans hLstep)]
      exact congrArg Step.sink (hW x hxW)
    refine ⟨⟨hc0, fun j hj => ⟨hstep_epoch j, ?_⟩⟩, ⟨fun j hj => ⟨hstep_epoch j, ?_⟩, hsink⟩⟩
    · rw [← htrace]
      exact (hUBof x j (hUeq.symm ▸ hj)).mono_right hI₁x
    · rw [← htrace]
      exact (hVAof x j (hUeq.symm ▸ hj)).mono_right hI₀x
  refine ⟨R, P.epochRect_subset_eval_true L stepLen c U I₀ I₁ hdisj01 hI₀.ge hI₁.ge, ?_⟩
  calc W.card
      ≤ W'.card * (P.size ^ (L + 1) * 2 ^ L) := hW_cU
    _ ≤ ((W'.filter fun x => I₀ ⊆ Aof x ∧ I₁ ⊆ Bof x).card *
          (m.choose s' * (m - s').choose s')) * (P.size ^ (L + 1) * 2 ^ L) :=
        Nat.mul_le_mul_right _ hW'_le
    _ ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsubR)

/-- Shared double-counting identity for vertex incidences and collision-pair upper bound over
`L` epochs of size `≤ stepLen`. -/
private theorem epochSets_incidence_and_coll {L stepLen : ℕ}
    (Q : Fin L → Finset (Fin m)) (hstep : ∀ j : Fin L, (Q j).card ≤ stepLen)
    (Light : Finset (Fin m)) :
    let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
    (∑ i : Fin m, (E i).card = ∑ j : Fin L, (Q j).card) ∧
    ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.1) (E p.2)).card ≤ L * stepLen ^ 2 := by
  classical
  dsimp only
  let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
  refine ⟨?_, ?_⟩
  · calc ∑ i : Fin m, (E i).card
        = ∑ i : Fin m, ∑ j : Fin L, if i ∈ Q j then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ j : Fin L, ∑ i : Fin m, if i ∈ Q j then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin L, (Q j).card :=
          Finset.sum_congr rfl fun j _ => by
            rw [← Finset.card_filter]; congr 1; ext i; simp
  · have hsub :
        (Light ×ˢ Light).filter (fun p => ¬ Disjoint (E p.1) (E p.2)) ⊆
          univ.biUnion fun j : Fin L => Q j ×ˢ Q j := by
      intro p hp
      obtain ⟨j, hj1, hj2⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨j, mem_univ j,
        mem_product.mpr ⟨(mem_filter.mp hj1).2, (mem_filter.mp hj2).2⟩⟩
    calc ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.1) (E p.2)).card
        ≤ (univ.biUnion fun j : Fin L => Q j ×ˢ Q j).card := card_le_card hsub
      _ ≤ ∑ j : Fin L, (Q j ×ˢ Q j).card := card_biUnion_le
      _ = ∑ j : Fin L, (Q j).card * (Q j).card := by simp [card_product]
      _ ≤ ∑ _j : Fin L, stepLen ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [sq]; exact Nat.mul_le_mul (hstep j) (hstep j)
      _ = L * stepLen ^ 2 := by simp

/-- Shared ceiling-division bounds for partitioning `T` steps into `L > 0` epochs of length
`(T + L - 1) / L`. -/
private theorem ceilDiv_epoch_bounds {T L : ℕ} (hLpos : 0 < L) :
    T ≤ L * ((T + L - 1) / L) ∧ (T + L - 1) / L ≤ T / L + 1 := by
  have hdivS := Nat.div_add_mod (T + L - 1) L
  have hmodS : (T + L - 1) % L < L := Nat.mod_lt _ hLpos
  have hdivT := Nat.div_add_mod T L
  have hmodT : T % L < L := Nat.mod_lt T hLpos
  refine ⟨by omega, ?_⟩
  have hmul : L * ((T + L - 1) / L) < L * (T / L + 2) := by
    have : L * (T / L + 2) = L * (T / L) + 2 * L := by ring
    omega
  have := Nat.lt_of_mul_lt_mul_left hmul
  omega

/-- Shared unqueried-coordinate splitting: when at least `2 * s'` coordinates are never queried
in any epoch `Q j`, taking `U = ∅` yields disjoint untouched feet `A, B` of size `≥ s'`. -/
private theorem exists_coloring_of_unqueried_ge {L s' : ℕ} (Q : Fin L → Finset (Fin m))
    (h2s' : 2 * s' ≤ (univ.filter fun i : Fin m => (univ.filter fun j => i ∈ Q j) = ∅).card) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
      Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
      (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  let Z : Finset (Fin m) := univ.filter fun i => (univ.filter fun j => i ∈ Q j) = ∅
  obtain ⟨A, hAZ, hAcard⟩ := exists_subset_card_eq (le_trans (by omega : s' ≤ 2 * s') h2s')
  have hZdiff : s' ≤ (Z \ A).card := by rw [card_sdiff_of_subset hAZ, hAcard]; omega
  obtain ⟨B, hBZ, hBcard⟩ := exists_subset_card_eq hZdiff
  have hZ_no : ∀ C : Finset (Fin m), C ⊆ Z → ∀ j : Fin L, Disjoint (Q j) C := fun C hCZ j =>
    disjoint_right.mpr fun i hiC hij => by
      have hemp : (univ.filter fun j' => i ∈ Q j') = ∅ := (mem_filter.mp (hCZ hiC)).2
      have hmem : j ∈ univ.filter fun j' => i ∈ Q j' := mem_filter.mpr ⟨mem_univ j, hij⟩
      rw [hemp] at hmem
      exact notMem_empty j hmem
  exact ⟨∅, A, B, disjoint_sdiff_self_right.mono_right hBZ, hAcard.ge, hBcard.ge,
    fun j _ => hZ_no B (hBZ.trans sdiff_subset) j, fun j _ => hZ_no A hAZ j⟩

/-- Shared light/unqueried/heavy partition bound for `E : Fin m → Finset (Fin L)` at
threshold `d`. -/
private theorem card_univ_le_light_add_unqueried_add_heavy {L d : ℕ}
    (E : Fin m → Finset (Fin L)) :
    m ≤ (univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d).card +
      (univ.filter fun i => E i = ∅).card + (univ.filter fun i => d < (E i).card).card := by
  classical
  let Light := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d
  let Z := univ.filter fun i => E i = ∅
  let H := univ.filter fun i => d < (E i).card
  have hcov : (univ : Finset (Fin m)) ⊆ Light ∪ (Z ∪ H) := by
    intro i _
    simp only [Light, Z, H, mem_union, mem_filter, mem_univ, true_and]
    by_cases h0 : E i = ∅
    · exact Or.inr (Or.inl h0)
    · have hpos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
      by_cases hle : (E i).card ≤ d
      · exact Or.inl ⟨hpos, hle⟩
      · exact Or.inr (Or.inr (by omega))
  calc m = (univ : Finset (Fin m)).card := by simp
    _ ≤ (Light ∪ (Z ∪ H)).card := card_le_card hcov
    _ ≤ Light.card + (Z ∪ H).card := card_union_le _ _
    _ ≤ Light.card + (Z.card + H.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ = Light.card + Z.card + H.card := by omega

/-- Shared `Q`/`E`/`Z` epoch coloring helper: given `Q : Fin L → Finset (Fin m)` with
`∑ j, #(Q j) ≤ k * m`, `∀ j, #(Q j) ≤ stepLen`, `0 < c`, and `2 * c * s' ≤ m`, derives a
two-coloring `U : Finset (Fin L)` with disjoint untouched feet `A, B` of size `≥ s'` from a
light-vertex moment implication. -/
private theorem exists_coloring_of_epochLight {L stepLen k s' c d : ℕ}
    (Q : Fin L → Finset (Fin m)) (hsumQ : ∑ j : Fin L, (Q j).card ≤ k * m)
    (hstepQ : ∀ j : Fin L, (Q j).card ≤ stepLen) (hc_pos : 0 < c) (hcs' : 2 * c * s' ≤ m)
    (hlight : ∀ (E : Fin m → Finset (Fin L)),
      let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
      let H : Finset (Fin m) := univ.filter fun i => d < (E i).card
      let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d
      c * Z.card < m →
      (d + 1) * H.card ≤ k * m →
      ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card ≤ L * stepLen ^ 2 →
      ∀ (U : Finset (Fin L)),
        let AU := Light.filter fun i => E i ⊆ U
        let BU := Light.filter fun i => Disjoint (E i) U
        ((Light ×ˢ Light).filter fun p => Disjoint (E p.fst) (E p.snd)).card ≤
          2 * Light.card * 2 ^ d * min AU.card BU.card →
        s' ≤ min AU.card BU.card) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
      Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
      (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
  let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  by_cases hZ : m ≤ c * Z.card
  · have h2s'_Z : 2 * s' ≤ Z.card := by
      have h1 : c * (2 * s') ≤ c * Z.card := by
        calc c * (2 * s') = 2 * c * s' := by ring
          _ ≤ m := hcs'
          _ ≤ c * Z.card := hZ
      exact Nat.le_of_mul_le_mul_left h1 hc_pos
    exact exists_coloring_of_unqueried_ge Q h2s'_Z
  · let H : Finset (Fin m) := univ.filter fun i => d < (E i).card
    let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ d
    obtain ⟨hsumE, hColl_le⟩ := epochSets_incidence_and_coll Q hstepQ Light
    have hHcard : (d + 1) * H.card ≤ k * m := by
      calc (d + 1) * H.card = ∑ _i ∈ H, (d + 1) := by simp [mul_comm]
        _ ≤ ∑ i ∈ H, (E i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).right
        _ ≤ ∑ i : Fin m, (E i).card := Finset.sum_le_sum_of_subset (subset_univ H)
        _ = ∑ j : Fin L, (Q j).card := hsumE
        _ ≤ k * m := hsumQ
    obtain ⟨U, hAB, hmul⟩ := exists_padded_twoColoring_mul_le Light E
      (fun i hi => (mem_filter.mp hi).right.left) (fun i hi => (mem_filter.mp hi).right.right)
    have hs'_min := hlight E (Nat.lt_of_not_ge hZ) hHcard hColl_le U hmul
    exact ⟨U, Light.filter fun i => E i ⊆ U, Light.filter fun i => Disjoint (E i) U,
      hAB, hs'_min.trans (min_le_left _ _), hs'_min.trans (min_le_right _ _),
      fun j hj => disjoint_right.mpr fun i hiB hij =>
        disjoint_left.mp (mem_filter.mp hiB).right (mem_filter.mpr ⟨mem_univ j, hij⟩) hj,
      fun j hj => disjoint_right.mpr fun i hiA hij =>
        hj ((mem_filter.mp hiA).right (mem_filter.mpr ⟨mem_univ j, hij⟩))⟩

/-- Quadratic-epoch (`4 ^ k`) epoch-schedule coloring: for `1 ≤ k`, `64 * k ≤ m`, and
`T ≤ k * m`, setting `L = 32 * k ^ 2`, `stepLen = (T + L - 1) / L`, and `s' = m / (10 * 4 ^ k)`,
every `L`-epoch family `Q` of total size `≤ T` and per-epoch size `≤ stepLen` admits a
two-coloring `U` with disjoint untouched coordinate feet `A, B` of size `≥ s'`. -/
theorem exists_epoch_coloring_four_pow {T k : ℕ} (hk : 1 ≤ k) (hm : 64 * k ≤ m)
    (hT : T ≤ k * m) :
    let L := 32 * k ^ 2
    let stepLen := (T + L - 1) / L
    let s' := m / (10 * 4 ^ k)
    T ≤ L * stepLen ∧
    ∀ Q : Fin L → Finset (Fin m),
      (∑ j : Fin L, (Q j).card ≤ T) → (∀ j : Fin L, (Q j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  dsimp only
  set L : ℕ := 32 * k ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  set s' : ℕ := m / (10 * 4 ^ k)
  have h4k_ge : 4 ≤ 4 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
    simpa using this
  obtain ⟨hLstep, hstep1⟩ := ceilDiv_epoch_bounds (T := T) (L := L)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  change T ≤ L * stepLen at hLstep
  change stepLen ≤ T / L + 1 at hstep1
  have hstep_le : 64 * k * stepLen ≤ 3 * m := by
    have h32 : 32 * k * (T / L) ≤ m := by
      have h1 : k * (32 * k * (T / L)) ≤ k * m := by
        calc k * (32 * k * (T / L)) = L * (T / L) := by simp only [L]; ring
          _ ≤ T := Nat.mul_div_le T L
          _ ≤ k * m := hT
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    calc 64 * k * stepLen ≤ 64 * k * (T / L + 1) := Nat.mul_le_mul_left _ hstep1
      _ = 2 * (32 * k * (T / L)) + 64 * k := by ring
      _ ≤ 2 * m + m := Nat.add_le_add (Nat.mul_le_mul_left 2 h32) hm
      _ = 3 * m := by ring
  have hpair : 128 * (L * stepLen ^ 2) ≤ 9 * m ^ 2 := by
    have hsq : (64 * k * stepLen) ^ 2 ≤ (3 * m) ^ 2 := Nat.pow_le_pow_left hstep_le 2
    have heq : (64 * k * stepLen) ^ 2 = 128 * (L * stepLen ^ 2) := by simp only [L]; ring
    have heq2 : (3 * m) ^ 2 = 9 * m ^ 2 := by ring
    omega
  have hcs' : 2 * 16 * s' ≤ m := by
    have hmul : (10 * 4 ^ k) * s' ≤ m := Nat.mul_div_le m (10 * 4 ^ k)
    have h32 : 32 ≤ 10 * 4 ^ k := by omega
    exact (Nat.mul_le_mul_right s' h32).trans hmul
  refine ⟨hLstep, fun Q hsumQ hstepQ => ?_⟩
  refine exists_coloring_of_epochLight (c := 16) (d := 2 * k) Q (hsumQ.trans hT) hstepQ
    (by omega) hcs' fun E hZ hHmarkov hColl_le U hmul => ?_
  set Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  set H : Finset (Fin m) := univ.filter fun i => 2 * k < (E i).card
  set Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ 2 * k
  have hHcard : 2 * H.card ≤ m := by
    have : k * (2 * H.card) ≤ k * m :=
      (by ring : k * (2 * H.card) = (2 * k) * H.card) ▸
        (Nat.mul_le_mul_right H.card (by omega : 2 * k ≤ 2 * k + 1)).trans hHmarkov
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hLight_card : 7 * m ≤ 16 * Light.card := by
    have hcard_le : m ≤ Light.card + Z.card + H.card :=
      card_univ_le_light_add_unqueried_add_heavy (d := 2 * k) E
    omega
  have hLight_pos : 0 < Light.card := by omega
  set DisjPairs : Finset (Fin m × Fin m) :=
    (Light ×ˢ Light).filter fun p => Disjoint (E p.fst) (E p.snd)
  have hDisj_ge : Light.card * Light.card ≤ 2 * DisjPairs.card := by
    have hpart :
        DisjPairs.card + ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card =
          Light.card * Light.card := by
      rw [← card_product]
      exact Finset.card_filter_add_card_filter_not _
    have hL2 : 49 * m ^ 2 ≤ 256 * (Light.card * Light.card) := by
      have hsq := Nat.pow_le_pow_left hLight_card 2
      have h1 : (7 * m) ^ 2 = 49 * m ^ 2 := by ring
      have h2 : (16 * Light.card) ^ 2 = 256 * (Light.card * Light.card) := by ring
      omega
    have hC : 128 * ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card ≤
        9 * m ^ 2 := (Nat.mul_le_mul_left 128 hColl_le).trans hpair
    omega
  set AU : Finset (Fin m) := Light.filter fun i => E i ⊆ U
  set BU : Finset (Fin m) := Light.filter fun i => Disjoint (E i) U
  have h2pow : 2 ^ (2 * k) = 4 ^ k := pow_mul 2 2 k
  rw [h2pow] at hmul
  have hmin_ge : Light.card ≤ 4 * 4 ^ k * min AU.card BU.card := by
    have hprod : Light.card * Light.card ≤ Light.card * (4 * 4 ^ k * min AU.card BU.card) := by
      calc Light.card * Light.card
          ≤ 2 * DisjPairs.card := hDisj_ge
        _ ≤ 2 * (2 * Light.card * 4 ^ k * min AU.card BU.card) := Nat.mul_le_mul_left 2 hmul
        _ = Light.card * (4 * 4 ^ k * min AU.card BU.card) := by ring
    exact Nat.le_of_mul_le_mul_left hprod hLight_pos
  have h7 : 7 * m ≤ 7 * (10 * 4 ^ k * min AU.card BU.card) := by
    calc 7 * m ≤ 16 * Light.card := hLight_card
      _ ≤ 16 * (4 * 4 ^ k * min AU.card BU.card) := Nat.mul_le_mul_left 16 hmin_ge
      _ = 64 * (4 ^ k * min AU.card BU.card) := by ring
      _ ≤ 70 * (4 ^ k * min AU.card BU.card) := Nat.mul_le_mul_right _ (by omega)
      _ = 7 * (10 * 4 ^ k * min AU.card BU.card) := by ring
  exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left h7 (by omega))

/-- Quartic-epoch (`2 ^ k`) epoch-schedule coloring: for `1 ≤ k`, `8 * k * (k + 3) ^ 2 ≤ m`, and
`T ≤ k * m`, setting `L = 8 * k ^ 2 * (k + 3) ^ 2`, `stepLen = (T + L - 1) / L`, and
`s' = m / (5 * (k + 3) * 2 ^ k)`, every `L`-epoch family `Q` of total size `≤ T` and per-epoch
size `≤ stepLen` admits a two-coloring `U` with disjoint untouched coordinate feet `A, B` of size
`≥ s'`. -/
theorem exists_epoch_coloring_two_pow {T k : ℕ} (hk : 1 ≤ k)
    (hm : 8 * k * (k + 3) ^ 2 ≤ m) (hT : T ≤ k * m) :
    let L := 8 * k ^ 2 * (k + 3) ^ 2
    let stepLen := (T + L - 1) / L
    let s' := m / (5 * (k + 3) * 2 ^ k)
    T ≤ L * stepLen ∧
    ∀ Q : Fin L → Finset (Fin m),
      (∑ j : Fin L, (Q j).card ≤ T) → (∀ j : Fin L, (Q j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  dsimp only
  set L : ℕ := 8 * k ^ 2 * (k + 3) ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  set s' : ℕ := m / (5 * (k + 3) * 2 ^ k)
  have h2k_ge : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  obtain ⟨hLstep, hstep1⟩ := ceilDiv_epoch_bounds (T := T) (L := L)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)))
  change T ≤ L * stepLen at hLstep
  change stepLen ≤ T / L + 1 at hstep1
  have hstep_le : 4 * k * (k + 3) ^ 2 * stepLen ≤ m := by
    have h8 : 8 * k * (k + 3) ^ 2 * (T / L) ≤ m :=
      Nat.le_of_mul_le_mul_left
        ((by simp only [L]; ring : k * (8 * k * (k + 3) ^ 2 * (T / L)) = L * (T / L)) ▸
          (Nat.mul_div_le T L).trans hT) (by omega)
    have hsum : 8 * k * (k + 3) ^ 2 * stepLen ≤ 2 * m :=
      (Nat.mul_le_mul_left (8 * k * (k + 3) ^ 2) hstep1).trans
        ((by ring : 8 * k * (k + 3) ^ 2 * (T / L + 1) =
          8 * k * (k + 3) ^ 2 * (T / L) + 8 * k * (k + 3) ^ 2) ▸
          (Nat.add_le_add h8 hm).trans_eq (by ring))
    have htwice : 2 * (4 * k * (k + 3) ^ 2 * stepLen) = 8 * k * (k + 3) ^ 2 * stepLen := by ring
    omega
  have hpair : 2 * (k + 3) ^ 2 * (L * stepLen ^ 2) ≤ m ^ 2 :=
    (by simp only [L]; ring : 2 * (k + 3) ^ 2 * (L * stepLen ^ 2) =
      (4 * k * (k + 3) ^ 2 * stepLen) ^ 2) ▸ Nat.pow_le_pow_left hstep_le 2
  have hcs' : 2 * (k + 3) * s' ≤ m :=
    (Nat.mul_le_mul_right s'
      ((Nat.mul_le_mul_right (k + 3) (by decide : 2 ≤ 5)).trans
        (Nat.le_mul_of_pos_right _ (by omega)))).trans (Nat.mul_div_le m _)
  refine ⟨hLstep, fun Q hsumQ hstepQ => ?_⟩
  refine exists_coloring_of_epochLight (c := k + 3) (d := k + 2) Q (hsumQ.trans hT) hstepQ
    (by omega) hcs' fun E hZ hHcard hColl_le U hmul => ?_
  set Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  set H : Finset (Fin m) := univ.filter fun i => k + 2 < (E i).card
  set Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ k + 2
  have hLight_card : 2 * m ≤ (k + 3) * Light.card := by
    have hmul_cov := Nat.mul_le_mul_left (k + 3)
      (card_univ_le_light_add_unqueried_add_heavy (d := k + 2) E)
    rw [show (k + 3) * (Light.card + Z.card + H.card) =
        (k + 3) * Light.card + (k + 3) * Z.card + (k + 2 + 1) * H.card by ring] at hmul_cov
    have hsplit : (k + 3) * m = 2 * m + m + k * m := by ring
    omega
  have hm_pos : 0 < m := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.pow_pos (by omega))) hm
  have hLight_pos : 0 < Light.card := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hLight_card
    omega
  set DisjPairs : Finset (Fin m × Fin m) :=
    (Light ×ˢ Light).filter fun p => Disjoint (E p.fst) (E p.snd)
  have hDisj_ge : 7 * (Light.card * Light.card) ≤ 8 * DisjPairs.card := by
    have hpart :
        DisjPairs.card + ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card =
          Light.card * Light.card := by
      rw [← card_product]
      exact Finset.card_filter_add_card_filter_not _
    have hL2 : 4 * m ^ 2 ≤ (k + 3) ^ 2 * (Light.card * Light.card) := by
      have hsq := Nat.pow_le_pow_left hLight_card 2
      have h1 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      have h2 : ((k + 3) * Light.card) ^ 2 = (k + 3) ^ 2 * (Light.card * Light.card) := by ring
      omega
    have hC_scaled :
        (k + 3) ^ 2 *
          (8 * ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card) ≤
          (k + 3) ^ 2 * (Light.card * Light.card) := by
      calc (k + 3) ^ 2 *
            (8 * ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card)
          = 4 * (2 * (k + 3) ^ 2 *
              ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card) := by ring
        _ ≤ 4 * (2 * (k + 3) ^ 2 * (L * stepLen ^ 2)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hColl_le)
        _ ≤ 4 * m ^ 2 := Nat.mul_le_mul_left 4 hpair
        _ ≤ (k + 3) ^ 2 * (Light.card * Light.card) := hL2
    have hC : 8 * ((Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.fst) (E p.snd)).card ≤
        Light.card * Light.card :=
      Nat.le_of_mul_le_mul_left hC_scaled (Nat.pow_pos (by omega))
    omega
  set AU : Finset (Fin m) := Light.filter fun i => E i ⊆ U
  set BU : Finset (Fin m) := Light.filter fun i => Disjoint (E i) U
  have h2pow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  rw [h2pow] at hmul
  have hmin_ge : 7 * Light.card ≤ 64 * 2 ^ k * min AU.card BU.card := by
    have hprod :
        Light.card * (7 * Light.card) ≤ Light.card * (64 * 2 ^ k * min AU.card BU.card) := by
      calc Light.card * (7 * Light.card)
          = 7 * (Light.card * Light.card) := by ring
        _ ≤ 8 * DisjPairs.card := hDisj_ge
        _ ≤ 8 * (2 * Light.card * (4 * 2 ^ k) * min AU.card BU.card) :=
            Nat.mul_le_mul_left 8 hmul
        _ = Light.card * (64 * 2 ^ k * min AU.card BU.card) := by ring
    exact Nat.le_of_mul_le_mul_left hprod hLight_pos
  have h14 : 14 * m ≤ 14 * (5 * (k + 3) * 2 ^ k * min AU.card BU.card) := by
    calc 14 * m = 7 * (2 * m) := by ring
      _ ≤ 7 * ((k + 3) * Light.card) := Nat.mul_le_mul_left 7 hLight_card
      _ = (k + 3) * (7 * Light.card) := by ring
      _ ≤ (k + 3) * (64 * 2 ^ k * min AU.card BU.card) := Nat.mul_le_mul_left _ hmin_ge
      _ = 64 * ((k + 3) * 2 ^ k * min AU.card BU.card) := by ring
      _ ≤ 70 * ((k + 3) * 2 ^ k * min AU.card BU.card) := Nat.mul_le_mul_right _ (by omega)
      _ = 14 * (5 * (k + 3) * 2 ^ k * min AU.card BU.card) := by ring
  exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left h14 (by omega))

/-- **Quadratic-epoch (`256 ^ k → 4 ^ k`) general `RunsInTime` balanced-rectangle decomposition**
(original upgrade of `BranchingProgram.exists_balancedRectangle_of_runsInTime` after
[Beame, Saks, Sun and Vee][BeameSaksSunVee2003]): for any general non-oblivious deterministic
branching program `P : BranchingProgram (Fin m) α` running in time `T ≤ k * m` (`1 ≤ k`,
`64 * k ≤ m`) and any set `W` of accepting inputs, setting `L = 32 * k ^ 2` and
`s' = m / (10 * 4 ^ k)` produces `R : BalancedRectangle m α s'` inside `{x | P.eval x = true}` with
`W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *`
`(P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem exists_balancedRectangle_of_runsInTime_four_pow [Finite α] {T k : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T)
    (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 64 * k ≤ m)
    (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true) :
    let s' := m / (10 * 4 ^ k)
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *
        (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  obtain ⟨hLstep, hcolor⟩ := exists_epoch_coloring_four_pow (m := m) hk hm hT
  have h4k_ge : 4 ≤ 4 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
    simpa using this
  have h2s' : 2 * (m / (10 * 4 ^ k)) ≤ m := by
    have : m / (10 * 4 ^ k) ≤ m / 40 := Nat.div_le_div_left (by omega) (by omega)
    omega
  refine P.exists_balancedRectangle_of_epochFeet hrun hLstep h2s' W hW fun x => ?_
  exact hcolor (fun j => P.queriesAt (P.iterStep x (j.val * ((T + 32 * k ^ 2 - 1) / (32 * k ^ 2)))
    P.start) ((T + 32 * k ^ 2 - 1) / (32 * k ^ 2)) x)
    ((P.sum_card_queriesAt_epochs_le _ _ x).trans (hrun x))
    (fun j => P.card_queriesAt_le _ _ x)

/-- **Quartic-epoch base-optimal (`256 ^ k → 2 ^ k`) general `RunsInTime` balanced-rectangle
decomposition** (original): for any general non-oblivious deterministic branching program
`P : BranchingProgram (Fin m) α` running in time `T ≤ k * m` (`1 ≤ k`,
`8 * k * (k + 3) ^ 2 ≤ m`) and any set `W` of accepting inputs, setting
`L = 8 * k ^ 2 * (k + 3) ^ 2` and `s' = m / (5 * (k + 3) * 2 ^ k)` produces
`R : BalancedRectangle m α s'` inside `{x | P.eval x = true}` with
`W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L)`. -/
theorem exists_balancedRectangle_of_runsInTime_two_pow [Finite α] {T k : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T)
    (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 8 * k * (k + 3) ^ 2 ≤ m)
    (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true) :
    let L := 8 * k ^ 2 * (k + 3) ^ 2
    let s' := m / (5 * (k + 3) * 2 ^ k)
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      W.card ≤ R.toSet.ncard * (m.choose s' * (m - s').choose s') *
        (P.size ^ (L + 1) * 2 ^ L) := by
  classical
  dsimp only
  obtain ⟨hLstep, hcolor⟩ := exists_epoch_coloring_two_pow (m := m) hk hm hT
  have h2k_ge : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    simpa using this
  have h2s' : 2 * (m / (5 * (k + 3) * 2 ^ k)) ≤ m := by
    have hden : 40 ≤ 5 * (k + 3) * 2 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega : 4 ≤ k + 3)) h2k_ge
    have : m / (5 * (k + 3) * 2 ^ k) ≤ m / 40 := Nat.div_le_div_left hden (by omega)
    omega
  refine P.exists_balancedRectangle_of_epochFeet hrun hLstep h2s' W hW fun x => ?_
  exact hcolor (fun j => P.queriesAt (P.iterStep x
    (j.val * ((T + 8 * k ^ 2 * (k + 3) ^ 2 - 1) / (8 * k ^ 2 * (k + 3) ^ 2))) P.start)
    ((T + 8 * k ^ 2 * (k + 3) ^ 2 - 1) / (8 * k ^ 2 * (k + 3) ^ 2)) x)
    ((P.sum_card_queriesAt_epochs_le _ _ x).trans (hrun x))
    (fun j => P.card_queriesAt_le _ _ x)

end BranchingProgram

/-! ### Section 4: Sharpened Cauchy quadratic-form time–space lower bounds -/

/-- Shared reduction from a binomial-pair balanced-rectangle bound on
`W = {x | quadFormZMod (cauchyMatrix p m) x = true}` to
`p ^ (s' - 1) ≤ 8 * C(m, s') * C(m - s', s') * (P.size ^ (L + 1) * 2 ^ L)`. -/
private theorem cauchyQuadForm_lower_bound_of_balancedRectangle {p m s' L : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hmp : 2 * m ≤ p) (hm8 : 8 ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p))
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x)
    (hrect : ∃ R : BalancedRectangle m (ZMod p) s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      (univ.filter fun x : Fin m → ZMod p => quadFormZMod (cauchyMatrix p m) x = true).card ≤
        R.toSet.ncard * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L)) :
    p ^ (s' - 1) ≤
      8 * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L) := by
  classical
  by_cases hs'0 : s' = 0
  · simp only [hs'0, Nat.zero_sub, pow_zero, Nat.choose_zero_right, mul_one]
    have hpos : 0 < P.size := Nat.pos_of_ne_zero fun h0 => by
      have := P.start.isLt; omega
    have h1 : 1 ≤ P.size ^ (L + 1) * 2 ^ L :=
      Nat.mul_pos (Nat.one_le_pow _ _ hpos) (Nat.one_le_pow _ _ (by omega))
    omega
  · have hs'_pos : 1 ≤ s' := Nat.pos_of_ne_zero hs'0
    let A4 : Finset (Fin m) :=
      (univ : Finset (Fin 4)).map
        ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let B4 : Finset (Fin m) :=
      (univ : Finset (Fin 4)).map
        ⟨fun i => ⟨i.val + 4, by omega⟩, fun _ _ h => Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
    have hA4 : A4.card = 4 := by simp [A4]
    have hB4 : B4.card = 4 := by simp [B4]
    have hAB4 : Disjoint A4 B4 := disjoint_left.mpr fun x hxA hxB => by
      rcases mem_map.mp hxA with ⟨a, _, rfl⟩
      rcases mem_map.mp hxB with ⟨b, _, hEq⟩
      have hv : b.val + 4 = a.val := congrArg Fin.val hEq
      omega
    have hrank4 : 4 ≤ (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
        (↑A4 : Set (Fin m)) (↑B4 : Set (Fin m)) := by
      rw [cauchyMatrix_blockRank_eq hp_odd hmp A4 B4 hA4 hB4]
    have hW_ge : p ^ (m - 1) ≤
        2 * (univ.filter fun x : Fin m → ZMod p => quadFormZMod (cauchyMatrix p m) x = true).card :=
      card_quadFormZMod_true_ge (by omega) (cauchyMatrix p m) A4 B4 hAB4 hrank4
    obtain ⟨R, hRsub, hRcard⟩ := hrect
    have hRsub_q : R.toSet ⊆ {x | quadFormZMod (cauchyMatrix p m) x = true} := fun x hx => by
      change quadFormZMod (cauchyMatrix p m) x = true
      rw [← hP x]
      exact hRsub hx
    obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
    obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
    have hR_rank : s' ≤ (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
        (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m)) := by
      have hmono := Matrix.blockRank_mono (cauchyMatrix p m + (cauchyMatrix p m)ᵀ)
        (Finset.coe_subset.mpr hA'sub) (Finset.coe_subset.mpr hB'sub)
      rwa [cauchyMatrix_blockRank_eq hp_odd hmp A' B' hA'card hB'card] at hmono
    have hR_le : R.toSet.ncard * p ^ s' ≤ 4 * p ^ m :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hR_rank)).trans
        (R.card_mul_pow_blockRank_le_of_subset_quadFormZMod (cauchyMatrix p m) hRsub_q)
    have hpm : p ^ (m - 1) * p ^ s' = p ^ m * p ^ (s' - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hineq :
        p ^ m * p ^ (s' - 1) ≤
          p ^ m * (8 * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L)) := by
      calc p ^ m * p ^ (s' - 1)
          = p ^ (m - 1) * p ^ s' := hpm.symm
        _ ≤ (2 * (univ.filter fun x : Fin m → ZMod p =>
              quadFormZMod (cauchyMatrix p m) x = true).card) * p ^ s' :=
            Nat.mul_le_mul_right _ hW_ge
        _ ≤ 2 * (R.toSet.ncard * (m.choose s' * (m - s').choose s') *
              (P.size ^ (L + 1) * 2 ^ L)) * p ^ s' :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hRcard)
        _ = 2 * (R.toSet.ncard * p ^ s') * (m.choose s' * (m - s').choose s') *
              (P.size ^ (L + 1) * 2 ^ L) := by ring
        _ ≤ 2 * (4 * p ^ m) * (m.choose s' * (m - s').choose s') *
              (P.size ^ (L + 1) * 2 ^ L) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR_le))
        _ = p ^ m * (8 * (m.choose s' * (m - s').choose s') * (P.size ^ (L + 1) * 2 ^ L)) := by
            ring
    exact Nat.le_of_mul_le_mul_left hineq (pow_pos (Fact.out : p.Prime).pos m)

/-- **Quadratic-epoch (`256 ^ k → 4 ^ k`) Cauchy quadratic-form time–space lower bound** (original
upgrade of `cauchyQuadForm_timeSpace_lower_bound`): for any odd prime `p` with `2 * m ≤ p`,
`1 ≤ k`, `64 * k ≤ m`, and `s' = m / (10 * 4 ^ k)`, every unrestricted deterministic `p`-way
branching program computing `quadFormZMod (cauchyMatrix p m)` in time `T ≤ k * m` satisfies
`p ^ (s' - 1) ≤`
`8 * (m.choose s' * (m - s').choose s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem cauchyQuadForm_timeSpace_lower_bound_four_pow {p m T k : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hmp : 2 * m ≤ p) (hk : 1 ≤ k) (hm : 64 * k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    let s' := m / (10 * 4 ^ k)
    p ^ (s' - 1) ≤
      8 * (m.choose s' * (m - s').choose s') *
        (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  let W : Finset (Fin m → ZMod p) := univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true
  have hW_acc : ∀ x ∈ W, P.eval x = true := fun x hx => by
    rw [hP x]; exact (mem_filter.mp hx).2
  exact cauchyQuadForm_lower_bound_of_balancedRectangle hp_odd hmp (by omega) P hP
    (P.exists_balancedRectangle_of_runsInTime_four_pow hrun hT hk hm W hW_acc)

/-- **Per-`k` base-optimal (`256 ^ k → 2 ^ k`) space lower bound for explicit Cauchy quadratic
forms** (original): under the `k`-independent alphabet bound `4 * m ^ 4 ≤ p`, `1 ≤ k`,
`8 * k * (k + 3) ^ 2 ≤ m`, and `10 * (k + 3) * 2 ^ k ≤ m`, every unrestricted `p`-way branching
program computing `quadFormZMod (cauchyMatrix p m)` in time `T ≤ k * m` and size `P.size ≤ 2 ^ S`
satisfies
`m / (5 * (k + 3) * 2 ^ k) ≤ (8 * k ^ 2 * (k + 3) ^ 2 + 1) * S + 8 * k ^ 2 * (k + 3) ^ 2 + 3`. -/
theorem cauchyQuadForm_timeSpace_space_lower_bound_two_pow {p m T k S : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hmp : 4 * m ^ 4 ≤ p) (hk : 1 ≤ k)
    (hm_k : 8 * k * (k + 3) ^ 2 ≤ m) (hm_s : 10 * (k + 3) * 2 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    let L := 8 * k ^ 2 * (k + 3) ^ 2
    m / (5 * (k + 3) * 2 ^ k) ≤ (L + 1) * S + L + 3 := by
  classical
  dsimp only
  set L : ℕ := 8 * k ^ 2 * (k + 3) ^ 2
  set s' : ℕ := m / (5 * (k + 3) * 2 ^ k)
  have h2k_ge : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    simpa using this
  have hs'_ge2 : 2 ≤ s' :=
    (Nat.le_div_iff_mul_le
      (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide)))).mpr
      ((by ring : 2 * (5 * (k + 3) * 2 ^ k) = 10 * (k + 3) * 2 ^ k) ▸ hm_s)
  have h2s' : 2 * s' ≤ m := by
    have hden : 40 ≤ 5 * (k + 3) * 2 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega : 4 ≤ k + 3)) h2k_ge
    have : s' ≤ m / 40 := Nat.div_le_div_left hden (by omega)
    omega
  have hm8 : 8 ≤ m := by
    have h1 : 8 ≤ 8 * k * (k + 3) ^ 2 := by
      have : 1 ≤ k * (k + 3) ^ 2 := Nat.mul_pos hk (Nat.pow_pos (by omega))
      calc 8 = 8 * 1 := by ring
        _ ≤ 8 * (k * (k + 3) ^ 2) := Nat.mul_le_mul_left 8 this
        _ = 8 * k * (k + 3) ^ 2 := by ring
    exact h1.trans hm_k
  have hmp2 : 2 * m ≤ p := by
    have hm4 : m ≤ m ^ 4 := le_self_pow₀ (by omega) (by omega : 4 ≠ 0)
    omega
  let W : Finset (Fin m → ZMod p) := univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true
  have hW_acc : ∀ x ∈ W, P.eval x = true := fun x hx => by
    rw [hP x]; exact (mem_filter.mp hx).2
  have hmain := cauchyQuadForm_lower_bound_of_balancedRectangle hp_odd hmp2 hm8 P hP
    (P.exists_balancedRectangle_of_runsInTime_two_pow hrun hT hk hm_k W hW_acc)
  set B : ℕ := m.choose s' * (m - s').choose s'
  have hB_pos : 0 < B :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hB_le : B ≤ m ^ (2 * s') := by
    have h1 : m.choose s' ≤ m ^ s' :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos s')).trans
        (Nat.descFactorial_eq_factorial_mul_choose m s' ▸ Nat.descFactorial_le_pow m s')
    have h2 : (m - s').choose s' ≤ m ^ s' :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos s')).trans
        ((Nat.descFactorial_eq_factorial_mul_choose (m - s') s' ▸
          Nat.descFactorial_le_pow (m - s') s').trans (Nat.pow_le_pow_left (Nat.sub_le m s') s'))
    calc B = m.choose s' * (m - s').choose s' := rfl
      _ ≤ m ^ s' * m ^ s' := Nat.mul_le_mul h1 h2
      _ = m ^ (2 * s') := by rw [← pow_add, two_mul]
  have h2B_le_p : 2 ^ s' * B ≤ p ^ (s' - 1) := by
    have h2exp : s' ≤ 2 * (s' - 1) := by omega
    have h4exp : 2 * s' ≤ 4 * (s' - 1) := by omega
    calc 2 ^ s' * B
        ≤ 2 ^ s' * m ^ (2 * s') := Nat.mul_le_mul_left _ hB_le
      _ ≤ 2 ^ (2 * (s' - 1)) * m ^ (4 * (s' - 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h2exp)
            (Nat.pow_le_pow_right (by omega) h4exp)
      _ = (2 ^ 2) ^ (s' - 1) * (m ^ 4) ^ (s' - 1) := by rw [← pow_mul, ← pow_mul]
      _ = (4 * m ^ 4) ^ (s' - 1) := (mul_pow 4 (m ^ 4) (s' - 1)).symm
      _ ≤ p ^ (s' - 1) := Nat.pow_le_pow_left hmp (s' - 1)
  have hexp : 2 ^ s' ≤ 8 * (P.size ^ (L + 1) * 2 ^ L) := by
    have hprod : B * 2 ^ s' ≤ B * (8 * (P.size ^ (L + 1) * 2 ^ L)) := by
      calc B * 2 ^ s' = 2 ^ s' * B := mul_comm _ _
        _ ≤ p ^ (s' - 1) := h2B_le_p
        _ ≤ 8 * B * (P.size ^ (L + 1) * 2 ^ L) := hmain
        _ = B * (8 * (P.size ^ (L + 1) * 2 ^ L)) := by ring
    exact Nat.le_of_mul_le_mul_left hprod hB_pos
  have h2pow : 2 ^ s' ≤ 2 ^ ((L + 1) * S + L + 3) := by
    calc 2 ^ s'
        ≤ 8 * (P.size ^ (L + 1) * 2 ^ L) := hexp
      _ ≤ 2 ^ 3 * ((2 ^ S) ^ (L + 1) * 2 ^ L) := by
          exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hS (L + 1)))
      _ = 2 ^ ((L + 1) * S + L + 3) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow

/-- **Fixed-problem sharp logarithmic time–space tradeoff (`1 / 11 → 1 - o(1)` slope)** (original
upgrade of `cauchyQuadForm_timeSpace_log_lower_bound`): for any odd prime `p` with `4 * m ^ 4 ≤ p`,
every unrestricted non-oblivious deterministic `p`-way branching program computing the fixed
(`k`-independent) explicit Cauchy quadratic form `quadFormZMod (cauchyMatrix p m)` in time `T` and
size `P.size ≤ 2 ^ S` satisfies
`m * Nat.log 2 (m / (S + 1)) ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12)`. -/
theorem cauchyQuadForm_timeSpace_sharp_log_lower_bound {p m T S : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hmp : 4 * m ^ 4 ≤ p)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    m * Nat.log 2 (m / (S + 1)) ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12) := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set k : ℕ := T / m + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hT : T ≤ k * m := by
    have hdiv := Nat.div_add_mod T m
    have hmod : T % m < m := Nat.mod_lt T hm_pos
    have hmul : k * m = m * (T / m) + m := by dsimp only [k]; ring
    omega
  have hk3_pow : k + 3 ≤ 2 ^ (Nat.log 2 (k + 3) + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k + 3)).le
  have hpoly_pow : 64 * (k + 3) ^ 5 * 2 ^ k ≤ 2 ^ (k + 5 * Nat.log 2 (k + 3) + 11) := by
    calc 64 * (k + 3) ^ 5 * 2 ^ k
        ≤ 2 ^ 6 * (2 ^ (Nat.log 2 (k + 3) + 1)) ^ 5 * 2 ^ k := by
          have h5 := Nat.pow_le_pow_left hk3_pow 5
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 h5)
      _ = 2 ^ (k + 5 * Nat.log 2 (k + 3) + 11) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hq : m / (S + 1) ≤ 2 ^ (k + 5 * Nat.log 2 (k + 3) + 11) := by
    by_cases hregime : 8 * k * (k + 3) ^ 2 ≤ m ∧ 10 * (k + 3) * 2 ^ k ≤ m
    · set L : ℕ := 8 * k ^ 2 * (k + 3) ^ 2
      have hsp := cauchyQuadForm_timeSpace_space_lower_bound_two_pow hp_odd hmp hk
        hregime.1 hregime.2 P hrun hT hS hP
      dsimp only at hsp
      have hdiv_le : m ≤ 5 * (k + 3) * 2 ^ k * ((L + 1) * S + L + 4) := by
        have hdiv := Nat.div_add_mod m (5 * (k + 3) * 2 ^ k)
        have hmod : m % (5 * (k + 3) * 2 ^ k) < 5 * (k + 3) * 2 ^ k :=
          Nat.mod_lt _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide)))
        have hmul : 5 * (k + 3) * 2 ^ k * (m / (5 * (k + 3) * 2 ^ k)) ≤
            5 * (k + 3) * 2 ^ k * ((L + 1) * S + L + 3) :=
          Nat.mul_le_mul_left (5 * (k + 3) * 2 ^ k) hsp
        have hdist : 5 * (k + 3) * 2 ^ k * ((L + 1) * S + L + 3) + 5 * (k + 3) * 2 ^ k =
            5 * (k + 3) * 2 ^ k * ((L + 1) * S + L + 4) := by ring
        omega
      have hL4 : L + 4 ≤ 8 * (k + 3) ^ 4 := by
        have h1 : k ^ 2 + 1 ≤ (k + 3) ^ 2 := by
          have : (k + 3) ^ 2 = k ^ 2 + 6 * k + 9 := by ring
          omega
        have h2 : 4 ≤ 8 * (k + 3) ^ 2 := by
          have : 1 ≤ (k + 3) ^ 2 := Nat.pow_pos (by omega)
          omega
        have h3 : L + 4 ≤ 8 * k ^ 2 * (k + 3) ^ 2 + 8 * (k + 3) ^ 2 := by omega
        have h4 : 8 * k ^ 2 * (k + 3) ^ 2 + 8 * (k + 3) ^ 2 = 8 * (k ^ 2 + 1) * (k + 3) ^ 2 := by
          ring
        have h5 : 8 * (k ^ 2 + 1) * (k + 3) ^ 2 ≤ 8 * (k + 3) ^ 2 * (k + 3) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1)
        have h6 : 8 * (k + 3) ^ 2 * (k + 3) ^ 2 = 8 * (k + 3) ^ 4 := by ring
        omega
      have hlin : (L + 1) * S + L + 4 ≤ (L + 4) * (S + 1) := by
        have : (L + 4) * (S + 1) = (L + 1) * S + L + 4 + 3 * S := by ring
        omega
      have hm_le : m ≤ (S + 1) * (64 * (k + 3) ^ 5 * 2 ^ k) := by
        calc m ≤ 5 * (k + 3) * 2 ^ k * ((L + 1) * S + L + 4) := hdiv_le
          _ ≤ 5 * (k + 3) * 2 ^ k * ((L + 4) * (S + 1)) := Nat.mul_le_mul_left _ hlin
          _ ≤ 5 * (k + 3) * 2 ^ k * (8 * (k + 3) ^ 4 * (S + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL4)
          _ = (S + 1) * (40 * ((k + 3) ^ 5 * 2 ^ k)) := by ring
          _ ≤ (S + 1) * (64 * ((k + 3) ^ 5 * 2 ^ k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = (S + 1) * (64 * (k + 3) ^ 5 * 2 ^ k) := by ring
      exact (Nat.div_le_of_le_mul hm_le).trans hpoly_pow
    · have hm_lt : m ≤ 64 * (k + 3) ^ 5 * 2 ^ k := by
        have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have hnot : m < 8 * k * (k + 3) ^ 2 ∨ m < 10 * (k + 3) * 2 ^ k := by omega
        rcases hnot with h1 | h2
        · have hbound : 8 * k * (k + 3) ^ 2 ≤ 64 * (k + 3) ^ 5 * 2 ^ k := by
            have ha : 8 * k ≤ 64 * (k + 3) ^ 3 :=
              calc 8 * k ≤ 64 * (k + 3) := by omega
                _ ≤ 64 * (k + 3) ^ 3 := Nat.mul_le_mul_left 64 (le_self_pow₀ (by omega) (by omega))
            have hb : 8 * k * (k + 3) ^ 2 ≤ 64 * (k + 3) ^ 5 := by
              calc 8 * k * (k + 3) ^ 2 ≤ 64 * (k + 3) ^ 3 * (k + 3) ^ 2 :=
                    Nat.mul_le_mul_right _ ha
                _ = 64 * (k + 3) ^ 5 := by ring
            exact hb.trans (Nat.le_mul_of_pos_right _ h2k_pos)
          omega
        · have hbound : 10 * (k + 3) * 2 ^ k ≤ 64 * (k + 3) ^ 5 * 2 ^ k := by
            have ha : 10 * (k + 3) ≤ 64 * (k + 3) ^ 5 := by
              have h4 : 1 ≤ (k + 3) ^ 4 := Nat.one_le_pow 4 (k + 3) (by omega)
              calc 10 * (k + 3) ≤ 64 * (k + 3) := by omega
                _ = 64 * (k + 3) * 1 := by ring
                _ ≤ 64 * (k + 3) * (k + 3) ^ 4 := Nat.mul_le_mul_left _ h4
                _ = 64 * (k + 3) ^ 5 := by ring
            exact Nat.mul_le_mul_right _ ha
          omega
      exact (Nat.div_le_self m (S + 1)).trans (hm_lt.trans hpoly_pow)
  have hlog : Nat.log 2 (m / (S + 1)) ≤ k + 5 * Nat.log 2 (k + 3) + 11 :=
    (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])
  have hmul_div : m * (T / m) ≤ T := Nat.mul_div_le T m
  have hk3 : k + 3 = T / m + 4 := rfl
  rw [hk3] at hlog
  calc m * Nat.log 2 (m / (S + 1))
      ≤ m * (k + 5 * Nat.log 2 (T / m + 4) + 11) := Nat.mul_le_mul_left m hlog
    _ = m * (T / m) + m * (5 * Nat.log 2 (T / m + 4) + 12) := by dsimp only [k]; ring
    _ ≤ T + m * (5 * Nat.log 2 (T / m + 4) + 12) := by omega

end Cslib.BranchingPrograms
