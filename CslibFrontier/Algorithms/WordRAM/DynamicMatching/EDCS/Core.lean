/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp
public import CslibFrontier.Computability.WordRAM.GhostLoop
public import CslibFrontier.DataStructure.WordRAM.StateTransition

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Core Combinatorial Theory, Specification, and Word-RAM Layout for Dynamic EDCS Matching

This module provides the foundational combinatorial theory, parameter regime, relational
state-transition specification, Word-RAM memory layout, representation invariants, initialization
code, and doubly-linked-list / handle-pool subroutines for deterministic fully dynamic
`(3/2 + ε)`-approximate maximum bipartite matching via an **Edge-Degree Constrained Subgraph
(EDCS)** (Bernstein–Stein, ICALP 2015 / SODA 2016; Assadi–Bernstein, SOSA 2019), lazy periodic
epoch rebuilding (Gupta–Peng, FOCS 2013), and truncated `K`-phase Hopcroft–Karp augmentation
([HopcroftKarp1973]; [CLRS2009], Problem 26-6). The charge definitions (`insertCharge`,
`deleteCharge`, `charge`) specify the target amortized cost budgets whose `Basis.standard`
Word-RAM maintenance and end-to-end amortized runtime certificates are assembled in the follow-up
modules `EDCS.Maintenance` and `EDCS`.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.Params`: integer parameter bundle `(nL, nR,
  maxEdges, beta, betaScan, gamma, phasesK, epochR)` for the lazy-scan EDCS data structure.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.balancedParams`: parameter instantiation achieving
  `(3/2 + 1 / invEps)` approximation and `O(invEps^2 * √(max nL nR))` target amortized update
  charge budget.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.degLeft`, `degRight`, `edgeSet`, `IsSubgraph`,
  `IsEDCS`: pure combinatorial bipartite EDCS definitions.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.extremalGraph`, `extremalSubgraph`: explicit
  3-block bipartite family witnessing tightness of the `3/2` EDCS matching ratio.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AbstractState`, `Op`, `spec`, `initState`,
  `charge`: relational state-transition specification and target amortized charge budget of dynamic
  approximate bipartite matching.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.HdrInv`, `PoolInv`, `SubgraphInv`,
  `EDCSMaintInv`, `MatchInv`, `EpochInv`, `QuiescentInv`, `Rep`, `memPotMaint`, `memPotEpoch`,
  `memPot`: Word-RAM memory invariants, representation relation, and exact integer potentials.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.initSetupCode`, `allocAndLinkGCode`,
  `unlinkAndFreeGCode`: `Basis.standard` Word-RAM initialization and handle-pool subroutines.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.edcs_matching_approx`: pure-`ℕ` Cauchy–Schwarz +
  König ([Koenig1931]) proof that `(2 * beta + betaLo) * |M_H| ≥ 2 * betaLo * |M_G|`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.edcs_extremal_three_half_tight`: exact `3/2`
  sharpness witness (`μ(G) = 3k`, `μ(H) = 2k`).
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.edcs_card_le`: König sparsity bound
  `|H| ≤ beta * μ(G)`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.truncated_hk_approx`: `K`-phase Hopcroft–Karp
  produces a `(K + 1) / K`-approximate matching.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.epoch_approx_preserved`: lazy epoch preservation
  of the `(3/2 + ε)` ratio across `⌊|M₀| / R⌋` updates.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.balancedParams_approx`,
  `balancedParams_charge_le`: exact `(3/2 + 1 / invEps)` approximation and
  `O(invEps^2 * √(max nL nR))` target amortized update charge bound.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_initSetupCode`, `exec_allocAndLinkGCode`,
  `exec_unlinkAndFreeGCode`: `Basis.standard` Word-RAM execution certificates for initialization
  and handle-pool link/unlink subroutines.

## References

* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [D. König, *Gráfok és mátrixok*][Koenig1931]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17 & Problem 26-6][CLRS2009]
* [J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*][Reynolds2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

/-! ## Section 1: Pure Combinatorial EDCS Theory -/

section Combinatorial

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Left-vertex degree of `u` in the bipartite graph `H`. -/
@[expose] def degLeft (H : L × R → Bool) (u : L) : ℕ :=
  (Finset.univ.filter fun v : R => H (u, v) = true).card

/-- Right-vertex degree of `v` in the bipartite graph `H`. -/
@[expose] def degRight (H : L × R → Bool) (v : R) : ℕ :=
  (Finset.univ.filter fun u : L => H (u, v) = true).card

/-- Finset of edges present in the bipartite graph `G`. -/
@[expose] def edgeSet (G : L × R → Bool) : Finset (L × R) :=
  Finset.univ.filter fun e => G e = true

/-- `H` is a subgraph of `G`. -/
@[expose] def IsSubgraph (H G : L × R → Bool) : Prop :=
  ∀ e, H e = true → G e = true

/-- `H` is a `(beta, betaLo)`-Edge-Degree Constrained Subgraph (EDCS) of `G`. -/
structure IsEDCS (G H : L × R → Bool) (beta betaLo : ℕ) : Prop where
  /-- Every edge of `H` belongs to `G`. -/
  sub : IsSubgraph H G
  /-- Property (P1): every edge in `H` has degree sum at most `beta`. -/
  upper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta
  /-- Property (P2): every edge in `G \ H` has degree sum at least `betaLo`. -/
  lower : ∀ u v, G (u, v) = true → H (u, v) = false → betaLo ≤ degLeft H u + degRight H v

private theorem nat_sq_sum_le_card_mul_sum_sq {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * ∑ x ∈ s, f x ≤ s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
      rw [Finset.mul_sum]
      have hterm : ∑ x ∈ s, 2 * f a * f x ≤ ∑ x ∈ s, ((f a) ^ 2 + (f x) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hsq : (f a - f x : ℤ) ^ 2 ≥ 0 := sq_nonneg _
        zify
        nlinarith
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      exact hterm
    nlinarith

omit [Fintype L] [Fintype R] in
private theorem matching_injOn_fst {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) : Set.InjOn Prod.fst (M : Set (L × R)) := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : u₁ = u₂)
  rw [hM.2.1 u₁ v₁ v₂ h₁ h₂]

omit [Fintype L] [Fintype R] in
private theorem matching_injOn_snd {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) : Set.InjOn Prod.snd (M : Set (L × R)) := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : v₁ = v₂)
  rw [hM.2.2 u₁ u₂ v₁ h₁ h₂]

omit [Fintype L] [Fintype R] in
private theorem card_filter_mem_le_of_injOn {α β : Type*} [DecidableEq β]
    {M : Finset α} {f : α → β} {S : Finset β}
    (hinj : Set.InjOn f (M : Set α)) :
    (M.filter fun e => f e ∈ S).card ≤ S.card := by
  have hinj' : Set.InjOn f ((M.filter fun e => f e ∈ S) : Set α) :=
    hinj.mono fun _ h => (Finset.mem_filter.mp h).1
  rw [← Finset.card_image_of_injOn hinj']
  exact Finset.card_le_card fun x hx => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2

private theorem card_filter_swap (p : L × R → Prop) [DecidablePred p] :
    (Finset.univ.filter fun e : R × L => p e.swap).card =
      (Finset.univ.filter fun e : L × R => p e).card :=
  Finset.card_bij (fun e _ => e.swap)
    (fun _ h => by simpa using h)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e h => ⟨e.swap, by simpa using h, Prod.swap_swap e⟩)

private theorem card_edgeSet_filter_fst [DecidableEq L]
    (H : L × R → Bool) (S : Finset L) :
    ((edgeSet H).filter fun e => e.fst ∈ S).card = ∑ u ∈ S, degLeft H u := by
  have hfib : ((edgeSet H).filter fun e => e.fst ∈ S).card =
      ∑ u ∈ S, (((edgeSet H).filter fun e => e.fst ∈ S).filter fun e => e.fst = u).card :=
    Finset.card_eq_sum_card_fiberwise fun e he => (Finset.mem_filter.mp he).2
  rw [hfib]
  refine Finset.sum_congr rfl fun u hu => ?_
  refine Finset.card_bij (fun e _ => e.snd) ?_ ?_ ?_
  · intro ⟨u', v⟩ he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨⟨hH, _⟩, rfl⟩
    exact hH
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
    simp only [Finset.mem_filter] at h₁ h₂
    cases h₁.2; cases h₂.2; cases hv; rfl
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨(u, v), by simp [edgeSet, hv, hu], rfl⟩

private theorem card_edgeSet_filter_snd [DecidableEq R]
    (H : L × R → Bool) (S : Finset R) :
    ((edgeSet H).filter fun e => e.snd ∈ S).card = ∑ v ∈ S, degRight H v := by
  have hdeg : ∀ v : R, degRight H v = degLeft (fun p : R × L => H p.swap) v := fun _ => rfl
  simp only [hdeg]
  rw [← card_edgeSet_filter_fst (fun p : R × L => H p.swap) S]
  simp only [edgeSet, Finset.filter_filter]
  exact (card_filter_swap (fun e : L × R => H e = true ∧ e.snd ∈ S)).symm

private theorem sum_degLeft_sq_add_cross_sq_le [DecidableEq L] [DecidableEq R]
    {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    (ZL : Finset L) (CR : Finset R)
    (hEL_to_CR : ∀ e ∈ (edgeSet H).filter (fun e => e.fst ∈ ZL), e.snd ∈ CR) :
    let EL := (edgeSet H).filter fun e => e.fst ∈ ZL
    ∑ u ∈ ZL, (degLeft H u) ^ 2 +
      ∑ v ∈ CR, ((EL.filter fun e => e.snd = v).card) ^ 2 ≤ EL.card * beta := by
  intro EL
  have hdCR_le : ∀ v, (EL.filter fun e => e.snd = v).card ≤ degRight H v := fun v => by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨u, v'⟩ he
      simp only [EL, edgeSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hH, _⟩, rfl⟩
      exact hH
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      cases h₁.2; cases h₂.2; cases hu; rfl
  have h1 : ∑ e ∈ EL, (degLeft H e.fst + degRight H e.snd) ≤ EL.card * beta := by
    calc ∑ e ∈ EL, (degLeft H e.fst + degRight H e.snd)
        ≤ ∑ _e ∈ EL, beta := Finset.sum_le_sum fun ⟨u, v⟩ he =>
            hupper u v (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      _ = EL.card * beta := by rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_add_distrib] at h1
  have hfL : ∑ e ∈ EL, degLeft H e.fst = ∑ u ∈ ZL, (degLeft H u) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun e he =>
      (Finset.mem_filter.mp he).2)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun e he => congrArg (degLeft H) (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, sq]
    congr 1
    have hfib : (EL.filter fun e => e.fst = u) =
        (edgeSet H).filter fun e => e.fst ∈ ({u} : Finset L) := by
      ext e
      simp only [EL, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hE, _⟩, heq⟩ => ⟨hE, heq⟩, fun ⟨hE, heq⟩ => ⟨⟨hE, heq ▸ hu⟩, heq⟩⟩
    rw [hfib, card_edgeSet_filter_fst, Finset.sum_singleton]
  have hfR : ∑ v ∈ CR, ((EL.filter fun e => e.snd = v).card) ^ 2 ≤
      ∑ e ∈ EL, degRight H e.snd := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) hEL_to_CR]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_congr rfl fun e he => congrArg (degRight H) (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, sq]
    exact Nat.mul_le_mul_left _ (hdCR_le v)
  omega

private theorem sum_degRight_sq_add_cross_sq_le [DecidableEq L] [DecidableEq R]
    {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    (ZR : Finset R) (CL : Finset L)
    (hER_to_CL : ∀ e ∈ (edgeSet H).filter (fun e => e.snd ∈ ZR), e.fst ∈ CL) :
    let ER := (edgeSet H).filter fun e => e.snd ∈ ZR
    ∑ v ∈ ZR, (degRight H v) ^ 2 +
      ∑ u ∈ CL, ((ER.filter fun e => e.fst = u).card) ^ 2 ≤ ER.card * beta := by
  intro ER
  let H' : R × L → Bool := fun p => H p.swap
  have hupper' : ∀ v u, H' (v, u) = true → degLeft H' v + degRight H' u ≤ beta :=
    fun v u h => Nat.add_comm _ _ ▸ hupper u v h
  let ER' := (edgeSet H').filter fun e => e.fst ∈ ZR
  have hmap : ∀ e ∈ ER', e.snd ∈ CL := fun ⟨v, u⟩ he =>
    hER_to_CL (u, v) (by simpa [ER', H', edgeSet] using he)
  have h := sum_degLeft_sq_add_cross_sq_le hupper' ZR CL hmap
  dsimp only at h
  have hcard_eq : ER'.card = ER.card := by
    simp only [ER', ER, H', edgeSet, Finset.filter_filter]
    exact card_filter_swap fun e : L × R => H e = true ∧ e.snd ∈ ZR
  have hfib_eq : ∀ u : L, (ER'.filter fun e => e.snd = u).card =
      (ER.filter fun e => e.fst = u).card := fun u => by
    simp only [ER', ER, H', edgeSet, Finset.filter_filter]
    exact card_filter_swap fun e : L × R => (H e = true ∧ e.snd ∈ ZR) ∧ e.fst = u
  have hdeg : ∀ v : R, degLeft H' v = degRight H v := fun _ => rfl
  change ∑ v ∈ ZR, (degLeft H' v) ^ 2 +
      ∑ u ∈ CL, ((ER'.filter fun e => e.snd = u).card) ^ 2 ≤ ER'.card * beta at h
  simpa only [hdeg, hcard_eq, hfib_eq] using h

omit [Fintype L] [Fintype R] in
private theorem card_matching_filter_cover [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) (C : VertexCover L R) :
    M.card ≤ (M.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right).card + C.size := by
  have hpart : M.card =
      (M.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right).card +
      (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hhit : (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)).card ≤ C.size := by
    have hsub : (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)) ⊆
        (M.filter fun e => e.fst ∈ C.left) ∪ (M.filter fun e => e.snd ∈ C.right) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
      by_cases hl : e.fst ∈ C.left
      · exact Or.inl ⟨he.1, hl⟩
      · exact Or.inr ⟨he.1, by tauto⟩
    have hL : (M.filter fun e => e.fst ∈ C.left).card ≤ C.left.card :=
      card_filter_mem_le_of_injOn (matching_injOn_fst hM)
    have hR : (M.filter fun e => e.snd ∈ C.right).card ≤ C.right.card :=
      card_filter_mem_le_of_injOn (matching_injOn_snd hM)
    calc (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)).card
        ≤ ((M.filter fun e => e.fst ∈ C.left) ∪ (M.filter fun e => e.snd ∈ C.right)).card :=
          Finset.card_le_card hsub
      _ ≤ (M.filter fun e => e.fst ∈ C.left).card + (M.filter fun e => e.snd ∈ C.right).card :=
          Finset.card_union_le _ _
      _ ≤ C.left.card + C.right.card := Nat.add_le_add hL hR
  omega

/-- Pure-`ℕ` EDCS matching approximation theorem via König's theorem ([Koenig1931]) and
Cauchy–Schwarz: every `(beta, betaLo)`-EDCS `H` of `G` with `betaLo ≤ beta` satisfies
`2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H|`. -/
theorem edcs_matching_approx {G H : L × R → Bool} {beta betaLo : ℕ}
    (hEDCS : IsEDCS G H beta betaLo) (hbeta : betaLo ≤ beta)
    {M_H M_G : Finset (L × R)}
    (hMH : IsMaxMatching H M_H)
    (hMG : IsMatching G M_G) :
    2 * betaLo * M_G.card ≤ (2 * beta + betaLo) * M_H.card := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hKonig⟩ := exists_maxMatching_eq_minVertexCover H
  have hCeq : C.size = M_H.card := by
    have h1 : M_H.card ≤ M₀.card := hM₀.2 M_H hMH.1
    have h2 : M₀.card ≤ M_H.card := hMH.2 M₀ hM₀.1
    omega
  let M_out := M_G.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right
  have hMG_le : M_G.card ≤ M_out.card + C.size := card_matching_filter_cover hMG C
  by_cases hk0 : M_out.card = 0
  · rw [hk0, Nat.zero_add, hCeq] at hMG_le
    nlinarith
  have hk_pos : 0 < M_out.card := Nat.pos_of_ne_zero hk0
  have hMout_notH : ∀ e ∈ M_out, H e = false := by
    intro ⟨u, v⟩ he
    have ⟨heG, huC, hvC⟩ := Finset.mem_filter.mp he
    cases hHuv : H (u, v)
    · rfl
    · rcases hCmin.1 u v hHuv with hu | hv
      · exact absurd hu huC
      · exact absurd hv hvC
  have hMout_injL : Set.InjOn Prod.fst (M_out : Set (L × R)) :=
    (matching_injOn_fst hMG).mono fun _ h => (Finset.mem_filter.mp h).1
  have hMout_injR : Set.InjOn Prod.snd (M_out : Set (L × R)) :=
    (matching_injOn_snd hMG).mono fun _ h => (Finset.mem_filter.mp h).1
  let ZL := M_out.image Prod.fst
  let ZR := M_out.image Prod.snd
  have hZL_card : ZL.card = M_out.card := Finset.card_image_of_injOn hMout_injL
  have hZR_card : ZR.card = M_out.card := Finset.card_image_of_injOn hMout_injR
  have hZL_disj : ∀ u ∈ ZL, u ∉ C.left := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp he).2.1
  have hZR_disj : ∀ v ∈ ZR, v ∉ C.right := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp he).2.2
  let EL := (edgeSet H).filter fun e => e.fst ∈ ZL
  let ER := (edgeSet H).filter fun e => e.snd ∈ ZR
  have hEL_card : EL.card = ∑ u ∈ ZL, degLeft H u := card_edgeSet_filter_fst H ZL
  have hER_card : ER.card = ∑ v ∈ ZR, degRight H v := card_edgeSet_filter_snd H ZR
  let m := EL.card + ER.card
  have hm_ge : M_out.card * betaLo ≤ m := by
    have hsum_lo : ∑ e ∈ M_out, betaLo ≤ ∑ e ∈ M_out, (degLeft H e.fst + degRight H e.snd) := by
      refine Finset.sum_le_sum fun ⟨u, v⟩ he => ?_
      exact hEDCS.lower u v (hMG.1 (u, v) (Finset.mem_filter.mp he).1) (hMout_notH (u, v) he)
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at hsum_lo
    have hsL : ∑ e ∈ M_out, degLeft H e.fst = ∑ u ∈ ZL, degLeft H u :=
      (Finset.sum_image fun _ h₁ _ h₂ eq => hMout_injL h₁ h₂ eq).symm
    have hsR : ∑ e ∈ M_out, degRight H e.snd = ∑ v ∈ ZR, degRight H v :=
      (Finset.sum_image fun _ h₁ _ h₂ eq => hMout_injR h₁ h₂ eq).symm
    dsimp only [m]
    omega
  by_cases hm0 : m = 0
  · have hblo0 : betaLo = 0 := by
      have : M_out.card * betaLo = 0 := Nat.le_zero.mp (hm0 ▸ hm_ge)
      rcases Nat.mul_eq_zero.mp this with h | h
      · omega
      · exact h
    rw [hblo0]
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  -- Every edge of `EL` lands in `C.right` and every edge of `ER` lands in `C.left`.
  have hEL_to_CR : ∀ e ∈ EL, e.snd ∈ C.right := by
    intro ⟨u, v⟩ he
    simp only [EL, edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases hCmin.1 u v he.1 with hu | hv
    · exact absurd hu (hZL_disj u he.2)
    · exact hv
  have hER_to_CL : ∀ e ∈ ER, e.fst ∈ C.left := by
    intro ⟨u, v⟩ he
    simp only [ER, edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases hCmin.1 u v he.1 with hu | hv
    · exact hu
    · exact absurd hv (hZR_disj v he.2)
  have hCpos : 0 < C.size := by
    by_contra hC0
    have hCL0 : C.left = ∅ := Finset.card_eq_zero.mp (by unfold VertexCover.size at hC0; omega)
    have hCR0 : C.right = ∅ := Finset.card_eq_zero.mp (by unfold VertexCover.size at hC0; omega)
    have hEL0 : EL = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      have := hEL_to_CR e he; rw [hCR0] at this; exact Finset.notMem_empty _ this
    have hER0 : ER = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      have := hER_to_CL e he; rw [hCL0] at this; exact Finset.notMem_empty _ this
    dsimp only [m] at hm_pos
    rw [hEL0, hER0] at hm_pos
    simp at hm_pos
  -- Cross degrees on `C.right` (from `EL`) and `C.left` (from `ER`).
  let dCR : R → ℕ := fun v => (EL.filter fun e => e.snd = v).card
  let dCL : L → ℕ := fun u => (ER.filter fun e => e.fst = u).card
  have hsum_dCR : ∑ v ∈ C.right, dCR v = EL.card :=
    (Finset.card_eq_sum_card_fiberwise hEL_to_CR).symm
  have hsum_dCL : ∑ u ∈ C.left, dCL u = ER.card :=
    (Finset.card_eq_sum_card_fiberwise hER_to_CL).symm
  -- Sum (P1) over `EL` and `ER`.
  have hP1_EL : ∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2 ≤ EL.card * beta :=
    sum_degLeft_sq_add_cross_sq_le hEDCS.upper ZL C.right hEL_to_CR
  have hP1_ER : ∑ v ∈ ZR, (degRight H v) ^ 2 + ∑ u ∈ C.left, (dCL u) ^ 2 ≤ ER.card * beta :=
    sum_degRight_sq_add_cross_sq_le hEDCS.upper ZR C.left hER_to_CL
  -- Pure-`ℕ` Cauchy–Schwarz on `ZL ⊔ ZR` and `C.left ⊔ C.right`.
  let SZ : Finset (L ⊕ R) := ZL.disjSum ZR
  let fZ : L ⊕ R → ℕ := Sum.elim (degLeft H) (degRight H)
  have hCS_Z : m ^ 2 ≤ (2 * M_out.card) * (∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ ZR,
    (degRight H v) ^ 2) := by
    have hcs := nat_sq_sum_le_card_mul_sum_sq SZ fZ
    have hcardZ : SZ.card = 2 * M_out.card := by
      simp only [SZ, Finset.card_disjSum, hZL_card, hZR_card]; omega
    have hsumZ : ∑ x ∈ SZ, fZ x = m := by
      simp only [SZ, fZ, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, ← hEL_card, ← hER_card, m]
    have hsqZ : ∑ x ∈ SZ, (fZ x) ^ 2 = ∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ ZR,
      (degRight H v) ^ 2 := by
      simp only [SZ, fZ, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    rwa [hcardZ, hsumZ, hsqZ] at hcs
  let SC : Finset (L ⊕ R) := C.left.disjSum C.right
  let fC : L ⊕ R → ℕ := Sum.elim dCL dCR
  have hCS_C : m ^ 2 ≤ C.size * (∑ u ∈ C.left, (dCL u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2) := by
    have hcs := nat_sq_sum_le_card_mul_sum_sq SC fC
    have hcardC : SC.card = C.size := by
      simp only [SC, Finset.card_disjSum, VertexCover.size]
    have hsumC : ∑ x ∈ SC, fC x = m := by
      simp only [SC, fC, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, hsum_dCL, hsum_dCR, m]
      omega
    have hsqC : ∑ x ∈ SC, (fC x) ^ 2 = ∑ u ∈ C.left, (dCL u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2 := by
      simp only [SC, fC, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    rwa [hcardC, hsumC, hsqC] at hcs
  -- Combine via pure-`ℕ` algebra without division.
  set A := ∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ ZR, (degRight H v) ^ 2
  set B := ∑ u ∈ C.left, (dCL u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2
  have hAB : A + B ≤ m * beta := by
    have : EL.card * beta + ER.card * beta = m * beta := by dsimp only [m]; ring
    omega
  have hmul : (C.size + 2 * M_out.card) * m ^ 2 ≤ 2 * M_out.card * C.size * (m * beta) := by
    have h1 : C.size * m ^ 2 ≤ C.size * ((2 * M_out.card) * A) := Nat.mul_le_mul_left _ hCS_Z
    have h2 : (2 * M_out.card) * m ^ 2 ≤ (2 * M_out.card) * (C.size * B) :=
      Nat.mul_le_mul_left _ hCS_C
    have h3 : C.size * ((2 * M_out.card) * A) + (2 * M_out.card) * (C.size * B) =
        2 * M_out.card * C.size * (A + B) := by ring
    have h4 : 2 * M_out.card * C.size * (A + B) ≤ 2 * M_out.card * C.size * (m * beta) :=
      Nat.mul_le_mul_left _ hAB
    have h5 : (C.size + 2 * M_out.card) * m ^ 2 = C.size * m ^ 2 + (2 * M_out.card) * m ^ 2 := by
      ring
    omega
  have hcancel_m : (C.size + 2 * M_out.card) * m ≤ 2 * M_out.card * C.size * beta := by
    apply Nat.le_of_mul_le_mul_right _ hm_pos
    calc (C.size + 2 * M_out.card) * m * m
        = (C.size + 2 * M_out.card) * m ^ 2 := by ring
      _ ≤ 2 * M_out.card * C.size * (m * beta) := hmul
      _ = 2 * M_out.card * C.size * beta * m := by ring
  have hplug : (C.size + 2 * M_out.card) * (M_out.card * betaLo) ≤ 2 * M_out.card * C.size * beta :=
    (Nat.mul_le_mul_left _ hm_ge).trans hcancel_m
  have hcancel_k : (C.size + 2 * M_out.card) * betaLo ≤ 2 * C.size * beta := by
    apply Nat.le_of_mul_le_mul_right _ hk_pos
    calc (C.size + 2 * M_out.card) * betaLo * M_out.card
        = (C.size + 2 * M_out.card) * (M_out.card * betaLo) := by ring
      _ ≤ 2 * M_out.card * C.size * beta := hplug
      _ = 2 * C.size * beta * M_out.card := by ring
  rw [← hCeq]
  nlinarith

omit [Fintype L] [Fintype R] in
private theorem sum_le_mul_card_of_le {α : Type*} (S : Finset α) (f : α → ℕ) {beta : ℕ}
    (hf : ∀ x, f x ≤ beta) : ∑ x ∈ S, f x ≤ beta * S.card :=
  (Finset.sum_le_sum fun x _ => hf x).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- König sparsity bound: any subgraph `H` satisfying (P1) with upper bound `beta` has at most
`beta * |M_H|` edges. -/
theorem card_edgeSet_le_beta_mul_maxMatching {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    {M_H : Finset (L × R)} (hMH : IsMaxMatching H M_H) :
    (edgeSet H).card ≤ beta * M_H.card := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hKonig⟩ := exists_maxMatching_eq_minVertexCover H
  have hCeq : C.size = M_H.card := by
    have h1 := hM₀.2 M_H hMH.1
    have h2 := hMH.2 M₀ hM₀.1
    omega
  have hdegL : ∀ u : L, degLeft H u ≤ beta := fun u => by
    by_cases h0 : degLeft H u = 0
    · omega
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have := hupper u v (Finset.mem_filter.mp hv).2
      omega
  have hdegR : ∀ v : R, degRight H v ≤ beta := fun v => by
    by_cases h0 : degRight H v = 0
    · omega
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have := hupper u v (Finset.mem_filter.mp hu).2
      omega
  have hsub : edgeSet H ⊆
      ((edgeSet H).filter fun e => e.fst ∈ C.left) ∪
      ((edgeSet H).filter fun e => e.snd ∈ C.right) := by
    intro ⟨u, v⟩ he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    rcases hCmin.1 u v he with hu | hv
    · exact Or.inl ⟨he, hu⟩
    · exact Or.inr ⟨he, hv⟩
  have hL : ((edgeSet H).filter fun e => e.fst ∈ C.left).card ≤ beta * C.left.card :=
    (card_edgeSet_filter_fst H C.left).symm ▸ sum_le_mul_card_of_le C.left (degLeft H) hdegL
  have hR : ((edgeSet H).filter fun e => e.snd ∈ C.right).card ≤ beta * C.right.card :=
    (card_edgeSet_filter_snd H C.right).symm ▸ sum_le_mul_card_of_le C.right (degRight H) hdegR
  calc (edgeSet H).card
      ≤ (((edgeSet H).filter fun e => e.fst ∈ C.left) ∪
          ((edgeSet H).filter fun e => e.snd ∈ C.right)).card := Finset.card_le_card hsub
    _ ≤ ((edgeSet H).filter fun e => e.fst ∈ C.left).card +
        ((edgeSet H).filter fun e => e.snd ∈ C.right).card := Finset.card_union_le _ _
    _ ≤ beta * C.left.card + beta * C.right.card := Nat.add_le_add hL hR
    _ = beta * C.size := by unfold VertexCover.size; ring
    _ = beta * M_H.card := by rw [hCeq]

/-- EDCS sparsity bound: any `(beta, betaLo)`-EDCS `H` of `G` has at most `beta * |M_G|`
edges. -/
theorem edcs_card_le {G H : L × R → Bool} {beta betaLo : ℕ}
    (hEDCS : IsEDCS G H beta betaLo) {M_G : Finset (L × R)} (hMG : IsMaxMatching G M_G) :
    (edgeSet H).card ≤ beta * M_G.card := by
  obtain ⟨M_H, _, hMH, _, _⟩ := exists_maxMatching_eq_minVertexCover H
  have h1 := card_edgeSet_le_beta_mul_maxMatching hEDCS.upper hMH
  have hMH_in_G : IsMatching G M_H := ⟨fun e he => hEDCS.sub e (hMH.1.1 e he), hMH.1.2⟩
  have hle : M_H.card ≤ M_G.card := hMG.2 M_H hMH_in_G
  exact h1.trans (Nat.mul_le_mul_left beta hle)

end Combinatorial

/-! ### Explicit `3/2` Sharpness Witness (`G_ext(k, k)`) -/

/-- Explicit 3-block extremal EDCS subgraph `H_ext(k)` on `Fin (3 * k) × Fin (3 * k)`:
`L = A₁ ⊔ X ⊔ A₃`, `R = B₁ ⊔ Y ⊔ B₃` with complete bipartite cores `X × B₁` and `A₁ × Y`,
and matchings `A₁ ↔ B₃` and `A₃ ↔ B₁`. -/
@[expose] def extremalSubgraph (k : ℕ) : Fin (3 * k) × Fin (3 * k) → Bool := fun p =>
  let u := p.fst.val
  let v := p.snd.val
  decide (
    (k ≤ u ∧ u < 2 * k ∧ v < k) ∨
    (u < k ∧ k ≤ v ∧ v < 2 * k) ∨
    (u < k ∧ v = 2 * k + u) ∨
    (v < k ∧ u = 2 * k + v))

/-- Explicit 3-block extremal bipartite graph `G_ext(k)` adding the matching `X ↔ Y` to
`extremalSubgraph k`. -/
@[expose] def extremalGraph (k : ℕ) : Fin (3 * k) × Fin (3 * k) → Bool := fun p =>
  let u := p.fst.val
  let v := p.snd.val
  extremalSubgraph k p || decide (k ≤ u ∧ u < 2 * k ∧ v = u)

private theorem card_fin_interval {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b).card = b - a := by
  have hcard : (Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b).card =
      (Finset.range (b - a)).card := by
    refine Finset.card_bij (fun v _ => v.val - a) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_range.mpr (by omega)
    · intro v₁ h₁ v₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Fin.ext (by omega)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      refine ⟨⟨a + i, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simpa only [Finset.card_range] using hcard

private theorem degLeft_extremalSubgraph (k : ℕ) (u : Fin (3 * k)) :
    degLeft (extremalSubgraph k) u =
      if u.val < k then k + 1 else if u.val < 2 * k then k else 1 := by
  have hu := u.isLt
  unfold degLeft
  split_ifs with h1 h2
  · have hset : (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        insert ⟨2 * k + u.val, by omega⟩
          (Finset.univ.filter fun v : Fin (3 * k) => k ≤ v.val ∧ v.val < 2 * k) := by
      ext v
      simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro (⟨_, _, _⟩ | ⟨_, hlo, hhi⟩ | ⟨_, hv⟩ | ⟨_, _⟩)
        · omega
        · exact Or.inr ⟨hlo, hhi⟩
        · exact Or.inl hv
        · omega
      · rintro (hv | ⟨hlo, hhi⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, hv⟩))
        · exact Or.inr (Or.inl ⟨h1, hlo, hhi⟩)
    have hnotMem : (⟨2 * k + u.val, by omega⟩ : Fin (3 * k)) ∉
        Finset.univ.filter (fun v : Fin (3 * k) => k ≤ v.val ∧ v.val < 2 * k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, Finset.card_insert_of_notMem hnotMem,
      card_fin_interval (n := 3 * k) (a := k) (b := 2 * k) (by omega) (by omega)]
    omega
  · have hset : (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        Finset.univ.filter fun v : Fin (3 * k) => 0 ≤ v.val ∧ v.val < k := by
      ext v
      simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      omega
    rw [hset, card_fin_interval (n := 3 * k) (a := 0) (b := k) (by omega) (by omega)]
    omega
  · have hset : (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        {⟨u.val - 2 * k, by omega⟩} := by
      ext v
      simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.card_singleton]

private theorem extremalSubgraph_symm (k : ℕ) (u v : Fin (3 * k)) :
    extremalSubgraph k (u, v) = extremalSubgraph k (v, u) := by
  simp only [extremalSubgraph, decide_eq_decide]
  tauto

private theorem degRight_extremalSubgraph (k : ℕ) (v : Fin (3 * k)) :
    degRight (extremalSubgraph k) v =
      if v.val < k then k + 1 else if v.val < 2 * k then k else 1 := by
  have hsymm : degRight (extremalSubgraph k) v = degLeft (extremalSubgraph k) v := by
    unfold degRight degLeft
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extremalSubgraph_symm]
  rw [hsymm]
  exact degLeft_extremalSubgraph k v

/-- Exact `3/2` sharpness witness for EDCS matching approximation: for every `k ≥ 1`,
`extremalSubgraph k` is a `(2 * k + 1, 2 * k)`-EDCS of `extremalGraph k` with maximum matching
sizes `μ(G) = 3 * k` and `μ(H) = 2 * k`. -/
theorem edcs_extremal_three_half_tight {k : ℕ} (hk : 1 ≤ k) :
    IsEDCS (extremalGraph k) (extremalSubgraph k) (2 * k + 1) (2 * k) ∧
    (∃ M_G, IsMaxMatching (extremalGraph k) M_G ∧ M_G.card = 3 * k) ∧
    (∃ M_H, IsMaxMatching (extremalSubgraph k) M_H ∧ M_H.card = 2 * k) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e he; simp [extremalGraph, he]
    · intro u v hH
      rw [degLeft_extremalSubgraph, degRight_extremalSubgraph]
      simp only [extremalSubgraph, decide_eq_true_eq] at hH
      split_ifs <;> omega
    · intro u v hG hH
      rw [degLeft_extremalSubgraph, degRight_extremalSubgraph]
      simp only [extremalGraph, hH, Bool.false_or, decide_eq_true_eq] at hG
      split_ifs <;> omega
  · -- Matching of size `3 * k` in `G_ext(k)`: `A₁ ↔ B₃`, `X ↔ Y`, `A₃ ↔ B₁`.
    let partnerG : Fin (3 * k) → Fin (3 * k) := fun u =>
      if h1 : u.val < k then ⟨2 * k + u.val, by omega⟩
      else if h2 : u.val < 2 * k then u
      else ⟨u.val - 2 * k, by omega⟩
    have hG_inj : Function.Injective partnerG := by
      intro u₁ u₂ heq
      dsimp only [partnerG] at heq
      split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> exact Fin.ext (by omega)
    let M_G : Finset (Fin (3 * k) × Fin (3 * k)) :=
      Finset.univ.image fun u => (u, partnerG u)
    refine ⟨M_G, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      dsimp only [extremalGraph, extremalSubgraph, partnerG]
      split_ifs <;> simp <;> omega
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h₂
      cases he₁; cases he₂; rfl
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨a₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨a₂, _, he₂⟩ := Finset.mem_image.mp h₂
      injection he₁ with ha₁ hv₁
      injection he₂ with ha₂ hv₂
      subst ha₁ ha₂
      exact hG_inj (hv₁.trans hv₂.symm)
    · intro M' hM'
      have hcard_MG : M_G.card = 3 * k := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        simp
      rw [hcard_MG]
      simpa using hM'.card_le_card_left
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
  · -- Matching of size `2 * k` in `H_ext(k)`: `A₁ ↔ B₃` and `A₃ ↔ B₁`,
    -- certified by cover `(A₁, B₁)`.
    let M_H : Finset (Fin (3 * k) × Fin (3 * k)) :=
      (Finset.univ.filter fun u : Fin (3 * k) => u.val < k ∨ 2 * k ≤ u.val).image fun u =>
        (u, if h1 : u.val < k then ⟨2 * k + u.val, by omega⟩ else ⟨u.val - 2 * k, by omega⟩)
    let C : VertexCover (Fin (3 * k)) (Fin (3 * k)) :=
      ⟨Finset.univ.filter fun u => u.val < k, Finset.univ.filter fun v => v.val < k⟩
    have hCcov : IsVertexCover (extremalSubgraph k) C := by
      intro u v hH
      simp only [extremalSubgraph, decide_eq_true_eq] at hH
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_lt : (Finset.univ.filter fun u : Fin (3 * k) => u.val < k).card = k := by
      have h := card_fin_interval (n := 3 * k) (a := 0) (b := k) (by omega) (by omega)
      simpa using h
    have hCsize : C.size = 2 * k := by
      simp only [VertexCover.size, C, hcard_lt]; omega
    have hMH_card : M_H.card = 2 * k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hdisj : Disjoint (Finset.univ.filter fun u : Fin (3 * k) => u.val < k)
          (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hunion : (Finset.univ.filter fun u : Fin (3 * k) => u.val < k ∨ 2 * k ≤ u.val) =
          (Finset.univ.filter fun u : Fin (3 * k) => u.val < k) ∪
          (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val) := by
        ext u; simp
      have hcard_ge : (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val).card = k := by
        have h := card_fin_interval (n := 3 * k) (a := 2 * k) (b := 3 * k) (by omega) (by omega)
        have hfilt : (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val) =
            Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val ∧ u.val < 3 * k := by
          ext u; simp
        rw [hfilt, h]
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_lt, hcard_ge]
      omega
    refine ⟨M_H, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hMH_card⟩
    · intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      dsimp only [extremalSubgraph]
      split_ifs <;> simp <;> omega
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h₂
      cases he₁; cases he₂; rfl
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨a₁, ha₁, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨a₂, ha₂, he₂⟩ := Finset.mem_image.mp h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      injection he₁ with h1a h1v
      injection he₂ with h2a h2v
      subst h1a h2a
      have hv_eq := h1v.trans h2v.symm
      split_ifs at hv_eq <;> simp only [Fin.ext_iff] at hv_eq <;> exact Fin.ext (by omega)
    · intro M' hM'
      rw [hMH_card, ← hCsize]
      exact card_le_size_of_matching_vertexCover hM' hCcov

/-! ### Truncated `K`-Phase Hopcroft–Karp and Lazy Epoch Preservation -/

private theorem hkLoop_truncated_approx {m r : ℕ} {G : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} (hadj : BipAdjValid G adj) :
    ∀ (fuel t : ℕ) (mate : Vector (Option (Fin m)) r),
      IsMatching G (mateMatching mate) →
      NoShortAug G (mateMatching mate) t →
      let res := hkLoop G adj fuel t mate
      IsMatching G (mateMatching res.mate) ∧
        ∀ M' : Finset (Fin m × Fin r), IsMatching G M' →
          (t + fuel) * M'.card ≤ (t + fuel + 1) * (mateMatching res.mate).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro t mate hM hno
    dsimp only [hkLoop]
    refine ⟨hM, fun M' hM' => ?_⟩
    simpa only [Nat.add_zero] using card_mul_le_of_noShortAug hM hM' hno
  | succ fuel ih =>
    intro t mate hM hno
    dsimp only [hkLoop]
    set b := hkBfs G adj mate with hb_def
    have hb_spec := hkBfs_spec hadj (mate := mate)
    rw [← hb_def] at hb_spec
    by_cases hf : b.found = true
    · rw [ite_eq_left hf]
      obtain ⟨v, hv_alt, hv_free⟩ := hb_spec.found_true hf
      have ht_le : t ≤ b.k := by
        by_contra hlt
        exact hv_free (hno b.k (by omega) hv_alt)
      obtain ⟨N, hN, hmate_aug⟩ := hkPhase_spec hadj hM hb_spec.exact
      have hM' : IsMatching G (mateMatching (hkPhase G adj mate b.dist b.k)) :=
        hmate_aug ▸ hN.isMatching_augment hM
      have hno' : NoShortAug G (mateMatching (hkPhase G adj mate b.dist b.k)) (t + 1) := by
        have hno_bk := hN.noShortAug_augment hb_spec.noShort
        rw [← hmate_aug] at hno_bk
        exact hno_bk.mono (by omega)
      have hrec := ih (t + 1) (hkPhase G adj mate b.dist b.k) hM' hno'
      refine ⟨hrec.1, fun M' hM'' => ?_⟩
      have hring : t + (fuel + 1) = (t + 1) + fuel := by omega
      simpa only [hring] using hrec.2 M' hM''
    · have hf_false : b.found = false := Bool.eq_false_iff.mpr hf
      rw [ite_eq_right hf]
      have hbf := hb_spec.found_false hf_false
      have hmax : IsMaxMatching G (mateMatching mate) :=
        (isMaxMatching_isMinVertexCover_of_stable hM hbf.1 hbf.2.1).1
      refine ⟨hM, fun M' hM' => ?_⟩
      have hle : M'.card ≤ (mateMatching mate).card := hmax.2 M' hM'
      nlinarith

/-- Running at most `K` phases of Hopcroft–Karp from the empty matching produces a matching `M₀`
satisfying `K * |M'| ≤ (K + 1) * |M₀|` for every matching `M'` of `G`. -/
theorem truncated_hk_approx {m r : ℕ} {G : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} (hadj : BipAdjValid G adj) (K : ℕ) :
    let res := hkLoop G adj K 0 (Vector.replicate r none)
    IsMatching G (mateMatching res.mate) ∧
      ∀ M' : Finset (Fin m × Fin r), IsMatching G M' →
        K * M'.card ≤ (K + 1) * (mateMatching res.mate).card := by
  have hM0 : IsMatching G (mateMatching (Vector.replicate r (none : Option (Fin m)))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; simp [mateMatching] at he
    · intro u v₁ v₂ h₁; simp [mateMatching] at h₁
    · intro u₁ u₂ v h₁; simp [mateMatching] at h₁
  have hno0 : NoShortAug G (mateMatching (Vector.replicate r (none : Option (Fin m)))) 0 :=
    fun j hj => absurd hj (Nat.not_lt_zero j)
  simpa only [Nat.zero_add] using hkLoop_truncated_approx hadj K 0 _ hM0 hno0

private theorem exists_matching_split_old {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G₀ G_curr : L × R → Bool} {M' : Finset (L × R)}
    (hM' : IsMatching G_curr M') :
    ∃ M_old : Finset (L × R), IsMatching G₀ M_old ∧
      M'.card ≤ M_old.card + (edgeSet G_curr \ edgeSet G₀).card := by
  refine ⟨M'.filter fun e => G₀ e = true, ?_, ?_⟩
  · refine ⟨fun e he => (Finset.mem_filter.mp he).2, ?_, ?_⟩
    · intro u v₁ v₂ h₁ h₂
      exact hM'.2.1 u v₁ v₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
    · intro u₁ u₂ v h₁ h₂
      exact hM'.2.2 u₁ u₂ v (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  · have hsplit : M'.card =
        (M'.filter fun e => G₀ e = true).card + (M'.filter fun e => G₀ e ≠ true).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hnew : (M'.filter fun e => G₀ e ≠ true).card ≤ (edgeSet G_curr \ edgeSet G₀).card := by
      refine Finset.card_le_card fun e he => ?_
      have ⟨heM', hnotG₀⟩ := Finset.mem_filter.mp he
      simp only [Finset.mem_sdiff, edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hM'.1 e heM', hnotG₀⟩
    omega

/-- Lazy epoch preservation lemma (Gupta–Peng periodic-epoch framework): if `M₀` satisfies
`A * |M'| ≤ B * |M₀|` for all matchings `M'` of `G₀`, and at most `d ≤ |M₀| / R` (`R ≥ 2`) edge
updates occur so `|M₀| ≤ |M_curr| + d` and `|E(G_curr) \ E(G₀)| ≤ d`, then every matching `M'` of
`G_curr` satisfies `A * (R - 1) * |M'| ≤ (R * B + A) * |M_curr|`. -/
theorem epoch_approx_preserved {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G₀ G_curr : L × R → Bool} {M₀ M_curr : Finset (L × R)} {A B epochR d : ℕ}
    (hR : 2 ≤ epochR)
    (hd_le : d * epochR ≤ M₀.card)
    (hM_loss : M₀.card ≤ M_curr.card + d)
    (hG_add : (edgeSet G_curr \ edgeSet G₀).card ≤ d)
    (hEpoch0 : ∀ M' : Finset (L × R), IsMatching G₀ M' → A * M'.card ≤ B * M₀.card)
    {M' : Finset (L × R)} (hM' : IsMatching G_curr M') :
    A * (epochR - 1) * M'.card ≤ (epochR * B + A) * M_curr.card := by
  obtain ⟨M'_old, hM'_old, hsplit⟩ := exists_matching_split_old (G₀ := G₀) hM'
  have hM'_le : M'.card ≤ M'_old.card + d := hsplit.trans (Nat.add_le_add_left hG_add _)
  have hA_old : A * M'_old.card ≤ B * M₀.card := hEpoch0 M'_old hM'_old
  have hM0_curr : (epochR - 1) * M₀.card ≤ epochR * M_curr.card := by
    have h1 : epochR * M₀.card ≤ epochR * M_curr.card + epochR * d := by nlinarith
    have h2 : (epochR - 1) * M₀.card + M₀.card = epochR * M₀.card := by
      cases epochR with
      | zero => omega
      | succ r => simp [Nat.succ_mul]
    nlinarith
  have hRpos : 0 < epochR := by omega
  apply Nat.le_of_mul_le_mul_left _ hRpos
  have hstep1 : epochR * (A * (epochR - 1) * M'.card) ≤
      epochR * (epochR - 1) * (A * M'_old.card) + A * (epochR - 1) * (d * epochR) := by
    have : A * (epochR - 1) * M'.card ≤ A * (epochR - 1) * (M'_old.card + d) :=
      Nat.mul_le_mul_left _ hM'_le
    have : epochR * (A * (epochR - 1) * M'.card) ≤
        epochR * (A * (epochR - 1) * (M'_old.card + d)) :=
      Nat.mul_le_mul_left _ this
    nlinarith
  have hstep2 : epochR * (epochR - 1) * (A * M'_old.card) + A * (epochR - 1) * (d * epochR) ≤
      (epochR * B + A) * ((epochR - 1) * M₀.card) := by
    have h1 : epochR * (epochR - 1) * (A * M'_old.card) ≤
        epochR * (epochR - 1) * (B * M₀.card) := Nat.mul_le_mul_left _ hA_old
    have h2 : A * (epochR - 1) * (d * epochR) ≤ A * (epochR - 1) * M₀.card :=
      Nat.mul_le_mul_left _ hd_le
    nlinarith
  have hstep3 : (epochR * B + A) * ((epochR - 1) * M₀.card) ≤
      epochR * ((epochR * B + A) * M_curr.card) := by
    have := Nat.mul_le_mul_left (epochR * B + A) hM0_curr
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

/-! ## Section 2: Parameters, Specification, and Balanced Regime -/

/-- Integer parameters for the deterministic lazy-scan EDCS dynamic bipartite matching structure. -/
structure Params where
  /-- Number of left vertices. -/
  nL : ℕ
  /-- Number of right vertices. -/
  nR : ℕ
  /-- Maximum simultaneous edge capacity (handle pool size). -/
  maxEdges : ℕ
  /-- Upper degree-sum threshold `β` of the EDCS. -/
  beta : ℕ
  /-- Scan addition threshold `β_scan` (`2γ + 1 ≤ β_scan < β`). -/
  betaScan : ℕ
  /-- Lazy-scan slack `γ ≥ 1`. -/
  gamma : ℕ
  /-- Truncated Hopcroft–Karp phase count `K ≥ 1`. -/
  phasesK : ℕ
  /-- Lazy epoch divisor `R ≥ 2` (epoch length `⌊|M₀| / R⌋`). -/
  epochR : ℕ
  /-- `β_scan ≥ 2γ + 1` ensures `β⁻ = β_scan - 2γ ≥ 1`. -/
  hBetaScan : 2 * gamma + 1 ≤ betaScan
  /-- `β ≥ β_scan + 1` ensures positive potential gap `β - β_scan ≥ 1`. -/
  hBeta : betaScan + 1 ≤ beta
  /-- Positive lazy-scan slack `γ ≥ 1`. -/
  hGamma : 1 ≤ gamma
  /-- At least one Hopcroft–Karp phase. -/
  hK : 1 ≤ phasesK
  /-- Epoch divisor at least `2`. -/
  hR : 2 ≤ epochR

namespace Params

/-- Lower EDCS degree-sum threshold `β⁻ := β_scan - 2γ ≥ 1`. -/
@[expose] def betaLo (P : Params) : ℕ := P.betaScan - 2 * P.gamma

/-- Potential decrease per internal EDCS edge flip `δ_gap := β - β_scan ≥ 1`. -/
@[expose] def deltaGap (P : Params) : ℕ := P.beta - P.betaScan

/-- Upper bound `Δ := max nL nR` on simple-graph vertex degree. -/
@[expose] def maxSide (P : Params) : ℕ := max P.nL P.nR

/-- `P.betaLo` is strictly positive (`1 ≤ P.betaLo`). -/
theorem betaLo_pos (P : Params) : 1 ≤ P.betaLo := by
  have := P.hBetaScan; unfold betaLo; omega

/-- Lower EDCS threshold `P.betaLo` is at most upper threshold `P.beta`. -/
theorem betaLo_le_beta (P : Params) : P.betaLo ≤ P.beta := by
  have := P.hBeta; have := P.hBetaScan; unfold betaLo; omega

/-- Potential decrease gap `P.deltaGap` is strictly positive (`1 ≤ P.deltaGap`). -/
theorem deltaGap_pos (P : Params) : 1 ≤ P.deltaGap := by
  have := P.hBeta; unfold deltaGap; omega

/-- Numerator coefficient of the exact lazy-epoch EDCS matching approximation inequality. -/
@[expose] def approxNum (P : Params) : ℕ :=
  2 * P.phasesK * P.betaLo * (P.epochR - 1)

/-- Denominator coefficient of the exact lazy-epoch EDCS matching approximation inequality. -/
@[expose] def approxDen (P : Params) : ℕ :=
  P.epochR * ((P.phasesK + 1) * (2 * P.beta + P.betaLo)) + 2 * P.phasesK * P.betaLo

/-- Static memory block size in words (`O(nL + nR + maxEdges + (nL + nR) * betaScan)`). -/
@[expose] def space (P : Params) : ℕ :=
  64 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
    2 * P.nL * P.betaScan + P.nR * P.betaScan + 16

/-- Word-width envelope sufficient for all addresses, parameters, indices, and Hopcroft–Karp
scratch values during execution at base address `base`. -/
@[expose] def wordBound (P : Params) (base : ℕ) : ℕ :=
  base + P.space + 2 * P.beta + P.phasesK + P.epochR + 16

/-- Overfull-scan budget per popped vertex in `overfullStackL/R`. -/
@[expose] def cOv (P : Params) : ℕ := 80 * P.betaScan + 90

/-- Full `G`-incident-list scan cost per lazy rescan (`O(Δ)`). -/
@[expose] def cScFull (P : Params) : ℕ := 60 * P.maxSide + 100

/-- Per-unit scan potential coefficient `C_sc = ⌈(cScFull + 80) / (γ + 1)⌉ + 1`. -/
@[expose] def cSc (P : Params) : ℕ := (P.cScFull + 80 + P.gamma) / (P.gamma + 1) + 1

/-- EDCS flip potential multiplier `K_flip`. -/
@[expose] def kFlip (P : Params) : ℕ :=
  (max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap + 1

/-- Coarse EDCS ratio multiplier `(2β + 2β⁻) / β⁻ + 1` bounding `μ(G₀) / |M₀|`. -/
@[expose] def ratioFactor (P : Params) : ℕ := (2 * P.beta + 2 * P.betaLo) / P.betaLo + 1

/-- Per-update epoch potential deposit `C_epoch`. -/
@[expose] def cEpoch (P : Params) : ℕ :=
  40 * P.epochR + (260 * P.phasesK + 300) * P.beta * (P.ratioFactor * P.epochR + 1) +
    64 * P.phasesK + 300

/-- Amortized Word-RAM instruction budget for `insertEdge`. -/
@[expose] def insertCharge (P : Params) : ℕ :=
  P.kFlip * (P.beta + P.betaScan) + 2 * P.cOv + P.cEpoch + 400

/-- Amortized Word-RAM instruction budget for `deleteEdge`. -/
@[expose] def deleteCharge (P : Params) : ℕ :=
  2 * P.cSc + 160 + P.cEpoch + 500

end Params

/-- Balanced parameter instantiation for target precision `ε = 1 / invEps` (`invEps ≥ 1`):
sets `γ = max 1 (⌊√Δ⌋ / invEps)`, `β⁻ = 8 * invEps * γ`, `β_scan = β⁻ + 2γ`, `β = β⁻ + 4γ`,
`K = 16 * invEps`, `R = 16 * invEps`. -/
@[expose] def balancedParams (nL nR maxEdges invEps : ℕ) (hEps : 1 ≤ invEps) : Params where
  nL := nL
  nR := nR
  maxEdges := maxEdges
  gamma := max 1 (Nat.sqrt (max nL nR) / invEps)
  betaScan := 8 * invEps * max 1 (Nat.sqrt (max nL nR) / invEps) +
    2 * max 1 (Nat.sqrt (max nL nR) / invEps)
  beta := 8 * invEps * max 1 (Nat.sqrt (max nL nR) / invEps) +
    4 * max 1 (Nat.sqrt (max nL nR) / invEps)
  phasesK := 16 * invEps
  epochR := 16 * invEps
  hBetaScan := by
    have hg : 1 ≤ max 1 (Nat.sqrt (max nL nR) / invEps) := le_max_left _ _
    nlinarith
  hBeta := by
    have hg : 1 ≤ max 1 (Nat.sqrt (max nL nR) / invEps) := le_max_left _ _
    omega
  hGamma := le_max_left _ _
  hK := by omega
  hR := by omega

/-- `balancedParams` achieves the exact `(3/2 + 1 / invEps)` matching approximation ratio:
`2 * invEps * |M'| ≤ (3 * invEps + 2) * |M|` whenever `approxNum * |M'| ≤ approxDen * |M|`. -/
theorem balancedParams_approx {nL nR maxEdges invEps : ℕ} (hEps : 1 ≤ invEps)
    {mCard optCard : ℕ}
    (happrox : (balancedParams nL nR maxEdges invEps hEps).approxNum * optCard ≤
      (balancedParams nL nR maxEdges invEps hEps).approxDen * mCard) :
    2 * invEps * optCard ≤ (3 * invEps + 2) * mCard := by
  set P := balancedParams nL nR maxEdges invEps hEps
  set g := max 1 (Nat.sqrt (max nL nR) / invEps)
  have hg : 1 ≤ g := le_max_left _ _
  have hblo : P.betaLo = 8 * invEps * g := by
    change (8 * invEps * g + 2 * g) - 2 * g = 8 * invEps * g
    omega
  have hnum : P.approxNum = 2 * (16 * invEps) * (8 * invEps * g) * (16 * invEps - 1) := by
    unfold Params.approxNum; rw [hblo]; rfl
  have hden : P.approxDen =
      (16 * invEps) * ((16 * invEps + 1) * (2 * (8 * invEps * g + 4 * g) + 8 * invEps * g)) +
      2 * (16 * invEps) * (8 * invEps * g) := by
    unfold Params.approxDen; rw [hblo]; rfl
  have hnum_pos : 0 < P.approxNum := by
    rw [hnum]
    have : 1 ≤ 16 * invEps - 1 := by omega
    positivity
  -- Show `2 * invEps * approxDen ≤ (3 * invEps + 2) * approxNum`.
  have hratio : 2 * invEps * P.approxDen ≤ (3 * invEps + 2) * P.approxNum := by
    rw [hnum, hden]
    obtain ⟨e, rfl⟩ : ∃ e, invEps = e + 1 := ⟨invEps - 1, by omega⟩
    have h16 : 16 * (e + 1) - 1 = 16 * e + 15 := by omega
    rw [h16]
    have hdiff : (3 * (e + 1) + 2) * (2 * (16 * (e + 1)) * (8 * (e + 1) * g) * (16 * e + 15)) =
        2 * (e + 1) * ((16 * (e + 1)) * ((16 * (e + 1) + 1) *
          (2 * (8 * (e + 1) * g + 4 * g) + 8 * (e + 1) * g)) +
          2 * (16 * (e + 1)) * (8 * (e + 1) * g)) +
        (2048 * e + 1280) * (e + 1) ^ 2 * g := by ring
    omega
  apply Nat.le_of_mul_le_mul_right _ hnum_pos
  calc 2 * invEps * optCard * P.approxNum
      = 2 * invEps * (P.approxNum * optCard) := by ring
    _ ≤ 2 * invEps * (P.approxDen * mCard) := Nat.mul_le_mul_left _ happrox
    _ = (2 * invEps * P.approxDen) * mCard := by ring
    _ ≤ ((3 * invEps + 2) * P.approxNum) * mCard := Nat.mul_le_mul_right _ hratio
    _ = (3 * invEps + 2) * mCard * P.approxNum := by ring

/-- In the standard asymptotic regime `invEps ≤ √(max nL nR)` (i.e. `√Δ ≥ 1/ε`), both
`insertCharge` and `deleteCharge` of `balancedParams` are bounded by
`O(invEps^2 * √(max nL nR))`. -/
theorem balancedParams_charge_le {nL nR maxEdges invEps : ℕ}
    (hEps : 1 ≤ invEps) (hSqrt : invEps ≤ Nat.sqrt (max nL nR)) :
    let P := balancedParams nL nR maxEdges invEps hEps
    P.insertCharge ≤ 6000000 * invEps ^ 2 * Nat.sqrt (max nL nR) ∧
    P.deleteCharge ≤ 6000000 * invEps ^ 2 * Nat.sqrt (max nL nR) := by
  intro P
  set s := Nat.sqrt (max nL nR)
  have hs_ge : 1 ≤ s := le_trans hEps hSqrt
  have hdiv_pos : 1 ≤ s / invEps := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hg_eq : P.gamma = s / invEps := Nat.max_eq_right hdiv_pos
  have hg_pos : 1 ≤ P.gamma := P.hGamma
  have hg_le : P.gamma * invEps ≤ s := by
    rw [hg_eq]; exact Nat.div_mul_le_self s invEps
  have hs_le_2g : s ≤ 2 * P.gamma * invEps := by
    have hlt := Nat.lt_div_mul_add (a := s) (b := invEps) (by omega)
    rw [← hg_eq] at hlt
    nlinarith
  have hmax_le : P.maxSide ≤ 4 * s ^ 2 := by
    change max nL nR ≤ 4 * s ^ 2
    have hlt : max nL nR < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (max nL nR)
    nlinarith
  have hbeta_le : P.beta ≤ 12 * s := by
    change 8 * invEps * P.gamma + 4 * P.gamma ≤ 12 * s
    nlinarith
  have hbetaScan_le : P.betaScan ≤ 10 * s := by
    change 8 * invEps * P.gamma + 2 * P.gamma ≤ 10 * s
    nlinarith
  have hblo_eq : P.betaLo = 8 * invEps * P.gamma := by
    change (8 * invEps * P.gamma + 2 * P.gamma) - 2 * P.gamma = 8 * invEps * P.gamma; omega
  have hdg_eq : P.deltaGap = 2 * P.gamma := by
    change (8 * invEps * P.gamma + 4 * P.gamma) - (8 * invEps * P.gamma + 2 * P.gamma) =
      2 * P.gamma
    omega
  have hcOv_le : P.cOv ≤ 890 * s := by
    unfold Params.cOv; nlinarith
  have hcScFull_le : P.cScFull ≤ 340 * s ^ 2 := by
    unfold Params.cScFull; nlinarith
  have hcSc_le : P.cSc ≤ 690 * (invEps * s) := by
    unfold Params.cSc
    have h1 : 340 * s ^ 2 ≤ 680 * (invEps * s) * P.gamma := by
      have : s ^ 2 ≤ 2 * (invEps * s) * P.gamma := by nlinarith
      nlinarith
    have hnum_le : P.cScFull + 80 + P.gamma ≤ (689 * (invEps * s)) * (P.gamma + 1) := by
      have : P.gamma ≤ s := by nlinarith
      nlinarith
    have hdiv_le : (P.cScFull + 80 + P.gamma) / (P.gamma + 1) ≤ 689 * (invEps * s) :=
      Nat.div_le_of_le_mul (by nlinarith)
    have hes_pos : 1 ≤ invEps * s := Nat.mul_pos hEps hs_ge
    omega
  have hkFlip_le : P.kFlip ≤ 2200 * invEps ^ 2 := by
    unfold Params.kFlip
    rw [hdg_eq]
    have hmax_bound : max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) ≤ 2100 * (invEps * s) := by
      have hs_es : s ≤ invEps * s := Nat.le_mul_of_pos_left s (by omega)
      have hes_pos : 1 ≤ invEps * s := Nat.mul_pos (by omega) (by omega)
      refine max_le (by omega) (by omega)
    have h1 : 2100 * (invEps * s) ≤ 2100 * invEps * (2 * P.gamma * invEps) := by
      have := Nat.mul_le_mul_left (2100 * invEps) hs_le_2g
      have hr : 2100 * (invEps * s) = 2100 * invEps * s := by ring
      omega
    have h2 : 2100 * invEps * (2 * P.gamma * invEps) = 2100 * invEps ^ 2 * (2 * P.gamma) := by
      ring
    have he2_pos : 1 ≤ invEps ^ 2 := Nat.one_le_pow 2 invEps (by omega)
    have h2g_le : 2 * P.gamma ≤ 99 * invEps ^ 2 * (2 * P.gamma) := by
      have h99 : 1 ≤ 99 * invEps ^ 2 := by omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 * P.gamma) h99
    have hnum_le : max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + 2 * P.gamma - 1 ≤
        (2 * P.gamma) * (2199 * invEps ^ 2) := by
      have hr : (2 * P.gamma) * (2199 * invEps ^ 2) =
          2100 * invEps ^ 2 * (2 * P.gamma) + 99 * invEps ^ 2 * (2 * P.gamma) := by ring
      omega
    have hdiv_le : (max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + 2 * P.gamma - 1) /
        (2 * P.gamma) ≤ 2199 * invEps ^ 2 :=
      Nat.div_le_of_le_mul hnum_le
    omega
  have hrf_le : P.ratioFactor ≤ 6 := by
    unfold Params.ratioFactor
    have h2b_le : 2 * P.beta + 2 * P.betaLo ≤ 5 * P.betaLo := by
      rw [hblo_eq]
      change 2 * (8 * invEps * P.gamma + 4 * P.gamma) + 2 * (8 * invEps * P.gamma) ≤
        5 * (8 * invEps * P.gamma)
      have hge : 8 * P.gamma ≤ 8 * invEps * P.gamma :=
        Nat.mul_le_mul_right P.gamma (by omega)
      omega
    have hdiv_le : (2 * P.beta + 2 * P.betaLo) / P.betaLo ≤ 5 := by
      apply Nat.div_le_of_le_mul
      have h5 : P.betaLo * 5 = 5 * P.betaLo := by ring
      omega
    omega
  have hcEpoch_le : P.cEpoch ≤ 5500000 * (invEps ^ 2 * s) := by
    unfold Params.cEpoch
    have hK : P.phasesK = 16 * invEps := rfl
    have hR : P.epochR = 16 * invEps := rfl
    rw [hK, hR]
    have hrfR : P.ratioFactor * (16 * invEps) + 1 ≤ 97 * invEps := by
      have := Nat.mul_le_mul_right (16 * invEps) hrf_le
      omega
    have hterm : (260 * (16 * invEps) + 300) * P.beta * (P.ratioFactor * (16 * invEps) + 1) ≤
        4460 * invEps * (12 * s) * (97 * invEps) := by
      have h1 : 260 * (16 * invEps) + 300 ≤ 4460 * invEps := by omega
      have h2 := Nat.mul_le_mul h1 hbeta_le
      exact Nat.mul_le_mul h2 hrfR
    have hprod : 4460 * invEps * (12 * s) * (97 * invEps) = 5191440 * (invEps ^ 2 * s) := by ring
    have he2_pos : 1 ≤ invEps ^ 2 := Nat.one_le_pow 2 invEps (by omega)
    have h1 : 1 ≤ invEps ^ 2 * s := Nat.mul_pos he2_pos hs_ge
    have h2 : invEps ≤ invEps ^ 2 * s := by
      have : invEps * 1 ≤ invEps * (invEps * s) :=
        Nat.mul_le_mul_left invEps (Nat.mul_pos hEps hs_ge)
      have hr : invEps * (invEps * s) = invEps ^ 2 * s := by ring
      omega
    omega
  have he2_pos : 1 ≤ invEps ^ 2 := Nat.one_le_pow 2 invEps (by omega)
  have hunit : 1 ≤ invEps ^ 2 * s := Nat.mul_pos he2_pos hs_ge
  have hs_le_es : s ≤ invEps ^ 2 * s := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right s he2_pos
  have hes_le_e2s : invEps * s ≤ invEps ^ 2 * s := by
    have : invEps ≤ invEps ^ 2 := by
      simpa only [sq, Nat.mul_one] using Nat.mul_le_mul_left invEps hEps
    exact Nat.mul_le_mul_right s this
  constructor
  · unfold Params.insertCharge
    have h1 : P.kFlip * (P.beta + P.betaScan) ≤ (2200 * invEps ^ 2) * (22 * s) :=
      Nat.mul_le_mul hkFlip_le (by omega)
    have h2 : (2200 * invEps ^ 2) * (22 * s) = 48400 * (invEps ^ 2 * s) := by ring
    have h3 : 6000000 * invEps ^ 2 * s = 6000000 * (invEps ^ 2 * s) := by ring
    omega
  · unfold Params.deleteCharge
    have h3 : 6000000 * invEps ^ 2 * s = 6000000 * (invEps ^ 2 * s) := by ring
    omega

/-! ## Section 3: Relational State-Transition Specification -/

/-- Relational abstract state for dynamic approximate bipartite matching: simple bipartite graph
`graph`, handle allocation map `handleEdge`, and a certified matching `matching ⊆ graph` meeting
the exact lazy-epoch EDCS approximation bound. -/
structure AbstractState (P : Params) where
  /-- Simple bipartite graph adjacency indicator. -/
  graph : Fin P.nL × Fin P.nR → Bool
  /-- Active edge handles (`some (u, v)` if handle is allocated, `none` if free). -/
  handleEdge : Fin P.maxEdges → Option (Fin P.nL × Fin P.nR)
  /-- Currently maintained matching. -/
  matching : Finset (Fin P.nL × Fin P.nR)
  /-- `matching` is a valid matching in `graph`. -/
  isMatching : IsMatching graph matching
  /-- Exact `(3/2 + ε)`-EDCS lazy-epoch approximation guarantee against every matching of
  `graph`. -/
  approx_bound : ∀ M' : Finset (Fin P.nL × Fin P.nR),
    IsMatching graph M' →
    P.approxNum * M'.card ≤ P.approxDen * matching.card

/-- Empty initial abstract state (zero edges, all handles free, empty matching). -/
@[expose] def initState (P : Params) : AbstractState P where
  graph := fun _ => false
  handleEdge := fun _ => none
  matching := ∅
  isMatching := ⟨fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  approx_bound := fun M' hM' => by
    have h0 : M' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      have := hM'.1 e he; simp at this
    rw [h0]; simp

/-- Operations supported by the dynamic approximate bipartite matching structure. -/
inductive Op (P : Params) where
  /-- Insert non-present edge `(u, v)` and return its allocated edge handle. -/
  | insertEdge (u : Fin P.nL) (v : Fin P.nR)
  /-- Delete the alive edge at handle `h`. -/
  | deleteEdge (h : Fin P.maxEdges)
  /-- Query the cardinality of the maintained matching (target charge `18`). -/
  | queryCard
  /-- Query the current matched partner of left vertex `u` (target charge `18`). -/
  | queryPartner (u : Fin P.nL)

/-- Canonical `ResultType` of each dynamic matching operation. -/
@[expose] def opResultType (P : Params) : Op P → ResultType
  | .insertEdge _ _ => .fin P.maxEdges
  | .deleteEdge _ => .unit
  | .queryCard => .nat
  | .queryPartner _ => .option (.fin P.nR)

/-- Dependent result type of each dynamic matching operation. -/
abbrev Op.Result (P : Params) : Op P → Type
  | .insertEdge _ _ => Fin P.maxEdges
  | .deleteEdge _ => PUnit
  | .queryCard => ℕ
  | .queryPartner _ => Option (Fin P.nR)

/-- `Op.Result P o` agrees definitionally with `(opResultType P o).Value`. -/
theorem opResultType_eq (P : Params) (o : Op P) :
    Op.Result P o = (opResultType P o).Value := by
  cases o <;> rfl

/-- Relational state-transition specification of dynamic `(3/2 + ε)`-approximate bipartite matching.
Queries return the exact cardinality / partner of the maintained matching; updates faithfully
update `graph` and `handleEdge` and may maintain any matching satisfying `AbstractState.isMatching`
and `AbstractState.approx_bound`. -/
@[expose] def spec (P : Params) : StateTransitionSpec where
  State := AbstractState P
  Op := Op P
  Result := Op.Result P
  valid s o :=
    match o with
    | .insertEdge u v => s.graph (u, v) = false ∧ ∃ h : Fin P.maxEdges, s.handleEdge h = none
    | .deleteEdge h => ∃ e, s.handleEdge h = some e
    | .queryCard => True
    | .queryPartner _ => True
  step s o s' a :=
    match o, a with
    | .insertEdge u v, h =>
      s.handleEdge h = none ∧
      s'.handleEdge = Function.update s.handleEdge h (some (u, v)) ∧
      s'.graph = Function.update s.graph (u, v) true
    | .deleteEdge h, _ =>
      ∃ e, s.handleEdge h = some e ∧
        s'.handleEdge = Function.update s.handleEdge h none ∧
        s'.graph = Function.update s.graph e false
    | .queryCard, c => s' = s ∧ c = s.matching.card
    | .queryPartner u, res =>
      s' = s ∧
        match res with
        | none => ∀ v, (u, v) ∉ s.matching
        | some v => (u, v) ∈ s.matching

/-- Target amortized Word-RAM charge budget for `spec P` (certified on the `Basis.standard`
implementation in `EDCS.Maintenance` and `EDCS`). -/
@[expose] def charge (P : Params) : AbstractState P → Op P → ℕ
  | _, .insertEdge _ _ => P.insertCharge
  | _, .deleteEdge _ => P.deleteCharge
  | _, .queryCard => 18
  | _, .queryPartner _ => 18

/-! ## Section 4: Word-RAM Layout, Invariants, and Initialization/Handle-Pool Subroutines -/

/-- Register count for the EDCS Word-RAM subroutine (`0..33` reserved for Hopcroft–Karp,
`34..47` for persistent base/frontier, I/O, and control). -/
abbrev rEDCS : ℕ := 48

/-- Parameter vector passed to `initFresh` / `initClear` in registers `0..7`. -/
@[expose] def encodeParams (P : Params) : Fin 8 → ℕ :=
  ![P.nL, P.nR, P.maxEdges, P.beta, P.betaScan, P.gamma, P.phasesK, P.epochR]

/-! ### Section 4.1: Registers, Header Layout, and Array Offsets -/

private abbrev rP0 : Fin 48 := 0
private abbrev rP1 : Fin 48 := 1
private abbrev rP2 : Fin 48 := 2
private abbrev rP3 : Fin 48 := 3
private abbrev rP4 : Fin 48 := 4
private abbrev rP5 : Fin 48 := 5
private abbrev rP6 : Fin 48 := 6
private abbrev rP7 : Fin 48 := 7

/-- Edge-handle working register (`8`). -/
abbrev rH : Fin 48 := 8
/-- Left-endpoint working register (`9`). -/
abbrev rU : Fin 48 := 9
/-- Right-endpoint working register (`10`). -/
abbrev rV : Fin 48 := 10
private abbrev rIdx : Fin 48 := 11
private abbrev rLim : Fin 48 := 12
/-- Memory pointer working register (`13`). -/
abbrev rPtr : Fin 48 := 13
/-- Primary scratch value register (`15`). -/
abbrev rVal : Fin 48 := 15
/-- Secondary scratch value register (`16`). -/
abbrev rVal2 : Fin 48 := 16
/-- Tertiary scratch value register (`17`). -/
abbrev rVal3 : Fin 48 := 17
/-- Quaternary scratch value register (`18`), used by `EDCS.Maintenance`. -/
abbrev rVal4 : Fin 48 := 18
private abbrev rBeta : Fin 48 := 19
/-- Register caching `betaScan` (`20`), used by `EDCS.Maintenance` and `EDCS`. -/
abbrev rBetaScan : Fin 48 := 20
/-- Register caching `gamma` (`21`), used by `EDCS.Maintenance` and `EDCS`. -/
abbrev rGamma : Fin 48 := 21
private abbrev rWork : Fin 48 := 22
private abbrev rEdge : Fin 48 := 23
private abbrev rNext : Fin 48 := 24
/-- Scratch register (`25`), used by `EDCS.Maintenance`. -/
abbrev rTmp1 : Fin 48 := 25
private abbrev rTmp2 : Fin 48 := 26
private abbrev rTmp4 : Fin 48 := 28
private abbrev rTmp5 : Fin 48 := 29
private abbrev rTmp6 : Fin 48 := 30
private abbrev rTmp7 : Fin 48 := 31
private abbrev rTmp8 : Fin 48 := 32
private abbrev rTmp9 : Fin 48 := 33

/-- Persistent base-address register (`34`). -/
abbrev rBase : Fin 48 := 34
/-- Persistent memory-frontier register (`35`). -/
abbrev rFrontier : Fin 48 := 35
private abbrev rTag : Fin 48 := 36
private abbrev rArg0 : Fin 48 := 37
private abbrev rArg1 : Fin 48 := 38
private abbrev rOut0 : Fin 48 := 39
private abbrev rOut1 : Fin 48 := 40
private abbrev rCur : Fin 48 := 41
/-- Constant-`0` register (`42`). -/
abbrev rZero : Fin 48 := 42
/-- Constant-`1` register (`43`). -/
abbrev rOne : Fin 48 := 43
private abbrev rPhaseIdx : Fin 48 := 44
private abbrev rPhaseLim : Fin 48 := 45

private def hkMap : Fin 34 → Fin 48 := Fin.castLE (by decide)
/-- Embedding of the 8 initialization parameter registers into `Fin 48`. -/
@[expose] def initParamMap : Fin 8 → Fin 48 := Fin.castLE (by decide)

private theorem hkMap_injective : Function.Injective hkMap := by
  intro a b h
  exact Fin.ext (by simpa [hkMap] using congrArg Fin.val h)

private theorem hkMap_lt (i : Fin 34) : (hkMap i).val < 34 := i.isLt

-- Header slot indices `0 .. 57`.
/-- Header slot `0`: left bipartition size `nL`. -/
abbrev sNL : ℕ := 0
/-- Header slot `1`: right bipartition size `nR`. -/
abbrev sNR : ℕ := 1
/-- Header slot `2`: handle capacity `maxEdges`. -/
abbrev sMaxE : ℕ := 2
/-- Header slot `3`: EDCS upper threshold `beta`. -/
abbrev sBeta : ℕ := 3
/-- Header slot `4`: EDCS scan threshold `betaScan`. -/
abbrev sBetaScan : ℕ := 4
/-- Header slot `5`: EDCS slack parameter `gamma`. -/
abbrev sGamma : ℕ := 5
/-- Header slot `6`: Hopcroft–Karp phase cap `phasesK`. -/
abbrev sPhasesK : ℕ := 6
/-- Header slot `7`: lazy-epoch divisor `epochR`. -/
abbrev sEpochR : ℕ := 7
/-- Header slot `8`: handle-pool bump watermark `bump`. -/
abbrev sBump : ℕ := 8
/-- Header slot `9`: handle-pool free-stack top `freeTop`. -/
abbrev sFreeTop : ℕ := 9
/-- Header slot `10`: alive graph edge count `numG`. -/
abbrev sNumG : ℕ := 10
/-- Header slot `11`: EDCS subgraph edge count `numH`. -/
abbrev sNumH : ℕ := 11
/-- Header slot `12`: active left-vertex count `actLCnt`. -/
abbrev sActLCnt : ℕ := 12
/-- Header slot `13`: active right-vertex count `actRCnt`. -/
abbrev sActRCnt : ℕ := 13
/-- Header slot `14`: left overflow-stack length `ovLLen`. -/
abbrev sOvLLen : ℕ := 14
/-- Header slot `15`: right overflow-stack length `ovRLen`. -/
abbrev sOvRLen : ℕ := 15
/-- Header slot `16`: left scan-stack length `scLLen`. -/
abbrev sScLLen : ℕ := 16
/-- Header slot `17`: right scan-stack length `scRLen`. -/
abbrev sScRLen : ℕ := 17
/-- Header slot `18`: maintained matching cardinality `matchCard`. -/
abbrev sMatchCard : ℕ := 18
/-- Header slot `19`: remaining updates before epoch rebuild `epochRem`. -/
abbrev sEpochRem : ℕ := 19
/-- Header slot `20`: initial epoch length `epochTau`. -/
abbrev sEpochTau : ℕ := 20

private abbrev pUEnd : ℕ := 21
private abbrev pVEnd : ℕ := 22
private abbrev pAlive : ℕ := 23
private abbrev pInH : ℕ := 24
private abbrev pPrevL : ℕ := 25
private abbrev pNextL : ℕ := 26
private abbrev pPrevR : ℕ := 27
private abbrev pNextR : ℕ := 28
private abbrev pPosHL : ℕ := 29
private abbrev pPosHR : ℕ := 30
private abbrev pInM : ℕ := 31
private abbrev pPosM : ℕ := 32
private abbrev pMatchEdges : ℕ := 33
private abbrev pFreeStack : ℕ := 34

private abbrev pHeadL : ℕ := 35
private abbrev pDegHL : ℕ := 36
private abbrev pScanDegL : ℕ := 37
private abbrev pActL : ℕ := 38
private abbrev pActLPos : ℕ := 39
private abbrev pMatchL : ℕ := 40
private abbrev pOvStackL : ℕ := 41
private abbrev pInOvL : ℕ := 42
private abbrev pScStackL : ℕ := 43
private abbrev pInScL : ℕ := 44

private abbrev pHeadR : ℕ := 45
private abbrev pDegHR : ℕ := 46
private abbrev pScanDegR : ℕ := 47
private abbrev pActR : ℕ := 48
private abbrev pActRPos : ℕ := 49
private abbrev pMatchR : ℕ := 50
private abbrev pOvStackR : ℕ := 51
private abbrev pInOvR : ℕ := 52
private abbrev pScStackR : ℕ := 53
private abbrev pInScR : ℕ := 54

private abbrev pAdjHL : ℕ := 55
private abbrev pAdjHR : ℕ := 56
private abbrev pHK : ℕ := 57

-- Array base addresses inside `[base, base + P.space)`.
/-- Base address of the edge left-endpoint array `uEnd[0..maxEdges)`. -/
@[expose] def aUEnd (_P : Params) (base : ℕ) : ℕ := base + 64
/-- Base address of the edge right-endpoint array `vEnd[0..maxEdges)`. -/
@[expose] def aVEnd (P : Params) (base : ℕ) : ℕ := base + 64 + P.maxEdges
/-- Base address of the edge-liveness flag array `alive[0..maxEdges)`. -/
@[expose] def aAlive (P : Params) (base : ℕ) : ℕ := base + 64 + 2 * P.maxEdges
/-- Base address of the EDCS-membership flag array `inH[0..maxEdges)`. -/
@[expose] def aInH (P : Params) (base : ℕ) : ℕ := base + 64 + 3 * P.maxEdges
/-- Base address of the left-adjacency doubly-linked `prevL[0..maxEdges)` array. -/
@[expose] def aPrevL (P : Params) (base : ℕ) : ℕ := base + 64 + 4 * P.maxEdges
/-- Base address of the left-adjacency doubly-linked `nextL[0..maxEdges)` array. -/
@[expose] def aNextL (P : Params) (base : ℕ) : ℕ := base + 64 + 5 * P.maxEdges
/-- Base address of the right-adjacency doubly-linked `prevR[0..maxEdges)` array. -/
@[expose] def aPrevR (P : Params) (base : ℕ) : ℕ := base + 64 + 6 * P.maxEdges
/-- Base address of the right-adjacency doubly-linked `nextR[0..maxEdges)` array. -/
@[expose] def aNextR (P : Params) (base : ℕ) : ℕ := base + 64 + 7 * P.maxEdges
/-- Base address of the handle-position array `posHL[0..maxEdges)` in `adjHL`. -/
@[expose] def aPosHL (P : Params) (base : ℕ) : ℕ := base + 64 + 8 * P.maxEdges
/-- Base address of the handle-position array `posHR[0..maxEdges)` in `adjHR`. -/
@[expose] def aPosHR (P : Params) (base : ℕ) : ℕ := base + 64 + 9 * P.maxEdges
/-- Base address of the matching-membership flag array `inM[0..maxEdges)`. -/
@[expose] def aInM (P : Params) (base : ℕ) : ℕ := base + 64 + 10 * P.maxEdges
/-- Base address of the matching-index array `posM[0..maxEdges)`. -/
@[expose] def aPosM (P : Params) (base : ℕ) : ℕ := base + 64 + 11 * P.maxEdges
/-- Base address of the packed matched-handle array `matchEdges[0..maxEdges)`. -/
@[expose] def aMatchEdges (P : Params) (base : ℕ) : ℕ := base + 64 + 12 * P.maxEdges
/-- Base address of the recycled-handle stack `freeStack[0..maxEdges)`. -/
@[expose] def aFreeStack (P : Params) (base : ℕ) : ℕ := base + 64 + 13 * P.maxEdges

/-- Start address of the 10 left-vertex arrays (`headL`..`inScL`). -/
@[expose] def aLeftBase (P : Params) (base : ℕ) : ℕ := base + 64 + 14 * P.maxEdges
/-- Base address of the left-adjacency list-head array `headL[0..nL)`. -/
@[expose] def aHeadL (P : Params) (base : ℕ) : ℕ := aLeftBase P base
/-- Base address of the left EDCS-degree array `degHL[0..nL)`. -/
@[expose] def aDegHL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + P.nL
/-- Base address of the left lazy-scan degree array `scanDegL[0..nL)`. -/
@[expose] def aScanDegL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 2 * P.nL
/-- Base address of the active left-vertex array `actL[0..nL)`. -/
@[expose] def aActL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 3 * P.nL
/-- Base address of the active left-vertex position array `actLPos[0..nL)`. -/
@[expose] def aActLPos (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 4 * P.nL
/-- Base address of the left matched-partner array `matchL[0..nL)` (`v + 1` or `0`). -/
@[expose] def aMatchL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 5 * P.nL
/-- Base address of the left overflow work stack `ovStackL[0..nL)`. -/
@[expose] def aOvStackL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 6 * P.nL
/-- Base address of the left overflow-stack membership flag array `inOvL[0..nL)`. -/
@[expose] def aInOvL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 7 * P.nL
/-- Base address of the left scan work stack `scStackL[0..nL)`. -/
@[expose] def aScStackL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 8 * P.nL
/-- Base address of the left scan-stack membership flag array `inScL[0..nL)`. -/
@[expose] def aInScL (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 9 * P.nL

/-- Start address of the 10 right-vertex arrays (`headR`..`inScR`). -/
@[expose] def aRightBase (P : Params) (base : ℕ) : ℕ := aLeftBase P base + 10 * P.nL
/-- Base address of the right-adjacency list-head array `headR[0..nR)`. -/
@[expose] def aHeadR (P : Params) (base : ℕ) : ℕ := aRightBase P base
/-- Base address of the right EDCS-degree array `degHR[0..nR)`. -/
@[expose] def aDegHR (P : Params) (base : ℕ) : ℕ := aRightBase P base + P.nR
/-- Base address of the right lazy-scan degree array `scanDegR[0..nR)`. -/
@[expose] def aScanDegR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 2 * P.nR
/-- Base address of the active right-vertex array `actR[0..nR)`. -/
@[expose] def aActR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 3 * P.nR
/-- Base address of the active right-vertex position array `actRPos[0..nR)`. -/
@[expose] def aActRPos (P : Params) (base : ℕ) : ℕ := aRightBase P base + 4 * P.nR
/-- Base address of the right matched-partner array `matchR[0..nR)` (`u + 1` or `0`). -/
@[expose] def aMatchR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 5 * P.nR
/-- Base address of the right overflow work stack `ovStackR[0..nR)`. -/
@[expose] def aOvStackR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 6 * P.nR
/-- Base address of the right overflow-stack membership flag array `inOvR[0..nR)`. -/
@[expose] def aInOvR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 7 * P.nR
/-- Base address of the right scan work stack `scStackR[0..nR)`. -/
@[expose] def aScStackR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 8 * P.nR
/-- Base address of the right scan-stack membership flag array `inScR[0..nR)`. -/
@[expose] def aInScR (P : Params) (base : ℕ) : ℕ := aRightBase P base + 9 * P.nR

/-- Base address of the left EDCS packed-adjacency matrix `adjHL[0..nL * betaScan)`. -/
@[expose] def aAdjHL (P : Params) (base : ℕ) : ℕ := aRightBase P base + 10 * P.nR
/-- Base address of the right EDCS packed-adjacency matrix `adjHR[0..nR * betaScan)`. -/
@[expose] def aAdjHR (P : Params) (base : ℕ) : ℕ := aAdjHL P base + P.nL * P.betaScan
/-- Base address of the Hopcroft–Karp scratch region `hk[0..hkSpace)`. -/
@[expose] def aHK (P : Params) (base : ℕ) : ℕ := aAdjHR P base + P.nR * P.betaScan

private theorem aHK_end_eq (P : Params) (base : ℕ) :
    aHK P base + 7 * P.nL + 5 * P.nR + P.nL * P.betaScan + 16 = base + P.space := by
  simp only [aHK, aAdjHR, aAdjHL, aRightBase, aLeftBase, Params.space]
  ring

/-- Lookup table mapping header slot `21..57` to its concrete array base address. -/
@[expose] def ptrSlotVal (P : Params) (base : ℕ) : ℕ → ℕ
  | 21 => aUEnd P base
  | 22 => aVEnd P base
  | 23 => aAlive P base
  | 24 => aInH P base
  | 25 => aPrevL P base
  | 26 => aNextL P base
  | 27 => aPrevR P base
  | 28 => aNextR P base
  | 29 => aPosHL P base
  | 30 => aPosHR P base
  | 31 => aInM P base
  | 32 => aPosM P base
  | 33 => aMatchEdges P base
  | 34 => aFreeStack P base
  | 35 => aHeadL P base
  | 36 => aDegHL P base
  | 37 => aScanDegL P base
  | 38 => aActL P base
  | 39 => aActLPos P base
  | 40 => aMatchL P base
  | 41 => aOvStackL P base
  | 42 => aInOvL P base
  | 43 => aScStackL P base
  | 44 => aInScL P base
  | 45 => aHeadR P base
  | 46 => aDegHR P base
  | 47 => aScanDegR P base
  | 48 => aActR P base
  | 49 => aActRPos P base
  | 50 => aMatchR P base
  | 51 => aOvStackR P base
  | 52 => aInOvR P base
  | 53 => aScStackR P base
  | 54 => aInScR P base
  | 55 => aAdjHL P base
  | 56 => aAdjHR P base
  | 57 => aHK P base
  | _ => 0

/-! ### Section 4.2: Micro-Helpers for Header and Array Access -/

private def loadHdr (dst : Fin 48) (slot : ℕ) : Code .standard 48 :=
  ram[ rPtr ← #slot; rPtr ← rBase + rPtr; dst ← *rPtr ]

private def storeHdr (slot : ℕ) (src : Fin 48) : Code .standard 48 :=
  ram[ rPtr ← #slot; rPtr ← rBase + rPtr; *rPtr ← src ]

private def loadArr (dst : Fin 48) (ptrSlot : ℕ) (idx : Fin 48) : Code .standard 48 :=
  ram[ rPtr ← #ptrSlot; rPtr ← rBase + rPtr; rPtr ← *rPtr; rPtr ← rPtr + idx; dst ← *rPtr ]

private def storeArr (ptrSlot : ℕ) (idx src : Fin 48) : Code .standard 48 :=
  ram[ rPtr ← #ptrSlot; rPtr ← rBase + rPtr; rPtr ← *rPtr; rPtr ← rPtr + idx; *rPtr ← src ]

private theorem exec_loadHdr {w base slot : ℕ} {dst : Fin 48} {x : Data 48}
    (hb : x.regs rBase = base) (hfit : Fits w (base + slot)) :
    ExecWithin w (loadHdr dst slot) x ((x.set rPtr (base + slot)).set dst (x.mem (base + slot)))
      3 := by
  refine WP.execWithin ?_
  have hslot : Fits w slot := hfit.of_le (by omega)
  wram_exec [loadHdr, hb, hslot, hfit]
  ext i
  · by_cases hi : i = dst
    · subst hi; simp [Data.set]
    · by_cases hp : i = rPtr
      · subst hp; simp [Data.set, hi]
      · simp [Data.set, hi, hp]
  · rfl

private theorem exec_storeHdr {w base slot : ℕ} {src : Fin 48} {x : Data 48}
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hfit : Fits w (base + slot)) :
    ExecWithin w (storeHdr slot src) x
      ((x.set rPtr (base + slot)).write (base + slot) (x.regs src)) 3 := by
  refine WP.execWithin ?_
  have hslot : Fits w slot := hfit.of_le (by omega)
  wram_exec [storeHdr, hb, hslot, hfit, hsrc]
  ext i
  · simp [Data.set, Data.write]
  · simp [Data.set, Data.write]

private theorem exec_loadArr {w base ptrSlot : ℕ} {dst idx : Fin 48} {x : Data 48}
    (hidx : idx ≠ rPtr) (hb : x.regs rBase = base)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + x.regs idx)) :
    ExecWithin w (loadArr dst ptrSlot idx) x
      ((x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).set dst
        (x.mem (x.mem (base + ptrSlot) + x.regs idx))) 5 := by
  refine WP.execWithin ?_
  have hslot : Fits w ptrSlot := hfit_slot.of_le (by omega)
  wram_exec [loadArr, hb, hslot, hfit_slot, hfit_addr, hidx]
  ext i
  · by_cases hi : i = dst
    · subst hi; simp [Data.set]
    · by_cases hp : i = rPtr
      · subst hp; simp [Data.set, hi]
      · simp [Data.set, hi, hp]
  · rfl

private theorem exec_storeArr {w base ptrSlot : ℕ} {idx src : Fin 48} {x : Data 48}
    (hidx : idx ≠ rPtr) (hsrc : src ≠ rPtr) (hb : x.regs rBase = base)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + x.regs idx)) :
    ExecWithin w (storeArr ptrSlot idx src) x
      ((x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).write
        (x.mem (base + ptrSlot) + x.regs idx) (x.regs src)) 5 := by
  refine WP.execWithin ?_
  have hslot : Fits w ptrSlot := hfit_slot.of_le (by omega)
  wram_exec [storeArr, hb, hslot, hfit_slot, hfit_addr, hidx, hsrc]
  ext i
  · simp [Data.set, Data.write]
  · simp [Data.set, Data.write]

/-! ### Section 4.3: Allocation Span and Fresh Initialization (`O(1)`) -/

private def allocSpanCode : Code .standard 48 := ram[
  rBase ← rFrontier;
  rVal ← #80; rFrontier ← rFrontier + rVal;
  rVal ← #14; rVal ← rVal * rP2; rFrontier ← rFrontier + rVal;
  rVal ← #17; rVal ← rVal * rP0; rFrontier ← rFrontier + rVal;
  rVal ← #15; rVal ← rVal * rP1; rFrontier ← rFrontier + rVal;
  rVal ← rP0 * rP4; rVal ← rVal + rVal; rFrontier ← rFrontier + rVal;
  rVal ← rP1 * rP4; rFrontier ← rFrontier + rVal ]

private theorem initParamMap_regs {P : Params} {x : Data 48}
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j) :
    x.regs rP0 = P.nL ∧ x.regs rP1 = P.nR ∧ x.regs rP2 = P.maxEdges ∧
    x.regs rP3 = P.beta ∧ x.regs rP4 = P.betaScan ∧ x.regs rP5 = P.gamma ∧
    x.regs rP6 = P.phasesK ∧ x.regs rP7 = P.epochR :=
  ⟨by simpa [initParamMap, encodeParams] using hpar ⟨0, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨1, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨2, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨3, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨4, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨5, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨6, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨7, by decide⟩⟩

private theorem exec_allocSpanCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hfr : x.regs rFrontier = base)
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j) :
    ∃ x₁, ExecWithin w allocSpanCode x x₁ 17 ∧ x₁.mem = x.mem ∧
      x₁.regs rBase = base ∧ x₁.regs rFrontier = base + P.space ∧
      (∀ j : Fin 8, x₁.regs (initParamMap j) = encodeParams P j) := by
  obtain ⟨hp0, hp1, hp2, _, hp4, _, _, _⟩ := initParamMap_regs hpar
  have hbound : base + P.space ≤ P.wordBound base := by unfold Params.wordBound; omega
  have hfit_sp : Fits w (base + P.space) := hw.of_le hbound
  have hsp : P.space = 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      (P.nL * P.betaScan + P.nL * P.betaScan) + P.nR * P.betaScan := by
    unfold Params.space; ring
  have hfit_80 : Fits w 80 := hfit_sp.of_le (by omega)
  have hfit_14 : Fits w 14 := hfit_sp.of_le (by omega)
  have hfit_17 : Fits w 17 := hfit_sp.of_le (by omega)
  have hfit_15 : Fits w 15 := hfit_sp.of_le (by omega)
  have hfit_b80 : Fits w (base + 80) := hfit_sp.of_le (by omega)
  have hfit_14m : Fits w (14 * P.maxEdges) := hfit_sp.of_le (by omega)
  have hfit_s1 : Fits w (base + 80 + 14 * P.maxEdges) := hfit_sp.of_le (by omega)
  have hfit_17l : Fits w (17 * P.nL) := hfit_sp.of_le (by omega)
  have hfit_s2 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL) := hfit_sp.of_le (by omega)
  have hfit_15r : Fits w (15 * P.nR) := hfit_sp.of_le (by omega)
  have hfit_s3 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR) :=
    hfit_sp.of_le (by omega)
  have hfit_lb : Fits w (P.nL * P.betaScan) := hfit_sp.of_le (by omega)
  have hfit_2lb : Fits w (P.nL * P.betaScan + P.nL * P.betaScan) := hfit_sp.of_le (by omega)
  have hfit_s4 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      (P.nL * P.betaScan + P.nL * P.betaScan)) := hfit_sp.of_le (by omega)
  have hfit_rb : Fits w (P.nR * P.betaScan) := hfit_sp.of_le (by omega)
  have hfit_s5 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      (P.nL * P.betaScan + P.nL * P.betaScan) + P.nR * P.betaScan) := hfit_sp.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [allocSpanCode, hfr, hp0, hp1, hp2, hp4, hfit_80, hfit_14, hfit_17, hfit_15,
    hfit_b80, hfit_14m, hfit_s1, hfit_17l, hfit_s2, hfit_15r, hfit_s3, hfit_lb, hfit_2lb,
    hfit_s4, hfit_rb, hfit_s5]
  refine ⟨rfl, by wram_simp, by wram_simp; omega, ?_⟩
  intro j
  have h1 : initParamMap j ≠ rBase := by fin_cases j <;> decide
  have h2 : initParamMap j ≠ rFrontier := by fin_cases j <;> decide
  have h3 : initParamMap j ≠ rVal := by fin_cases j <;> decide
  simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3]
  exact hpar j

private def initHdrParamsCode : Code .standard 48 :=
  .seq (storeHdr sNL rP0) (.seq (storeHdr sNR rP1) (.seq (storeHdr sMaxE rP2)
  (.seq (storeHdr sBeta rP3) (.seq (storeHdr sBetaScan rP4) (.seq (storeHdr sGamma rP5)
  (.seq (storeHdr sPhasesK rP6) (storeHdr sEpochR rP7)))))))

private def initPtrRunBody (strideReg : Fin 48) : Code .standard 48 := ram[
  rPtr ← rBase + rIdx; *rPtr ← rVal; rVal ← rVal + strideReg; rIdx ← rIdx + rOne ]

private def initPtrRunCode (startSlot count : ℕ) (strideReg : Fin 48) : Code .standard 48 :=
  .seq (ram[ rIdx ← #startSlot; rLim ← #(startSlot + count) ])
    (.loop (.lt rIdx rLim) (initPtrRunBody strideReg))

private def initAdjHKPtrsCode : Code .standard 48 :=
  .seq (storeHdr pAdjHL rVal)
  (.seq (ram[ rVal2 ← rP0 * rP4; rVal ← rVal + rVal2 ])
  (.seq (storeHdr pAdjHR rVal)
  (.seq (ram[ rVal2 ← rP1 * rP4; rVal ← rVal + rVal2 ])
  (storeHdr pHK rVal))))

/-- Word-RAM initialization routine populating the 58-word EDCS header (`≤ 260` steps) on a
zero-initialized memory block `[base, base + P.space)`. -/
def initSetupCode : Code .standard 48 :=
  .seq (ram[ rZero ← #0; rOne ← #1 ])
  (.seq initHdrParamsCode
  (.seq (ram[ rVal ← #64; rVal ← rBase + rVal ])
  (.seq (initPtrRunCode 21 14 rP2)
  (.seq (initPtrRunCode 35 10 rP0)
  (.seq (initPtrRunCode 45 10 rP1) initAdjHKPtrsCode)))))

private theorem exec_initPtrRunCode {w base startSlot count startVal stride : ℕ}
    {strideReg : Fin 48} (hreg_ne : strideReg ≠ rIdx ∧ strideReg ≠ rLim ∧ strideReg ≠ rPtr ∧
      strideReg ≠ rVal ∧ strideReg ≠ rBase ∧ strideReg ≠ rOne)
    {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1)
    (hval : x.regs rVal = startVal) (hstr : x.regs strideReg = stride)
    (hfit_slot : Fits w (base + (startSlot + count)))
    (hfit_val : Fits w (startVal + count * stride)) :
    ∃ y, ExecWithin w (initPtrRunCode startSlot count strideReg) x y (6 * count + 4) ∧
      y.regs rBase = base ∧ y.regs rOne = 1 ∧
      y.regs rVal = startVal + count * stride ∧
      (∀ i : Fin 48, i ≠ rIdx → i ≠ rLim → i ≠ rPtr → i ≠ rVal → y.regs i = x.regs i) ∧
      (∀ k < count, y.mem (base + (startSlot + k)) = startVal + k * stride) ∧
      (∀ a, ¬(base + startSlot ≤ a ∧ a < base + (startSlot + count)) → y.mem a = x.mem a) := by
  have hfit_s : Fits w startSlot := hfit_slot.of_le (by omega)
  have hfit_sc : Fits w (startSlot + count) := hfit_slot.of_le (by omega)
  let x₀ := (x.set rIdx startSlot).set rLim (startSlot + count)
  have hpre : ExecWithin w (ram[ rIdx ← #startSlot; rLim ← #(startSlot + count) ] :
      Code .standard 48) x x₀ 2 := by
    refine WP.execWithin ?_
    wram_exec [hfit_s, hfit_sc]
    rfl
  let Inv (rem : ℕ) (z : Data 48) : Prop :=
    rem ≤ count ∧
    z.regs rBase = base ∧ z.regs rOne = 1 ∧
    z.regs rLim = startSlot + count ∧
    z.regs rIdx = startSlot + (count - rem) ∧
    z.regs rVal = startVal + (count - rem) * stride ∧
    z.regs strideReg = stride ∧
    (∀ i : Fin 48, i ≠ rIdx → i ≠ rLim → i ≠ rPtr → i ≠ rVal → z.regs i = x.regs i) ∧
    (∀ k < count - rem, z.mem (base + (startSlot + k)) = startVal + k * stride) ∧
    (∀ a, ¬(base + startSlot ≤ a ∧ a < base + (startSlot + (count - rem))) → z.mem a = x.mem a)
  have hloop : ∀ rem z, Inv rem z →
      ∃ y, ExecWithin w (.loop (.lt rIdx rLim) (initPtrRunBody strideReg)) z y (6 * rem + 2) ∧
        Inv 0 y := by
    intro rem
    induction rem with
    | zero =>
      intro z hz
      have hnc : ¬(Cond.lt rIdx rLim).Holds z := by
        rw [Cond.holds_lt, hz.2.2.2.2.1, hz.2.2.2.1]; omega
      exact ⟨z, ExecWithin.loop_exit hnc, hz⟩
    | succ rem ih =>
      intro z hz
      obtain ⟨hrem, hzb, hz1, hzlim, hzidx, hzval, hzstr, hzregs, hzmem, hzframe⟩ := hz
      have hc : (Cond.lt rIdx rLim).Holds z := by
        rw [Cond.holds_lt, hzidx, hzlim]; omega
      set j := count - (rem + 1) with hj_def
      have hj_lt : j < count := by omega
      have hfit_a : Fits w (base + (startSlot + j)) := hfit_slot.of_le (by omega)
      have hfit_v : Fits w (startVal + j * stride + stride) :=
        hfit_val.of_le (by
          have : (j + 1) * stride ≤ count * stride := Nat.mul_le_mul_right stride (by omega)
          have hr : (j + 1) * stride = j * stride + stride := by ring
          omega)
      have hfit_i : Fits w (startSlot + j + 1) := hfit_slot.of_le (by omega)
      let z₁ := (((z.set rPtr (base + (startSlot + j))).write (base + (startSlot + j))
        (startVal + j * stride)).set rVal (startVal + j * stride + stride)).set rIdx
        (startSlot + j + 1)
      have hbody : ExecWithin w (initPtrRunBody strideReg) z z₁ 4 := by
        refine WP.execWithin ?_
        wram_exec [initPtrRunBody, hzb, hz1, hzidx, hzval, hzstr, hfit_a, hfit_v, hfit_i,
          hreg_ne.1, hreg_ne.2.1, hreg_ne.2.2.1, hreg_ne.2.2.2.1, hreg_ne.2.2.2.2.1,
          hreg_ne.2.2.2.2.2]
        rfl
      have hInv₁ : Inv rem z₁ := by
        have hsub : count - rem = j + 1 := by omega
        refine ⟨by omega, by wram_simp [z₁, hzb], by wram_simp [z₁, hz1], by wram_simp [z₁, hzlim],
          by wram_simp [z₁]; omega, by wram_simp [z₁, hsub]; ring,
          by simp [z₁, Data.set, Data.write, hzstr, hreg_ne.1, hreg_ne.2.2.1, hreg_ne.2.2.2.1],
          ?_, ?_, ?_⟩
        · intro i hi1 hi2 hi3 hi4
          simp only [z₁, Data.set, Data.write, Function.update_of_ne hi1,
            Function.update_of_ne hi4, Function.update_of_ne hi3]
          exact hzregs i hi1 hi2 hi3 hi4
        · intro k hk
          dsimp only [z₁, Data.set, Data.write]
          by_cases hkj : k = j
          · subst hkj; simp
          · rw [Function.update_of_ne (by omega)]
            exact hzmem k (by omega)
        · intro a ha
          dsimp only [z₁, Data.set, Data.write]
          rw [Function.update_of_ne (by omega)]
          exact hzframe a (by omega)
      obtain ⟨y, hy, hInv0⟩ := ih z₁ hInv₁
      exact ⟨y, (ExecWithin.loop_iter hc hbody hy).mono (by omega), hInv0⟩
  have hInv_init : Inv count x₀ := by
    refine ⟨le_rfl, by wram_simp [x₀, hb], by wram_simp [x₀, h1], by wram_simp [x₀],
      by wram_simp [x₀], by wram_simp [x₀, hval]; simp,
      by simp [x₀, Data.set, hstr, hreg_ne.1, hreg_ne.2.1], ?_,
      fun k hk => by omega, fun a _ => rfl⟩
    intro i hi1 hi2 _ _
    simp [x₀, Data.set, hi1, hi2]
  obtain ⟨y, hy, hInv0⟩ := hloop count x₀ hInv_init
  obtain ⟨_, hyb, hy1, _, _, hyval, _, hyregs, hymem, hyframe⟩ := hInv0
  refine ⟨y, (hpre.seq hy).mono (by omega), hyb, hy1, by simpa using hyval, hyregs,
    by simpa using hymem, by simpa using hyframe⟩

/-! ### Section 4.4: Memory-Centric Representation Invariants and Potential -/

/-- Constant header invariant: parameters (`0..7`) and precomputed array base pointers
(`21..57`). -/
structure HdrInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hNL : mem (base + sNL) = P.nL
  hNR : mem (base + sNR) = P.nR
  hMaxE : mem (base + sMaxE) = P.maxEdges
  hBeta : mem (base + sBeta) = P.beta
  hBetaScan : mem (base + sBetaScan) = P.betaScan
  hGamma : mem (base + sGamma) = P.gamma
  hPhasesK : mem (base + sPhasesK) = P.phasesK
  hEpochR : mem (base + sEpochR) = P.epochR
  hPtr : ∀ s, 21 ≤ s → s ≤ 57 → mem (base + s) = ptrSlotVal P base s

private theorem HdrInv.of_eq {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (h : HdrInv P base mem)
    (heq : ∀ a, (base ≤ a ∧ a < base + 8) ∨ (base + 21 ≤ a ∧ a < base + 58) → mem' a = mem a) :
    HdrInv P base mem' where
  hNL := (heq _ (Or.inl ⟨by dsimp only [sNL]; omega, by dsimp only [sNL]; omega⟩)).trans h.hNL
  hNR := (heq _ (Or.inl ⟨by dsimp only [sNR]; omega, by dsimp only [sNR]; omega⟩)).trans h.hNR
  hMaxE := (heq _ (Or.inl ⟨by dsimp only [sMaxE]; omega, by dsimp only [sMaxE]; omega⟩)).trans
    h.hMaxE
  hBeta := (heq _ (Or.inl ⟨by dsimp only [sBeta]; omega, by dsimp only [sBeta]; omega⟩)).trans
    h.hBeta
  hBetaScan := (heq _ (Or.inl ⟨by dsimp only [sBetaScan]; omega,
    by dsimp only [sBetaScan]; omega⟩)).trans h.hBetaScan
  hGamma := (heq _ (Or.inl ⟨by dsimp only [sGamma]; omega, by dsimp only [sGamma]; omega⟩)).trans
    h.hGamma
  hPhasesK := (heq _ (Or.inl ⟨by dsimp only [sPhasesK]; omega,
    by dsimp only [sPhasesK]; omega⟩)).trans h.hPhasesK
  hEpochR := (heq _ (Or.inl ⟨by dsimp only [sEpochR]; omega,
    by dsimp only [sEpochR]; omega⟩)).trans h.hEpochR
  hPtr s hs1 hs2 := (heq _ (Or.inr ⟨by omega, by omega⟩)).trans (h.hPtr s hs1 hs2)

/-- Semantic handle-to-edge map extracted from memory. -/
@[expose] def memHandleEdge (P : Params) (base : ℕ) (mem : ℕ → ℕ) (h : Fin P.maxEdges) :
    Option (Fin P.nL × Fin P.nR) :=
  if mem (aAlive P base + h.val) = 1 then
    if hu : mem (aUEnd P base + h.val) < P.nL then
      if hv : mem (aVEnd P base + h.val) < P.nR then
        some (⟨mem (aUEnd P base + h.val), hu⟩, ⟨mem (aVEnd P base + h.val), hv⟩)
      else none
    else none
  else none

/-- Semantic simple bipartite graph `G` extracted from memory. -/
@[expose] def memGraph (P : Params) (base : ℕ) (mem : ℕ → ℕ) (e : Fin P.nL × Fin P.nR) : Bool :=
  decide (∃ h : Fin P.maxEdges, memHandleEdge P base mem h = some e)

/-- Semantic EDCS subgraph `H` extracted from memory. -/
private def memH (P : Params) (base : ℕ) (mem : ℕ → ℕ) (e : Fin P.nL × Fin P.nR) : Bool :=
  decide (∃ h : Fin P.maxEdges,
    memHandleEdge P base mem h = some e ∧ mem (aInH P base + h.val) = 1)

/-- Semantic current matching `M` extracted from `matchL`. -/
@[expose] def memMatching (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Finset (Fin P.nL × Fin P.nR) :=
  Finset.univ.filter fun e => mem (aMatchL P base + e.fst.val) = e.snd.val + 1

/-- Doubly-linked list chain for 1-based handles at `head`, `prev`, `next`. -/
structure DLChain (head : ℕ) (prev next : ℕ → ℕ) (xs : List ℕ) : Prop where
  nodup : xs.Nodup
  head_eq : head = match xs with | [] => 0 | h :: _ => h + 1
  prev_eq : ∀ (i : ℕ) (hi : i < xs.length),
    prev (xs[i]'hi) = match i with | 0 => 0 | j + 1 => xs[j]'(by omega) + 1
  next_eq : ∀ (i : ℕ) (hi : i < xs.length),
    next (xs[i]'hi) = if hlt : i + 1 < xs.length then xs[i + 1]'hlt + 1 else 0

/-- Edge-pool and doubly-linked `G`-incident-list invariant. -/
structure PoolInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  bump_le : mem (base + sBump) ≤ P.maxEdges
  freeTop_le : mem (base + sFreeTop) ≤ mem (base + sBump)
  freeStack_lt : ∀ i < mem (base + sFreeTop),
    mem (aFreeStack P base + i) < mem (base + sBump)
  freeStack_nodup : ∀ i j, i < mem (base + sFreeTop) → j < mem (base + sFreeTop) →
    mem (aFreeStack P base + i) = mem (aFreeStack P base + j) → i = j
  alive_bool : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 0 ∨ mem (aAlive P base + h.val) = 1
  alive_lt_bump : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 1 → h.val < mem (base + sBump)
  free_iff : ∀ h : Fin P.maxEdges, h.val < mem (base + sBump) →
    (mem (aAlive P base + h.val) = 0 ↔
      ∃ i < mem (base + sFreeTop), mem (aFreeStack P base + i) = h.val)
  ends_lt : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 →
    mem (aUEnd P base + h.val) < P.nL ∧ mem (aVEnd P base + h.val) < P.nR
  simple : ∀ h₁ h₂ : Fin P.maxEdges,
    mem (aAlive P base + h₁.val) = 1 → mem (aAlive P base + h₂.val) = 1 →
    mem (aUEnd P base + h₁.val) = mem (aUEnd P base + h₂.val) →
    mem (aVEnd P base + h₁.val) = mem (aVEnd P base + h₂.val) → h₁ = h₂
  numG_eq : mem (base + sNumG) =
    (Finset.univ.filter fun h : Fin P.maxEdges => mem (aAlive P base + h.val) = 1).card
  listL : ∀ u : Fin P.nL, ∃ xs : List ℕ,
    DLChain (mem (aHeadL P base + u.val))
      (fun k => mem (aPrevL P base + k)) (fun k => mem (aNextL P base + k)) xs ∧
    (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges,
      h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧ mem (aUEnd P base + h.val) = u.val)
  listR : ∀ v : Fin P.nR, ∃ xs : List ℕ,
    DLChain (mem (aHeadR P base + v.val))
      (fun k => mem (aPrevR P base + k)) (fun k => mem (aNextR P base + k)) xs ∧
    (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges,
      h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧ mem (aVEnd P base + h.val) = v.val)

/-- EDCS subgraph `H`, fixed-stride `adjHL/R`, active-vertex lists, `scanDeg`, and work stacks. -/
structure SubgraphInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  inH_bool : ∀ h : Fin P.maxEdges,
    mem (aInH P base + h.val) = 0 ∨ mem (aInH P base + h.val) = 1
  inH_alive : ∀ h : Fin P.maxEdges,
    mem (aInH P base + h.val) = 1 → mem (aAlive P base + h.val) = 1
  numH_eq : mem (base + sNumH) =
    (Finset.univ.filter fun h : Fin P.maxEdges => mem (aInH P base + h.val) = 1).card
  degHL_le : ∀ u : Fin P.nL, mem (aDegHL P base + u.val) ≤ P.betaScan
  degHR_le : ∀ v : Fin P.nR, mem (aDegHR P base + v.val) ≤ P.betaScan
  scanDegL_ge : ∀ u : Fin P.nL, mem (aDegHL P base + u.val) ≤ mem (aScanDegL P base + u.val)
  scanDegL_le : ∀ u : Fin P.nL, mem (aScanDegL P base + u.val) ≤ P.betaScan
  scanDegR_ge : ∀ v : Fin P.nR, mem (aDegHR P base + v.val) ≤ mem (aScanDegR P base + v.val)
  scanDegR_le : ∀ v : Fin P.nR, mem (aScanDegR P base + v.val) ≤ P.betaScan
  -- Swap-with-last `adjHL` / `posHL`.
  adjHL_valid : ∀ u : Fin P.nL, ∀ p < mem (aDegHL P base + u.val),
    ∃ h : Fin P.maxEdges,
      mem (aAdjHL P base + u.val * P.betaScan + p) = h.val + 1 ∧
      mem (aInH P base + h.val) = 1 ∧
      mem (aUEnd P base + h.val) = u.val ∧
      mem (aPosHL P base + h.val) = p
  posHL_valid : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 →
    let u := mem (aUEnd P base + h.val)
    let p := mem (aPosHL P base + h.val)
    p < mem (aDegHL P base + u) ∧ mem (aAdjHL P base + u * P.betaScan + p) = h.val + 1
  -- Swap-with-last `adjHR` / `posHR`.
  adjHR_valid : ∀ v : Fin P.nR, ∀ p < mem (aDegHR P base + v.val),
    ∃ h : Fin P.maxEdges,
      mem (aAdjHR P base + v.val * P.betaScan + p) = h.val + 1 ∧
      mem (aInH P base + h.val) = 1 ∧
      mem (aVEnd P base + h.val) = v.val ∧
      mem (aPosHR P base + h.val) = p
  posHR_valid : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 →
    let v := mem (aVEnd P base + h.val)
    let p := mem (aPosHR P base + h.val)
    p < mem (aDegHR P base + v) ∧ mem (aAdjHR P base + v * P.betaScan + p) = h.val + 1
  -- Active left vertices (`actLPos[u] > 0 ↔ degHL[u] > 0`).
  actLCnt_le : mem (base + sActLCnt) ≤ P.nL
  actL_valid : ∀ i < mem (base + sActLCnt),
    ∃ u : Fin P.nL, mem (aActL P base + i) = u.val ∧
      mem (aActLPos P base + u.val) = i + 1 ∧ 0 < mem (aDegHL P base + u.val)
  actLPos_valid : ∀ u : Fin P.nL,
    (mem (aDegHL P base + u.val) = 0 → mem (aActLPos P base + u.val) = 0) ∧
    (0 < mem (aDegHL P base + u.val) →
      ∃ i < mem (base + sActLCnt),
        mem (aActLPos P base + u.val) = i + 1 ∧ mem (aActL P base + i) = u.val)
  -- Active right vertices (`actRPos[v] > 0 ↔ degHR[v] > 0`).
  actRCnt_le : mem (base + sActRCnt) ≤ P.nR
  actR_valid : ∀ j < mem (base + sActRCnt),
    ∃ v : Fin P.nR, mem (aActR P base + j) = v.val ∧
      mem (aActRPos P base + v.val) = j + 1 ∧ 0 < mem (aDegHR P base + v.val)
  actRPos_valid : ∀ v : Fin P.nR,
    (mem (aDegHR P base + v.val) = 0 → mem (aActRPos P base + v.val) = 0) ∧
    (0 < mem (aDegHR P base + v.val) →
      ∃ j < mem (base + sActRCnt),
        mem (aActRPos P base + v.val) = j + 1 ∧ mem (aActR P base + j) = v.val)
  -- Four nodup work stacks (`ovStackL`, `ovStackR`, `scStackL`, `scStackR`).
  ovLLen_le : mem (base + sOvLLen) ≤ P.nL
  ovL_mem : ∀ i < mem (base + sOvLLen),
    mem (aOvStackL P base + i) < P.nL ∧
    mem (aInOvL P base + mem (aOvStackL P base + i)) = 1
  ovL_nodup : ∀ i j, i < mem (base + sOvLLen) → j < mem (base + sOvLLen) →
    mem (aOvStackL P base + i) = mem (aOvStackL P base + j) → i = j
  inOvL_iff : ∀ u : Fin P.nL,
    (mem (aInOvL P base + u.val) = 0 ∨ mem (aInOvL P base + u.val) = 1) ∧
    (mem (aInOvL P base + u.val) = 1 ↔
      ∃ i < mem (base + sOvLLen), mem (aOvStackL P base + i) = u.val)
  ovRLen_le : mem (base + sOvRLen) ≤ P.nR
  ovR_mem : ∀ i < mem (base + sOvRLen),
    mem (aOvStackR P base + i) < P.nR ∧
    mem (aInOvR P base + mem (aOvStackR P base + i)) = 1
  ovR_nodup : ∀ i j, i < mem (base + sOvRLen) → j < mem (base + sOvRLen) →
    mem (aOvStackR P base + i) = mem (aOvStackR P base + j) → i = j
  inOvR_iff : ∀ v : Fin P.nR,
    (mem (aInOvR P base + v.val) = 0 ∨ mem (aInOvR P base + v.val) = 1) ∧
    (mem (aInOvR P base + v.val) = 1 ↔
      ∃ i < mem (base + sOvRLen), mem (aOvStackR P base + i) = v.val)
  scLLen_le : mem (base + sScLLen) ≤ P.nL
  scL_mem : ∀ i < mem (base + sScLLen),
    mem (aScStackL P base + i) < P.nL ∧
    mem (aInScL P base + mem (aScStackL P base + i)) = 1
  scL_nodup : ∀ i j, i < mem (base + sScLLen) → j < mem (base + sScLLen) →
    mem (aScStackL P base + i) = mem (aScStackL P base + j) → i = j
  inScL_iff : ∀ u : Fin P.nL,
    (mem (aInScL P base + u.val) = 0 ∨ mem (aInScL P base + u.val) = 1) ∧
    (mem (aInScL P base + u.val) = 1 ↔
      ∃ i < mem (base + sScLLen), mem (aScStackL P base + i) = u.val)
  scRLen_le : mem (base + sScRLen) ≤ P.nR
  scR_mem : ∀ i < mem (base + sScRLen),
    mem (aScStackR P base + i) < P.nR ∧
    mem (aInScR P base + mem (aScStackR P base + i)) = 1
  scR_nodup : ∀ i j, i < mem (base + sScRLen) → j < mem (base + sScRLen) →
    mem (aScStackR P base + i) = mem (aScStackR P base + j) → i = j
  inScR_iff : ∀ v : Fin P.nR,
    (mem (aInScR P base + v.val) = 0 ∨ mem (aInScR P base + v.val) = 1) ∧
    (mem (aInScR P base + v.val) = 1 ↔
      ∃ i < mem (base + sScRLen), mem (aScStackR P base + i) = v.val)

/-- Lazy-scan EDCS maintenance invariant (holds at every outer maintenance loop iteration). -/
structure EDCSMaintInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  p1_queued : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 1 →
    P.beta < mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) →
    mem (aInOvL P base + mem (aUEnd P base + h.val)) = 1 ∨
      mem (aInOvR P base + mem (aVEnd P base + h.val)) = 1
  l1_queuedL : ∀ u : Fin P.nL,
    P.gamma < mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) →
    mem (aInScL P base + u.val) = 1
  l1_queuedR : ∀ v : Fin P.nR,
    P.gamma < mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) →
    mem (aInScR P base + v.val) = 1
  l2_scan : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 0 →
    P.betaScan ≤ mem (aScanDegL P base + mem (aUEnd P base + h.val)) +
      mem (aScanDegR P base + mem (aVEnd P base + h.val))

/-- Maintained matching array invariant (`matchCard`, `inM`, `posM`, `matchEdges`, `matchL/R`). -/
structure MatchInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  inM_bool : ∀ h : Fin P.maxEdges,
    mem (aInM P base + h.val) = 0 ∨ mem (aInM P base + h.val) = 1
  inM_alive : ∀ h : Fin P.maxEdges,
    mem (aInM P base + h.val) = 1 → mem (aAlive P base + h.val) = 1
  matchCard_le : mem (base + sMatchCard) ≤ P.maxEdges
  matchEdges_valid : ∀ i < mem (base + sMatchCard),
    ∃ h : Fin P.maxEdges,
      mem (aMatchEdges P base + i) = h.val ∧
      mem (aInM P base + h.val) = 1 ∧
      mem (aPosM P base + h.val) = i
  posM_valid : ∀ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 →
    mem (aPosM P base + h.val) < mem (base + sMatchCard) ∧
    mem (aMatchEdges P base + mem (aPosM P base + h.val)) = h.val
  matchL_iff : ∀ u : Fin P.nL, ∀ v : Fin P.nR,
    mem (aMatchL P base + u.val) = v.val + 1 ↔
      ∃ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val
  matchL_le : ∀ u : Fin P.nL, mem (aMatchL P base + u.val) ≤ P.nR
  matchR_iff : ∀ u : Fin P.nL, ∀ v : Fin P.nR,
    mem (aMatchR P base + v.val) = u.val + 1 ↔
      ∃ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val
  matchR_le : ∀ v : Fin P.nR, mem (aMatchR P base + v.val) ≤ P.nL
  match_uniqueL : ∀ h₁ h₂ : Fin P.maxEdges,
    mem (aInM P base + h₁.val) = 1 → mem (aInM P base + h₂.val) = 1 →
    mem (aUEnd P base + h₁.val) = mem (aUEnd P base + h₂.val) → h₁ = h₂
  match_uniqueR : ∀ h₁ h₂ : Fin P.maxEdges,
    mem (aInM P base + h₁.val) = 1 → mem (aInM P base + h₂.val) = 1 →
    mem (aVEnd P base + h₁.val) = mem (aVEnd P base + h₂.val) → h₁ = h₂

/-- Lazy periodic epoch invariant relating `epochTau`, `epochRem`, `memGraph`, and `memMatching`. -/
structure EpochInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  rem_le_tau : mem (base + sEpochRem) ≤ mem (base + sEpochTau)
  witness : ∃ (G₀ : Fin P.nL × Fin P.nR → Bool) (M₀ : Finset (Fin P.nL × Fin P.nR)),
    let d := mem (base + sEpochTau) - mem (base + sEpochRem)
    mem (base + sEpochTau) = M₀.card / P.epochR ∧
    IsMatching G₀ M₀ ∧
    (∀ M' : Finset (Fin P.nL × Fin P.nR), IsMatching G₀ M' →
      2 * P.phasesK * P.betaLo * M'.card ≤
        (P.phasesK + 1) * (2 * P.beta + P.betaLo) * M₀.card) ∧
    M₀.card ≤ (memMatching P base mem).card + d ∧
    (edgeSet (memGraph P base mem) \ edgeSet G₀).card ≤ d

/-- Exact integer maintenance potential `K_flip * Φ_EDCS + Φ_scan + Φ_ovQ + Φ_scQ`. -/
@[expose] def memPotMaint (P : Params) (base : ℕ) (mem : ℕ → ℕ) : ℕ :=
  P.kFlip * ((P.beta + P.betaScan) * (mem (base + sNumG) - mem (base + sNumH)) +
    (∑ u : Fin P.nL, (mem (aDegHL P base + u.val)) ^ 2) +
    (∑ v : Fin P.nR, (mem (aDegHR P base + v.val)) ^ 2)) +
  P.cSc * ((∑ u : Fin P.nL, (mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val))) +
    (∑ v : Fin P.nR, (mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val)))) +
  P.cOv * (mem (base + sOvLLen) + mem (base + sOvRLen)) +
  80 * (mem (base + sScLLen) + mem (base + sScRLen))

/-- Exact integer epoch potential `C_epoch * (epochTau - epochRem)`. -/
@[expose] def memPotEpoch (P : Params) (base : ℕ) (mem : ℕ → ℕ) : ℕ :=
  P.cEpoch * (mem (base + sEpochTau) - mem (base + sEpochRem))

/-- Total 3-term integer potential `Φ(x) = memPotMaint + memPotEpoch` (`= 0` at initialization). -/
@[expose] def memPot (P : Params) (base : ℕ) (mem : ℕ → ℕ) : ℕ :=
  memPotMaint P base mem + memPotEpoch P base mem

/-- Quiescent full memory invariant (all four work stacks empty). -/
structure QuiescentInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr : HdrInv P base mem
  pool : PoolInv P base mem
  sub : SubgraphInv P base mem
  maint : EDCSMaintInv P base mem
  matchInv : MatchInv P base mem
  epoch : EpochInv P base mem
  ovL_empty : mem (base + sOvLLen) = 0
  ovR_empty : mem (base + sOvRLen) = 0
  scL_empty : mem (base + sScLLen) = 0
  scR_empty : mem (base + sScRLen) = 0

/-- Representation relation `Rep P w base s x` linking `AbstractState P` and Word-RAM `Data 48`. -/
structure Rep (P : Params) (w base : ℕ) (s : AbstractState P) (x : Data rEDCS) : Prop where
  bounded : x.Bounded w
  base_eq : x.regs rBase = base
  quiescent : QuiescentInv P base x.mem
  graph_eq : s.graph = memGraph P base x.mem
  handle_eq : s.handleEdge = memHandleEdge P base x.mem
  matching_eq : s.matching = memMatching P base x.mem

/-! ### Section 4.5: Core Bridges from `QuiescentInv` and `initSetupCode` -/

private theorem memHandleEdge_eq_some_iff {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (_hp : PoolInv P base mem) (h : Fin P.maxEdges) (u : Fin P.nL) (v : Fin P.nR) :
    memHandleEdge P base mem h = some (u, v) ↔
      mem (aAlive P base + h.val) = 1 ∧
      mem (aUEnd P base + h.val) = u.val ∧
      mem (aVEnd P base + h.val) = v.val := by
  unfold memHandleEdge
  constructor
  · intro heq
    split_ifs at heq with ha hu hv
    cases heq
    exact ⟨ha, rfl, rfl⟩
  · rintro ⟨ha, hu, hv⟩
    have hu_lt : mem (aUEnd P base + h.val) < P.nL := by rw [hu]; exact u.isLt
    have hv_lt : mem (aVEnd P base + h.val) < P.nR := by rw [hv]; exact v.isLt
    simp only [ha, ↓reduceIte, hu_lt, hv_lt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
      Fin.ext_iff]
    exact ⟨hu, hv⟩

private theorem memGraph_eq_true_iff {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (u : Fin P.nL) (v : Fin P.nR) :
    memGraph P base mem (u, v) = true ↔
      ∃ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val := by
  simp only [memGraph, decide_eq_true_eq, memHandleEdge_eq_some_iff hp]

private theorem memH_eq_true_iff {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) (u : Fin P.nL) (v : Fin P.nR) :
    memH P base mem (u, v) = true ↔
      ∃ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val := by
  simp only [memH, decide_eq_true_eq, memHandleEdge_eq_some_iff hp]
  constructor
  · rintro ⟨h, ⟨_, hu, hv⟩, hin⟩; exact ⟨h, hin, hu, hv⟩
  · rintro ⟨h, hin, hu, hv⟩; exact ⟨h, ⟨hs.inH_alive h hin, hu, hv⟩, hin⟩

private theorem card_filter_exists_handle_eq {nOther maxE deg : ℕ}
    {endFixed endOther inH posH adjRow : ℕ → ℕ} {fixedVal : ℕ}
    (hsimple : ∀ h₁ h₂ : Fin maxE, inH h₁.val = 1 → inH h₂.val = 1 →
      endFixed h₁.val = endFixed h₂.val → endOther h₁.val = endOther h₂.val → h₁ = h₂)
    (hendOther_lt : ∀ h : Fin maxE, inH h.val = 1 → endOther h.val < nOther)
    (hpos : ∀ h : Fin maxE, inH h.val = 1 → endFixed h.val = fixedVal →
      posH h.val < deg ∧ adjRow (posH h.val) = h.val + 1)
    (hadj : ∀ p < deg, ∃ h : Fin maxE, adjRow p = h.val + 1 ∧ inH h.val = 1 ∧
      endFixed h.val = fixedVal ∧ posH h.val = p)
    {Q : Fin nOther → Prop} [DecidablePred Q]
    (hiff : ∀ w : Fin nOther, Q w ↔
      ∃ h : Fin maxE, inH h.val = 1 ∧ endFixed h.val = fixedVal ∧ endOther h.val = w.val) :
    (Finset.univ.filter Q).card = deg := by
  have hcard : (Finset.univ.filter Q).card = (Finset.range deg).card := by
    refine Finset.card_bij
      (fun w hw => posH (Classical.choose ((hiff w).mp (Finset.mem_filter.mp hw).2)).val) ?_ ?_ ?_
    · intro w hw
      have hh := Classical.choose_spec ((hiff w).mp (Finset.mem_filter.mp hw).2)
      exact Finset.mem_range.mpr (hpos _ hh.1 hh.2.1).1
    · intro w₁ hw₁ w₂ hw₂ heq
      have hh₁ := Classical.choose_spec ((hiff w₁).mp (Finset.mem_filter.mp hw₁).2)
      have hh₂ := Classical.choose_spec ((hiff w₂).mp (Finset.mem_filter.mp hw₂).2)
      have hp₁ := hpos _ hh₁.1 hh₁.2.1
      have hp₂ := hpos _ hh₂.1 hh₂.2.1
      have hval_eq : (Classical.choose ((hiff w₁).mp (Finset.mem_filter.mp hw₁).2)).val + 1 =
          (Classical.choose ((hiff w₂).mp (Finset.mem_filter.mp hw₂).2)).val + 1 := by
        rw [← hp₁.2, ← hp₂.2, heq]
      have h12 : Classical.choose ((hiff w₁).mp (Finset.mem_filter.mp hw₁).2) =
          Classical.choose ((hiff w₂).mp (Finset.mem_filter.mp hw₂).2) := Fin.ext (by omega)
      rw [h12] at hh₁
      exact Fin.ext (hh₁.2.2.symm.trans hh₂.2.2)
    · intro p hp_mem
      obtain ⟨h, _, hin, hfix, hpos_eq⟩ := hadj p (Finset.mem_range.mp hp_mem)
      let w : Fin nOther := ⟨endOther h.val, hendOther_lt h hin⟩
      have hmem : w ∈ Finset.univ.filter Q := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
        exact ⟨h, hin, hfix, rfl⟩
      refine ⟨w, hmem, ?_⟩
      have hh' := Classical.choose_spec ((hiff w).mp (Finset.mem_filter.mp hmem).2)
      have heq_h : Classical.choose ((hiff w).mp (Finset.mem_filter.mp hmem).2) = h :=
        hsimple _ h hh'.1 hin (hh'.2.1.trans hfix.symm) hh'.2.2
      rw [heq_h, hpos_eq]
  simpa only [Finset.card_range] using hcard

private theorem degLeft_memH_eq {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) (u : Fin P.nL) :
    degLeft (memH P base mem) u = mem (aDegHL P base + u.val) :=
  card_filter_exists_handle_eq
    (endFixed := fun i => mem (aUEnd P base + i))
    (endOther := fun i => mem (aVEnd P base + i))
    (inH := fun i => mem (aInH P base + i))
    (posH := fun i => mem (aPosHL P base + i))
    (adjRow := fun p => mem (aAdjHL P base + u.val * P.betaScan + p))
    (fixedVal := u.val)
    (fun h₁ h₂ i₁ i₂ hu hv => hp.simple h₁ h₂ (hs.inH_alive h₁ i₁) (hs.inH_alive h₂ i₂) hu hv)
    (fun h hin => (hp.ends_lt h (hs.inH_alive h hin)).2)
    (fun h hin hu => by have hpos := hs.posHL_valid h hin; rwa [hu] at hpos)
    (fun p hp_lt => hs.adjHL_valid u p hp_lt)
    (fun v => memH_eq_true_iff hp hs u v)

private theorem degRight_memH_eq {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) (v : Fin P.nR) :
    degRight (memH P base mem) v = mem (aDegHR P base + v.val) :=
  card_filter_exists_handle_eq
    (endFixed := fun i => mem (aVEnd P base + i))
    (endOther := fun i => mem (aUEnd P base + i))
    (inH := fun i => mem (aInH P base + i))
    (posH := fun i => mem (aPosHR P base + i))
    (adjRow := fun p => mem (aAdjHR P base + v.val * P.betaScan + p))
    (fixedVal := v.val)
    (fun h₁ h₂ i₁ i₂ hv hu => hp.simple h₁ h₂ (hs.inH_alive h₁ i₁) (hs.inH_alive h₂ i₂) hu hv)
    (fun h hin => (hp.ends_lt h (hs.inH_alive h hin)).1)
    (fun h hin hv => by have hpos := hs.posHR_valid h hin; rwa [hv] at hpos)
    (fun p hp_lt => hs.adjHR_valid v p hp_lt)
    (fun u => (memH_eq_true_iff hp hs u v).trans
      ⟨fun ⟨h, hin, hu, hv⟩ => ⟨h, hin, hv, hu⟩, fun ⟨h, hin, hv, hu⟩ => ⟨h, hin, hu, hv⟩⟩)

private theorem card_edgeSet_memH_eq {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) :
    (edgeSet (memH P base mem)).card = mem (base + sNumH) := by
  rw [hs.numH_eq]
  refine Finset.card_bij
    (fun e he =>
      Classical.choose ((memH_eq_true_iff hp hs e.fst e.snd).mp (Finset.mem_filter.mp he).2))
    ?_ ?_ ?_
  · intro ⟨u, v⟩ he
    have hh := Classical.choose_spec
      ((memH_eq_true_iff hp hs u v).mp (Finset.mem_filter.mp he).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    have hh₁ := Classical.choose_spec
      ((memH_eq_true_iff hp hs u₁ v₁).mp (Finset.mem_filter.mp h₁).2)
    have hh₂ := Classical.choose_spec
      ((memH_eq_true_iff hp hs u₂ v₂).mp (Finset.mem_filter.mp h₂).2)
    rw [heq] at hh₁
    exact Prod.ext (Fin.ext (hh₁.2.1.symm.trans hh₂.2.1)) (Fin.ext (hh₁.2.2.symm.trans hh₂.2.2))
  · intro h hh
    have hin := (Finset.mem_filter.mp hh).2
    have hal := hs.inH_alive h hin
    have hends := hp.ends_lt h hal
    let u : Fin P.nL := ⟨mem (aUEnd P base + h.val), hends.1⟩
    let v : Fin P.nR := ⟨mem (aVEnd P base + h.val), hends.2⟩
    have hmem : (u, v) ∈ edgeSet (memH P base mem) := by
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, memH_eq_true_iff hp hs]
      exact ⟨h, hin, rfl, rfl⟩
    refine ⟨(u, v), hmem, ?_⟩
    have hh' := Classical.choose_spec
      ((memH_eq_true_iff hp hs u v).mp (Finset.mem_filter.mp hmem).2)
    exact hp.simple _ h (hs.inH_alive _ hh'.1) hal hh'.2.1 hh'.2.2

private theorem sub_le_of_empty_queue {a b g flag len : ℕ} {Q : ℕ → Prop}
    (hlen : len = 0) (hiff : flag = 1 ↔ ∃ i, i < len ∧ Q i)
    (himp : g < a - b → flag = 1) : a - b ≤ g := by
  by_contra hgt
  obtain ⟨i, hi, _⟩ := hiff.mp (himp (by omega))
  omega

private theorem QuiescentInv.isEDCS {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hq : QuiescentInv P base mem) :
    IsEDCS (memGraph P base mem) (memH P base mem) P.beta P.betaLo := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨u, v⟩ hH
    rw [memH_eq_true_iff hq.pool hq.sub] at hH
    rw [memGraph_eq_true_iff hq.pool]
    obtain ⟨h, hin, hu, hv⟩ := hH
    exact ⟨h, hq.sub.inH_alive h hin, hu, hv⟩
  · intro u v hH
    rw [degLeft_memH_eq hq.pool hq.sub, degRight_memH_eq hq.pool hq.sub]
    rw [memH_eq_true_iff hq.pool hq.sub] at hH
    obtain ⟨h, hin, hu, hv⟩ := hH
    by_contra hgt
    have hp1 := hq.maint.p1_queued h (hq.sub.inH_alive h hin) hin (by rw [hu, hv]; omega)
    rw [hu, hv] at hp1
    rcases hp1 with hovL | hovR
    · obtain ⟨i, hi, _⟩ := (hq.sub.inOvL_iff u).2.mp hovL
      rw [hq.ovL_empty] at hi; omega
    · obtain ⟨i, hi, _⟩ := (hq.sub.inOvR_iff v).2.mp hovR
      rw [hq.ovR_empty] at hi; omega
  · intro u v hG hH
    rw [degLeft_memH_eq hq.pool hq.sub, degRight_memH_eq hq.pool hq.sub]
    rw [memGraph_eq_true_iff hq.pool] at hG
    obtain ⟨h, hal, hu, hv⟩ := hG
    have hin0 : mem (aInH P base + h.val) = 0 := by
      rcases hq.sub.inH_bool h with h0 | h1
      · exact h0
      · exfalso
        have : memH P base mem (u, v) = true :=
          (memH_eq_true_iff hq.pool hq.sub u v).mpr ⟨h, h1, hu, hv⟩
        rw [this] at hH; cases hH
    have hl2 := hq.maint.l2_scan h hal hin0
    rw [hu, hv] at hl2
    have hl1L : mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) ≤ P.gamma :=
      sub_le_of_empty_queue hq.scL_empty (hq.sub.inScL_iff u).2 (hq.maint.l1_queuedL u)
    have hl1R : mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) ≤ P.gamma :=
      sub_le_of_empty_queue hq.scR_empty (hq.sub.inScR_iff v).2 (hq.maint.l1_queuedR v)
    have hgeL := hq.sub.scanDegL_ge u
    have hgeR := hq.sub.scanDegR_ge v
    unfold Params.betaLo
    omega

private theorem MatchInv.isMatching {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hm : MatchInv P base mem) :
    IsMatching (memGraph P base mem) (memMatching P base mem) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨u, v⟩ he
    have hml := (Finset.mem_filter.mp he).2
    obtain ⟨h, hinM, hu, hv⟩ := (hm.matchL_iff u v).mp hml
    exact (memGraph_eq_true_iff hp u v).mpr ⟨h, hm.inM_alive h hinM, hu, hv⟩
  · intro u v₁ v₂ h₁ h₂
    have hm₁ : mem (aMatchL P base + u.val) = v₁.val + 1 := (Finset.mem_filter.mp h₁).2
    have hm₂ : mem (aMatchL P base + u.val) = v₂.val + 1 := (Finset.mem_filter.mp h₂).2
    exact Fin.ext (by omega)
  · intro u₁ u₂ v h₁ h₂
    obtain ⟨h₁', hin₁, hu₁, hv₁⟩ := (hm.matchL_iff u₁ v).mp (Finset.mem_filter.mp h₁).2
    obtain ⟨h₂', hin₂, hu₂, hv₂⟩ := (hm.matchL_iff u₂ v).mp (Finset.mem_filter.mp h₂).2
    have heq := hm.match_uniqueR h₁' h₂' hin₁ hin₂ (hv₁.trans hv₂.symm)
    subst heq
    exact Fin.ext (hu₁.symm.trans hu₂)

private theorem MatchInv.card_memMatching {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hm : MatchInv P base mem) :
    (memMatching P base mem).card = mem (base + sMatchCard) := by
  have hcard : (memMatching P base mem).card = (Finset.range (mem (base + sMatchCard))).card := by
    refine Finset.card_bij
      (fun e he =>
        let h := Classical.choose ((hm.matchL_iff e.fst e.snd).mp (Finset.mem_filter.mp he).2)
        mem (aPosM P base + h.val)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      have hh := Classical.choose_spec ((hm.matchL_iff u v).mp (Finset.mem_filter.mp he).2)
      exact Finset.mem_range.mpr (hm.posM_valid _ hh.1).1
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      have hh₁ := Classical.choose_spec ((hm.matchL_iff u₁ v₁).mp (Finset.mem_filter.mp h₁).2)
      have hh₂ := Classical.choose_spec ((hm.matchL_iff u₂ v₂).mp (Finset.mem_filter.mp h₂).2)
      have hpm₁ := hm.posM_valid _ hh₁.1
      have hpm₂ := hm.posM_valid _ hh₂.1
      have he12 : Classical.choose ((hm.matchL_iff u₁ v₁).mp (Finset.mem_filter.mp h₁).2) =
          Classical.choose ((hm.matchL_iff u₂ v₂).mp (Finset.mem_filter.mp h₂).2) :=
        Fin.ext (by rw [← hpm₁.2, ← hpm₂.2, heq])
      rw [he12] at hh₁
      exact Prod.ext (Fin.ext (hh₁.2.1.symm.trans hh₂.2.1))
        (Fin.ext (hh₁.2.2.symm.trans hh₂.2.2))
    · intro i hi
      obtain ⟨h, hme, hinM, hposM⟩ := hm.matchEdges_valid i (Finset.mem_range.mp hi)
      have hal := hm.inM_alive h hinM
      have hends := hp.ends_lt h hal
      let u : Fin P.nL := ⟨mem (aUEnd P base + h.val), hends.1⟩
      let v : Fin P.nR := ⟨mem (aVEnd P base + h.val), hends.2⟩
      have hmem : (u, v) ∈ memMatching P base mem := by
        simp only [memMatching, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hm.matchL_iff u v).mpr ⟨h, hinM, rfl, rfl⟩
      refine ⟨(u, v), hmem, ?_⟩
      have hh' := Classical.choose_spec ((hm.matchL_iff u v).mp (Finset.mem_filter.mp hmem).2)
      have heq_h : _ = h := hm.match_uniqueL _ h hh'.1 hinM hh'.2.1
      rw [heq_h, hposM]
  simpa only [Finset.card_range] using hcard

private theorem QuiescentInv.approx_bound {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hq : QuiescentInv P base mem) :
    ∀ M' : Finset (Fin P.nL × Fin P.nR),
      IsMatching (memGraph P base mem) M' →
      P.approxNum * M'.card ≤ P.approxDen * (memMatching P base mem).card := by
  intro M' hM'
  obtain ⟨G₀, M₀, htau, _, hEp0, hloss, hadd⟩ := hq.epoch.witness
  have hd_le : (mem (base + sEpochTau) - mem (base + sEpochRem)) * P.epochR ≤ M₀.card := by
    have h1 : (mem (base + sEpochTau) - mem (base + sEpochRem)) * P.epochR ≤
        mem (base + sEpochTau) * P.epochR := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : mem (base + sEpochTau) * P.epochR ≤ M₀.card := by
      rw [htau]; exact Nat.div_mul_le_self _ _
    exact h1.trans h2
  have happrox := epoch_approx_preserved P.hR hd_le hloss hadd hEp0 hM'
  simpa only [Params.approxNum, Params.approxDen] using happrox

private def QuiescentInv.abstractState {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hq : QuiescentInv P base mem) : AbstractState P where
  graph := memGraph P base mem
  handleEdge := memHandleEdge P base mem
  matching := memMatching P base mem
  isMatching := hq.matchInv.isMatching hq.pool
  approx_bound := hq.approx_bound

private theorem QuiescentInv.numH_le_of_epoch_step {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem)
    (hEDCS : IsEDCS (memGraph P base mem) (memH P base mem) P.beta P.betaLo)
    {G₀ : Fin P.nL × Fin P.nR → Bool} {M₀ : Finset (Fin P.nL × Fin P.nR)}
    (htau : mem (base + sEpochTau) = M₀.card / P.epochR)
    (hEp0 : ∀ M' : Finset (Fin P.nL × Fin P.nR), IsMatching G₀ M' →
      2 * P.phasesK * P.betaLo * M'.card ≤
        (P.phasesK + 1) * (2 * P.beta + P.betaLo) * M₀.card)
    (hG_add : (edgeSet (memGraph P base mem) \ edgeSet G₀).card ≤ mem (base + sEpochTau) + 1) :
    mem (base + sNumH) ≤
      P.beta * (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by
  rw [← card_edgeSet_memH_eq hp hs]
  obtain ⟨M_H, _, hMH, _, _⟩ := exists_maxMatching_eq_minVertexCover (memH P base mem)
  have hH_le := card_edgeSet_le_beta_mul_maxMatching hEDCS.upper hMH
  have hMH_G : IsMatching (memGraph P base mem) M_H :=
    ⟨fun e he => hEDCS.sub e (hMH.1.1 e he), hMH.1.2⟩
  obtain ⟨M_old, hMold_M, hsplit⟩ := exists_matching_split_old (G₀ := G₀) hMH_G
  have hMH_split : M_H.card ≤ M_old.card + (mem (base + sEpochTau) + 1) :=
    hsplit.trans (Nat.add_le_add_left hG_add _)
  have hMold_le_rf : M_old.card ≤ P.ratioFactor * M₀.card := by
    have h0 := hEp0 M_old hMold_M
    have hK_le : P.phasesK + 1 ≤ 2 * P.phasesK := by have := P.hK; omega
    have hK_pos : 0 < P.phasesK := by have := P.hK; omega
    have hblo_pos : 0 < P.betaLo := P.betaLo_pos
    have h1 : P.betaLo * M_old.card ≤ (2 * P.beta + P.betaLo) * M₀.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * P.phasesK by omega)
      calc 2 * P.phasesK * (P.betaLo * M_old.card)
          = 2 * P.phasesK * P.betaLo * M_old.card := by ring
        _ ≤ (P.phasesK + 1) * (2 * P.beta + P.betaLo) * M₀.card := h0
        _ ≤ (2 * P.phasesK) * (2 * P.beta + P.betaLo) * M₀.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_le)
        _ = 2 * P.phasesK * ((2 * P.beta + P.betaLo) * M₀.card) := by ring
    have hrf : 2 * P.beta + P.betaLo ≤ P.betaLo * P.ratioFactor := by
      unfold Params.ratioFactor
      have hlt := Nat.lt_div_mul_add (a := 2 * P.beta + 2 * P.betaLo) (b := P.betaLo) hblo_pos
      have hr : P.betaLo * ((2 * P.beta + 2 * P.betaLo) / P.betaLo + 1) =
          (2 * P.beta + 2 * P.betaLo) / P.betaLo * P.betaLo + P.betaLo := by ring
      omega
    apply Nat.le_of_mul_le_mul_left _ hblo_pos
    calc P.betaLo * M_old.card
        ≤ (2 * P.beta + P.betaLo) * M₀.card := h1
      _ ≤ (P.betaLo * P.ratioFactor) * M₀.card := Nat.mul_le_mul_right _ hrf
      _ = P.betaLo * (P.ratioFactor * M₀.card) := by ring
  have hM0_le : M₀.card ≤ P.epochR * (mem (base + sEpochTau) + 1) := by
    have hRpos : 0 < P.epochR := by have := P.hR; omega
    have hlt := Nat.lt_div_mul_add (a := M₀.card) (b := P.epochR) hRpos
    rw [← htau] at hlt
    have hr : P.epochR * (mem (base + sEpochTau) + 1) =
        mem (base + sEpochTau) * P.epochR + P.epochR := by ring
    omega
  have hMH_le : M_H.card ≤ (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by
    have h1 := Nat.mul_le_mul_left P.ratioFactor hM0_le
    have hr : P.ratioFactor * (P.epochR * (mem (base + sEpochTau) + 1)) +
        (mem (base + sEpochTau) + 1) =
        (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by ring
    omega
  calc (edgeSet (memH P base mem)).card
      ≤ P.beta * M_H.card := hH_le
    _ ≤ P.beta * ((P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1)) :=
        Nat.mul_le_mul_left P.beta hMH_le
    _ = P.beta * (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by ring

local macro "edcs_addr" : tactic =>
  `(tactic| (
    dsimp only [sNL, sNR, sMaxE, sBeta, sBetaScan, sGamma, sPhasesK, sEpochR,
      sBump, sFreeTop, sNumG, sNumH, sActLCnt, sActRCnt, sOvLLen, sOvRLen,
      sScLLen, sScRLen, sMatchCard, sEpochRem, sEpochTau,
      pUEnd, pVEnd, pAlive, pInH, pPrevL, pNextL, pPrevR, pNextR,
      pPosHL, pPosHR, pInM, pPosM, pMatchEdges, pFreeStack,
      pHeadL, pDegHL, pScanDegL, pActL, pActLPos, pMatchL, pOvStackL, pInOvL, pScStackL, pInScL,
      pHeadR, pDegHR, pScanDegR, pActR, pActRPos, pMatchR, pOvStackR, pInOvR, pScStackR, pInScR,
      pAdjHL, pAdjHR, pHK,
      aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack,
      aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL, aOvStackL, aInOvL, aScStackL, aInScL,
      aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR, aOvStackR, aInOvR, aScStackR, aInScR,
      aAdjHL, aAdjHR, aHK, aRightBase, aLeftBase, Params.space, Params.wordBound]
    omega))

/-- Footprint congruence: `memPot` depends only on memory addresses in `[base, base + P.space)`. -/
private theorem memPot_congr {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (heq : ∀ a ∈ (Block.mk base P.space).footprint, mem' a = mem a) :
    memPot P base mem' = memPot P base mem := by
  have hmem : ∀ a, base ≤ a → a < base + P.space → mem' a = mem a :=
    fun a h1 h2 => heq a (Block.mem_footprint.mpr ⟨h1, h2⟩)
  have hslot : ∀ s < 64, mem' (base + s) = mem (base + s) := fun s hs =>
    hmem _ (by omega) (by edcs_addr)
  have harr : ∀ (off cap : ℕ), base ≤ off → off + cap ≤ base + P.space →
      ∀ i : Fin cap, mem' (off + i.val) = mem (off + i.val) :=
    fun off cap h1 h2 i => hmem _ (by omega) (by have := i.isLt; omega)
  unfold memPot memPotMaint memPotEpoch
  rw [hslot sNumG (by decide), hslot sNumH (by decide), hslot sOvLLen (by decide),
    hslot sOvRLen (by decide), hslot sScLLen (by decide), hslot sScRLen (by decide),
    hslot sEpochTau (by decide), hslot sEpochRem (by decide)]
  simp only [harr (aDegHL P base) P.nL (by edcs_addr) (by edcs_addr),
    harr (aDegHR P base) P.nR (by edcs_addr) (by edcs_addr),
    harr (aScanDegL P base) P.nL (by edcs_addr) (by edcs_addr),
    harr (aScanDegR P base) P.nR (by edcs_addr) (by edcs_addr)]

private theorem zero_mem_quiescent {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hhdr : HdrInv P base mem)
    (hz_mut : ∀ s, 8 ≤ s → s ≤ 20 → mem (base + s) = 0)
    (hz_arr : ∀ a, base + 64 ≤ a → a < base + P.space → mem a = 0) :
    QuiescentInv P base mem ∧
      memGraph P base mem = (initState P).graph ∧
      memHandleEdge P base mem = (initState P).handleEdge ∧
      memMatching P base mem = (initState P).matching ∧
      memPot P base mem = 0 := by
  have hz_fin : ∀ (off cap : ℕ), base + 64 ≤ off → off + cap ≤ base + P.space →
      ∀ i : Fin cap, mem (off + i.val) = 0 :=
    fun off cap h1 h2 i => hz_arr _ (by omega) (by have := i.isLt; omega)
  have hal0 : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 0 :=
    hz_fin _ _ (by edcs_addr) (by edcs_addr)
  have hdL0 : ∀ u : Fin P.nL, mem (aDegHL P base + u.val) = 0 :=
    hz_fin _ _ (by edcs_addr) (by edcs_addr)
  have hdR0 : ∀ v : Fin P.nR, mem (aDegHR P base + v.val) = 0 :=
    hz_fin _ _ (by edcs_addr) (by edcs_addr)
  have hsL0 : ∀ u : Fin P.nL, mem (aScanDegL P base + u.val) = 0 :=
    hz_fin _ _ (by edcs_addr) (by edcs_addr)
  have hsR0 : ∀ v : Fin P.nR, mem (aScanDegR P base + v.val) = 0 :=
    hz_fin _ _ (by edcs_addr) (by edcs_addr)
  have hmL0 : ∀ u : Fin P.nL, mem (aMatchL P base + u.val) = 0 :=
    hz_fin _ _ (by edcs_addr) (by edcs_addr)
  have hpool : PoolInv P base mem := by
    have hbump0 : mem (base + sBump) = 0 := hz_mut sBump (by decide) (by decide)
    have hft0 : mem (base + sFreeTop) = 0 := hz_mut sFreeTop (by decide) (by decide)
    have hng0 : mem (base + sNumG) = 0 := hz_mut sNumG (by decide) (by decide)
    have hnil_list : ∀ {head : ℕ} {prev next : ℕ → ℕ} {aEnd target : ℕ}, head = 0 →
        ∃ xs, DLChain head prev next xs ∧
          ∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges, h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧
            mem (aEnd + h.val) = target := by
      intro head prev next aEnd target h0
      refine ⟨[], ⟨List.nodup_nil, h0, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun k => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro h _ ha; rw [hal0 h] at ha; omega
    refine ⟨by omega, by omega, fun i hi => by omega, fun i _ hi => by omega,
      fun h => Or.inl (hal0 h), fun h ha => by rw [hal0 h] at ha; omega,
      fun h hlt => by omega, fun h ha => by rw [hal0 h] at ha; omega,
      fun h₁ _ ha => by rw [hal0 h₁] at ha; omega, ?_,
      fun u => hnil_list (hz_fin (aHeadL P base) P.nL (by edcs_addr) (by edcs_addr) u),
      fun v => hnil_list (hz_fin (aHeadR P base) P.nR (by edcs_addr) (by edcs_addr) v)⟩
    · rw [hng0]; symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h _; rw [hal0 h]; decide
  have hsub : SubgraphInv P base mem := by
    have hinH0 : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 0 :=
      hz_fin _ _ (by edcs_addr) (by edcs_addr)
    have hnh0 : mem (base + sNumH) = 0 := hz_mut sNumH (by decide) (by decide)
    have hacL0 : mem (base + sActLCnt) = 0 := hz_mut sActLCnt (by decide) (by decide)
    have hacR0 : mem (base + sActRCnt) = 0 := hz_mut sActRCnt (by decide) (by decide)
    have hovL0 : mem (base + sOvLLen) = 0 := hz_mut sOvLLen (by decide) (by decide)
    have hovR0 : mem (base + sOvRLen) = 0 := hz_mut sOvRLen (by decide) (by decide)
    have hscL0 : mem (base + sScLLen) = 0 := hz_mut sScLLen (by decide) (by decide)
    have hscR0 : mem (base + sScRLen) = 0 := hz_mut sScRLen (by decide) (by decide)
    have hzero_flag : ∀ {flag len : ℕ} {S : ℕ → ℕ} {v : ℕ},
        flag = 0 → len = 0 → (flag = 0 ∨ flag = 1) ∧ (flag = 1 ↔ ∃ i < len, S i = v) :=
      fun hf hl => ⟨Or.inl hf, by rw [hf, hl]; simp⟩
    refine ⟨fun h => Or.inl (hinH0 h), fun h ha => by rw [hinH0 h] at ha; omega, ?_,
      fun u => by rw [hdL0 u]; omega, fun v => by rw [hdR0 v]; omega,
      fun u => by rw [hdL0 u, hsL0 u], fun u => by rw [hsL0 u]; omega,
      fun v => by rw [hdR0 v, hsR0 v], fun v => by rw [hsR0 v]; omega,
      fun u p hp => by rw [hdL0 u] at hp; omega,
      fun h ha => by rw [hinH0 h] at ha; omega,
      fun v p hp => by rw [hdR0 v] at hp; omega,
      fun h ha => by rw [hinH0 h] at ha; omega,
      by omega, fun i hi => by omega,
      fun u => ⟨fun _ => hz_fin (aActLPos P base) P.nL (by edcs_addr) (by edcs_addr) u,
        fun hpos => by rw [hdL0 u] at hpos; omega⟩,
      by omega, fun j hj => by omega,
      fun v => ⟨fun _ => hz_fin (aActRPos P base) P.nR (by edcs_addr) (by edcs_addr) v,
        fun hpos => by rw [hdR0 v] at hpos; omega⟩,
      by omega, fun i hi => by omega, fun i _ hi => by omega,
      fun u => hzero_flag (hz_fin (aInOvL P base) P.nL (by edcs_addr) (by edcs_addr) u) hovL0,
      by omega, fun i hi => by omega, fun i _ hi => by omega,
      fun v => hzero_flag (hz_fin (aInOvR P base) P.nR (by edcs_addr) (by edcs_addr) v) hovR0,
      by omega, fun i hi => by omega, fun i _ hi => by omega,
      fun u => hzero_flag (hz_fin (aInScL P base) P.nL (by edcs_addr) (by edcs_addr) u) hscL0,
      by omega, fun i hi => by omega, fun i _ hi => by omega,
      fun v => hzero_flag (hz_fin (aInScR P base) P.nR (by edcs_addr) (by edcs_addr) v) hscR0⟩
    · rw [hnh0]; symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h _; rw [hinH0 h]; decide
  have hmaint : EDCSMaintInv P base mem :=
    ⟨fun h ha => by rw [hal0 h] at ha; omega,
     fun u hgt => by rw [hsL0 u] at hgt; omega,
     fun v hgt => by rw [hsR0 v] at hgt; omega,
     fun h ha => by rw [hal0 h] at ha; omega⟩
  have hmatch : MatchInv P base mem := by
    have hinM0 : ∀ h : Fin P.maxEdges, mem (aInM P base + h.val) = 0 :=
      hz_fin _ _ (by edcs_addr) (by edcs_addr)
    have hmc0 : mem (base + sMatchCard) = 0 := hz_mut sMatchCard (by decide) (by decide)
    have hmR0 : ∀ v : Fin P.nR, mem (aMatchR P base + v.val) = 0 :=
      hz_fin _ _ (by edcs_addr) (by edcs_addr)
    refine ⟨fun h => Or.inl (hinM0 h), fun h ha => by rw [hinM0 h] at ha; omega, by omega,
      fun i hi => by omega, fun h ha => by rw [hinM0 h] at ha; omega,
      fun u v => ⟨fun h => by rw [hmL0 u] at h; omega,
        fun ⟨h, ha, _⟩ => by rw [hinM0 h] at ha; omega⟩,
      fun u => by rw [hmL0 u]; omega,
      fun u v => ⟨fun h => by rw [hmR0 v] at h; omega,
        fun ⟨h, ha, _⟩ => by rw [hinM0 h] at ha; omega⟩,
      fun v => by rw [hmR0 v]; omega,
      fun h₁ _ ha => by rw [hinM0 h₁] at ha; omega,
      fun h₁ _ ha => by rw [hinM0 h₁] at ha; omega⟩
  have hhe_empty : memHandleEdge P base mem = fun _ => none := by
    funext h; simp [memHandleEdge, hal0 h]
  have hgr_empty : memGraph P base mem = fun _ => false := by
    funext e; simp [memGraph, hhe_empty]
  have hmt_empty : memMatching P base mem = ∅ := by
    ext ⟨u, v⟩; simp [memMatching, hmL0 u]
  have hepoch : EpochInv P base mem := by
    have hrem0 : mem (base + sEpochRem) = 0 := hz_mut sEpochRem (by decide) (by decide)
    have htau0 : mem (base + sEpochTau) = 0 := hz_mut sEpochTau (by decide) (by decide)
    refine ⟨by omega, ⟨fun _ => false, ∅, ?_, (initState P).isMatching, ?_, by simp, ?_⟩⟩
    · rw [htau0]; simp
    · intro M' hM'
      have h0 : M' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
        have := hM'.1 e he; simp at this
      rw [h0]; simp
    · rw [hgr_empty]; simp
  have hpot0 : memPot P base mem = 0 := by
    unfold memPot memPotMaint memPotEpoch
    rw [hz_mut sNumG (by decide) (by decide), hz_mut sNumH (by decide) (by decide),
      hz_mut sOvLLen (by decide) (by decide), hz_mut sOvRLen (by decide) (by decide),
      hz_mut sScLLen (by decide) (by decide), hz_mut sScRLen (by decide) (by decide),
      hz_mut sEpochTau (by decide) (by decide), hz_mut sEpochRem (by decide) (by decide)]
    simp [hdL0, hdR0, hsL0, hsR0]
  exact ⟨⟨hhdr, hpool, hsub, hmaint, hmatch, hepoch,
      hz_mut sOvLLen (by decide) (by decide), hz_mut sOvRLen (by decide) (by decide),
      hz_mut sScLLen (by decide) (by decide), hz_mut sScRLen (by decide) (by decide)⟩,
    hgr_empty, hhe_empty, hmt_empty, hpot0⟩

private theorem ptrSlotVal_edge (P : Params) (base : ℕ) {s : ℕ} (h1 : 21 ≤ s) (h2 : s < 35) :
    base + 64 + (s - 21) * P.maxEdges = ptrSlotVal P base s := by
  interval_cases s <;>
    simp only [ptrSlotVal, aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack] <;> omega

private theorem ptrSlotVal_left (P : Params) (base : ℕ) {s : ℕ} (h1 : 35 ≤ s) (h2 : s < 45) :
    aLeftBase P base + (s - 35) * P.nL = ptrSlotVal P base s := by
  interval_cases s <;>
    simp only [ptrSlotVal, aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL,
      aOvStackL, aInOvL, aScStackL, aInScL] <;> omega

private theorem ptrSlotVal_right (P : Params) (base : ℕ) {s : ℕ} (h1 : 45 ≤ s) (h2 : s < 55) :
    aRightBase P base + (s - 45) * P.nR = ptrSlotVal P base s := by
  interval_cases s <;>
    simp only [ptrSlotVal, aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR,
      aOvStackR, aInOvR, aScStackR, aInScR] <;> omega

private theorem exec_storeHdr_step {w base slot val : ℕ} {src : Fin 48} {x : Data 48}
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hv : x.regs src = val)
    (hfit : Fits w (base + slot)) :
    ∃ y, ExecWithin w (storeHdr slot src) x y 3 ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      y.mem (base + slot) = val ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) := by
  refine ⟨(x.set rPtr (base + slot)).write (base + slot) (x.regs src),
    exec_storeHdr hsrc hb hfit, fun i hi => by simp [Data.write, Data.set, hi],
    by simp [Data.write, Data.set, hv], fun a ha => by simp [Data.write, Data.set, ha]⟩

private theorem exec_initHdrParamsCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hfr : x.regs rFrontier = base + P.space)
    (h1 : x.regs rOne = 1)
    (hp0 : x.regs rP0 = P.nL) (hp1 : x.regs rP1 = P.nR) (hp2 : x.regs rP2 = P.maxEdges)
    (hp3 : x.regs rP3 = P.beta) (hp4 : x.regs rP4 = P.betaScan) (hp5 : x.regs rP5 = P.gamma)
    (hp6 : x.regs rP6 = P.phasesK) (hp7 : x.regs rP7 = P.epochR) :
    ∃ y, ExecWithin w initHdrParamsCode x y 24 ∧
      y.regs rBase = base ∧ y.regs rFrontier = base + P.space ∧ y.regs rOne = 1 ∧
      y.regs rP0 = P.nL ∧ y.regs rP1 = P.nR ∧ y.regs rP2 = P.maxEdges ∧
      y.regs rP4 = P.betaScan ∧
      y.mem (base + 0) = P.nL ∧ y.mem (base + 1) = P.nR ∧ y.mem (base + 2) = P.maxEdges ∧
      y.mem (base + 3) = P.beta ∧ y.mem (base + 4) = P.betaScan ∧ y.mem (base + 5) = P.gamma ∧
      y.mem (base + 6) = P.phasesK ∧ y.mem (base + 7) = P.epochR ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 8) → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by unfold Params.wordBound; omega)
  have hsp_eq : P.space = 64 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      2 * P.nL * P.betaScan + P.nR * P.betaScan + 16 := rfl
  obtain ⟨y0, e0, r0, m0, f0⟩ := exec_storeHdr_step (slot := 0) (by decide) hb hp0
    (hfit_sp.of_le (by omega))
  obtain ⟨y1, e1, r1, m1, f1⟩ := exec_storeHdr_step (slot := 1) (by decide)
    ((r0 rBase (by decide)).trans hb) ((r0 rP1 (by decide)).trans hp1) (hfit_sp.of_le (by omega))
  obtain ⟨y2, e2, r2, m2, f2⟩ := exec_storeHdr_step (slot := 2) (by decide)
    ((r1 rBase (by decide)).trans ((r0 rBase (by decide)).trans hb))
    ((r1 rP2 (by decide)).trans ((r0 rP2 (by decide)).trans hp2)) (hfit_sp.of_le (by omega))
  obtain ⟨y3, e3, r3, m3, f3⟩ := exec_storeHdr_step (slot := 3) (by decide)
    ((r2 rBase (by decide)).trans ((r1 rBase (by decide)).trans ((r0 rBase (by decide)).trans hb)))
    ((r2 rP3 (by decide)).trans ((r1 rP3 (by decide)).trans ((r0 rP3 (by decide)).trans hp3)))
    (hfit_sp.of_le (by omega))
  obtain ⟨y4, e4, r4, m4, f4⟩ := exec_storeHdr_step (slot := 4) (by decide)
    ((r3 rBase (by decide)).trans ((r2 rBase (by decide)).trans
      ((r1 rBase (by decide)).trans ((r0 rBase (by decide)).trans hb))))
    ((r3 rP4 (by decide)).trans ((r2 rP4 (by decide)).trans
      ((r1 rP4 (by decide)).trans ((r0 rP4 (by decide)).trans hp4))))
    (hfit_sp.of_le (by omega))
  obtain ⟨y5, e5, r5, m5, f5⟩ := exec_storeHdr_step (slot := 5) (by decide)
    ((r4 rBase (by decide)).trans ((r3 rBase (by decide)).trans ((r2 rBase (by decide)).trans
      ((r1 rBase (by decide)).trans ((r0 rBase (by decide)).trans hb)))))
    ((r4 rP5 (by decide)).trans ((r3 rP5 (by decide)).trans ((r2 rP5 (by decide)).trans
      ((r1 rP5 (by decide)).trans ((r0 rP5 (by decide)).trans hp5)))))
    (hfit_sp.of_le (by omega))
  obtain ⟨y6, e6, r6, m6, f6⟩ := exec_storeHdr_step (slot := 6) (by decide)
    ((r5 rBase (by decide)).trans ((r4 rBase (by decide)).trans ((r3 rBase (by decide)).trans
      ((r2 rBase (by decide)).trans ((r1 rBase (by decide)).trans
        ((r0 rBase (by decide)).trans hb))))))
    ((r5 rP6 (by decide)).trans ((r4 rP6 (by decide)).trans ((r3 rP6 (by decide)).trans
      ((r2 rP6 (by decide)).trans ((r1 rP6 (by decide)).trans
        ((r0 rP6 (by decide)).trans hp6))))))
    (hfit_sp.of_le (by omega))
  obtain ⟨y7, e7, r7, m7, f7⟩ := exec_storeHdr_step (slot := 7) (by decide)
    ((r6 rBase (by decide)).trans ((r5 rBase (by decide)).trans ((r4 rBase (by decide)).trans
      ((r3 rBase (by decide)).trans ((r2 rBase (by decide)).trans
        ((r1 rBase (by decide)).trans ((r0 rBase (by decide)).trans hb)))))))
    ((r6 rP7 (by decide)).trans ((r5 rP7 (by decide)).trans ((r4 rP7 (by decide)).trans
      ((r3 rP7 (by decide)).trans ((r2 rP7 (by decide)).trans
        ((r1 rP7 (by decide)).trans ((r0 rP7 (by decide)).trans hp7)))))))
    (hfit_sp.of_le (by omega))
  have hreg : ∀ i : Fin 48, i ≠ rPtr → y7.regs i = x.regs i := fun i hi =>
    (r7 i hi).trans ((r6 i hi).trans ((r5 i hi).trans ((r4 i hi).trans
      ((r3 i hi).trans ((r2 i hi).trans ((r1 i hi).trans (r0 i hi)))))))
  refine ⟨y7, e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))),
    (hreg rBase (by decide)).trans hb, (hreg rFrontier (by decide)).trans hfr,
    (hreg rOne (by decide)).trans h1, (hreg rP0 (by decide)).trans hp0,
    (hreg rP1 (by decide)).trans hp1, (hreg rP2 (by decide)).trans hp2,
    (hreg rP4 (by decide)).trans hp4,
    (f7 _ (by omega)).trans ((f6 _ (by omega)).trans ((f5 _ (by omega)).trans
      ((f4 _ (by omega)).trans ((f3 _ (by omega)).trans ((f2 _ (by omega)).trans
        ((f1 _ (by omega)).trans m0)))))),
    (f7 _ (by omega)).trans ((f6 _ (by omega)).trans ((f5 _ (by omega)).trans
      ((f4 _ (by omega)).trans ((f3 _ (by omega)).trans ((f2 _ (by omega)).trans m1))))),
    (f7 _ (by omega)).trans ((f6 _ (by omega)).trans ((f5 _ (by omega)).trans
      ((f4 _ (by omega)).trans ((f3 _ (by omega)).trans m2)))),
    (f7 _ (by omega)).trans ((f6 _ (by omega)).trans ((f5 _ (by omega)).trans
      ((f4 _ (by omega)).trans m3))),
    (f7 _ (by omega)).trans ((f6 _ (by omega)).trans ((f5 _ (by omega)).trans m4)),
    (f7 _ (by omega)).trans ((f6 _ (by omega)).trans m5),
    (f7 _ (by omega)).trans m6, m7,
    fun a ha => (f7 a (by omega)).trans ((f6 a (by omega)).trans ((f5 a (by omega)).trans
      ((f4 a (by omega)).trans ((f3 a (by omega)).trans ((f2 a (by omega)).trans
        ((f1 a (by omega)).trans (f0 a (by omega))))))))⟩

private theorem exec_initAdjHKPtrsCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hfr : x.regs rFrontier = base + P.space)
    (hp0 : x.regs rP0 = P.nL) (hp1 : x.regs rP1 = P.nR) (hp4 : x.regs rP4 = P.betaScan)
    (hval : x.regs rVal = aAdjHL P base) :
    ∃ y, ExecWithin w initAdjHKPtrsCode x y 13 ∧
      y.regs rBase = base ∧ y.regs rFrontier = base + P.space ∧
      y.mem (base + 55) = aAdjHL P base ∧
      y.mem (base + 56) = aAdjHR P base ∧
      y.mem (base + 57) = aHK P base ∧
      (∀ a, a ≠ base + 55 → a ≠ base + 56 → a ≠ base + 57 → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by unfold Params.wordBound; omega)
  have hsp_eq : P.space = 64 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      2 * P.nL * P.betaScan + P.nR * P.betaScan + 16 := rfl
  have hfit_nlb : Fits w (P.nL * P.betaScan) := hfit_sp.of_le (by
    have : P.nL * P.betaScan ≤ 2 * P.nL * P.betaScan := by nlinarith
    omega)
  have hfit_adjHR : Fits w (aAdjHL P base + P.nL * P.betaScan) := hfit_sp.of_le (by
    unfold aAdjHL aRightBase aLeftBase
    have : P.nL * P.betaScan ≤ 2 * P.nL * P.betaScan := by nlinarith
    omega)
  have hfit_nrb : Fits w (P.nR * P.betaScan) := hfit_sp.of_le (by omega)
  have hfit_aHK : Fits w (aAdjHR P base + P.nR * P.betaScan) := hfit_sp.of_le (by
    unfold aAdjHR aAdjHL aRightBase aLeftBase
    have : P.nL * P.betaScan ≤ 2 * P.nL * P.betaScan := by nlinarith
    omega)
  have s1 := exec_storeHdr (w := w) (base := base) (slot := 55) (src := rVal) (x := x)
    (by decide) hb (hfit_sp.of_le (by omega))
  have s2 : ExecWithin w (ram[ rVal2 ← rP0 * rP4; rVal ← rVal + rVal2 ] : Code .standard 48)
      ((x.set rPtr (base + 55)).write (base + 55) (x.regs rVal))
      ((((x.set rPtr (base + 55)).write (base + 55) (x.regs rVal)).set rVal2
        (P.nL * P.betaScan)).set rVal (aAdjHR P base)) 2 := by
    refine WP.execWithin ?_
    wram_exec [hp0, hp4, hval, hfit_nlb, hfit_adjHR]
    rfl
  have s3 := exec_storeHdr (w := w) (base := base) (slot := 56) (src := rVal)
    (x := (((x.set rPtr (base + 55)).write (base + 55) (x.regs rVal)).set rVal2
      (P.nL * P.betaScan)).set rVal (aAdjHR P base))
    (by decide) (by wram_simp [hb]) (hfit_sp.of_le (by omega))
  have s4 : ExecWithin w (ram[ rVal2 ← rP1 * rP4; rVal ← rVal + rVal2 ] : Code .standard 48)
      ((((((x.set rPtr (base + 55)).write (base + 55) (x.regs rVal)).set rVal2
        (P.nL * P.betaScan)).set rVal (aAdjHR P base)).set rPtr (base + 56)).write (base + 56)
        (aAdjHR P base))
      ((((((((x.set rPtr (base + 55)).write (base + 55) (x.regs rVal)).set rVal2
        (P.nL * P.betaScan)).set rVal (aAdjHR P base)).set rPtr (base + 56)).write (base + 56)
        (aAdjHR P base)).set rVal2 (P.nR * P.betaScan)).set rVal (aHK P base)) 2 := by
    refine WP.execWithin ?_
    wram_exec [hp1, hp4, hfit_nrb, hfit_aHK]
    rfl
  have s5 := exec_storeHdr (w := w) (base := base) (slot := 57) (src := rVal)
    (x := (((((((x.set rPtr (base + 55)).write (base + 55) (x.regs rVal)).set rVal2
      (P.nL * P.betaScan)).set rVal (aAdjHR P base)).set rPtr (base + 56)).write (base + 56)
      (aAdjHR P base)).set rVal2 (P.nR * P.betaScan)).set rVal (aHK P base))
    (by decide) (by wram_simp [hb]) (hfit_sp.of_le (by omega))
  refine ⟨_, (s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by omega),
    by wram_simp [hb], by wram_simp [hfr],
    by wram_simp [hval], by wram_simp, by wram_simp,
    fun a h55 h56 h57 => by
      simp only [Data.write, Data.set, Function.update_of_ne h57, Function.update_of_ne h56,
        Function.update_of_ne h55]⟩

private theorem initSetup_build_hdr {P : Params} {base : ℕ} {mem x2mem : ℕ → ℕ}
    (hm0 : x2mem (base + 0) = P.nL) (hm1 : x2mem (base + 1) = P.nR)
    (hm2 : x2mem (base + 2) = P.maxEdges) (hm3 : x2mem (base + 3) = P.beta)
    (hm4 : x2mem (base + 4) = P.betaScan) (hm5 : x2mem (base + 5) = P.gamma)
    (hm6 : x2mem (base + 6) = P.phasesK) (hm7 : x2mem (base + 7) = P.epochR)
    (hlo : ∀ s < 8, mem (base + s) = x2mem (base + s))
    (h4 : ∀ s, 21 ≤ s → s < 35 → mem (base + s) = base + 64 + (s - 21) * P.maxEdges)
    (h5 : ∀ s, 35 ≤ s → s < 45 → mem (base + s) = aLeftBase P base + (s - 35) * P.nL)
    (h6 : ∀ s, 45 ≤ s → s < 55 → mem (base + s) = aRightBase P base + (s - 45) * P.nR)
    (hm55 : mem (base + 55) = aAdjHL P base)
    (hm56 : mem (base + 56) = aAdjHR P base)
    (hm57 : mem (base + 57) = aHK P base) :
    HdrInv P base mem := by
  refine ⟨(hlo 0 (by omega)).trans hm0, (hlo 1 (by omega)).trans hm1,
    (hlo 2 (by omega)).trans hm2, (hlo 3 (by omega)).trans hm3,
    (hlo 4 (by omega)).trans hm4, (hlo 5 (by omega)).trans hm5,
    (hlo 6 (by omega)).trans hm6, (hlo 7 (by omega)).trans hm7, ?_⟩
  intro s hs1 hs2
  by_cases h55 : s < 55
  · by_cases h35 : s < 35
    · exact (h4 s hs1 h35).trans (ptrSlotVal_edge P base hs1 h35)
    · by_cases h45 : s < 45
      · exact (h5 s (by omega) h45).trans (ptrSlotVal_left P base (by omega) h45)
      · exact (h6 s (by omega) h55).trans (ptrSlotVal_right P base (by omega) h55)
  · interval_cases s
    · exact hm55
    · exact hm56
    · exact hm57

private theorem exec_initSetup_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base)
    (hfr : x.regs rFrontier = base + P.space)
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j) :
    ∃ y, ExecWithin w initSetupCode x y 260 ∧
      y.regs rBase = base ∧ y.regs rFrontier = base + P.space ∧
      HdrInv P base y.mem ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 8) → ¬(base + 21 ≤ a ∧ a < base + 58) →
        y.mem a = x.mem a) := by
  have hsp_le : base + P.space ≤ P.wordBound base := by unfold Params.wordBound; omega
  have hfit_sp : Fits w (base + P.space) := hw.of_le hsp_le
  have hsp_eq : P.space = 64 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      2 * P.nL * P.betaScan + P.nR * P.betaScan + 16 := rfl
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := initParamMap_regs hpar
  have he1 : ExecWithin w (ram[ rZero ← #0; rOne ← #1 ] : Code .standard 48) x
      ((x.set rZero 0).set rOne 1) 2 := by
    refine WP.execWithin ?_
    have h0 : Fits w 0 := fits_zero w
    have h1 : Fits w 1 := hfit_sp.of_le (by omega)
    wram_exec [h0, h1]
    rfl
  obtain ⟨x2, he_p, hb2, hfr2, h12, hp02, hp12, hp22, hp42,
    hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hframe2⟩ :=
    exec_initHdrParamsCode hw (x := (x.set rZero 0).set rOne 1)
      (by wram_simp [hb]) (by wram_simp [hfr]) (by wram_simp)
      (by wram_simp [hp0]) (by wram_simp [hp1]) (by wram_simp [hp2]) (by wram_simp [hp3])
      (by wram_simp [hp4]) (by wram_simp [hp5]) (by wram_simp [hp6]) (by wram_simp [hp7])
  have he3 : ExecWithin w (ram[ rVal ← #64; rVal ← rBase + rVal ] : Code .standard 48) x2
      (x2.set rVal (base + 64)) 2 := by
    refine WP.execWithin ?_
    have h64 : Fits w 64 := hfit_sp.of_le (by omega)
    have hb64 : Fits w (base + 64) := hfit_sp.of_le (by omega)
    wram_exec [hb2, h64, hb64]
    ext i
    · by_cases hi : i = rVal
      · subst hi; simp [Data.set]
      · simp [Data.set, hi]
    · rfl
  obtain ⟨x4, he4, hb4, h14, hval4, hregs4, hmem4, hframe4⟩ :=
    exec_initPtrRunCode (w := w) (base := base) (startSlot := 21) (count := 14)
      (startVal := base + 64) (stride := P.maxEdges) (strideReg := rP2) (x :=
        x2.set rVal (base + 64))
      (by decide) (by wram_simp [hb2]) (by wram_simp [h12]) (by wram_simp) (by wram_simp [hp22])
      (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by omega))
  obtain ⟨x5, he5, hb5, h15, hval5, hregs5, hmem5, hframe5⟩ :=
    exec_initPtrRunCode (w := w) (base := base) (startSlot := 35) (count := 10)
      (startVal := aLeftBase P base) (stride := P.nL) (strideReg := rP0)
      (by decide) hb4 h14 (by rw [hval4]; rfl)
      ((hregs4 rP0 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hp02]))
      (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by unfold aLeftBase; omega))
  obtain ⟨x6, he6, hb6, h16, hval6, hregs6, hmem6, hframe6⟩ :=
    exec_initPtrRunCode (w := w) (base := base) (startSlot := 45) (count := 10)
      (startVal := aRightBase P base) (stride := P.nR) (strideReg := rP1)
      (by decide) hb5 h15 (by rw [hval5]; rfl)
      ((hregs5 rP1 (by decide) (by decide) (by decide) (by decide)).trans
        ((hregs4 rP1 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hp12])))
      (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by unfold aRightBase aLeftBase; omega))
  have hp06 : x6.regs rP0 = P.nL :=
    (hregs6 rP0 (by decide) (by decide) (by decide) (by decide)).trans
      ((hregs5 rP0 (by decide) (by decide) (by decide) (by decide)).trans
        ((hregs4 rP0 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hp02])))
  have hp16 : x6.regs rP1 = P.nR :=
    (hregs6 rP1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hregs5 rP1 (by decide) (by decide) (by decide) (by decide)).trans
        ((hregs4 rP1 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hp12])))
  have hp46 : x6.regs rP4 = P.betaScan :=
    (hregs6 rP4 (by decide) (by decide) (by decide) (by decide)).trans
      ((hregs5 rP4 (by decide) (by decide) (by decide) (by decide)).trans
        ((hregs4 rP4 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hp42])))
  have hfr6 : x6.regs rFrontier = base + P.space :=
    (hregs6 rFrontier (by decide) (by decide) (by decide) (by decide)).trans
      ((hregs5 rFrontier (by decide) (by decide) (by decide) (by decide)).trans
        ((hregs4 rFrontier (by decide) (by decide) (by decide) (by decide)).trans
          (by wram_simp [hfr2])))
  obtain ⟨y, he7, hby, hfry, hm55, hm56, hm57, hframe7⟩ :=
    exec_initAdjHKPtrsCode hw hb6 hfr6 hp06 hp16 hp46 hval6
  have he_full : ExecWithin w initSetupCode x y 260 :=
    (he1.seq (he_p.seq (he3.seq (he4.seq (he5.seq (he6.seq he7)))))).mono (by omega)
  clear he1 he_p he3 he4 he5 he6 he7
  have hkeep : ∀ a, ¬(base ≤ a ∧ a < base + 8) → ¬(base + 21 ≤ a ∧ a < base + 58) →
      y.mem a = x.mem a := fun a h1 h2 =>
    (hframe7 a (fun heq => h2 ⟨by omega, by omega⟩) (fun heq => h2 ⟨by omega, by omega⟩)
      (fun heq => h2 ⟨by omega, by omega⟩)).trans
    ((hframe6 a (fun ⟨ha1, ha2⟩ => h2 ⟨by omega, by omega⟩)).trans
    ((hframe5 a (fun ⟨ha1, ha2⟩ => h2 ⟨by omega, by omega⟩)).trans
    ((hframe4 a (fun ⟨ha1, ha2⟩ => h2 ⟨by omega, by omega⟩)).trans (hframe2 a h1))))
  have hhdr : HdrInv P base y.mem := initSetup_build_hdr hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
    (fun s hs =>
      (hframe7 (base + s) (Nat.ne_of_lt (by omega)) (Nat.ne_of_lt (by omega))
        (Nat.ne_of_lt (by omega))).trans
      ((hframe6 (base + s) (fun h => Nat.not_lt_of_le h.1 (by omega))).trans
      ((hframe5 (base + s) (fun h => Nat.not_lt_of_le h.1 (by omega))).trans
      (hframe4 (base + s) (fun h => Nat.not_lt_of_le h.1 (by omega))))))
    (fun s hs1 hs2 => by
      have h1 := (hframe7 (base + s) (Nat.ne_of_lt (by omega)) (Nat.ne_of_lt (by omega))
        (Nat.ne_of_lt (by omega))).trans
        ((hframe6 (base + s) (fun h => Nat.not_lt_of_le h.1 (by omega))).trans
        (hframe5 (base + s) (fun h => Nat.not_lt_of_le h.1 (by omega))))
      have hk : base + s = base + (21 + (s - 21)) := by omega
      exact h1.trans (hk ▸ hmem4 (s - 21) (by omega)))
    (fun s hs1 hs2 => by
      have h1 := (hframe7 (base + s) (Nat.ne_of_lt (by omega)) (Nat.ne_of_lt (by omega))
        (Nat.ne_of_lt (by omega))).trans
        (hframe6 (base + s) (fun h => Nat.not_lt_of_le h.1 (by omega)))
      have hk : base + s = base + (35 + (s - 35)) := by omega
      exact h1.trans (hk ▸ hmem5 (s - 35) (by omega)))
    (fun s hs1 hs2 => by
      have h1 := hframe7 (base + s) (Nat.ne_of_lt (by omega)) (Nat.ne_of_lt (by omega))
        (Nat.ne_of_lt (by omega))
      have hk : base + s = base + (45 + (s - 45)) := by omega
      exact h1.trans (hk ▸ hmem6 (s - 45) (by omega)))
    hm55 hm56 hm57
  exact ⟨y, he_full, hby, hfry, hhdr, hkeep⟩

/-- Execution certificate for `initSetupCode`: on a zeroed `[base, base + P.space)` block with
encoded parameters in `0..7`, `initSetupCode` establishes `Rep P w base (initState P) y` with
zero potential in `≤ 260` `Basis.standard` Word-RAM steps. -/
theorem exec_initSetupCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hbdd : x.Bounded w) (hb : x.regs rBase = base)
    (hfr : x.regs rFrontier = base + P.space)
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j)
    (hzero : ∀ a ∈ (Block.mk base P.space).footprint, x.mem a = 0) :
    ∃ y, ExecWithin w initSetupCode x y 260 ∧
      y.regs rFrontier = base + P.space ∧
      Rep P w base (initState P) y ∧
      memPot P base y.mem ≤ 0 ∧
      Modifies (Block.mk base P.space).footprint x.mem y.mem := by
  obtain ⟨y, he_full, hby, hfry, hhdr, hkeep⟩ := exec_initSetup_raw hw hb hfr hpar
  have hsp_ge : 80 ≤ P.space := by unfold Params.space; omega
  have hzero_rest : ∀ a, (base + 8 ≤ a ∧ a < base + 21) ∨
      (base + 58 ≤ a ∧ a < base + P.space) → y.mem a = 0 := by
    intro a ha
    have hsp_lo : base ≤ a ∧ a < base + P.space := by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    have hnot1 : ¬(base ≤ a ∧ a < base + 8) := by
      rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hnot2 : ¬(base + 21 ≤ a ∧ a < base + 58) := by
      rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    exact (hkeep a hnot1 hnot2).trans (hzero a (Block.mem_footprint.mpr hsp_lo))
  obtain ⟨hq, hgr, hhe, hmt, hpot0⟩ := zero_mem_quiescent hhdr
    (fun s h1 h2 => hzero_rest _ (Or.inl ⟨by omega, by omega⟩))
    (fun a h1 h2 => hzero_rest _ (Or.inr ⟨by omega, by omega⟩))
  have hsp64 : 64 ≤ P.space := by unfold Params.space; omega
  refine ⟨y, he_full, hfry,
    ⟨he_full.bounded hbdd, hby, hq, hgr.symm, hhe.symm, hmt.symm⟩,
    by omega, fun a ha => hkeep a
      (fun ⟨h1, h2⟩ => ha (Block.mem_footprint.mpr ⟨h1, by dsimp only; omega⟩))
      (fun ⟨h1, h2⟩ => ha (Block.mem_footprint.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩))⟩

/-! ### Section 4.6: Step-Level Helpers, Potential Algebra, and Generic Data-Structure Primitives -/

private theorem exec_loadHdr_step {w base slot : ℕ} {dst : Fin 48} {x : Data 48}
    (hdst : dst ≠ rBase) (hb : x.regs rBase = base) (hfit : Fits w (base + slot)) :
    ∃ y, ExecWithin w (loadHdr dst slot) x y 3 ∧
      y.mem = x.mem ∧ y.regs rBase = base ∧ y.regs dst = x.mem (base + slot) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) := by
  refine ⟨(x.set rPtr (base + slot)).set dst (x.mem (base + slot)),
    exec_loadHdr hb hfit, rfl, ?_, by simp [Data.set],
    fun i hi1 hi2 => by simp [Data.set, hi1, hi2]⟩
  have hbp : rBase ≠ rPtr := by decide
  simp [Data.set, hdst.symm, hbp, hb]

private theorem exec_loadArr_step {w base ptrSlot idxVal : ℕ} {dst idx : Fin 48} {x : Data 48}
    (hdst : dst ≠ rBase) (hidx : idx ≠ rPtr) (hb : x.regs rBase = base)
    (hidx_eq : x.regs idx = idxVal)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + idxVal)) :
    ∃ y, ExecWithin w (loadArr dst ptrSlot idx) x y 5 ∧
      y.mem = x.mem ∧ y.regs rBase = base ∧
      y.regs dst = x.mem (x.mem (base + ptrSlot) + idxVal) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) := by
  refine ⟨(x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).set dst
      (x.mem (x.mem (base + ptrSlot) + x.regs idx)),
    exec_loadArr hidx hb hfit_slot (by rwa [hidx_eq]), rfl, ?_, by simp [Data.set, hidx_eq],
    fun i hi1 hi2 => by simp [Data.set, hi1, hi2]⟩
  have hbp : rBase ≠ rPtr := by decide
  simp [Data.set, hdst.symm, hbp, hb]

private theorem exec_storeArr_step {w base ptrSlot idxVal val : ℕ} {idx src : Fin 48} {x : Data 48}
    (hidx : idx ≠ rPtr) (hsrc : src ≠ rPtr) (hb : x.regs rBase = base)
    (hidx_eq : x.regs idx = idxVal) (hval_eq : x.regs src = val)
    (hfit_slot : Fits w (base + ptrSlot))
    (hfit_addr : Fits w (x.mem (base + ptrSlot) + idxVal)) :
    ∃ y, ExecWithin w (storeArr ptrSlot idx src) x y 5 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      y.mem (x.mem (base + ptrSlot) + idxVal) = val ∧
      (∀ a, a ≠ x.mem (base + ptrSlot) + idxVal → y.mem a = x.mem a) := by
  refine ⟨(x.set rPtr (x.mem (base + ptrSlot) + x.regs idx)).write
      (x.mem (base + ptrSlot) + x.regs idx) (x.regs src),
    exec_storeArr hidx hsrc hb hfit_slot (by rwa [hidx_eq]), ?_,
    fun i hi => by simp [Data.write, Data.set, hi],
    by simp [Data.write, Data.set, hidx_eq, hval_eq],
    fun a ha => by simp [Data.write, Data.set, hidx_eq, ha]⟩
  have hbp : rBase ≠ rPtr := by decide
  simp [Data.write, Data.set, hbp, hb]

private theorem exec_nop_step {w : ℕ} (r : Fin 48) (x : Data 48) :
    ExecWithin w (ram[ r ← r ] : Code .standard 48) x x 1 := by
  refine WP.execWithin ?_
  wram_exec
  ext i
  · by_cases hi : i = r
    · subst hi; simp [Data.set]
    · simp [Data.set]
  · rfl

private theorem exec_addOne_step {w v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hs : x.regs src = v) (h1 : x.regs rOne = 1) (hfit : Fits w (v + 1)) :
    ExecWithin w (ram[ dst ← src + rOne ] : Code .standard 48) x (x.set dst (v + 1)) 1 := by
  refine WP.execWithin ?_
  wram_exec [hs, h1, hfit]
  rfl

private theorem exec_subOne_step {w v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hs : x.regs src = v) (h1 : x.regs rOne = 1) (hfit : Fits w (v - 1)) :
    ExecWithin w (ram[ dst ← src - rOne ] : Code .standard 48) x (x.set dst (v - 1)) 1 := by
  refine WP.execWithin ?_
  wram_exec [hs, h1, hfit]
  rfl

private theorem exec_set_storeHdr_step {w base slot v' t : ℕ} {c : Code .standard 48}
    {dst : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (e1 : ExecWithin w c x (x.set dst v') t) (hfit_s : Fits w (base + slot)) :
    ∃ x' y, ExecWithin w c x x' t ∧
      ExecWithin w (storeHdr slot dst) x' y 3 ∧
      y.regs rBase = base ∧ y.regs dst = v' ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v' ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) := by
  obtain ⟨y, e2, rry, my, fmy⟩ := exec_storeHdr_step (w := w) (base := base)
    (slot := slot) (val := v') (src := dst) (x := x.set dst v')
    hdst_p (by simp [Data.set, hdst_b.symm, hb]) (by simp [Data.set]) hfit_s
  exact ⟨x.set dst v', y, e1, e2,
    (rry rBase (by decide)).trans (by simp [Data.set, hdst_b.symm, hb]),
    (rry dst hdst_p).trans (by simp [Data.set]),
    fun i hi1 hi2 => (rry i hi1).trans (by simp [Data.set, hi2]), my, fmy⟩

private theorem exec_addOne_storeHdr_step {w base slot v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (hs : x.regs src = v) (h1 : x.regs rOne = 1)
    (hfit_v : Fits w (v + 1)) (hfit_s : Fits w (base + slot)) :
    ∃ x' y, ExecWithin w (ram[ dst ← src + rOne ] : Code .standard 48) x x' 1 ∧
      ExecWithin w (storeHdr slot dst) x' y 3 ∧
      y.regs rBase = base ∧ y.regs dst = v + 1 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v + 1 ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) :=
  exec_set_storeHdr_step hdst_p hdst_b hb (exec_addOne_step hs h1 hfit_v) hfit_s

private theorem exec_subOne_storeHdr_step {w base slot v : ℕ} {dst src : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (hs : x.regs src = v) (h1 : x.regs rOne = 1)
    (hfit_v : Fits w (v - 1)) (hfit_s : Fits w (base + slot)) :
    ∃ x' y, ExecWithin w (ram[ dst ← src - rOne ] : Code .standard 48) x x' 1 ∧
      ExecWithin w (storeHdr slot dst) x' y 3 ∧
      y.regs rBase = base ∧ y.regs dst = v - 1 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v - 1 ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) :=
  exec_set_storeHdr_step hdst_p hdst_b hb (exec_subOne_step hs h1 hfit_v) hfit_s

private theorem exec_load_modify_storeHdr_step {w base slot v v' : ℕ} {c : Code .standard 48}
    {dst : Fin 48} {x : Data 48}
    (hdst_p : dst ≠ rPtr) (hdst_b : dst ≠ rBase) (hb : x.regs rBase = base)
    (hmem : x.mem (base + slot) = v) (hfit_s : Fits w (base + slot))
    (hstep : ∀ x', x'.regs dst = v →
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → x'.regs i = x.regs i) →
      ExecWithin w c x' (x'.set dst v') 1) :
    ∃ y, ExecWithin w (.seq (loadHdr dst slot) (.seq c (storeHdr slot dst))) x y 7 ∧
      y.regs rBase = base ∧ y.regs dst = v' ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem (base + slot) = v' ∧
      (∀ a, a ≠ base + slot → y.mem a = x.mem a) := by
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := slot) (dst := dst) hdst_b hb hfit_s
  rw [hmem] at rv1
  obtain ⟨_, y, e2, e3, by_, rvy, rry, my, fmy⟩ := exec_set_storeHdr_step hdst_p hdst_b b1
    (hstep x1 rv1 rr1) hfit_s
  exact ⟨y, e1.seq (e2.seq e3), by_, rvy,
    fun i hi1 hi2 => (rry i hi1 hi2).trans (rr1 i hi1 hi2), my,
    fun a ha => (fmy a ha).trans (congrFun m1 a)⟩

private theorem exec_subOne_storeArr_step {w base ptrSlot v val : ℕ}
    {idx idxSrc valReg : Fin 48} {x : Data 48}
    (hidx_p : idx ≠ rPtr) (hidx_b : idx ≠ rBase) (hval_p : valReg ≠ rPtr) (hval_i : valReg ≠ idx)
    (hb : x.regs rBase = base) (hs : x.regs idxSrc = v + 1) (h1 : x.regs rOne = 1)
    (hval : x.regs valReg = val) (hfit_v : Fits w v) (hfit_s : Fits w (base + ptrSlot))
    (hfit_a : Fits w (x.mem (base + ptrSlot) + v)) :
    ∃ x' y, ExecWithin w (ram[ idx ← idxSrc - rOne ] : Code .standard 48) x x' 1 ∧
      ExecWithin w (storeArr ptrSlot idx valReg) x' y 5 ∧
      y.regs rBase = base ∧ y.regs idx = v ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ idx → y.regs i = x.regs i) ∧
      y.mem (x.mem (base + ptrSlot) + v) = val ∧
      (∀ a, a ≠ x.mem (base + ptrSlot) + v → y.mem a = x.mem a) := by
  have e1 : ExecWithin w (ram[ idx ← idxSrc - rOne ] : Code .standard 48) x (x.set idx v) 1 := by
    simpa using exec_subOne_step (dst := idx) hs h1 (by simpa using hfit_v)
  obtain ⟨y, e2, by_, rry, my, fmy⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := ptrSlot) (idxVal := v) (val := val) (idx := idx) (src := valReg)
    (x := x.set idx v) hidx_p hval_p (by simp [Data.set, hidx_b.symm, hb]) (by simp [Data.set])
    (by simp [Data.set, hval_i, hval]) hfit_s hfit_a
  exact ⟨x.set idx v, y, e1, e2, by_, (rry idx hidx_p).trans (by simp [Data.set]),
    fun i hi1 hi2 => (rry i hi1).trans (by simp [Data.set, hi2]), my, fmy⟩

private theorem exec_branch_eqZero_neg_subOne_storeArr {w base ptrSlot aBase v val : ℕ}
    {idx idxSrc valReg : Fin 48} {thenCode : Code .standard 48} {x : Data 48}
    (hidx_p : idx ≠ rPtr) (hidx_b : idx ≠ rBase) (hval_p : valReg ≠ rPtr) (hval_i : valReg ≠ idx)
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (hs : x.regs idxSrc = v + 1)
    (h1 : x.regs rOne = 1) (hval : x.regs valReg = val) (hptr : x.mem (base + ptrSlot) = aBase)
    (hfit_v : Fits w v) (hfit_s : Fits w (base + ptrSlot)) (hfit_a : Fits w (aBase + v)) :
    ∃ y, ExecWithin w
      (.branch (.eq idxSrc rZero) thenCode
        (.seq (ram[ idx ← idxSrc - rOne ]) (storeArr ptrSlot idx valReg))) x y 8 ∧
      y.regs rBase = base ∧ y.regs idx = v ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ idx → y.regs i = x.regs i) ∧
      y.mem (aBase + v) = val ∧ (∀ a, a ≠ aBase + v → y.mem a = x.mem a) := by
  have hnc : ¬(Cond.eq idxSrc rZero).Holds x := by rw [Cond.holds_eq, hs, h0]; omega
  obtain ⟨_, y, e1, e2, by_, hidx, rry, my, fmy⟩ := exec_subOne_storeArr_step
    hidx_p hidx_b hval_p hval_i hb hs h1 hval hfit_v hfit_s (hptr ▸ hfit_a)
  rw [hptr] at my fmy
  exact ⟨y, (e1.seq e2).branch_neg hnc, by_, hidx, rry, my, fmy⟩

private theorem lt_of_injOn_range_not_mem {cap len v : ℕ} {f : ℕ → ℕ}
    (hle : len ≤ cap) (hv : v < cap)
    (hlt : ∀ i < len, f i < cap)
    (hinj : ∀ i j, i < len → j < len → f i = f j → i = j)
    (hnot : ∀ i < len, f i ≠ v) : len < cap := by
  by_contra hge
  have heq : len = cap := by omega
  let S : Finset ℕ := (Finset.range cap).image f
  have hScard : S.card = cap := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hf
    exact hinj i j (heq ▸ Finset.mem_range.mp hi) (heq ▸ Finset.mem_range.mp hj) hf
  have hSsub : S ⊆ Finset.range cap := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hlt i (heq ▸ Finset.mem_range.mp hi))
  have hSeq : S = Finset.range cap :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hScard])
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp (hSeq ▸ Finset.mem_range.mpr hv)
  exact hnot i (heq ▸ Finset.mem_range.mp hi) hfi

private theorem sum_update_inc_sq {n : ℕ} (f : Fin n → ℕ) (k : Fin n) :
    (∑ i : Fin n, (if i = k then f k + 1 else f i) ^ 2) =
      (∑ i : Fin n, (f i) ^ 2) + (2 * f k + 1) := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin n => (if i = k then f k + 1 else f i) ^ 2) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin n => (f i) ^ 2) (Finset.mem_univ k)
  have hcongr : ∑ i ∈ Finset.univ.erase k, (if i = k then f k + 1 else f i) ^ 2 =
      ∑ i ∈ Finset.univ.erase k, (f i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
  simp only [↓reduceIte] at h1
  have hsq : (f k + 1) ^ 2 = (f k) ^ 2 + (2 * f k + 1) := by ring
  omega

private theorem sum_update_dec_sq {n : ℕ} (f : Fin n → ℕ) (k : Fin n) (hpos : 1 ≤ f k) :
    (∑ i : Fin n, (if i = k then f k - 1 else f i) ^ 2) + (2 * f k - 1) =
      (∑ i : Fin n, (f i) ^ 2) := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin n => (if i = k then f k - 1 else f i) ^ 2) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin n => (f i) ^ 2) (Finset.mem_univ k)
  have hcongr : ∑ i ∈ Finset.univ.erase k, (if i = k then f k - 1 else f i) ^ 2 =
      ∑ i ∈ Finset.univ.erase k, (f i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
  simp only [↓reduceIte] at h1
  obtain ⟨d, hd⟩ : ∃ d, f k = d + 1 := ⟨f k - 1, by omega⟩
  have hsq : (f k - 1) ^ 2 + (2 * f k - 1) = (f k) ^ 2 := by
    rw [hd]; have : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
    have : d + 1 - 1 = d := by omega
    rw [‹2 * (d + 1) - 1 = 2 * d + 1›, ‹d + 1 - 1 = d›]; ring
  omega

private theorem sum_update_at {n : ℕ} (f : Fin n → ℕ) (k : Fin n) (v : ℕ) :
    (∑ i : Fin n, if i = k then v else f i) + f k = (∑ i : Fin n, f i) + v := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin n => if i = k then v else f i)
    (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
  have hcongr : ∑ i ∈ Finset.univ.erase k, (if i = k then v else f i) =
      ∑ i ∈ Finset.univ.erase k, f i :=
    Finset.sum_congr rfl fun i hi => by
      simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
  simp only [↓reduceIte] at h1
  omega

/-- Generic `Nodup` guarded-stack invariant (covers `ovStackL/R`, `scStackL/R`, and `freeStack`). -/
private structure StackInv (cap len : ℕ) (stack flag : ℕ → ℕ) : Prop where
  len_le : len ≤ cap
  mem_valid : ∀ i < len, stack i < cap ∧ flag (stack i) = 1
  nodup : ∀ i j, i < len → j < len → stack i = stack j → i = j
  flag_iff : ∀ v < cap, (flag v = 0 ∨ flag v = 1) ∧ (flag v = 1 ↔ ∃ i < len, stack i = v)

private theorem StackInv.len_lt_of_flag_zero {cap len : ℕ} {stack flag : ℕ → ℕ}
    (hs : StackInv cap len stack flag) {v : ℕ} (hv : v < cap) (h0 : flag v = 0) :
    len < cap :=
  lt_of_injOn_range_not_mem hs.len_le hv (fun i hi => (hs.mem_valid i hi).1) hs.nodup
    fun i hi heq => by
      have := (hs.flag_iff v hv).2.mpr ⟨i, hi, heq⟩
      omega

/-- Guarded push of `vReg` onto stack `(flagPtrSlot, stackPtrSlot, lenSlot)`. -/
private def pushStackCode (flagPtrSlot stackPtrSlot lenSlot : ℕ) (vReg : Fin 48) :
    Code .standard 48 :=
  .seq (loadArr rVal flagPtrSlot vReg)
    (.branch (.eq rVal rZero)
      (.seq (storeArr flagPtrSlot vReg rOne)
        (.seq (loadHdr rVal lenSlot)
          (.seq (storeArr stackPtrSlot rVal vReg)
            (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr lenSlot rVal)))))
      (ram[ rVal ← rVal ]))

private theorem exec_pushStackCode {w base flagPtrSlot stackPtrSlot lenSlot cap v sBase fBase : ℕ}
    {vReg : Fin 48} (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rBase ∧ vReg ≠ rZero ∧ vReg ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hv_lt : v < cap)
    (hstack_base : x.mem (base + stackPtrSlot) = sBase)
    (hflag_base : x.mem (base + flagPtrSlot) = fBase)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sBase + a ≠ fBase + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sBase + a ∧ base + lenSlot ≠ fBase + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtrSlot ≠ fBase + a ∧ base + stackPtrSlot ≠ fBase + a ∧
      base + flagPtrSlot ≠ sBase + a ∧ base + stackPtrSlot ≠ sBase + a ∧
      base + lenSlot ≠ base + flagPtrSlot ∧ base + lenSlot ≠ base + stackPtrSlot)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sBase + i))
      (fun u => x.mem (fBase + u)))
    (hfit_slots : Fits w (base + flagPtrSlot) ∧ Fits w (base + stackPtrSlot) ∧
      Fits w (base + lenSlot))
    (hfit_arr : Fits w (fBase + cap) ∧ Fits w (sBase + cap)) :
    ∃ y, ExecWithin w (pushStackCode flagPtrSlot stackPtrSlot lenSlot vReg) x y 26 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → y.regs i = x.regs i) ∧
      StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sBase + i))
        (fun u => y.mem (fBase + u)) ∧
      y.mem (fBase + v) = 1 ∧
      y.mem (base + lenSlot) ≤ x.mem (base + lenSlot) + 1 ∧
      (∀ a, a ≠ base + lenSlot → a ≠ fBase + v → (∀ i < cap, a ≠ sBase + i) →
        y.mem a = x.mem a) := by
  obtain ⟨hfl_fit, hst_fit, hlen_fit⟩ := hfit_slots
  obtain ⟨hf_fit, hs_fit⟩ := hfit_arr
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := flagPtrSlot) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg hfl_fit (by rw [hflag_base]; exact hf_fit.of_le (by omega))
  rw [hflag_base] at rv1
  rcases (hs.flag_iff v hv_lt).1 with hfv0 | hfv1
  · have hc : (Cond.eq rVal rZero).Holds x1 := by
      rw [Cond.holds_eq, rv1, hfv0, rr1 rZero (by decide) (by decide), h0]
    have hlt_cap : x.mem (base + lenSlot) < cap := hs.len_lt_of_flag_zero hv_lt hfv0
    have hv1 : x1.regs vReg = v := (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
    have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
    obtain ⟨x2, e2, b2, rr2, mf2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
      (ptrSlot := flagPtrSlot) (idxVal := v) (val := 1) (idx := vReg) (src := rOne)
      hv_ne.1 (by decide) b1 hv1 h1_1 hfl_fit
      (by rw [m1, hflag_base]; exact hf_fit.of_le (by omega))
    rw [m1, hflag_base] at mf2 fm2
    have hlen2 : x2.mem (base + lenSlot) = x.mem (base + lenSlot) :=
      fm2 _ (hdisj_len v hv_lt).2
    obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadHdr_step (w := w) (base := base)
      (slot := lenSlot) (dst := rVal) (by decide) b2 hlen_fit
    rw [hlen2] at rv3
    have hv3 : x3.regs vReg = v := (rr3 vReg hv_ne.1 hv_ne.2.1).trans
      ((rr2 vReg hv_ne.1).trans hv1)
    have hsb3 : x3.mem (base + stackPtrSlot) = sBase :=
      (congrFun m3 _).trans ((fm2 _ (hdisj_ptrs v hv_lt).2.1).trans hstack_base)
    obtain ⟨x4, e4, b4, rr4, ms4, fm4⟩ := exec_storeArr_step (w := w) (base := base)
      (ptrSlot := stackPtrSlot) (idxVal := x.mem (base + lenSlot)) (val := v)
      (idx := rVal) (src := vReg) (by decide) hv_ne.1 b3 rv3 hv3 hst_fit
      (by rw [hsb3]; exact hs_fit.of_le (by omega))
    rw [hsb3] at ms4 fm4
    have hrv4 : x4.regs rVal = x.mem (base + lenSlot) := (rr4 rVal (by decide)).trans rv3
    have h1_4 : x4.regs rOne = 1 := (rr4 rOne (by decide)).trans
      ((rr3 rOne (by decide) (by decide)).trans ((rr2 rOne (by decide)).trans h1_1))
    obtain ⟨_, x6, e5, e6, b6, _, rr56, ml6, fm6⟩ := exec_addOne_storeHdr_step (w := w)
      (base := base) (slot := lenSlot) (v := x.mem (base + lenSlot)) (dst := rVal) (src := rVal)
      (by decide) (by decide) b4 hrv4 h1_4 (hs_fit.of_le (by omega)) hlen_fit
    have hframe : ∀ a, a ≠ base + lenSlot → a ≠ fBase + v → a ≠ sBase + x.mem (base + lenSlot) →
        x6.mem a = x.mem a := fun a h1 h2 h3 =>
      (fm6 a h1).trans ((fm4 a h3).trans ((congrFun m3 a).trans (fm2 a h2)))
    have hfv6 : x6.mem (fBase + v) = 1 :=
      (fm6 _ (hdisj_len v hv_lt).2.symm).trans
        ((fm4 _ (hdisj_sf _ _ hlt_cap hv_lt).symm).trans ((congrFun m3 _).trans mf2))
    have hst6 : x6.mem (sBase + x.mem (base + lenSlot)) = v :=
      (fm6 _ (hdisj_len _ hlt_cap).1.symm).trans ms4
    have hnot_v : ∀ k < x.mem (base + lenSlot), x6.mem (sBase + k) ≠ v := by
      intro k hk heq
      have hsk : x6.mem (sBase + k) = x.mem (sBase + k) :=
        hframe _ (hdisj_len k (by omega)).1.symm (hdisj_sf k v (by omega) hv_lt) (by omega)
      have := (hs.flag_iff v hv_lt).2.mpr ⟨k, hk, hsk.symm.trans heq⟩
      omega
    have hs6 : StackInv cap (x6.mem (base + lenSlot)) (fun i => x6.mem (sBase + i))
        (fun u => x6.mem (fBase + u)) := by
      rw [ml6]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i < x.mem (base + lenSlot)
        · have heq : x6.mem (sBase + i) = x.mem (sBase + i) :=
            hframe _ (hdisj_len i (by omega)).1.symm (hdisj_sf i v (by omega) hv_lt) (by omega)
          rw [heq]
          have hmv := hs.mem_valid i hlt
          refine ⟨hmv.1, ?_⟩
          by_cases huv : x.mem (sBase + i) = v
          · rw [huv]; exact hfv6
          · rw [hframe _ (hdisj_len _ hmv.1).2.symm (by omega) (hdisj_sf _ _ hlt_cap hmv.1).symm]
            exact hmv.2
        · obtain rfl : i = x.mem (base + lenSlot) := by omega
          rw [hst6]; exact ⟨hv_lt, hfv6⟩
      · intro i j hi hj heq
        by_cases hi' : i < x.mem (base + lenSlot) <;> by_cases hj' : j < x.mem (base + lenSlot)
        · have hsi : x6.mem (sBase + i) = x.mem (sBase + i) :=
            hframe _ (hdisj_len i (by omega)).1.symm (hdisj_sf i v (by omega) hv_lt) (by omega)
          have hsj : x6.mem (sBase + j) = x.mem (sBase + j) :=
            hframe _ (hdisj_len j (by omega)).1.symm (hdisj_sf j v (by omega) hv_lt) (by omega)
          rw [hsi, hsj] at heq
          exact hs.nodup i j hi' hj' heq
        · obtain rfl : j = x.mem (base + lenSlot) := by omega
          exact absurd (heq.trans hst6) (hnot_v i hi')
        · obtain rfl : i = x.mem (base + lenSlot) := by omega
          exact absurd (heq.symm.trans hst6) (hnot_v j hj')
        · omega
      · intro u hu
        by_cases huv : u = v
        · subst huv
          exact ⟨Or.inr hfv6, ⟨fun _ => ⟨x.mem (base + lenSlot), by omega, hst6⟩, fun _ => hfv6⟩⟩
        · have hfu : x6.mem (fBase + u) = x.mem (fBase + u) :=
            hframe _ (hdisj_len u hu).2.symm (by omega) (hdisj_sf _ u hlt_cap hu).symm
          rw [hfu]
          refine ⟨(hs.flag_iff u hu).1, ?_⟩
          constructor
          · intro h1u
            obtain ⟨i, hi, hst⟩ := (hs.flag_iff u hu).2.mp h1u
            have hsi : x6.mem (sBase + i) = x.mem (sBase + i) :=
              hframe _ (hdisj_len i (by omega)).1.symm (hdisj_sf i v (by omega) hv_lt) (by omega)
            exact ⟨i, by omega, hsi.trans hst⟩
          · rintro ⟨i, hi, hst⟩
            by_cases hlt : i < x.mem (base + lenSlot)
            · have hsi : x6.mem (sBase + i) = x.mem (sBase + i) :=
                hframe _ (hdisj_len i (by omega)).1.symm (hdisj_sf i v (by omega) hv_lt) (by omega)
              exact (hs.flag_iff u hu).2.mpr ⟨i, hlt, hsi.symm.trans hst⟩
            · obtain rfl : i = x.mem (base + lenSlot) := by omega
              rw [hst6] at hst; exact absurd hst.symm huv
    have hbody := e2.seq (e3.seq (e4.seq (e5.seq e6)))
    refine ⟨x6, (e1.seq (hbody.branch_pos hc)).mono (by omega), b6, ?_, hs6, hfv6, by omega,
      fun a h1' h2' h3' => hframe a h1' h2' (h3' _ hlt_cap)⟩
    intro i hi1 hi2
    exact (rr56 i hi1 hi2).trans ((rr4 i hi1).trans
      ((rr3 i hi1 hi2).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))))
  · have hnc : ¬(Cond.eq rVal rZero).Holds x1 := by
      rw [Cond.holds_eq, rv1, hfv1, rr1 rZero (by decide) (by decide), h0]; omega
    refine ⟨x1, (e1.seq ((exec_nop_step rVal x1).branch_neg hnc)).mono (by omega), b1, rr1,
      by rw [m1]; exact hs, by rw [m1]; exact hfv1, by rw [m1]; omega,
      fun a _ _ _ => congrFun m1 a⟩

/-- Generic active-vertex set invariant (`actL/actLPos` and `actR/actRPos`). -/
private structure ActInv (cap cnt : ℕ) (act actPos deg : ℕ → ℕ) : Prop where
  cnt_le : cnt ≤ cap
  act_valid : ∀ i < cnt, act i < cap ∧ actPos (act i) = i + 1 ∧ 0 < deg (act i)
  pos_valid : ∀ v < cap,
    (deg v = 0 → actPos v = 0) ∧
    (0 < deg v → ∃ i < cnt, actPos v = i + 1 ∧ act i = v)

private theorem ActInv.cnt_lt_of_pos_zero {cap cnt : ℕ} {act actPos deg : ℕ → ℕ}
    (ha : ActInv cap cnt act actPos deg) {v : ℕ} (hv : v < cap) (h0 : actPos v = 0) :
    cnt < cap :=
  lt_of_injOn_range_not_mem ha.cnt_le hv (fun i hi => (ha.act_valid i hi).1)
    (fun i j hi hj heq => by
      have hi' := (ha.act_valid i hi).2.1
      have hj' := (ha.act_valid j hj).2.1
      rw [heq] at hi'
      omega)
    fun i hi heq => by
      have hp := (ha.act_valid i hi).2.1
      rw [heq] at hp
      omega

/-- Append vertex `vReg` to active list `(actPtr, posPtr, cntSlot)` when its degree becomes `1`. -/
private def actAddCode (actPtr posPtr cntSlot : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadHdr rVal cntSlot)
    (.seq (storeArr actPtr rVal vReg)
      (.seq (ram[ rVal ← rVal + rOne ])
        (.seq (storeHdr cntSlot rVal) (storeArr posPtr vReg rVal))))

/-- Swap-with-last remove vertex `vReg` from active list `(actPtr, posPtr, cntSlot)` when its
degree drops to `0`. -/
private def actRemCode (actPtr posPtr cntSlot : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadHdr rVal cntSlot)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeHdr cntSlot rVal)
        (.seq (loadArr rVal2 actPtr rVal)
          (.seq (loadArr rVal3 posPtr vReg)
            (.seq (ram[ rVal3 ← rVal3 - rOne ])
              (.seq (storeArr actPtr rVal3 rVal2)
                (.seq (ram[ rVal3 ← rVal3 + rOne ])
                  (.seq (storeArr posPtr rVal2 rVal3)
                    (storeArr posPtr vReg rZero)))))))))

private theorem exec_actAddCode {w base actPtr posPtr cntSlot cap v aBase pBase : ℕ}
    {vReg : Fin 48} (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rBase ∧ vReg ≠ rOne)
    {deg : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1) (hv_reg : x.regs vReg = v)
    (hv_lt : v < cap)
    (hact_base : x.mem (base + actPtr) = aBase) (hpos_base : x.mem (base + posPtr) = pBase)
    (hdisj_ap : ∀ a b, a < cap → b < cap → aBase + a ≠ pBase + b)
    (hdisj_cnt : ∀ a < cap, base + cntSlot ≠ aBase + a ∧ base + cntSlot ≠ pBase + a)
    (hdisj_ptrs : ∀ a < cap, base + actPtr ≠ aBase + a ∧ base + posPtr ≠ aBase + a ∧
      base + actPtr ≠ pBase + a ∧ base + posPtr ≠ pBase + a ∧
      base + cntSlot ≠ base + actPtr ∧ base + cntSlot ≠ base + posPtr)
    (ha_old : ActInv cap (x.mem (base + cntSlot)) (fun i => x.mem (aBase + i))
      (fun u => x.mem (pBase + u)) (fun u => if u = v then 0 else deg u))
    (hdeg_v : 0 < deg v)
    (hfit_slots : Fits w (base + actPtr) ∧ Fits w (base + posPtr) ∧ Fits w (base + cntSlot))
    (hfit_arr : Fits w (aBase + cap) ∧ Fits w (pBase + cap)) :
    ∃ y, ExecWithin w (actAddCode actPtr posPtr cntSlot vReg) x y 20 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → y.regs i = x.regs i) ∧
      ActInv cap (y.mem (base + cntSlot)) (fun i => y.mem (aBase + i))
        (fun u => y.mem (pBase + u)) deg ∧
      (∀ a, a ≠ base + cntSlot → a ≠ aBase + x.mem (base + cntSlot) → a ≠ pBase + v →
        y.mem a = x.mem a) := by
  obtain ⟨hact_fit, hpos_fit, hcnt_fit⟩ := hfit_slots
  obtain ⟨ha_fit, hp_fit⟩ := hfit_arr
  have hpv0 : x.mem (pBase + v) = 0 := (ha_old.pos_valid v hv_lt).1 (by simp)
  have hcnt_lt : x.mem (base + cntSlot) < cap := ha_old.cnt_lt_of_pos_zero hv_lt hpv0
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := cntSlot) (dst := rVal) (by decide) hb hcnt_fit
  have hv1 : x1.regs vReg = v := (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  obtain ⟨x2, e2, b2, rr2, ma2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := actPtr) (idxVal := x.mem (base + cntSlot)) (val := v) (idx := rVal) (src := vReg)
    (by decide) hv_ne.1 b1 rv1 hv1 hact_fit
    (by rw [m1, hact_base]; exact ha_fit.of_le (by omega))
  rw [m1, hact_base] at ma2 fm2
  have hrv2 : x2.regs rVal = x.mem (base + cntSlot) := (rr2 rVal (by decide)).trans rv1
  have h1_2 : x2.regs rOne = 1 := (rr2 rOne (by decide)).trans
    ((rr1 rOne (by decide) (by decide)).trans h1)
  obtain ⟨_, x4, e3, e4, b4, hrv4, rr34, mc4, fm4⟩ := exec_addOne_storeHdr_step (w := w)
    (base := base) (slot := cntSlot) (v := x.mem (base + cntSlot)) (dst := rVal) (src := rVal)
    (by decide) (by decide) b2 hrv2 h1_2 (ha_fit.of_le (by omega)) hcnt_fit
  have hv4 : x4.regs vReg = v :=
    (rr34 vReg hv_ne.1 hv_ne.2.1).trans ((rr2 vReg hv_ne.1).trans hv1)
  have hpb4 : x4.mem (base + posPtr) = pBase :=
    (fm4 _ (hdisj_ptrs _ hcnt_lt).2.2.2.2.2.symm).trans
      ((fm2 _ (hdisj_ptrs _ hcnt_lt).2.1).trans hpos_base)
  obtain ⟨x5, e5, b5, rr5, mp5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := v) (val := x.mem (base + cntSlot) + 1)
    (idx := vReg) (src := rVal) hv_ne.1 (by decide) b4 hv4 hrv4 hpos_fit
    (by rw [hpb4]; exact hp_fit.of_le (by omega))
  rw [hpb4] at mp5 fm5
  have hframe : ∀ a, a ≠ base + cntSlot → a ≠ aBase + x.mem (base + cntSlot) → a ≠ pBase + v →
      x5.mem a = x.mem a := fun a h1 h2 h3 =>
    (fm5 a h3).trans ((fm4 a h1).trans (fm2 a h2))
  have hc5 : x5.mem (base + cntSlot) = x.mem (base + cntSlot) + 1 :=
    (fm5 _ (hdisj_cnt v hv_lt).2).trans mc4
  have ha5 : x5.mem (aBase + x.mem (base + cntSlot)) = v :=
    (fm5 _ (hdisj_ap _ _ hcnt_lt hv_lt)).trans
      ((fm4 _ (hdisj_cnt _ hcnt_lt).1.symm).trans ma2)
  have hact_new : ActInv cap (x5.mem (base + cntSlot)) (fun i => x5.mem (aBase + i))
      (fun u => x5.mem (pBase + u)) deg := by
    rw [hc5]
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      by_cases hlt : i < x.mem (base + cntSlot)
      · have hia : x5.mem (aBase + i) = x.mem (aBase + i) :=
          hframe _ (hdisj_cnt i (by omega)).1.symm (by omega) (hdisj_ap i v (by omega) hv_lt)
        rw [hia]
        have hav := ha_old.act_valid i hlt
        have hne_v : x.mem (aBase + i) ≠ v := by
          intro heq; rw [heq] at hav; simp at hav
        have hip : x5.mem (pBase + x.mem (aBase + i)) = x.mem (pBase + x.mem (aBase + i)) :=
          hframe _ (hdisj_cnt _ hav.1).2.symm (hdisj_ap _ _ hcnt_lt hav.1).symm (by omega)
        rw [hip]
        exact ⟨hav.1, hav.2.1, by simpa [hne_v] using hav.2.2⟩
      · obtain rfl : i = x.mem (base + cntSlot) := by omega
        rw [ha5, mp5]; exact ⟨hv_lt, rfl, hdeg_v⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv
        exact ⟨fun h0 => by omega, fun _ => ⟨x.mem (base + cntSlot), by omega, mp5, ha5⟩⟩
      · have hpu : x5.mem (pBase + u) = x.mem (pBase + u) :=
          hframe _ (hdisj_cnt u hu).2.symm (hdisj_ap _ u hcnt_lt hu).symm (by omega)
        rw [hpu]
        have hpv := ha_old.pos_valid u hu
        simp only [huv, ↓reduceIte] at hpv
        refine ⟨hpv.1, fun hpos => ?_⟩
        obtain ⟨i, hi, hp_eq, ha_eq⟩ := hpv.2 hpos
        have hia : x5.mem (aBase + i) = x.mem (aBase + i) :=
          hframe _ (hdisj_cnt i (by omega)).1.symm (by omega) (hdisj_ap i v (by omega) hv_lt)
        exact ⟨i, by omega, hp_eq, hia.trans ha_eq⟩
  refine ⟨x5, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega), b5, ?_, hact_new, hframe⟩
  intro i hi1 hi2
  exact (rr5 i hi1).trans ((rr34 i hi1 hi2).trans ((rr2 i hi1).trans (rr1 i hi1 hi2)))

private theorem exec_actRemCode {w base actPtr posPtr cntSlot cap v aBase pBase : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧
      vReg ≠ rZero ∧ vReg ≠ rOne)
    {deg : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hv_lt : v < cap)
    (hact_base : x.mem (base + actPtr) = aBase) (hpos_base : x.mem (base + posPtr) = pBase)
    (hdisj_ap : ∀ a b, a < cap → b < cap → aBase + a ≠ pBase + b)
    (hdisj_cnt : ∀ a < cap, base + cntSlot ≠ aBase + a ∧ base + cntSlot ≠ pBase + a)
    (hdisj_ptrs : ∀ a < cap, base + actPtr ≠ aBase + a ∧ base + posPtr ≠ aBase + a ∧
      base + actPtr ≠ pBase + a ∧ base + posPtr ≠ pBase + a ∧
      base + cntSlot ≠ base + actPtr ∧ base + cntSlot ≠ base + posPtr)
    (ha_old : ActInv cap (x.mem (base + cntSlot)) (fun i => x.mem (aBase + i))
      (fun u => x.mem (pBase + u)) (fun u => if u = v then 1 else deg u))
    (hdeg_v : deg v = 0)
    (hfit_slots : Fits w (base + actPtr) ∧ Fits w (base + posPtr) ∧ Fits w (base + cntSlot))
    (hfit_arr : Fits w (aBase + cap) ∧ Fits w (pBase + cap)) :
    ∃ y, ExecWithin w (actRemCode actPtr posPtr cntSlot vReg) x y 36 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      ActInv cap (y.mem (base + cntSlot)) (fun i => y.mem (aBase + i))
        (fun u => y.mem (pBase + u)) deg ∧
      (∀ a, a ≠ base + cntSlot →
        (∀ i < cap, a ≠ aBase + i) → (∀ u < cap, a ≠ pBase + u) →
        y.mem a = x.mem a) := by
  obtain ⟨hact_fit, hpos_fit, hcnt_fit⟩ := hfit_slots
  obtain ⟨ha_fit, hp_fit⟩ := hfit_arr
  obtain ⟨posV, hposV_lt, hposV_eq, hactV_eq⟩ := (ha_old.pos_valid v hv_lt).2 (by simp)
  have hcnt_pos : 1 ≤ x.mem (base + cntSlot) := by omega
  have hcnt_le : x.mem (base + cntSlot) ≤ cap := ha_old.cnt_le
  set lastIdx := x.mem (base + cntSlot) - 1 with hlastIdx_def
  have hlastIdx_lt : lastIdx < cap := by omega
  have hlast_valid := ha_old.act_valid lastIdx (by omega)
  set lastV := x.mem (aBase + lastIdx) with hlastV_def
  have hlastV_lt : lastV < cap := hlast_valid.1
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := cntSlot) (dst := rVal) (by decide) hb hcnt_fit
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  obtain ⟨_, x3, e2, e3, b3, hrv3, rr23, mc3, fm3⟩ := exec_subOne_storeHdr_step (w := w)
    (base := base) (slot := cntSlot) (v := x.mem (base + cntSlot)) (dst := rVal) (src := rVal)
    (by decide) (by decide) b1 rv1 h1_1 (ha_fit.of_le (by omega)) hcnt_fit
  have hab3 : x3.mem (base + actPtr) = aBase :=
    (fm3 _ (hdisj_ptrs _ hlastIdx_lt).2.2.2.2.1.symm).trans ((congrFun m1 _).trans hact_base)
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := actPtr) (idxVal := lastIdx) (dst := rVal2) (idx := rVal)
    (by decide) (by decide) b3 hrv3 hact_fit (by rw [hab3]; exact ha_fit.of_le (by omega))
  rw [hab3, fm3 _ (hdisj_cnt lastIdx hlastIdx_lt).1.symm, m1] at rv4
  have hv4 : x4.regs vReg = v :=
    (rr4 vReg hv_ne.1 hv_ne.2.2.1).trans
      ((rr23 vReg hv_ne.1 hv_ne.2.1).trans ((rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg))
  have hpb4 : x4.mem (base + posPtr) = pBase :=
    (congrFun m4 _).trans ((fm3 _ (hdisj_ptrs _ hlastIdx_lt).2.2.2.2.2.symm).trans
      ((congrFun m1 _).trans hpos_base))
  obtain ⟨x5, e5, m5, b5, rv5, rr5⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := v) (dst := rVal3) (idx := vReg)
    (by decide) hv_ne.1 b4 hv4 hpos_fit (by rw [hpb4]; exact hp_fit.of_le (by omega))
  rw [hpb4, m4, fm3 _ (hdisj_cnt v hv_lt).2.symm, m1, hposV_eq] at rv5
  have h1_5 : x5.regs rOne = 1 :=
    (rr5 rOne (by decide) (by decide)).trans ((rr4 rOne (by decide) (by decide)).trans
      ((rr23 rOne (by decide) (by decide)).trans h1_1))
  have hrv2_5 : x5.regs rVal2 = lastV := (rr5 rVal2 (by decide) (by decide)).trans rv4
  have hab5 : x5.mem (base + actPtr) = aBase := (congrFun m5 _).trans ((congrFun m4 _).trans hab3)
  obtain ⟨_, x7, e6, e7, b7, hrv3_7, rr67, ma7, fm7⟩ := exec_subOne_storeArr_step (w := w)
    (base := base) (ptrSlot := actPtr) (v := posV) (val := lastV)
    (idx := rVal3) (idxSrc := rVal3) (valReg := rVal2)
    (by decide) (by decide) (by decide) (by decide) b5 rv5 h1_5 hrv2_5
    (ha_fit.of_le (by omega)) hact_fit (by rw [hab5]; exact ha_fit.of_le (by omega))
  rw [hab5] at ma7 fm7
  have h1_7 : x7.regs rOne = 1 := (rr67 rOne (by decide) (by decide)).trans h1_5
  have e8 := exec_addOne_step (w := w) (dst := rVal3) hrv3_7 h1_7 (ha_fit.of_le (by omega))
  have hrv2_8 : (x7.set rVal3 (posV + 1)).regs rVal2 = lastV := by
    wram_simp; exact (rr67 rVal2 (by decide) (by decide)).trans hrv2_5
  have hpb8 : (x7.set rVal3 (posV + 1)).mem (base + posPtr) = pBase :=
    (fm7 _ (hdisj_ptrs posV (by omega)).2.1).trans ((congrFun m5 _).trans hpb4)
  obtain ⟨x9, e9, b9, rr9, mp9, fm9⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := lastV) (val := posV + 1) (idx := rVal2) (src := rVal3)
    (x := x7.set rVal3 (posV + 1)) (by decide) (by decide) (by wram_simp [b7]) hrv2_8
    (by wram_simp) hpos_fit (by rw [hpb8]; exact hp_fit.of_le (by omega))
  rw [hpb8] at mp9 fm9
  have hv9 : x9.regs vReg = v := by
    rw [rr9 vReg hv_ne.1]; simp only [Data.set, Function.update_of_ne hv_ne.2.2.2.1]
    exact (rr67 vReg hv_ne.1 hv_ne.2.2.2.1).trans ((rr5 vReg hv_ne.1 hv_ne.2.2.2.1).trans hv4)
  have h0_9 : x9.regs rZero = 0 := by
    rw [rr9 rZero (by decide)]
    simp only [Data.set, Function.update_of_ne (show rZero ≠ rVal3 by decide)]
    exact (rr67 rZero (by decide) (by decide)).trans ((rr5 rZero (by decide) (by decide)).trans
      ((rr4 rZero (by decide) (by decide)).trans ((rr23 rZero (by decide) (by decide)).trans
        ((rr1 rZero (by decide) (by decide)).trans h0))))
  have hpb9 : x9.mem (base + posPtr) = pBase :=
    (fm9 _ (hdisj_ptrs lastV hlastV_lt).2.2.2.1).trans hpb8
  obtain ⟨x10, e10, b10, rr10, mp10, fm10⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := v) (val := 0) (idx := vReg) (src := rZero)
    hv_ne.1 (by decide) b9 hv9 h0_9 hpos_fit (by rw [hpb9]; exact hp_fit.of_le (by omega))
  rw [hpb9] at mp10 fm10
  have hframe_mem : ∀ a, a ≠ base + cntSlot → a ≠ aBase + posV → a ≠ pBase + lastV →
      a ≠ pBase + v → x10.mem a = x.mem a := fun a h1 h2 h3 h4 =>
    (fm10 a h4).trans ((fm9 a h3).trans ((fm7 a h2).trans
      ((congrFun m5 a).trans ((congrFun m4 a).trans ((fm3 a h1).trans (congrFun m1 a))))))
  have hc10 : x10.mem (base + cntSlot) = lastIdx :=
    (fm10 _ (hdisj_cnt v hv_lt).2).trans ((fm9 _ (hdisj_cnt lastV hlastV_lt).2).trans
      ((fm7 _ (hdisj_cnt posV
        (by omega)).1).trans ((congrFun m5 _).trans ((congrFun m4 _).trans mc3))))
  have ha_posV : x10.mem (aBase + posV) = lastV :=
    (fm10 _ (hdisj_ap posV v (by omega) hv_lt)).trans
      ((fm9 _ (hdisj_ap posV lastV (by omega) hlastV_lt)).trans ma7)
  have hact_new : ActInv cap (x10.mem (base + cntSlot)) (fun i => x10.mem (aBase + i))
      (fun u => x10.mem (pBase + u)) deg := by
    rw [hc10]
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      by_cases hip : i = posV
      · subst hip
        have hlv_ne_v : lastV ≠ v := by
          intro heq
          have h1 := hlast_valid.2.1
          rw [heq, hposV_eq] at h1
          omega
        have hplv : x10.mem (pBase + lastV) = i + 1 :=
          (fm10 _ (by omega)).trans mp9
        rw [ha_posV, hplv]
        exact ⟨hlastV_lt, rfl, by simpa [hlv_ne_v] using hlast_valid.2.2⟩
      · have hia : x10.mem (aBase + i) = x.mem (aBase + i) :=
          hframe_mem _ (hdisj_cnt i (by omega)).1.symm (by omega)
            (hdisj_ap i lastV (by omega) hlastV_lt) (hdisj_ap i v (by omega) hv_lt)
        rw [hia]
        have hav := ha_old.act_valid i (by omega)
        have hne_v : x.mem (aBase + i) ≠ v := by
          intro heq
          have := hav.2.1; rw [heq, hposV_eq] at this; omega
        have hne_lv : x.mem (aBase + i) ≠ lastV := by
          intro heq
          have := hav.2.1; rw [heq, hlast_valid.2.1] at this; omega
        have hpu : x10.mem (pBase + x.mem (aBase + i)) = x.mem (pBase + x.mem (aBase + i)) :=
          hframe_mem _ (hdisj_cnt _ hav.1).2.symm (hdisj_ap posV _ (by omega) hav.1).symm
            (by omega) (by omega)
        rw [hpu]
        exact ⟨hav.1, hav.2.1, by simpa [hne_v] using hav.2.2⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv
        exact ⟨fun _ => mp10, fun hpos => by omega⟩
      · by_cases hulv : u = lastV
        · subst hulv
          have hplv : x10.mem (pBase + lastV) = posV + 1 := (fm10 _ (by omega)).trans mp9
          have hpos_lv : 0 < deg lastV := by simpa [huv] using hlast_valid.2.2
          have hposV_lt_last : posV < lastIdx := by
            by_contra hge
            have heq_idx : posV = lastIdx := by omega
            have : v = lastV := by rw [← hactV_eq, heq_idx]
            exact huv this.symm
          exact ⟨fun h0 => by omega, fun _ => ⟨posV, hposV_lt_last, hplv, ha_posV⟩⟩
        · have hpu : x10.mem (pBase + u) = x.mem (pBase + u) :=
            hframe_mem _ (hdisj_cnt u hu).2.symm (hdisj_ap posV u (by omega) hu).symm
              (by omega) (by omega)
          rw [hpu]
          have hpv := ha_old.pos_valid u hu
          simp only [huv, ↓reduceIte] at hpv
          refine ⟨hpv.1, fun hpos => ?_⟩
          obtain ⟨i, hi, hp_eq, ha_eq⟩ := hpv.2 hpos
          have hi_ne_last : i ≠ lastIdx := by
            intro heq; subst heq; exact hulv ha_eq.symm
          have hi_ne_posV : i ≠ posV := by
            intro heq; subst heq; exact huv (ha_eq.symm.trans hactV_eq)
          have hia : x10.mem (aBase + i) = x.mem (aBase + i) :=
            hframe_mem _ (hdisj_cnt i (by omega)).1.symm (by omega)
              (hdisj_ap i lastV (by omega) hlastV_lt) (hdisj_ap i v (by omega) hv_lt)
          exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) hi_ne_last, hp_eq, hia.trans ha_eq⟩
  refine ⟨x10, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq
      (e8.seq (e9.seq e10))))))))).mono (by omega), b10, ?_, hact_new, ?_⟩
  · intro i hi1 hi2 hi3 hi4
    rw [rr10 i hi1, rr9 i hi1]
    simp only [Data.set, Function.update_of_ne hi4]
    exact (rr67 i hi1 hi4).trans ((rr5 i hi1 hi4).trans ((rr4 i hi1 hi3).trans
      ((rr23 i hi1 hi2).trans (rr1 i hi1 hi2))))
  · intro a h1 h2 h3
    exact hframe_mem a h1 (h2 posV (by omega)) (h3 lastV hlastV_lt) (h3 v hv_lt)

/-! ### Section 4.7: Doubly-Linked List and Handle-Pool Subroutines -/

/-- Prepend 1-based handle `rH + 1` at the head of list `(headPtr, prevPtr, nextPtr)[vReg]`. -/
private def dlInsertCode (headPtr prevPtr nextPtr : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal headPtr vReg)
    (.seq (storeArr prevPtr rH rZero)
      (.seq (storeArr nextPtr rH rVal)
        (.seq (ram[ rVal2 ← rH + rOne ])
          (.seq (storeArr headPtr vReg rVal2)
            (.branch (.eq rVal rZero)
              (ram[ rVal ← rVal ])
              (.seq (ram[ rVal ← rVal - rOne ]) (storeArr prevPtr rVal rVal2)))))))

/-- Unlink handle `rH` from list `(headPtr, prevPtr, nextPtr)[vReg]`. -/
private def dlUnlinkCode (headPtr prevPtr nextPtr : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal prevPtr rH)
    (.seq (loadArr rVal2 nextPtr rH)
      (.seq (.branch (.eq rVal rZero)
          (storeArr headPtr vReg rVal2)
          (.seq (ram[ rVal3 ← rVal - rOne ]) (storeArr nextPtr rVal3 rVal2)))
        (.branch (.eq rVal2 rZero)
          (ram[ rVal2 ← rVal2 ])
          (.seq (ram[ rVal3 ← rVal2 - rOne ]) (storeArr prevPtr rVal3 rVal)))))

/-- Allocate a free handle into `rH` from `freeStack` (if `freeTop > 0`) or by bumping
`bumpCount`. -/
private def allocHandleCode : Code .standard 48 :=
  .seq (loadHdr rVal sFreeTop)
    (.branch (.eq rVal rZero)
      (.seq (loadHdr rH sBump)
        (.seq (ram[ rVal ← rH + rOne ]) (storeHdr sBump rVal)))
      (.seq (ram[ rVal ← rVal - rOne ])
        (.seq (storeHdr sFreeTop rVal) (loadArr rH pFreeStack rVal))))

/-- Recycle handle `rH` onto `freeStack`. -/
private def freeHandleCode : Code .standard 48 :=
  .seq (loadHdr rVal sFreeTop)
    (.seq (storeArr pFreeStack rVal rH)
      (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr sFreeTop rVal)))

/-- Link newly allocated handle `rH` with endpoints `(rU, rV)` into `G`. -/
private def linkGCode : Code .standard 48 :=
  .seq (storeArr pUEnd rH rU)
    (.seq (storeArr pVEnd rH rV)
      (.seq (storeArr pAlive rH rOne)
        (.seq (storeArr pInH rH rZero)
          (.seq (storeArr pInM rH rZero)
            (.seq (dlInsertCode pHeadL pPrevL pNextL rU)
              (.seq (dlInsertCode pHeadR pPrevR pNextR rV)
                (.seq (loadHdr rVal sNumG)
                  (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr sNumG rVal)))))))))

/-- Unlink handle `rH` with endpoints `(rU, rV)` from `G` and decrement `numG`. -/
private def unlinkGCode : Code .standard 48 :=
  .seq (dlUnlinkCode pHeadL pPrevL pNextL rU)
    (.seq (dlUnlinkCode pHeadR pPrevR pNextR rV)
      (.seq (storeArr pAlive rH rZero)
        (.seq (loadHdr rVal sNumG)
          (.seq (ram[ rVal ← rVal - rOne ]) (storeHdr sNumG rVal)))))

private def optSucc : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

private theorem DLChain.cons_of_notMem {head head' : ℕ} {prev prev' next next' : ℕ → ℕ}
    {xs : List ℕ} {h : ℕ} (hc : DLChain head prev next xs) (hnot : h ∉ xs)
    (hhead' : head' = h + 1)
    (hprev_h : prev' h = 0) (hnext_h : next' h = head)
    (hprev_hd : ∀ y ys, xs = y :: ys → prev' y = h + 1)
    (hprev_other : ∀ y ∈ xs, (∀ ys, xs ≠ y :: ys) → prev' y = prev y)
    (hnext_other : ∀ y ∈ xs, next' y = next y) :
    DLChain head' prev' next' (h :: xs) where
  nodup := List.nodup_cons.mpr ⟨hnot, hc.nodup⟩
  head_eq := hhead'
  prev_eq i hi := by
    cases i with
    | zero => exact hprev_h
    | succ j =>
      cases j with
      | zero =>
        cases xs with
        | nil => simp at hi
        | cons y ys => exact hprev_hd y ys rfl
      | succ k =>
        have hlt : k + 1 < xs.length := by simp at hi; omega
        have hmem : xs[k + 1]'hlt ∈ xs := List.getElem_mem hlt
        have hnot_hd : ∀ ys, xs ≠ (xs[k + 1]'hlt) :: ys := by
          cases xs with
          | nil => simp at hlt
          | cons y ys' =>
            intro ys heq
            injection heq with hxy _
            have h0 : (y :: ys')[0]'(by simp) = (y :: ys')[k + 1]'hlt := hxy
            have heq_idx := (List.Nodup.getElem_inj_iff hc.nodup).mp h0
            omega
        simpa using (hprev_other _ hmem hnot_hd).trans (hc.prev_eq (k + 1) hlt)
  next_eq i hi := by
    cases i with
    | zero =>
      cases xs with
      | nil => simpa [hc.head_eq] using hnext_h
      | cons y ys => simpa [hc.head_eq] using hnext_h
    | succ j =>
      have hlt : j < xs.length := by simp at hi; omega
      have hmem : xs[j]'hlt ∈ xs := List.getElem_mem hlt
      have h1 := (hnext_other _ hmem).trans (hc.next_eq j hlt)
      by_cases hlt2 : j + 1 < xs.length
      · simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right, hlt2,
          ↓reduceDIte] at h1 ⊢
        exact h1
      · simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right, hlt2,
          ↓reduceDIte] at h1 ⊢
        exact h1

private theorem DLChain.of_mem_eq {head head' : ℕ} {prev prev' next next' : ℕ → ℕ}
    {xs : List ℕ} (hc : DLChain head prev next xs)
    (hhead : head' = head)
    (hprev : ∀ k ∈ xs, prev' k = prev k)
    (hnext : ∀ k ∈ xs, next' k = next k) :
    DLChain head' prev' next' xs where
  nodup := hc.nodup
  head_eq := hhead.trans hc.head_eq
  prev_eq i hi := (hprev _ (List.getElem_mem hi)).trans (hc.prev_eq i hi)
  next_eq i hi := (hnext _ (List.getElem_mem hi)).trans (hc.next_eq i hi)

private theorem DLChain.erase_at {head head' : ℕ} {prev prev' next next' : ℕ → ℕ}
    {pre suf : List ℕ} {h : ℕ} (hc : DLChain head prev next (pre ++ h :: suf))
    (hhead' : head' = if pre.isEmpty then optSucc suf.head? else head)
    (hnext_pre : ∀ (k : ℕ) (hk : k < pre.length),
      next' (pre[k]'hk) = if k + 1 = pre.length then optSucc suf.head? else next (pre[k]'hk))
    (hprev_pre : ∀ y ∈ pre, prev' y = prev y)
    (hprev_suf : ∀ (k : ℕ) (hk : k < suf.length),
      prev' (suf[k]'hk) = if k = 0 then optSucc pre.getLast? else prev (suf[k]'hk))
    (hnext_suf : ∀ y ∈ suf, next' y = next y) :
    DLChain head' prev' next' (pre ++ suf) := by
  have hnd : (pre ++ suf).Nodup := by
    have h1 := List.nodup_append.mp hc.nodup
    have h2 := List.nodup_cons.mp h1.2.1
    refine List.nodup_append.mpr ⟨h1.1, h2.2,
      fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem h hb)⟩
  have hidx_suf : ∀ (i : ℕ) (hge : pre.length ≤ i) (hj : i - pre.length < suf.length),
      (pre ++ h :: suf)[i + 1]'(by simp; omega) = suf[i - pre.length]'hj := by
    intro i hge hj
    rw [List.getElem_append_right (by omega)]
    have : i + 1 - pre.length = (i - pre.length) + 1 := by omega
    simp [this]
  refine ⟨hnd, ?_, ?_, ?_⟩
  · cases pre with
    | nil =>
      cases suf with
      | nil => simpa [optSucc] using hhead'
      | cons y ys => simpa [optSucc] using hhead'
    | cons a as =>
      simpa [hc.head_eq] using hhead'
  · intro i hi
    have hi' : i < pre.length + suf.length := by simpa using hi
    by_cases hlt : i < pre.length
    · rw [List.getElem_append_left hlt]
      have hmem : pre[i]'hlt ∈ pre := List.getElem_mem hlt
      have horig := hc.prev_eq i (by simp; omega)
      rw [List.getElem_append_left hlt] at horig
      rw [hprev_pre _ hmem, horig]
      cases i with
      | zero => rfl
      | succ j =>
        dsimp only
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · have hj : i - pre.length < suf.length := by omega
      rw [List.getElem_append_right (by omega)]
      rw [hprev_suf (i - pre.length) hj]
      by_cases hi0 : i = pre.length
      · subst hi0
        simp only [Nat.sub_self, ↓reduceIte]
        cases pre with
        | nil => simp [optSucc]
        | cons a as =>
          have hlast : (a :: as).getLast? = some ((a :: as)[as.length]'(by simp)) := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]; rfl
          rw [hlast]
          dsimp only [optSucc, List.length_cons]
          rw [List.getElem_append_left (by simp)]
      · have hne0 : i - pre.length ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have horig := hc.prev_eq (i + 1) (by simp; omega)
        rw [hidx_suf i (by omega) hj] at horig
        rw [horig]
        cases i with
        | zero => omega
        | succ j =>
          dsimp only
          have hj_ge : pre.length ≤ j := by omega
          rw [List.getElem_append_right hj_ge, List.getElem_append_right (by omega)]
          have : j + 1 - pre.length = (j - pre.length) + 1 := by omega
          simp [this]
  · intro i hi
    have hi' : i < pre.length + suf.length := by simpa using hi
    by_cases hlt : i < pre.length
    · rw [List.getElem_append_left hlt]
      rw [hnext_pre i hlt]
      by_cases hlast : i + 1 = pre.length
      · simp only [hlast, ↓reduceIte]
        cases suf with
        | nil =>
          simp [optSucc]
        | cons y ys =>
          have hlt' : pre.length < (pre ++ y :: ys).length := by simp
          rw [dite_eq_left hlt', List.getElem_append_right le_rfl]
          simp [optSucc]
      · simp only [hlast, ↓reduceIte]
        have horig := hc.next_eq i (by simp; omega)
        rw [List.getElem_append_left hlt] at horig
        have hlt1 : i + 1 < (pre ++ h :: suf).length := by simp; omega
        have hlt2 : i + 1 < (pre ++ suf).length := by simp; omega
        simp only [hlt1, ↓reduceDIte] at horig
        simp only [hlt2, ↓reduceDIte]
        rw [horig, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · have hj : i - pre.length < suf.length := by omega
      rw [List.getElem_append_right (by omega)]
      have hmem : suf[i - pre.length]'hj ∈ suf := List.getElem_mem hj
      rw [hnext_suf _ hmem]
      have horig := hc.next_eq (i + 1) (by simp; omega)
      rw [hidx_suf i (by omega) hj] at horig
      rw [horig]
      by_cases hlt2 : i + 1 < pre.length + suf.length
      · have hlt1 : i + 1 + 1 < (pre ++ h :: suf).length := by simp; omega
        have hlt3 : i + 1 < (pre ++ suf).length := by simp; omega
        simp only [hlt1, ↓reduceDIte, hlt3]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub1 : i + 1 + 1 - pre.length = (i + 1 - pre.length) + 1 := by omega
        simp [hsub1]
      · have hlt1 : ¬(i + 1 + 1 < (pre ++ h :: suf).length) := by simp; omega
        have hlt3 : ¬(i + 1 < (pre ++ suf).length) := by simp; omega
        simp only [hlt1, ↓reduceDIte, hlt3]

private theorem DLChain.length_le_of_inj {head cap : ℕ} {prev next f : ℕ → ℕ} {xs : List ℕ}
    (hc : DLChain head prev next xs)
    (hlt : ∀ k ∈ xs, f k < cap)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    xs.length ≤ cap := by
  have hcard : (xs.toFinset.image f).card = xs.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hc.nodup]
    intro a ha b hb heq
    exact hinj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) heq
  have hsub : xs.toFinset.image f ⊆ Finset.range cap := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hlt a (List.mem_toFinset.mp ha))
  calc xs.length = (xs.toFinset.image f).card := hcard.symm
    _ ≤ (Finset.range cap).card := Finset.card_le_card hsub
    _ = cap := Finset.card_range cap

private theorem exec_dlInsertCode {w base headPtr prevPtr nextPtr cap maxE v h hBase pBase nBase :
  ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rBase ∧ vReg ≠ rH ∧
      vReg ≠ rZero ∧ vReg ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h)
    (hv_lt : v < cap) (hh_lt : h < maxE)
    (hhead_b : x.mem (base + headPtr) = hBase) (hprev_b : x.mem (base + prevPtr) = pBase)
    (hnext_b : x.mem (base + nextPtr) = nBase)
    (hdisj_hp : ∀ a b, a < cap → b < maxE → hBase + a ≠ pBase + b)
    (hdisj_hn : ∀ a b, a < cap → b < maxE → hBase + a ≠ nBase + b)
    (hdisj_pn : ∀ a b, a < maxE → b < maxE → pBase + a ≠ nBase + b)
    (hdisj_ptrs : ∀ s, s ∈ ({headPtr, prevPtr, nextPtr} : Finset ℕ) →
      (∀ a < cap, base + s ≠ hBase + a) ∧
      (∀ b < maxE, base + s ≠ pBase + b ∧ base + s ≠ nBase + b))
    {xs : List ℕ} (hxs_lt : ∀ k ∈ xs, k < maxE) (hnot : h ∉ xs)
    (hc : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k)) (fun k => x.mem (nBase + k)) xs)
    (hfit_s : Fits w (base + headPtr) ∧ Fits w (base + prevPtr) ∧ Fits w (base + nextPtr))
    (hfit_a : Fits w (hBase + cap) ∧ Fits w (pBase + maxE) ∧ Fits w (nBase + maxE) ∧
      Fits w (maxE + 1)) :
    ∃ y, ExecWithin w (dlInsertCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (h :: xs) ∧
      (∀ a, a ≠ hBase + v → a ≠ pBase + h → a ≠ nBase + h →
        (∀ y₀ ys, xs = y₀ :: ys → a ≠ pBase + y₀) → y.mem a = x.mem a) := by
  obtain ⟨hf_h, hf_p, hf_n⟩ := hfit_s
  obtain ⟨ha_h, ha_p, ha_n, ha_m1⟩ := hfit_a
  have hptr_h := hdisj_ptrs headPtr (by simp)
  have hptr_p := hdisj_ptrs prevPtr (by simp)
  have hptr_n := hdisj_ptrs nextPtr (by simp)
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := headPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg hf_h (by rw [hhead_b]; exact ha_h.of_le (by omega))
  rw [hhead_b] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide)).trans h0
  obtain ⟨x2, e2, b2, rr2, mp2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := prevPtr) (idxVal := h) (val := 0) (idx := rH) (src := rZero)
    (by decide) (by decide) b1 hh1 h0_1 hf_p (by rw [m1, hprev_b]; exact ha_p.of_le (by omega))
  rw [m1, hprev_b] at mp2 fm2
  have hh2 : x2.regs rH = h := (rr2 rH (by decide)).trans hh1
  have hrv2 : x2.regs rVal = x.mem (hBase + v) := (rr2 rVal (by decide)).trans rv1
  have hnb2 : x2.mem (base + nextPtr) = nBase := (fm2 _ (hptr_n.2 h hh_lt).1).trans hnext_b
  obtain ⟨x3, e3, b3, rr3, mn3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := nextPtr) (idxVal := h) (val := x.mem (hBase + v)) (idx := rH) (src := rVal)
    (by decide) (by decide) b2 hh2 hrv2 hf_n (by rw [hnb2]; exact ha_n.of_le (by omega))
  rw [hnb2] at mn3 fm3
  have hh3 : x3.regs rH = h := (rr3 rH (by decide)).trans hh2
  have h1_3 : x3.regs rOne = 1 :=
    (rr3 rOne (by decide)).trans ((rr2 rOne (by decide)).trans
      ((rr1 rOne (by decide) (by decide)).trans h1))
  have e4 := exec_addOne_step (w := w) (dst := rVal2) hh3 h1_3 (ha_m1.of_le (by omega))
  have hv4 : (x3.set rVal2 (h + 1)).regs vReg = v := by
    simp only [Data.set, Function.update_of_ne hv_ne.2.2.1]
    exact (rr3 vReg hv_ne.1).trans ((rr2 vReg hv_ne.1).trans
      ((rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg))
  have hhb4 : (x3.set rVal2 (h + 1)).mem (base + headPtr) = hBase :=
    (fm3 _ (hptr_h.2 h hh_lt).2).trans ((fm2 _ (hptr_h.2 h hh_lt).1).trans hhead_b)
  obtain ⟨x5, e5, b5, rr5, mh5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := headPtr) (idxVal := v) (val := h + 1) (idx := vReg) (src := rVal2)
    (x := x3.set rVal2 (h + 1)) hv_ne.1 (by decide) (by wram_simp [b3]) hv4 (by wram_simp)
    hf_h (by rw [hhb4]; exact ha_h.of_le (by omega))
  rw [hhb4] at mh5 fm5
  have hrv5 : x5.regs rVal = x.mem (hBase + v) := by
    rw [rr5 rVal (by decide)]
    simp only [Data.set, Function.update_of_ne (show rVal ≠ rVal2 by decide)]
    exact (rr3 rVal (by decide)).trans hrv2
  have h0_5 : x5.regs rZero = 0 := by
    rw [rr5 rZero (by decide)]
    simp only [Data.set, Function.update_of_ne (show rZero ≠ rVal2 by decide)]
    exact (rr3 rZero (by decide)).trans ((rr2 rZero (by decide)).trans h0_1)
  have hframe5 : ∀ a, a ≠ hBase + v → a ≠ pBase + h → a ≠ nBase + h → x5.mem a = x.mem a :=
    fun a h1 h2 h3 => (fm5 a h1).trans ((fm3 a h3).trans (fm2 a h2))
  cases xs with
  | nil =>
    have hhd0 : x.mem (hBase + v) = 0 := hc.head_eq
    have hcond : (Cond.eq rVal rZero).Holds x5 := by
      rw [Cond.holds_eq, hrv5, hhd0, h0_5]
    have hdl : DLChain (x5.mem (hBase + v)) (fun k => x5.mem (pBase + k))
        (fun k => x5.mem (nBase + k)) (h :: []) := by
      refine hc.cons_of_notMem hnot mh5 ?_ ?_
        (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      · exact (fm5 _ (hdisj_hp v h hv_lt hh_lt).symm).trans
          ((fm3 _ (hdisj_pn h h hh_lt hh_lt)).trans mp2)
      · exact (fm5 _ (hdisj_hn v h hv_lt hh_lt).symm).trans mn3
    refine ⟨x5, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq
        ((exec_nop_step rVal x5).branch_pos hcond)))))).mono (by omega),
      b5, ?_, hdl, fun a h1 h2 h3 _ => hframe5 a h1 h2 h3⟩
    intro i hi1 hi2 hi3
    rw [rr5 i hi1]; simp only [Data.set, Function.update_of_ne hi3]
    exact (rr3 i hi1).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))
  | cons y₀ ys =>
    have hy₀_lt : y₀ < maxE := hxs_lt y₀ (by simp)
    have hy₀_ne_h : y₀ ≠ h := fun heq => hnot (by rw [heq]; simp)
    have hhd_eq : x.mem (hBase + v) = y₀ + 1 := hc.head_eq
    have h1_5 : x5.regs rOne = 1 := by
      rw [rr5 rOne (by decide)]
      simp only [Data.set, Function.update_of_ne (show rOne ≠ rVal2 by decide)]; exact h1_3
    have hrv2_5 : x5.regs rVal2 = h + 1 := by
      rw [rr5 rVal2 (by decide)]; simp [Data.set]
    have hpb5 : x5.mem (base + prevPtr) = pBase :=
      (fm5 _ (hptr_p.1 v hv_lt)).trans ((fm3 _ (hptr_p.2 h hh_lt).2).trans
        ((fm2 _ (hptr_p.2 h hh_lt).1).trans hprev_b))
    obtain ⟨x6, e6, b6, _, rr6, mp6, fm6⟩ := exec_branch_eqZero_neg_subOne_storeArr (w := w)
      (base := base) (ptrSlot := prevPtr) (aBase := pBase) (v := y₀) (val := h + 1)
      (idx := rVal) (idxSrc := rVal) (valReg := rVal2) (thenCode := ram[ rVal ← rVal ])
      (by decide) (by decide) (by decide) (by decide) b5 h0_5 (hrv5.trans hhd_eq) h1_5 hrv2_5
      hpb5 (ha_p.of_le (by omega)) hf_p (ha_p.of_le (by omega))
    have hframe6 : ∀ a, a ≠ hBase + v → a ≠ pBase + h → a ≠ nBase + h → a ≠ pBase + y₀ →
        x6.mem a = x.mem a := fun a h1 h2 h3 h4 => (fm6 a h4).trans (hframe5 a h1 h2 h3)
    have hdl : DLChain (x6.mem (hBase + v)) (fun k => x6.mem (pBase + k))
        (fun k => x6.mem (nBase + k)) (h :: (y₀ :: ys)) := by
      refine hc.cons_of_notMem hnot
        ((fm6 _ (hdisj_hp v y₀ hv_lt hy₀_lt)).trans mh5)
        ((fm6 _ (by omega)).trans ((fm5 _ (hdisj_hp v h hv_lt hh_lt).symm).trans
          ((fm3 _ (hdisj_pn h h hh_lt hh_lt)).trans mp2)))
        ((fm6 _ (hdisj_pn y₀ h hy₀_lt hh_lt).symm).trans
          ((fm5 _ (hdisj_hn v h hv_lt hh_lt).symm).trans mn3))
        (fun y₁ ys₁ heq => by cases heq; exact mp6)
        (fun y₁ hy₁ hnhd => by
          have hy₁_lt : y₁ < maxE := hxs_lt y₁ hy₁
          have hy₁_ne_y0 : y₁ ≠ y₀ := fun heq => hnhd ys (by rw [heq])
          have hy₁_ne_h : y₁ ≠ h := fun heq => hnot (by rw [← heq]; exact hy₁)
          exact hframe6 _ (hdisj_hp v y₁ hv_lt hy₁_lt).symm (by omega)
            (hdisj_pn y₁ h hy₁_lt hh_lt) (by omega))
        (fun y₁ hy₁ => by
          have hy₁_lt : y₁ < maxE := hxs_lt y₁ hy₁
          have hy₁_ne_h : y₁ ≠ h := fun heq => hnot (by rw [← heq]; exact hy₁)
          exact hframe6 _ (hdisj_hn v y₁ hv_lt hy₁_lt).symm (hdisj_pn h y₁ hh_lt hy₁_lt).symm
            (by omega) (hdisj_pn y₀ y₁ hy₀_lt hy₁_lt).symm)
    refine ⟨x6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by omega), b6, ?_, hdl,
      fun a h1 h2 h3 h4 => hframe6 a h1 h2 h3 (h4 y₀ ys rfl)⟩
    intro i hi1 hi2 hi3
    rw [rr6 i hi1 hi2, rr5 i hi1]; simp only [Data.set, Function.update_of_ne hi3]
    exact (rr3 i hi1).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))

private theorem exec_dlUnlinkCode {w base headPtr prevPtr nextPtr cap maxE v h hBase pBase nBase :
  ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧ vReg ≠ rH ∧
      vReg ≠ rZero ∧ vReg ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h)
    (hv_lt : v < cap) (hh_lt : h < maxE)
    (hhead_b : x.mem (base + headPtr) = hBase) (hprev_b : x.mem (base + prevPtr) = pBase)
    (hnext_b : x.mem (base + nextPtr) = nBase)
    (hdisj_hp : ∀ a b, a < cap → b < maxE → hBase + a ≠ pBase + b)
    (hdisj_hn : ∀ a b, a < cap → b < maxE → hBase + a ≠ nBase + b)
    (hdisj_pn : ∀ a b, a < maxE → b < maxE → pBase + a ≠ nBase + b)
    (hdisj_ptrs : ∀ s, s ∈ ({headPtr, prevPtr, nextPtr} : Finset ℕ) →
      (∀ a < cap, base + s ≠ hBase + a) ∧
      (∀ b < maxE, base + s ≠ pBase + b ∧ base + s ≠ nBase + b))
    {pre suf : List ℕ} (hxs_lt : ∀ k ∈ pre ++ h :: suf, k < maxE)
    (hc : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k)) (fun k => x.mem (nBase + k))
      (pre ++ h :: suf))
    (hfit_s : Fits w (base + headPtr) ∧ Fits w (base + prevPtr) ∧ Fits w (base + nextPtr))
    (hfit_a : Fits w (hBase + cap) ∧ Fits w (pBase + maxE) ∧ Fits w (nBase + maxE)) :
    ∃ y, ExecWithin w (dlUnlinkCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (pre ++ suf) ∧
      (∀ a, a ≠ hBase + v →
        (∀ k ∈ pre, a ≠ nBase + k) → (∀ k ∈ suf, a ≠ pBase + k) → y.mem a = x.mem a) := by
  obtain ⟨hf_h, hf_p, hf_n⟩ := hfit_s
  obtain ⟨ha_h, ha_p, ha_n⟩ := hfit_a
  have hptr_h := hdisj_ptrs headPtr (by simp)
  have hptr_p := hdisj_ptrs prevPtr (by simp)
  have hptr_n := hdisj_ptrs nextPtr (by simp)
  have hpos_h : pre.length < (pre ++ h :: suf).length := by simp
  have hget_h : (pre ++ h :: suf)[pre.length]'hpos_h = h := by
    rw [List.getElem_append_right le_rfl]; simp
  have hp_eq : x.mem (pBase + h) = optSucc pre.getLast? := by
    have hpe := hc.prev_eq pre.length hpos_h
    rw [hget_h] at hpe
    cases pre with
    | nil => simpa [optSucc] using hpe
    | cons a as =>
      have hlast : (a :: as).getLast? = some ((a :: as)[as.length]'(by simp)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]; rfl
      rw [hlast]
      dsimp only [optSucc, List.length_cons] at hpe ⊢
      have hget_l : ((a :: as) ++ h :: suf)[as.length]'(by simp) = (a :: as)[as.length]'(by simp) :=
        List.getElem_append_left (by simp)
      simpa only [List.cons_append] using hpe.trans (congrArg (· + 1) hget_l)
  have hn_eq : x.mem (nBase + h) = optSucc suf.head? := by
    have hne := hc.next_eq pre.length hpos_h
    rw [hget_h] at hne
    cases suf with
    | nil =>
      have hnot : ¬(pre.length + 1 < (pre ++ h :: []).length) := by simp
      simpa [optSucc, hnot] using hne
    | cons y ys =>
      have hlt : pre.length + 1 < (pre ++ h :: y :: ys).length := by simp
      simp only [hlt, ↓reduceDIte] at hne
      rw [List.getElem_append_right (by omega)] at hne
      simpa [optSucc] using hne
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := prevPtr) (idxVal := h) (dst := rVal) (idx := rH)
    (by decide) (by decide) hb hh_reg hf_p (by rw [hprev_b]; exact ha_p.of_le (by omega))
  rw [hprev_b] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := nextPtr) (idxVal := h) (dst := rVal2) (idx := rH)
    (by decide) (by decide) b1 hh1 hf_n (by rw [m1, hnext_b]; exact ha_n.of_le (by omega))
  rw [m1, hnext_b] at rv2
  have hrv1_2 : x2.regs rVal = x.mem (pBase + h) := (rr2 rVal (by decide) (by decide)).trans rv1
  have h0_2 : x2.regs rZero = 0 :=
    (rr2 rZero (by decide) (by decide)).trans ((rr1 rZero (by decide) (by decide)).trans h0)
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide) (by decide)).trans h1)
  have hv2 : x2.regs vReg = v :=
    (rr2 vReg hv_ne.1 hv_ne.2.2.1).trans ((rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg)
  -- Branch 1: update head or `next[pre.last]`.
  have hbr1 : ∃ x3, ExecWithin w
      (.branch (.eq rVal rZero) (storeArr headPtr vReg rVal2)
        (.seq (ram[ rVal3 ← rVal - rOne ]) (storeArr nextPtr rVal3 rVal2))) x2 x3 10 ∧
      x3.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal3 → x3.regs i = x2.regs i) ∧
      x3.mem (hBase + v) = (if pre.isEmpty then optSucc suf.head? else x.mem (hBase + v)) ∧
      (∀ (k : ℕ) (hk : k < pre.length), x3.mem (nBase + pre[k]'hk) =
        if k + 1 = pre.length then optSucc suf.head? else x.mem (nBase + pre[k]'hk)) ∧
      (∀ a, a ≠ hBase + v → (∀ k ∈ pre, a ≠ nBase + k) → x3.mem a = x.mem a) := by
    cases pre with
    | nil =>
      have hp0 : x.mem (pBase + h) = 0 := by simpa [optSucc] using hp_eq
      have hcond : (Cond.eq rVal rZero).Holds x2 := by rw [Cond.holds_eq, hrv1_2, hp0, h0_2]
      obtain ⟨x3, e3, b3, rr3, mh3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
        (ptrSlot := headPtr) (idxVal := v) (val := x.mem (nBase + h)) (idx := vReg) (src := rVal2)
        hv_ne.1 (by decide) b2 hv2 rv2 hf_h (by rw [m2, m1, hhead_b]; exact ha_h.of_le (by omega))
      rw [m2, m1, hhead_b] at mh3 fm3
      refine ⟨x3, (e3.branch_pos hcond).mono (by omega), b3, fun i hi _ => rr3 i hi,
        by simpa using mh3.trans hn_eq, fun k hk => by simp at hk, fun a ha _ => fm3 a ha⟩
    | cons a as =>
      have hlast_eq : (a :: as).getLast? = some ((a :: as)[as.length]'(by simp)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]; rfl
      set p := (a :: as)[as.length]'(by simp) with hp_def
      have hp_mem : p ∈ a :: as := List.getElem_mem (by simp)
      have hp_lt : p < maxE := hxs_lt p (List.mem_append_left _ hp_mem)
      have hp_p1 : x.mem (pBase + h) = p + 1 := by simpa [hlast_eq, optSucc] using hp_eq
      have hnb2 : x2.mem (base + nextPtr) = nBase := by rw [m2, m1, hnext_b]
      obtain ⟨x3, e3, b3, _, rr3, mn3, fm3⟩ := exec_branch_eqZero_neg_subOne_storeArr (w := w)
        (base := base) (ptrSlot := nextPtr) (aBase := nBase) (v := p) (val := x.mem (nBase + h))
        (idx := rVal3) (idxSrc := rVal) (valReg := rVal2) (thenCode := storeArr headPtr vReg rVal2)
        (by decide) (by decide) (by decide) (by decide) b2 h0_2 (hrv1_2.trans hp_p1) h1_2 rv2
        hnb2 (ha_n.of_le (by omega)) hf_n (ha_n.of_le (by omega))
      have hframe3 : ∀ c, c ≠ nBase + p → x3.mem c = x.mem c :=
        fun c hc => (fm3 c hc).trans ((congrFun m2 c).trans (congrFun m1 c))
      refine ⟨x3, e3.mono (by omega), b3, rr3,
        by simpa using hframe3 _ (hdisj_hn v p hv_lt hp_lt), ?_,
          fun c _ hc => hframe3 c (hc p hp_mem)⟩
      intro k hk
      by_cases hkl : k + 1 = (a :: as).length
      · have hk_eq : k = as.length := by simp at hkl; omega
        subst hk_eq
        simp only [List.length_cons, ↓reduceIte]
        exact mn3.trans hn_eq
      · simp only [hkl, ↓reduceIte]
        have hne_p : (a :: as)[k]'hk ≠ p := by
          intro heq
          have hnd_pre : (a :: as).Nodup := (List.nodup_append.mp hc.nodup).1
          have := (List.Nodup.getElem_inj_iff hnd_pre).mp heq
          simp at hkl; omega
        exact hframe3 _ (by omega)
  obtain ⟨x3, e3, b3, rr3, hhd3, hnext3, hframe3⟩ := hbr1
  have hrv1_3 : x3.regs rVal = x.mem (pBase + h) := (rr3 rVal (by decide) (by decide)).trans hrv1_2
  have hrv2_3 : x3.regs rVal2 = x.mem (nBase + h) := (rr3 rVal2 (by decide) (by decide)).trans rv2
  have h0_3 : x3.regs rZero = 0 := (rr3 rZero (by decide) (by decide)).trans h0_2
  have h1_3 : x3.regs rOne = 1 := (rr3 rOne (by decide) (by decide)).trans h1_2
  -- Branch 2: update `prev[suf.head]` if `suf ≠ []`.
  have hbr2 : ∃ y, ExecWithin w
      (.branch (.eq rVal2 rZero) (ram[ rVal2 ← rVal2 ])
        (.seq (ram[ rVal3 ← rVal2 - rOne ]) (storeArr prevPtr rVal3 rVal))) x3 y 10 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x3.regs i) ∧
      (∀ (k : ℕ) (hk : k < suf.length), y.mem (pBase + suf[k]'hk) =
        if k = 0 then optSucc pre.getLast? else x.mem (pBase + suf[k]'hk)) ∧
      (∀ a, (∀ k ∈ suf, a ≠ pBase + k) → y.mem a = x3.mem a) := by
    cases suf with
    | nil =>
      have hn0 : x.mem (nBase + h) = 0 := by simpa [optSucc] using hn_eq
      have hcond : (Cond.eq rVal2 rZero).Holds x3 := by rw [Cond.holds_eq, hrv2_3, hn0, h0_3]
      exact ⟨x3, ((exec_nop_step rVal2 x3).branch_pos hcond).mono (by omega), b3,
        fun _ _ _ _ => rfl, fun k hk => by simp at hk, fun _ _ => rfl⟩
    | cons y₀ ys =>
      have hy₀_lt : y₀ < maxE := hxs_lt y₀ (by simp)
      have hn_y0 : x.mem (nBase + h) = y₀ + 1 := by simpa [optSucc] using hn_eq
      have hpb3 : x3.mem (base + prevPtr) = pBase := by
        rw [hframe3 _ (hptr_p.1 v hv_lt)
          (fun k hk => (hptr_p.2 k (hxs_lt k (List.mem_append_left _ hk))).2)]
        exact hprev_b
      obtain ⟨y, e4, by_, _, rry, mpy, fmy⟩ := exec_branch_eqZero_neg_subOne_storeArr (w := w)
        (base := base) (ptrSlot := prevPtr) (aBase := pBase) (v := y₀) (val := x.mem (pBase + h))
        (idx := rVal3) (idxSrc := rVal2) (valReg := rVal) (thenCode := ram[ rVal2 ← rVal2 ])
        (by decide) (by decide) (by decide) (by decide) b3 h0_3 (hrv2_3.trans hn_y0) h1_3 hrv1_3
        hpb3 (ha_p.of_le (by omega)) hf_p (ha_p.of_le (by omega))
      refine ⟨y, e4.mono (by omega), by_,
        fun i hi1 _ hi3 => rry i hi1 hi3, ?_, fun a ha => fmy a (ha y₀ (by simp))⟩
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte, List.getElem_cons_zero]; exact mpy.trans hp_eq
      · simp only [hk0, ↓reduceIte]
        have hnd_suf : (y₀ :: ys).Nodup :=
          (List.nodup_cons.mp (List.nodup_append.mp hc.nodup).2.1).2
        have hne_y0 : (y₀ :: ys)[k]'hk ≠ y₀ := by
          intro heq
          have h0_eq : (y₀ :: ys)[0]'(by simp) = y₀ := rfl
          have := (List.Nodup.getElem_inj_iff hnd_suf).mp (heq.trans h0_eq.symm)
          omega
        have hk_lt : (y₀ :: ys)[k]'hk < maxE :=
          hxs_lt _ (List.mem_append_right _ (List.mem_cons_of_mem h (List.getElem_mem hk)))
        exact (fmy _ (by omega)).trans (hframe3 _ (hdisj_hp v _ hv_lt hk_lt).symm
          (fun p hp => hdisj_pn _ p hk_lt (hxs_lt p (List.mem_append_left _ hp))))
  obtain ⟨y, e4, by_, rry, hprev_suf, hframe4⟩ := hbr2
  have hdl : DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k))
      (fun k => y.mem (nBase + k)) (pre ++ suf) := by
    refine hc.erase_at ?_ ?_ ?_ hprev_suf ?_
    · exact (hframe4 _ (fun k hk => hdisj_hp v k hv_lt
        (hxs_lt k (List.mem_append_right _ (List.mem_cons_of_mem h hk))))).trans hhd3
    · intro k hk
      have hk_lt : pre[k]'hk < maxE := hxs_lt _ (List.mem_append_left _ (List.getElem_mem hk))
      exact (hframe4 _ (fun s hs => (hdisj_pn s _
        (hxs_lt s (List.mem_append_right _ (List.mem_cons_of_mem h hs))) hk_lt).symm)).trans
        (hnext3 k hk)
    · intro p hp
      have hp_lt : p < maxE := hxs_lt p (List.mem_append_left _ hp)
      have hp_not_suf : ∀ s ∈ suf, p ≠ s := fun s hs heq => by
        subst heq
        exact (List.nodup_append.mp hc.nodup).2.2 p hp p (List.mem_cons_of_mem h hs) rfl
      exact (hframe4 _ (fun s hs => by have := hp_not_suf s hs; omega)).trans
        (hframe3 _ (hdisj_hp v p hv_lt hp_lt).symm
          (fun q hq => hdisj_pn p q hp_lt (hxs_lt q (List.mem_append_left _ hq))))
    · intro s hs
      have hs_lt : s < maxE := hxs_lt s (List.mem_append_right _ (List.mem_cons_of_mem h hs))
      have hs_not_pre : ∀ p ∈ pre, s ≠ p := fun p hp heq => by
        subst heq
        exact (List.nodup_append.mp hc.nodup).2.2 s hp s (List.mem_cons_of_mem h hs) rfl
      exact (hframe4 _ (fun t ht => (hdisj_pn t s
        (hxs_lt t (List.mem_append_right _ (List.mem_cons_of_mem h ht))) hs_lt).symm)).trans
        (hframe3 _ (hdisj_hn v s hv_lt hs_lt).symm (fun p hp => by have := hs_not_pre p hp; omega))
  refine ⟨y, (e1.seq (e2.seq (e3.seq e4))).mono (by omega), by_, ?_, hdl,
    fun a h1 h2 h3 => (hframe4 a h3).trans (hframe3 a h1 h2)⟩
  intro i hi1 hi2 hi3 hi4
  exact (rry i hi1 hi3 hi4).trans ((rr3 i hi1 hi4).trans ((rr2 i hi1 hi3).trans (rr1 i hi1 hi2)))

/-- Allocate a free handle into `rH` and link edge `(rU, rV)` into `G` (`≤ 120` insts), preserving
`HdrInv`, `PoolInv`, `SubgraphInv`, `MatchInv`, and updating `memHandleEdge`, `memGraph`, and
`numG` (`+ 1`). -/
def allocAndLinkGCode : Code .standard 48 :=
  .seq allocHandleCode linkGCode

/-- Unlink edge `rH` (`inH = 0, inM = 0`) from `G`, recycle `rH` onto `freeStack`, and decrement
`numG` (`≤ 110` insts), preserving `HdrInv`, `PoolInv`, `SubgraphInv`, `MatchInv`, and updating
`memHandleEdge`, `memGraph`, and `numG` (`- 1`). -/
def unlinkAndFreeGCode : Code .standard 48 :=
  .seq unlinkGCode freeHandleCode

private theorem exec_allocHandleCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hfree : ∃ h₀ : Fin P.maxEdges, x.mem (aAlive P base + h₀.val) = 0) :
    ∃ (y : Data 48) (h : Fin P.maxEdges), ExecWithin w allocHandleCode x y 20 ∧
      y.regs rBase = base ∧ y.regs rH = h.val ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rH → y.regs i = x.regs i) ∧
      x.mem (aAlive P base + h.val) = 0 ∧
      x.mem (base + sBump) ≤ y.mem (base + sBump) ∧
      y.mem (base + sBump) ≤ P.maxEdges ∧
      y.mem (base + sFreeTop) ≤ y.mem (base + sBump) ∧
      h.val < y.mem (base + sBump) ∧
      (∀ i < y.mem (base + sFreeTop), y.mem (aFreeStack P base + i) < y.mem (base + sBump)) ∧
      (∀ i j, i < y.mem (base + sFreeTop) → j < y.mem (base + sFreeTop) →
        y.mem (aFreeStack P base + i) = y.mem (aFreeStack P base + j) → i = j) ∧
      (∀ h' : Fin P.maxEdges, h'.val < y.mem (base + sBump) → h' ≠ h →
        (x.mem (aAlive P base + h'.val) = 0 ↔
          ∃ i < y.mem (base + sFreeTop), y.mem (aFreeStack P base + i) = h'.val)) ∧
      (∀ i < y.mem (base + sFreeTop), y.mem (aFreeStack P base + i) ≠ h.val) ∧
      (∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by unfold Params.wordBound; omega)
  have hsp_eq : P.space = 64 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      2 * P.nL * P.betaScan + P.nR * P.betaScan + 16 := rfl
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sFreeTop) (dst :=
      rVal) (by decide) hb (hfit_sp.of_le (by dsimp only [sFreeTop]; omega))
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide)).trans h0
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  by_cases hft0 : x.mem (base + sFreeTop) = 0
  · have hcond : (Cond.eq rVal rZero).Holds x1 := by rw [Cond.holds_eq, rv1, hft0, h0_1]
    have hbump_lt : x.mem (base + sBump) < P.maxEdges := by
      obtain ⟨h₀, hh₀⟩ := hfree
      by_contra hge
      have hlt : h₀.val < x.mem (base + sBump) := by have := h₀.isLt; omega
      obtain ⟨i, hi, _⟩ := (hp.free_iff h₀ hlt).mp hh₀
      omega
    let h : Fin P.maxEdges := ⟨x.mem (base + sBump), hbump_lt⟩
    have hal_h : x.mem (aAlive P base + h.val) = 0 := by
      rcases hp.alive_bool h with h0' | h1'
      · exact h0'
      · have := hp.alive_lt_bump h h1'; dsimp only [h] at this; omega
    obtain ⟨x2, e2, m2, b2, rh2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
      (slot := sBump) (dst := rH) (by decide) b1 (hfit_sp.of_le (by dsimp only [sBump]; omega))
    rw [m1] at rh2
    have h1_2 : x2.regs rOne = 1 := (rr2 rOne (by decide) (by decide)).trans h1_1
    obtain ⟨_, y, e3, e4, by_, _, rry, mby, fmy⟩ := exec_addOne_storeHdr_step (w := w)
      (base := base) (slot := sBump) (v := x.mem (base + sBump)) (dst := rVal) (src := rH)
      (by decide) (by decide) b2 rh2 h1_2 (hfit_sp.of_le (by omega))
      (hfit_sp.of_le (by dsimp only [sBump]; omega))
    have hframe : ∀ a, a ≠ base + sBump → y.mem a = x.mem a :=
      fun a ha => (fmy a ha).trans ((congrFun m2 a).trans (congrFun m1 a))
    have hft_y : y.mem (base + sFreeTop) = 0 :=
      (hframe _ (by dsimp only [sFreeTop, sBump]; omega)).trans hft0
    refine ⟨y, h, (e1.seq ((e2.seq (e3.seq e4)).branch_pos hcond)).mono (by omega), by_,
      (rry rH (by decide) (by decide)).trans rh2,
      fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans ((rr2 i hi1 hi3).trans (rr1 i hi1 hi2)),
      hal_h, by omega, by omega, by omega, by dsimp only [h]; omega,
      fun i hi => by omega, fun i _ hi => by omega, ?_, fun i hi => by omega,
      fun a ha _ => hframe a ha⟩
    intro h' hlt' hne
    have hlt_old : h'.val < x.mem (base + sBump) := by
      have : h'.val ≠ x.mem (base + sBump) := fun heq => hne (Fin.ext heq)
      omega
    rw [hft_y]
    constructor
    · intro h0'; obtain ⟨i, hi, _⟩ := (hp.free_iff h' hlt_old).mp h0'; omega
    · rintro ⟨i, hi, _⟩; omega
  · have hnc : ¬(Cond.eq rVal rZero).Holds x1 := by rw [Cond.holds_eq, rv1, h0_1]; omega
    have hft_pos : 1 ≤ x.mem (base + sFreeTop) := by omega
    set topIdx := x.mem (base + sFreeTop) - 1 with htop_def
    have htop_lt : topIdx < x.mem (base + sFreeTop) := by omega
    have hh_lt_bump : x.mem (aFreeStack P base + topIdx) < x.mem (base + sBump) :=
      hp.freeStack_lt topIdx htop_lt
    have hh_lt : x.mem (aFreeStack P base + topIdx) < P.maxEdges :=
      lt_of_lt_of_le hh_lt_bump hp.bump_le
    let h : Fin P.maxEdges := ⟨x.mem (aFreeStack P base + topIdx), hh_lt⟩
    have hal_h : x.mem (aAlive P base + h.val) = 0 :=
      (hp.free_iff h hh_lt_bump).mpr ⟨topIdx, htop_lt, rfl⟩
    have htop_lt_me : topIdx < P.maxEdges := by
      have hft := hp.freeTop_le
      have hbm := hp.bump_le
      omega
    obtain ⟨_, x3, e2, e3, b3, hrv3, rr3, mft3, fm3⟩ := exec_subOne_storeHdr_step (w := w)
      (base := base) (slot := sFreeTop) (v := x.mem (base + sFreeTop)) (dst := rVal) (src := rVal)
      (by decide) (by decide) b1 rv1 h1_1
      (hfit_sp.of_le (by omega))
      (hfit_sp.of_le (by dsimp only [sFreeTop]; omega))
    have hfs_ptr : x3.mem (base + pFreeStack) = aFreeStack P base := by
      rw [fm3 _ (by dsimp only [pFreeStack, sFreeTop]; omega), m1]
      exact hhdr.hPtr pFreeStack (by decide) (by decide)
    obtain ⟨y, e4, my, by_, rhy, rry⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := pFreeStack) (idxVal := topIdx) (dst := rH) (idx := rVal)
      (by decide) (by decide) b3 hrv3
      (hfit_sp.of_le (by dsimp only [pFreeStack]; omega))
      (by rw [hfs_ptr]; exact hfit_sp.of_le (by unfold aFreeStack; omega))
    have hframe : ∀ a, a ≠ base + sFreeTop → y.mem a = x.mem a :=
      fun a ha => (congrFun my a).trans ((fm3 a ha).trans (congrFun m1 a))
    have hfs_eq : ∀ i < P.maxEdges, y.mem (aFreeStack P base + i) = x.mem (aFreeStack P base + i) :=
      fun i _ => hframe _ (by unfold aFreeStack; dsimp only [sFreeTop]; omega)
    have hft_y : y.mem (base + sFreeTop) = topIdx := (congrFun my _).trans mft3
    have hbm_y : y.mem (base + sBump) = x.mem (base + sBump) :=
      hframe _ (by dsimp only [sBump, sFreeTop]; omega)
    have rhy' : y.regs rH = h.val := by
      rw [rhy, hfs_ptr, fm3 _ (by unfold aFreeStack; dsimp only [sFreeTop]; omega), m1]
    refine ⟨y, h, (e1.seq ((e2.seq (e3.seq e4)).branch_neg hnc)).mono (by omega), by_, rhy',
      fun i hi1 hi2 hi3 => (rry i hi1 hi3).trans ((rr3 i hi1 hi2).trans (rr1 i hi1 hi2)),
      hal_h, by rw [hbm_y], by rw [hbm_y]; exact hp.bump_le,
      by rw [hft_y, hbm_y]; have := hp.freeTop_le; omega,
      by rw [hbm_y]; exact hh_lt_bump, ?_, ?_, ?_, ?_, fun a _ ha => hframe a ha⟩
    · intro i hi
      rw [hft_y] at hi; rw [hbm_y, hfs_eq i (by omega)]
      exact hp.freeStack_lt i (by omega)
    · intro i j hi hj heq
      rw [hft_y] at hi hj
      rw [hfs_eq i (by omega), hfs_eq j (by omega)] at heq
      exact hp.freeStack_nodup i j (by omega) (by omega) heq
    · intro h' hlt' hne
      rw [hbm_y] at hlt'
      rw [hp.free_iff h' hlt']
      constructor
      · rintro ⟨i, hi, heq⟩
        have hine : i ≠ topIdx := by
          intro hEq; subst hEq; exact hne (Fin.ext heq.symm)
        exact ⟨i, by rw [hft_y]; omega, (hfs_eq i (by omega)).trans heq⟩
      · rintro ⟨i, hi, heq⟩
        rw [hft_y] at hi
        exact ⟨i, by omega, (hfs_eq i (by omega)).symm.trans heq⟩
    · intro i hi heq
      rw [hft_y] at hi
      rw [hfs_eq i (by omega)] at heq
      have := hp.freeStack_nodup i topIdx (by omega) htop_lt heq
      omega

private theorem HdrInv.ptr_eq {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (h : HdrInv P base mem) {s v : ℕ} (h1 : 21 ≤ s) (h2 : s ≤ 57)
    (hv : ptrSlotVal P base s = v) : mem (base + s) = v :=
  (h.hPtr s h1 h2).trans hv

private theorem PoolInv.of_eq {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hp : PoolInv P base mem)
    (h1 : mem' (base + sBump) = mem (base + sBump) ∧
      mem' (base + sFreeTop) = mem (base + sFreeTop) ∧
      mem' (base + sNumG) = mem (base + sNumG))
    (h2 : ∀ h : Fin P.maxEdges,
      mem' (aUEnd P base + h.val) = mem (aUEnd P base + h.val) ∧
      mem' (aVEnd P base + h.val) = mem (aVEnd P base + h.val) ∧
      mem' (aAlive P base + h.val) = mem (aAlive P base + h.val) ∧
      mem' (aPrevL P base + h.val) = mem (aPrevL P base + h.val) ∧
      mem' (aNextL P base + h.val) = mem (aNextL P base + h.val) ∧
      mem' (aPrevR P base + h.val) = mem (aPrevR P base + h.val) ∧
      mem' (aNextR P base + h.val) = mem (aNextR P base + h.val) ∧
      mem' (aFreeStack P base + h.val) = mem (aFreeStack P base + h.val))
    (h3 : ∀ u : Fin P.nL, mem' (aHeadL P base + u.val) = mem (aHeadL P base + u.val))
    (h4 : ∀ v : Fin P.nR, mem' (aHeadR P base + v.val) = mem (aHeadR P base + v.val)) :
    PoolInv P base mem' := by
  have hfs : ∀ i < mem (base + sFreeTop),
      mem' (aFreeStack P base + i) = mem (aFreeStack P base + i) := fun i hi =>
    (h2 ⟨i, lt_of_lt_of_le hi (hp.freeTop_le.trans hp.bump_le)⟩).2.2.2.2.2.2.2
  refine ⟨h1.1.symm ▸ hp.bump_le, h1.1.symm ▸ h1.2.1.symm ▸ hp.freeTop_le,
    fun i hi => by rw [h1.2.1] at hi; rw [h1.1, hfs i hi]; exact hp.freeStack_lt i hi,
    fun i j hi hj heq => by
      rw [h1.2.1] at hi hj; rw [hfs i hi, hfs j hj] at heq; exact hp.freeStack_nodup i j hi hj heq,
    fun h => (h2 h).2.2.1.symm ▸ hp.alive_bool h,
    fun h ha => by rw [h1.1]; exact hp.alive_lt_bump h ((h2 h).2.2.1 ▸ ha),
    fun h hlt => by
      rw [h1.1] at hlt; rw [(h2 h).2.2.1, hp.free_iff h hlt, h1.2.1]
      exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs i hi).trans heq⟩,
        fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs i hi).symm.trans heq⟩⟩,
    fun h ha => by rw [(h2 h).1, (h2 h).2.1]; exact hp.ends_lt h ((h2 h).2.2.1 ▸ ha),
    fun h₁ h₂ ha₁ ha₂ hu hv => hp.simple h₁ h₂ ((h2 h₁).2.2.1 ▸ ha₁) ((h2 h₂).2.2.1 ▸ ha₂)
      (((h2 h₁).1.symm.trans hu).trans (h2 h₂).1) (((h2 h₁).2.1.symm.trans hv).trans (h2 h₂).2.1),
    by rw [h1.2.2, hp.numG_eq]; congr 1; ext h; simp [(h2 h).2.2.1],
    fun u => by
      obtain ⟨xs, hdl, hmem⟩ := hp.listL u
      refine ⟨xs, ⟨hdl.nodup, (h3 u).trans hdl.head_eq, ?_, ?_⟩, fun k => by
        rw [hmem k]
        exact ⟨fun ⟨h, hk, ha, hu⟩ => ⟨h, hk, (h2 h).2.2.1.trans ha, (h2 h).1.trans hu⟩,
          fun ⟨h, hk, ha, hu⟩ => ⟨h, hk, (h2 h).2.2.1.symm.trans ha, (h2 h).1.symm.trans hu⟩⟩⟩
      · intro i hi
        obtain ⟨h, hk, _⟩ := (hmem _).mp (List.getElem_mem hi)
        rw [← hk, (h2 h).2.2.2.1, hk]; exact hdl.prev_eq i hi
      · intro i hi
        obtain ⟨h, hk, _⟩ := (hmem _).mp (List.getElem_mem hi)
        rw [← hk, (h2 h).2.2.2.2.1, hk]; exact hdl.next_eq i hi,
    fun v => by
      obtain ⟨xs, hdl, hmem⟩ := hp.listR v
      refine ⟨xs, ⟨hdl.nodup, (h4 v).trans hdl.head_eq, ?_, ?_⟩, fun k => by
        rw [hmem k]
        exact ⟨fun ⟨h, hk, ha, hv⟩ => ⟨h, hk, (h2 h).2.2.1.trans ha, (h2 h).2.1.trans hv⟩,
          fun ⟨h, hk, ha, hv⟩ => ⟨h, hk, (h2 h).2.2.1.symm.trans ha, (h2 h).2.1.symm.trans hv⟩⟩⟩
      · intro i hi
        obtain ⟨h, hk, _⟩ := (hmem _).mp (List.getElem_mem hi)
        rw [← hk, (h2 h).2.2.2.2.2.1, hk]; exact hdl.prev_eq i hi
      · intro i hi
        obtain ⟨h, hk, _⟩ := (hmem _).mp (List.getElem_mem hi)
        rw [← hk, (h2 h).2.2.2.2.2.2.1, hk]; exact hdl.next_eq i hi⟩

private theorem StackInv.of_eq {cap len len' : ℕ} {stack stack' flag flag' : ℕ → ℕ}
    (hs : StackInv cap len stack flag) (hlen : len' = len)
    (hst : ∀ i < cap, stack' i = stack i) (hfl : ∀ v < cap, flag' v = flag v) :
    StackInv cap len' stack' flag' where
  len_le := hlen.symm ▸ hs.len_le
  mem_valid i hi := by
    rw [hlen] at hi
    rw [hst i (lt_of_lt_of_le hi hs.len_le)]
    have hmv := hs.mem_valid i hi
    exact ⟨hmv.1, (hfl _ hmv.1).trans hmv.2⟩
  nodup i j hi hj heq := by
    rw [hlen] at hi hj
    rw [hst i (lt_of_lt_of_le hi hs.len_le), hst j (lt_of_lt_of_le hj hs.len_le)] at heq
    exact hs.nodup i j hi hj heq
  flag_iff v hv := by
    rw [hfl v hv, hlen]
    exact ⟨(hs.flag_iff v hv).1, (hs.flag_iff v hv).2.trans
      ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (hst i (lt_of_lt_of_le hi hs.len_le)).trans h⟩,
       fun ⟨i, hi, h⟩ => ⟨i, hi, (hst i (lt_of_lt_of_le hi hs.len_le)).symm.trans h⟩⟩⟩

private theorem actFields_of_eq {cap cnt cnt' : ℕ}
    {act act' pos pos' deg deg' : ℕ → ℕ}
    (hcnt_le : cnt ≤ cap)
    (hact : ∀ i < cnt, ∃ u : Fin cap, act i = u.val ∧ pos u.val = i + 1 ∧ 0 < deg u.val)
    (hpos : ∀ u : Fin cap, (deg u.val = 0 → pos u.val = 0) ∧
      (0 < deg u.val → ∃ i < cnt, pos u.val = i + 1 ∧ act i = u.val))
    (hcnt_eq : cnt' = cnt) (hact_eq : ∀ i < cap, act' i = act i)
    (hpos_eq : ∀ u : Fin cap, pos' u.val = pos u.val)
    (hdeg_eq : ∀ u : Fin cap, deg' u.val = deg u.val) :
    cnt' ≤ cap ∧
      (∀ i < cnt', ∃ u : Fin cap, act' i = u.val ∧ pos' u.val = i + 1 ∧ 0 < deg' u.val) ∧
      (∀ u : Fin cap, (deg' u.val = 0 → pos' u.val = 0) ∧
        (0 < deg' u.val → ∃ i < cnt', pos' u.val = i + 1 ∧ act' i = u.val)) :=
  ⟨hcnt_eq.symm ▸ hcnt_le,
   fun i hi => by
     rw [hcnt_eq] at hi
     obtain ⟨u, ha, hp, hd⟩ := hact i hi
     exact ⟨u, (hact_eq i (lt_of_lt_of_le hi hcnt_le)).trans ha,
       (hpos_eq u).trans hp, (hdeg_eq u).symm ▸ hd⟩,
   fun u => by
     rw [hdeg_eq u, hpos_eq u, hcnt_eq]
     exact ⟨(hpos u).1, fun hgt => by
       obtain ⟨i, hi, hp, ha⟩ := (hpos u).2 hgt
       exact ⟨i, hi, hp, (hact_eq i (lt_of_lt_of_le hi hcnt_le)).trans ha⟩⟩⟩

private theorem SubgraphInv.of_eq {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem)
    (hscal : mem' (base + sNumH) = mem (base + sNumH) ∧
      mem' (base + sActLCnt) = mem (base + sActLCnt) ∧
      mem' (base + sActRCnt) = mem (base + sActRCnt) ∧
      mem' (base + sOvLLen) = mem (base + sOvLLen) ∧
      mem' (base + sOvRLen) = mem (base + sOvRLen) ∧
      mem' (base + sScLLen) = mem (base + sScLLen) ∧
      mem' (base + sScRLen) = mem (base + sScRLen))
    (hinH : ∀ h : Fin P.maxEdges, mem' (aInH P base + h.val) = mem (aInH P base + h.val))
    (hinH_edge : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 →
      mem' (aAlive P base + h.val) = mem (aAlive P base + h.val) ∧
      mem' (aUEnd P base + h.val) = mem (aUEnd P base + h.val) ∧
      mem' (aVEnd P base + h.val) = mem (aVEnd P base + h.val) ∧
      mem' (aPosHL P base + h.val) = mem (aPosHL P base + h.val) ∧
      mem' (aPosHR P base + h.val) = mem (aPosHR P base + h.val))
    (hL : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a)
    (hR : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a) :
    SubgraphInv P base mem' := by
  have hL_arr : ∀ (off : ℕ), aDegHL P base ≤ off → off + P.nL ≤ aHeadR P base →
      ∀ i < P.nL, mem' (off + i) = mem (off + i) :=
    fun off h1 h2 i hi => hL _ (by omega) (by omega)
  have hR_arr : ∀ (off : ℕ), aDegHR P base ≤ off → off + P.nR ≤ aHK P base →
      ∀ i < P.nR, mem' (off + i) = mem (off + i) :=
    fun off h1 h2 i hi => hR _ (by omega) (by omega)
  have hR_adj : ∀ (off cap : ℕ), aDegHR P base ≤ off → off + cap * P.betaScan ≤ aHK P base →
      ∀ (u : Fin cap) (p : ℕ), p < P.betaScan →
        mem' (off + u.val * P.betaScan + p) = mem (off + u.val * P.betaScan + p) := by
    intro off cap h1 h2 u p hp
    have hmul : (u.val + 1) * P.betaScan ≤ cap * P.betaScan := Nat.mul_le_mul_right _ u.isLt
    have hr : (u.val + 1) * P.betaScan = u.val * P.betaScan + P.betaScan := by ring
    exact hR _ (by omega) (by omega)
  have hdL : ∀ u : Fin P.nL, mem' (aDegHL P base + u.val) = mem (aDegHL P base + u.val) :=
    fun u => hL_arr _ (by edcs_addr) (by edcs_addr) u.val u.isLt
  have hdR : ∀ v : Fin P.nR, mem' (aDegHR P base + v.val) = mem (aDegHR P base + v.val) :=
    fun v => hR_arr _ (by edcs_addr) (by edcs_addr) v.val v.isLt
  have hsL : ∀ u : Fin P.nL, mem' (aScanDegL P base + u.val) = mem (aScanDegL P base + u.val) :=
    fun u => hL_arr _ (by edcs_addr) (by edcs_addr) u.val u.isLt
  have hsR : ∀ v : Fin P.nR, mem' (aScanDegR P base + v.val) = mem (aScanDegR P base + v.val) :=
    fun v => hR_arr _ (by edcs_addr) (by edcs_addr) v.val v.isLt
  have hadjL := hR_adj (aAdjHL P base) P.nL (by edcs_addr) (by edcs_addr)
  have hadjR := hR_adj (aAdjHR P base) P.nR (by edcs_addr) (by edcs_addr)
  have hactL := actFields_of_eq
    (act := fun i => mem (aActL P base + i)) (act' := fun i => mem' (aActL P base + i))
    (pos := fun u => mem (aActLPos P base + u)) (pos' := fun u => mem' (aActLPos P base + u))
    (deg := fun u => mem (aDegHL P base + u)) (deg' := fun u => mem' (aDegHL P base + u))
    hs.actLCnt_le hs.actL_valid hs.actLPos_valid hscal.2.1
    (hL_arr (aActL P base) (by edcs_addr) (by edcs_addr))
    (fun u => hL_arr (aActLPos P base) (by edcs_addr) (by edcs_addr) u.val u.isLt) hdL
  have hactR := actFields_of_eq
    (act := fun j => mem (aActR P base + j)) (act' := fun j => mem' (aActR P base + j))
    (pos := fun v => mem (aActRPos P base + v)) (pos' := fun v => mem' (aActRPos P base + v))
    (deg := fun v => mem (aDegHR P base + v)) (deg' := fun v => mem' (aDegHR P base + v))
    hs.actRCnt_le hs.actR_valid hs.actRPos_valid hscal.2.2.1
    (hR_arr (aActR P base) (by edcs_addr) (by edcs_addr))
    (fun v => hR_arr (aActRPos P base) (by edcs_addr) (by edcs_addr) v.val v.isLt) hdR
  have hovL : StackInv P.nL (mem' (base + sOvLLen)) (fun i => mem' (aOvStackL P base + i))
      (fun u => mem' (aInOvL P base + u)) :=
    StackInv.of_eq ⟨hs.ovLLen_le, hs.ovL_mem, hs.ovL_nodup, fun u hu => hs.inOvL_iff ⟨u, hu⟩⟩
      hscal.2.2.2.1 (hL_arr _ (by edcs_addr) (by edcs_addr))
      (hL_arr _ (by edcs_addr) (by edcs_addr))
  have hovR : StackInv P.nR (mem' (base + sOvRLen)) (fun i => mem' (aOvStackR P base + i))
      (fun v => mem' (aInOvR P base + v)) :=
    StackInv.of_eq ⟨hs.ovRLen_le, hs.ovR_mem, hs.ovR_nodup, fun v hv => hs.inOvR_iff ⟨v, hv⟩⟩
      hscal.2.2.2.2.1 (hR_arr _ (by edcs_addr) (by edcs_addr))
      (hR_arr _ (by edcs_addr) (by edcs_addr))
  have hscL : StackInv P.nL (mem' (base + sScLLen)) (fun i => mem' (aScStackL P base + i))
      (fun u => mem' (aInScL P base + u)) :=
    StackInv.of_eq ⟨hs.scLLen_le, hs.scL_mem, hs.scL_nodup, fun u hu => hs.inScL_iff ⟨u, hu⟩⟩
      hscal.2.2.2.2.2.1 (hL_arr _ (by edcs_addr) (by edcs_addr))
      (hL_arr _ (by edcs_addr) (by edcs_addr))
  have hscR : StackInv P.nR (mem' (base + sScRLen)) (fun i => mem' (aScStackR P base + i))
      (fun v => mem' (aInScR P base + v)) :=
    StackInv.of_eq ⟨hs.scRLen_le, hs.scR_mem, hs.scR_nodup, fun v hv => hs.inScR_iff ⟨v, hv⟩⟩
      hscal.2.2.2.2.2.2 (hR_arr _ (by edcs_addr) (by edcs_addr))
      (hR_arr _ (by edcs_addr) (by edcs_addr))
  refine ⟨fun h => (hinH h).symm ▸ hs.inH_bool h,
    fun h hh =>
      (hinH_edge h ((hinH h).symm.trans hh)).1.trans (hs.inH_alive h ((hinH h).symm.trans hh)),
    by rw [hscal.1, hs.numH_eq]; congr 1; ext h; simp [hinH h],
    fun u => (hdL u).symm ▸ hs.degHL_le u, fun v => (hdR v).symm ▸ hs.degHR_le v,
    fun u => by rw [hdL u, hsL u]; exact hs.scanDegL_ge u,
    fun u => (hsL u).symm ▸ hs.scanDegL_le u,
    fun v => by rw [hdR v, hsR v]; exact hs.scanDegR_ge v,
    fun v => (hsR v).symm ▸ hs.scanDegR_le v,
    fun u p hp => by
      rw [hdL u] at hp
      obtain ⟨h, ha, hh, hu, hpos⟩ := hs.adjHL_valid u p hp
      have he := hinH_edge h hh
      exact ⟨h, (hadjL u p (lt_of_lt_of_le hp (hs.degHL_le u))).trans ha,
        (hinH h).trans hh, he.2.1.trans hu, he.2.2.2.1.trans hpos⟩,
    fun h hh => by
      have hh' : mem (aInH P base + h.val) = 1 := (hinH h).symm.trans hh
      have he := hinH_edge h hh'
      have hpos := hs.posHL_valid h hh'
      have hu_lt : mem (aUEnd P base + h.val) < P.nL := (hp.ends_lt h (hs.inH_alive h hh')).1
      dsimp only
      rw [he.2.1, he.2.2.2.1, hdL ⟨_, hu_lt⟩,
        hadjL ⟨_, hu_lt⟩ _ (lt_of_lt_of_le hpos.1 (hs.degHL_le ⟨_, hu_lt⟩))]
      exact hpos,
    fun v p hp_lt => by
      rw [hdR v] at hp_lt
      obtain ⟨h, ha, hh, hv, hpos⟩ := hs.adjHR_valid v p hp_lt
      have he := hinH_edge h hh
      exact ⟨h, (hadjR v p (lt_of_lt_of_le hp_lt (hs.degHR_le v))).trans ha,
        (hinH h).trans hh, he.2.2.1.trans hv, he.2.2.2.2.trans hpos⟩,
    fun h hh => by
      have hh' : mem (aInH P base + h.val) = 1 := (hinH h).symm.trans hh
      have he := hinH_edge h hh'
      have hpos := hs.posHR_valid h hh'
      have hv_lt : mem (aVEnd P base + h.val) < P.nR := (hp.ends_lt h (hs.inH_alive h hh')).2
      dsimp only
      rw [he.2.2.1, he.2.2.2.2, hdR ⟨_, hv_lt⟩,
        hadjR ⟨_, hv_lt⟩ _ (lt_of_lt_of_le hpos.1 (hs.degHR_le ⟨_, hv_lt⟩))]
      exact hpos,
    hactL.1, hactL.2.1, hactL.2.2, hactR.1, hactR.2.1, hactR.2.2,
    hovL.len_le, hovL.mem_valid, hovL.nodup, fun u => hovL.flag_iff u.val u.isLt,
    hovR.len_le, hovR.mem_valid, hovR.nodup, fun v => hovR.flag_iff v.val v.isLt,
    hscL.len_le, hscL.mem_valid, hscL.nodup, fun u => hscL.flag_iff u.val u.isLt,
    hscR.len_le, hscR.mem_valid, hscR.nodup, fun v => hscR.flag_iff v.val v.isLt⟩

private theorem MatchInv.of_eq {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hm : MatchInv P base mem)
    (hmc : mem' (base + sMatchCard) = mem (base + sMatchCard))
    (hinM : ∀ h : Fin P.maxEdges, mem' (aInM P base + h.val) = mem (aInM P base + h.val))
    (hM_edge : ∀ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 →
      mem' (aAlive P base + h.val) = mem (aAlive P base + h.val) ∧
      mem' (aUEnd P base + h.val) = mem (aUEnd P base + h.val) ∧
      mem' (aVEnd P base + h.val) = mem (aVEnd P base + h.val) ∧
      mem' (aPosM P base + h.val) = mem (aPosM P base + h.val))
    (hme : ∀ i < mem (base + sMatchCard),
      mem' (aMatchEdges P base + i) = mem (aMatchEdges P base + i))
    (hmL : ∀ u : Fin P.nL, mem' (aMatchL P base + u.val) = mem (aMatchL P base + u.val))
    (hmR : ∀ v : Fin P.nR, mem' (aMatchR P base + v.val) = mem (aMatchR P base + v.val)) :
    MatchInv P base mem' := by
  have hmem_iff : ∀ (u : Fin P.nL) (v : Fin P.nR),
      (∃ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val) ↔
      (∃ h : Fin P.maxEdges, mem' (aInM P base + h.val) = 1 ∧
        mem' (aUEnd P base + h.val) = u.val ∧ mem' (aVEnd P base + h.val) = v.val) :=
    fun u v =>
      ⟨fun ⟨h, hh, hu, hv⟩ =>
        ⟨h, (hinM h).trans hh, (hM_edge h hh).2.1.trans hu, (hM_edge h hh).2.2.1.trans hv⟩,
       fun ⟨h, hh, hu, hv⟩ =>
        have hh' := (hinM h).symm.trans hh
        ⟨h, hh', (hM_edge h hh').2.1.symm.trans hu, (hM_edge h hh').2.2.1.symm.trans hv⟩⟩
  have huniq : ∀ (f f' : Fin P.maxEdges → ℕ),
      (∀ h, mem (aInM P base + h.val) = 1 → f' h = f h) →
      (∀ h₁ h₂, mem (aInM P base + h₁.val) = 1 → mem (aInM P base + h₂.val) = 1 →
        f h₁ = f h₂ → h₁ = h₂) →
      ∀ h₁ h₂, mem' (aInM P base + h₁.val) = 1 → mem' (aInM P base + h₂.val) = 1 →
        f' h₁ = f' h₂ → h₁ = h₂ := by
    intro f f' hfeq hu h₁ h₂ h1 h2 heq
    have h1' := (hinM h₁).symm.trans h1
    have h2' := (hinM h₂).symm.trans h2
    exact hu h₁ h₂ h1' h2' (((hfeq h₁ h1').symm.trans heq).trans (hfeq h₂ h2'))
  exact
    { inM_bool := fun h => (hinM h).symm ▸ hm.inM_bool h
      inM_alive := fun h hh =>
        (hM_edge h ((hinM h).symm.trans hh)).1.trans (hm.inM_alive h ((hinM h).symm.trans hh))
      matchCard_le := hmc.symm ▸ hm.matchCard_le
      matchEdges_valid := fun i hi => by
        rw [hmc] at hi
        obtain ⟨h, hme', hin', hpm'⟩ := hm.matchEdges_valid i hi
        exact ⟨h, (hme i hi).trans hme', (hinM h).trans hin', (hM_edge h hin').2.2.2.trans hpm'⟩
      posM_valid := fun h hh => by
        have hh' : mem (aInM P base + h.val) = 1 := (hinM h).symm.trans hh
        have hpm := hm.posM_valid h hh'
        rw [hmc, (hM_edge h hh').2.2.2, hme _ hpm.1]
        exact hpm
      matchL_iff := fun u v => (hmL u ▸ hm.matchL_iff u v).trans (hmem_iff u v)
      matchL_le := fun u => (hmL u).symm ▸ hm.matchL_le u
      matchR_iff := fun u v => (hmR v ▸ hm.matchR_iff u v).trans (hmem_iff u v)
      matchR_le := fun v => (hmR v).symm ▸ hm.matchR_le v
      match_uniqueL := huniq _ _ (fun h hh => (hM_edge h hh).2.1) hm.match_uniqueL
      match_uniqueR := huniq _ _ (fun h hh => (hM_edge h hh).2.2.1) hm.match_uniqueR }

private theorem edcs_inactive_flag_eq {P : Params} {base aFlag : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges}
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hflag_bool : ∀ h' : Fin P.maxEdges, mem (aFlag + h'.val) = 0 ∨ mem (aFlag + h'.val) = 1)
    (hflag_alive : ∀ h' : Fin P.maxEdges, mem (aFlag + h'.val) = 1 →
      mem (aAlive P base + h'.val) = 1)
    (hflag_h0 : mem' (aFlag + h.val) = 0)
    (hflag_ne : ∀ h' : Fin P.maxEdges, h' ≠ h → mem' (aFlag + h'.val) = mem (aFlag + h'.val)) :
    ∀ h' : Fin P.maxEdges, mem' (aFlag + h'.val) = mem (aFlag + h'.val) := by
  intro h'
  by_cases hne : h' = h
  · subst hne; rw [hflag_h0]
    rcases hflag_bool h' with h0 | h1
    · exact h0.symm
    · exfalso
      have := hflag_alive h' h1
      omega
  · exact hflag_ne h' hne

private theorem edcs_edge_frame_regions {P : Params} {base ft : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hft : ft < P.maxEdges)
    (hframe : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      a ≠ aFreeStack P base + ft →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      mem' a = mem a) :
    (∀ a, (base ≤ a ∧ a < base + 8) ∨ (base + 21 ≤ a ∧ a < base + 58) → mem' a = mem a) ∧
    (∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s)) ∧
    (∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val) ∧
      mem' (aUEnd P base + h'.val) = mem (aUEnd P base + h'.val) ∧
      mem' (aVEnd P base + h'.val) = mem (aVEnd P base + h'.val) ∧
      mem' (aInH P base + h'.val) = mem (aInH P base + h'.val) ∧
      mem' (aInM P base + h'.val) = mem (aInM P base + h'.val)) ∧
    (∀ a, aPosHL P base ≤ a → a < aInM P base → mem' a = mem a) ∧
    (∀ a, aPosM P base ≤ a → a < aFreeStack P base → mem' a = mem a) ∧
    (∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a) ∧
    (∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a) := by
  have := h.isLt
  have := u.isLt
  have := v.isLt
  have hdisj : ∀ a,
      ((base ≤ a ∧ a < base + 8) ∨ (base + 11 ≤ a ∧ a < base + 58) ∨
        (aPosHL P base ≤ a ∧ a < aInM P base) ∨
        (aPosM P base ≤ a ∧ a < aFreeStack P base) ∨
        (aDegHL P base ≤ a ∧ a < aHeadR P base) ∨
        (aDegHR P base ≤ a ∧ a < aHK P base)) →
      mem' a = mem a := fun a ha => by
    have ha' : (base ≤ a ∧ a < base + 8) ∨ (base + 11 ≤ a ∧ a < base + 58) ∨
        (aPosHL P base ≤ a ∧ a < aInM P base) ∨
        (aPosM P base ≤ a ∧ a < aFreeStack P base) ∨
        (aDegHL P base ≤ a ∧ a < aHeadR P base) ∨
        (aDegHR P base ≤ a ∧ a < aHK P base) := ha
    dsimp only [aPosHL, aInM, aPosM, aFreeStack, aDegHL, aHeadR, aDegHR, aHK,
      aAdjHR, aAdjHL, aRightBase, aLeftBase] at ha'
    exact hframe a
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
  have hne_arr : ∀ (off : ℕ) (h' : Fin P.maxEdges), h' ≠ h →
      (off = aAlive P base ∨ off = aUEnd P base ∨ off = aVEnd P base ∨
        off = aInH P base ∨ off = aInM P base) →
      mem' (off + h'.val) = mem (off + h'.val) := fun off h' hne hoff => by
    have := h'.isLt
    have hneq : h'.val ≠ h.val := fun heq => hne (Fin.ext heq)
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
      exact hframe _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  refine ⟨fun a ha => hdisj a (ha.elim Or.inl fun h1 => Or.inr (Or.inl ⟨by omega, h1.2⟩)),
    fun s hs1 hs2 => hdisj (base + s) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    fun h' hne => ⟨hne_arr _ h' hne (Or.inl rfl), hne_arr _ h' hne (Or.inr (Or.inl rfl)),
      hne_arr _ h' hne (Or.inr (Or.inr (Or.inl rfl))),
      hne_arr _ h' hne (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hne_arr _ h' hne (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩,
    fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))),
    fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))),
    fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))),
    fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))⟩

private theorem edcs_edge_op_sub_match_pot {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges}
    (hp : PoolInv P base mem) (hsub : SubgraphInv P base mem) (hm : MatchInv P base mem)
    (hinH_h0 : mem (aInH P base + h.val) = 0) (hinM_h0 : mem (aInM P base + h.val) = 0)
    (hscal : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s))
    (hinH_eq : ∀ h' : Fin P.maxEdges, mem' (aInH P base + h'.val) = mem (aInH P base + h'.val))
    (hinM_eq : ∀ h' : Fin P.maxEdges, mem' (aInM P base + h'.val) = mem (aInM P base + h'.val))
    (hal_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hu_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aUEnd P base + h'.val) = mem (aUEnd P base + h'.val))
    (hv_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aVEnd P base + h'.val) = mem (aVEnd P base + h'.val))
    (hposH : ∀ a, aPosHL P base ≤ a → a < aInM P base → mem' a = mem a)
    (hposM : ∀ a, aPosM P base ≤ a → a < aFreeStack P base → mem' a = mem a)
    (hL : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a)
    (hR : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a) :
    SubgraphInv P base mem' ∧ MatchInv P base mem' ∧
      memMatching P base mem' = memMatching P base mem ∧
      memPotEpoch P base mem' = memPotEpoch P base mem ∧
      (∀ u' : Fin P.nL, mem' (aDegHL P base + u'.val) = mem (aDegHL P base + u'.val)) ∧
      (∀ v' : Fin P.nR, mem' (aDegHR P base + v'.val) = mem (aDegHR P base + v'.val)) ∧
      (∀ u' : Fin P.nL, mem' (aScanDegL P base + u'.val) = mem (aScanDegL P base + u'.val)) ∧
      (∀ v' : Fin P.nR, mem' (aScanDegR P base + v'.val) = mem (aScanDegR P base + v'.val)) := by
  have hsub_y : SubgraphInv P base mem' := hsub.of_eq hp
    ⟨hscal sNumH (by decide) (by decide), hscal sActLCnt (by decide) (by decide),
      hscal sActRCnt (by decide) (by decide), hscal sOvLLen (by decide) (by decide),
      hscal sOvRLen (by decide) (by decide), hscal sScLLen (by decide) (by decide),
      hscal sScRLen (by decide) (by decide)⟩
    hinH_eq
    (fun h' hh' => by
      have hne : h' ≠ h := fun heq => by subst heq; omega
      have := h'.isLt
      exact ⟨hal_ne h' hne, hu_ne h' hne, hv_ne h' hne,
        hposH _ (by edcs_addr) (by edcs_addr), hposH _ (by edcs_addr) (by edcs_addr)⟩)
    hL hR
  have hmatch_y : MatchInv P base mem' := hm.of_eq (hscal sMatchCard (by decide) (by decide))
    hinM_eq
    (fun h' hh' => by
      have hne : h' ≠ h := fun heq => by subst heq; omega
      have := h'.isLt
      exact ⟨hal_ne h' hne, hu_ne h' hne, hv_ne h' hne, hposM _ (by edcs_addr) (by edcs_addr)⟩)
    (fun i hi => have := lt_of_lt_of_le hi hm.matchCard_le; hposM _ (by edcs_addr) (by edcs_addr))
    (fun u' => have := u'.isLt; hL _ (by edcs_addr) (by edcs_addr))
    (fun v' => have := v'.isLt; hR _ (by edcs_addr) (by edcs_addr))
  have hmt_eq : memMatching P base mem' = memMatching P base mem := by
    ext ⟨u', v'⟩
    have := u'.isLt
    simp [memMatching, hL (aMatchL P base + u'.val) (by edcs_addr) (by edcs_addr)]
  have hpotE : memPotEpoch P base mem' = memPotEpoch P base mem := by
    unfold memPotEpoch
    rw [hscal sEpochTau (by decide) (by decide), hscal sEpochRem (by decide) (by decide)]
  exact ⟨hsub_y, hmatch_y, hmt_eq, hpotE,
    fun u' => have := u'.isLt; hL _ (by edcs_addr) (by edcs_addr),
    fun v' => have := v'.isLt; hR _ (by edcs_addr) (by edcs_addr),
    fun u' => have := u'.isLt; hL _ (by edcs_addr) (by edcs_addr),
    fun v' => have := v'.isLt; hR _ (by edcs_addr) (by edcs_addr)⟩

private theorem exec_storeEdgeArr_step {P : Params} {w base ptrSlot aBase val : ℕ}
    {h : Fin P.maxEdges} {src : Fin 48} {x : Data 48}
    (hptr_lo : 21 ≤ ptrSlot) (hptr_hi : ptrSlot < 35)
    (hv_ptr : ptrSlotVal P base ptrSlot = aBase)
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hh : x.regs rH = h.val)
    (hv : x.regs src = val) (hhdr : HdrInv P base x.mem)
    (hw : Fits w (P.wordBound base)) :
    ∃ y, ExecWithin w (storeArr ptrSlot rH src) x y 5 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      HdrInv P base y.mem ∧
      y.mem (aBase + h.val) = val ∧
      (∀ a, a ≠ aBase + h.val → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hptr_eq : x.mem (base + ptrSlot) = aBase := hhdr.ptr_eq hptr_lo (by omega) hv_ptr
  have haddr_eq : aBase = base + 64 + (ptrSlot - 21) * P.maxEdges :=
    hv_ptr.symm.trans (ptrSlotVal_edge P base hptr_lo hptr_hi).symm
  have hmul : (ptrSlot - 21 + 1) * P.maxEdges ≤ 14 * P.maxEdges :=
    Nat.mul_le_mul_right _ (by omega)
  have hr : (ptrSlot - 21 + 1) * P.maxEdges = (ptrSlot - 21) * P.maxEdges + P.maxEdges := by ring
  have hh_lt : h.val < P.maxEdges := h.isLt
  obtain ⟨y, e, by_, rry, my, fmy⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := ptrSlot) (idxVal := h.val) (val := val) (idx := rH) (src := src)
    (by decide) hsrc hb hh hv (hfit_sp.of_le (by edcs_addr))
    (by rw [hptr_eq, haddr_eq]; exact hfit_sp.of_le (by edcs_addr))
  rw [hptr_eq] at my fmy
  have hhdr' : HdrInv P base y.mem := hhdr.of_eq fun a ha =>
    fmy a (by rw [haddr_eq]; rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  exact ⟨y, e, by_, rry, hhdr', my, fmy⟩

private theorem edcs_dl_addrs_ok {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase : ℕ} {mem : ℕ → ℕ}
    (hhdr : HdrInv P base mem) (hw : Fits w (P.wordBound base))
    (h1 : 21 ≤ headPtr ∧ headPtr ≤ 57 ∧ ptrSlotVal P base headPtr = hBase)
    (h2 : 21 ≤ prevPtr ∧ prevPtr ≤ 57 ∧ ptrSlotVal P base prevPtr = pBase)
    (h3 : 21 ≤ nextPtr ∧ nextPtr ≤ 57 ∧ ptrSlotVal P base nextPtr = nBase)
    (hbound : base + 64 ≤ pBase ∧ pBase + P.maxEdges ≤ nBase ∧ nBase + P.maxEdges ≤ hBase ∧
      hBase + cap ≤ base + P.space) :
    mem (base + headPtr) = hBase ∧ mem (base + prevPtr) = pBase ∧ mem (base + nextPtr) = nBase ∧
    (∀ a b, a < cap → b < P.maxEdges → hBase + a ≠ pBase + b) ∧
    (∀ a b, a < cap → b < P.maxEdges → hBase + a ≠ nBase + b) ∧
    (∀ a b, a < P.maxEdges → b < P.maxEdges → pBase + a ≠ nBase + b) ∧
    (∀ s ∈ ({headPtr, prevPtr, nextPtr} : Finset ℕ),
      (∀ a < cap, base + s ≠ hBase + a) ∧
      (∀ b < P.maxEdges, base + s ≠ pBase + b ∧ base + s ≠ nBase + b)) ∧
    (Fits w (base + headPtr) ∧ Fits w (base + prevPtr) ∧ Fits w (base + nextPtr)) ∧
    (Fits w (hBase + cap) ∧ Fits w (pBase + P.maxEdges) ∧ Fits w (nBase + P.maxEdges) ∧
      Fits w (P.maxEdges + 1)) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  refine ⟨hhdr.ptr_eq h1.1 h1.2.1 h1.2.2, hhdr.ptr_eq h2.1 h2.2.1 h2.2.2,
    hhdr.ptr_eq h3.1 h3.2.1 h3.2.2, fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
    fun _ _ _ _ => by omega, ?_,
    ⟨hfit_sp.of_le (by edcs_addr), hfit_sp.of_le (by edcs_addr), hfit_sp.of_le (by edcs_addr)⟩,
    ⟨hfit_sp.of_le (by omega), hfit_sp.of_le (by omega), hfit_sp.of_le (by omega),
     hfit_sp.of_le (by edcs_addr)⟩⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;>
    exact ⟨fun _ _ => by omega, fun _ _ => ⟨by omega, by omega⟩⟩

private theorem exec_dlInsert_edcs {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase v : ℕ}
    {vReg : Fin 48} {h : Fin P.maxEdges} {xs : List ℕ} {x : Data 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rBase ∧ vReg ≠ rH ∧
      vReg ≠ rZero ∧ vReg ≠ rOne)
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h.val) (hv_lt : v < cap)
    (hhdr : HdrInv P base x.mem) (hw : Fits w (P.wordBound base))
    (hp1 : 21 ≤ headPtr ∧ headPtr ≤ 57 ∧ ptrSlotVal P base headPtr = hBase)
    (hp2 : 21 ≤ prevPtr ∧ prevPtr ≤ 57 ∧ ptrSlotVal P base prevPtr = pBase)
    (hp3 : 21 ≤ nextPtr ∧ nextPtr ≤ 57 ∧ ptrSlotVal P base nextPtr = nBase)
    (hbound : base + 64 ≤ pBase ∧ pBase + P.maxEdges ≤ nBase ∧ nBase + P.maxEdges ≤ hBase ∧
      hBase + cap ≤ base + P.space)
    (hxs_lt : ∀ k ∈ xs, k < P.maxEdges) (hnot : h.val ∉ xs)
    (hdl : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k))
      (fun k => x.mem (nBase + k)) xs) :
    ∃ y, ExecWithin w (dlInsertCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (h.val :: xs) ∧
      HdrInv P base y.mem ∧
      (∀ a, a ≠ hBase + v → a ≠ pBase + h.val → a ≠ nBase + h.val →
        (∀ y₀ ys, xs = y₀ :: ys → a ≠ pBase + y₀) → y.mem a = x.mem a) ∧
      (∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) → y.mem a = x.mem a) := by
  obtain ⟨hbh, hbp, hbn, hhp, hhn, hpn, hptrs, hfs, hfa⟩ :=
    edcs_dl_addrs_ok hhdr hw hp1 hp2 hp3 hbound
  obtain ⟨y, e, by_, rry, hdl', fm⟩ := exec_dlInsertCode hv_ne hb h0 h1 hv_reg hh_reg hv_lt h.isLt
    hbh hbp hbn hhp hhn hpn hptrs hxs_lt hnot hdl hfs hfa
  have hfm_out : ∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) →
      y.mem a = x.mem a := fun a ha1 ha2 =>
    fm a ha1 (by have := h.isLt; omega) (by have := h.isLt; omega)
      (fun y₀ ys heq => by have := hxs_lt y₀ (by rw [heq]; simp); omega)
  exact ⟨y, e, by_, rry, hdl', hhdr.of_eq fun a ha =>
    hfm_out a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), fm, hfm_out⟩

private theorem exec_dlUnlink_edcs {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase v : ℕ}
    {vReg : Fin 48} {h : Fin P.maxEdges} {pre suf : List ℕ} {x : Data 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧ vReg ≠ rH ∧
      vReg ≠ rZero ∧ vReg ≠ rOne)
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h.val) (hv_lt : v < cap)
    (hhdr : HdrInv P base x.mem) (hw : Fits w (P.wordBound base))
    (hp1 : 21 ≤ headPtr ∧ headPtr ≤ 57 ∧ ptrSlotVal P base headPtr = hBase)
    (hp2 : 21 ≤ prevPtr ∧ prevPtr ≤ 57 ∧ ptrSlotVal P base prevPtr = pBase)
    (hp3 : 21 ≤ nextPtr ∧ nextPtr ≤ 57 ∧ ptrSlotVal P base nextPtr = nBase)
    (hbound : base + 64 ≤ pBase ∧ pBase + P.maxEdges ≤ nBase ∧ nBase + P.maxEdges ≤ hBase ∧
      hBase + cap ≤ base + P.space)
    (hxs_lt : ∀ k ∈ pre ++ h.val :: suf, k < P.maxEdges)
    (hdl : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k)) (fun k => x.mem (nBase + k))
      (pre ++ h.val :: suf)) :
    ∃ y, ExecWithin w (dlUnlinkCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (pre ++ suf) ∧
      HdrInv P base y.mem ∧
      (∀ a, a ≠ hBase + v → (∀ k ∈ pre, a ≠ nBase + k) → (∀ k ∈ suf, a ≠ pBase + k) →
        y.mem a = x.mem a) ∧
      (∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) → y.mem a = x.mem a) := by
  obtain ⟨hbh, hbp, hbn, hhp, hhn, hpn, hptrs, hfs, ⟨hfa1, hfa2, hfa3, _⟩⟩ :=
    edcs_dl_addrs_ok hhdr hw hp1 hp2 hp3 hbound
  obtain ⟨y, e, by_, rry, hdl', fm⟩ := exec_dlUnlinkCode hv_ne hb h0 h1 hv_reg hh_reg hv_lt h.isLt
    hbh hbp hbn hhp hhn hpn hptrs hxs_lt hdl hfs ⟨hfa1, hfa2, hfa3⟩
  have hfm_out : ∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) →
      y.mem a = x.mem a := fun a ha1 ha2 =>
    fm a ha1 (fun k hk => by have := hxs_lt k (List.mem_append_left _ hk); omega)
      (fun k hk => by have := hxs_lt k (List.mem_append_right _ (List.mem_cons_of_mem _ hk)); omega)
  exact ⟨y, e, by_, rry, hdl', hhdr.of_eq fun a ha =>
    hfm_out a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), fm, hfm_out⟩

private theorem pool_list_free_handle {P : Params} {base aEnd aHead aPrev aNext w₀ : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges}
    (hlist : ∃ xs, DLChain (mem (aHead + w₀)) (fun k => mem (aPrev + k))
        (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀)
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hhead : mem' (aHead + w₀) = mem (aHead + w₀))
    (hprev : ∀ k < P.maxEdges, mem' (aPrev + k) = mem (aPrev + k))
    (hnext : ∀ k < P.maxEdges, mem' (aNext + k) = mem (aNext + k)) :
    ∃ xs, DLChain (mem' (aHead + w₀)) (fun k => mem' (aPrev + k))
        (fun k => mem' (aNext + k)) xs ∧
      (∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀) ∧
      (∀ k ∈ xs, k < P.maxEdges) ∧ h.val ∉ xs := by
  obtain ⟨xs, hdl, hmem⟩ := hlist
  have hlt : ∀ k ∈ xs, k < P.maxEdges := fun k hk => by
    obtain ⟨h', rfl, _⟩ := (hmem k).mp hk; exact h'.isLt
  have hnot : h.val ∉ xs := fun hm => by
    obtain ⟨h', heq, hal', _⟩ := (hmem h.val).mp hm
    have : h' = h := Fin.ext heq; subst this; omega
  exact ⟨xs, hdl.of_mem_eq hhead (fun k hk => hprev k (hlt k hk)) (fun k hk => hnext k (hlt k hk)),
    hmem, hlt, hnot⟩

private theorem pool_list_cons_preserve {P : Params} {base cap aEnd aHead aPrev aNext : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges} {w₀ : Fin cap} {xs₀ : List ℕ}
    (hlist : ∀ w : Fin cap, ∃ xs,
      DLChain (mem (aHead + w.val)) (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w.val)
    (hmem₀ : ∀ k, k ∈ xs₀ ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
      mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀.val)
    (hdl_y : DLChain (mem' (aHead + w₀.val))
      (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) (h.val :: xs₀))
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hy_al : mem' (aAlive P base + h.val) = 1)
    (hy_end : mem' (aEnd + h.val) = w₀.val)
    (hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hy_end_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aEnd + h'.val) = mem (aEnd + h'.val))
    (hhead_ne : ∀ w' : Fin cap, w' ≠ w₀ → mem' (aHead + w'.val) = mem (aHead + w'.val))
    (hprev_ne : ∀ k < P.maxEdges, k ≠ h.val → k ∉ xs₀ →
      mem' (aPrev + k) = mem (aPrev + k))
    (hnext_ne : ∀ k < P.maxEdges, k ≠ h.val →
      mem' (aNext + k) = mem (aNext + k)) :
    ∀ w' : Fin cap, ∃ xs,
      DLChain (mem' (aHead + w'.val)) (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem' (aAlive P base + h'.val) = 1 ∧ mem' (aEnd + h'.val) = w'.val := by
  intro w'
  rcases eq_or_ne w' w₀ with rfl | hne
  · refine ⟨h.val :: xs₀, hdl_y, fun k => ?_⟩
    rw [List.mem_cons, hmem₀ k]
    constructor
    · rintro (rfl | ⟨h', rfl, hal', hw'⟩)
      · exact ⟨h, rfl, hy_al, hy_end⟩
      · have hne_h : h' ≠ h := fun heq => by subst heq; omega
        exact ⟨h', rfl, (hy_al_ne h' hne_h).trans hal', (hy_end_ne h' hne_h).trans hw'⟩
    · rintro ⟨h', rfl, hal', hw'⟩
      rcases eq_or_ne h' h with rfl | hne_h
      · exact Or.inl rfl
      · rw [hy_al_ne h' hne_h] at hal'; rw [hy_end_ne h' hne_h] at hw'
        exact Or.inr ⟨h', rfl, hal', hw'⟩
  · obtain ⟨xs, hdl, hmem⟩ := hlist w'
    have hxs_disj : ∀ k ∈ xs, k < P.maxEdges ∧ k ≠ h.val ∧ k ∉ xs₀ := fun k hk => by
      obtain ⟨h', rfl, hal', hw'⟩ := (hmem k).mp hk
      refine ⟨h'.isLt, fun heq => by have : h' = h := Fin.ext heq; subst this; omega, fun hm => ?_⟩
      obtain ⟨h'', heq, _, hw''⟩ := (hmem₀ h'.val).mp hm
      have : h'' = h' := Fin.ext heq; subst this
      exact hne (Fin.ext (hw'.symm.trans hw''))
    refine ⟨xs, hdl.of_mem_eq (hhead_ne w' hne)
      (fun k hk => let ⟨h1, h2, h3⟩ := hxs_disj k hk; hprev_ne k h1 h2 h3)
      (fun k hk => let ⟨h1, h2, _⟩ := hxs_disj k hk; hnext_ne k h1 h2), fun k => ?_⟩
    rw [hmem k]
    constructor
    · rintro ⟨h', rfl, hal', hw'⟩
      have hne_h : h' ≠ h := fun heq => by subst heq; omega
      exact ⟨h', rfl, (hy_al_ne h' hne_h).trans hal', (hy_end_ne h' hne_h).trans hw'⟩
    · rintro ⟨h', rfl, hal', hw'⟩
      rcases eq_or_ne h' h with rfl | hne_h
      · rw [hy_end] at hw'; exact absurd (Fin.ext hw'.symm) hne
      · rw [hy_al_ne h' hne_h] at hal'; rw [hy_end_ne h' hne_h] at hw'
        exact ⟨h', rfl, hal', hw'⟩

private theorem pool_list_erase_preserve {P : Params} {base cap aEnd aHead aPrev aNext : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges} {w₀ : Fin cap} {xs₀ pre suf : List ℕ}
    (hlist : ∀ w : Fin cap, ∃ xs,
      DLChain (mem (aHead + w.val)) (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w.val)
    (hdl₀ : DLChain (mem (aHead + w₀.val))
      (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs₀)
    (hmem₀ : ∀ k, k ∈ xs₀ ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
      mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀.val)
    (hxs₀_eq : xs₀ = pre ++ h.val :: suf)
    (hdl_y : DLChain (mem' (aHead + w₀.val))
      (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) (pre ++ suf))
    (hend_h : mem (aEnd + h.val) = w₀.val)
    (hy_al0 : mem' (aAlive P base + h.val) = 0)
    (hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hy_end_eq : ∀ h' : Fin P.maxEdges, mem' (aEnd + h'.val) = mem (aEnd + h'.val))
    (hhead_ne : ∀ w' : Fin cap, w' ≠ w₀ → mem' (aHead + w'.val) = mem (aHead + w'.val))
    (hprev_ne : ∀ k < P.maxEdges, k ∉ suf → mem' (aPrev + k) = mem (aPrev + k))
    (hnext_ne : ∀ k < P.maxEdges, k ∉ pre → mem' (aNext + k) = mem (aNext + k)) :
    ∀ w' : Fin cap, ∃ xs,
      DLChain (mem' (aHead + w'.val)) (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem' (aAlive P base + h'.val) = 1 ∧ mem' (aEnd + h'.val) = w'.val := by
  intro w'
  rcases eq_or_ne w' w₀ with rfl | hne
  · refine ⟨pre ++ suf, hdl_y, fun k => ?_⟩
    have hmem' : k ∈ pre ++ suf ↔ k ∈ xs₀ ∧ k ≠ h.val := by
      rw [hxs₀_eq, List.mem_append, List.mem_append, List.mem_cons]
      have hnd := hxs₀_eq ▸ hdl₀.nodup
      have hnot_pre : h.val ∉ pre := fun hm =>
        (List.nodup_append.mp hnd).2.2 _ hm _ List.mem_cons_self rfl
      have hnot_suf : h.val ∉ suf := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      constructor
      · rintro (hp' | hs')
        · exact ⟨Or.inl hp', fun heq => hnot_pre (heq ▸ hp')⟩
        · exact ⟨Or.inr (Or.inr hs'), fun heq => hnot_suf (heq ▸ hs')⟩
      · rintro ⟨hp' | rfl | hs', hne'⟩
        · exact Or.inl hp'
        · exact absurd rfl hne'
        · exact Or.inr hs'
    rw [hmem', hmem₀ k]
    constructor
    · rintro ⟨⟨h', rfl, ha', hw'⟩, hne'⟩
      have hne_h : h' ≠ h := fun heq => hne' (congrArg Fin.val heq)
      exact ⟨h', rfl, (hy_al_ne h' hne_h).trans ha', (hy_end_eq h').trans hw'⟩
    · rintro ⟨h', rfl, ha', hw'⟩
      have hne_h : h' ≠ h := fun heq => by subst heq; rw [hy_al0] at ha'; omega
      rw [hy_al_ne h' hne_h] at ha'; rw [hy_end_eq h'] at hw'
      exact ⟨⟨h', rfl, ha', hw'⟩, fun heq => hne_h (Fin.ext heq)⟩
  · obtain ⟨xs, hdl, hmem⟩ := hlist w'
    have hxs_disj : ∀ k ∈ xs, k < P.maxEdges ∧ k ∉ pre ∧ k ∉ suf := fun k hk => by
      obtain ⟨h', rfl, _, hw'⟩ := (hmem k).mp hk
      have hnot_xs₀ : h'.val ∉ xs₀ := fun hm => by
        obtain ⟨h'', heq, _, hw''⟩ := (hmem₀ h'.val).mp hm
        have : h'' = h' := Fin.ext heq; subst this
        exact hne (Fin.ext (hw'.symm.trans hw''))
      rw [hxs₀_eq, List.mem_append, List.mem_cons] at hnot_xs₀
      exact ⟨h'.isLt, fun hm => hnot_xs₀ (Or.inl hm), fun hm => hnot_xs₀ (Or.inr (Or.inr hm))⟩
    refine ⟨xs, hdl.of_mem_eq (hhead_ne w' hne)
      (fun k hk => let ⟨h1, _, h3⟩ := hxs_disj k hk; hprev_ne k h1 h3)
      (fun k hk => let ⟨h1, h2, _⟩ := hxs_disj k hk; hnext_ne k h1 h2), fun k => ?_⟩
    rw [hmem k]
    constructor
    · rintro ⟨h', rfl, ha', hw'⟩
      have hne_h : h' ≠ h := fun heq => by subst heq; exact hne (Fin.ext (hw'.symm.trans hend_h))
      exact ⟨h', rfl, (hy_al_ne h' hne_h).trans ha', (hy_end_eq h').trans hw'⟩
    · rintro ⟨h', rfl, ha', hw'⟩
      have hne_h : h' ≠ h := fun heq => by subst heq; rw [hy_al0] at ha'; omega
      rw [hy_al_ne h' hne_h] at ha'; rw [hy_end_eq h'] at hw'
      exact ⟨h', rfl, ha', hw'⟩

private theorem allocAndLinkG_post_invs {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hp : PoolInv P base mem) (hsub : SubgraphInv P base mem) (hm : MatchInv P base mem)
    (hp' : PoolInv P base mem')
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hy_u : mem' (aUEnd P base + h.val) = u.val)
    (hy_v : mem' (aVEnd P base + h.val) = v.val)
    (hy_al : mem' (aAlive P base + h.val) = 1)
    (hy_inH : mem' (aInH P base + h.val) = 0)
    (hy_inM : mem' (aInM P base + h.val) = 0)
    (mngy : mem' (base + sNumG) = mem (base + sNumG) + 1)
    (hframe_all : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      mem' a = mem a) :
    SubgraphInv P base mem' ∧ MatchInv P base mem' ∧
      memHandleEdge P base mem h = none ∧
      memHandleEdge P base mem' = Function.update (memHandleEdge P base mem) h (some (u, v)) ∧
      memGraph P base mem' = Function.update (memGraph P base mem) (u, v) true ∧
      memMatching P base mem' = memMatching P base mem ∧
      memPotMaint P base mem' = memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan) ∧
      memPotEpoch P base mem' = memPotEpoch P base mem := by
  obtain ⟨_, hf_s, hne_edge, hposH, hposM, hL, hR⟩ := edcs_edge_frame_regions
    (P := P) (base := base) (ft := 0) (h := h) (u := u) (v := v) (Nat.zero_lt_of_lt h.isLt)
    (fun a h1 h2 h3 h4 h5 h6 h7 h8 _ h10 h11 h12 =>
      hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12)
  have hy_inH_eq := edcs_inactive_flag_eq (P := P) (base := base) (aFlag := aInH P base)
    hal_h0 hsub.inH_bool hsub.inH_alive hy_inH (fun h' hne => (hne_edge h' hne).2.2.2.1)
  have hy_inM_eq := edcs_inactive_flag_eq (P := P) (base := base) (aFlag := aInM P base)
    hal_h0 hm.inM_bool hm.inM_alive hy_inM (fun h' hne => (hne_edge h' hne).2.2.2.2)
  have hinH_h0 : mem (aInH P base + h.val) = 0 := (hy_inH_eq h).symm.trans hy_inH
  have hinM_h0 : mem (aInM P base + h.val) = 0 := (hy_inM_eq h).symm.trans hy_inM
  obtain ⟨hsub_y, hmatch_y, hmt_eq, hpotE, hdL, hdR, hscL, hscR⟩ := edcs_edge_op_sub_match_pot
    hp hsub hm hinH_h0 hinM_h0 hf_s hy_inH_eq hy_inM_eq
    (fun h' hne => (hne_edge h' hne).1) (fun h' hne => (hne_edge h' hne).2.1)
    (fun h' hne => (hne_edge h' hne).2.2.1) hposH hposM hL hR
  have hhe_none : memHandleEdge P base mem h = none := by simp [memHandleEdge, hal_h0]
  have hhe_upd : memHandleEdge P base mem' =
      Function.update (memHandleEdge P base mem) h (some (u, v)) := by
    funext h'
    by_cases hne : h' = h
    · subst hne; simp only [Function.update_self]
      exact (memHandleEdge_eq_some_iff hp' h' u v).mpr ⟨hy_al, hy_u, hy_v⟩
    · simp only [Function.update_of_ne hne, memHandleEdge, (hne_edge h' hne).1,
        (hne_edge h' hne).2.1, (hne_edge h' hne).2.2.1]
  have hgr_upd : memGraph P base mem' = Function.update (memGraph P base mem) (u, v) true := by
    funext ⟨u', v'⟩
    rcases eq_or_ne (u', v') (u, v) with heq | hne
    · cases heq; simp only [Function.update_self, memGraph, hhe_upd, decide_eq_true_eq]
      exact ⟨h, by simp⟩
    · simp only [Function.update_of_ne hne, memGraph, hhe_upd]
      congr 1; apply propext; constructor
      · rintro ⟨h', hh'⟩
        by_cases hne' : h' = h
        · subst hne'; simp only [Function.update_self, Option.some.injEq] at hh'
          exact absurd hh'.symm hne
        · rw [Function.update_of_ne hne'] at hh'; exact ⟨h', hh'⟩
      · rintro ⟨h', hh'⟩
        by_cases hne' : h' = h
        · subst hne'; rw [hhe_none] at hh'; cases hh'
        · exact ⟨h', by rw [Function.update_of_ne hne']; exact hh'⟩
  have hnh_le_ng : mem (base + sNumH) ≤ mem (base + sNumG) := by
    rw [hsub.numH_eq, hp.numG_eq]
    exact Finset.card_le_card fun h' hh' =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.inH_alive h' (Finset.mem_filter.mp hh').2⟩
  have hpotM : memPotMaint P base mem' =
      memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan) := by
    unfold memPotMaint
    rw [mngy, hf_s sNumH (by decide) (by decide), hf_s sOvLLen (by decide) (by decide),
      hf_s sOvRLen (by decide) (by decide), hf_s sScLLen (by decide) (by decide),
      hf_s sScRLen (by decide) (by decide)]
    simp only [hdL, hdR, hscL, hscR]
    have hsub_add : mem (base + sNumG) + 1 - mem (base + sNumH) =
        (mem (base + sNumG) - mem (base + sNumH)) + 1 := by omega
    rw [hsub_add]; ring
  exact ⟨hsub_y, hmatch_y, hhe_none, hhe_upd, hgr_upd, hmt_eq, hpotM, hpotE⟩

private theorem exec_linkG_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x1 : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {xsL xsR : List ℕ}
    (b1 : x1.regs rBase = base) (h0_1 : x1.regs rZero = 0) (h1_1 : x1.regs rOne = 1)
    (rh1 : x1.regs rH = h.val) (hu1 : x1.regs rU = u.val) (hv1 : x1.regs rV = v.val)
    (hhdr1 : HdrInv P base x1.mem)
    (hxsL_lt : ∀ k ∈ xsL, k < P.maxEdges) (hnotL : h.val ∉ xsL)
    (hdlL1 : DLChain (x1.mem (aHeadL P base + u.val))
      (fun k => x1.mem (aPrevL P base + k)) (fun k => x1.mem (aNextL P base + k)) xsL)
    (hxsR_lt : ∀ k ∈ xsR, k < P.maxEdges) (hnotR : h.val ∉ xsR)
    (hdlR1 : DLChain (x1.mem (aHeadR P base + v.val))
      (fun k => x1.mem (aPrevR P base + k)) (fun k => x1.mem (aNextR P base + k)) xsR)
    (hng_lt : x1.mem (base + sNumG) < P.maxEdges) :
    ∃ y : Data 48, ExecWithin w linkGCode x1 y 105 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x1.regs i) ∧
      y.mem (aUEnd P base + h.val) = u.val ∧
      y.mem (aVEnd P base + h.val) = v.val ∧
      y.mem (aAlive P base + h.val) = 1 ∧
      y.mem (aInH P base + h.val) = 0 ∧
      y.mem (aInM P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x1.mem (base + sNumG) + 1 ∧
      DLChain (y.mem (aHeadL P base + u.val))
        (fun k => y.mem (aPrevL P base + k)) (fun k => y.mem (aNextL P base + k)) (h.val :: xsL) ∧
      DLChain (y.mem (aHeadR P base + v.val))
        (fun k => y.mem (aPrevR P base + k)) (fun k => y.mem (aNextR P base + k)) (h.val :: xsR) ∧
      (∀ a, a ≠ base + sNumG → a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
        a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
        a ≠ aHeadL P base + u.val → a ≠ aPrevL P base + h.val → a ≠ aNextL P base + h.val →
        (∀ y₀ ys, xsL = y₀ :: ys → a ≠ aPrevL P base + y₀) →
        a ≠ aHeadR P base + v.val → a ≠ aPrevR P base + h.val → a ≠ aNextR P base + h.val →
        (∀ y₀ ys, xsR = y₀ :: ys → a ≠ aPrevR P base + y₀) →
        y.mem a = x1.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  obtain ⟨x2, e2, b2, rr2, hhdr2, mu2, fm2⟩ := exec_storeEdgeArr_step (ptrSlot := pUEnd)
    (aBase := aUEnd P base) (by decide) (by decide) rfl (by decide) b1 rh1 hu1 hhdr1 hw
  obtain ⟨x3, e3, b3, rr3, hhdr3, mv3, fm3⟩ := exec_storeEdgeArr_step (ptrSlot := pVEnd)
    (aBase := aVEnd P base) (by decide) (by decide) rfl (by decide) b2
    ((rr2 rH (by decide)).trans rh1) ((rr2 rV (by decide)).trans hv1) hhdr2 hw
  obtain ⟨x4, e4, b4, rr4, hhdr4, mal4, fm4⟩ := exec_storeEdgeArr_step (ptrSlot := pAlive)
    (aBase := aAlive P base) (by decide) (by decide) rfl (by decide) b3
    ((rr3 rH (by decide)).trans ((rr2 rH (by decide)).trans rh1))
    ((rr3 rOne (by decide)).trans ((rr2 rOne (by decide)).trans h1_1)) hhdr3 hw
  obtain ⟨x5, e5, b5, rr5, hhdr5, mih5, fm5⟩ := exec_storeEdgeArr_step (ptrSlot := pInH)
    (aBase := aInH P base) (by decide) (by decide) rfl (by decide) b4
    ((rr4 rH (by decide)).trans ((rr3 rH (by decide)).trans ((rr2 rH (by decide)).trans rh1)))
    ((rr4 rZero (by decide)).trans ((rr3 rZero (by decide)).trans
      ((rr2 rZero (by decide)).trans h0_1))) hhdr4 hw
  obtain ⟨x6, e6, b6, rr6, hhdr6, mim6, fm6⟩ := exec_storeEdgeArr_step (ptrSlot := pInM)
    (aBase := aInM P base) (by decide) (by decide) rfl (by decide) b5
    ((rr5 rH (by decide)).trans ((rr4 rH (by decide)).trans
      ((rr3 rH (by decide)).trans ((rr2 rH (by decide)).trans rh1))))
    ((rr5 rZero (by decide)).trans ((rr4 rZero (by decide)).trans
      ((rr3 rZero (by decide)).trans ((rr2 rZero (by decide)).trans h0_1)))) hhdr5 hw
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → x6.regs i = x1.regs i := fun i hi =>
    (rr6 i hi).trans ((rr5 i hi).trans ((rr4 i hi).trans ((rr3 i hi).trans (rr2 i hi))))
  have hfm6 : ∀ a, a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      x6.mem a = x1.mem a := fun a h1 h2 h3 h4 h5 =>
    (fm6 a h5).trans ((fm5 a h4).trans ((fm4 a h3).trans ((fm3 a h2).trans (fm2 a h1))))
  have hdlL6 := hdlL1.of_mem_eq
    (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have := hxsL_lt k hk
      exact hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have := hxsL_lt k hk
      exact hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
  obtain ⟨x7, e7, b7, rr7, hdlL7, hhdr7, fm7, hfm7_out⟩ := exec_dlInsert_edcs (P := P)
    (headPtr := pHeadL) (prevPtr := pPrevL) (nextPtr := pNextL) (cap := P.nL)
    (hBase := aHeadL P base) (pBase := aPrevL P base) (nBase := aNextL P base) (vReg := rU)
    (by decide) b6 ((hrr6 rZero (by decide)).trans h0_1) ((hrr6 rOne (by decide)).trans h1_1)
    ((hrr6 rU (by decide)).trans hu1) ((hrr6 rH (by decide)).trans rh1) u.isLt hhdr6 hw
    ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩
    ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩ hxsL_lt hnotL hdlL6
  have hdlR7 := hdlR1.of_mem_eq
    ((hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
      (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have := hxsR_lt k hk
      exact (hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have := hxsR_lt k hk
      exact (hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
  obtain ⟨x8, e8, b8, rr8, hdlR8, _, fm8, hfm8_out⟩ := exec_dlInsert_edcs (P := P)
    (headPtr := pHeadR) (prevPtr := pPrevR) (nextPtr := pNextR) (cap := P.nR)
    (hBase := aHeadR P base) (pBase := aPrevR P base) (nBase := aNextR P base) (vReg := rV)
    (by decide) b7
    ((rr7 rZero (by decide) (by decide) (by decide)).trans ((hrr6 rZero (by decide)).trans h0_1))
    ((rr7 rOne (by decide) (by decide) (by decide)).trans ((hrr6 rOne (by decide)).trans h1_1))
    ((rr7 rV (by decide) (by decide) (by decide)).trans ((hrr6 rV (by decide)).trans hv1))
    ((rr7 rH (by decide) (by decide) (by decide)).trans ((hrr6 rH (by decide)).trans rh1))
    v.isLt hhdr7 hw
    ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩
    ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩ hxsR_lt hnotR hdlR7
  have hng_x8 : x8.mem (base + sNumG) = x1.mem (base + sNumG) :=
    (hfm8_out _ (by edcs_addr) (by edcs_addr)).trans
      ((hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
  have h1_8 : x8.regs rOne = 1 :=
    (rr8 rOne (by decide) (by decide) (by decide)).trans
      ((rr7 rOne (by decide) (by decide) (by decide)).trans ((hrr6 rOne (by decide)).trans h1_1))
  obtain ⟨y, e9, _, _, rry, mngy, fmy⟩ := exec_load_modify_storeHdr_step (w := w) (base := base)
    (slot := sNumG) (v := x1.mem (base + sNumG)) (v' := x1.mem (base + sNumG) + 1)
    (c := ram[ rVal ← rVal + rOne ]) (dst := rVal) (by decide) (by decide) b8 hng_x8
    (hfit_sp.of_le (by edcs_addr)) fun _ hv rr =>
      exec_addOne_step hv ((rr rOne (by decide) (by decide)).trans h1_8)
        (hfit_sp.of_le (by dsimp only [sNumG] at hng_lt; edcs_addr))
  have he_exec : ExecWithin w linkGCode x1 y 105 :=
    (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9))))))).mono (by omega)
  clear e2 e3 e4 e5 e6 e7 e8 e9
  have htail : ∀ a, a ≠ base + sNumG → a ≠ aHeadR P base + v.val →
      ¬(aPrevR P base ≤ a ∧ a < aNextR P base + P.maxEdges) →
      a ≠ aHeadL P base + u.val → ¬(aPrevL P base ≤ a ∧ a < aNextL P base + P.maxEdges) →
      y.mem a = x6.mem a := fun a h1 h2 h3 h4 h5 =>
    (fmy a h1).trans ((hfm8_out a h2 h3).trans (hfm7_out a h4 h5))
  have hdlL_y := hdlL7.of_mem_eq
    ((fmy _ (by edcs_addr)).trans (hfm8_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_cons.mp hk with rfl | hm
        · exact hh_lt
        · exact hxsL_lt _ hm
      exact (fmy _ (by edcs_addr)).trans (hfm8_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_cons.mp hk with rfl | hm
        · exact hh_lt
        · exact hxsL_lt _ hm
      exact (fmy _ (by edcs_addr)).trans (hfm8_out _ (by edcs_addr) (by edcs_addr)))
  have hdlR_y := hdlR8.of_mem_eq (fmy _ (by edcs_addr))
    (fun _ _ => fmy _ (by edcs_addr)) (fun _ _ => fmy _ (by edcs_addr))
  refine ⟨y, he_exec, fun i hi1 hi2 hi3 =>
      (rry i hi1 hi2).trans ((rr8 i hi1 hi2 hi3).trans ((rr7 i hi1 hi2 hi3).trans (hrr6 i hi1))),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans ((fm5 _ (by edcs_addr)).trans
        ((fm4 _ (by edcs_addr)).trans ((fm3 _ (by edcs_addr)).trans mu2)))),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans ((fm5 _ (by edcs_addr)).trans
        ((fm4 _ (by edcs_addr)).trans mv3))),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans ((fm5 _ (by edcs_addr)).trans mal4)),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans mih5),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      mim6,
    mngy, hdlL_y, hdlR_y,
    fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      (fmy a h1).trans ((fm8 a h11 h12 h13 h14).trans ((fm7 a h7 h8 h9 h10).trans
        (hfm6 a h2 h3 h4 h5 h6)))⟩

/-- Execution certificate for `allocAndLinkGCode`: allocates a free handle `h` and links non-present
edge `(u, v)` into `G` in `≤ 125` `Basis.standard` steps while preserving `HdrInv`, `PoolInv`,
`SubgraphInv`, and `MatchInv`. -/
theorem exec_allocAndLinkGCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {u : Fin P.nL} {v : Fin P.nR}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hsub : SubgraphInv P base x.mem) (hm : MatchInv P base x.mem)
    (hnotG : memGraph P base x.mem (u, v) = false)
    (hfree : ∃ h₀ : Fin P.maxEdges, x.mem (aAlive P base + h₀.val) = 0) :
    ∃ (y : Data 48) (h : Fin P.maxEdges), ExecWithin w allocAndLinkGCode x y 125 ∧
      y.regs rBase = base ∧ y.regs rH = h.val ∧ y.regs rU = u.val ∧ y.regs rV = v.val ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      memHandleEdge P base x.mem h = none ∧
      HdrInv P base y.mem ∧ PoolInv P base y.mem ∧ SubgraphInv P base y.mem ∧
      MatchInv P base y.mem ∧
      memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h (some (u, v)) ∧
      memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) true ∧
      memMatching P base y.mem = memMatching P base x.mem ∧
      y.mem (aInH P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) + 1 ∧
      memPotMaint P base y.mem = memPotMaint P base x.mem + P.kFlip * (P.beta + P.betaScan) ∧
      memPotEpoch P base y.mem = memPotEpoch P base x.mem ∧
      (∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
        a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
        a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
        ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
        a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
        y.mem a = x.mem a) := by
  obtain ⟨x1, h, e1, b1, rh1, rr1, hal_h0, hbm_mono, hbump_le, hft_le, hh_lt_bump, hfs_lt, hfs_nd,
    hfree_iff, hfs_ne_h, fm1⟩ := exec_allocHandleCode hw hb h0 h1 hhdr hp hfree
  have hu1 : x1.regs rU = u.val := (rr1 rU (by decide) (by decide) (by decide)).trans hu
  have hv1 : x1.regs rV = v.val := (rr1 rV (by decide) (by decide) (by decide)).trans hv
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide) (by decide)).trans h0
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide) (by decide)).trans h1
  have hhdr1 : HdrInv P base x1.mem := hhdr.of_eq fun a ha =>
    fm1 a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> edcs_addr)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  obtain ⟨xsL, hdlL1, hmemL, hxsL_lt, hnotL⟩ := pool_list_free_handle (hp.listL u) hal_h0
    (fm1 _ (by edcs_addr) (by edcs_addr)) (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
  obtain ⟨xsR, hdlR1, hmemR, hxsR_lt, hnotR⟩ := pool_list_free_handle (hp.listR v) hal_h0
    (fm1 _ (by edcs_addr) (by edcs_addr)) (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => fm1 _ (by edcs_addr) (by edcs_addr))
  have hng1 : x1.mem (base + sNumG) = x.mem (base + sNumG) := fm1 _ (by edcs_addr) (by edcs_addr)
  have hng_lt : x1.mem (base + sNumG) < P.maxEdges := by
    rw [hng1, hp.numG_eq]
    have hnot : h ∉ Finset.univ.filter (fun h' : Fin P.maxEdges =>
      x.mem (aAlive P base + h'.val) = 1) := by simp [hal_h0]
    have hss : Finset.univ.filter (fun h' : Fin P.maxEdges => x.mem (aAlive P base + h'.val) = 1) ⊂
        Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.filter_subset _ _, fun heq => hnot (by rw [heq]; exact Finset.mem_univ h)⟩
    simpa using Finset.card_lt_card hss
  obtain ⟨y, e2, hreg_keep, hy_u, hy_v, hy_al, hy_inH, hy_inM, mngy, hdlL_y, hdlR_y, fmy⟩ :=
    exec_linkG_raw hw b1 h0_1 h1_1 rh1 hu1 hv1 hhdr1 hxsL_lt hnotL hdlL1 hxsR_lt hnotR hdlR1 hng_lt
  rw [hng1] at mngy
  have he_exec : ExecWithin w allocAndLinkGCode x y 125 := (e1.seq e2).mono (by omega)
  clear e1 e2
  have hup_a : ∀ a, a ≠ base + sNumG → a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) → a ≠ aHeadL P base + u.val →
      a ≠ aHeadR P base + v.val → y.mem a = x1.mem a :=
    fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      fmy a h1 h2 h3 h4 h5 h6 h8
        (by dsimp only [aPrevL, aPosHL] at h7; edcs_addr)
        (by dsimp only [aPrevL, aPosHL] at h7; edcs_addr)
        (fun y₀ ys heq =>
          by have := hxsL_lt y₀ (by rw [heq]; simp); dsimp only [aPrevL, aPosHL] at h7; edcs_addr)
        h9 (by dsimp only [aPrevL, aPosHL] at h7; edcs_addr)
        (by dsimp only [aPrevL, aPosHL] at h7; edcs_addr)
        (fun y₀ ys heq =>
          by have := hxsR_lt y₀ (by rw [heq]; simp); dsimp only [aPrevL, aPosHL] at h7; edcs_addr)
  have hframe_all : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      y.mem a = x.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (hup_a a h3 h4 h5 h6 h7 h8 h9 h10 h11).trans (fm1 a h1 h2)
  obtain ⟨hhdr_eq, _, hne_edge, _, _, _, _⟩ := edcs_edge_frame_regions
    (P := P) (base := base) (ft := 0) (h := h) (u := u) (v := v) (Nat.zero_lt_of_lt h.isLt)
    (fun a h1 h2 h3 h4 h5 h6 h7 h8 _ h10 h11 h12 =>
      hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12)
  have hhdr_y : HdrInv P base y.mem := hhdr.of_eq hhdr_eq
  have hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      y.mem (aAlive P base + h'.val) = x.mem (aAlive P base + h'.val) :=
    fun h' hne => (hne_edge h' hne).1
  have hy_u_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      y.mem (aUEnd P base + h'.val) = x.mem (aUEnd P base + h'.val) :=
    fun h' hne => (hne_edge h' hne).2.1
  have hy_v_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      y.mem (aVEnd P base + h'.val) = x.mem (aVEnd P base + h'.val) :=
    fun h' hne => (hne_edge h' hne).2.2.1
  have hbm_y : y.mem (base + sBump) = x1.mem (base + sBump) :=
    hup_a _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hft_y : y.mem (base + sFreeTop) = x1.mem (base + sFreeTop) :=
    hup_a _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hfs_y : ∀ i < P.maxEdges, y.mem (aFreeStack P base + i) = x1.mem (aFreeStack P base + i) :=
    fun i hi => hup_a _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hpool_y : PoolInv P base y.mem := by
    refine ⟨by rw [hbm_y]; exact hbump_le, by rw [hft_y, hbm_y]; exact hft_le,
      fun i hi => by rw [hft_y] at hi; rw [hbm_y, hfs_y i (by omega)]; exact hfs_lt i hi,
      fun i j hi hj heq => by
        rw [hft_y] at hi hj; rw [hfs_y i (by omega), hfs_y j (by omega)] at heq
        exact hfs_nd i j hi hj heq,
      fun h' => by
        rcases eq_or_ne h' h with rfl | hne
        · exact Or.inr hy_al
        · rw [hy_al_ne h' hne]; exact hp.alive_bool h',
      fun h' ha' => by
        rw [hbm_y]
        rcases eq_or_ne h' h with rfl | hne
        · exact hh_lt_bump
        · rw [hy_al_ne h' hne] at ha'
          exact lt_of_lt_of_le (hp.alive_lt_bump h' ha') hbm_mono,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h' hlt'
      rw [hbm_y] at hlt'
      rcases eq_or_ne h' h with rfl | hne
      · rw [hy_al]; constructor
        · intro hc; omega
        · rintro ⟨i, hi, heq⟩
          rw [hft_y] at hi; rw [hfs_y i (by omega)] at heq
          exact absurd heq (hfs_ne_h i hi)
      · rw [hy_al_ne h' hne, hfree_iff h' hlt' hne, hft_y]
        exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs_y i (by omega)).trans heq⟩,
          fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs_y i (by omega)).symm.trans heq⟩⟩
    · intro h' ha'
      by_cases hne : h' = h
      · subst hne; rw [hy_u, hy_v]; exact ⟨u.isLt, v.isLt⟩
      · rw [hy_al_ne h' hne] at ha'; rw [hy_u_ne h' hne, hy_v_ne h' hne]; exact hp.ends_lt h' ha'
    · intro h₁ h₂ ha₁ ha₂ hu12 hv12
      by_cases hn1 : h₁ = h <;> by_cases hn2 : h₂ = h
      · exact hn1.trans hn2.symm
      · exfalso
        subst hn1
        rw [hy_al_ne h₂ hn2] at ha₂; rw [hy_u, hy_u_ne h₂ hn2] at hu12
        rw [hy_v, hy_v_ne h₂ hn2] at hv12
        have hG : memGraph P base x.mem (u, v) = true :=
          (memGraph_eq_true_iff hp u v).mpr ⟨h₂, ha₂, hu12.symm, hv12.symm⟩
        rw [hG] at hnotG; cases hnotG
      · exfalso
        subst hn2
        rw [hy_al_ne h₁ hn1] at ha₁; rw [hy_u_ne h₁ hn1, hy_u] at hu12
        rw [hy_v_ne h₁ hn1, hy_v] at hv12
        have hG : memGraph P base x.mem (u, v) = true :=
          (memGraph_eq_true_iff hp u v).mpr ⟨h₁, ha₁, hu12, hv12⟩
        rw [hG] at hnotG; cases hnotG
      · rw [hy_al_ne h₁ hn1] at ha₁; rw [hy_al_ne h₂ hn2] at ha₂
        rw [hy_u_ne h₁ hn1, hy_u_ne h₂ hn2] at hu12; rw [hy_v_ne h₁ hn1, hy_v_ne h₂ hn2] at hv12
        exact hp.simple h₁ h₂ ha₁ ha₂ hu12 hv12
    · rw [mngy, hp.numG_eq]
      have hset : (Finset.univ.filter fun h' : Fin P.maxEdges =>
        y.mem (aAlive P base + h'.val) = 1) =
          insert h (Finset.univ.filter fun h' : Fin P.maxEdges =>
            x.mem (aAlive P base + h'.val) = 1) := by
        ext h'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rcases eq_or_ne h' h with rfl | hne
        · simp [hy_al]
        · simp [hne, hy_al_ne h' hne]
      rw [hset, Finset.card_insert_of_notMem (by simp [hal_h0])]
    · exact pool_list_cons_preserve hp.listL hmemL hdlL_y hal_h0 hy_al hy_u hy_al_ne hy_u_ne
        (fun u' hne => have := u'.isLt; hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by intro heq; exact hne (Fin.ext (by omega))) (by edcs_addr))
        (fun k hk hk_h hk_xs => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by omega) (by edcs_addr)
          (fun y₀ ys heq => by have : k ≠ y₀ := fun hEq => hk_xs (by rw [heq, hEq]; simp); omega)
          (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (fun y₀ ys heq => by have := hxsR_lt y₀ (by rw [heq]; simp); edcs_addr)).trans
          (fm1 _ (by edcs_addr) (by edcs_addr)))
        (fun k hk hk_h => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by omega)
          (fun y₀ ys heq => by have := hxsL_lt y₀ (by rw [heq]; simp); edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (fun y₀ ys heq => by have := hxsR_lt y₀ (by rw [heq]; simp); edcs_addr)).trans
          (fm1 _ (by edcs_addr) (by edcs_addr)))
    · exact pool_list_cons_preserve hp.listR hmemR hdlR_y hal_h0 hy_al hy_v hy_al_ne hy_v_ne
        (fun v' hne => have := v'.isLt; hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by intro heq; exact hne (Fin.ext (by omega))))
        (fun k hk hk_h hk_xs => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (fun y₀ ys heq => by have := hxsL_lt y₀ (by rw [heq]; simp); edcs_addr)
          (by edcs_addr) (by omega) (by edcs_addr)
          (fun y₀ ys heq => by
            have : k ≠ y₀ := fun hEq => hk_xs (by rw [heq, hEq]; simp)
            omega)).trans
          (fm1 _ (by edcs_addr) (by edcs_addr)))
        (fun k hk hk_h => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (fun y₀ ys heq => by have := hxsL_lt y₀ (by rw [heq]; simp); edcs_addr)
          (by edcs_addr) (by edcs_addr) (by omega)
          (fun y₀ ys heq => by have := hxsR_lt y₀ (by rw [heq]; simp); edcs_addr)).trans
          (fm1 _ (by edcs_addr) (by edcs_addr)))
  obtain ⟨hsub_y, hmatch_y, hhe_none, hhe_upd, hgr_upd, hmt_eq, hpotM, hpotE⟩ :=
    allocAndLinkG_post_invs hp hsub hm hpool_y hal_h0 hy_u hy_v hy_al hy_inH hy_inM mngy hframe_all
  refine ⟨y, h, he_exec,
    (hreg_keep rBase (by decide) (by decide) (by decide)).trans b1,
    (hreg_keep rH (by decide) (by decide) (by decide)).trans rh1,
    (hreg_keep rU (by decide) (by decide) (by decide)).trans hu1,
    (hreg_keep rV (by decide) (by decide) (by decide)).trans hv1,
    (hreg_keep rZero (by decide) (by decide) (by decide)).trans h0_1,
    (hreg_keep rOne (by decide) (by decide) (by decide)).trans h1_1,
    hhe_none, hhdr_y, hpool_y, hsub_y, hmatch_y, hhe_upd, hgr_upd, hmt_eq, hy_inH, mngy,
    hpotM, hpotE, hframe_all⟩

private theorem exec_unlinkAndFreeG_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {preL sufL preR sufR : List ℕ}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (rh : x.regs rH = h.val) (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem)
    (hxsL_lt : ∀ k ∈ preL ++ h.val :: sufL, k < P.maxEdges)
    (hdlL : DLChain (x.mem (aHeadL P base + u.val))
      (fun k => x.mem (aPrevL P base + k)) (fun k => x.mem (aNextL P base + k))
      (preL ++ h.val :: sufL))
    (hxsR_lt : ∀ k ∈ preR ++ h.val :: sufR, k < P.maxEdges)
    (hdlR : DLChain (x.mem (aHeadR P base + v.val))
      (fun k => x.mem (aPrevR P base + k)) (fun k => x.mem (aNextR P base + k))
      (preR ++ h.val :: sufR))
    (hng_pos : 1 ≤ x.mem (base + sNumG)) (hng_le : x.mem (base + sNumG) ≤ P.maxEdges)
    (hft_lt : x.mem (base + sFreeTop) < P.maxEdges) :
    ∃ y : Data 48, ExecWithin w unlinkAndFreeGCode x y 105 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      y.mem (aAlive P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) - 1 ∧
      y.mem (aFreeStack P base + x.mem (base + sFreeTop)) = h.val ∧
      y.mem (base + sFreeTop) = x.mem (base + sFreeTop) + 1 ∧
      DLChain (y.mem (aHeadL P base + u.val))
        (fun k => y.mem (aPrevL P base + k)) (fun k => y.mem (aNextL P base + k)) (preL ++ sufL) ∧
      DLChain (y.mem (aHeadR P base + v.val))
        (fun k => y.mem (aPrevR P base + k)) (fun k => y.mem (aNextR P base + k)) (preR ++ sufR) ∧
      (∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
        a ≠ aFreeStack P base + x.mem (base + sFreeTop) →
        a ≠ aHeadL P base + u.val → (∀ k ∈ preL, a ≠ aNextL P base + k) →
        (∀ k ∈ sufL, a ≠ aPrevL P base + k) →
        a ≠ aHeadR P base + v.val → (∀ k ∈ preR, a ≠ aNextR P base + k) →
        (∀ k ∈ sufR, a ≠ aPrevR P base + k) → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have hft_lt' : x.mem (base + 9) < P.maxEdges := hft_lt
  obtain ⟨x1, e1, b1, rr1, hdlL1, hhdr1, fm1, hfm1_out⟩ := exec_dlUnlink_edcs (P := P)
    (headPtr := pHeadL) (prevPtr := pPrevL) (nextPtr := pNextL) (cap := P.nL)
    (hBase := aHeadL P base) (pBase := aPrevL P base) (nBase := aNextL P base) (vReg := rU)
    (by decide) hb h0 h1 hu rh u.isLt hhdr hw
    ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩
    ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩ hxsL_lt hdlL
  have hdlR1 := hdlR.of_mem_eq (hfm1_out _ (by edcs_addr) (by edcs_addr))
    (fun k hk => by have := hxsR_lt k hk; exact hfm1_out _ (by edcs_addr) (by edcs_addr))
    (fun k hk => by have := hxsR_lt k hk; exact hfm1_out _ (by edcs_addr) (by edcs_addr))
  obtain ⟨x2, e2, b2, rr2, hdlR2, hhdr2, fm2, hfm2_out⟩ := exec_dlUnlink_edcs (P := P)
    (headPtr := pHeadR) (prevPtr := pPrevR) (nextPtr := pNextR) (cap := P.nR)
    (hBase := aHeadR P base) (pBase := aPrevR P base) (nBase := aNextR P base) (vReg := rV)
    (by decide) b1
    ((rr1 rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((rr1 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((rr1 rV (by decide) (by decide) (by decide) (by decide)).trans hv)
    ((rr1 rH (by decide) (by decide) (by decide) (by decide)).trans rh) v.isLt hhdr1 hw
    ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩
    ⟨by edcs_addr, by edcs_addr, by edcs_addr, by edcs_addr⟩ hxsR_lt hdlR1
  have hrr2 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → x2.regs i = x.regs i :=
    fun i h1' h2' h3' h4' => (rr2 i h1' h2' h3' h4').trans (rr1 i h1' h2' h3' h4')
  obtain ⟨x3, e3, b3, rr3, _, mal3, fm3⟩ := exec_storeEdgeArr_step (ptrSlot := pAlive)
    (aBase := aAlive P base) (by decide) (by decide) rfl (by decide) b2
    ((hrr2 rH (by decide) (by decide) (by decide) (by decide)).trans rh)
    ((hrr2 rZero (by decide) (by decide) (by decide) (by decide)).trans h0) hhdr2 hw
  have hng3 : x3.mem (base + sNumG) = x.mem (base + sNumG) :=
    (fm3 _ (by edcs_addr)).trans ((hfm2_out _ (by edcs_addr) (by edcs_addr)).trans
      (hfm1_out _ (by edcs_addr) (by edcs_addr)))
  have h1_3 : x3.regs rOne = 1 :=
    (rr3 rOne (by decide)).trans
      ((hrr2 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
  obtain ⟨x6, e4, b6, _, rr46, mng6, fm6⟩ := exec_load_modify_storeHdr_step (w := w) (base := base)
    (slot := sNumG) (v := x.mem (base + sNumG)) (v' := x.mem (base + sNumG) - 1)
    (c := ram[ rVal ← rVal - rOne ]) (dst := rVal) (by decide) (by decide) b3 hng3
    (hfit_sp.of_le (by edcs_addr)) fun _ hv rr =>
      exec_subOne_step hv ((rr rOne (by decide) (by decide)).trans h1_3)
        (hfit_sp.of_le (by dsimp only [sNumG] at hng_le; edcs_addr))
  have hft6 : x6.mem (base + sFreeTop) = x.mem (base + sFreeTop) :=
    (fm6 _ (by edcs_addr)).trans ((fm3 _ (by edcs_addr)).trans
      ((hfm2_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm1_out _ (by edcs_addr) (by edcs_addr))))
  obtain ⟨x7, e7, m7, b7, rv7, rr7⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sFreeTop) (dst := rVal) (by decide) b6 (hfit_sp.of_le (by edcs_addr))
  rw [hft6] at rv7
  have hfs_ptr7 : x7.mem (base + pFreeStack) = aFreeStack P base := by
    rw [m7, fm6 _ (by edcs_addr), fm3 _ (by edcs_addr)]
    exact hhdr2.ptr_eq (s := pFreeStack) (v := aFreeStack P base) (by decide) (by decide) rfl
  have hh7 : x7.regs rH = h.val :=
    (rr7 rH (by decide) (by decide)).trans ((rr46 rH (by decide) (by decide)).trans
      ((rr3 rH (by decide)).trans
        ((hrr2 rH (by decide) (by decide) (by decide) (by decide)).trans rh)))
  obtain ⟨x8, e8, b8, rr8, mfs8, fm8⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := pFreeStack) (idxVal := x.mem (base + sFreeTop)) (val := h.val)
    (idx := rVal) (src := rH) (by decide) (by decide) b7 rv7 hh7 (hfit_sp.of_le (by edcs_addr))
    (by rw [hfs_ptr7]; exact hfit_sp.of_le (by edcs_addr))
  rw [hfs_ptr7] at mfs8 fm8
  have hrv8 : x8.regs rVal = x.mem (base + sFreeTop) := (rr8 rVal (by decide)).trans rv7
  have h1_8 : x8.regs rOne = 1 :=
    (rr8 rOne (by decide)).trans ((rr7 rOne (by decide) (by decide)).trans
      ((rr46 rOne (by decide) (by decide)).trans h1_3))
  obtain ⟨_, y, e9, e10, _, _, rry, mfty, fmy⟩ := exec_addOne_storeHdr_step (w := w) (base := base)
    (slot := sFreeTop) (v := x.mem (base + sFreeTop)) (dst := rVal) (src := rVal)
    (by decide) (by decide) b8 hrv8 h1_8 (hfit_sp.of_le (by edcs_addr))
    (hfit_sp.of_le (by edcs_addr))
  have he_exec : ExecWithin w unlinkAndFreeGCode x y 105 :=
    ((e1.seq (e2.seq (e3.seq e4))).seq (e7.seq (e8.seq (e9.seq e10)))).mono (by omega)
  clear e1 e2 e3 e4 e7 e8 e9 e10
  have htail : ∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
      a ≠ aFreeStack P base + x.mem (base + sFreeTop) → y.mem a = x2.mem a :=
    fun a h1' h2' h3' h4' =>
      (fmy a h1').trans ((fm8 a h4').trans ((congrFun m7 a).trans ((fm6 a h2').trans (fm3 a h3'))))
  have hdlL_y := hdlL1.of_mem_eq
    ((htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      (hfm2_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsL_lt _ (List.mem_append_left _ hm)
        · exact hxsL_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
        (hfm2_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsL_lt _ (List.mem_append_left _ hm)
        · exact hxsL_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
        (hfm2_out _ (by edcs_addr) (by edcs_addr)))
  have hdlR_y := hdlR2.of_mem_eq
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsR_lt _ (List.mem_append_left _ hm)
        · exact hxsR_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsR_lt _ (List.mem_append_left _ hm)
        · exact hxsR_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
  refine ⟨y, he_exec, fun i hi1 hi2 hi3 hi4 =>
      (rry i hi1 hi2).trans ((rr8 i hi1).trans ((rr7 i hi1 hi2).trans
        ((rr46 i hi1 hi2).trans ((rr3 i hi1).trans (hrr2 i hi1 hi2 hi3 hi4))))),
    (fmy _ (by edcs_addr)).trans ((fm8 _ (by edcs_addr)).trans ((congrFun m7 _).trans
      ((fm6 _ (by edcs_addr)).trans mal3))),
    (fmy _ (by edcs_addr)).trans ((fm8 _ (by edcs_addr)).trans ((congrFun m7 _).trans mng6)),
    (fmy _ (by edcs_addr)).trans mfs8, mfty, hdlL_y, hdlR_y,
    fun a h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' =>
      (htail a h1' h2' h3' h4').trans ((fm2 a h8' h9' h10').trans (fm1 a h5' h6' h7'))⟩

/-- Execution certificate for `unlinkAndFreeGCode`: unlinks alive non-EDCS, non-matched edge `h`
from `G` and recycles `h` onto `freeStack` in `≤ 105` `Basis.standard` steps while preserving
`HdrInv`, `PoolInv`, `SubgraphInv`, and `MatchInv`. -/
theorem exec_unlinkAndFreeGCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (rh : x.regs rH = h.val) (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hsub : SubgraphInv P base x.mem) (hm : MatchInv P base x.mem)
    (hal_h : x.mem (aAlive P base + h.val) = 1)
    (hu_h : x.mem (aUEnd P base + h.val) = u.val)
    (hv_h : x.mem (aVEnd P base + h.val) = v.val)
    (hinH_0 : x.mem (aInH P base + h.val) = 0)
    (hinM_0 : x.mem (aInM P base + h.val) = 0) :
    ∃ y : Data 48, ExecWithin w unlinkAndFreeGCode x y 105 ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      HdrInv P base y.mem ∧ PoolInv P base y.mem ∧ SubgraphInv P base y.mem ∧
      MatchInv P base y.mem ∧
      memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h none ∧
      memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) false ∧
      memMatching P base y.mem = memMatching P base x.mem ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) - 1 ∧
      memPotMaint P base y.mem ≤ memPotMaint P base x.mem ∧
      memPotEpoch P base y.mem = memPotEpoch P base x.mem ∧
      (∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
        a ≠ aFreeStack P base + x.mem (base + sFreeTop) →
        ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
        a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val → y.mem a = x.mem a) := by
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have hh_lt_bump : h.val < x.mem (base + sBump) := hp.alive_lt_bump h hal_h
  have hnot_fs : ∀ i < x.mem (base + sFreeTop), x.mem (aFreeStack P base + i) ≠ h.val :=
    fun i hi heq => by have := (hp.free_iff h hh_lt_bump).mpr ⟨i, hi, heq⟩; omega
  have hft_lt_bump : x.mem (base + sFreeTop) < x.mem (base + sBump) :=
    lt_of_injOn_range_not_mem hp.freeTop_le hh_lt_bump hp.freeStack_lt hp.freeStack_nodup hnot_fs
  have hft_lt : x.mem (base + sFreeTop) < P.maxEdges := lt_of_lt_of_le hft_lt_bump hp.bump_le
  have hft_lt' : x.mem (base + 9) < P.maxEdges := hft_lt
  have hng_pos : 1 ≤ x.mem (base + sNumG) := by
    rw [hp.numG_eq]
    exact Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal_h⟩⟩
  have hng_le : x.mem (base + sNumG) ≤ P.maxEdges := by
    rw [hp.numG_eq]
    simpa using Finset.card_le_univ
      (Finset.univ.filter fun h' : Fin P.maxEdges => x.mem (aAlive P base + h'.val) = 1)
  obtain ⟨xsL, hdlL, hmemL⟩ := hp.listL u
  have hmemL_h : h.val ∈ xsL := (hmemL h.val).mpr ⟨h, rfl, hal_h, hu_h⟩
  obtain ⟨preL, sufL, hxsL_eq⟩ := List.append_of_mem hmemL_h
  have hxsL_lt : ∀ k ∈ preL ++ h.val :: sufL, k < P.maxEdges := fun k hk => by
    obtain ⟨h', rfl, _⟩ := (hmemL k).mp (hxsL_eq ▸ hk); exact h'.isLt
  obtain ⟨xsR, hdlR, hmemR⟩ := hp.listR v
  have hmemR_h : h.val ∈ xsR := (hmemR h.val).mpr ⟨h, rfl, hal_h, hv_h⟩
  obtain ⟨preR, sufR, hxsR_eq⟩ := List.append_of_mem hmemR_h
  have hxsR_lt : ∀ k ∈ preR ++ h.val :: sufR, k < P.maxEdges := fun k hk => by
    obtain ⟨h', rfl, _⟩ := (hmemR k).mp (hxsR_eq ▸ hk); exact h'.isLt
  obtain ⟨y, he_exec, hrry, hy_al0, hy_ng, hy_fs, hy_ft, hdlL_y, hdlR_y, fmy⟩ :=
    exec_unlinkAndFreeG_raw hw hb h0 h1 rh hu hv hhdr hxsL_lt (hxsL_eq ▸ hdlL)
      hxsR_lt (hxsR_eq ▸ hdlR) hng_pos hng_le hft_lt
  have hframe_all : ∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
      a ≠ aFreeStack P base + x.mem (base + sFreeTop) →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val → y.mem a = x.mem a :=
    fun a h1' h2' h3' h4' h5' h6' h7' =>
      fmy a h1' h2' h3' h4' h6'
        (fun k hk => by
          have := hxsL_lt k (List.mem_append_left _ hk)
          dsimp only [aPrevL, aPosHL] at h5'; edcs_addr)
        (fun k hk => by
          have := hxsL_lt k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
          dsimp only [aPrevL, aPosHL] at h5'; edcs_addr)
        h7'
        (fun k hk => by
          have := hxsR_lt k (List.mem_append_left _ hk)
          dsimp only [aPrevL, aPosHL] at h5'; edcs_addr)
        (fun k hk => by
          have := hxsR_lt k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
          dsimp only [aPrevL, aPosHL] at h5'; edcs_addr)
  obtain ⟨hhdr_eq, hf_s, hne_edge, hposH, hposM, hL, hR⟩ := edcs_edge_frame_regions
    (P := P) (base := base) (ft := x.mem (base + sFreeTop)) (h := h) (u := u) (v := v) hft_lt
    (fun a _ h2 h3 _ _ h6 _ _ h9 h10 h11 h12 => hframe_all a h2 h3 h6 h9 h10 h11 h12)
  have hhdr_y : HdrInv P base y.mem := hhdr.of_eq hhdr_eq
  have hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      y.mem (aAlive P base + h'.val) = x.mem (aAlive P base + h'.val) :=
    fun h' hne => (hne_edge h' hne).1
  have hy_arr_eq : ∀ (off : ℕ) (h' : Fin P.maxEdges),
      (off = aUEnd P base ∨ off = aVEnd P base ∨ off = aInH P base ∨ off = aInM P base) →
      y.mem (off + h'.val) = x.mem (off + h'.val) := fun off h' hoff => by
    have := h'.isLt
    rcases hoff with rfl | rfl | rfl | rfl <;>
      exact hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr)
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hy_u_eq : ∀ h' : Fin P.maxEdges,
      y.mem (aUEnd P base + h'.val) = x.mem (aUEnd P base + h'.val) :=
    fun h' => hy_arr_eq _ h' (Or.inl rfl)
  have hy_v_eq : ∀ h' : Fin P.maxEdges,
      y.mem (aVEnd P base + h'.val) = x.mem (aVEnd P base + h'.val) :=
    fun h' => hy_arr_eq _ h' (Or.inr (Or.inl rfl))
  have hbm_y : y.mem (base + sBump) = x.mem (base + sBump) :=
    hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr)
  have hfs_lt_old : ∀ i < x.mem (base + sFreeTop),
      y.mem (aFreeStack P base + i) = x.mem (aFreeStack P base + i) := fun i hi =>
    hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by omega) (by edcs_addr)
      (by edcs_addr) (by edcs_addr)
  have hpool_y : PoolInv P base y.mem := by
    refine ⟨hbm_y.symm ▸ hp.bump_le, by rw [hy_ft, hbm_y]; omega,
      fun i hi => by
        rw [hy_ft] at hi; rw [hbm_y]
        by_cases hlt : i < x.mem (base + sFreeTop)
        · rw [hfs_lt_old i hlt]; exact hp.freeStack_lt i hlt
        · obtain rfl : i = x.mem (base + sFreeTop) := by omega
          rw [hy_fs]; exact hh_lt_bump,
      fun i j hi hj heq => by
        rw [hy_ft] at hi hj
        by_cases hi' : i < x.mem (base + sFreeTop) <;> by_cases hj' : j < x.mem (base + sFreeTop)
        · rw [hfs_lt_old i hi', hfs_lt_old j hj'] at heq; exact hp.freeStack_nodup i j hi' hj' heq
        · obtain rfl : j = x.mem (base + sFreeTop) := by omega
          rw [hfs_lt_old i hi', hy_fs] at heq; exact absurd heq (hnot_fs i hi')
        · obtain rfl : i = x.mem (base + sFreeTop) := by omega
          rw [hy_fs, hfs_lt_old j hj'] at heq; exact absurd heq.symm (hnot_fs j hj')
        · omega,
      fun h' => by
        by_cases hne : h' = h
        · subst hne; exact Or.inl hy_al0
        · rw [hy_al_ne h' hne]; exact hp.alive_bool h',
      fun h' ha' => by
        rw [hbm_y]
        by_cases hne : h' = h
        · subst hne; rw [hy_al0] at ha'; omega
        · rw [hy_al_ne h' hne] at ha'; exact hp.alive_lt_bump h' ha',
      fun h' hlt' => by
        rw [hbm_y] at hlt'
        by_cases hne : h' = h
        · subst hne; rw [hy_al0]
          exact ⟨fun _ => ⟨x.mem (base + sFreeTop), by rw [hy_ft]; omega, hy_fs⟩, fun _ => rfl⟩
        · rw [hy_al_ne h' hne, hp.free_iff h' hlt', hy_ft]
          constructor
          · rintro ⟨i, hi, heq⟩; exact ⟨i, by omega, (hfs_lt_old i hi).trans heq⟩
          · rintro ⟨i, hi, heq⟩
            by_cases hlt : i < x.mem (base + sFreeTop)
            · exact ⟨i, hlt, (hfs_lt_old i hlt).symm.trans heq⟩
            · obtain rfl : i = x.mem (base + sFreeTop) := by omega
              rw [hy_fs] at heq; exact absurd (Fin.ext heq.symm) hne,
      fun h' ha' => by
        by_cases hne : h' = h
        · subst hne; rw [hy_al0] at ha'; omega
        · rw [hy_al_ne h' hne] at ha'; rw [hy_u_eq h', hy_v_eq h']; exact hp.ends_lt h' ha',
      fun h₁ h₂ ha₁ ha₂ hu12 hv12 => by
        by_cases hn1 : h₁ = h
        · subst hn1; rw [hy_al0] at ha₁; omega
        · by_cases hn2 : h₂ = h
          · subst hn2; rw [hy_al0] at ha₂; omega
          · rw [hy_al_ne h₁ hn1] at ha₁; rw [hy_al_ne h₂ hn2] at ha₂
            rw [hy_u_eq h₁, hy_u_eq h₂] at hu12; rw [hy_v_eq h₁, hy_v_eq h₂] at hv12
            exact hp.simple h₁ h₂ ha₁ ha₂ hu12 hv12,
      by
        rw [hy_ng, hp.numG_eq]
        have hset : (Finset.univ.filter fun h' : Fin P.maxEdges =>
          y.mem (aAlive P base + h'.val) = 1) =
            (Finset.univ.filter fun h' : Fin P.maxEdges =>
              x.mem (aAlive P base + h'.val) = 1).erase h := by
          ext h'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hne : h' = h
          · subst hne; simp [hy_al0]
          · simp [hne, hy_al_ne h' hne]
        have hmem_h : h ∈ Finset.univ.filter (fun h' : Fin P.maxEdges =>
          x.mem (aAlive P base + h'.val) = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal_h⟩
        rw [hset, Finset.card_erase_of_mem hmem_h],
      pool_list_erase_preserve hp.listL hdlL hmemL hxsL_eq hdlL_y hu_h hy_al0 hy_al_ne hy_u_eq
        (fun u' hne => have := u'.isLt; hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by intro heq; exact hne (Fin.ext (by omega)))
          (by edcs_addr))
        (fun k hk hns => fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr)
          (fun k' hk' => by have := hxsL_lt k' (List.mem_append_left _ hk'); edcs_addr)
          (fun k' hk' heq => hns ((Nat.add_left_cancel heq) ▸ hk')) (by edcs_addr)
          (fun k' hk' => by have := hxsR_lt k' (List.mem_append_left _ hk'); edcs_addr)
          (fun k' hk' => by
            have := hxsR_lt k' (List.mem_append_right _ (List.mem_cons_of_mem _ hk')); edcs_addr))
        (fun k hk hnp => fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (fun k' hk' heq => hnp ((Nat.add_left_cancel heq) ▸ hk'))
          (fun k' hk' => by
            have := hxsL_lt k' (List.mem_append_right _ (List.mem_cons_of_mem _ hk')); edcs_addr)
          (by edcs_addr)
          (fun k' hk' => by have := hxsR_lt k' (List.mem_append_left _ hk'); edcs_addr)
          (fun k' hk' => by
            have := hxsR_lt k' (List.mem_append_right _ (List.mem_cons_of_mem _ hk')); edcs_addr)),
      pool_list_erase_preserve hp.listR hdlR hmemR hxsR_eq hdlR_y hv_h hy_al0 hy_al_ne hy_v_eq
        (fun v' hne => have := v'.isLt; hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by intro heq; exact hne (Fin.ext (by omega))))
        (fun k hk hns => fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr)
          (fun k' hk' => by have := hxsL_lt k' (List.mem_append_left _ hk'); edcs_addr)
          (fun k' hk' => by
            have := hxsL_lt k' (List.mem_append_right _ (List.mem_cons_of_mem _ hk')); edcs_addr)
          (by edcs_addr)
          (fun k' hk' => by have := hxsR_lt k' (List.mem_append_left _ hk'); edcs_addr)
          (fun k' hk' heq => hns ((Nat.add_left_cancel heq) ▸ hk')))
        (fun k hk hnp => fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr)
          (fun k' hk' => by have := hxsL_lt k' (List.mem_append_left _ hk'); edcs_addr)
          (fun k' hk' => by
            have := hxsL_lt k' (List.mem_append_right _ (List.mem_cons_of_mem _ hk')); edcs_addr)
          (by edcs_addr) (fun k' hk' heq => hnp ((Nat.add_left_cancel heq) ▸ hk'))
          (fun k' hk' => by
            have := hxsR_lt k' (List.mem_append_right _ (List.mem_cons_of_mem _ hk')); edcs_addr))⟩
  obtain ⟨hsub_y, hmatch_y, hmt_eq, hpotE, hdL, hdR, hscL, hscR⟩ := edcs_edge_op_sub_match_pot
    hp hsub hm hinH_0 hinM_0 hf_s
    (fun h' => hy_arr_eq _ h' (Or.inr (Or.inr (Or.inl rfl))))
    (fun h' => hy_arr_eq _ h' (Or.inr (Or.inr (Or.inr rfl))))
    hy_al_ne (fun h' _ => hy_u_eq h') (fun h' _ => hy_v_eq h') hposH hposM hL hR
  have hhe_upd : memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h none :=
    by
    funext h'
    by_cases hne : h' = h
    · subst hne; simp [memHandleEdge, hy_al0]
    · simp only [Function.update_of_ne hne, memHandleEdge, hy_al_ne h' hne, hy_u_eq h', hy_v_eq h']
  have hgr_upd : memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) false := by
    funext ⟨u', v'⟩
    by_cases hne : (u', v') = (u, v)
    · cases hne
      simp only [Function.update_self, memGraph, hhe_upd, decide_eq_false_iff_not, not_exists]
      intro h' hh'
      by_cases hEq : h' = h
      · subst hEq; simp at hh'
      · rw [Function.update_of_ne hEq] at hh'
        obtain ⟨hal', hu', hv'⟩ := (memHandleEdge_eq_some_iff hp h' u v).mp hh'
        exact hEq (hp.simple h' h hal' hal_h (hu'.trans hu_h.symm) (hv'.trans hv_h.symm))
    · simp only [Function.update_of_ne hne, memGraph, hhe_upd]
      congr 1; apply propext; constructor
      · rintro ⟨h', hh'⟩
        by_cases hEq : h' = h
        · subst hEq; simp at hh'
        · rw [Function.update_of_ne hEq] at hh'; exact ⟨h', hh'⟩
      · rintro ⟨h', hh'⟩
        by_cases hEq : h' = h
        · subst hEq
          have := (memHandleEdge_eq_some_iff hp h' u' v').mp hh'
          exact absurd (Prod.ext (Fin.ext (this.2.1.symm.trans hu_h))
            (Fin.ext (this.2.2.symm.trans hv_h))) hne
        · exact ⟨h', by rw [Function.update_of_ne hEq]; exact hh'⟩
  have hpotM : memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
    unfold memPotMaint
    rw [hy_ng, hf_s sNumH (by decide) (by decide), hf_s sOvLLen (by decide) (by decide),
      hf_s sOvRLen (by decide) (by decide), hf_s sScLLen (by decide) (by decide),
      hf_s sScRLen (by decide) (by decide)]
    simp only [hdL, hdR, hscL, hscR]
    have hsub_le : x.mem (base + sNumG) - 1 - x.mem (base + sNumH) ≤
        x.mem (base + sNumG) - x.mem (base + sNumH) := by omega
    have hmul_le : P.kFlip * ((P.beta + P.betaScan) * (x.mem (base + sNumG)
      - 1 - x.mem (base + sNumH)) +
        (∑ u' : Fin P.nL, (x.mem (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (x.mem (aDegHR P base + v'.val)) ^ 2)) ≤
      P.kFlip * ((P.beta + P.betaScan) * (x.mem (base + sNumG) - x.mem (base + sNumH)) +
        (∑ u' : Fin P.nL, (x.mem (aDegHL P base + u'.val)) ^ 2) +
        (∑ v' : Fin P.nR, (x.mem (aDegHR P base + v'.val)) ^ 2)) :=
      Nat.mul_le_mul_left P.kFlip (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left (P.beta + P.betaScan) hsub_le) _) _)
    omega
  exact ⟨y, he_exec, (hrry rBase (by decide) (by decide) (by decide) (by decide)).trans hb,
    (hrry rZero (by decide) (by decide) (by decide) (by decide)).trans h0,
    (hrry rOne (by decide) (by decide) (by decide) (by decide)).trans h1,
    hhdr_y, hpool_y, hsub_y, hmatch_y, hhe_upd, hgr_upd, hmt_eq, hy_ng, hpotM, hpotE, hframe_all⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
