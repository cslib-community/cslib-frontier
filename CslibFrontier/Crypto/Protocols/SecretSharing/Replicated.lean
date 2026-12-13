/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Languages.Probabilistic.Sharing
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# General Replicated / CNF Secret Sharing, Local Multiplication, and Algebraic PRSS/PRZS

This module formalizes CNF / replicated secret sharing over arbitrary monotone access structures
`A : AccessStructure Party` (motivated by [ItoSaitoNishizeki1993]), its `(n, t)` threshold
specialization with zero-communication local multiplication for `2 * t < n`, and the algebraic
definitions and ideal-world zero-sum uniformity of non-interactive Pseudorandom Secret Sharing
(PRSS) and Pseudorandom Zero-Sharing (PRZS) (motivated by [CramerDamgardIshai2005]). Certified
computational PRF reductions for word-level PRSS and PRZS live in
`CslibFrontier.Crypto.Protocols.SecretSharing.Replicated.PRSS`.

## Scope

This is a standalone formalization over arbitrary finite party sets, monotone `AccessStructure`s,
and additive commutative groups `G`, complementing the DNF construction in
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic`. Rather than tracking
specific section or theorem numbers from [ItoSaitoNishizeki1993] or [CramerDamgardIshai2005], it
proves self-contained combinatorial, correctness, privacy, local-multiplication, and ideal
zero-sharing uniformity results.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.maxUnqual`,
  `Cslib.Crypto.Protocols.SecretSharing.maxUnqualNotMem`,
  `Cslib.Crypto.Protocols.SecretSharing.visibleShares`,
  `Cslib.Crypto.Protocols.SecretSharing.hiddenShares`: maximal unqualified coalitions `T` of `A`
  and their party/coalition visibility partitions.
* `Cslib.Crypto.Protocols.SecretSharing.ReplicatedKey`,
  `Cslib.Crypto.Protocols.SecretSharing.ReplicatedShare`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedShareOfAdditive`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedAllShares`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedShare`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedUniformAccessScheme`: the CNF / replicated
  secret-sharing construction over any additive commutative group `G`.
* `Cslib.Crypto.Protocols.SecretSharing.rssMulOwner`,
  `Cslib.Crypto.Protocols.SecretSharing.rssLocalMulShare`: canonical zero-communication local
  multiplication of two `(n, t)` replicated sharings over a semiring `R` when `2 * t < n`.
* `Cslib.Crypto.Protocols.SecretSharing.zeroSumSubgroup`,
  `Cslib.Crypto.Protocols.SecretSharing.przsShare`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThresholdWeights`: algebraic non-interactive PRZS share
  maps, zero-sum subgroup, and `(t + 2, t)` threshold zero-sum weights.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.exists_maxUnqual_superset`,
  `Cslib.Crypto.Protocols.SecretSharing.exists_not_mem_of_authorized`,
  `Cslib.Crypto.Protocols.SecretSharing.maxUnqual_nonempty`,
  `Cslib.Crypto.Protocols.SecretSharing.authorized_iff_forall_maxUnqual`,
  `Cslib.Crypto.Protocols.SecretSharing.mem_maxUnqual_iff_dual_isMinimalAuthorized`:
  combinatorial characterization of maximal unqualified sets and duality with minimal authorized
  sets of `A.dual`.
* `Cslib.Crypto.Protocols.SecretSharing.replicatedReconstruct_share`: exact deterministic
  reconstruction for every authorized coalition.
* `Cslib.Crypto.Protocols.SecretSharing.replicatedUniform_visibleSharesDist_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedUniform_viewDist_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.replicatedUniform_singleParty_viewDist_eq`: exact
  unqualified perfect privacy and uniform visible-share distribution under uniform pads.
* `Cslib.Crypto.Protocols.SecretSharing.replicated_shareAlphabet_card`: exact per-party share
  alphabet cardinality.
* `Cslib.Crypto.Protocols.SecretSharing.maxUnqual_threshold_eq_powersetCard`,
  `Cslib.Crypto.Protocols.SecretSharing.maxUnqual_threshold_card`,
  `Cslib.Crypto.Protocols.SecretSharing.replicated_threshold_partyShare_card`,
  `Cslib.Crypto.Protocols.SecretSharing.hiddenShares_threshold_card`,
  `Cslib.Crypto.Protocols.SecretSharing.hiddenShares_threshold_card_eq_one`: threshold `(n, t)`
  specialization yielding `Nat.choose n t` total shares, `Nat.choose (n - 1) t` shares per party,
  and `Nat.choose (n - B.card) (t - B.card)` hidden sets for `|B| ≤ t`.
* `Cslib.Crypto.Protocols.SecretSharing.rss_local_mul_of_two_mul_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.rss_local_mul_replicatedShare`: exact zero-communication
  `(n, n)` additive sharing of `x * y` when `2 * t < n`.
* `Cslib.Crypto.Protocols.SecretSharing.przs_sum_eq_zero`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThreshold_ideal_eq_uniformZeroSum`: exact PRZS
  zero-sum identity and exact uniformity on `zeroSumSubgroup B G` when `n = t + 2` and `|B| = t`.

## References

* [M. Ito, A. Saito, and T. Nishizeki, *Multiple Assignment Scheme for Sharing
  Secret*][ItoSaitoNishizeki1993] (conference version: IEEE GLOBECOM '87).
* [R. Cramer, I. Damgård, and Y. Ishai, *Share Conversion, Pseudorandom Secret-Sharing and
  Applications to Secure Computation*][CramerDamgardIshai2005].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability Cslib.Probability.PMF

/-! ## Maximal Unqualified Sets -/

section MaximalUnqualified

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- The finite set of maximal unqualified coalitions of a monotone access structure `A`:
sets `T` that are unauthorized while every strict superset `insert i T` (`i ∉ T`) is authorized. -/
@[expose] def maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized] :
    Finset (Finset Party) :=
  Finset.univ.filter fun T => ¬ A.authorized T ∧ ∀ i : Party, i ∉ T → A.authorized (insert i T)

/-- Membership in `maxUnqual A` expressed via single-party insertion. -/
theorem mem_maxUnqual_iff_insert (A : AccessStructure Party) [DecidablePred A.authorized]
    (T : Finset Party) :
    T ∈ maxUnqual A ↔ ¬ A.authorized T ∧ ∀ i : Party, i ∉ T → A.authorized (insert i T) := by
  simp [maxUnqual]

/-- Membership in `maxUnqual A`: `T` is unauthorized and every proper superset of `T` is
authorized. -/
@[simp]
theorem mem_maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized]
    (T : Finset Party) :
    T ∈ maxUnqual A ↔ ¬ A.authorized T ∧ ∀ T' : Finset Party, T ⊂ T' → A.authorized T' := by
  rw [mem_maxUnqual_iff_insert]
  constructor
  · rintro ⟨hT, hins⟩
    refine ⟨hT, fun T' hss => ?_⟩
    obtain ⟨i, hiT', hiT⟩ := Finset.exists_of_ssubset hss
    exact A.mono (Finset.insert_subset hiT' hss.subset) (hins i hiT)
  · rintro ⟨hT, hsup⟩
    exact ⟨hT, fun i hi => hsup (insert i T) (Finset.ssubset_insert hi)⟩

/-- `maxUnqual A` forms an antichain under inclusion. -/
theorem maxUnqual_eq_of_subset (A : AccessStructure Party) [DecidablePred A.authorized]
    {T₁ T₂ : Finset Party} (h₁ : T₁ ∈ maxUnqual A) (h₂ : T₂ ∈ maxUnqual A) (hsub : T₁ ⊆ T₂) :
    T₁ = T₂ := by
  by_contra hne
  exact ((mem_maxUnqual A T₂).mp h₂).1
    (((mem_maxUnqual A T₁).mp h₁).2 T₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))

/-- Every unauthorized coalition `B` is contained in some maximal unqualified coalition
`T ∈ maxUnqual A`. -/
theorem exists_maxUnqual_superset (A : AccessStructure Party) [DecidablePred A.authorized]
    {B : Finset Party} (hB : ¬ A.authorized B) :
    ∃ T ∈ maxUnqual A, B ⊆ T := by
  let S : Finset (Finset Party) := Finset.univ.filter fun T => B ⊆ T ∧ ¬ A.authorized T
  have hS : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, Finset.Subset.rfl, hB⟩⟩
  obtain ⟨T, hTS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨_, hBT, hTunauth⟩ := Finset.mem_filter.mp hTS
  refine ⟨T, (mem_maxUnqual A T).mpr ⟨hTunauth, fun T' hTT' => ?_⟩, hBT⟩
  by_contra hT'unauth
  have hT'S : T' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T', hBT.trans hTT'.subset, hT'unauth⟩
  exact not_lt_of_ge (hmax T' hT'S) (Finset.card_lt_card hTT')

/-- Every authorized coalition `S` contains at least one party outside every maximal unqualified
coalition `T ∈ maxUnqual A`. -/
theorem exists_not_mem_of_authorized (A : AccessStructure Party) [DecidablePred A.authorized]
    {S : Finset Party} (hS : A.authorized S) :
    ∀ T ∈ maxUnqual A, ∃ i ∈ S, i ∉ T := by
  intro T hT
  by_contra! hsub
  exact ((mem_maxUnqual A T).mp hT).1 (A.mono hsub hS)

/-- If the empty coalition is unauthorized, then `maxUnqual A` is nonempty. -/
theorem maxUnqual_nonempty (A : AccessStructure Party) [DecidablePred A.authorized]
    (hempty : ¬ A.authorized ∅) :
    (maxUnqual A).Nonempty := by
  obtain ⟨T, hT, _⟩ := exists_maxUnqual_superset A hempty
  exact ⟨T, hT⟩

/-- CNF characterization of authorization: `S` is authorized if and only if it is not contained
in any maximal unqualified coalition `T ∈ maxUnqual A`. -/
theorem authorized_iff_forall_maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) :
    A.authorized S ↔ ∀ T ∈ maxUnqual A, ∃ i ∈ S, i ∉ T := by
  constructor
  · exact exists_not_mem_of_authorized A
  · intro h
    by_contra hS
    obtain ⟨T, hT, hST⟩ := exists_maxUnqual_superset A hS
    obtain ⟨i, hiS, hiT⟩ := h T hT
    exact hiT (hST hiS)

/-- Duality correspondence: `T` is a maximal unqualified set of `A` if and only if its complement
`Finset.univ \ T` is a minimal authorized set of `A.dual`. -/
theorem mem_maxUnqual_iff_dual_isMinimalAuthorized (A : AccessStructure Party)
    [DecidablePred A.authorized] (T : Finset Party) :
    T ∈ maxUnqual A ↔ A.dual.IsMinimalAuthorized (Finset.univ \ T) := by
  rw [mem_maxUnqual, AccessStructure.IsMinimalAuthorized, AccessStructure.dual_authorized_iff,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hsup U hU hUauth
    rw [AccessStructure.dual_authorized_iff] at hUauth
    have hss : T ⊂ Finset.univ \ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hxT => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, fun hxU => (Finset.mem_sdiff.mp (hU.subset hxU)).2 hxT⟩, fun heq => ?_⟩
      apply hU.ne
      have hcomp : Finset.univ \ T = U := by
        rw [heq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)]
      exact hcomp.symm
    exact hUauth (hsup (Finset.univ \ U) hss)
  · intro hmin T' hT'
    have hss : Finset.univ \ T' ⊂ Finset.univ \ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hT'.subset, fun heq => ?_⟩
      apply hT'.ne
      have h1 := congrArg (fun X => Finset.univ \ X) heq
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1.symm
    have hnot := hmin (Finset.univ \ T') hss
    rw [AccessStructure.dual_authorized_iff,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ T')] at hnot
    exact not_not.mp hnot

/-- Maximal unqualified coalitions not containing party `i`: the index set of additive shares
held by party `i` in CNF / replicated secret sharing. -/
@[expose] def maxUnqualNotMem (A : AccessStructure Party) [DecidablePred A.authorized]
    (i : Party) : Finset (Finset Party) :=
  (maxUnqual A).filter (i ∉ ·)

@[simp]
theorem mem_maxUnqualNotMem (A : AccessStructure Party) [DecidablePred A.authorized]
    (i : Party) (T : Finset Party) :
    T ∈ maxUnqualNotMem A i ↔ T ∈ maxUnqual A ∧ i ∉ T := by
  simp [maxUnqualNotMem]

/-- Maximal unqualified sets visible to coalition `B` (`¬ B ⊆ T`). -/
@[expose] def visibleShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) : Finset (Finset Party) :=
  (maxUnqual A).filter fun T => ¬ B ⊆ T

@[simp]
theorem mem_visibleShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B T : Finset Party) : T ∈ visibleShares A B ↔ T ∈ maxUnqual A ∧ ¬ B ⊆ T := by
  simp [visibleShares]

/-- A maximal unqualified set `T` is visible to `B` iff some party `i ∈ B` satisfies `i ∉ T`. -/
theorem mem_visibleShares_iff_exists (A : AccessStructure Party) [DecidablePred A.authorized]
    (B T : Finset Party) : T ∈ visibleShares A B ↔ T ∈ maxUnqual A ∧ ∃ i ∈ B, i ∉ T := by
  simp [visibleShares, Finset.not_subset]

/-- Maximal unqualified sets hidden from coalition `B` (`B ⊆ T`). -/
@[expose] def hiddenShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) : Finset (Finset Party) :=
  (maxUnqual A).filter (B ⊆ ·)

@[simp]
theorem mem_hiddenShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B T : Finset Party) : T ∈ hiddenShares A B ↔ T ∈ maxUnqual A ∧ B ⊆ T := by
  simp [hiddenShares]

/-- Every unauthorized coalition `B` has at least one hidden maximal unqualified set. -/
theorem hiddenShares_nonempty (A : AccessStructure Party) [DecidablePred A.authorized]
    {B : Finset Party} (hB : ¬ A.authorized B) : (hiddenShares A B).Nonempty :=
  let ⟨T, hT, hBT⟩ := exists_maxUnqual_superset A hB
  ⟨T, (mem_hiddenShares A B T).mpr ⟨hT, hBT⟩⟩

/-- `visibleShares A B` and `hiddenShares A B` are disjoint. -/
theorem disjoint_visibleShares_hiddenShares (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) :
    Disjoint (visibleShares A B) (hiddenShares A B) :=
  Finset.disjoint_left.mpr fun T hv hh =>
    ((mem_visibleShares A B T).mp hv).2 ((mem_hiddenShares A B T).mp hh).2

/-- `visibleShares A B` and `hiddenShares A B` partition `maxUnqual A`. -/
theorem visibleShares_union_hiddenShares (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) :
    visibleShares A B ∪ hiddenShares A B = maxUnqual A := by
  ext T
  simp only [Finset.mem_union, mem_visibleShares, mem_hiddenShares]
  tauto

end MaximalUnqualified

/-! ## CNF / Replicated Secret Sharing -/

section ReplicatedScheme

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Key (randomness) space for CNF / replicated secret sharing over `A` and group `G`:
`(maxUnqual A).card - 1` free additive pads in `G`. -/
abbrev ReplicatedKey (A : AccessStructure Party) [DecidablePred A.authorized] (G : Type*) :
    Type _ :=
  Fin ((maxUnqual A).card - 1) → G

/-- Share type for party `i` in CNF / replicated secret sharing: one group element per maximal
unqualified set `T ∈ maxUnqual A` with `i ∉ T`. -/
abbrev ReplicatedShare (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type*) (i : Party) : Type _ :=
  (T : maxUnqualNotMem A i) → G

/-- Assign replicated party shares from an explicit additive sharing `shares : maxUnqual A → G`:
party `i` receives `shares T` for every `T ∈ maxUnqual A` with `i ∉ T`. -/
@[expose] def replicatedShareOfAdditive (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} (shares : maxUnqual A → G) (i : Party) : ReplicatedShare A G i :=
  fun T => shares ⟨T.val, ((mem_maxUnqualNotMem A i T.val).mp T.property).1⟩

/-- The full vector of additive shares `r_T : G` (`T ∈ maxUnqual A`) generated from randomness
`r : ReplicatedKey A G` and `secret : G`, summing to `secret`. -/
noncomputable def replicatedAllShares (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (r : ReplicatedKey A G) (secret : G) (T : maxUnqual A) : G :=
  Cslib.ProbComp.completeShares (maxUnqual A).card secret r ((maxUnqual A).equivFin T)

/-- The additive shares `replicatedAllShares A r secret` sum to `secret` whenever
`¬ A.authorized ∅`. -/
theorem sum_replicatedAllShares (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (hempty : ¬ A.authorized ∅)
    (r : ReplicatedKey A G) (secret : G) :
    ∑ T : maxUnqual A, replicatedAllShares A r secret T = secret := by
  have hne : (maxUnqual A).Nonempty := maxUnqual_nonempty A hempty
  have : NeZero (maxUnqual A).card := ⟨(Finset.card_pos.mpr hne).ne'⟩
  simp only [replicatedAllShares]
  rw [Equiv.sum_comp (maxUnqual A).equivFin
    (Cslib.ProbComp.completeShares (maxUnqual A).card secret r),
    Cslib.ProbComp.sum_completeShares]

/-- `replicatedAllShares` is additively homomorphic in `(r, secret)`. -/
theorem replicatedAllShares_add (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (r₁ r₂ : ReplicatedKey A G) (secret₁ secret₂ : G)
    (T : maxUnqual A) :
    replicatedAllShares A (r₁ + r₂) (secret₁ + secret₂) T =
      replicatedAllShares A r₁ secret₁ T + replicatedAllShares A r₂ secret₂ T := by
  simp only [replicatedAllShares]
  exact congrFun (Cslib.ProbComp.completeShares_add (maxUnqual A).card secret₁ secret₂ r₁ r₂) _

/-- CNF / replicated sharing map: split `secret` additively across `maxUnqual A` and give party `i`
all shares `r_T` with `i ∉ T`. -/
noncomputable def replicatedShare (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (r : ReplicatedKey A G) (secret : G) (i : Party) : ReplicatedShare A G i :=
  replicatedShareOfAdditive A (replicatedAllShares A r secret) i

/-- Unfolding equation expressing `replicatedShare` as `replicatedShareOfAdditive` applied to
`replicatedAllShares`. -/
theorem replicatedShare_eq_ofAdditive (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (r : ReplicatedKey A G) (secret : G) (i : Party) :
    replicatedShare A r secret i =
      replicatedShareOfAdditive A (replicatedAllShares A r secret) i := by
  rfl

/-- `replicatedShare` is additively homomorphic in `(r, secret)`. -/
theorem replicatedShare_add (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (r₁ r₂ : ReplicatedKey A G) (secret₁ secret₂ : G) (i : Party) :
    replicatedShare A (r₁ + r₂) (secret₁ + secret₂) i =
      replicatedShare A r₁ secret₁ i + replicatedShare A r₂ secret₂ i := by
  ext T
  exact replicatedAllShares_add A r₁ r₂ secret₁ secret₂ _

/-- Reconstruction map for CNF / replicated secret sharing: for an authorized coalition `s`, each
`T ∈ maxUnqual A` misses at least one party `i ∈ s`, so `s` collects `r_T` from a noncomputable
choice-selected holder (`Classical.choose`) and sums over `T ∈ maxUnqual A`; unauthorized coalitions
return `0`. -/
@[expose] noncomputable def replicatedReconstruct (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (s : Finset Party) (v : (i : s) → ReplicatedShare A G i.val) : G :=
  if hs : A.authorized s then
    ∑ T : maxUnqual A,
      let hex := exists_not_mem_of_authorized A hs T.val T.property
      let i : Party := Classical.choose hex
      have hi : i ∈ s ∧ i ∉ T.val := Classical.choose_spec hex
      v ⟨i, hi.1⟩ ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr ⟨T.property, hi.2⟩⟩
  else
    0

/-- Reconstruction from any explicit additive sharing `shares : maxUnqual A → G` recovers
`∑ T, shares T` for every authorized coalition `s`. -/
theorem replicatedReconstruct_ofAdditive (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (shares : maxUnqual A → G) {s : Finset Party}
    (hs : A.authorized s) :
    replicatedReconstruct A s (fun i => replicatedShareOfAdditive A shares i.val) =
      ∑ T : maxUnqual A, shares T := by
  simp [replicatedReconstruct, replicatedShareOfAdditive, hs]

/-- **Exact authorized reconstruction**: for every key `r`, secret `secret`, and authorized
coalition `s`, `replicatedReconstruct` recovers `secret` exactly. -/
theorem replicatedReconstruct_share (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (hempty : ¬ A.authorized ∅)
    (r : ReplicatedKey A G) (secret : G) {s : Finset Party} (hs : A.authorized s) :
    replicatedReconstruct A s (fun i => replicatedShare A r secret i.val) = secret := by
  simp only [replicatedShare]
  rw [replicatedReconstruct_ofAdditive A _ hs]
  exact sum_replicatedAllShares A hempty r secret

/-- Deterministic replication map from the distinct shares visible to coalition `B` to `B`'s full
party-indexed view `(i : B) → ReplicatedShare A G i.val`. -/
@[expose] def replicateView (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} (B : Finset Party) (vis : (T : visibleShares A B) → G) :
    (i : B) → ReplicatedShare A G i.val :=
  fun i T =>
    have hT := (mem_maxUnqualNotMem A i.val T.val).mp T.property
    vis ⟨T.val, (mem_visibleShares_iff_exists A B T.val).mpr ⟨hT.1, i.val, i.property, hT.2⟩⟩

/-- Every coalition's view in `replicatedShare` factors through `replicateView` applied to its
visible shares. -/
theorem replicatedShare_view_eq_replicateView (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (r : ReplicatedKey A G) (secret : G) (B : Finset Party) :
    (fun i : B => replicatedShare A r secret i.val) =
      replicateView A B (fun T : visibleShares A B =>
        replicatedAllShares A r secret
          ⟨T.val, ((mem_visibleShares A B T.val).mp T.property).1⟩) := by
  rfl

/-- Key-shift lemma for replicated secret sharing: for any unauthorized coalition `B`, any two
secrets `m₀, m₁`, and any desired shift `c` on the visible shares of `B`, there is a key offset `δ`
shifting the visible shares of `(r, m₀)` by `c` into those of `(r + δ, m₁)`, using a hidden
maximal unqualified set `T* ⊇ B` as a one-time pad. -/
private theorem exists_replicatedKey_shift (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    {B : Finset Party} (hB : ¬ A.authorized B)
    (m₀ m₁ : G) (c : (T : visibleShares A B) → G) :
    ∃ δ : ReplicatedKey A G, ∀ r : ReplicatedKey A G,
      (fun T : visibleShares A B =>
        replicatedAllShares A (r + δ) m₁
          ⟨T.val, ((mem_visibleShares A B T.val).mp T.property).1⟩) =
        (fun T : visibleShares A B =>
          replicatedAllShares A r m₀
            ⟨T.val, ((mem_visibleShares A B T.val).mp T.property).1⟩) + c := by
  classical
  obtain ⟨Tstar, hTstar, hBTstar⟩ := exists_maxUnqual_superset A hB
  have hne : (maxUnqual A).Nonempty := ⟨Tstar, hTstar⟩
  have : NeZero (maxUnqual A).card := ⟨(Finset.card_pos.mpr hne).ne'⟩
  let e : maxUnqual A ≃ Fin (maxUnqual A).card := (maxUnqual A).equivFin
  let kstar : Fin (maxUnqual A).card := e ⟨Tstar, hTstar⟩
  let base (k : Fin (maxUnqual A).card) : G :=
    let T : maxUnqual A := e.symm k
    if h : T.val ∈ visibleShares A B then c ⟨T.val, h⟩ else 0
  let target : Fin (maxUnqual A).card → G :=
    Function.update base kstar (m₁ - m₀ - ∑ k ∈ Finset.univ.erase kstar, base k)
  let δ : ReplicatedKey A G := Cslib.ProbComp.initOfShares (maxUnqual A).card target
  refine ⟨δ, fun r => ?_⟩
  ext ⟨T, hTvis⟩
  have hTmem : T ∈ maxUnqual A := ((mem_visibleShares A B T).mp hTvis).1
  have hTne : T ≠ Tstar := fun h => ((mem_visibleShares A B T).mp hTvis).2 (h ▸ hBTstar)
  have hm₁ : m₁ = m₀ + (m₁ - m₀) := (add_sub_cancel m₀ m₁).symm
  simp only [Pi.add_apply]
  conv_lhs => rw [hm₁, replicatedAllShares_add]
  congr 1
  have hsum : ∑ k : Fin (maxUnqual A).card, target k = m₁ - m₀ := by
    simp only [target]
    rw [Finset.sum_update_of_mem (Finset.mem_univ kstar), Finset.sdiff_singleton_eq_erase,
      sub_add_cancel]
  have hcomp : Cslib.ProbComp.completeShares (maxUnqual A).card (m₁ - m₀) δ = target :=
    Cslib.ProbComp.completeShares_initOfShares (maxUnqual A).card hsum
  change Cslib.ProbComp.completeShares (maxUnqual A).card (m₁ - m₀) δ (e ⟨T, hTmem⟩) = c ⟨T, hTvis⟩
  rw [hcomp]
  have hkne : e ⟨T, hTmem⟩ ≠ kstar := fun h => hTne (congrArg Subtype.val (e.injective h))
  simp only [target, Function.update_of_ne hkne, base, Equiv.symm_apply_apply, hTvis, ↓reduceDIte]

private theorem replicatedView_eq_of_not_authorized (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    {P : PMF (ReplicatedKey A G)}
    (hP : P ∈ SourceClass.translationInvariant (ReplicatedKey A G))
    {B : Finset Party} (hB : ¬ A.authorized B) (m₀ m₁ : G) :
    AccessStructure.viewDistOf P (replicatedShare A) B m₀ =
      AccessStructure.viewDistOf P (replicatedShare A) B m₁ := by
  obtain ⟨δ, hδ⟩ := exists_replicatedKey_shift A hB m₀ m₁ 0
  refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun r => ?_
  rw [replicatedShare_view_eq_replicateView, replicatedShare_view_eq_replicateView]
  exact congrArg (replicateView A B) ((hδ r).trans (add_zero _)).symm

/-- **CNF / Replicated Secret Sharing (`replicatedAccessScheme`)** ([ItoSaitoNishizeki1993]):
implements any monotone access structure `A` with `¬ A.authorized ∅` over any additive commutative
group `G` and translation-invariant key distributions. Over infinite groups `G` with
`2 ≤ (maxUnqual A).card`, `SourceClass.translationInvariant (ReplicatedKey A G) = ∅`, so privacy
holds vacuously there while correctness holds universally. Use `replicatedUniformAccessScheme` for
finite groups. -/
@[expose] noncomputable def replicatedAccessScheme (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] (hempty : ¬ A.authorized ∅) :
    AccessScheme G (ReplicatedKey A G) Party (ReplicatedShare A G) where
  access := A
  sources := SourceClass.translationInvariant (ReplicatedKey A G)
  share := replicatedShare A
  reconstruct := replicatedReconstruct A
  correct r secret _ hs := by exact replicatedReconstruct_share A hempty r secret hs
  view_indist _ hP _ hB := by exact replicatedView_eq_of_not_authorized A hP hB

@[simp]
theorem replicatedAccessScheme_access (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type*) [AddCommGroup G] (hempty : ¬ A.authorized ∅) :
    (replicatedAccessScheme A G hempty).access = A :=
  rfl

/-- Canonical finite-group instance of CNF / replicated secret sharing with uniform additive
pads. -/
@[expose] noncomputable def replicatedUniformAccessScheme (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (hempty : ¬ A.authorized ∅) :
    AccessScheme G (ReplicatedKey A G) Party (ReplicatedShare A G) :=
  (replicatedAccessScheme A G hempty).monoSources
    (Set.singleton_subset_iff.mpr
      (SourceClass.uniformOfFintype_mem_translationInvariant (ReplicatedKey A G)))

@[simp]
theorem replicatedUniformAccessScheme_access (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (hempty : ¬ A.authorized ∅) :
    (replicatedUniformAccessScheme A G hempty).access = A :=
  rfl

/-- Under uniform pads, the distinct additive shares visible to any unauthorized coalition `B` are
jointly uniformly distributed on `(T : visibleShares A B) → G`, independently of `secret`. -/
theorem replicatedUniform_visibleSharesDist_eq (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    {B : Finset Party} (hB : ¬ A.authorized B) (secret : G) :
    (uniformOfFintype (ReplicatedKey A G)).map (fun r (T : visibleShares A B) =>
        replicatedAllShares A r secret ⟨T.val, ((mem_visibleShares A B T.val).mp T.property).1⟩) =
      uniformOfFintype ((T : visibleShares A B) → G) := by
  apply Cslib.Probability.PMF.uniformOfFintype_map_of_shift
  intro c
  obtain ⟨δ, hδ⟩ := exists_replicatedKey_shift A hB secret secret c
  exact ⟨Equiv.addRight δ, hδ⟩

/-- **Exact unqualified perfect privacy**: under uniform pads, the view distribution of any
unauthorized coalition `B` is the pushforward along `replicateView A B` of the uniform distribution
on `B`'s visible shares, and hence is independent of `secret`. -/
theorem replicatedUniform_viewDist_eq (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (hempty : ¬ A.authorized ∅) {B : Finset Party} (hB : ¬ A.authorized B) (secret : G) :
    (replicatedUniformAccessScheme A G hempty).viewDist
        (uniformOfFintype (ReplicatedKey A G)) B secret =
      (uniformOfFintype ((T : visibleShares A B) → G)).map (replicateView A B) := by
  rw [← replicatedUniform_visibleSharesDist_eq A G hB secret, PMF.map_comp]
  rfl

/-- For any single unauthorized party `i`, its share distribution is literally uniform on
`ReplicatedShare A G i` and independent of `secret`. -/
theorem replicatedUniform_singleParty_viewDist_eq (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (i : Party) (hi : ¬ A.authorized {i}) (secret : G) :
    (uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedShare A r secret i) =
      uniformOfFintype (ReplicatedShare A G i) := by
  have heq : visibleShares A {i} = maxUnqualNotMem A i := by
    ext T
    simp [mem_visibleShares, mem_maxUnqualNotMem]
  let eIdx : visibleShares A {i} ≃ maxUnqualNotMem A i :=
    Equiv.subtypeEquivRight fun T => by simp [heq]
  let e : ((T : visibleShares A {i}) → G) ≃ ReplicatedShare A G i :=
    Equiv.piCongrLeft' (fun _ => G) eIdx
  have hcomp : (fun r => replicatedShare A r secret i) =
      e ∘ (fun r (T : visibleShares A {i}) =>
        replicatedAllShares A r secret
          ⟨T.val, ((mem_visibleShares A {i} T.val).mp T.property).1⟩) := by
    ext r ⟨T, hT⟩
    rfl
  rw [hcomp, ← PMF.map_comp, replicatedUniform_visibleSharesDist_eq A G hi secret]
  exact uniformOfFintype_map_equiv e

/-- Cardinality of party `i`'s share alphabet: `|G|^{|{T ∈ maxUnqual A | i ∉ T}|}`. -/
theorem replicated_shareAlphabet_card (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type*) [Fintype G] (i : Party) :
    Fintype.card (ReplicatedShare A G i) =
      (Fintype.card G) ^ ((maxUnqual A).filter (i ∉ ·)).card := by
  rw [Fintype.card_fun, Fintype.card_coe, maxUnqualNotMem]

end ReplicatedScheme

/-! ## Threshold `(n, t)` Specialization and Local Multiplication -/

section ThresholdReplicated

/-- For `t ≤ n`, the maximal unqualified coalitions of the `(t + 1)`-threshold access structure on
`Fin n` are precisely all `t`-element subsets of `Fin n`. -/
theorem maxUnqual_threshold_eq_powersetCard {n t : ℕ} (ht : t ≤ n) :
    maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) =
      Finset.powersetCard t (Finset.univ : Finset (Fin n)) := by
  ext T
  rw [mem_maxUnqual_iff_insert, Finset.mem_powersetCard]
  simp only [AccessStructure.threshold_authorized_iff, Finset.subset_univ, true_and, not_le]
  constructor
  · rintro ⟨hlt, hins⟩
    by_contra hne
    have hlt' : T.card < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne
    have hlt_univ : T.card < (Finset.univ : Finset (Fin n)).card := by
      simpa using lt_of_lt_of_le hlt' ht
    obtain ⟨i, _, hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hcard := hins i hiT
    rw [Finset.card_insert_of_notMem hiT] at hcard
    omega
  · intro hcard
    refine ⟨by omega, fun i hi => ?_⟩
    rw [Finset.card_insert_of_notMem hi, hcard]

/-- Total number of additive shares in `(n, t)` threshold replicated secret sharing is
`Nat.choose n t`. -/
theorem maxUnqual_threshold_card {n t : ℕ} (ht : t ≤ n) :
    (maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).card = Nat.choose n t := by
  rw [maxUnqual_threshold_eq_powersetCard ht, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Each party in `(n, t)` threshold replicated secret sharing holds exactly `Nat.choose (n - 1) t`
additive shares. -/
theorem replicated_threshold_partyShare_card {n t : ℕ} (i : Fin n) :
    ((maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).filter (i ∉ ·)).card =
      Nat.choose (n - 1) t := by
  by_cases htn : t ≤ n
  · have hfilt :
        (maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).filter (i ∉ ·) =
          Finset.powersetCard t ((Finset.univ : Finset (Fin n)).erase i) := by
      rw [maxUnqual_threshold_eq_powersetCard htn]
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_erase]
      tauto
    rw [hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  · have hpos : 0 < n := Fin.pos i
    have hbig : n - 1 < t := by omega
    have hemp : (maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).filter (i ∉ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT
      have hall : T = Finset.univ := by
        by_contra hne
        have hss : T ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
        have hauth := ((mem_maxUnqual _ T).mp hT).2 Finset.univ hss
        rw [AccessStructure.threshold_authorized_iff, Finset.card_univ, Fintype.card_fin] at hauth
        omega
      simp [hall]
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt hbig]

/-- For `(n, t)` threshold sharing and any coalition `B` with `|B| ≤ t`, the number of hidden
maximal unqualified sets containing `B` is `Nat.choose (n - B.card) (t - B.card)`. -/
theorem hiddenShares_threshold_card {n t : ℕ} (ht : t ≤ n) {B : Finset (Fin n)}
    (hB : B.card ≤ t) :
    (hiddenShares (AccessStructure.threshold (Fin n) (t + 1)) B).card =
      Nat.choose (n - B.card) (t - B.card) := by
  rw [hiddenShares, maxUnqual_threshold_eq_powersetCard ht]
  have hbij :
      ((Finset.powersetCard t (Finset.univ : Finset (Fin n))).filter (B ⊆ ·)).card =
        (Finset.powersetCard (t - B.card) ((Finset.univ : Finset (Fin n)) \ B)).card := by
    refine Finset.card_bij (fun T _ => T \ B) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.2, hT.1]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : B ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : B ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro E hE
      simp only [Finset.mem_powersetCard] at hE
      have hdisj : Disjoint B E :=
        Finset.disjoint_left.mpr fun x hxB hxE => (Finset.mem_sdiff.mp (hE.1 hxE)).2 hxB
      refine ⟨B ∪ E, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.subset_union_left, and_true]
        rw [Finset.card_union_of_disjoint hdisj, hE.2]
        omega
      · rw [Finset.union_sdiff_cancel_left hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ, Fintype.card_fin]

/-- When `|B| = t` in `(n, t)` threshold sharing, `B` itself is the unique hidden maximal
unqualified set, so `(hiddenShares A B).card = 1`. -/
theorem hiddenShares_threshold_card_eq_one {n t : ℕ} {B : Finset (Fin n)} (hB : B.card = t) :
    (hiddenShares (AccessStructure.threshold (Fin n) (t + 1)) B).card = 1 := by
  have htn : t ≤ n := hB ▸ (B.card_le_univ.trans_eq (Fintype.card_fin n))
  rw [hiddenShares_threshold_card htn (le_of_eq hB), hB, Nat.sub_self, Nat.choose_zero_right]

/-! ### Zero-Communication Local Multiplication (`2 * t < n`) -/

/-- When `2 * t < n`, any pair of `t`-subsets `T₁, T₂` leaves at least one party outside
`T₁ ∪ T₂`. -/
theorem rssMulOwner_sdiff_nonempty {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    ((Finset.univ : Finset (Fin n)) \ (T₁.val ∪ T₂.val)).Nonempty := by
  rcases T₁ with ⟨T₁, hT₁⟩
  rcases T₂ with ⟨T₂, hT₂⟩
  have ht : t ≤ n := by omega
  rw [maxUnqual_threshold_eq_powersetCard ht, Finset.mem_powersetCard] at hT₁ hT₂
  have hlt : (T₁ ∪ T₂).card < (Finset.univ : Finset (Fin n)).card := by
    have hu := Finset.card_union_le T₁ T₂
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  exact not_le_of_gt hlt (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))

/-- Canonical party outside `T₁ ∪ T₂` that holds both `x_{T₁}` and `y_{T₂}` when `2 * t < n`. -/
@[expose] def rssMulOwner {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) : Fin n :=
  ((Finset.univ : Finset (Fin n)) \ (T₁.val ∪ T₂.val)).min' (rssMulOwner_sdiff_nonempty h2t T₁ T₂)

/-- The canonical multiplication owner `rssMulOwner h2t T₁ T₂` does not belong to `T₁`. -/
theorem rssMulOwner_not_mem_left {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    rssMulOwner h2t T₁ T₂ ∉ T₁.val := by
  have hmem := Finset.min'_mem _ (rssMulOwner_sdiff_nonempty h2t T₁ T₂)
  exact fun h => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left T₂.val h)

/-- The canonical multiplication owner `rssMulOwner h2t T₁ T₂` does not belong to `T₂`. -/
theorem rssMulOwner_not_mem_right {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    rssMulOwner h2t T₁ T₂ ∉ T₂.val := by
  have hmem := Finset.min'_mem _ (rssMulOwner_sdiff_nonempty h2t T₁ T₂)
  exact fun h => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right T₁.val h)

/-- Local zero-communication multiplication share computed by party `i : Fin n` solely from its own
replicated shares `vx, vy` of two secrets over a semiring `R`. -/
@[expose] def rssLocalMulShare {n t : ℕ} (h2t : 2 * t < n) {R : Type*} [NonUnitalNonAssocSemiring R]
    (i : Fin n)
    (vx vy : ReplicatedShare (AccessStructure.threshold (Fin n) (t + 1)) R i) : R :=
  ∑ p : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) ×
      maxUnqual (AccessStructure.threshold (Fin n) (t + 1)),
    if h : rssMulOwner h2t p.1 p.2 = i then
      vx ⟨p.1.val, (mem_maxUnqualNotMem _ i p.1.val).mpr
          ⟨p.1.property, h ▸ rssMulOwner_not_mem_left h2t p.1 p.2⟩⟩ *
        vy ⟨p.2.val, (mem_maxUnqualNotMem _ i p.2.val).mpr
          ⟨p.2.property, h ▸ rssMulOwner_not_mem_right h2t p.1 p.2⟩⟩
    else 0

/-- **Zero-communication local multiplication (`2 * t < n`)**: summing the local product shares
`rssLocalMulShare` across all `n` parties yields an exact `(n, n)` additive sharing of the product
`(∑ T, x T) * (∑ T, y T)`. -/
theorem rss_local_mul_of_two_mul_lt {n t : ℕ} (h2t : 2 * t < n) {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (x y : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) → R) :
    ∑ i : Fin n,
        rssLocalMulShare h2t i
          (replicatedShareOfAdditive _ x i) (replicatedShareOfAdditive _ y i) =
      (∑ T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)), x T) *
        (∑ T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)), y T) := by
  simp only [rssLocalMulShare, replicatedShareOfAdditive, dite_eq_ite, Subtype.eta]
  rw [Finset.sum_comm]
  have hinner :
      ∀ p : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) ×
          maxUnqual (AccessStructure.threshold (Fin n) (t + 1)),
        (∑ i : Fin n, if rssMulOwner h2t p.1 p.2 = i then x p.1 * y p.2 else 0) =
          x p.1 * y p.2 := fun p => by
    rw [Finset.sum_eq_single (rssMulOwner h2t p.1 p.2)]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Corollary of `rss_local_mul_of_two_mul_lt` directly for `replicatedShare`: the local product
shares of `replicatedShare _ rx sx` and `replicatedShare _ ry sy` sum to `sx * sy`. -/
theorem rss_local_mul_replicatedShare {n t : ℕ} (h2t : 2 * t < n) {R : Type*} [Ring R]
    (rx ry : ReplicatedKey (AccessStructure.threshold (Fin n) (t + 1)) R) (sx sy : R) :
    ∑ i : Fin n,
        rssLocalMulShare h2t i (replicatedShare _ rx sx i) (replicatedShare _ ry sy i) =
      sx * sy := by
  simp only [replicatedShare]
  rw [rss_local_mul_of_two_mul_lt h2t,
    sum_replicatedAllShares _ (by simp) rx sx,
    sum_replicatedAllShares _ (by simp) ry sy]

end ThresholdReplicated

/-! ## Algebraic PRZS -/

section AlgebraicPRZS

/-- The additive subgroup of zero-sum share vectors supported outside coalition `B`:
`{ v : Party → G | (∀ i ∈ B, v i = 0) ∧ ∑ i, v i = 0 }`. -/
@[expose] def zeroSumSubgroup {Party : Type*} [Fintype Party]
    (B : Finset Party) (G : Type*) [AddCommGroup G] :
    AddSubgroup (Party → G) where
  carrier := { v | (∀ i ∈ B, v i = 0) ∧ ∑ i : Party, v i = 0 }
  add_mem' {u v} hu hv :=
    ⟨fun i hi => by simp [hu.1 i hi, hv.1 i hi], by simp [Finset.sum_add_distrib, hu.2, hv.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  neg_mem' {u} hu := ⟨fun i hi => by simp [hu.1 i hi], by simp [hu.2]⟩

instance instDecidablePredMemZeroSumSubgroup {Party G : Type*} [Fintype Party]
    [AddCommGroup G] [DecidableEq G] (B : Finset Party) :
    DecidablePred (· ∈ zeroSumSubgroup B G) := fun v =>
  inferInstanceAs (Decidable ((∀ i ∈ B, v i = 0) ∧ ∑ i : Party, v i = 0))

variable {Party Key Id G : Type*} [Fintype Party] [DecidableEq Party]

/-- Non-interactive PRZS share of party `i` for identifier `a`: given integer weights
`c : maxUnqual A → Party → ℤ` supported outside each `T` (`∀ i ∈ T, c T i = 0`) and summing to `0`
(`∑ i, c T i = 0`), party `i` locally computes `∑_{T : i ∉ T} c T i • F (keys T) a`. -/
@[expose] def przsShare (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (c : maxUnqual A → Party → ℤ) (F : Key → Id → G)
    (keys : maxUnqual A → Key) (a : Id) (i : Party) : G :=
  ∑ T : maxUnqualNotMem A i,
    c ⟨T.val, ((mem_maxUnqualNotMem A i T.val).mp T.property).1⟩ i •
      F (keys ⟨T.val, ((mem_maxUnqualNotMem A i T.val).mp T.property).1⟩) a

private theorem przsShare_eq_sum_maxUnqual (A : AccessStructure Party)
    [DecidablePred A.authorized] [AddCommGroup G] (c : maxUnqual A → Party → ℤ)
    (hc_supp : ∀ (T : maxUnqual A) (i : Party), i ∈ T.val → c T i = 0)
    (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id) (i : Party) :
    przsShare A c F keys a i = ∑ T : maxUnqual A, c T i • F (keys T) a := by
  rw [przsShare]
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (maxUnqual A)).filter fun T => i ∉ T.val)
      (Finset.subset_univ _)]
  · refine Finset.sum_bij
        (fun T hT =>
          ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr ⟨T.property, (Finset.mem_filter.mp hT).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun T _ => ⟨⟨T.val, ((mem_maxUnqualNotMem A i T.val).mp T.property).1⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((mem_maxUnqualNotMem A i T.val).mp T.property).2⟩,
          rfl⟩)
        (fun _ _ => rfl)
  · intro T _ hnot
    simp [hc_supp T i (by simpa using hnot)]

/-- **Exact zero-sum property of PRZS**: whenever `c T` is supported outside `T` and sums to `0`
across all parties, the local PRZS shares sum to `0` for every identifier `a`. -/
theorem przs_sum_eq_zero (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (c : maxUnqual A → Party → ℤ)
    (hc_supp : ∀ (T : maxUnqual A) (i : Party), i ∈ T.val → c T i = 0)
    (hc_sum : ∀ T : maxUnqual A, ∑ i : Party, c T i = 0)
    (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id) :
    ∑ i : Party, przsShare A c F keys a i = 0 := by
  simp_rw [przsShare_eq_sum_maxUnqual A c hc_supp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [← Finset.sum_smul, hc_sum T, zero_smul]

/-- For `(n = t + 2, t)` threshold sharing, every maximal unqualified set leaves two parties outside
`T`. -/
theorem threshold_compl_card_eq_two {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) :
    ((Finset.univ : Finset (Fin (t + 2))) \ T.val).card = 2 := by
  rcases T with ⟨T, hT⟩
  rw [maxUnqual_threshold_eq_powersetCard (by omega), Finset.mem_powersetCard] at hT
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT.2]
  omega

/-- Smaller party outside `T` in `(t + 2, t)` threshold PRZS. -/
@[expose] def przsThresholdP1 {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) : Fin (t + 2) :=
  ((Finset.univ : Finset (Fin (t + 2))) \ T.val).min'
    (Finset.card_pos.mp (by rw [threshold_compl_card_eq_two T]; omega))

/-- Larger party outside `T` in `(t + 2, t)` threshold PRZS. -/
@[expose] def przsThresholdP2 {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) : Fin (t + 2) :=
  (((Finset.univ : Finset (Fin (t + 2))) \ T.val).erase (przsThresholdP1 T)).min' (by
    have h2 := threshold_compl_card_eq_two T
    have hp1 : przsThresholdP1 T ∈ (Finset.univ : Finset (Fin (t + 2))) \ T.val :=
      Finset.min'_mem _ _
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp1]
    omega)

/-- `przsThresholdP1 T` lies outside `T`. -/
theorem przsThresholdP1_not_mem {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) :
    przsThresholdP1 T ∉ T.val :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

/-- `przsThresholdP2 T` lies outside `T`. -/
theorem przsThresholdP2_not_mem {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) :
    przsThresholdP2 T ∉ T.val :=
  (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (Finset.min'_mem _ _))).2

/-- `przsThresholdP2 T` is distinct from `przsThresholdP1 T`. -/
theorem przsThresholdP2_ne_P1 {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) :
    przsThresholdP2 T ≠ przsThresholdP1 T :=
  (Finset.mem_erase.mp (Finset.min'_mem _ _)).1

/-- Canonical nonzero integer weights for `(t + 2, t)` threshold PRZS: assigns `+1` and `-1` to
the two parties outside `T`, and `0` on `T`. -/
@[expose] def przsThresholdWeights {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) (i : Fin (t + 2)) : ℤ :=
  if i = przsThresholdP1 T then 1 else if i = przsThresholdP2 T then -1 else 0

/-- `przsThresholdWeights` vanishes on `T`. -/
theorem przsThresholdWeights_eq_zero_of_mem {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) {i : Fin (t + 2)}
    (hi : i ∈ T.val) :
    przsThresholdWeights T i = 0 := by
  have h1 : i ≠ przsThresholdP1 T := fun h => przsThresholdP1_not_mem T (h ▸ hi)
  have h2 : i ≠ przsThresholdP2 T := fun h => przsThresholdP2_not_mem T (h ▸ hi)
  simp [przsThresholdWeights, h1, h2]

/-- `przsThresholdWeights` sums to `0` across all `t + 2` parties. -/
theorem przsThresholdWeights_sum_eq_zero {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) :
    ∑ i : Fin (t + 2), przsThresholdWeights T i = 0 := by
  have hne : przsThresholdP2 T ≠ przsThresholdP1 T := przsThresholdP2_ne_P1 T
  have hsplit : ∀ i : Fin (t + 2), przsThresholdWeights T i =
      (if i = przsThresholdP1 T then (1 : ℤ) else 0) +
        (if i = przsThresholdP2 T then (-1 : ℤ) else 0) := fun i => by
    unfold przsThresholdWeights
    by_cases h1 : i = przsThresholdP1 T
    · subst h1
      simp [hne.symm]
    · by_cases h2 : i = przsThresholdP2 T
      · subst h2
        simp [hne]
      · simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- Membership helper: any `t`-subset of `Fin n` lies in `maxUnqual`. -/
theorem mem_maxUnqual_threshold {n t : ℕ} {B : Finset (Fin n)} (hcard : B.card = t) :
    B ∈ maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) := by
  rw [maxUnqual_threshold_eq_powersetCard (hcard ▸ B.card_le_univ.trans_eq (Fintype.card_fin n)),
    Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ B, hcard⟩

private noncomputable def przsThresholdWeightsHom {G : Type*} [AddCommGroup G]
    {t : ℕ} {B : Finset (Fin (t + 2))} (hcard : B.card = t) :
    G →+ zeroSumSubgroup B G :=
  let T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1)) :=
    ⟨B, mem_maxUnqual_threshold hcard⟩
  { toFun := fun r =>
      ⟨fun i => przsThresholdWeights T i • r,
        ⟨fun i hi => by
          dsimp only
          rw [przsThresholdWeights_eq_zero_of_mem T hi, zero_smul],
          by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero T, zero_smul]⟩⟩
    map_zero' := by ext i; simp
    map_add' := fun r₁ r₂ => by ext i; simp [smul_add] }

private theorem przsThresholdWeightsHom_surjective {G : Type*} [AddCommGroup G]
    {t : ℕ} {B : Finset (Fin (t + 2))} (hcard : B.card = t) :
    Function.Surjective (przsThresholdWeightsHom (G := G) hcard) := by
  let T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1)) :=
    ⟨B, mem_maxUnqual_threshold hcard⟩
  let p₁ : Fin (t + 2) := przsThresholdP1 T
  let p₂ : Fin (t + 2) := przsThresholdP2 T
  have hp₁B : p₁ ∉ B := przsThresholdP1_not_mem T
  have hp₂B : p₂ ∉ B := przsThresholdP2_not_mem T
  have hne : p₂ ≠ p₁ := przsThresholdP2_ne_P1 T
  have hcompl : (Finset.univ : Finset (Fin (t + 2))) \ B = {p₁, p₂} := by
    have hsub : {p₁, p₂} ⊆ (Finset.univ : Finset (Fin (t + 2))) \ B := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₁B⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₂B⟩
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hne.symm, Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin, hcard]
    omega
  rintro ⟨v, hvB, hvSum⟩
  refine ⟨v p₁, Subtype.ext ?_⟩
  ext i
  by_cases hiB : i ∈ B
  · change przsThresholdWeights T i • v p₁ = v i
    rw [przsThresholdWeights_eq_zero_of_mem T hiB, zero_smul, hvB i hiB]
  · have hiC : i ∈ ({p₁, p₂} : Finset (Fin (t + 2))) :=
      hcompl ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiC
    rcases hiC with rfl | rfl
    · change przsThresholdWeights T p₁ • v p₁ = v p₁
      simp [przsThresholdWeights, p₁]
    · change przsThresholdWeights T p₂ • v p₁ = v p₂
      have hsumC : ∑ x ∈ (Finset.univ : Finset (Fin (t + 2))) \ B, v x = 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · exact hvSum
        · intro x _ hx
          exact hvB x (by simpa using hx)
      rw [hcompl, Finset.sum_pair hne.symm] at hsumC
      have hneg : - v p₁ = v p₂ := (eq_neg_of_add_eq_zero_right hsumC).symm
      simp [przsThresholdWeights, p₁, p₂, hne, hneg]

/-- Exact uniformity of the ideal hidden zero-sharing when `n = t + 2` and `|B| = t` (including
`(n = 3, t = 1)`): the single hidden share `r : G` pushed through `przsThresholdWeights` is
uniformly distributed on the entire subgroup `zeroSumSubgroup B G` of zero-sum completions outside
`B`. -/
theorem przsThreshold_ideal_eq_uniformZeroSum {t : ℕ} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset (Fin (t + 2))} (hcard : B.card = t) :
    let T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1)) :=
      ⟨B, mem_maxUnqual_threshold hcard⟩
    (uniformOfFintype G).map (fun r =>
        (⟨fun i => przsThresholdWeights T i • r,
          ⟨fun i hi => by
              dsimp only
              rw [przsThresholdWeights_eq_zero_of_mem T hi, zero_smul],
            by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero T,
              zero_smul]⟩⟩ : zeroSumSubgroup B G)) =
      uniformOfFintype (zeroSumSubgroup B G) :=
  uniformOfFintype_map_addHom (przsThresholdWeightsHom hcard)
    (przsThresholdWeightsHom_surjective hcard)

/-- For any finite type `D`, pushing uniform random functions `D → G` along `przsThresholdWeights`
when `n = t + 2` and `|B| = t` produces uniform random zero-sum tables `D → zeroSumSubgroup B G`. -/
theorem przsThreshold_ideal_tables_eq_uniformZeroSum {D : Type*} [Fintype D] [DecidableEq D]
    {t : ℕ} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset (Fin (t + 2))} (hcard : B.card = t) :
    let T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1)) :=
      ⟨B, mem_maxUnqual_threshold hcard⟩
    (uniformOfFintype (D → G)).map (fun f d =>
        (⟨fun i => przsThresholdWeights T i • f d,
          ⟨fun i hi => by
              dsimp only
              rw [przsThresholdWeights_eq_zero_of_mem T hi, zero_smul],
            by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero T,
              zero_smul]⟩⟩ : zeroSumSubgroup B G)) =
      uniformOfFintype (D → zeroSumSubgroup B G) := by
  let φ := przsThresholdWeightsHom (G := G) hcard
  let Φ : (D → G) →+ (D → zeroSumSubgroup B G) :=
    { toFun := fun f d => φ (f d)
      map_zero' := funext fun _ => φ.map_zero
      map_add' := fun f g => funext fun d => φ.map_add (f d) (g d) }
  exact uniformOfFintype_map_addHom Φ fun F =>
    ⟨fun d => (przsThresholdWeightsHom_surjective hcard (F d)).choose,
      funext fun d => (przsThresholdWeightsHom_surjective hcard (F d)).choose_spec⟩

end AlgebraicPRZS

end Cslib.Crypto.Protocols.SecretSharing
